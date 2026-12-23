module

public import Erdos34Mathlib.ParabolicWingRigidityMathlib
public import Erdos34Mathlib.UnifyingContinuumAndWings

/-!
# Track 1 (Mathlib 4): `topQuarter` vs `top45` Wing Budget Audit, Full Asymmetric `(P1_θ) + (P2)`
# Rigidity (`θ ∈ (0, 1)`), & Discrete Convolution-`L^1` / `L^2`-Spike Collision Identities

Formal Mathlib 4 (`v4.37.0`) companion to `lean_oe/Top45ParabolicWingBridge.lean` and extension of
`Erdos34Mathlib.ParabolicWingRigidityMathlib` and `Erdos34Mathlib.UnifyingContinuumAndWings`,
with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, and ZERO warnings.

## Main Results

### Section 1: Corrected `topQuarter` Budget & Asymmetric `top45` `< 7/16` Thresholds
- `topQuarter_real_budget_cap` & `topQuarter_asym_real_budget_cap`:
  under distinct positive steps `(P2)` (`(P_A + P_B)/n² ≥ (α_A + α_B)² / 2`), the `topQuarter`
  budget `4 * ((P_A + P_B)/n²) ≤ 1/2` forces `(α_A + α_B)² ≤ 1/4` and `α_A * α_B ≤ 1/16`
  (`α² ≤ 1/16`, NOT `1/8`).
- `parabolic_wing_topQuarter_true_threshold`:
  at the true `topQuarter` ceiling `α² = 1/16`, breaking `7/16` via `499/500` transfer requires
  `14 / 2495 < c0` (`≈ 0.005611`, double `7 / 2495`).
- `parabolic_wing_top45_symmetric_threshold` & `parabolic_wing_top45_asymmetric_threshold`:
  switching to `top45` (`[11T/20, T]`, same `499/500` Bernstein weight!) raises the `(P2)` cap to
  `(α_A + α_B)² ≤ 9/20` (`α_A * α_B ≤ 9/80 = 0.1125`), restoring the `< 7/16` threshold to
  `14 / 4491 < c0` (`≈ 0.003117` at `α_A * α_B = 9/80`) and `35 / 8982 < c0` (`≈ 0.003897` on
  `FloorAbove7_16`'s certified `α_A * α_B ≥ 9/100`), plus the exact `(P1_θ)` Cauchy–Schwarz
  continuum curvature law.

### Section 2: Full Asymmetric `(P1_θ) + (P2)` Generalization of Theorems 1, 2, 3 (`θ ∈ (0, 1)`)
- `AsymParabolicP1`, `AsymDistinctPosStepsP2`, `asymParabolicP1_half_iff`.
- `distinct_pos_sum_excess_sq_general` & `distinct_pos_sum_excess_quantitative_general`
  (arbitrary cardinality `N`, odd or even).
- **Asymmetric Theorem 1:** `asym_step_set_rigidity`, `asym_step_set_rigidity_matched`,
  `asym_pointwise_step_rigidity_parametric`, `asym_pointwise_step_rigidity` via value-matched
  horizons `k_A = ⌊θ H⌋, k_B = H - ⌊θ H⌋` (`|dA i - i/θ|`, `|dB j - j/(1-θ)| = O_θ((δ^{1/3} + M^{-2/3}) M)`).
- **Asymmetric Theorem 2:** `slope_localized_residue_capacity`, `asym_localized_capacity_both_wings`,
  `asym_two_wing_capacity_M_le_4`, and `asym_strict_asymmetry_kills_Mod4` — proving that ANY
  two-wing localized constant-pair-sum modulus satisfies `M_cap ≤ 4` for ALL `θ ∈ (0, 1)` (and
  `M_cap ≤ 3` whenever `θ ≠ 1/2`), ruling out Block-CRT `K²` regardless of parity asymmetry!
- **Asymmetric Theorem 3:** `asym_diff_mult_sum_le_min`, `asym_small_diff_mult_run_split`,
  `asym_small_diff_mult_extinction`, and `asym_small_diff_mult_ratio_bound` — proving small-difference
  multiplicity extinction `r_{A-A}(d)/M, r_{B-B}(d)/M → 0` (`d ≤ C M`) on BOTH wings for ALL `θ ∈ (0, 1)`.

### Section 3: Exact Discrete Convolution-`L^1` & `L^2` Difference-Overlap / Spike Identities
- `abSumMult_sum_eq` & `abCollisions_eq_sum_mult_sub_one`: exact `L^1` excess identity.
- `abCollisions_ge_l1_profile_and_window`: `L^1` reference-profile & window pigeonhole lower bounds.
- `abEnergy_eq_diag_add_two_diffMult_dot`: `E(A, B) = (mA+1)(mB+1) + 2 ∑_{d ≥ 1} r_{A-A}(d) r_{B-B}(d)`.
- `abCollisions_energy_spike_identity` & `abCollisions_ge_diffMult_dot_of_cap`: exact universal
  `R * Coll(A, B) + Spike_R = (E(A, B) - N) + SubCap_R` decomposition for every cap `R ≥ 1`.
-/

public section

namespace Erdos34Mathlib

open Real Set Finset

/-! ## Section 1: Corrected `topQuarter` Budget & Asymmetric `top45` `< 7/16` Thresholds -/

/-- **Corrected Symmetric `topQuarter` Real Wing Cap (`α² ≤ 1/16`, NOT `1/8`):**
    In `n²` units (`T / n² = 1/2`), `(P(m) + (T - P(n - m))) / n² ≥ 2 α²`, so the `topQuarter`
    budget `4 * (2 * α²) ≤ 1/2` forces `α² ≤ 1/16` (`α ≤ 1/4`). -/
theorem topQuarter_real_budget_cap {α : ℝ}
    (hbudget : 4 * (2 * α ^ 2) ≤ (1 / 2 : ℝ)) :
    α ^ 2 ≤ 1 / 16 := by
  linarith

/-- **Asymmetric `topQuarter` Real Wing Cap under `(P2)`:**
    Whenever `(αA + αB)² / 2 ≤ w` (`(P2)` step sum lower bound in `n²` units) and `4 * w ≤ 1/2`,
    we have `(αA + αB)² ≤ 1/4` and `αA * αB ≤ 1/16`. -/
theorem topQuarter_asym_real_budget_cap {αA αB w : ℝ}
    (hP2 : (αA + αB) ^ 2 / 2 ≤ w) (hbudget : 4 * w ≤ (1 / 2 : ℝ)) :
    (αA + αB) ^ 2 ≤ 1 / 4 ∧ αA * αB ≤ 1 / 16 := by
  have hsum : (αA + αB) ^ 2 ≤ 1 / 4 := by linarith
  refine ⟨hsum, ?_⟩
  have hamgm : 4 * (αA * αB) ≤ (αA + αB) ^ 2 := by
    nlinarith [sq_nonneg (αA - αB)]
  linarith

/-- **True `topQuarter` `< 7/16` Collision Threshold (`14 / 2495 < c0`):**
    1. At the true `topQuarter` ceiling `α² = 1/16`, `0.43785 - (499/500) * (c0 * α²) < 7/16`
       holds if and only if `14 / 2495 < c0` (`≈ 0.0056112`, double `7 / 2495`).
    2. For ANY `α² ≤ 1/16` and `c0 ≥ 0`, breaking `7/16` via `topQuarter` requires `14 / 2495 < c0`. -/
theorem parabolic_wing_topQuarter_true_threshold {α c0 : ℝ} :
    (α ^ 2 = 1 / 16 →
      ((43785 / 100000 : ℝ) - (499 / 500) * (c0 * α ^ 2) < 7 / 16 ↔ 14 / 2495 < c0)) ∧
    (α ^ 2 ≤ 1 / 16 → 0 ≤ c0 →
      (43785 / 100000 : ℝ) - (499 / 500) * (c0 * α ^ 2) < 7 / 16 → 14 / 2495 < c0) := by
  constructor
  · intro hα
    rw [hα]
    constructor <;> intro h <;> linarith
  · intro hα hc0 hlt
    have hmul : c0 * α ^ 2 ≤ c0 * (1 / 16) := mul_le_mul_of_nonneg_left hα hc0
    linarith

/-- **Symmetric `top45` (`[11T/20, T]`) Wing Budget (`α² ≤ 9/80`) & `< 7/16` Threshold (`14 / 4491`):**
    Under `(2 α)² / 2 ≤ w` and `20 * w ≤ 9/2` (`P_A + P_B ≤ (9/20) T`), `α² ≤ 9/80 = 0.1125`,
    and at `α² = 9/80`, `0.43785 - (499/500) * (c0 * α²) < 7/16 ↔ 14 / 4491 < c0` (`≈ 0.0031173`). -/
theorem parabolic_wing_top45_symmetric_threshold {α w c0 : ℝ} :
    ((2 * α) ^ 2 / 2 ≤ w → 20 * w ≤ (9 / 2 : ℝ) → α ^ 2 ≤ 9 / 80) ∧
    (α ^ 2 = 9 / 80 →
      ((43785 / 100000 : ℝ) - (499 / 500) * (c0 * α ^ 2) < 7 / 16 ↔ 14 / 4491 < c0)) := by
  constructor
  · intro hP2 hbud
    nlinarith
  · intro hα
    rw [hα]
    constructor <;> intro h <;> linarith

/-- **Asymmetric `top45` Wing Budget, `(P1_θ)` Cauchy–Schwarz Curvature Law, & Parametric Thresholds:**
    1. Universal `(P2)` asymmetric `top45` cap: `(αA + αB)² / 2 ≤ w ∧ 20 * w ≤ 9/2` implies
       `(αA + αB)² ≤ 9/20` and `αA * αB ≤ 9/80`.
    2. Exact `(P1_θ)` continuum Cauchy–Schwarz identity (`0 < θ < 1`):
       `αA² / (2 θ) + αB² / (2 (1 - θ)) - (αA + αB)² / 2 = ((1 - θ) αA - θ αB)² / (2 θ (1 - θ)) ≥ 0`.
    3. Parametric `< 7/16` equivalence (`0 < αA * αB`):
       `0.43785 - (499/500) * (c0 * (αA * αB)) < 7/16 ↔ 7 / (19960 * (αA * αB)) < c0`.
    4. Certified `FloorAbove7_16` `top45` regime (`9 / 100 ≤ αA * αB`, `0 ≤ c0`):
       `35 / 8982 < c0` (`≈ 0.0038967`) strictly breaks `7 / 16`! -/
theorem parabolic_wing_top45_asymmetric_threshold {αA αB θ w c0 : ℝ} :
    ((αA + αB) ^ 2 / 2 ≤ w → 20 * w ≤ (9 / 2 : ℝ) →
      (αA + αB) ^ 2 ≤ 9 / 20 ∧ αA * αB ≤ 9 / 80) ∧
    (0 < θ → θ < 1 →
      αA ^ 2 / (2 * θ) + αB ^ 2 / (2 * (1 - θ)) - (αA + αB) ^ 2 / 2 =
        ((1 - θ) * αA - θ * αB) ^ 2 / (2 * θ * (1 - θ))) ∧
    (0 < αA * αB →
      ((43785 / 100000 : ℝ) - (499 / 500) * (c0 * (αA * αB)) < 7 / 16 ↔
        7 / (19960 * (αA * αB)) < c0)) ∧
    (9 / 100 ≤ αA * αB → 0 ≤ c0 → 35 / 8982 < c0 →
      (43785 / 100000 : ℝ) - (499 / 500) * (c0 * (αA * αB)) < 7 / 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hP2 hbud
    have hsum : (αA + αB) ^ 2 ≤ 9 / 20 := by linarith
    refine ⟨hsum, ?_⟩
    nlinarith [sq_nonneg (αA - αB)]
  · intro hθ0 hθ1
    have h1 : θ ≠ 0 := ne_of_gt hθ0
    have h2 : 1 - θ ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  · intro hab_pos
    have hden_pos : 0 < 19960 * (αA * αB) := by positivity
    rw [div_lt_iff₀ hden_pos]
    constructor <;> intro h <;> nlinarith
  · intro hab hc0 hc0_gt
    have hmul : c0 * (9 / 100) ≤ c0 * (αA * αB) := mul_le_mul_of_nonneg_left hab hc0
    linarith

/-! ## Section 2: Full Asymmetric `(P1_θ) + (P2)` Generalization of Theorems 1, 2, 3 (`θ ∈ (0, 1)`) -/

private lemma prefixSum_eq_sum_range (d : ℕ → ℕ) (k : ℕ) :
    prefixSum d k = ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp [prefixSum_zero]
  | succ n ih => rw [prefixSum_succ, ih, Finset.sum_range_succ]

/-- Asymmetric parabolic prefix approximation `(P1_θ)` at common value-horizon scale `M`
    (`0 < θ < 1`, `0 ≤ δ`):
    `|A(k) - k² / (2 θ)| ≤ δ M²` for all `k ≤ mA` and
    `|B(j) - j² / (2 (1 - θ))| ≤ δ M²` for all `j ≤ mB`. -/
@[expose] def AsymParabolicP1 (mA mB M : ℕ) (θ δ : ℝ) (dA dB : ℕ → ℕ) : Prop :=
  0 < θ ∧ θ < 1 ∧ 0 ≤ δ ∧
  (∀ k ≤ mA, |(prefixSum dA k : ℝ) - (k : ℝ) ^ 2 / (2 * θ)| ≤ δ * (M : ℝ) ^ 2) ∧
  (∀ j ≤ mB, |(prefixSum dB j : ℝ) - (j : ℝ) ^ 2 / (2 * (1 - θ))| ≤ δ * (M : ℝ) ^ 2)

/-- Asymmetric distinct positive steps `(P2)` across `dA 0..mA-1` and `dB 0..mB-1`. -/
@[expose] def AsymDistinctPosStepsP2 (mA mB : ℕ) (dA dB : ℕ → ℕ) : Prop :=
  (∀ i < mA, 1 ≤ dA i) ∧
  (∀ j < mB, 1 ≤ dB j) ∧
  (∀ i₁ < mA, ∀ i₂ < mA, dA i₁ = dA i₂ → i₁ = i₂) ∧
  (∀ j₁ < mB, ∀ j₂ < mB, dB j₁ = dB j₂ → j₁ = j₂) ∧
  (∀ i < mA, ∀ j < mB, dA i ≠ dB j)

/-- Combined set of the first `kA` steps from `A` and the first `kB` steps from `B`. -/
@[expose] def asymStepSet (dA dB : ℕ → ℕ) (kA kB : ℕ) : Finset ℕ :=
  (Finset.range kA).image dA ∪ (Finset.range kB).image dB

/-- At `θ = 1/2` and `mA = mB = M = m` (`0 ≤ δ`), `AsymParabolicP1` and `AsymDistinctPosStepsP2`
    coincide identically with symmetric `(P1)` (`|A_k - k²|, |B_k - k²| ≤ δ m²`) and `(P2)`. -/
theorem asymParabolicP1_half_iff (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (dA dB : ℕ → ℕ) :
    (AsymParabolicP1 m m m (1 / 2) δ dA dB ↔
      ∀ k ≤ m,
        |(prefixSum dA k : ℝ) - (k : ℝ) ^ 2| ≤ δ * (m : ℝ) ^ 2 ∧
        |(prefixSum dB k : ℝ) - (k : ℝ) ^ 2| ≤ δ * (m : ℝ) ^ 2) ∧
    (AsymDistinctPosStepsP2 m m dA dB ↔
      (∀ i < m, 1 ≤ dA i) ∧
      (∀ j < m, 1 ≤ dB j) ∧
      (∀ i₁ < m, ∀ i₂ < m, dA i₁ = dA i₂ → i₁ = i₂) ∧
      (∀ j₁ < m, ∀ j₂ < m, dB j₁ = dB j₂ → j₁ = j₂) ∧
      (∀ i < m, ∀ j < m, dA i ≠ dB j)) := by
  have heq1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have heq2 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
  constructor
  · constructor
    · intro h k hk
      have hA := h.2.2.2.1 k hk
      have hB := h.2.2.2.2 k hk
      rw [heq1, div_one] at hA
      rw [heq2, div_one] at hB
      exact ⟨hA, hB⟩
    · intro h
      refine ⟨by norm_num, by norm_num, hδ, fun k hk => ?_, fun j hj => ?_⟩
      · rw [heq1, div_one]; exact (h k hk).1
      · rw [heq2, div_one]; exact (h j hj).2
  · exact Iff.rfl

theorem AsymParabolicP1.symm {mA mB M : ℕ} {θ δ : ℝ} {dA dB : ℕ → ℕ}
    (h : AsymParabolicP1 mA mB M θ δ dA dB) :
    AsymParabolicP1 mB mA M (1 - θ) δ dB dA := by
  rcases h with ⟨hθ0, hθ1, hδ, hA, hB⟩
  refine ⟨by linarith, by linarith, hδ, hB, ?_⟩
  have heq : 1 - (1 - θ) = θ := by ring
  rw [heq]
  exact hA

theorem AsymDistinctPosStepsP2.symm {mA mB : ℕ} {dA dB : ℕ → ℕ}
    (h : AsymDistinctPosStepsP2 mA mB dA dB) :
    AsymDistinctPosStepsP2 mB mA dB dA :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun i hi j hj heq => h.2.2.2.2 j hj i hi heq.symm⟩

theorem asymStepSet_props {mA mB kA kB : ℕ} {dA dB : ℕ → ℕ}
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB) (hkA : kA ≤ mA) (hkB : kB ≤ mB) :
    (asymStepSet dA dB kA kB).card = kA + kB ∧
    0 ∉ asymStepSet dA dB kA kB ∧
    ∑ x ∈ asymStepSet dA dB kA kB, x = prefixSum dA kA + prefixSum dB kB := by
  unfold asymStepSet
  have hdisj : Disjoint ((Finset.range kA).image dA) ((Finset.range kB).image dB) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
    exact hP2.2.2.2.2 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkA)
      j (lt_of_lt_of_le (Finset.mem_range.mp hj) hkB) hEq.symm
  have hinjA : Set.InjOn dA (Finset.range kA) := fun i₁ hi₁ i₂ hi₂ hEq =>
    hP2.2.2.1 i₁ (lt_of_lt_of_le (Finset.mem_range.mp hi₁) hkA)
      i₂ (lt_of_lt_of_le (Finset.mem_range.mp hi₂) hkA) hEq
  have hinjB : Set.InjOn dB (Finset.range kB) := fun j₁ hj₁ j₂ hj₂ hEq =>
    hP2.2.2.2.1 j₁ (lt_of_lt_of_le (Finset.mem_range.mp hj₁) hkB)
      j₂ (lt_of_lt_of_le (Finset.mem_range.mp hj₂) hkB) hEq
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB,
      Finset.card_range, Finset.card_range]
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨fun i hi h0 => ?_, fun j hj h0 => ?_⟩
    · have := hP2.1 i (lt_of_lt_of_le hi hkA); omega
    · have := hP2.2.1 j (lt_of_lt_of_le hj hkB); omega
  · rw [Finset.sum_union hdisj, Finset.sum_image hinjA, Finset.sum_image hinjB,
      prefixSum_eq_sum_range, prefixSum_eq_sum_range]

private lemma two_mul_sum_ge_card_mul_succ_aux (T : Finset ℕ) (hpos : ∀ x ∈ T, 1 ≤ x) :
    T.card * (T.card + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not_mem : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have hpos_s : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hih := ih hpos_s
    have hsub : s ⊆ Finset.Ico 1 a := fun x hx => Finset.mem_Ico.mpr ⟨hpos_s x hx, hmax x hx⟩
    have hcard_le : s.card ≤ a - 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    have ha_ge : s.card + 1 ≤ a := by
      have ha1 : 1 ≤ a := hpos a (Finset.mem_insert_self a s)
      omega
    rw [Finset.card_insert_of_notMem ha_not_mem, Finset.sum_insert ha_not_mem]
    nlinarith

private lemma sum_Icc_one_mul_two (N : ℕ) :
    2 * (∑ j ∈ Finset.Icc 1 N, j) = N * (N + 1) := by
  have hEq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h1 : ∑ j ∈ Finset.Icc 1 N, j = ∑ j ∈ Finset.range (N + 1), j := by
    rw [hEq, Finset.sum_insert (by simp)]; simp
  rw [h1]
  have h2 := Finset.sum_range_id_mul_two (N + 1)
  simp only [Nat.add_sub_cancel] at h2
  linarith

/-- **General `N`-Element Combinatorial Excess Squaring Lemma (odd OR even `N`):**
    For ANY finite set `S ⊂ ℕ` of size `N` (`0 ∉ S`), writing `r = |(S \ {1, …, N})|`,
    `N * (N + 1) + 2 * r² ≤ 2 * ∑_{x ∈ S} x`. -/
theorem distinct_pos_sum_excess_sq_general (S : Finset ℕ) (N : ℕ)
    (hcard : S.card = N) (h0 : 0 ∉ S) :
    N * (N + 1) + 2 * (S \ Finset.Icc 1 N).card ^ 2 ≤ 2 * ∑ x ∈ S, x := by
  set I : Finset ℕ := Finset.Icc 1 N
  set r : ℕ := (S \ I).card
  have hI_sum : 2 * ∑ j ∈ I, j = N * (N + 1) := sum_Icc_one_mul_two N
  have hcard_miss : (I \ S).card = r := by
    have hIcard : I.card = N := by simp [I]
    have h1 : (S ∩ I).card + (S \ I).card = S.card := Finset.card_inter_add_card_sdiff S I
    have h2 : (I ∩ S).card + (I \ S).card = I.card := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm] at h2
    omega
  have hid := distinct_pos_sum_excess_identity S N hcard h0
  let T₁ : Finset ℕ := (S \ I).image (fun x => x - N)
  have hT₁_inj : Set.InjOn (fun x => x - N) ((S \ I : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := Finset.mem_coe.mp hx
    have hy' := Finset.mem_coe.mp hy
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx').1
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hx').2
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy').1
    have hyI : y ∉ I := (Finset.mem_sdiff.mp hy').2
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyS)
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hxI hyI
    omega
  have hT₁_card : T₁.card = r := Finset.card_image_of_injOn hT₁_inj
  have hT₁_pos : ∀ y ∈ T₁, 1 ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hxI
    omega
  have hT₁_sum : ∑ y ∈ T₁, y = ∑ x ∈ S \ I, (x - N) := Finset.sum_image hT₁_inj
  have hT₁_lb : r * (r + 1) ≤ 2 * ∑ x ∈ S \ I, (x - N) := by
    rw [← hT₁_sum, ← hT₁_card]
    exact two_mul_sum_ge_card_mul_succ_aux T₁ hT₁_pos
  let T₂ : Finset ℕ := (I \ S).image (fun j => N - j + 1)
  have hT₂_inj : Set.InjOn (fun j => N - j + 1) ((I \ S : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have haI : a ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1).2
    have hbI : b ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1).2
    omega
  have hT₂_card : T₂.card = r := by rw [Finset.card_image_of_injOn hT₂_inj, hcard_miss]
  have hT₂_pos : ∀ y ∈ T₂, 1 ≤ y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩; omega
  have hT₂_sum : ∑ y ∈ T₂, y = (∑ j ∈ I \ S, (N - j)) + r := by
    rw [Finset.sum_image hT₂_inj, Finset.sum_add_distrib]; simp [hcard_miss]
  have hT₂_lb : r * (r + 1) ≤ 2 * ((∑ j ∈ I \ S, (N - j)) + r) := by
    rw [← hT₂_sum, ← hT₂_card]
    exact two_mul_sum_ge_card_mul_succ_aux T₂ hT₂_pos
  change N * (N + 1) + 2 * r ^ 2 ≤ 2 * ∑ x ∈ S, x
  nlinarith

/-- **General `N`-Element Quantitative Excess Lemma (odd OR even `N`):**
    Every `x ∈ S` with `x > N + E` and every `j ∈ {1, …, N} \ S` with `j < N - E` (`E ≥ 0`)
    contributes at least `E` to `(∑_{x ∈ S} x) - N(N + 1)/2`. -/
theorem distinct_pos_sum_excess_quantitative_general (S : Finset ℕ) (N : ℕ) (E : ℝ)
    (hcard : S.card = N) (h0 : 0 ∉ S) (_hE : 0 ≤ E) :
    E * ((((S.filter (fun x : ℕ => (N : ℝ) + E < (x : ℝ))).card +
      ((Finset.Icc 1 N \ S).filter (fun j : ℕ => (j : ℝ) < (N : ℝ) - E)).card : ℕ) : ℝ)) ≤
      ((∑ x ∈ S, x : ℕ) : ℝ) - (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  set I : Finset ℕ := Finset.Icc 1 N
  set Over : Finset ℕ := S.filter (fun x : ℕ => (N : ℝ) + E < (x : ℝ))
  set Under : Finset ℕ := (I \ S).filter (fun j : ℕ => (j : ℝ) < (N : ℝ) - E)
  have hI_sumR : ((∑ j ∈ I, j : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have h2 : 2 * ((∑ j ∈ I, j : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
      exact_mod_cast sum_Icc_one_mul_two N
    linarith
  have hid := distinct_pos_sum_excess_identity S N hcard h0
  have hidR : ((∑ x ∈ S, x : ℕ) : ℝ) =
      (N : ℝ) * ((N : ℝ) + 1) / 2 +
      ((∑ x ∈ S \ I, (x - N) : ℕ) : ℝ) +
      ((∑ j ∈ I \ S, (N - j) : ℕ) : ℝ) := by
    have hcast : ((∑ x ∈ S, x : ℕ) : ℝ) =
        ((∑ j ∈ I, j : ℕ) : ℝ) +
        ((∑ x ∈ S \ I, (x - N) : ℕ) : ℝ) +
        ((∑ j ∈ I \ S, (N - j) : ℕ) : ℝ) := by exact_mod_cast hid
    linarith
  have hOver_sub : Over ⊆ S \ I := by
    intro x hx
    simp only [Over, Finset.mem_filter] at hx
    refine Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩
    simp only [I, Finset.mem_Icc, not_and_or, not_le]
    right
    have hxgt : (N : ℝ) < (x : ℝ) := by linarith [hx.2]
    exact_mod_cast hxgt
  have hOver_sum : E * (Over.card : ℝ) ≤ ((∑ x ∈ S \ I, (x - N) : ℕ) : ℝ) := by
    have h1 : E * (Over.card : ℝ) = ∑ _ ∈ Over, E := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Nat.cast_sum]
    calc ∑ _ ∈ Over, E
        ≤ ∑ x ∈ Over, ((x - N : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hgt : (N : ℝ) + E < (x : ℝ) := (Finset.mem_filter.mp hx).2
          have hNle : N ≤ x := by
            have : (N : ℝ) ≤ (x : ℝ) := by linarith
            exact_mod_cast this
          rw [Nat.cast_sub hNle]; linarith
      _ ≤ ∑ x ∈ S \ I, ((x - N : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hOver_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hUnder_sub : Under ⊆ I \ S := Finset.filter_subset _ _
  have hUnder_sum : E * (Under.card : ℝ) ≤ ((∑ j ∈ I \ S, (N - j) : ℕ) : ℝ) := by
    have h1 : E * (Under.card : ℝ) = ∑ _ ∈ Under, E := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Nat.cast_sum]
    calc ∑ _ ∈ Under, E
        ≤ ∑ j ∈ Under, ((N - j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjI : j ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1
          have hjle : j ≤ N := (Finset.mem_Icc.mp hjI).2
          have hlt : (j : ℝ) < (N : ℝ) - E := (Finset.mem_filter.mp hj).2
          rw [Nat.cast_sub hjle]; linarith
      _ ≤ ∑ j ∈ I \ S, ((N - j : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUnder_sub (fun _ _ _ => Nat.cast_nonneg _)
  change E * (((Over.card + Under.card : ℕ) : ℝ)) ≤
      ((∑ x ∈ S, x : ℕ) : ℝ) - (N : ℝ) * ((N : ℝ) + 1) / 2
  rw [Nat.cast_add]
  linarith

/-- **Asymmetric Theorem 1.1 (General `(kA, kB)` Form) — Step-Set Rigidity under `(P1_θ) + (P2)`:**
    For EVERY `kA ≤ mA` and `kB ≤ mB`, writing `N = kA + kB` and
    `r = |(asymStepSet dA dB kA kB) \ {1, …, N}|`,
    `(N : ℝ) / 2 + (r : ℝ)² ≤ ((1 - θ) * kA - θ * kB)² / (2 * θ * (1 - θ)) + 2 * δ * M²`. -/
theorem asym_step_set_rigidity (mA mB M kA kB : ℕ) (θ δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hkA : kA ≤ mA) (hkB : kB ≤ mB) :
    let r : ℕ := (asymStepSet dA dB kA kB \ Finset.Icc 1 (kA + kB)).card
    ((kA + kB : ℕ) : ℝ) / 2 + (r : ℝ) ^ 2 ≤
      ((1 - θ) * (kA : ℝ) - θ * (kB : ℝ)) ^ 2 / (2 * θ * (1 - θ)) +
      2 * δ * (M : ℝ) ^ 2 := by
  intro r
  obtain ⟨hcard, h0, hsum⟩ := asymStepSet_props hP2 hkA hkB
  have hsq := distinct_pos_sum_excess_sq_general (asymStepSet dA dB kA kB) (kA + kB) hcard h0
  rw [hsum] at hsq
  have hsqR : ((kA + kB : ℕ) : ℝ) * (((kA + kB : ℕ) : ℝ) + 1) + 2 * (r : ℝ) ^ 2 ≤
      2 * ((prefixSum dA kA : ℝ) + (prefixSum dB kB : ℝ)) := by
    exact_mod_cast hsq
  have hA : (prefixSum dA kA : ℝ) ≤ (kA : ℝ) ^ 2 / (2 * θ) + δ * (M : ℝ) ^ 2 := by
    linarith [(abs_le.mp (hP1.2.2.2.1 kA hkA)).2]
  have hB : (prefixSum dB kB : ℝ) ≤ (kB : ℝ) ^ 2 / (2 * (1 - θ)) + δ * (M : ℝ) ^ 2 := by
    linarith [(abs_le.mp (hP1.2.2.2.2 kB hkB)).2]
  have hid := (parabolic_wing_top45_asymmetric_threshold
    (αA := (kA : ℝ)) (αB := (kB : ℝ)) (θ := θ) (w := 0) (c0 := 0)).2.1 hP1.1 hP1.2.1
  have hcast : ((kA + kB : ℕ) : ℝ) = (kA : ℝ) + (kB : ℝ) := by push_cast; rfl
  rw [hcast] at hsqR ⊢
  linarith

/-- **Asymmetric Theorem 1.1 (Value-Matched Horizon `kA = ⌊θ H⌋, kB = H - ⌊θ H⌋`):**
    At ANY integer step-value horizon `H` with `⌊θ H⌋ ≤ mA` and `H - ⌊θ H⌋ ≤ mB`,
    `r² ≤ 2 δ M² + 1 / (2 θ (1 - θ))` and `r ≤ √(2 δ M² + 1 / (2 θ (1 - θ)))`. -/
theorem asym_step_set_rigidity_matched (mA mB M H : ℕ) (θ δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hkA : Nat.floor (θ * (H : ℝ)) ≤ mA)
    (hkB : H - Nat.floor (θ * (H : ℝ)) ≤ mB) :
    let kA : ℕ := Nat.floor (θ * (H : ℝ))
    let kB : ℕ := H - kA
    let r : ℕ := (asymStepSet dA dB kA kB \ Finset.Icc 1 H).card
    (r : ℝ) ^ 2 ≤ 2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ)) ∧
    (r : ℝ) ≤ Real.sqrt (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) := by
  intro kA kB r
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have hkA_le_H : kA ≤ H := by
    dsimp only [kA]
    have hle : θ * (H : ℝ) ≤ (H : ℝ) := by
      have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      nlinarith
    exact le_trans (Nat.floor_mono hle) (by simp)
  have hsum_H : kA + kB = H := by dsimp only [kB]; omega
  have hgen := asym_step_set_rigidity mA mB M kA kB θ δ dA dB hP1 hP2 hkA hkB
  dsimp only at hgen
  rw [hsum_H] at hgen
  have hfl_le : (kA : ℝ) ≤ θ * (H : ℝ) :=
    Nat.floor_le (by positivity)
  have hfl_gt : θ * (H : ℝ) - 1 < (kA : ℝ) :=
    Nat.sub_one_lt_floor (θ * (H : ℝ))
  have hkB_cast : (kB : ℝ) = (H : ℝ) - (kA : ℝ) := by
    dsimp only [kB]; exact Nat.cast_sub hkA_le_H
  have hdiff_eq : (1 - θ) * (kA : ℝ) - θ * (kB : ℝ) = (kA : ℝ) - θ * (H : ℝ) := by
    rw [hkB_cast]; ring
  have hdiff_sq : ((1 - θ) * (kA : ℝ) - θ * (kB : ℝ)) ^ 2 ≤ 1 := by
    rw [hdiff_eq]; nlinarith
  have hden_pos : 0 < 2 * θ * (1 - θ) := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hdiv_le : ((1 - θ) * (kA : ℝ) - θ * (kB : ℝ)) ^ 2 / (2 * θ * (1 - θ)) ≤
      1 / (2 * θ * (1 - θ)) :=
    div_le_div_of_nonneg_right hdiff_sq (le_of_lt hden_pos)
  have hH_nonneg : (0 : ℝ) ≤ (H : ℝ) / 2 := by positivity
  have hr2 : (r : ℝ) ^ 2 ≤ 2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ)) := by
    change ((asymStepSet dA dB kA kB \ Finset.Icc 1 H).card : ℝ) ^ 2 ≤ _
    linarith
  refine ⟨hr2, ?_⟩
  have hrhs_pos : 0 ≤ 2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ)) := by
    have := hP1.2.2.1; positivity
  rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) r)]
  exact Real.sqrt_le_sqrt hr2

private lemma floor_mul_le_self {θ : ℝ} (hθ1 : θ < 1) (n : ℕ) :
    Nat.floor (θ * (n : ℝ)) ≤ n := by
  have hle : θ * (n : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact le_trans (Nat.floor_mono hle) (by rw [Nat.floor_natCast])

private lemma sub_floor_mul_step {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    n - Nat.floor (θ * (n : ℝ)) ≤ (n + 1) - Nat.floor (θ * ((n + 1 : ℕ) : ℝ)) := by
  have hstep : Nat.floor (θ * ((n + 1 : ℕ) : ℝ)) ≤ Nat.floor (θ * (n : ℝ)) + 1 := by
    have hlt : θ * ((n + 1 : ℕ) : ℝ) < (Nat.floor (θ * (n : ℝ)) : ℝ) + 2 := by
      have hgt := Nat.lt_floor_add_one (θ * (n : ℝ))
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hfl_lt : Nat.floor (θ * ((n + 1 : ℕ) : ℝ)) < Nat.floor (θ * (n : ℝ)) + 2 := by
      by_contra hge
      push Not at hge
      have hgeR : ((Nat.floor (θ * (n : ℝ)) + 2 : ℕ) : ℝ) ≤ θ * ((n + 1 : ℕ) : ℝ) :=
        le_trans (by exact_mod_cast hge) (Nat.floor_le (by positivity))
      rw [Nat.cast_add, Nat.cast_ofNat] at hgeR
      linarith
    omega
  have hle1 : Nat.floor (θ * (n : ℝ)) ≤ n := floor_mul_le_self hθ1 n
  omega

private lemma matched_kA_kB_mono {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {H₁ H₂ : ℕ}
    (hH : H₁ ≤ H₂) :
    Nat.floor (θ * (H₁ : ℝ)) ≤ Nat.floor (θ * (H₂ : ℝ)) ∧
    H₁ - Nat.floor (θ * (H₁ : ℝ)) ≤ H₂ - Nat.floor (θ * (H₂ : ℝ)) := by
  have hH_cast : (H₁ : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hH_cast (le_of_lt hθ0)), ?_⟩
  have haux : ∀ d : ℕ,
      H₁ - Nat.floor (θ * (H₁ : ℝ)) ≤
        (H₁ + d) - Nat.floor (θ * ((H₁ + d : ℕ) : ℝ)) := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact le_trans ih (sub_floor_mul_step hθ0 hθ1 (H₁ + k))
  simpa only [Nat.add_sub_of_le hH] using haux (H₂ - H₁)

/-- **Asymmetric Theorem 1.2 (Parametric Form) — Pointwise Step Rigidity under `(P1_θ) + (P2)`:**
    For any value-horizon `H_max`, checkpoint count `K ≥ 1`, and threshold `E > 0` with
    `kA_max = ⌊θ H_max⌋ ≤ mA` and `kB_max = H_max - kA_max ≤ mB`, there exist exceptional sets
    `B_bad_A ⊆ range kA_max`, `B_bad_B ⊆ range kB_max` with
    - `|B_bad_A| + |B_bad_B| ≤ K * (2 δ M² + 1 / (2 θ (1 - θ))) / E`,
    - `|dA i - i / θ| ≤ ⌈H_max / K⌉ + 1 / θ + E` for all `i < kA_max` outside `B_bad_A`,
    - `|dB j - j / (1 - θ)| ≤ ⌈H_max / K⌉ + E` for all `j < kB_max` outside `B_bad_B`. -/
theorem asym_pointwise_step_rigidity_parametric (mA mB M H_max K : ℕ) (θ δ E : ℝ)
    (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB)
    (hK : 1 ≤ K) (hE : 0 < E) :
    let kA_max : ℕ := Nat.floor (θ * (H_max : ℝ))
    let kB_max : ℕ := H_max - kA_max
    ∃ B_bad_A B_bad_B : Finset ℕ,
      B_bad_A ⊆ Finset.range kA_max ∧
      B_bad_B ⊆ Finset.range kB_max ∧
      ((B_bad_A.card + B_bad_B.card : ℕ) : ℝ) ≤
        (K : ℝ) * (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) / E ∧
      (∀ i < kA_max, i ∉ B_bad_A →
        |(dA i : ℝ) - (i : ℝ) / θ| ≤
          (((H_max + K - 1) / K : ℕ) : ℝ) + 1 / θ + E) ∧
      (∀ j < kB_max, j ∉ B_bad_B →
        |(dB j : ℝ) - (j : ℝ) / (1 - θ)| ≤
          (((H_max + K - 1) / K : ℕ) : ℝ) + E) := by
  intro kA_max kB_max
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have h1mθ : 0 < 1 - θ := by linarith
  let H : ℕ → ℕ := fun r => (r * H_max) / K
  let kA : ℕ → ℕ := fun r => Nat.floor (θ * (H r : ℝ))
  let kB : ℕ → ℕ := fun r => H r - kA r
  let S : ℕ → Finset ℕ := fun r => asymStepSet dA dB (kA r) (kB r)
  let Over : ℕ → Finset ℕ := fun r =>
    (S r).filter (fun x : ℕ => (H r : ℝ) + E < (x : ℝ))
  let Under : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 (H r) \ S r).filter (fun j : ℕ => (j : ℝ) < (H r : ℝ) - E)
  let V_bad : Finset ℕ := (Finset.Icc 1 K).biUnion (fun r => Over r ∪ Under r)
  let B_bad_A : Finset ℕ := (Finset.range kA_max).filter (fun i => dA i ∈ V_bad)
  let B_bad_B : Finset ℕ := (Finset.range kB_max).filter (fun j => dB j ∈ V_bad)
  have hH_le : ∀ r ≤ K, H r ≤ H_max := fun r hr =>
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right H_max hr)
  have hH_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → H r₁ ≤ H r₂ := fun hr =>
    Nat.div_le_div_right (Nat.mul_le_mul_right H_max hr)
  have hH_zero : H 0 = 0 := by simp [H]
  have hH_K : H K = H_max := Nat.mul_div_cancel_left H_max hK
  have hkA_le_H : ∀ r, kA r ≤ H r := by
    intro r
    dsimp only [kA]
    have : θ * (H r : ℝ) ≤ (H r : ℝ) := by
      have : (0 : ℝ) ≤ (H r : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans (Nat.floor_mono this) (by simp)
  have hkA_le_mA : ∀ r ≤ K, kA r ≤ mA := fun r hr =>
    le_trans (matched_kA_kB_mono hθ0 hθ1 (hH_le r hr)).1 hkA_max
  have hkB_le_mB : ∀ r ≤ K, kB r ≤ mB := fun r hr =>
    le_trans (matched_kA_kB_mono hθ0 hθ1 (hH_le r hr)).2 hkB_max
  have hH_gap : ∀ r < K, H (r + 1) - H r ≤ (H_max + K - 1) / K := by
    intro r _
    dsimp only [H]
    have h1 : (r + 1) * H_max = r * H_max + H_max := by ring
    rw [h1]
    have hrem1 : r * H_max = K * (r * H_max / K) + r * H_max % K :=
      (Nat.div_add_mod (r * H_max) K).symm
    have hmod : r * H_max % K < K := Nat.mod_lt _ hK
    have hbound : r * H_max + H_max ≤ K * (r * H_max / K) + (H_max + K - 1) := by omega
    have hdiv_le : (r * H_max + H_max) / K ≤ (K * (r * H_max / K) + (H_max + K - 1)) / K :=
      Nat.div_le_div_right hbound
    rw [Nat.mul_add_div hK] at hdiv_le
    exact Nat.sub_le_of_le_add (le_trans hdiv_le (le_of_eq (add_comm _ _)))
  -- Bound B_bad_A.card + B_bad_B.card ≤ V_bad.card
  have hcard_le_V : B_bad_A.card + B_bad_B.card ≤ V_bad.card := by
    have himgA : B_bad_A.image dA ⊆ V_bad := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have himgB : B_bad_B.image dB ⊆ V_bad := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    have hdisj : Disjoint (B_bad_A.image dA) (B_bad_B.image dB) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
      exact hP2.2.2.2.2
        i (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hkA_max)
        j (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hkB_max) hEq.symm
    have hcA : (B_bad_A.image dA).card = B_bad_A.card := by
      refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hEq => ?_
      exact hP2.2.2.1
        i₁ (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1) hkA_max)
        i₂ (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1) hkA_max) hEq
    have hcB : (B_bad_B.image dB).card = B_bad_B.card := by
      refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ hEq => ?_
      exact hP2.2.2.2.1
        j₁ (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1) hkB_max)
        j₂ (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1) hkB_max) hEq
    calc B_bad_A.card + B_bad_B.card
        = (B_bad_A.image dA).card + (B_bad_B.image dB).card := by rw [hcA, hcB]
      _ = (B_bad_A.image dA ∪ B_bad_B.image dB).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ V_bad.card := Finset.card_le_card (Finset.union_subset himgA himgB)
  have hper_r : ∀ r ∈ Finset.Icc 1 K,
      E * (((Over r ∪ Under r).card : ℕ) : ℝ) ≤
        2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ)) := by
    intro r hr
    have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
    obtain ⟨hScard, hS0, hSsum⟩ := asymStepSet_props hP2 (hkA_le_mA r hrK) (hkB_le_mB r hrK)
    have hsum_Hr : kA r + kB r = H r := by
      have := hkA_le_H r; dsimp only [kB]; omega
    rw [hsum_Hr] at hScard
    have hq := distinct_pos_sum_excess_quantitative_general (S r) (H r) E hScard hS0 (le_of_lt hE)
    rw [hSsum] at hq
    have hA : (prefixSum dA (kA r) : ℝ) ≤ (kA r : ℝ) ^ 2 / (2 * θ) + δ * (M : ℝ) ^ 2 := by
      linarith [(abs_le.mp (hP1.2.2.2.1 (kA r) (hkA_le_mA r hrK))).2]
    have hB : (prefixSum dB (kB r) : ℝ) ≤ (kB r : ℝ) ^ 2 / (2 * (1 - θ)) + δ * (M : ℝ) ^ 2 := by
      linarith [(abs_le.mp (hP1.2.2.2.2 (kB r) (hkB_le_mB r hrK))).2]
    have hid := (parabolic_wing_top45_asymmetric_threshold
      (αA := (kA r : ℝ)) (αB := (kB r : ℝ)) (θ := θ) (w := 0) (c0 := 0)).2.1 hθ0 hθ1
    have hkB_cast : (kB r : ℝ) = (H r : ℝ) - (kA r : ℝ) :=
      Nat.cast_sub (hkA_le_H r)
    have hsum_castR : (kA r : ℝ) + (kB r : ℝ) = (H r : ℝ) := by rw [hkB_cast]; ring
    rw [hsum_castR] at hid
    have hfl_le : (kA r : ℝ) ≤ θ * (H r : ℝ) := Nat.floor_le (by positivity)
    have hfl_gt : θ * (H r : ℝ) - 1 < (kA r : ℝ) := Nat.sub_one_lt_floor _
    have hdiff_sq : ((1 - θ) * (kA r : ℝ) - θ * (kB r : ℝ)) ^ 2 ≤ 1 := by
      have : (1 - θ) * (kA r : ℝ) - θ * (kB r : ℝ) = (kA r : ℝ) - θ * (H r : ℝ) := by
        rw [hkB_cast]; ring
      rw [this]; nlinarith
    have hden_pos : 0 < 2 * θ * (1 - θ) := by positivity
    have hdiv_le : ((1 - θ) * (kA r : ℝ) - θ * (kB r : ℝ)) ^ 2 / (2 * θ * (1 - θ)) ≤
        1 / (2 * θ * (1 - θ)) :=
      div_le_div_of_nonneg_right hdiff_sq (le_of_lt hden_pos)
    have hcard_uR : (((Over r ∪ Under r).card : ℕ) : ℝ) ≤
        (((Over r).card + (Under r).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_union_le (Over r) (Under r)
    have h1 : E * (((Over r ∪ Under r).card : ℕ) : ℝ) ≤
        E * (((Over r).card + (Under r).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_uR (le_of_lt hE)
    have hsum_ab : ((prefixSum dA (kA r) + prefixSum dB (kB r) : ℕ) : ℝ) =
        (prefixSum dA (kA r) : ℝ) + (prefixSum dB (kB r) : ℝ) := by push_cast; rfl
    rw [hsum_ab] at hq
    have hHr0 : (0 : ℝ) ≤ (H r : ℝ) := Nat.cast_nonneg _
    dsimp only [Over, Under] at h1 ⊢
    nlinarith
  have hV_bound : ((V_bad.card : ℕ) : ℝ) ≤
      (K : ℝ) * (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) / E := by
    have h1R : (V_bad.card : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 K, (((Over r ∪ Under r).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        V_bad.card ≤ ∑ r ∈ Finset.Icc 1 K, (Over r ∪ Under r).card)
    have hmul : E * (V_bad.card : ℝ) ≤
        (K : ℝ) * (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) := by
      calc E * (V_bad.card : ℝ)
          ≤ E * ∑ r ∈ Finset.Icc 1 K, (((Over r ∪ Under r).card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1R (le_of_lt hE)
        _ = ∑ r ∈ Finset.Icc 1 K, E * (((Over r ∪ Under r).card : ℕ) : ℝ) := Finset.mul_sum ..
        _ ≤ ∑ _ ∈ Finset.Icc 1 K, (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) :=
            Finset.sum_le_sum hper_r
        _ = (K : ℝ) * (2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ))) := by simp; ring
    exact (le_div_iff₀' hE).mpr hmul
  -- Checkpoint interval locator for any nondecreasing sequence f : ℕ → ℕ with f 0 = 0
  have hloc_gen : ∀ (f : ℕ → ℕ), f 0 = 0 →
      (∀ r₁ r₂, r₁ ≤ r₂ → f r₁ ≤ f r₂) →
      ∀ idx < f K, ∃ r < K, f r ≤ idx ∧ idx < f (r + 1) := by
    intro f hf0 hmono idx hidx
    have hne : ((Finset.range K).filter (fun r => f r ≤ idx)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, by rw [hf0]; exact Nat.zero_le _⟩⟩
    let r := ((Finset.range K).filter (fun r => f r ≤ idx)).max' hne
    have hr_mem := Finset.max'_mem _ hne
    have hrK : r < K := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    have hfri : f r ≤ idx := (Finset.mem_filter.mp hr_mem).2
    refine ⟨r, hrK, hfri, ?_⟩
    by_contra hnot
    push Not at hnot
    by_cases hlast : r + 1 = K
    · rw [hlast] at hnot; omega
    · have hr1K : r + 1 < K := by omega
      have hmem1 : r + 1 ∈ (Finset.range K).filter (fun r => f r ≤ idx) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1K, hnot⟩
      have := Finset.le_max' _ (r + 1) hmem1
      omega
  -- Shared interval step sandwich: x ∈ [H r - E, H (r + 1) + E] when x ∉ V_bad
  have hstep_sandwich : ∀ (r : ℕ) (hrK : r < K) (x : ℕ),
      x ∈ S (r + 1) → x ∉ S r → 1 ≤ x → x ∉ V_bad →
      (H r : ℝ) - E ≤ (x : ℝ) ∧ (x : ℝ) ≤ (H (r + 1) : ℝ) + E := by
    intro r hrK x hin hout hx1 hxnot
    have hupper : (x : ℝ) ≤ (H (r + 1) : ℝ) + E := by
      by_contra hgt
      push Not at hgt
      apply hxnot
      exact Finset.mem_biUnion.mpr ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, by simpa using hgt⟩)⟩
    have hlower : (H r : ℝ) - E ≤ (x : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0; rw [hH_zero]; simp only [Nat.cast_zero]
        have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
        linarith
      · by_contra hlt
        push Not at hlt
        have hx_le : x ≤ H r := by
          have : (x : ℝ) ≤ (H r : ℝ) := by linarith
          exact_mod_cast this
        apply hxnot
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx_le⟩, hout⟩,
              by simpa using hlt⟩)⟩
    exact ⟨hlower, hupper⟩
  refine ⟨B_bad_A, B_bad_B, Finset.filter_subset _ _, Finset.filter_subset _ _,
    le_trans (by exact_mod_cast hcard_le_V) hV_bound, ?_, ?_⟩
  · -- Side A pointwise bound
    intro i hi hnot
    have hkA0 : kA 0 = 0 := by simp [kA, hH_zero]
    have hkAK : kA K = kA_max := by simp [kA, hH_K, kA_max]
    have hkA_mono : ∀ r₁ r₂, r₁ ≤ r₂ → kA r₁ ≤ kA r₂ := fun r₁ r₂ hr =>
      (matched_kA_kB_mono hθ0 hθ1 (hH_mono hr)).1
    rw [← hkAK] at hi
    rcases hloc_gen kA hkA0 hkA_mono i hi with ⟨r, hrK, hlo_i, hhi_i⟩
    have hi_mA : i < mA := lt_of_lt_of_le (by rw [hkAK] at hi; exact hi) hkA_max
    have hxnot : dA i ∉ V_bad := fun hm =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hkAK]; exact hi), hm⟩)
    have hin : dA i ∈ S (r + 1) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem dA (Finset.mem_range.mpr hhi_i))
    have hout : dA i ∉ S r := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmA | hmB
      · rcases Finset.mem_image.mp hmA with ⟨i', hi', hEq⟩
        have hi'mA : i' < mA := lt_of_lt_of_le (Finset.mem_range.mp hi') (hkA_le_mA r (by omega))
        have := hP2.2.2.1 i' hi'mA i hi_mA hEq
        have := Finset.mem_range.mp hi'
        omega
      · rcases Finset.mem_image.mp hmB with ⟨j', hj', hEq⟩
        have hj'mB : j' < mB := lt_of_lt_of_le (Finset.mem_range.mp hj') (hkB_le_mB r (by omega))
        exact hP2.2.2.2.2 i hi_mA j' hj'mB hEq.symm
    obtain ⟨hL, hU⟩ := hstep_sandwich r hrK (dA i) hin hout (hP2.1 i hi_mA) hxnot
    have hgapR : (H (r + 1) : ℝ) - (H r : ℝ) ≤ (((H_max + K - 1) / K : ℕ) : ℝ) := by
      have hle : H r ≤ H (r + 1) := hH_mono (by omega)
      have hsub : ((H (r + 1) - H r : ℕ) : ℝ) ≤ (((H_max + K - 1) / K : ℕ) : ℝ) := by
        exact_mod_cast hH_gap r hrK
      rwa [Nat.cast_sub hle] at hsub
    -- Compare i / θ with H r and H (r + 1)
    have hi_ge : θ * (H r : ℝ) - 1 < (i : ℝ) :=
      lt_of_lt_of_le (Nat.sub_one_lt_floor _) (by exact_mod_cast hlo_i)
    have hi_le : (i : ℝ) ≤ θ * (H (r + 1) : ℝ) :=
      le_trans (by exact_mod_cast le_of_lt hhi_i) (Nat.floor_le (by positivity))
    have hdiv_lo : (H r : ℝ) - 1 / θ < (i : ℝ) / θ := by
      rw [lt_div_iff₀ hθ0]
      have heq : ((H r : ℝ) - 1 / θ) * θ = θ * (H r : ℝ) - 1 := by
        have : θ ≠ 0 := ne_of_gt hθ0
        field_simp
      linarith
    have hdiv_hi : (i : ℝ) / θ ≤ (H (r + 1) : ℝ) := (div_le_iff₀' hθ0).mpr hi_le
    have h1θ_pos : 0 < 1 / θ := by positivity
    rw [abs_le]
    constructor <;> linarith
  · -- Side B pointwise bound
    intro j hj hnot
    have hkB0 : kB 0 = 0 := by simp [kB, kA, hH_zero]
    have hkBK : kB K = kB_max := by simp [kB, kA, hH_K, kB_max, kA_max]
    have hkB_mono : ∀ r₁ r₂, r₁ ≤ r₂ → kB r₁ ≤ kB r₂ := fun r₁ r₂ hr =>
      (matched_kA_kB_mono hθ0 hθ1 (hH_mono hr)).2
    rw [← hkBK] at hj
    rcases hloc_gen kB hkB0 hkB_mono j hj with ⟨r, hrK, hlo_j, hhi_j⟩
    have hj_mB : j < mB := lt_of_lt_of_le (by rw [hkBK] at hj; exact hj) hkB_max
    have hxnot : dB j ∉ V_bad := fun hm =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hkBK]; exact hj), hm⟩)
    have hin : dB j ∈ S (r + 1) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem dB (Finset.mem_range.mpr hhi_j))
    have hout : dB j ∉ S r := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmA | hmB
      · rcases Finset.mem_image.mp hmA with ⟨i', hi', hEq⟩
        have hi'mA : i' < mA := lt_of_lt_of_le (Finset.mem_range.mp hi') (hkA_le_mA r (by omega))
        exact hP2.2.2.2.2 i' hi'mA j hj_mB hEq
      · rcases Finset.mem_image.mp hmB with ⟨j', hj', hEq⟩
        have hj'mB : j' < mB := lt_of_lt_of_le (Finset.mem_range.mp hj') (hkB_le_mB r (by omega))
        have := hP2.2.2.2.1 j' hj'mB j hj_mB hEq
        have := Finset.mem_range.mp hj'
        omega
    obtain ⟨hL, hU⟩ := hstep_sandwich r hrK (dB j) hin hout (hP2.2.1 j hj_mB) hxnot
    have hgapR : (H (r + 1) : ℝ) - (H r : ℝ) ≤ (((H_max + K - 1) / K : ℕ) : ℝ) := by
      have hle : H r ≤ H (r + 1) := hH_mono (by omega)
      have hsub : ((H (r + 1) - H r : ℕ) : ℝ) ≤ (((H_max + K - 1) / K : ℕ) : ℝ) := by
        exact_mod_cast hH_gap r hrK
      rwa [Nat.cast_sub hle] at hsub
    -- Compare j / (1 - θ) with H r and H (r + 1)
    have hkBr_cast : (kB r : ℝ) = (H r : ℝ) - (kA r : ℝ) := Nat.cast_sub (hkA_le_H r)
    have hkBr1_cast : (kB (r + 1) : ℝ) = (H (r + 1) : ℝ) - (kA (r + 1) : ℝ) :=
      Nat.cast_sub (hkA_le_H (r + 1))
    have hj_ge : (1 - θ) * (H r : ℝ) ≤ (j : ℝ) := by
      have h1 : (kA r : ℝ) ≤ θ * (H r : ℝ) := Nat.floor_le (by positivity)
      have h2 : (kB r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo_j
      linarith
    have hj_lt : (j : ℝ) < (1 - θ) * (H (r + 1) : ℝ) := by
      have h1 : θ * (H (r + 1) : ℝ) - 1 < (kA (r + 1) : ℝ) := Nat.sub_one_lt_floor _
      have h2 : j + 1 ≤ kB (r + 1) := hhi_j
      have h2R : (j : ℝ) + 1 ≤ (kB (r + 1) : ℝ) := by exact_mod_cast h2
      linarith
    have hdiv_lo : (H r : ℝ) ≤ (j : ℝ) / (1 - θ) := (le_div_iff₀' h1mθ).mpr hj_ge
    have hdiv_hi : (j : ℝ) / (1 - θ) < (H (r + 1) : ℝ) := (div_lt_iff₀' h1mθ).mpr hj_lt
    rw [abs_le]
    constructor <;> linarith

/-- **Asymmetric Theorem 1.2 (`ε = (δ + 1/(4 θ (1 - θ) M²))^(1/3)` Form) — Pointwise Step Rigidity:**
    For EVERY `M ≥ 1`, `H_max ≤ 2 * M`, and `θ ∈ (0, 1)` under `(P1_θ) + (P2)`, setting
    `ε = (δ + 1 / (4 θ (1 - θ) M²)) ^ (1/3)` (`= O_θ(δ^{1/3} + M^{-2/3})`), there exist exceptional
    index sets `B_bad_A, B_bad_B` with `|B_bad_A| + |B_bad_B| ≤ 2 ε M` outside which
    `|dA i - i / θ| ≤ 4 ε M + 1 + 1 / θ` and `|dB j - j / (1 - θ)| ≤ 4 ε M + 1`. -/
theorem asym_pointwise_step_rigidity (mA mB M H_max : ℕ) (θ δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hM : 1 ≤ M) (hH : H_max ≤ 2 * M)
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB) :
    let kA_max : ℕ := Nat.floor (θ * (H_max : ℝ))
    let kB_max : ℕ := H_max - kA_max
    let ε : ℝ := (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ)
    ∃ B_bad_A B_bad_B : Finset ℕ,
      B_bad_A ⊆ Finset.range kA_max ∧
      B_bad_B ⊆ Finset.range kB_max ∧
      ((B_bad_A.card + B_bad_B.card : ℕ) : ℝ) ≤ 2 * ε * (M : ℝ) ∧
      (∀ i < kA_max, i ∉ B_bad_A →
        |(dA i : ℝ) - (i : ℝ) / θ| ≤ 4 * ε * (M : ℝ) + 1 + 1 / θ) ∧
      (∀ j < kB_max, j ∉ B_bad_B →
        |(dB j : ℝ) - (j : ℝ) / (1 - θ)| ≤ 4 * ε * (M : ℝ) + 1) := by
  intro kA_max kB_max ε
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have hδ0 := hP1.2.2.1
  have h1mθ : 0 < 1 - θ := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set δ_eff : ℝ := δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)
  have hδeff_pos : 0 < δ_eff := by dsimp only [δ_eff]; positivity
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hδeff_pos _
  have hε3 : ε ^ 3 = δ_eff := by
    dsimp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδeff_pos)]
    norm_num
  have hexcess_eq : 2 * δ * (M : ℝ) ^ 2 + 1 / (2 * θ * (1 - θ)) = 2 * δ_eff * (M : ℝ) ^ 2 := by
    dsimp only [δ_eff]
    have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
    have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1mθ
    field_simp
    ring
  have hkA_le_H : kA_max ≤ H_max := by
    dsimp only [kA_max]
    have : θ * (H_max : ℝ) ≤ (H_max : ℝ) := by
      have : (0 : ℝ) ≤ (H_max : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans (Nat.floor_mono this) (by simp)
  by_cases hε1 : 1 ≤ ε
  · refine ⟨Finset.range kA_max, Finset.range kB_max, Finset.Subset.rfl, Finset.Subset.rfl, ?_,
      fun i hi hnot => absurd (Finset.mem_range.mpr hi) hnot,
      fun j hj hnot => absurd (Finset.mem_range.mpr hj) hnot⟩
    have hsum_card : kA_max + kB_max = H_max := by dsimp only [kB_max]; omega
    simp only [Finset.card_range, hsum_card]
    have hHR : (H_max : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hH
    nlinarith
  push Not at hε1
  set K : ℕ := Nat.ceil (1 / ε)
  have h1_lt : 1 < 1 / ε := (one_lt_div hε_pos).mpr hε1
  have hK_ge : 1 / ε ≤ (K : ℝ) := Nat.le_ceil (1 / ε)
  have hK_lt : (K : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le h1_lt hK_ge
    exact_mod_cast le_of_lt this
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  set E : ℝ := 2 * ε * (M : ℝ)
  have hEpos : 0 < E := by dsimp only [E]; positivity
  rcases asym_pointwise_step_rigidity_parametric mA mB M H_max K θ δ E dA dB
      hP1 hP2 hkA_max hkB_max hK1 hEpos with
    ⟨BA, BB, hBA, hBB, hcard, hptA, hptB⟩
  have hceil_le : (((H_max + K - 1) / K : ℕ) : ℝ) ≤ 2 * ε * (M : ℝ) + 1 := by
    have hdivN : K * ((H_max + K - 1) / K) ≤ H_max + K := by
      have := Nat.mul_div_le (H_max + K - 1) K; omega
    have hdivR : (K : ℝ) * (((H_max + K - 1) / K : ℕ) : ℝ) ≤ (H_max : ℝ) + (K : ℝ) := by
      exact_mod_cast hdivN
    have h1 : (((H_max + K - 1) / K : ℕ) : ℝ) ≤ (H_max : ℝ) / (K : ℝ) + 1 := by
      have := (le_div_iff₀' hKpos).mpr hdivR
      rw [add_div, div_self (ne_of_gt hKpos)] at this
      exact this
    have hHR : (H_max : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hH
    have hKε : 1 ≤ (K : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hK_ge (le_of_lt hε_pos)
      rwa [div_mul_cancel₀ 1 (ne_of_gt hε_pos)] at this
    have h2 : (H_max : ℝ) / (K : ℝ) ≤ 2 * ε * (M : ℝ) := by
      rw [div_le_iff₀ hKpos]; nlinarith
    linarith
  refine ⟨BA, BB, hBA, hBB, ?_, ?_, ?_⟩
  · rw [hexcess_eq] at hcard
    have hKε_lt2 : (K : ℝ) * ε < 2 := by
      have h1 : (K : ℝ) * ε < (1 / ε + 1) * ε := mul_lt_mul_of_pos_right hK_lt hε_pos
      have h2 : (1 / ε + 1) * ε = 1 + ε := by field_simp
      linarith
    have hnum : (K : ℝ) * (2 * δ_eff * (M : ℝ) ^ 2) ≤ (2 * ε * (M : ℝ)) * E := by
      dsimp only [E]
      rw [← hε3]
      have : (K : ℝ) * (2 * ε ^ 3 * (M : ℝ) ^ 2) =
          ((K : ℝ) * ε) * (2 * ε ^ 2 * (M : ℝ) ^ 2) := by ring
      rw [this]
      have : (2 * ε * (M : ℝ)) * (2 * ε * (M : ℝ)) = 2 * (2 * ε ^ 2 * (M : ℝ) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_of_lt hKε_lt2) (by positivity)
    exact le_trans hcard ((div_le_iff₀ hEpos).mpr hnum)
  · intro i hi hnot
    have h1 := hptA i hi hnot
    dsimp only [E] at h1
    linarith
  · intro j hj hnot
    have h1 := hptB j hj hnot
    dsimp only [E] at h1
    linarith

/-! ### Asymmetric Theorem 2: Localized Residue Capacity & Universal `M_cap ≤ 4` for ALL `θ ∈ (0, 1)` -/

/-- **Single-Wing Slope-`σ` Localized Residue Capacity Lemma:**
    Given injective steps `dX` on `0..mX-1` satisfying `|dX i - σ * i| ≤ E_step` (`σ > 0`, `E_step ≥ 0`)
    outside `B_bad`, any block `I ⊆ [r₀, r₀ + L) ∩ [0, mX)` placing `{dX i | i ∈ I}` into a single
    residue class mod `M_cap > 0` satisfies
    `(|I| - |B_bad| - 1) * M_cap ≤ σ * L + 2 * E_step`. -/
theorem slope_localized_residue_capacity (mX r₀ L M_cap c : ℕ) (σ E_step : ℝ)
    (dX : ℕ → ℕ) (I B_bad : Finset ℕ)
    (hσ : 0 < σ) (hE : 0 ≤ E_step) (hMcap : 0 < M_cap)
    (hinj : ∀ i₁ < mX, ∀ i₂ < mX, dX i₁ = dX i₂ → i₁ = i₂)
    (hgood : ∀ i < mX, i ∉ B_bad → |(dX i : ℝ) - σ * (i : ℝ)| ≤ E_step)
    (hI_range : I ⊆ Finset.range mX)
    (hI_block : ∀ i ∈ I, r₀ ≤ i ∧ i < r₀ + L)
    (hmod : ∀ i ∈ I, dX i % M_cap = c % M_cap) :
    ((I.card : ℝ) - (B_bad.card : ℝ) - 1) * (M_cap : ℝ) ≤ σ * (L : ℝ) + 2 * E_step := by
  have hMpos : (0 : ℝ) < (M_cap : ℝ) := Nat.cast_pos.mpr hMcap
  let I_good : Finset ℕ := I \ B_bad
  let X : Finset ℕ := I_good.image dX
  have hX_card : X.card = I_good.card := by
    refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hEq => ?_
    exact hinj i₁ (Finset.mem_range.mp (hI_range (Finset.mem_sdiff.mp hi₁).1))
      i₂ (Finset.mem_range.mp (hI_range (Finset.mem_sdiff.mp hi₂).1)) hEq
  have hIgood_lb : (I.card : ℝ) - (B_bad.card : ℝ) ≤ (I_good.card : ℝ) := by
    have h1 : I.card ≤ (I \ B_bad).card + B_bad.card := by
      have := Finset.card_sdiff_add_card_inter I B_bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := B_bad))
      omega
    have h1R : (I.card : ℝ) ≤ (I_good.card : ℝ) + (B_bad.card : ℝ) := by exact_mod_cast h1
    linarith
  have hW_nonneg : 0 ≤ σ * (L : ℝ) + 2 * E_step := by positivity
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, (x : ℝ) - (y : ℝ) ≤ σ * (L : ℝ) + 2 * E_step := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
    have hi_pt := abs_le.mp (hgood i (Finset.mem_range.mp (hI_range hiI)) (Finset.mem_sdiff.mp hi).2)
    have hj_pt := abs_le.mp (hgood j (Finset.mem_range.mp (hI_range hjI)) (Finset.mem_sdiff.mp hj).2)
    have hi_blk := hI_block i hiI
    have hj_blk := hI_block j hjI
    have hij : (i : ℝ) - (j : ℝ) ≤ (L : ℝ) := by
      have : i ≤ j + L := by omega
      have hR : (i : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast this
      linarith
    have hσij : σ * ((i : ℝ) - (j : ℝ)) ≤ σ * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hij (le_of_lt hσ)
    linarith
  have hX_mod : ∀ x ∈ X, x % M_cap = c % M_cap := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hmod i (Finset.mem_sdiff.mp hi).1
  have hcap := card_residue_class_diam_le X c M_cap (σ * (L : ℝ) + 2 * E_step)
    hMcap hW_nonneg hdiam hX_mod
  rw [hX_card] at hcap
  have h1 : (I.card : ℝ) - (B_bad.card : ℝ) - 1 ≤ (σ * (L : ℝ) + 2 * E_step) / (M_cap : ℝ) := by
    linarith
  exact (le_div_iff₀ hMpos).mp h1

/-- **Asymmetric Theorem 2.1 — Localized Capacity Bounds on Both Wings (`A` and `B`):**
    Under `(P1_θ) + (P2)`, any block `IA ⊆ [r₀, r₀ + LA)` on wing `A` and `JB ⊆ [s₀, s₀ + LB)`
    on wing `B` whose steps lie in single residue classes mod `M_cap > 0` satisfy BOTH
    `(|IA| - 2 ε M - 1) * M_cap ≤ LA / θ + 8 ε M + 2 + 2 / θ` AND
    `(|JB| - 2 ε M - 1) * M_cap ≤ LB / (1 - θ) + 8 ε M + 2`. -/
theorem asym_localized_capacity_both_wings (mA mB M H_max r₀ LA s₀ LB M_cap cA cB : ℕ)
    (θ δ : ℝ) (dA dB : ℕ → ℕ) (IA JB : Finset ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hM : 1 ≤ M) (hH : H_max ≤ 2 * M) (hMcap : 0 < M_cap)
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB)
    (hIA_range : IA ⊆ Finset.range (Nat.floor (θ * (H_max : ℝ))))
    (hIA_block : ∀ i ∈ IA, r₀ ≤ i ∧ i < r₀ + LA)
    (hIA_mod : ∀ i ∈ IA, dA i % M_cap = cA % M_cap)
    (hJB_range : JB ⊆ Finset.range (H_max - Nat.floor (θ * (H_max : ℝ))))
    (hJB_block : ∀ j ∈ JB, s₀ ≤ j ∧ j < s₀ + LB)
    (hJB_mod : ∀ j ∈ JB, dB j % M_cap = cB % M_cap) :
    let ε : ℝ := (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ)
    ((IA.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
      (LA : ℝ) / θ + 8 * ε * (M : ℝ) + 2 + 2 / θ ∧
    ((JB.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
      (LB : ℝ) / (1 - θ) + 8 * ε * (M : ℝ) + 2 := by
  intro ε
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have h1mθ : 0 < 1 - θ := by linarith
  have hε_pos : 0 < ε := by
    dsimp only [ε]; exact Real.rpow_pos_of_pos (by have := hP1.2.2.1; positivity) _
  rcases asym_pointwise_step_rigidity mA mB M H_max θ δ dA dB hP1 hP2 hM hH hkA_max hkB_max with
    ⟨BA, BB, _, _, hbad_card, hptA, hptB⟩
  set kA_max := Nat.floor (θ * (H_max : ℝ))
  set kB_max := H_max - kA_max
  have hMcap_nn : (0 : ℝ) ≤ (M_cap : ℝ) := Nat.cast_nonneg _
  have hBA_le : (BA.card : ℝ) ≤ 2 * ε * (M : ℝ) :=
    le_trans (by push_cast at hbad_card ⊢; linarith) hbad_card
  have hBB_le : (BB.card : ℝ) ≤ 2 * ε * (M : ℝ) :=
    le_trans (by push_cast at hbad_card ⊢; linarith) hbad_card
  have hinjA : ∀ i₁ < kA_max, ∀ i₂ < kA_max, dA i₁ = dA i₂ → i₁ = i₂ :=
    fun i₁ hi₁ i₂ hi₂ hEq => hP2.2.2.1 i₁ (lt_of_lt_of_le hi₁ hkA_max)
      i₂ (lt_of_lt_of_le hi₂ hkA_max) hEq
  have hinjB : ∀ j₁ < kB_max, ∀ j₂ < kB_max, dB j₁ = dB j₂ → j₁ = j₂ :=
    fun j₁ hj₁ j₂ hj₂ hEq => hP2.2.2.2.1 j₁ (lt_of_lt_of_le hj₁ hkB_max)
      j₂ (lt_of_lt_of_le hj₂ hkB_max) hEq
  have hcapA := slope_localized_residue_capacity kA_max r₀ LA M_cap cA (1 / θ)
    (4 * ε * (M : ℝ) + 1 + 1 / θ) dA IA BA (by positivity) (by positivity) hMcap hinjA
    (fun i hi hnot => by simpa only [one_div_mul_eq_div] using hptA i hi hnot)
    hIA_range hIA_block hIA_mod
  have hcapB := slope_localized_residue_capacity kB_max s₀ LB M_cap cB (1 / (1 - θ))
    (4 * ε * (M : ℝ) + 1) dB JB BB (by positivity) (by positivity) hMcap hinjB
    (fun j hj hnot => by simpa only [one_div_mul_eq_div] using hptB j hj hnot)
    hJB_range hJB_block hJB_mod
  refine ⟨?_, ?_⟩
  · have h1 : ((IA.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
        ((IA.card : ℝ) - (BA.card : ℝ) - 1) * (M_cap : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hMcap_nn
    have h2 : (1 / θ) * (LA : ℝ) + 2 * (4 * ε * (M : ℝ) + 1 + 1 / θ) =
        (LA : ℝ) / θ + 8 * ε * (M : ℝ) + 2 + 2 / θ := by ring
    linarith
  · have h1 : ((JB.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
        ((JB.card : ℝ) - (BB.card : ℝ) - 1) * (M_cap : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hMcap_nn
    have h2 : (1 / (1 - θ)) * (LB : ℝ) + 2 * (4 * ε * (M : ℝ) + 1) =
        (LB : ℝ) / (1 - θ) + 8 * ε * (M : ℝ) + 2 := by ring
    linarith

/-- **Asymmetric Theorem 2.2 — Universal Two-Wing Capacity Ceiling `M_cap ≤ 4` for ALL `θ ∈ (0, 1)`:**
    Because `max(θ, 1 - θ) ≥ 1 / 2` for EVERY `θ ∈ (0, 1)`, at least one of the two wings has
    step slope `≤ 2`. Consequently, ANY two-wing pair-sum modulus `M_cap > 0` confining `≥ LA / 2`
    steps of a block on `A` and `≥ LB / 2` steps of a block on `B` (`LA, LB` above the error floor)
    forces **`M_cap ≤ 4` unconditionally across ALL `θ ∈ (0, 1)`** (ruling out Block-CRT `K²` for
    all `K ≥ 3`)! -/
theorem asym_two_wing_capacity_M_le_4 (mA mB M H_max r₀ LA s₀ LB M_cap cA cB : ℕ)
    (θ δ : ℝ) (dA dB : ℕ → ℕ) (IA JB : Finset ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hM : 1 ≤ M) (hH : H_max ≤ 2 * M) (hMcap : 0 < M_cap)
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB)
    (hIA_range : IA ⊆ Finset.range (Nat.floor (θ * (H_max : ℝ))))
    (hIA_block : ∀ i ∈ IA, r₀ ≤ i ∧ i < r₀ + LA)
    (hIA_mod : ∀ i ∈ IA, dA i % M_cap = cA % M_cap)
    (hIA_half : (LA : ℝ) / 2 ≤ (IA.card : ℝ))
    (hJB_range : JB ⊆ Finset.range (H_max - Nat.floor (θ * (H_max : ℝ))))
    (hJB_block : ∀ j ∈ JB, s₀ ≤ j ∧ j < s₀ + LB)
    (hJB_mod : ∀ j ∈ JB, dB j % M_cap = cB % M_cap)
    (hJB_half : (LB : ℝ) / 2 ≤ (JB.card : ℝ))
    (hregA : 36 * (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ) * (M : ℝ) +
        14 + 4 / θ < (LA : ℝ))
    (hregB : 36 * (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ) * (M : ℝ) +
        14 < (LB : ℝ)) :
    M_cap ≤ 4 := by
  set ε : ℝ := (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ)
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by have := hP1.2.2.1; positivity) _
  have hεM_pos : 0 < ε * (M : ℝ) := mul_pos hε_pos (Nat.cast_pos.mpr hM)
  obtain ⟨hbA, hbB⟩ := asym_localized_capacity_both_wings mA mB M H_max r₀ LA s₀ LB M_cap cA cB
    θ δ dA dB IA JB hP1 hP2 hM hH hMcap hkA_max hkB_max
    hIA_range hIA_block hIA_mod hJB_range hJB_block hJB_mod
  change ((IA.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
    (LA : ℝ) / θ + 8 * ε * (M : ℝ) + 2 + 2 / θ at hbA
  change ((JB.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) ≤
    (LB : ℝ) / (1 - θ) + 8 * ε * (M : ℝ) + 2 at hbB
  by_contra hgt
  push Not at hgt
  have hM5 : (5 : ℝ) ≤ (M_cap : ℝ) := by exact_mod_cast hgt
  by_cases hθ_half : (1 / 2 : ℝ) ≤ θ
  · -- Denser wing is A: 1 / θ ≤ 2, so LA / θ ≤ 2 * LA!
    have hdivA : (LA : ℝ) / θ ≤ 2 * (LA : ℝ) := by
      rw [div_le_iff₀ hθ0]
      have : (0 : ℝ) ≤ (LA : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2θ_pos : 0 < (2 : ℝ) / θ := by positivity
    have h4θ_eq : (4 : ℝ) / θ = 2 * ((2 : ℝ) / θ) := by ring
    have hcoeff : 0 < (LA : ℝ) / 2 - 2 * ε * (M : ℝ) - 1 := by
      nlinarith
    have h1 : ((LA : ℝ) / 2 - 2 * ε * (M : ℝ) - 1) * 5 ≤
        ((IA.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hM5 (le_of_lt hcoeff))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    nlinarith
  · -- Denser wing is B: 1 - θ > 1 / 2, so LB / (1 - θ) ≤ 2 * LB!
    push Not at hθ_half
    have h1mθ_gt : (1 / 2 : ℝ) < 1 - θ := by linarith
    have hdivB : (LB : ℝ) / (1 - θ) ≤ 2 * (LB : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ (LB : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcoeff : 0 < (LB : ℝ) / 2 - 2 * ε * (M : ℝ) - 1 := by nlinarith
    have h1 : ((LB : ℝ) / 2 - 2 * ε * (M : ℝ) - 1) * 5 ≤
        ((JB.card : ℝ) - 2 * ε * (M : ℝ) - 1) * (M_cap : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hM5 (le_of_lt hcoeff))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    nlinarith

/-- **Bonus Rigidity — Strict Parity Asymmetry (`θ ≠ 1/2`) Kills Even `M_cap = 4` (`M_cap ≤ 3`):**
    Whenever `θ > 1/2` (`2 / θ < 4`), sufficiently long blocks on wing `A` cannot even sustain
    Mod-4 (`M_cap = 4`), tightening the ceiling strictly to `M_cap ≤ 3` (and symmetrically on `B`
    when `θ < 1/2`)! -/
theorem asym_strict_asymmetry_kills_Mod4 {LA IA_card M_cap : ℕ} {θ E_rem : ℝ}
    (hθ_gt : (1 / 2 : ℝ) < θ) (hE_nn : 0 ≤ E_rem)
    (hcap : ((IA_card : ℝ) - E_rem) * (M_cap : ℝ) ≤ (LA : ℝ) / θ + 4 * E_rem)
    (hhalf : (LA : ℝ) / 2 ≤ (IA_card : ℝ))
    (hlarge : (8 * E_rem * θ) / (2 * θ - 1) < (LA : ℝ)) :
    M_cap ≤ 3 := by
  have hθ0 : 0 < θ := by linarith
  have h2θ : 0 < 2 * θ - 1 := by linarith
  by_contra hgt
  push Not at hgt
  have hM4 : (4 : ℝ) ≤ (M_cap : ℝ) := by exact_mod_cast hgt
  have hLA_gt : 8 * E_rem * θ < (LA : ℝ) * (2 * θ - 1) := (div_lt_iff₀ h2θ).mp hlarge
  have hcoeff_pos : 0 ≤ (LA : ℝ) / 2 - E_rem := by nlinarith
  have h1 : ((LA : ℝ) / 2 - E_rem) * 4 ≤ ((IA_card : ℝ) - E_rem) * (M_cap : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hM4 hcoeff_pos)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : (2 * (LA : ℝ) - 4 * E_rem) * θ ≤ (LA : ℝ) + 4 * E_rem * θ := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans h1 hcap) (le_of_lt hθ0)
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
    have hsimp : ((LA : ℝ) / θ + 4 * E_rem) * θ = (LA : ℝ) + 4 * E_rem * θ := by
      field_simp
    linarith
  linarith

/-! ### Asymmetric Theorem 3: Small-Difference Multiplicity Extinction for ALL `θ ∈ (0, 1)` -/

/-- Ordered index pairs `(i, j)` with `0 ≤ i < j ≤ mX` and `A(j) - A(i) = d`, where `A = prefixSum dX`. -/
@[expose] def asymDiffPairs (dX : ℕ → ℕ) (mX d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (mX + 1) ×ˢ Finset.range (mX + 1)).filter
    (fun p => p.1 < p.2 ∧ prefixSum dX p.2 - prefixSum dX p.1 = d)

/-- Difference multiplicity `r_{X-X}(d) = #{(i, j) : 0 ≤ i < j ≤ mX, A(j) - A(i) = d}`. -/
@[expose] def asymDiffMult (dX : ℕ → ℕ) (mX d : ℕ) : ℕ :=
  (asymDiffPairs dX mX d).card

private lemma prefixSum_sub_eq_sum_Ico_local (dX : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum dX j - prefixSum dX i = ∑ t ∈ Finset.Ico i j, dX t := by
  rw [prefixSum_eq_sum_range, prefixSum_eq_sum_range]
  have hadd : (∑ t ∈ Finset.range i, dX t) + (∑ t ∈ Finset.Ico i j, dX t) =
      ∑ t ∈ Finset.range j, dX t := by
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  omega

private lemma diffPairs_fst_injOn_local {dX : ℕ → ℕ} {mX d : ℕ} (hpos : ∀ i < mX, 1 ≤ dX i) :
    Set.InjOn Prod.fst (asymDiffPairs dX mX d : Set (ℕ × ℕ)) := by
  have hstrict : ∀ {i j : ℕ}, i < j → j ≤ mX → prefixSum dX i < prefixSum dX j := by
    intro i j hij hj
    have hsub := prefixSum_sub_eq_sum_Ico_local dX (le_of_lt hij)
    have hle : dX i ≤ ∑ t ∈ Finset.Ico i j, dX t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)
    have := hpos i (lt_of_lt_of_le hij hj)
    omega
  intro p hp q hq hpq
  simp only [Finset.mem_coe, asymDiffPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hp hq
  have hp1_eq : p.1 = q.1 := hpq
  have hp2_le : p.2 ≤ mX := Nat.lt_succ_iff.mp hp.1.2
  have hq2_le : q.2 ≤ mX := Nat.lt_succ_iff.mp hq.1.2
  have hp_le := le_of_lt (hstrict hp.2.1 hp2_le)
  have hq_le := le_of_lt (hstrict hq.2.1 hq2_le)
  have hsum_eq : prefixSum dX p.2 = prefixSum dX q.2 := by rw [hp1_eq] at hp hp_le; omega
  have hp2_eq : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact absurd hsum_eq (ne_of_lt (hstrict hlt hq2_le))
    · exact heq
    · exact absurd hsum_eq (ne_of_gt (hstrict hgt hp2_le))
  exact Prod.ext hp1_eq hp2_eq

/-- **Asymmetric Theorem 3.1 — Pure-`(P2)` Difference Multiplicity Bound:**
    Under `AsymDistinctPosStepsP2 mA mB dA dB` alone, for EVERY `d : ℕ`,
    `r_{A-A}(d) + r_{B-B}(d) ≤ min d (mA + mB)`. -/
theorem asym_diff_mult_sum_le_min (mA mB d : ℕ) (dA dB : ℕ → ℕ)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB) :
    asymDiffMult dA mA d + asymDiffMult dB mB d ≤ min d (mA + mB) := by
  let SA : Finset ℕ := (asymDiffPairs dA mA d).image (fun p => dA p.1)
  let SB : Finset ℕ := (asymDiffPairs dB mB d).image (fun p => dB p.1)
  have hA_inj : Set.InjOn (fun p : ℕ × ℕ => dA p.1) (asymDiffPairs dA mA d : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    have hp' := hp; have hq' := hq
    simp only [Finset.mem_coe, asymDiffPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp' hq'
    exact diffPairs_fst_injOn_local hP2.1 hp hq (hP2.2.2.1 p.1 (by omega) q.1 (by omega) hEq)
  have hB_inj : Set.InjOn (fun p : ℕ × ℕ => dB p.1) (asymDiffPairs dB mB d : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    have hp' := hp; have hq' := hq
    simp only [Finset.mem_coe, asymDiffPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp' hq'
    exact diffPairs_fst_injOn_local hP2.2.1 hp hq (hP2.2.2.2.1 p.1 (by omega) q.1 (by omega) hEq)
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨q, hq, hEq⟩
    simp only [asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    exact hP2.2.2.2.2 p.1 (by omega) q.1 (by omega) hEq.symm
  have hcard_u : (SA ∪ SB).card = asymDiffMult dA mA d + asymDiffMult dB mB d := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hA_inj,
      Finset.card_image_of_injOn hB_inj]; rfl
  rw [← hcard_u, le_min_iff]
  constructor
  · have hsub_d : SA ∪ SB ⊆ Finset.Icc 1 d := by
      intro x hx; rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
        simp only [asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        have h1 := hP2.1 p.1 (by omega)
        have hsub := prefixSum_sub_eq_sum_Ico_local dA (le_of_lt hp.2.1)
        have hle := Finset.single_le_sum (f := dA) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨le_rfl, hp.2.1⟩)
        omega
      · rcases Finset.mem_image.mp hxB with ⟨q, hq, rfl⟩
        simp only [asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        have h1 := hP2.2.1 q.1 (by omega)
        have hsub := prefixSum_sub_eq_sum_Ico_local dB (le_of_lt hq.2.1)
        have hle := Finset.single_le_sum (f := dB) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨le_rfl, hq.2.1⟩)
        omega
    calc (SA ∪ SB).card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsub_d
      _ = d := by simp
  · have hsub_S : SA ∪ SB ⊆ asymStepSet dA dB mA mB := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
        simp only [asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem dA (Finset.mem_range.mpr (by omega)))
      · rcases Finset.mem_image.mp hxB with ⟨q, hq, rfl⟩
        simp only [asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem dB (Finset.mem_range.mpr (by omega)))
    calc (SA ∪ SB).card ≤ (asymStepSet dA dB mA mB).card := Finset.card_le_card hsub_S
      _ = mA + mB := (asymStepSet_props hP2 le_rfl le_rfl).1

private lemma sum_Ico_slope_mul (σ : ℝ) (i ℓ : ℕ) :
    ∑ t ∈ Finset.Ico i (i + ℓ), (σ * (t : ℝ)) =
      σ * (ℓ : ℝ) * (i : ℝ) + σ * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hEq : Finset.Ico i (i + (n + 1)) = insert (i + n) (Finset.Ico i (i + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp), ih]
    push_cast; ring

/-- **Asymmetric Theorem 3.2 (Slope-`σ` Run-Length Split for Any `K ≥ 1`):**
    For positive steps `dX` on `0..mX-1` satisfying `|dX i - σ * i| ≤ E` (`σ > 0`, `E ≥ 0`)
    outside `B_bad`, for EVERY `d : ℕ` and `K ≥ 1`:
    `r_{X-X}(d) ≤ K * |B_bad| + K * ((2 / σ) * E + 1) + d / (σ * K) + E / σ + 1`. -/
theorem asym_small_diff_mult_run_split (mX d K : ℕ) (σ E : ℝ) (dX : ℕ → ℕ) (B_bad : Finset ℕ)
    (hpos : ∀ i < mX, 1 ≤ dX i)
    (hσ : 0 < σ) (hE : 0 ≤ E) (hK : 1 ≤ K)
    (hgood : ∀ i < mX, i ∉ B_bad → |(dX i : ℝ) - σ * (i : ℝ)| ≤ E) :
    (asymDiffMult dX mX d : ℝ) ≤
      (K : ℝ) * (B_bad.card : ℝ) + (K : ℝ) * ((2 / σ) * E + 1) +
      (d : ℝ) / (σ * (K : ℝ)) + E / σ + 1 := by
  let P : Finset (ℕ × ℕ) := asymDiffPairs dX mX d
  let P₁ : Finset (ℕ × ℕ) := P.filter (fun p => ∃ t ∈ Finset.Ico p.1 (p.1 + K), t ∈ B_bad)
  let P₂ : Finset (ℕ × ℕ) := P.filter (fun p =>
    (∀ t ∈ Finset.Ico p.1 (p.1 + K), t ∉ B_bad) ∧ p.2 - p.1 ≤ K)
  let P₃ : Finset (ℕ × ℕ) := P.filter (fun p =>
    (∀ t ∈ Finset.Ico p.1 (p.1 + K), t ∉ B_bad) ∧ K < p.2 - p.1)
  have hcover : P ⊆ P₁ ∪ P₂ ∪ P₃ := by
    intro p hp
    by_cases hhit : ∃ t ∈ Finset.Ico p.1 (p.1 + K), t ∈ B_bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hhit⟩))
    · push Not at hhit
      by_cases hlen : p.2 - p.1 ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hhit, hlen⟩))
      · push Not at hlen
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hhit, hlen⟩)
  have hP_card : P.card ≤ P₁.card + P₂.card + P₃.card :=
    le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hfst_inj := diffPairs_fst_injOn_local (d := d) hpos
  -- Bound 1: P₁.card ≤ K * B_bad.card
  have hP₁ : (P₁.card : ℝ) ≤ (K : ℝ) * (B_bad.card : ℝ) := by
    have hinj1 : Set.InjOn Prod.fst (P₁ : Set (ℕ × ℕ)) :=
      hfst_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hsub1 : P₁.image Prod.fst ⊆ (B_bad ×ˢ Finset.range K).image (fun q => q.1 - q.2) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨t, htIco, htB⟩
      have ht := Finset.mem_Ico.mp htIco
      exact Finset.mem_image.mpr
        ⟨(t, t - p.1), Finset.mem_product.mpr ⟨htB, Finset.mem_range.mpr (by omega)⟩, by omega⟩
    have hc1 : P₁.card ≤ K * B_bad.card := by
      calc P₁.card = (P₁.image Prod.fst).card := (Finset.card_image_of_injOn hinj1).symm
        _ ≤ ((B_bad ×ˢ Finset.range K).image (fun q => q.1 - q.2)).card := Finset.card_le_card hsub1
        _ ≤ (B_bad ×ˢ Finset.range K).card := Finset.card_image_le
        _ = K * B_bad.card := by simp [Nat.mul_comm]
    exact_mod_cast hc1
  -- Bound 2: P₂.card ≤ K * ((2 / σ) * E + 1)
  have hP₂ : (P₂.card : ℝ) ≤ (K : ℝ) * ((2 / σ) * E + 1) := by
    have hsub2 : P₂ ⊆ (Finset.Icc 1 K).biUnion (fun ℓ => P₂.filter (fun p => p.2 - p.1 = ℓ)) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlen_le := (Finset.mem_filter.mp hp).2.2
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2.1
      exact Finset.mem_biUnion.mpr ⟨p.2 - p.1, Finset.mem_Icc.mpr ⟨by omega, hlen_le⟩,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hcard_sum : (P₂.card : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc 1 K, ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le)
    have hper_l : ∀ ℓ ∈ Finset.Icc 1 K,
        ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) ≤ (2 / σ) * E + 1 := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓK : ℓ ≤ K := (Finset.mem_Icc.mp hℓ).2
      let Q := P₂.filter (fun p => p.2 - p.1 = ℓ)
      let IQ := Q.image Prod.fst
      have hinjQ : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) :=
        hfst_inj.mono (Finset.coe_subset.mpr
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
      rw [(Finset.card_image_of_injOn hinjQ).symm]
      change (IQ.card : ℝ) ≤ (2 / σ) * E + 1
      by_cases hne : IQ.Nonempty
      · have happrox : ∀ p ∈ Q,
            |(d : ℝ) - (σ * (ℓ : ℝ) * (p.1 : ℝ) + σ * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2)| ≤
              (ℓ : ℝ) * E := by
          intro p hpQ
          have hp2 := (Finset.mem_filter.mp hpQ).1
          have hplen : p.2 - p.1 = ℓ := (Finset.mem_filter.mp hpQ).2
          have hpP := (Finset.mem_filter.mp hp2).1
          have hgood_p := (Finset.mem_filter.mp hp2).2.1
          simp only [P, asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpP
          have hp2_eq : p.2 = p.1 + ℓ := by omega
          have hsum_d : ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), (dX t : ℝ) = (d : ℝ) := by
            have hN : ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), dX t = d := by
              rw [← hp2_eq, ← prefixSum_sub_eq_sum_Ico_local dX (le_of_lt hpP.2.1)]
              exact hpP.2.2
            exact_mod_cast hN
          have hdiff_eq :
              (d : ℝ) - (σ * (ℓ : ℝ) * (p.1 : ℝ) + σ * (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2) =
                ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), ((dX t : ℝ) - σ * (t : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_d, sum_Ico_slope_mul]
          rw [hdiff_eq]
          calc |∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), ((dX t : ℝ) - σ * (t : ℝ))|
              ≤ ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), |(dX t : ℝ) - σ * (t : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.Ico p.1 (p.1 + ℓ), E := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htI := Finset.mem_Ico.mp ht
                exact hgood t (by omega) (hgood_p t (Finset.mem_Ico.mpr ⟨htI.1, by omega⟩))
            _ = (ℓ : ℝ) * E := by simp
        set a := IQ.min' hne
        set b := IQ.max' hne
        rcases Finset.mem_image.mp (Finset.min'_mem IQ hne) with ⟨pa, hpa, hpa_eq⟩
        rcases Finset.mem_image.mp (Finset.max'_mem IQ hne) with ⟨pb, hpb, hpb_eq⟩
        have ha_ap := abs_le.mp (happrox pa hpa)
        have hb_ap := abs_le.mp (happrox pb hpb)
        rw [hpa_eq] at ha_ap
        rw [hpb_eq] at hb_ap
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
        have hσℓ_pos : 0 < σ * (ℓ : ℝ) := mul_pos hσ hℓpos
        have hmul_ba : (σ * (ℓ : ℝ)) * ((b : ℝ) - (a : ℝ)) ≤ 2 * (ℓ : ℝ) * E := by linarith
        have hba : (b : ℝ) - (a : ℝ) ≤ (2 / σ) * E := by
          have h1 : (b : ℝ) - (a : ℝ) ≤ (2 * (ℓ : ℝ) * E) / (σ * (ℓ : ℝ)) :=
            (le_div_iff₀' hσℓ_pos).mpr hmul_ba
          have h2 : (2 * (ℓ : ℝ) * E) / (σ * (ℓ : ℝ)) = (2 / σ) * E := by
            have : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
            have : σ ≠ 0 := ne_of_gt hσ
            field_simp
          linarith
        have hsub_ab : IQ ⊆ Finset.Icc a b := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le IQ x hx, Finset.le_max' IQ x hx⟩
        have hab_le : a ≤ b := Finset.min'_le IQ b (Finset.max'_mem IQ hne)
        have hcard_ab : IQ.card ≤ b - a + 1 := by
          have := Finset.card_le_card hsub_ab; simp only [Nat.card_Icc] at this; omega
        have hcardR : (IQ.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
          have h1 : (IQ.card : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_ab
          rwa [Nat.cast_add, Nat.cast_sub hab_le, Nat.cast_one] at h1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ (2 / σ) * E := by positivity
        linarith
    calc (P₂.card : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 K, ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) := hcard_sum
      _ ≤ ∑ _ ∈ Finset.Icc 1 K, ((2 / σ) * E + 1) := Finset.sum_le_sum hper_l
      _ = (K : ℝ) * ((2 / σ) * E + 1) := by simp; ring
  -- Bound 3: P₃.card ≤ d / (σ * K) + E / σ + 1
  have hP₃ : (P₃.card : ℝ) ≤ (d : ℝ) / (σ * (K : ℝ)) + E / σ + 1 := by
    let I₃ := P₃.image Prod.fst
    have hinj3 : Set.InjOn Prod.fst (P₃ : Set (ℕ × ℕ)) :=
      hfst_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [(Finset.card_image_of_injOn hinj3).symm]
    change (I₃.card : ℝ) ≤ (d : ℝ) / (σ * (K : ℝ)) + E / σ + 1
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hσK_pos : 0 < σ * (K : ℝ) := mul_pos hσ hKpos
    by_cases hne : I₃.Nonempty
    · set b := I₃.max' hne
      rcases Finset.mem_image.mp (Finset.max'_mem I₃ hne) with ⟨pb, hpb, hpb_eq⟩
      change pb.1 = b at hpb_eq
      have hpbP := (Finset.mem_filter.mp hpb).1
      have hgood_b := (Finset.mem_filter.mp hpb).2.1
      have hlen_gt := (Finset.mem_filter.mp hpb).2.2
      simp only [P, asymDiffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpbP
      have hsub_Ico : Finset.Ico pb.1 (pb.1 + K) ⊆ Finset.Ico pb.1 pb.2 := by
        intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      have hsum_le_d : ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), (dX t : ℝ) ≤ (d : ℝ) := by
        have hN : ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), dX t ≤ d := by
          calc ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), dX t
              ≤ ∑ t ∈ Finset.Ico pb.1 pb.2, dX t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico (fun _ _ _ => Nat.zero_le _)
            _ = prefixSum dX pb.2 - prefixSum dX pb.1 :=
                (prefixSum_sub_eq_sum_Ico_local dX (le_of_lt hpbP.2.1)).symm
            _ = d := hpbP.2.2
        exact_mod_cast hN
      have hsum_lb : (K : ℝ) * (σ * (b : ℝ) - E) ≤
          ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), (dX t : ℝ) := by
        have h1 : (K : ℝ) * (σ * (b : ℝ) - E) =
            ∑ _ ∈ Finset.Ico pb.1 (pb.1 + K), (σ * (b : ℝ) - E) := by simp; ring
        rw [h1]
        refine Finset.sum_le_sum fun t ht => ?_
        have htI := Finset.mem_Ico.mp ht
        have hgt := (abs_le.mp (hgood t (by omega) (hgood_b t ht))).1
        have hbt : (b : ℝ) ≤ (t : ℝ) := by rw [← hpb_eq]; exact_mod_cast htI.1
        have hσbt : σ * (b : ℝ) ≤ σ * (t : ℝ) := mul_le_mul_of_nonneg_left hbt (le_of_lt hσ)
        linarith
      have hb_le : (b : ℝ) ≤ (d : ℝ) / (σ * (K : ℝ)) + E / σ := by
        have h1 : (σ * (K : ℝ)) * (b : ℝ) ≤ (d : ℝ) + (K : ℝ) * E := by nlinarith
        have h2 : (b : ℝ) ≤ ((d : ℝ) + (K : ℝ) * E) / (σ * (K : ℝ)) :=
          (le_div_iff₀' hσK_pos).mpr h1
        have h3 : ((d : ℝ) + (K : ℝ) * E) / (σ * (K : ℝ)) =
            (d : ℝ) / (σ * (K : ℝ)) + E / σ := by
          have : σ ≠ 0 := ne_of_gt hσ
          have : (K : ℝ) ≠ 0 := ne_of_gt hKpos
          field_simp
        linarith
      have hI3_sub : I₃ ⊆ Finset.range (b + 1) := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I₃ x hx))
      have hcardR : (I₃.card : ℝ) ≤ (b : ℝ) + 1 := by
        have hcard_le : I₃.card ≤ b + 1 :=
          le_trans (Finset.card_le_card hI3_sub) (by simp)
        exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ (d : ℝ) / (σ * (K : ℝ)) + E / σ := by positivity
      linarith
  have hP_cardR : (asymDiffMult dX mX d : ℝ) ≤ (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) := by
    exact_mod_cast hP_card
  linarith

/-- Universal discrete AM-GM choice of integer `K ≥ 1`: for every `A > 0` and `B ≥ 0`,
    there exists `K ≥ 1` such that `K * A + B / K ≤ 2 * √(A * B) + A`. -/
private lemma exists_nat_am_gm_bound {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) * A + B / (K : ℝ) ≤ 2 * Real.sqrt (A * B) + A := by
  by_cases hcmp : B ≤ A
  · refine ⟨1, le_rfl, ?_⟩
    have hBle : B ≤ Real.sqrt (A * B) :=
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB).symm
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by nlinarith)
    have hsq_nn : 0 ≤ Real.sqrt (A * B) := Real.sqrt_nonneg _
    simp only [Nat.cast_one, one_mul, div_one]
    linarith
  · push Not at hcmp
    set x : ℝ := Real.sqrt (B / A)
    have hx_gt1 : 1 < x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hA).mpr hcmp)
    set K : ℕ := Nat.ceil x
    have hK_ge_x : x ≤ (K : ℝ) := Nat.le_ceil x
    have hK_lt : (K : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le hx_gt1 hK_ge_x
      exact_mod_cast le_of_lt this
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hK_ge1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hx2 : x ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB (le_of_lt hA))
    have hB_eq : B = A * x ^ 2 := by rw [hx2]; field_simp
    have hAx : A * x = Real.sqrt (A * B) :=
      calc A * x = Real.sqrt (A ^ 2) * Real.sqrt (B / A) := by rw [Real.sqrt_sq (le_of_lt hA)]
        _ = Real.sqrt (A ^ 2 * (B / A)) := (Real.sqrt_mul (sq_nonneg A) _).symm
        _ = Real.sqrt (A * B) := by congr 1; field_simp
    refine ⟨K, hK1, ?_⟩
    have hid : (K : ℝ) * A + B / (K : ℝ) - 2 * (A * x) =
        A * ((K : ℝ) - x) ^ 2 / (K : ℝ) := by
      rw [hB_eq]; field_simp; ring
    have hdiff_sq : ((K : ℝ) - x) ^ 2 ≤ 1 := by nlinarith
    have hfrac : A * ((K : ℝ) - x) ^ 2 / (K : ℝ) ≤ A := by
      rw [div_le_iff₀ hKpos]; nlinarith
    rw [← hAx]; linarith

/-- **Asymmetric Theorem 3.3 — Small-Difference Multiplicity Extinction on BOTH Wings (`θ ∈ (0, 1)`):**
    Under `(P1_θ) + (P2)` with `M ≥ 1` and `H_max ≤ 2 * M`, writing `kA_max = ⌊θ H_max⌋`,
    `kB_max = H_max - kA_max`, and `ε = (δ + 1 / (4 θ (1 - θ) M²))^(1/3)`, for EVERY `d : ℕ`:
    - `r_{A-A}(d) ≤ 2 √(θ d (10 ε M + 5)) + 14 ε M + 8`, and
    - `r_{B-B}(d) ≤ 2 √((1 - θ) d (10 ε M + 3)) + 14 ε M + 5`. -/
theorem asym_small_diff_mult_extinction (mA mB M H_max d : ℕ) (θ δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hM : 1 ≤ M) (hH : H_max ≤ 2 * M)
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB) :
    let kA_max : ℕ := Nat.floor (θ * (H_max : ℝ))
    let kB_max : ℕ := H_max - kA_max
    let ε : ℝ := (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ)
    (asymDiffMult dA kA_max d : ℝ) ≤
      2 * Real.sqrt (θ * (d : ℝ) * (10 * ε * (M : ℝ) + 5)) +
      14 * ε * (M : ℝ) + 8 ∧
    (asymDiffMult dB kB_max d : ℝ) ≤
      2 * Real.sqrt ((1 - θ) * (d : ℝ) * (10 * ε * (M : ℝ) + 3)) +
      14 * ε * (M : ℝ) + 5 := by
  intro kA_max kB_max ε
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have h1mθ : 0 < 1 - θ := by linarith
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by have := hP1.2.2.1; positivity) _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rcases asym_pointwise_step_rigidity mA mB M H_max θ δ dA dB hP1 hP2 hM hH hkA_max hkB_max with
    ⟨BA, BB, _, _, hbad_card, hptA, hptB⟩
  have hBA_le : (BA.card : ℝ) ≤ 2 * ε * (M : ℝ) :=
    le_trans (by push_cast at hbad_card ⊢; linarith) hbad_card
  have hBB_le : (BB.card : ℝ) ≤ 2 * ε * (M : ℝ) :=
    le_trans (by push_cast at hbad_card ⊢; linarith) hbad_card
  refine ⟨?_, ?_⟩
  · -- Wing A: σ = 1 / θ, E = 4 ε M + 1 + 1 / θ
    set EA : ℝ := 4 * ε * (M : ℝ) + 1 + 1 / θ
    set AA : ℝ := 10 * ε * (M : ℝ) + 5
    set BA_term : ℝ := θ * (d : ℝ)
    rcases exists_nat_am_gm_bound (A := AA) (B := BA_term) (by dsimp [AA]; positivity)
      (by dsimp [BA_term]; positivity) with ⟨K, hK1, hamgm⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hsplit := asym_small_diff_mult_run_split kA_max d K (1 / θ) EA dA BA
      (fun i hi => hP2.1 i (lt_of_lt_of_le hi hkA_max))
      (by positivity) (by dsimp [EA]; positivity) hK1
      (fun i hi hnot => by simpa only [one_div_mul_eq_div] using hptA i hi hnot)
    have h2σ : (2 / (1 / θ)) * EA + 1 = 8 * θ * ε * (M : ℝ) + 2 * θ + 3 := by
      dsimp only [EA]; have : θ ≠ 0 := ne_of_gt hθ0; field_simp; ring
    have h2σ_le : (BA.card : ℝ) + ((2 / (1 / θ)) * EA + 1) ≤ AA := by
      rw [h2σ]; dsimp only [AA]; nlinarith
    have hK_mul : (K : ℝ) * (BA.card : ℝ) + (K : ℝ) * ((2 / (1 / θ)) * EA + 1) ≤ (K : ℝ) * AA := by
      have : (K : ℝ) * (BA.card : ℝ) + (K : ℝ) * ((2 / (1 / θ)) * EA + 1) =
          (K : ℝ) * ((BA.card : ℝ) + ((2 / (1 / θ)) * EA + 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2σ_le (le_of_lt hKpos)
    have hd_div : (d : ℝ) / ((1 / θ) * (K : ℝ)) = BA_term / (K : ℝ) := by
      dsimp only [BA_term]; have : θ ≠ 0 := ne_of_gt hθ0; field_simp
    have hEA_div : EA / (1 / θ) ≤ 4 * ε * (M : ℝ) + 2 := by
      have h1 : EA / (1 / θ) = 4 * θ * ε * (M : ℝ) + θ + 1 := by
        dsimp only [EA]; have : θ ≠ 0 := ne_of_gt hθ0; field_simp
      rw [h1]; nlinarith
    have hcomm_sq : Real.sqrt (AA * BA_term) = Real.sqrt (θ * (d : ℝ) * AA) := by
      congr 1; dsimp only [BA_term]; ring
    rw [hd_div] at hsplit
    rw [hcomm_sq] at hamgm
    dsimp only [AA] at hamgm hK_mul ⊢
    linarith
  · -- Wing B: σ = 1 / (1 - θ), E = 4 ε M + 1
    set EB : ℝ := 4 * ε * (M : ℝ) + 1
    set AB : ℝ := 10 * ε * (M : ℝ) + 3
    set BB_term : ℝ := (1 - θ) * (d : ℝ)
    rcases exists_nat_am_gm_bound (A := AB) (B := BB_term) (by dsimp [AB]; positivity)
      (by dsimp [BB_term]; positivity) with ⟨K, hK1, hamgm⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hsplit := asym_small_diff_mult_run_split kB_max d K (1 / (1 - θ)) EB dB BB
      (fun j hj => hP2.2.1 j (lt_of_lt_of_le hj hkB_max))
      (by positivity) (by dsimp [EB]; positivity) hK1
      (fun j hj hnot => by simpa only [one_div_mul_eq_div] using hptB j hj hnot)
    have h2σ : (2 / (1 / (1 - θ))) * EB + 1 = 8 * (1 - θ) * ε * (M : ℝ) + 2 * (1 - θ) + 1 := by
      dsimp only [EB]; have : 1 - θ ≠ 0 := ne_of_gt h1mθ; field_simp; ring
    have h2σ_le : (BB.card : ℝ) + ((2 / (1 / (1 - θ))) * EB + 1) ≤ AB := by
      rw [h2σ]; dsimp only [AB]; nlinarith
    have hK_mul : (K : ℝ) * (BB.card : ℝ) + (K : ℝ) * ((2 / (1 / (1 - θ))) * EB + 1) ≤
        (K : ℝ) * AB := by
      have : (K : ℝ) * (BB.card : ℝ) + (K : ℝ) * ((2 / (1 / (1 - θ))) * EB + 1) =
          (K : ℝ) * ((BB.card : ℝ) + ((2 / (1 / (1 - θ))) * EB + 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2σ_le (le_of_lt hKpos)
    have hd_div : (d : ℝ) / ((1 / (1 - θ)) * (K : ℝ)) = BB_term / (K : ℝ) := by
      dsimp only [BB_term]; have : 1 - θ ≠ 0 := ne_of_gt h1mθ; field_simp
    have hEB_div : EB / (1 / (1 - θ)) ≤ 4 * ε * (M : ℝ) + 1 := by
      have h1 : EB / (1 / (1 - θ)) = 4 * (1 - θ) * ε * (M : ℝ) + (1 - θ) := by
        dsimp only [EB]; have : 1 - θ ≠ 0 := ne_of_gt h1mθ; field_simp
      rw [h1]; nlinarith
    have hcomm_sq : Real.sqrt (AB * BB_term) = Real.sqrt ((1 - θ) * (d : ℝ) * AB) := by
      congr 1; dsimp only [BB_term]; ring
    rw [hd_div] at hsplit
    rw [hcomm_sq] at hamgm
    dsimp only [AB] at hamgm hK_mul ⊢
    linarith

/-- **Asymmetric Theorem 3.4 (Normalized Ratio Corollary for ALL `θ ∈ (0, 1)`):**
    For every `d ≤ C * M` (`C ≥ 0`, `M ≥ 1`), both `r_{A-A}(d) / M` and `r_{B-B}(d) / M`
    are bounded by `2 √(C (10 ε + 5 / M)) + 14 ε + 8 / M → 0` as `δ → 0` and `M → ∞`! -/
theorem asym_small_diff_mult_ratio_bound (mA mB M H_max d : ℕ) (θ δ C : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : AsymParabolicP1 mA mB M θ δ dA dB)
    (hP2 : AsymDistinctPosStepsP2 mA mB dA dB)
    (hM : 1 ≤ M) (hH : H_max ≤ 2 * M) (hC : 0 ≤ C) (hd : (d : ℝ) ≤ C * (M : ℝ))
    (hkA_max : Nat.floor (θ * (H_max : ℝ)) ≤ mA)
    (hkB_max : H_max - Nat.floor (θ * (H_max : ℝ)) ≤ mB) :
    let kA_max : ℕ := Nat.floor (θ * (H_max : ℝ))
    let kB_max : ℕ := H_max - kA_max
    let ε : ℝ := (δ + 1 / (4 * θ * (1 - θ) * (M : ℝ) ^ 2)) ^ (1 / 3 : ℝ)
    (asymDiffMult dA kA_max d : ℝ) / (M : ℝ) ≤
      2 * Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) + 14 * ε + 8 / (M : ℝ) ∧
    (asymDiffMult dB kB_max d : ℝ) / (M : ℝ) ≤
      2 * Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) + 14 * ε + 8 / (M : ℝ) := by
  intro kA_max kB_max ε
  have hθ0 := hP1.1
  have hθ1 := hP1.2.1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by have := hP1.2.2.1; positivity) _
  obtain ⟨hextA, hextB⟩ := asym_small_diff_mult_extinction mA mB M H_max d θ δ dA dB
    hP1 hP2 hM hH hkA_max hkB_max
  have hsqA : Real.sqrt (θ * (d : ℝ) * (10 * ε * (M : ℝ) + 5)) ≤
      Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) * (M : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) * (M : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have heq : C * (10 * ε + 5 / (M : ℝ)) * (M : ℝ) ^ 2 =
        (C * (M : ℝ)) * (10 * ε * (M : ℝ) + 5) := by field_simp
    rw [heq]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hθd : θ * (d : ℝ) ≤ C * (M : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hθd (by positivity)
  have hsqB : Real.sqrt ((1 - θ) * (d : ℝ) * (10 * ε * (M : ℝ) + 3)) ≤
      Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) * (M : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) * (M : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have heq : C * (10 * ε + 5 / (M : ℝ)) * (M : ℝ) ^ 2 =
        (C * (M : ℝ)) * (10 * ε * (M : ℝ) + 5) := by field_simp
    rw [heq]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1θd : (1 - θ) * (d : ℝ) ≤ C * (M : ℝ) := by nlinarith
    exact mul_le_mul h1θd (by linarith) (by positivity) (by positivity)
  have hrhs_mul : (2 * Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) + 14 * ε + 8 / (M : ℝ)) * (M : ℝ) =
      2 * (Real.sqrt (C * (10 * ε + 5 / (M : ℝ))) * (M : ℝ)) + 14 * ε * (M : ℝ) + 8 := by
    field_simp
  exact ⟨(div_le_iff₀ hMpos).mpr (by rw [hrhs_mul]; linarith),
    (div_le_iff₀ hMpos).mpr (by rw [hrhs_mul]; linarith)⟩

/-! ## Section 3: Exact Discrete Convolution-`L^1` & `L^2` Difference-Overlap / Spike Identities -/

/-- Sumset `{A i + B j : 0 ≤ i ≤ mA, 0 ≤ j ≤ mB}`. -/
def abSumSet (A B : ℕ → ℕ) (mA mB : ℕ) : Finset ℕ :=
  (Finset.range (mA + 1) ×ˢ Finset.range (mB + 1)).image (fun p => A p.1 + B p.2)

/-- Discrete convolution multiplicity `r_{A+B}(s) = #{(i, j) ∈ [0, mA] × [0, mB] : A i + B j = s}`. -/
def abSumMult (A B : ℕ → ℕ) (mA mB s : ℕ) : ℕ :=
  ((Finset.range (mA + 1) ×ˢ Finset.range (mB + 1)).filter (fun p => A p.1 + B p.2 = s)).card

/-- Additive collision count `Coll(A, B) = (mA + 1) * (mB + 1) - |A + B|`. -/
def abCollisions (A B : ℕ → ℕ) (mA mB : ℕ) : ℕ :=
  (mA + 1) * (mB + 1) - (abSumSet A B mA mB).card

/-- Additive energy `E(A, B) = ∑_{s ∈ A + B} r_{A+B}(s)²`. -/
def abEnergy (A B : ℕ → ℕ) (mA mB : ℕ) : ℕ :=
  ∑ s ∈ abSumSet A B mA mB, (abSumMult A B mA mB s) ^ 2

theorem abSumMult_pos_iff (A B : ℕ → ℕ) (mA mB s : ℕ) :
    1 ≤ abSumMult A B mA mB s ↔ s ∈ abSumSet A B mA mB := by
  unfold abSumMult abSumSet
  rw [Finset.one_le_card]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_image]

/-- Total convolution multiplicity equals `(mA + 1) * (mB + 1)`. -/
theorem abSumMult_sum_eq (A B : ℕ → ℕ) (mA mB : ℕ) :
    ∑ s ∈ abSumSet A B mA mB, abSumMult A B mA mB s = (mA + 1) * (mB + 1) := by
  unfold abSumSet abSumMult
  have hpart := Finset.card_eq_sum_card_image
    (fun p : ℕ × ℕ => A p.1 + B p.2) (Finset.range (mA + 1) ×ˢ Finset.range (mB + 1))
  have hcard : (Finset.range (mA + 1) ×ˢ Finset.range (mB + 1)).card = (mA + 1) * (mB + 1) := by
    simp
  omega

/-- **Exact Discrete Convolution-`L^1` Excess Identity (`abCollisions_eq_sum_mult_sub_one`):**
    `Coll(A, B) = (mA + 1) * (mB + 1) - |A + B| = ∑_{s ∈ A + B} (r_{A+B}(s) - 1)`. -/
theorem abCollisions_eq_sum_mult_sub_one (A B : ℕ → ℕ) (mA mB : ℕ) :
    abCollisions A B mA mB = ∑ s ∈ abSumSet A B mA mB, (abSumMult A B mA mB s - 1) := by
  unfold abCollisions
  rw [← abSumMult_sum_eq A B mA mB]
  have hadd : (∑ s ∈ abSumSet A B mA mB, (abSumMult A B mA mB s - 1)) +
      (abSumSet A B mA mB).card =
      ∑ s ∈ abSumSet A B mA mB, abSumMult A B mA mB s := by
    have hcard_one : (abSumSet A B mA mB).card = ∑ _ ∈ abSumSet A B mA mB, (1 : ℕ) := by simp
    rw [hcard_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h1 : 1 ≤ abSumMult A B mA mB s := (abSumMult_pos_iff A B mA mB s).mpr hs
    omega
  omega

/-- **`L^1` Reference-Profile Variation & Window-Excess Collision Lower Bounds:**
    For ANY ambient `U : Finset ℕ` containing `A + B`, ANY window `W ⊆ U`, and ANY profile `w : ℕ → ℝ`:
    1. `Coll(A, B) ≥ ∑_{s ∈ U} |r_{A+B}(s) - w(s)| - ∑_{s ∈ U} |1_{A+B}(s) - w(s)|`;
    2. `Coll(A, B) ≥ ∑_{s ∈ W} (w(s) - 1) - ∑_{s ∈ W} |r_{A+B}(s) - w(s)|`;
    3. Exact discrete window pigeonhole: `(∑_{s ∈ W} r_{A+B}(s)) - |W| ≤ Coll(A, B)`. -/
theorem abCollisions_ge_l1_profile_and_window (A B : ℕ → ℕ) (mA mB : ℕ)
    (U W : Finset ℕ) (w : ℕ → ℝ)
    (hU : abSumSet A B mA mB ⊆ U) (hW : W ⊆ U) :
    let S := abSumSet A B mA mB
    let r := abSumMult A B mA mB
    (∑ s ∈ U, |(r s : ℝ) - w s|) -
      (∑ s ∈ U, |(if s ∈ S then (1 : ℝ) else 0) - w s|) ≤
      (abCollisions A B mA mB : ℝ) ∧
    (∑ s ∈ W, (w s - 1)) - (∑ s ∈ W, |(r s : ℝ) - w s|) ≤
      (abCollisions A B mA mB : ℝ) ∧
    (∑ s ∈ W, r s) - W.card ≤ abCollisions A B mA mB := by
  intro S r
  have hr_zero : ∀ s, s ∉ S → r s = 0 := by
    intro s hs
    by_contra hne
    have h1 : 1 ≤ r s := Nat.pos_of_ne_zero hne
    exact hs ((abSumMult_pos_iff A B mA mB s).mp h1)
  have hcoll_U : (abCollisions A B mA mB : ℝ) =
      ∑ s ∈ U, ((r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)) := by
    rw [abCollisions_eq_sum_mult_sub_one, Nat.cast_sum]
    have hsplit : ∑ s ∈ U, ((r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)) =
        ∑ s ∈ S, ((r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)) := by
      symm
      refine Finset.sum_subset hU fun s _ hs_not => ?_
      simp [hs_not, hr_zero s hs_not]
    rw [hsplit]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h1 : 1 ≤ r s := (abSumMult_pos_iff A B mA mB s).mpr hs
    change ((r s - 1 : ℕ) : ℝ) = (r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)
    rw [Nat.cast_sub h1, Nat.cast_one]
    simp [hs]
  have hterm_nn : ∀ s, 0 ≤ (r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0) := by
    intro s
    by_cases hs : s ∈ S
    · have h1 : 1 ≤ r s := (abSumMult_pos_iff A B mA mB s).mpr hs
      have h1R : (1 : ℝ) ≤ (r s : ℝ) := by exact_mod_cast h1
      have hite : (if s ∈ S then (1 : ℝ) else 0) = 1 := by simp [hs]
      rw [hite]; linarith
    · simp [hs, hr_zero s hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoll_U, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have htri := abs_sub_abs_le_abs_sub ((r s : ℝ) - w s)
      ((if s ∈ S then (1 : ℝ) else 0) - w s)
    have hsimp : ((r s : ℝ) - w s) - ((if s ∈ S then (1 : ℝ) else 0) - w s) =
        (r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0) := by ring
    rw [hsimp, abs_of_nonneg (hterm_nn s)] at htri
    exact htri
  · have hW_le : ∑ s ∈ W, ((r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)) ≤
        (abCollisions A B mA mB : ℝ) := by
      rw [hcoll_U]
      exact Finset.sum_le_sum_of_subset_of_nonneg hW (fun s _ _ => hterm_nn s)
    have hpt : (∑ s ∈ W, (w s - 1)) - (∑ s ∈ W, |(r s : ℝ) - w s|) ≤
        ∑ s ∈ W, ((r s : ℝ) - (if s ∈ S then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have habs := (abs_le.mp (le_rfl : |(r s : ℝ) - w s| ≤ |(r s : ℝ) - w s|)).1
      have hind_le : (if s ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    exact le_trans hpt hW_le
  · have hcoll_N : abCollisions A B mA mB = ∑ s ∈ U, (r s - if s ∈ S then 1 else 0) := by
      rw [abCollisions_eq_sum_mult_sub_one]
      change ∑ s ∈ S, (r s - 1) = ∑ s ∈ U, (r s - if s ∈ S then 1 else 0)
      have hcongr : ∑ s ∈ S, (r s - 1) = ∑ s ∈ S, (r s - if s ∈ S then 1 else 0) :=
        Finset.sum_congr rfl fun s hs => by simp [hs]
      rw [hcongr]
      refine Finset.sum_subset hU fun s _ hs_not => ?_
      simp [hs_not, hr_zero s hs_not]
    have hW_N : ∑ s ∈ W, (r s - if s ∈ S then 1 else 0) ≤ abCollisions A B mA mB := by
      rw [hcoll_N]
      exact Finset.sum_le_sum_of_subset hW
    have hsub_sum : (∑ s ∈ W, r s) - W.card ≤ ∑ s ∈ W, (r s - if s ∈ S then 1 else 0) := by
      have h1 : ∑ s ∈ W, r s ≤ (∑ s ∈ W, (r s - if s ∈ S then 1 else 0)) + W.card := by
        have hcard1 : W.card = ∑ _ ∈ W, (1 : ℕ) := by simp
        rw [hcard1, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hs : s ∈ S
        · simp [hs]; omega
        · simp [hs]
      omega
    exact le_trans hsub_sum hW_N

/-- **Exact Additive Energy – Difference Multiplicity Dot-Product Identity:**
    For strictly increasing `A = prefixSum dA` (`∀ i < mA, 1 ≤ dA i`) and `B = prefixSum dB`
    (`∀ j < mB, 1 ≤ dB j`), for any `D > A(mA)`:
    `E(A, B) = (mA + 1) * (mB + 1) + 2 * ∑_{1 ≤ d < D} r_{A-A}(d) * r_{B-B}(d)`. -/
theorem abEnergy_eq_diag_add_two_diffMult_dot (dA dB : ℕ → ℕ) (mA mB D : ℕ)
    (hposA : ∀ i < mA, 1 ≤ dA i) (hposB : ∀ j < mB, 1 ≤ dB j)
    (hD : prefixSum dA mA < D) :
    abEnergy (prefixSum dA) (prefixSum dB) mA mB =
      (mA + 1) * (mB + 1) +
      2 * ∑ d ∈ Finset.Ico 1 D, asymDiffMult dA mA d * asymDiffMult dB mB d := by
  set A := prefixSum dA
  set B := prefixSum dB
  have hstrictA : ∀ {i₁ i₂ : ℕ}, i₁ < i₂ → i₂ ≤ mA → A i₁ < A i₂ := by
    intro i₁ i₂ hlt hle
    have hsub := prefixSum_sub_eq_sum_Ico_local dA (le_of_lt hlt)
    have hle1 := Finset.single_le_sum (f := dA) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
    have := hposA i₁ (lt_of_lt_of_le hlt hle)
    dsimp only [A]; omega
  have hstrictB : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ mB → B j₁ < B j₂ := by
    intro j₁ j₂ hlt hle
    have hsub := prefixSum_sub_eq_sum_Ico_local dB (le_of_lt hlt)
    have hle1 := Finset.single_le_sum (f := dB) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
    have := hposB j₁ (lt_of_lt_of_le hlt hle)
    dsimp only [B]; omega
  let Dom := Finset.range (mA + 1) ×ˢ Finset.range (mB + 1)
  let Quad := (Dom ×ˢ Dom).filter (fun q => A q.1.1 + B q.1.2 = A q.2.1 + B q.2.2)
  -- Step 1: abEnergy = Quad.card
  have hE_eq : abEnergy A B mA mB = Quad.card := by
    unfold abEnergy abSumMult
    have hfib : Quad.card = ∑ s ∈ abSumSet A B mA mB,
        (Quad.filter (fun q => A q.1.1 + B q.1.2 = s)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q
        simp only [Quad, Dom, Finset.mem_filter, Finset.mem_biUnion, abSumSet, Finset.mem_image,
          Finset.mem_product]
        constructor
        · intro ⟨⟨hq1, hq2⟩, heq⟩
          exact ⟨A q.1.1 + B q.1.2, ⟨q.1, hq1, rfl⟩, ⟨⟨hq1, hq2⟩, heq⟩, rfl⟩
        · rintro ⟨s, _, ⟨⟨hq1, hq2⟩, heq⟩, _⟩
          exact ⟨⟨hq1, hq2⟩, heq⟩
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have e1 := (Finset.mem_filter.mp hq1).2
        have e2 := (Finset.mem_filter.mp hq2).2
        exact hne (e1.symm.trans e2)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    let Fs := Dom.filter (fun p => A p.1 + B p.2 = s)
    have hbij : Quad.filter (fun q => A q.1.1 + B q.1.2 = s) = Fs ×ˢ Fs := by
      ext ⟨p₁, p₂⟩
      simp only [Quad, Fs, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp1, hp2⟩, heq⟩, hs⟩
        exact ⟨⟨hp1, hs⟩, hp2, heq.symm.trans hs⟩
      · rintro ⟨⟨hp1, hs1⟩, hp2, hs2⟩
        exact ⟨⟨⟨hp1, hp2⟩, hs1.trans hs2.symm⟩, hs1⟩
    rw [hbij, Finset.card_product, sq]
  rw [hE_eq]
  -- Step 2: Partition Quad into Diag (p₁.1 = p₂.1), Lt (p₁.1 < p₂.1), Gt (p₂.1 < p₁.1)
  let Q_eq := Quad.filter (fun q => q.1.1 = q.2.1)
  let Q_lt := Quad.filter (fun q => q.1.1 < q.2.1)
  let Q_gt := Quad.filter (fun q => q.2.1 < q.1.1)
  have hdisj_eq_lt : Disjoint Q_eq Q_lt := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
  have hdisj_u_gt : Disjoint (Q_eq ∪ Q_lt) Q_gt := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · have := (Finset.mem_filter.mp h1a).2; omega
    · have := (Finset.mem_filter.mp h1b).2; omega
  have hunion : (Q_eq ∪ Q_lt) ∪ Q_gt = Quad := by
    ext q; simp only [Q_eq, Q_lt, Q_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    · intro hq
      rcases lt_trichotomy q.1.1 q.2.1 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hq, hlt⟩)
      · exact Or.inl (Or.inl ⟨hq, heq⟩)
      · exact Or.inr ⟨hq, hgt⟩
  have hsplit_card : Quad.card = Q_eq.card + Q_lt.card + Q_gt.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj_u_gt,
      Finset.card_union_of_disjoint hdisj_eq_lt]
  -- Evaluate Q_eq.card = (mA + 1) * (mB + 1)
  have hQ_eq_card : Q_eq.card = (mA + 1) * (mB + 1) := by
    have himg : Q_eq = Dom.image (fun p => (p, p)) := by
      ext ⟨p₁, p₂⟩
      simp only [Q_eq, Quad, Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, hsum⟩, heq1⟩
        have heqB : B p₁.2 = B p₂.2 := by rw [heq1] at hsum; omega
        have heq2 : p₁.2 = p₂.2 := by
          rcases lt_trichotomy p₁.2 p₂.2 with h1 | h2 | h3
          · exact absurd heqB (ne_of_lt (hstrictB h1 (by omega)))
          · exact h2
          · exact absurd heqB (ne_of_gt (hstrictB h3 (by omega)))
        exact ⟨p₁, ⟨hp1a, hp1b⟩, by ext <;> simp [heq1, heq2]⟩
      · rintro ⟨p, ⟨hpa, hpb⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨hpa, hpb⟩, ⟨hpa, hpb⟩⟩, rfl⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp [Dom]
  -- Swap bijection Q_gt.card = Q_lt.card
  have hQ_gt_eq_lt : Q_gt.card = Q_lt.card := by
    have himg : Q_gt = Q_lt.image Prod.swap := by
      ext ⟨p₁, p₂⟩
      simp only [Q_gt, Q_lt, Quad, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.swap]
      constructor
      · rintro ⟨⟨⟨hp1, hp2⟩, hsum⟩, hlt⟩
        exact ⟨(p₂, p₁), ⟨⟨⟨hp2, hp1⟩, hsum.symm⟩, hlt⟩, rfl⟩
      · rintro ⟨⟨q₁, q₂⟩, ⟨⟨⟨hq1, hq2⟩, hsum⟩, hlt⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hq2, hq1⟩, hsum.symm⟩, hlt⟩
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
  -- Evaluate Q_lt.card = ∑_{d ∈ Ico 1 D} asymDiffMult dA mA d * asymDiffMult dB mB d
  have hQ_lt_card : Q_lt.card = ∑ d ∈ Finset.Ico 1 D, asymDiffMult dA mA d * asymDiffMult dB mB d := by
    have hfib : Q_lt = (Finset.Ico 1 D).biUnion
        (fun d => Q_lt.filter (fun q => A q.2.1 - A q.1.1 = d)) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
      constructor
      · intro hq
        have hqQ := (Finset.mem_filter.mp hq).1
        have hlt := (Finset.mem_filter.mp hq).2
        simp only [Quad, Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqQ
        have hA_lt : A q.1.1 < A q.2.1 := hstrictA hlt (by omega)
        have hA_le_mA : A q.2.1 ≤ A mA := by
          by_cases heq : q.2.1 = mA
          · rw [heq]
          · exact le_of_lt (hstrictA (by omega) le_rfl)
        exact ⟨A q.2.1 - A q.1.1, ⟨by omega, by omega⟩, hq, rfl⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    conv_lhs => rw [hfib]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d hd => ?_
      unfold asymDiffMult
      let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
        fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2))
      have himg : (Q_lt.filter (fun q => A q.2.1 - A q.1.1 = d)).image f =
          asymDiffPairs dA mA d ×ˢ asymDiffPairs dB mB d := by
        ext ⟨⟨i₁, i₂⟩, ⟨j₂, j₁⟩⟩
        simp only [Finset.mem_image, Finset.mem_filter, Q_lt, Quad, Dom, asymDiffPairs,
          Finset.mem_product, Finset.mem_range, f]
        constructor
        · rintro ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨⟨⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hsum⟩, halt⟩, hAd⟩, heq⟩
          dsimp only at *
          rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
          rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          have hA_lt : A a₁ < A a₂ := hstrictA halt (by omega)
          have hB_gt : B b₂ < B b₁ := by omega
          have hb_lt : b₂ < b₁ := by
            by_contra hge
            by_cases hbe : b₁ = b₂
            · subst hbe; omega
            · have := hstrictB (by omega : b₁ < b₂) (by omega); omega
          dsimp only [A, B] at *
          exact ⟨⟨⟨ha1, ha2⟩, halt, hAd⟩, ⟨⟨hb2, hb1⟩, hb_lt, by omega⟩⟩
        · rintro ⟨⟨⟨hi1, hi2⟩, hilt, hAd⟩, ⟨⟨hj2, hj1⟩, hjlt, hBd⟩⟩
          have hA_le : A i₁ ≤ A i₂ := le_of_lt (hstrictA hilt (by omega))
          have hB_le : B j₂ ≤ B j₁ := le_of_lt (hstrictB hjlt (by omega))
          exact ⟨((i₁, j₁), (i₂, j₂)),
            ⟨⟨⟨⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩, by dsimp only [A, B] at *; omega⟩, hilt⟩, hAd⟩, rfl⟩
      have hinj_f : Function.Injective f := by
        intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩ hfeq
        dsimp only [f] at hfeq
        rcases Prod.mk.inj hfeq with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rfl
      rw [← Finset.card_image_of_injective _ hinj_f, himg, Finset.card_product]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsplit_card, hQ_eq_card, hQ_gt_eq_lt, hQ_lt_card]
  ring

/-- **Exact Universal Energy–Collision–Spike Decomposition (`abCollisions_energy_spike_identity`):**
    For EVERY multiplicity cap `R ≥ 1` and ANY sequences `A, B`:
    `R * Coll(A, B) + ∑_{r(s) > R} (r(s) - 1)(r(s) - R) = (E(A, B) - N) + ∑_{r(s) ≤ R} (r(s) - 1)(R - r(s))`.
    In particular (`abCollisions_ge_diffMult_dot_of_cap`), when `r_{A+B}(s) ≤ R` everywhere on
    strictly increasing wings `A = prefixSum dA, B = prefixSum dB`,
    `2 * ∑_{1 ≤ d < D} r_{A-A}(d) * r_{B-B}(d) ≤ R * Coll(A, B)`! -/
theorem abCollisions_energy_spike_identity (A B : ℕ → ℕ) (mA mB R : ℕ) (hR : 1 ≤ R) :
    let S := abSumSet A B mA mB
    let r := abSumMult A B mA mB
    R * abCollisions A B mA mB +
      (∑ s ∈ S.filter (fun s => R < r s), (r s - 1) * (r s - R)) =
    (abEnergy A B mA mB - (mA + 1) * (mB + 1)) +
      (∑ s ∈ S.filter (fun s => r s ≤ R), (r s - 1) * (R - r s)) := by
  intro S r
  have hcoll := abCollisions_eq_sum_mult_sub_one A B mA mB
  have hN := (abSumMult_sum_eq A B mA mB).symm
  unfold abEnergy
  change R * abCollisions A B mA mB +
      (∑ s ∈ S.filter (fun s => R < r s), (r s - 1) * (r s - R)) =
    ((∑ s ∈ S, (r s) ^ 2) - (mA + 1) * (mB + 1)) +
      (∑ s ∈ S.filter (fun s => r s ≤ R), (r s - 1) * (R - r s))
  rw [hcoll, hN, Finset.mul_sum]
  have hE_sub : (∑ s ∈ S, (r s) ^ 2) - (∑ s ∈ S, r s) = ∑ s ∈ S, ((r s) ^ 2 - r s) := by
    have hadd : (∑ s ∈ S, ((r s) ^ 2 - r s)) + (∑ s ∈ S, r s) = ∑ s ∈ S, (r s) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have h1 : 1 ≤ r s := (abSumMult_pos_iff A B mA mB s).mpr hs
      have hle : r s ≤ (r s) ^ 2 := by nlinarith
      omega
    omega
  rw [hE_sub]
  -- Split both sums over S into r s ≤ R and R < r s
  have hsplit_S : ∀ f : ℕ → ℕ,
      ∑ s ∈ S, f s = (∑ s ∈ S.filter (fun s => r s ≤ R), f s) +
        (∑ s ∈ S.filter (fun s => R < r s), f s) := by
    intro f
    have hdisj : Disjoint (S.filter (fun s => r s ≤ R)) (S.filter (fun s => R < r s)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : S.filter (fun s => r s ≤ R) ∪ S.filter (fun s => R < r s) = S := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      · intro hs; by_cases h : r s ≤ R
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, by omega⟩
    rw [← Finset.sum_union hdisj, hun]
  rw [hsplit_S (fun s => R * (r s - 1)), hsplit_S (fun s => (r s) ^ 2 - r s)]
  have hlow : (∑ s ∈ S.filter (fun s => r s ≤ R), R * (r s - 1)) =
      (∑ s ∈ S.filter (fun s => r s ≤ R), ((r s) ^ 2 - r s)) +
      (∑ s ∈ S.filter (fun s => r s ≤ R), (r s - 1) * (R - r s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsS := (Finset.mem_filter.mp hs).1
    have hleR := (Finset.mem_filter.mp hs).2
    have h1 : 1 ≤ r s := (abSumMult_pos_iff A B mA mB s).mpr hsS
    zify [h1, hleR]
    have : (r s : ℤ) ≤ (r s : ℤ) ^ 2 := by nlinarith
    zify [this]
    ring
  have hhigh : (∑ s ∈ S.filter (fun s => R < r s), R * (r s - 1)) +
      (∑ s ∈ S.filter (fun s => R < r s), (r s - 1) * (r s - R)) =
      ∑ s ∈ S.filter (fun s => R < r s), ((r s) ^ 2 - r s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hgtR : R ≤ r s := le_of_lt (Finset.mem_filter.mp hs).2
    have h1 : 1 ≤ r s := le_trans hR hgtR
    have hsq : r s ≤ (r s) ^ 2 := by nlinarith
    zify [h1, hgtR, hsq]
    ring
  omega

/-- Bounded-multiplicity corollary: if `r_{A+B}(s) ≤ R` everywhere (`R ≥ 1`), then
    `2 * ∑_{1 ≤ d < D} r_{A-A}(d) * r_{B-B}(d) ≤ R * Coll(A, B)`. -/
theorem abCollisions_ge_diffMult_dot_of_cap (dA dB : ℕ → ℕ) (mA mB D R : ℕ)
    (hR : 1 ≤ R)
    (hposA : ∀ i < mA, 1 ≤ dA i) (hposB : ∀ j < mB, 1 ≤ dB j)
    (hD : prefixSum dA mA < D)
    (hcap : ∀ s ∈ abSumSet (prefixSum dA) (prefixSum dB) mA mB,
      abSumMult (prefixSum dA) (prefixSum dB) mA mB s ≤ R) :
    2 * (∑ d ∈ Finset.Ico 1 D, asymDiffMult dA mA d * asymDiffMult dB mB d) ≤
      R * abCollisions (prefixSum dA) (prefixSum dB) mA mB := by
  have hid := abCollisions_energy_spike_identity (prefixSum dA) (prefixSum dB) mA mB R hR
  dsimp only at hid
  have hemp : (abSumSet (prefixSum dA) (prefixSum dB) mA mB).filter
      (fun s => R < abSumMult (prefixSum dA) (prefixSum dB) mA mB s) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have h1 := (Finset.mem_filter.mp hs).1
    have h2 := (Finset.mem_filter.mp hs).2
    have := hcap s h1
    omega
  rw [hemp, Finset.sum_empty, add_zero,
      abEnergy_eq_diag_add_two_diffMult_dot dA dB mA mB D hposA hposB hD] at hid
  omega

end Erdos34Mathlib

/-! ## Axiom Audits for Every Exported Theorem -/

#print axioms Erdos34Mathlib.topQuarter_real_budget_cap
#print axioms Erdos34Mathlib.topQuarter_asym_real_budget_cap
#print axioms Erdos34Mathlib.parabolic_wing_topQuarter_true_threshold
#print axioms Erdos34Mathlib.parabolic_wing_top45_symmetric_threshold
#print axioms Erdos34Mathlib.parabolic_wing_top45_asymmetric_threshold
#print axioms Erdos34Mathlib.asymParabolicP1_half_iff
#print axioms Erdos34Mathlib.AsymParabolicP1.symm
#print axioms Erdos34Mathlib.AsymDistinctPosStepsP2.symm
#print axioms Erdos34Mathlib.asymStepSet_props
#print axioms Erdos34Mathlib.distinct_pos_sum_excess_sq_general
#print axioms Erdos34Mathlib.distinct_pos_sum_excess_quantitative_general
#print axioms Erdos34Mathlib.asym_step_set_rigidity
#print axioms Erdos34Mathlib.asym_step_set_rigidity_matched
#print axioms Erdos34Mathlib.asym_pointwise_step_rigidity_parametric
#print axioms Erdos34Mathlib.asym_pointwise_step_rigidity
#print axioms Erdos34Mathlib.slope_localized_residue_capacity
#print axioms Erdos34Mathlib.asym_localized_capacity_both_wings
#print axioms Erdos34Mathlib.asym_two_wing_capacity_M_le_4
#print axioms Erdos34Mathlib.asym_strict_asymmetry_kills_Mod4
#print axioms Erdos34Mathlib.asym_diff_mult_sum_le_min
#print axioms Erdos34Mathlib.asym_small_diff_mult_run_split
#print axioms Erdos34Mathlib.asym_small_diff_mult_extinction
#print axioms Erdos34Mathlib.asym_small_diff_mult_ratio_bound
#print axioms Erdos34Mathlib.abSumMult_pos_iff
#print axioms Erdos34Mathlib.abSumMult_sum_eq
#print axioms Erdos34Mathlib.abCollisions_eq_sum_mult_sub_one
#print axioms Erdos34Mathlib.abCollisions_ge_l1_profile_and_window
#print axioms Erdos34Mathlib.abEnergy_eq_diag_add_two_diffMult_dot
#print axioms Erdos34Mathlib.abCollisions_energy_spike_identity
#print axioms Erdos34Mathlib.abCollisions_ge_diffMult_dot_of_cap

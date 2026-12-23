module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

/-!
# Track 2: Parabolic Tip-Wing `A + B` Anti-Tiling Obstructions & `(P1)+(P2)` Rigidity (Mathlib 4)

Formal Mathlib 4 (`v4.37.0`) formalization of the Track 2 Parabolic Tip-Wing `A + B` Anti-Tiling
theorems for Erdős Problem #34 with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, and
ZERO warnings.

## Main Definitions
- `prefixSum d k = ∑ i ∈ Finset.range k, d i`: prefix sums (`A 0 = 0`, `A (k+1) = A k + d k`).
- `ParabolicP1 m δ dA dB`: hypothesis `(P1)`, `|A k - k^2| ≤ δ m^2` and `|B k - k^2| ≤ δ m^2`
  for all `k ≤ m`.
- `DistinctPosStepsP2 m dA dB`: hypothesis `(P2)`, the `2 * m` steps `dA 0..m-1, dB 0..m-1` are
  pairwise distinct positive integers (`≥ 1`).
- `stepSet dA dB k`: the `2 * k`-element set `{dA 0, …, dA (k-1), dB 0, …, dB (k-1)}`.
- `parabolicRho z`: continuous parabolic convolution density `π/4` on `[0, 1]` and
  `π/4 - arccos(1/√z)` on `[1, 2]`.
- `diffMult dA m d`: difference multiplicity `r_{A-A}(d) = |{(i, j) : 0 ≤ i < j ≤ m, A j - A i = d}|`.

## Main Formal Theorems

### Section 1: Part 1 Obstructions (under `(P1)` alone)
- `collisionFree_translate_inter_card_le_one` & `debruijn_clique_duality_bound`:
  3-line clique duality obstruction for shifted de Bruijn / collision-free coverings.
- `card_residue_class_Icc_le`, `card_residue_class_Ico_le`, `card_residue_class_diam_le`:
  exact residue-class window capacity bounds.
- `block_crt_pair_card_le` & `block_crt_pigeonhole_collapse`:
  Block-CRT `M = K^2` pigeonhole collapse `|A + B| ≤ (2 / K) m^2 + K^2 → 0`.
- `parabolic_rho_integral_one` & `parabolic_rho_sq_integral_ln2`:
  exact FTC evaluations `∫_0^2 ρ(z) dz = 1` and `∫_0^2 ρ(z)^2 dz = Real.log 2`.

### Section 2: Theorem 1 — Step-Set & Pointwise Step Rigidity under `(P1) + (P2)`
- `distinct_pos_sum_excess_identity`, `distinct_pos_sum_excess_sq`,
  `distinct_pos_sum_excess_quantitative`: exact combinatorial excess decomposition,
  `∑_{x ∈ S} x ≥ k(2k+1) + r^2`, and quantitative excess bound for both oversized and missing steps.
- `parabolic_P1_P2_delta_lower_bound`: unconditional lower bound `1 ≤ 2 δ m` (and `1 ≤ δ` at `m = 1`).
- `step_set_rigidity_P1_P2`: `r^2 ≤ 2 δ m^2` and `r ≤ √(2 δ) m` for all `k ≤ m`.
- `pointwise_step_rigidity_parametric` & `pointwise_step_rigidity_P1_P2`:
  pointwise step rigidity with `|B_bad_A| + |B_bad_B| ≤ 2 δ^(1/3) m` and
  `|dA i - 2 i|, |dB j - 2 j| ≤ 4 δ^(1/3) m` outside `B_bad`.

### Section 3: Theorem 2 — Exact Localized Capacity Bound `M ≤ 4`
- `global_residue_capacity_bound` & `global_capacity_rules_out_K_sq`:
  global capacity inside `{1, …, 2m}` forces `M ≤ 4K` (for `L > 8K`) and rules out `M = K^2`
  for all `K > 4` and `L ≥ 2K`.
- `localized_residue_capacity_bound` & `localized_residue_capacity_M_le_4`:
  localized step-window capacity under `(P1) + (P2)` forces the exact ceiling `M ≤ 4`
  whenever `L / 2 ≤ |I|` and `36 δ^(1/3) m + 10 < L`.

### Section 4: Theorem 3 — Small-Difference Multiplicity Extinction under `(P1) + (P2)`
- `diff_mult_sum_le_min_d_2m`: unconditional pure-`(P2)` bound `r_{A-A}(d) + r_{B-B}(d) ≤ min d (2 m)`.
- `small_diff_mult_run_split`: exact run-length split for all `d` and all `K ≥ 1`,
  `r_{A-A}(d) ≤ K |B_bad| + K (E + 1) + d / (2 K) + E / 2 + 1`.
- `small_diff_mult_extinction_P1_P2` & `small_diff_mult_ratio_bound`:
  optimized `(P1) + (P2)` bound `r_{A-A}(d) ≤ 2 √(3 d δ^(1/3) m) + 8 δ^(1/3) m + 2`,
  yielding `r_{A-A}(d) / m ≤ 2 √(3 C) δ^(1/6) + 8 δ^(1/3) + 2 / m` for all `d ≤ C m`.
-/

public section

namespace Erdos34Mathlib

open Real Set Finset intervalIntegral
open scoped Pointwise

/-! ## Core Definitions: Parabolic `(P1)` and Distinct Positive Steps `(P2)` -/

/-- Prefix sum `A(k) = ∑_{i < k} d(i)` satisfying `A(0) = 0` and `A(k + 1) = A(k) + d(k)`. -/
def prefixSum (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, d i

theorem prefixSum_zero (d : ℕ → ℕ) : prefixSum d 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (d : ℕ → ℕ) (k : ℕ) :
    prefixSum d (k + 1) = prefixSum d k + d k := by
  simp [prefixSum, Finset.sum_range_succ]

/-- Hypothesis `(P1)`: `L^∞` parabolic prefix approximation `|A(k) - k^2| ≤ δ m^2` and
    `|B(k) - k^2| ≤ δ m^2` for all `0 ≤ k ≤ m`. -/
def ParabolicP1 (m : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ) : Prop :=
  ∀ k ≤ m,
    |(prefixSum dA k : ℝ) - (k : ℝ) ^ 2| ≤ δ * (m : ℝ) ^ 2 ∧
    |(prefixSum dB k : ℝ) - (k : ℝ) ^ 2| ≤ δ * (m : ℝ) ^ 2

/-- Hypothesis `(P2)`: The `2 * m` steps `dA 0..m-1` and `dB 0..m-1` are pairwise distinct
    positive integers (`≥ 1`). -/
def DistinctPosStepsP2 (m : ℕ) (dA dB : ℕ → ℕ) : Prop :=
  (∀ i < m, 1 ≤ dA i) ∧
  (∀ j < m, 1 ≤ dB j) ∧
  (∀ i₁ < m, ∀ i₂ < m, dA i₁ = dA i₂ → i₁ = i₂) ∧
  (∀ j₁ < m, ∀ j₂ < m, dB j₁ = dB j₂ → j₁ = j₂) ∧
  (∀ i < m, ∀ j < m, dA i ≠ dB j)

/-- Combined set of the first `k` steps from `A` and the first `k` steps from `B`. -/
def stepSet (dA dB : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).image dA ∪ (Finset.range k).image dB

lemma ParabolicP1.symm {m : ℕ} {δ : ℝ} {dA dB : ℕ → ℕ}
    (h : ParabolicP1 m δ dA dB) : ParabolicP1 m δ dB dA :=
  fun k hk => ⟨(h k hk).2, (h k hk).1⟩

lemma DistinctPosStepsP2.symm {m : ℕ} {dA dB : ℕ → ℕ}
    (h : DistinctPosStepsP2 m dA dB) : DistinctPosStepsP2 m dB dA :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun i hi j hj heq => h.2.2.2.2 j hj i hi heq.symm⟩

lemma stepSet_card_eq {m k : ℕ} {dA dB : ℕ → ℕ}
    (hP2 : DistinctPosStepsP2 m dA dB) (hk : k ≤ m) :
    (stepSet dA dB k).card = 2 * k := by
  unfold stepSet
  have hdisj : Disjoint ((Finset.range k).image dA) ((Finset.range k).image dB) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
    exact hP2.2.2.2.2 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
      j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) hEq.symm
  have hcardA : ((Finset.range k).image dA).card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i₁ hi₁ i₂ hi₂ hEq
      exact hP2.2.2.1 i₁ (lt_of_lt_of_le (Finset.mem_range.mp hi₁) hk)
        i₂ (lt_of_lt_of_le (Finset.mem_range.mp hi₂) hk) hEq
  have hcardB : ((Finset.range k).image dB).card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro j₁ hj₁ j₂ hj₂ hEq
      exact hP2.2.2.2.1 j₁ (lt_of_lt_of_le (Finset.mem_range.mp hj₁) hk)
        j₂ (lt_of_lt_of_le (Finset.mem_range.mp hj₂) hk) hEq
  rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  omega

lemma stepSet_zero_not_mem {m k : ℕ} {dA dB : ℕ → ℕ}
    (hP2 : DistinctPosStepsP2 m dA dB) (hk : k ≤ m) :
    0 ∉ stepSet dA dB k := by
  unfold stepSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
  refine ⟨fun i hi h0 => ?_, fun j hj h0 => ?_⟩
  · have := hP2.1 i (lt_of_lt_of_le hi hk); omega
  · have := hP2.2.1 j (lt_of_lt_of_le hj hk); omega

lemma stepSet_sum_eq {m k : ℕ} {dA dB : ℕ → ℕ}
    (hP2 : DistinctPosStepsP2 m dA dB) (hk : k ≤ m) :
    ∑ x ∈ stepSet dA dB k, x = prefixSum dA k + prefixSum dB k := by
  unfold stepSet prefixSum
  have hdisj : Disjoint ((Finset.range k).image dA) ((Finset.range k).image dB) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
    exact hP2.2.2.2.2 i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
      j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) hEq.symm
  rw [Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image]
    intro i₁ hi₁ i₂ hi₂ hEq
    exact hP2.2.2.1 i₁ (lt_of_lt_of_le (Finset.mem_range.mp hi₁) hk)
      i₂ (lt_of_lt_of_le (Finset.mem_range.mp hi₂) hk) hEq
  · rw [Finset.sum_image]
    intro j₁ hj₁ j₂ hj₂ hEq
    exact hP2.2.2.2.1 j₁ (lt_of_lt_of_le (Finset.mem_range.mp hj₁) hk)
      j₂ (lt_of_lt_of_le (Finset.mem_range.mp hj₂) hk) hEq

/-! ## Section 1: Part 1 Obstructions (under `(P1)` alone) -/

/-- **3-Line Clique Lemma:** If `R, S ⊂ ℤ` are collision-free (`r₁ + s₁ = r₂ + s₂ → r₁ = r₂ ∧ s₁ = s₂`),
    then every pair of translates `a + R` and `c - S` intersects in at most one point. -/
theorem collisionFree_translate_inter_card_le_one (R S : Finset ℤ)
    (hcf : ∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ s₁ ∈ S, ∀ s₂ ∈ S, r₁ + s₁ = r₂ + s₂ → r₁ = r₂ ∧ s₁ = s₂)
    (a c : ℤ) :
    ((R.image (fun r => a + r)) ∩ (S.image (fun s => c - s))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_inter, Finset.mem_image] at hx hy
  rcases hx with ⟨⟨r₁, hr₁, hxr₁⟩, ⟨s₁, hs₁, hxs₁⟩⟩
  rcases hy with ⟨⟨r₂, hr₂, hyr₂⟩, ⟨s₂, hs₂, hys₂⟩⟩
  have hsum : r₁ + s₁ = r₂ + s₂ := by linarith
  have ⟨hr, _⟩ := hcf r₁ hr₁ r₂ hr₂ s₁ hs₁ s₂ hs₂ hsum
  linarith

/-- **3-Line Clique Duality Obstruction for Shifted de Bruijn / Collision-Free Covering:**
    For any collision-free pair `R, S ⊂ ℤ`, any probability distribution `p` on shifts `A ⊂ ℤ`,
    and any target weights `f : ℤ → ℝ` covered on `I` via `(p * 1_R)(r) ≥ λ f(r)`,
    every dual translate `c - S` satisfies `λ * ∑_{r ∈ (c - S) ∩ I} f(r) ≤ 1`. -/
theorem debruijn_clique_duality_bound (R S I A : Finset ℤ)
    (hcf : ∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ s₁ ∈ S, ∀ s₂ ∈ S, r₁ + s₁ = r₂ + s₂ → r₁ = r₂ ∧ s₁ = s₂)
    (p f : ℤ → ℝ) (lam : ℝ)
    (hp_nonneg : ∀ a ∈ A, 0 ≤ p a)
    (hp_sum : ∑ a ∈ A, p a = 1)
    (hcov : ∀ r ∈ I, lam * f r ≤ ∑ a ∈ A, if r - a ∈ R then p a else 0)
    (c : ℤ) :
    lam * (∑ r ∈ (S.image (fun s => c - s)) ∩ I, f r) ≤ 1 := by
  set W : Finset ℤ := (S.image (fun s => c - s)) ∩ I
  have h1 : lam * (∑ r ∈ W, f r) ≤ ∑ r ∈ W, ∑ a ∈ A, if r - a ∈ R then p a else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => hcov r (Finset.mem_inter.mp hr).2)
  have h2 : (∑ r ∈ W, ∑ a ∈ A, if r - a ∈ R then p a else 0) =
      ∑ a ∈ A, ∑ r ∈ W, if r - a ∈ R then p a else 0 := Finset.sum_comm
  have h3 : ∀ a ∈ A, (∑ r ∈ W, if r - a ∈ R then p a else 0) ≤ p a := by
    intro a ha
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : W.filter (fun r => r - a ∈ R) ⊆
        (R.image (fun r => a + r)) ∩ (S.image (fun s => c - s)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_inter, W] at hr
      simp only [Finset.mem_inter, Finset.mem_image]
      exact ⟨⟨r - a, hr.2, by ring⟩, by simpa only [Finset.mem_image] using hr.1.1⟩
    have hcard : (W.filter (fun r => r - a ∈ R)).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub)
        (collisionFree_translate_inter_card_le_one R S hcf a c)
    have hcardR : ((W.filter (fun r => r - a ∈ R)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith [hp_nonneg a ha]
  calc lam * (∑ r ∈ W, f r)
      ≤ ∑ r ∈ W, ∑ a ∈ A, if r - a ∈ R then p a else 0 := h1
    _ = ∑ a ∈ A, ∑ r ∈ W, if r - a ∈ R then p a else 0 := h2
    _ ≤ ∑ a ∈ A, p a := Finset.sum_le_sum h3
    _ = 1 := hp_sum

/-! ### Reusable Residue-Class Window Capacity Lemmas -/

/-- Core residue-class spacing lemma: any nonempty `X ⊂ ℤ` contained in a single residue class
    mod `M > 0` satisfies `(X.card - 1) * M ≤ X.max' - X.min'`. -/
theorem card_sub_one_mul_le_max_sub_min_of_modEq (X : Finset ℤ) (hne : X.Nonempty)
    (M : ℕ) (hM : 0 < M)
    (hmod : ∀ x ∈ X, ∀ y ∈ X, (M : ℤ) ∣ (x - y)) :
    ((X.card - 1 : ℕ) : ℤ) * (M : ℤ) ≤ X.max' hne - X.min' hne := by
  set x₀ : ℤ := X.min' hne
  set x₁ : ℤ := X.max' hne
  set D : ℕ := (x₁ - x₀).toNat
  have hx0_mem : x₀ ∈ X := Finset.min'_mem X hne
  have hx1_mem : x₁ ∈ X := Finset.max'_mem X hne
  have hD_cast : (D : ℤ) = x₁ - x₀ := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le X x₁ hx1_mem))
  have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  let f : ℤ → ℕ := fun x => ((x - x₀) / (M : ℤ)).toNat
  have hf_eq : ∀ x ∈ X, x = x₀ + (M : ℤ) * (f x : ℤ) := by
    intro x hx
    have hx_ge : 0 ≤ x - x₀ := sub_nonneg.mpr (Finset.min'_le X x hx)
    have hdvd : (M : ℤ) ∣ (x - x₀) := hmod x hx x₀ hx0_mem
    have hq_nonneg : 0 ≤ (x - x₀) / (M : ℤ) := Int.ediv_nonneg hx_ge (le_of_lt hMpos)
    have htoNat : (f x : ℤ) = (x - x₀) / (M : ℤ) := Int.toNat_of_nonneg hq_nonneg
    have hmul : (M : ℤ) * ((x - x₀) / (M : ℤ)) = x - x₀ := Int.mul_ediv_cancel' hdvd
    rw [htoNat, hmul]
    ring
  have hf_inj : Set.InjOn f X := by
    intro x hx y hy hxy
    have h1 := hf_eq x hx
    have h2 := hf_eq y hy
    rw [hxy] at h1
    linarith
  have hf_mem : X.image f ⊆ Finset.range (D / M + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hM]
    have hx_le : x ≤ x₁ := Finset.le_max' X x hx
    have hmulZ : ((f x * M : ℕ) : ℤ) ≤ (D : ℤ) := by
      have := hf_eq x hx
      push_cast
      linarith [hD_cast]
    exact_mod_cast hmulZ
  have hcard : X.card ≤ D / M + 1 := by
    calc X.card = (X.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range (D / M + 1)).card := Finset.card_le_card hf_mem
      _ = D / M + 1 := Finset.card_range _
  have hsub : (X.card - 1) * M ≤ D := by
    have h1 : X.card - 1 ≤ D / M := Nat.sub_le_of_le_add hcard
    exact le_trans (Nat.mul_le_mul_right M h1) (Nat.div_mul_le_self D M)
  have hsubZ : ((X.card - 1 : ℕ) : ℤ) * (M : ℤ) ≤ (D : ℤ) := by exact_mod_cast hsub
  linarith [hD_cast]

/-- Closed-interval residue capacity: inside `[a, a + W]`, any single residue class mod `M > 0`
    contains at most `W / M + 1` integers. -/
theorem card_residue_class_Icc_le (X : Finset ℤ) (a c : ℤ) (W M : ℕ) (hM : 0 < M)
    (hbounds : ∀ x ∈ X, a ≤ x ∧ x ≤ a + (W : ℤ))
    (hmod : ∀ x ∈ X, x ≡ c [ZMOD (M : ℤ)]) :
    X.card ≤ W / M + 1 := by
  by_cases hne : X.Nonempty
  · have hdiv : ∀ x ∈ X, ∀ y ∈ X, (M : ℤ) ∣ (x - y) := by
      intro x hx y hy
      have hxy : y ≡ x [ZMOD (M : ℤ)] := (hmod y hy).trans (hmod x hx).symm
      exact Int.modEq_iff_dvd.mp hxy
    have hgap := card_sub_one_mul_le_max_sub_min_of_modEq X hne M hM hdiv
    have hmin := (hbounds (X.min' hne) (Finset.min'_mem X hne)).1
    have hmax := (hbounds (X.max' hne) (Finset.max'_mem X hne)).2
    have hleZ : ((X.card - 1 : ℕ) : ℤ) * (M : ℤ) ≤ (W : ℤ) := by linarith
    have hleN : (X.card - 1) * M ≤ W := by exact_mod_cast hleZ
    have hdivN : X.card - 1 ≤ W / M := (Nat.le_div_iff_mul_le hM).mpr hleN
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Half-open-interval residue capacity: inside `[a, a + W)`, any single residue class mod `M > 0`
    contains at most `⌈W / M⌉ = (W + M - 1) / M` integers. -/
theorem card_residue_class_Ico_le (X : Finset ℤ) (a c : ℤ) (W M : ℕ) (hM : 0 < M)
    (hbounds : ∀ x ∈ X, a ≤ x ∧ x < a + (W : ℤ))
    (hmod : ∀ x ∈ X, x ≡ c [ZMOD (M : ℤ)]) :
    X.card ≤ (W + M - 1) / M := by
  by_cases hne : X.Nonempty
  · rcases hne with ⟨x, hx⟩
    have hWpos : 1 ≤ W := by
      have hb := hbounds x hx
      omega
    have hIcc := card_residue_class_Icc_le X a c (W - 1) M hM
      (fun y hy => by have hb := hbounds y hy; omega) hmod
    have heq : (W - 1) / M + 1 = (W + M - 1) / M := by
      have h1 : W + M - 1 = (W - 1) + M := by omega
      rw [h1, Nat.add_div_right _ hM]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Real-diameter residue capacity: any `X : Finset ℕ` lying in a single residue class mod `M > 0`
    with diameter `≤ W` (`0 ≤ W`) satisfies `|X| ≤ W / M + 1` (and `(|X| - 1) * M ≤ W` when nonempty). -/
theorem card_residue_class_diam_le (X : Finset ℕ) (c M : ℕ) (W : ℝ) (hM : 0 < M) (hW : 0 ≤ W)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, (x : ℝ) - (y : ℝ) ≤ W)
    (hmod : ∀ x ∈ X, x % M = c % M) :
    (X.card : ℝ) ≤ W / (M : ℝ) + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hne : X.Nonempty
  · let XZ : Finset ℤ := X.image (fun x : ℕ => (x : ℤ))
    have hneZ : XZ.Nonempty := hne.image _
    have hcardZ : XZ.card = X.card := Finset.card_image_of_injective X Nat.cast_injective
    have hdiv : ∀ x ∈ XZ, ∀ y ∈ XZ, (M : ℤ) ∣ (x - y) := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rw [← Int.modEq_iff_dvd]
      change (b : ℤ) % (M : ℤ) = (a : ℤ) % (M : ℤ)
      exact_mod_cast (hmod b hb).trans (hmod a ha).symm
    have hgap := card_sub_one_mul_le_max_sub_min_of_modEq XZ hneZ M hM hdiv
    rcases Finset.mem_image.mp (Finset.max'_mem XZ hneZ) with ⟨x₁, hx₁, hmaxEq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem XZ hneZ) with ⟨x₀, hx₀, hminEq⟩
    rw [← hmaxEq, ← hminEq, hcardZ] at hgap
    have hgapR : (((X.card - 1 : ℕ) : ℝ) * (M : ℝ)) ≤ (x₁ : ℝ) - (x₀ : ℝ) := by
      exact_mod_cast hgap
    have hcard_pos : 1 ≤ X.card := Finset.one_le_card.mpr hne
    have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hcast] at hgapR
    have hle : ((X.card : ℝ) - 1) * (M : ℝ) ≤ W := le_trans hgapR (hdiam x₁ hx₁ x₀ hx₀)
    have hdivR : (X.card : ℝ) - 1 ≤ W / (M : ℝ) := (le_div_iff₀ hMpos).mpr hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ W / (M : ℝ) := div_nonneg hW (le_of_lt hMpos)
    linarith

/-! ### Block-CRT `M = K^2` Pigeonhole Collapse -/

/-- Single block pair bound for Block-CRT (`M = K^2`): if `A_r ⊆ r + K^2 ℤ`, `B_s ⊆ sK + K^2 ℤ`,
    and `A_r + B_s` lies in an interval of width `W`, then `|A_r + B_s| ≤ W / K^2 + 1`. -/
theorem block_crt_pair_card_le (K r s W : ℕ) (hK : 0 < K) (Ar Bs : Finset ℤ)
    (hAr : ∀ x ∈ Ar, x ≡ (r : ℤ) [ZMOD ((K ^ 2 : ℕ) : ℤ)])
    (hBs : ∀ y ∈ Bs, y ≡ ((s * K : ℕ) : ℤ) [ZMOD ((K ^ 2 : ℕ) : ℤ)])
    (hspan : ∃ a : ℤ, ∀ z ∈ Ar + Bs, a ≤ z ∧ z ≤ a + (W : ℤ)) :
    (Ar + Bs).card ≤ W / K ^ 2 + 1 := by
  rcases hspan with ⟨a, ha⟩
  refine card_residue_class_Icc_le (Ar + Bs) a ((r : ℤ) + ((s * K : ℕ) : ℤ)) W (K ^ 2)
    (by positivity) ha ?_
  intro z hz
  rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
  exact (hAr x hx).add (hBs y hy)

/-- **Block-CRT `M = K^2` Pigeonhole Collapse:**
    If `A = ⋃_{r < K} A_r` and `B = ⋃_{s < K} B_s` with `A_r ⊆ r + K^2 ℤ`, `B_s ⊆ sK + K^2 ℤ`,
    and each block sum `A_r + B_s` has span `≤ 2 (r + s + 1) L^2` (where `m = K * L`), then
    `|A + B| ≤ (2 / K) * m^2 + K^2` (collapsing to `0` as `K → ∞`). -/
theorem block_crt_pigeonhole_collapse (K L : ℕ) (hK : 0 < K)
    (Ablock Bblock : ℕ → Finset ℤ)
    (hA_mod : ∀ r < K, ∀ x ∈ Ablock r, x ≡ (r : ℤ) [ZMOD ((K ^ 2 : ℕ) : ℤ)])
    (hB_mod : ∀ s < K, ∀ y ∈ Bblock s, y ≡ ((s * K : ℕ) : ℤ) [ZMOD ((K ^ 2 : ℕ) : ℤ)])
    (hspan : ∀ r < K, ∀ s < K, ∃ a : ℤ, ∀ z ∈ Ablock r + Bblock s,
      a ≤ z ∧ z ≤ a + ((2 * (r + s + 1) * L ^ 2 : ℕ) : ℤ)) :
    let A : Finset ℤ := (Finset.range K).biUnion Ablock
    let B : Finset ℤ := (Finset.range K).biUnion Bblock
    let m : ℕ := K * L
    ((A + B).card : ℝ) ≤ (2 / (K : ℝ)) * (m : ℝ) ^ 2 + (K : ℝ) ^ 2 := by
  intro A B m
  have hsub : A + B ⊆ (Finset.range K ×ˢ Finset.range K).biUnion (fun p => Ablock p.1 + Bblock p.2) := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
    rcases Finset.mem_biUnion.mp hy with ⟨s, hs, hys⟩
    exact Finset.mem_biUnion.mpr ⟨(r, s), Finset.mem_product.mpr ⟨hr, hs⟩,
      Finset.add_mem_add hxr hys⟩
  have hcardN : (A + B).card ≤ ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
      ((2 * (r + s + 1) * L ^ 2) / K ^ 2 + 1) := by
    calc (A + B).card
        ≤ ((Finset.range K ×ˢ Finset.range K).biUnion (fun p => Ablock p.1 + Bblock p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Finset.range K ×ˢ Finset.range K, (Ablock p.1 + Bblock p.2).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, (Ablock r + Bblock s).card := by
          rw [Finset.sum_product]
      _ ≤ ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
            ((2 * (r + s + 1) * L ^ 2) / K ^ 2 + 1) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
          exact block_crt_pair_card_le K r s (2 * (r + s + 1) * L ^ 2) hK (Ablock r) (Bblock s)
            (hA_mod r (Finset.mem_range.mp hr)) (hB_mod s (Finset.mem_range.mp hs))
            (hspan r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum_odd : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum_rs : ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, (2 * (r + s + 1)) = 2 * K ^ 3 := by
    calc ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, (2 * (r + s + 1))
        = ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, ((2 * r + 1) + (2 * s + 1)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ r ∈ Finset.range K, (K * (2 * r + 1) + K ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_odd]
      _ = K * (∑ r ∈ Finset.range K, (2 * r + 1)) + K * K ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            smul_eq_mul]
      _ = 2 * K ^ 3 := by rw [hsum_odd]; ring
  have hcardR : ((A + B).card : ℝ) ≤
      ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
        (((2 * (r + s + 1) * L ^ 2 : ℕ) : ℝ) / ((K ^ 2 : ℕ) : ℝ) + 1) := by
    calc ((A + B).card : ℝ)
        ≤ ((∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
            ((2 * (r + s + 1) * L ^ 2) / K ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcardN
      _ = ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
            ((((2 * (r + s + 1) * L ^ 2) / K ^ 2 : ℕ) : ℝ) + 1) := by
          push_cast; rfl
      _ ≤ ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
            (((2 * (r + s + 1) * L ^ 2 : ℕ) : ℝ) / ((K ^ 2 : ℕ) : ℝ) + 1) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          linarith [Nat.cast_div_le (m := 2 * (r + s + 1) * L ^ 2) (n := K ^ 2) (α := ℝ)]
  have heval : (∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
        (((2 * (r + s + 1) * L ^ 2 : ℕ) : ℝ) / ((K ^ 2 : ℕ) : ℝ) + 1)) =
      (2 / (K : ℝ)) * (m : ℝ) ^ 2 + (K : ℝ) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hnum : (∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, ((2 * (r + s + 1) * L ^ 2 : ℕ) : ℝ)) =
        (2 * (K : ℝ) ^ 3 * (L : ℝ) ^ 2) := by
      have hN : ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K, (2 * (r + s + 1) * L ^ 2) =
          2 * K ^ 3 * L ^ 2 := by
        simp_rw [← Finset.sum_mul, hsum_rs]
      exact_mod_cast hN
    rw [hnum]
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    dsimp only [m]
    push_cast
    field_simp
  linarith

/-! ### Exact Continuous Parabolic Integrals -/

/-- Exact continuous parabolic convolution density `ρ(z)` for `X^2 + Y^2` with `X, Y ~ U[0, 1]`:
    `ρ(z) = π/4` on `[0, 1]` and `ρ(z) = π/4 - arccos(1/√z)` on `[1, 2]`. -/
noncomputable def parabolicRho (z : ℝ) : ℝ :=
  if z ≤ 1 then Real.pi / 4 else Real.pi / 4 - Real.arccos (1 / Real.sqrt z)

private lemma arccos_inv_sqrt_two : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
  have hcos : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  rw [← hcos]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma hasDerivAt_arccos_inv_sqrt {x : ℝ} (hx1 : 1 < x) :
    HasDerivAt (fun t : ℝ => Real.arccos (1 / Real.sqrt t))
      (1 / (2 * x * Real.sqrt (x - 1))) x := by
  have hx0 : 0 < x := by linarith
  have hrem : 0 < x - 1 := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_gt1 : 1 < Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hx1
  have hu_pos : 0 < 1 / Real.sqrt x := div_pos one_pos hsqx_pos
  have hu_lt1 : 1 / Real.sqrt x < 1 := (div_lt_one hsqx_pos).mpr hsqx_gt1
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    (hasDerivAt_id x).sqrt (ne_of_gt hx0)
  have hinv_d : HasDerivAt (fun t : ℝ => 1 / Real.sqrt t)
      (-(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).div hsq_d (ne_of_gt hsqx_pos)
    convert h1 using 1
    ring
  have harc_d : HasDerivAt (fun t : ℝ => Real.arccos (1 / Real.sqrt t))
      (-(1 / Real.sqrt (1 - (1 / Real.sqrt x) ^ 2)) * (-(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2)) x := by
    have h1 := (Real.hasDerivAt_arccos (ne_of_gt (by linarith)) (ne_of_lt hu_lt1)).comp x hinv_d
    simpa only [Function.comp_def] using h1
  convert harc_d using 1
  have hsq_x : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
  have h1sub : 1 - (1 / Real.sqrt x) ^ 2 = (x - 1) / x := by
    rw [div_pow, one_pow, hsq_x]
    field_simp
  rw [h1sub, Real.sqrt_div (le_of_lt hrem), hsq_x]
  have hsq_rem_ne : Real.sqrt (x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrem)
  have hsqx_ne : Real.sqrt x ≠ 0 := ne_of_gt hsqx_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  field_simp

private lemma continuousOn_arccos_inv_sqrt_Icc :
    ContinuousOn (fun t : ℝ => Real.arccos (1 / Real.sqrt t)) (Icc 1 2) := by
  refine Real.continuous_arccos.comp_continuousOn ?_
  refine continuousOn_const.div continuousOn_id.sqrt ?_
  intro x hx
  exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hx.1]))

private lemma parabolicRho_eq_on_Icc_0_1 {z : ℝ} (hz : z ∈ uIcc (0 : ℝ) 1) :
    parabolicRho z = Real.pi / 4 := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
  simp [parabolicRho, hz.2]

private lemma parabolicRho_eq_on_Icc_1_2 {z : ℝ} (hz : z ∈ uIcc (1 : ℝ) 2) :
    parabolicRho z = Real.pi / 4 - Real.arccos (1 / Real.sqrt z) := by
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hz
  by_cases h : z ≤ 1
  · have hz1 : z = 1 := le_antisymm h hz.1
    subst hz1
    simp [parabolicRho]
  · simp [parabolicRho, h]

/-- **Exact Parabolic Normalization Integral:** `∫_0^2 ρ(z) dz = 1`. -/
theorem parabolic_rho_integral_one :
    ∫ z in (0 : ℝ)..2, parabolicRho z = 1 := by
  have hcont1 : ContinuousOn (fun t : ℝ => Real.pi / 4 - Real.arccos (1 / Real.sqrt t)) (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact continuousOn_const.sub continuousOn_arccos_inv_sqrt_Icc
  have hint01 : IntervalIntegrable parabolicRho MeasureTheory.volume 0 1 :=
    (continuousOn_const.intervalIntegrable).congr
      (fun z hz => (parabolicRho_eq_on_Icc_0_1 (Set.uIoc_subset_uIcc hz)).symm)
  have hint12 : IntervalIntegrable parabolicRho MeasureTheory.volume 1 2 :=
    hcont1.intervalIntegrable.congr
      (fun z hz => (parabolicRho_eq_on_Icc_1_2 (Set.uIoc_subset_uIcc hz)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hI1 : ∫ z in (0 : ℝ)..1, parabolicRho z = Real.pi / 4 := by
    rw [intervalIntegral.integral_congr (fun z hz => parabolicRho_eq_on_Icc_0_1 hz)]
    simp
  have hI2 : ∫ z in (1 : ℝ)..2, parabolicRho z = 1 - Real.pi / 4 := by
    rw [intervalIntegral.integral_congr (fun z hz => parabolicRho_eq_on_Icc_1_2 hz)]
    have hcont_arc : ContinuousOn (fun t : ℝ => Real.arccos (1 / Real.sqrt t)) (uIcc 1 2) := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      exact continuousOn_arccos_inv_sqrt_Icc
    rw [intervalIntegral.integral_sub continuousOn_const.intervalIntegrable hcont_arc.intervalIntegrable]
    have hconst : (∫ _ in (1 : ℝ)..2, Real.pi / 4) = Real.pi / 4 := by simp; norm_num
    rw [hconst]
    let F : ℝ → ℝ := fun t => t * Real.arccos (1 / Real.sqrt t) - Real.sqrt (t - 1)
    have hF_cont : ContinuousOn F (Icc 1 2) :=
      (continuousOn_id.mul continuousOn_arccos_inv_sqrt_Icc).sub
        (continuousOn_id.sub continuousOn_const).sqrt
    have hF_deriv : ∀ x ∈ Ioo (1 : ℝ) 2,
        HasDerivAt F (Real.arccos (1 / Real.sqrt x)) x := by
      intro x hx
      have hrem : 0 < x - 1 := by linarith [hx.1]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.arccos (1 / Real.sqrt t))
          (1 * Real.arccos (1 / Real.sqrt x) + x * (1 / (2 * x * Real.sqrt (x - 1)))) x :=
        (hasDerivAt_id x).mul (hasDerivAt_arccos_inv_sqrt hx.1)
      have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (t - 1))
          (1 / (2 * Real.sqrt (x - 1))) x :=
        ((hasDerivAt_id x).sub_const (1 : ℝ)).sqrt (ne_of_gt hrem)
      convert hd1.sub hd2 using 1
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hsq_ne : Real.sqrt (x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrem)
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF_cont hF_deriv
      hcont_arc.intervalIntegrable]
    dsimp only [F]
    rw [arccos_inv_sqrt_two]
    norm_num
    ring
  rw [hI1, hI2]
  ring

/-- **Exact Parabolic `L^2` Energy Integral:** `∫_0^2 ρ(z)^2 dz = ln 2`.
    Proved directly via the explicit elementary antiderivative
    `F₂(z) = z (π/4 - arccos(1/√z))^2 + 2 (π/4 - arccos(1/√z)) √(z - 1) + log z` on `[1, 2]`. -/
theorem parabolic_rho_sq_integral_ln2 :
    ∫ z in (0 : ℝ)..2, (parabolicRho z) ^ 2 = Real.log 2 := by
  have hcont_g : ContinuousOn (fun t : ℝ => (Real.pi / 4 - Real.arccos (1 / Real.sqrt t)) ^ 2)
      (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact (continuousOn_const.sub continuousOn_arccos_inv_sqrt_Icc).pow 2
  have hint01 : IntervalIntegrable (fun z => (parabolicRho z) ^ 2) MeasureTheory.volume 0 1 :=
    (continuousOn_const.intervalIntegrable).congr
      (fun z hz => by rw [parabolicRho_eq_on_Icc_0_1 (Set.uIoc_subset_uIcc hz)])
  have hint12 : IntervalIntegrable (fun z => (parabolicRho z) ^ 2) MeasureTheory.volume 1 2 :=
    hcont_g.intervalIntegrable.congr
      (fun z hz => by rw [parabolicRho_eq_on_Icc_1_2 (Set.uIoc_subset_uIcc hz)])
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hI1 : ∫ z in (0 : ℝ)..1, (parabolicRho z) ^ 2 = (Real.pi / 4) ^ 2 := by
    rw [intervalIntegral.integral_congr (fun z hz => by rw [parabolicRho_eq_on_Icc_0_1 hz])]
    simp
  have hI2 : ∫ z in (1 : ℝ)..2, (parabolicRho z) ^ 2 = Real.log 2 - (Real.pi / 4) ^ 2 := by
    rw [intervalIntegral.integral_congr (fun z hz => by rw [parabolicRho_eq_on_Icc_1_2 hz])]
    let g : ℝ → ℝ := fun t => Real.pi / 4 - Real.arccos (1 / Real.sqrt t)
    let F₂ : ℝ → ℝ := fun t => t * (g t) ^ 2 + 2 * g t * Real.sqrt (t - 1) + Real.log t
    have hg_cont : ContinuousOn g (Icc 1 2) :=
      continuousOn_const.sub continuousOn_arccos_inv_sqrt_Icc
    have hF₂_cont : ContinuousOn F₂ (Icc 1 2) :=
      ((continuousOn_id.mul (hg_cont.pow 2)).add
        ((continuousOn_const.mul hg_cont).mul (continuousOn_id.sub continuousOn_const).sqrt)).add
        (Real.continuousOn_log.mono (fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hx.1]))
    have hF₂_deriv : ∀ x ∈ Ioo (1 : ℝ) 2, HasDerivAt F₂ ((g x) ^ 2) x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hrem : 0 < x - 1 := by linarith [hx.1]
      have hsq_ne : Real.sqrt (x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrem)
      have hg_d : HasDerivAt g (-(1 / (2 * x * Real.sqrt (x - 1)))) x :=
        (hasDerivAt_arccos_inv_sqrt hx.1).const_sub (Real.pi / 4)
      have hgsq_d : HasDerivAt (fun t => (g t) ^ 2)
          (2 * g x * (-(1 / (2 * x * Real.sqrt (x - 1))))) x := by
        convert hg_d.pow 2 using 1
        ring
      have hterm1 : HasDerivAt (fun t => t * (g t) ^ 2)
          (1 * (g x) ^ 2 + x * (2 * g x * (-(1 / (2 * x * Real.sqrt (x - 1)))))) x :=
        (hasDerivAt_id x).mul hgsq_d
      have hsqrt_d : HasDerivAt (fun t => Real.sqrt (t - 1))
          (1 / (2 * Real.sqrt (x - 1))) x :=
        ((hasDerivAt_id x).sub_const (1 : ℝ)).sqrt (ne_of_gt hrem)
      have hterm2 : HasDerivAt (fun t => 2 * g t * Real.sqrt (t - 1))
          ((2 * (-(1 / (2 * x * Real.sqrt (x - 1))))) * Real.sqrt (x - 1) +
            (2 * g x) * (1 / (2 * Real.sqrt (x - 1)))) x :=
        (hg_d.const_mul 2).mul hsqrt_d
      have hterm3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      convert (hterm1.add hterm2).add hterm3 using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF₂_cont hF₂_deriv
      hcont_g.intervalIntegrable]
    dsimp only [F₂, g]
    rw [arccos_inv_sqrt_two]
    norm_num
  rw [hI1, hI2]
  ring

/-! ## Section 2: Theorem 1 — Step-Set & Pointwise Step Rigidity under `(P1) + (P2)` -/

private lemma two_mul_sum_ge_card_mul_succ (T : Finset ℕ) (hpos : ∀ x ∈ T, 1 ≤ x) :
    T.card * (T.card + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not_mem : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have hpos_s : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hih := ih hpos_s
    have hsub : s ⊆ Finset.Ico 1 a := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨hpos_s x hx, hmax x hx⟩
    have hcard_le : s.card ≤ a - 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    have ha_ge : s.card + 1 ≤ a := by
      have ha1 : 1 ≤ a := hpos a (Finset.mem_insert_self a s)
      omega
    rw [Finset.card_insert_of_notMem ha_not_mem, Finset.sum_insert ha_not_mem]
    nlinarith

private lemma sum_Icc_one_eq_half (N : ℕ) :
    2 * (∑ j ∈ Finset.Icc 1 N, j) = N * (N + 1) := by
  have h1 : ∑ j ∈ Finset.Icc 1 N, j = ∑ j ∈ Finset.range (N + 1), j := by
    have hEq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hEq, Finset.sum_insert (by simp)]
    simp
  rw [h1]
  have h2 := Finset.sum_range_id_mul_two (N + 1)
  simp only [Nat.add_sub_cancel] at h2
  linarith

/-- **Exact Combinatorial Excess Identity:** For any `N`-element set `S ⊂ ℕ` of positive integers
    (`0 ∉ S`), writing `I_N = {1, …, N}`,
    `∑_{x ∈ S} x = ∑_{j ∈ I_N} j + ∑_{x ∈ S \ I_N} (x - N) + ∑_{j ∈ I_N \ S} (N - j)`. -/
theorem distinct_pos_sum_excess_identity (S : Finset ℕ) (N : ℕ)
    (hcard : S.card = N) (h0 : 0 ∉ S) :
    ∑ x ∈ S, x = (∑ j ∈ Finset.Icc 1 N, j) +
      (∑ x ∈ S \ Finset.Icc 1 N, (x - N)) +
      (∑ j ∈ Finset.Icc 1 N \ S, (N - j)) := by
  set I : Finset ℕ := Finset.Icc 1 N
  have hIcard : I.card = N := by simp [I]
  have hcard_eq : (S \ I).card = (I \ S).card := by
    have h1 : (S ∩ I).card + (S \ I).card = S.card := Finset.card_inter_add_card_sdiff S I
    have h2 : (I ∩ S).card + (I \ S).card = I.card := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm] at h2
    omega
  have hdisj1 : Disjoint (S ∩ I) (S \ I) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisj2 : Disjoint (I ∩ S) (I \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hSI : (S ∩ I) ∪ (S \ I) = S := by ext x; simp
  have hIS : (I ∩ S) ∪ (I \ S) = I := by ext x; simp
  have hS_split : ∑ x ∈ S, x = (∑ x ∈ S ∩ I, x) + (∑ x ∈ S \ I, x) := by
    rw [← Finset.sum_union hdisj1, hSI]
  have hI_split : ∑ j ∈ I, j = (∑ j ∈ S ∩ I, j) + (∑ j ∈ I \ S, j) := by
    have h := (Finset.sum_union hdisj2 (f := fun j => j)).symm
    rw [hIS, Finset.inter_comm] at h
    exact h.symm
  have hout : ∑ x ∈ S \ I, x = (∑ x ∈ S \ I, (x - N)) + (S \ I).card * N := by
    have hpt : ∀ x ∈ S \ I, x = (x - N) + N := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxS)
      simp only [I, Finset.mem_Icc, not_and_or, not_le] at hxI
      omega
    calc ∑ x ∈ S \ I, x = ∑ x ∈ S \ I, ((x - N) + N) := Finset.sum_congr rfl hpt
      _ = (∑ x ∈ S \ I, (x - N)) + ∑ _ ∈ S \ I, N := Finset.sum_add_distrib
      _ = (∑ x ∈ S \ I, (x - N)) + (S \ I).card * N := by simp
  have hmiss : (∑ j ∈ I \ S, j) + (∑ j ∈ I \ S, (N - j)) = (I \ S).card * N := by
    have hpt : ∀ j ∈ I \ S, j + (N - j) = N := by
      intro j hj
      have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
      have hjle : j ≤ N := (Finset.mem_Icc.mp hjI).2
      omega
    calc (∑ j ∈ I \ S, j) + (∑ j ∈ I \ S, (N - j))
        = ∑ j ∈ I \ S, (j + (N - j)) := (Finset.sum_add_distrib).symm
      _ = ∑ _ ∈ I \ S, N := Finset.sum_congr rfl hpt
      _ = (I \ S).card * N := by simp
  rw [hcard_eq] at hout
  omega

/-- **Combinatorial Excess Lemma (`distinct_pos_sum_excess_sq`):**
    For ANY finite set `S ⊂ ℕ` of size `2 * k` of positive integers (`0 ∉ S`), writing
    `r = (S \ {1, …, 2k}).card`, we have `∑_{x ∈ S} x ≥ k * (2 * k + 1) + r ^ 2`. -/
theorem distinct_pos_sum_excess_sq (S : Finset ℕ) (k : ℕ)
    (hcard : S.card = 2 * k) (h0 : 0 ∉ S) :
    k * (2 * k + 1) + (S \ Finset.Icc 1 (2 * k)).card ^ 2 ≤ ∑ x ∈ S, x := by
  set N : ℕ := 2 * k
  set I : Finset ℕ := Finset.Icc 1 N
  set r : ℕ := (S \ I).card
  have hI_sum : ∑ j ∈ I, j = k * (2 * k + 1) := by
    have h2 : 2 * ∑ j ∈ I, j = (2 * k) * (2 * k + 1) := sum_Icc_one_eq_half (2 * k)
    linarith
  have hcard_miss : (I \ S).card = r := by
    have hIcard : I.card = N := by simp [I]
    have h1 : (S ∩ I).card + (S \ I).card = S.card := Finset.card_inter_add_card_sdiff S I
    have h2 : (I ∩ S).card + (I \ S).card = I.card := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm] at h2
    omega
  have hid : ∑ x ∈ S, x = (∑ j ∈ I, j) + (∑ x ∈ S \ I, (x - N)) + (∑ j ∈ I \ S, (N - j)) :=
    distinct_pos_sum_excess_identity S N hcard h0
  -- Bound ∑_{x ∈ S \ I} (x - N) via image T₁ of r distinct integers ≥ 1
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
    exact two_mul_sum_ge_card_mul_succ T₁ hT₁_pos
  -- Bound ∑_{j ∈ I \ S} (N - j) via image T₂ of r distinct integers ≥ 1 (shifting by +1)
  let T₂ : Finset ℕ := (I \ S).image (fun j => N - j + 1)
  have hT₂_inj : Set.InjOn (fun j => N - j + 1) ((I \ S : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have haI : a ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1).2
    have hbI : b ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1).2
    omega
  have hT₂_card : T₂.card = r := by
    rw [Finset.card_image_of_injOn hT₂_inj, hcard_miss]
  have hT₂_pos : ∀ y ∈ T₂, 1 ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    omega
  have hT₂_sum : ∑ y ∈ T₂, y = (∑ j ∈ I \ S, (N - j)) + r := by
    rw [Finset.sum_image hT₂_inj, Finset.sum_add_distrib]
    simp [hcard_miss]
  have hT₂_lb : r * (r + 1) ≤ 2 * ((∑ j ∈ I \ S, (N - j)) + r) := by
    rw [← hT₂_sum, ← hT₂_card]
    exact two_mul_sum_ge_card_mul_succ T₂ hT₂_pos
  have hexcess : r ^ 2 ≤ (∑ x ∈ S \ I, (x - N)) + (∑ j ∈ I \ S, (N - j)) := by
    nlinarith
  change k * (2 * k + 1) + r ^ 2 ≤ ∑ x ∈ S, x
  rw [hid, hI_sum]
  omega

/-- **Quantitative Excess Lemma:** Every element `x ∈ S` with `x > 2k + E` and every missing element
    `j ∈ {1, …, 2k} \ S` with `j < 2k - E` contributes at least `E` to the excess
    `∑_{x ∈ S} x - k(2k + 1)`. -/
theorem distinct_pos_sum_excess_quantitative (S : Finset ℕ) (k : ℕ) (E : ℝ)
    (hcard : S.card = 2 * k) (h0 : 0 ∉ S) (hE : 0 ≤ E) :
    E * ((((S.filter (fun x : ℕ => 2 * (k : ℝ) + E < (x : ℝ))).card +
      ((Finset.Icc 1 (2 * k) \ S).filter (fun j : ℕ => (j : ℝ) < 2 * (k : ℝ) - E)).card : ℕ) : ℝ)) ≤
      ((∑ x ∈ S, x : ℕ) : ℝ) - ((k * (2 * k + 1) : ℕ) : ℝ) := by
  set N : ℕ := 2 * k
  set I : Finset ℕ := Finset.Icc 1 N
  set Over : Finset ℕ := S.filter (fun x : ℕ => 2 * (k : ℝ) + E < (x : ℝ))
  set Under : Finset ℕ := (I \ S).filter (fun j : ℕ => (j : ℝ) < 2 * (k : ℝ) - E)
  have hN_cast : (N : ℝ) = 2 * (k : ℝ) := by dsimp only [N]; push_cast; ring
  have hI_sum : ∑ j ∈ I, j = k * (2 * k + 1) := by
    have h2 : 2 * ∑ j ∈ I, j = (2 * k) * (2 * k + 1) := sum_Icc_one_eq_half (2 * k)
    linarith
  have hid : ∑ x ∈ S, x = (∑ j ∈ I, j) + (∑ x ∈ S \ I, (x - N)) + (∑ j ∈ I \ S, (N - j)) :=
    distinct_pos_sum_excess_identity S N hcard h0
  rw [hI_sum] at hid
  have hOver_sub : Over ⊆ S \ I := by
    intro x hx
    simp only [Over, Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨hx.1, ?_⟩
    simp only [I, Finset.mem_Icc, not_and_or, not_le]
    right
    have hxgt : (N : ℝ) < (x : ℝ) := by linarith [hx.2, hN_cast]
    exact_mod_cast hxgt
  have hOver_sum : E * (Over.card : ℝ) ≤ ((∑ x ∈ S \ I, (x - N) : ℕ) : ℝ) := by
    have h1 : E * (Over.card : ℝ) = ∑ _ ∈ Over, E := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Nat.cast_sum]
    calc ∑ _ ∈ Over, E
        ≤ ∑ x ∈ Over, ((x - N : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hgt : 2 * (k : ℝ) + E < (x : ℝ) := (Finset.mem_filter.mp hx).2
          have hNle : N ≤ x := by
            have : (N : ℝ) ≤ (x : ℝ) := by linarith [hN_cast]
            exact_mod_cast this
          rw [Nat.cast_sub hNle, hN_cast]
          linarith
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
          have hlt : (j : ℝ) < 2 * (k : ℝ) - E := (Finset.mem_filter.mp hj).2
          rw [Nat.cast_sub hjle, hN_cast]
          linarith
      _ ≤ ∑ j ∈ I \ S, ((N - j : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUnder_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hidR : ((∑ x ∈ S, x : ℕ) : ℝ) =
      ((k * (2 * k + 1) : ℕ) : ℝ) +
      ((∑ x ∈ S \ I, (x - N) : ℕ) : ℝ) +
      ((∑ j ∈ I \ S, (N - j) : ℕ) : ℝ) := by
    exact_mod_cast hid
  change E * (((Over.card + Under.card : ℕ) : ℝ)) ≤
      ((∑ x ∈ S, x : ℕ) : ℝ) - ((k * (2 * k + 1) : ℕ) : ℝ)
  rw [Nat.cast_add]
  linarith

/-- Unconditional minimum-error law under `(P1) + (P2)`:
    - for every `m ≥ 1`, `1 ≤ 2 * δ * m` (in particular `0 < δ`);
    - for `m = 1`, `1 ≤ δ`. -/
theorem parabolic_P1_P2_delta_lower_bound (m : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB) :
    (1 ≤ m → 1 ≤ 2 * δ * (m : ℝ)) ∧ (m = 1 → 1 ≤ δ) := by
  constructor
  · intro hm
    have hsq := distinct_pos_sum_excess_sq (stepSet dA dB m) m
      (stepSet_card_eq hP2 le_rfl) (stepSet_zero_not_mem hP2 le_rfl)
    rw [stepSet_sum_eq hP2 le_rfl] at hsq
    have hP1m := hP1 m le_rfl
    have hA : (prefixSum dA m : ℝ) ≤ (m : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
      linarith [(abs_le.mp hP1m.1).2]
    have hB : (prefixSum dB m : ℝ) ≤ (m : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
      linarith [(abs_le.mp hP1m.2).2]
    have hlb : (m : ℝ) * (2 * (m : ℝ) + 1) ≤ (prefixSum dA m : ℝ) + (prefixSum dB m : ℝ) := by
      have h1 : m * (2 * m + 1) ≤ prefixSum dA m + prefixSum dB m := by omega
      exact_mod_cast h1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    nlinarith
  · intro hm1
    subst hm1
    have h1 := hP2.1 0 (by omega)
    have h2 := hP2.2.1 0 (by omega)
    have hne := hP2.2.2.2.2 0 (by omega) 0 (by omega)
    have hP1_1 := hP1 1 le_rfl
    have hA1 : prefixSum dA 1 = dA 0 := by simp [prefixSum]
    have hB1 : prefixSum dB 1 = dB 0 := by simp [prefixSum]
    rw [hA1] at hP1_1
    rw [hB1] at hP1_1
    have hmax : 2 ≤ dA 0 ∨ 2 ≤ dB 0 := by omega
    rcases hmax with hA2 | hB2
    · have hA2R : (2 : ℝ) ≤ (dA 0 : ℝ) := by exact_mod_cast hA2
      have := (abs_le.mp hP1_1.1).2
      norm_num at this
      linarith
    · have hB2R : (2 : ℝ) ≤ (dB 0 : ℝ) := by exact_mod_cast hB2
      have := (abs_le.mp hP1_1.2).2
      norm_num at this
      linarith

/-- **Theorem 1.1 — Step-Set Rigidity under `(P1) + (P2)`:**
    For every `k ≤ m`, writing `r = |(stepSet dA dB k) \ {1, …, 2k}|`, we have
    `r^2 ≤ 2 δ m^2` and `r ≤ √(2 δ) m`. -/
theorem step_set_rigidity_P1_P2 (m k : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB) (hk : k ≤ m) :
    let r : ℕ := (stepSet dA dB k \ Finset.Icc 1 (2 * k)).card
    (r : ℝ) ^ 2 ≤ 2 * δ * (m : ℝ) ^ 2 ∧ (r : ℝ) ≤ Real.sqrt (2 * δ) * (m : ℝ) := by
  intro r
  have hsq := distinct_pos_sum_excess_sq (stepSet dA dB k) k
    (stepSet_card_eq hP2 hk) (stepSet_zero_not_mem hP2 hk)
  rw [stepSet_sum_eq hP2 hk] at hsq
  have hP1k := hP1 k hk
  have hA : (prefixSum dA k : ℝ) ≤ (k : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
    linarith [(abs_le.mp hP1k.1).2]
  have hB : (prefixSum dB k : ℝ) ≤ (k : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
    linarith [(abs_le.mp hP1k.2).2]
  have hsqR : (k : ℝ) * (2 * (k : ℝ) + 1) + (r : ℝ) ^ 2 ≤
      (prefixSum dA k : ℝ) + (prefixSum dB k : ℝ) := by
    exact_mod_cast hsq
  have hr2 : (r : ℝ) ^ 2 ≤ 2 * δ * (m : ℝ) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  refine ⟨hr2, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [r, stepSet]
  · have hm1 : 1 ≤ m := by omega
    have hdm := (parabolic_P1_P2_delta_lower_bound m δ dA dB hP1 hP2).1 hm1
    have hδ0 : 0 ≤ 2 * δ := by
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      nlinarith
    have hprod_nonneg : 0 ≤ Real.sqrt (2 * δ) * (m : ℝ) := by positivity
    have hsq_rhs : (Real.sqrt (2 * δ) * (m : ℝ)) ^ 2 = 2 * δ * (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ0]
    nlinarith [sq_nonneg ((r : ℝ) - Real.sqrt (2 * δ) * (m : ℝ)), Nat.cast_nonneg (α := ℝ) r]

/-- **Theorem 1.2 (Parametric Form) — Pointwise Step Rigidity under `(P1) + (P2)`:**
    For ANY checkpoint count `K ≥ 1` and threshold `E > 0`, there exist exceptional index sets
    `B_bad_A, B_bad_B ⊆ Finset.range m` such that
    - `|B_bad_A| + |B_bad_B| ≤ K * (2 * δ * m^2) / E`, and
    - for all `i < m` outside `B_bad_A` (and `j < m` outside `B_bad_B`),
      `|dA i - 2 i| ≤ 2 * ⌈m / K⌉ + E` and `|dB j - 2 j| ≤ 2 * ⌈m / K⌉ + E`. -/
theorem pointwise_step_rigidity_parametric (m K : ℕ) (δ E : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB)
    (hK : 1 ≤ K) (hE : 0 < E) :
    ∃ B_bad_A B_bad_B : Finset ℕ,
      B_bad_A ⊆ Finset.range m ∧
      B_bad_B ⊆ Finset.range m ∧
      ((B_bad_A.card + B_bad_B.card : ℕ) : ℝ) ≤ (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) / E ∧
      (∀ i < m, i ∉ B_bad_A →
        |(dA i : ℝ) - 2 * (i : ℝ)| ≤ 2 * (((m + K - 1) / K : ℕ) : ℝ) + E) ∧
      (∀ j < m, j ∉ B_bad_B →
        |(dB j : ℝ) - 2 * (j : ℝ)| ≤ 2 * (((m + K - 1) / K : ℕ) : ℝ) + E) := by
  let t : ℕ → ℕ := fun r => (r * m) / K
  let Over : ℕ → Finset ℕ := fun r =>
    (stepSet dA dB (t r)).filter (fun x : ℕ => 2 * (t r : ℝ) + E < (x : ℝ))
  let Under : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 (2 * t r) \ stepSet dA dB (t r)).filter (fun j : ℕ => (j : ℝ) < 2 * (t r : ℝ) - E)
  let V_bad : Finset ℕ := (Finset.Icc 1 K).biUnion (fun r => Over r ∪ Under r)
  let B_bad_A : Finset ℕ := (Finset.range m).filter (fun i => dA i ∈ V_bad)
  let B_bad_B : Finset ℕ := (Finset.range m).filter (fun j => dB j ∈ V_bad)
  have ht_le : ∀ r ≤ K, t r ≤ m := by
    intro r hr
    dsimp only [t]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right m hr)
  have ht_zero : t 0 = 0 := by simp [t]
  have ht_K : t K = m := by
    dsimp only [t]
    exact Nat.mul_div_cancel_left m hK
  have ht_gap : ∀ r < K, t (r + 1) - t r ≤ (m + K - 1) / K := by
    intro r _
    dsimp only [t]
    have h1 : (r + 1) * m = r * m + m := by ring
    rw [h1]
    have hrem1 : r * m = K * (r * m / K) + r * m % K := (Nat.div_add_mod (r * m) K).symm
    have hmod : r * m % K < K := Nat.mod_lt _ hK
    have hbound : r * m + m ≤ K * (r * m / K) + (m + K - 1) := by omega
    have hdiv_le : (r * m + m) / K ≤ (K * (r * m / K) + (m + K - 1)) / K :=
      Nat.div_le_div_right hbound
    rw [Nat.mul_add_div hK] at hdiv_le
    exact Nat.sub_le_of_le_add (le_trans hdiv_le (le_of_eq (add_comm _ _)))
  -- Cardinality bound on B_bad_A ∪ B_bad_B via V_bad
  have hcard_le_V : B_bad_A.card + B_bad_B.card ≤ V_bad.card := by
    have himgA : B_bad_A.image dA ⊆ V_bad := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    have himgB : B_bad_B.image dB ⊆ V_bad := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    have hdisj : Disjoint (B_bad_A.image dA) (B_bad_B.image dB) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
      exact hP2.2.2.2.2 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hEq.symm
    have hcA : (B_bad_A.image dA).card = B_bad_A.card := by
      refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hEq => ?_
      exact hP2.2.2.1 i₁ (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
        i₂ (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1) hEq
    have hcB : (B_bad_B.image dB).card = B_bad_B.card := by
      refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ hEq => ?_
      exact hP2.2.2.2.1 j₁ (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
        j₂ (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1) hEq
    calc B_bad_A.card + B_bad_B.card
        = (B_bad_A.image dA).card + (B_bad_B.image dB).card := by rw [hcA, hcB]
      _ = (B_bad_A.image dA ∪ B_bad_B.image dB).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ V_bad.card := Finset.card_le_card (Finset.union_subset himgA himgB)
  have hper_r : ∀ r ∈ Finset.Icc 1 K,
      E * (((Over r ∪ Under r).card : ℕ) : ℝ) ≤ 2 * δ * (m : ℝ) ^ 2 := by
    intro r hr
    have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
    have htr : t r ≤ m := ht_le r hrK
    have hq := distinct_pos_sum_excess_quantitative (stepSet dA dB (t r)) (t r) E
      (stepSet_card_eq hP2 htr) (stepSet_zero_not_mem hP2 htr) (le_of_lt hE)
    rw [stepSet_sum_eq hP2 htr] at hq
    have hP1r := hP1 (t r) htr
    have hA : (prefixSum dA (t r) : ℝ) ≤ (t r : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
      linarith [(abs_le.mp hP1r.1).2]
    have hB : (prefixSum dB (t r) : ℝ) ≤ (t r : ℝ) ^ 2 + δ * (m : ℝ) ^ 2 := by
      linarith [(abs_le.mp hP1r.2).2]
    have hcard_u : (Over r ∪ Under r).card ≤ (Over r).card + (Under r).card :=
      Finset.card_union_le _ _
    have hcard_uR : (((Over r ∪ Under r).card : ℕ) : ℝ) ≤
        (((Over r).card + (Under r).card : ℕ) : ℝ) := by exact_mod_cast hcard_u
    have hcast_k : ((t r * (2 * t r + 1) : ℕ) : ℝ) = 2 * (t r : ℝ) ^ 2 + (t r : ℝ) := by
      push_cast; ring
    have htr0 : (0 : ℝ) ≤ (t r : ℝ) := Nat.cast_nonneg _
    have hsum_cast : ((prefixSum dA (t r) + prefixSum dB (t r) : ℕ) : ℝ) =
        (prefixSum dA (t r) : ℝ) + (prefixSum dB (t r) : ℝ) := by push_cast; rfl
    rw [hsum_cast, hcast_k] at hq
    have h1 : E * (((Over r ∪ Under r).card : ℕ) : ℝ) ≤
        E * (((Over r).card + (Under r).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_uR (le_of_lt hE)
    dsimp only [Over, Under] at h1 ⊢
    linarith
  have hV_bound : ((V_bad.card : ℕ) : ℝ) ≤ (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) / E := by
    have h1 : V_bad.card ≤ ∑ r ∈ Finset.Icc 1 K, (Over r ∪ Under r).card :=
      Finset.card_biUnion_le
    have h1R : (V_bad.card : ℝ) ≤ ∑ r ∈ Finset.Icc 1 K, (((Over r ∪ Under r).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hmul : E * (V_bad.card : ℝ) ≤ (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) := by
      calc E * (V_bad.card : ℝ)
          ≤ E * ∑ r ∈ Finset.Icc 1 K, (((Over r ∪ Under r).card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1R (le_of_lt hE)
        _ = ∑ r ∈ Finset.Icc 1 K, E * (((Over r ∪ Under r).card : ℕ) : ℝ) := Finset.mul_sum ..
        _ ≤ ∑ _ ∈ Finset.Icc 1 K, (2 * δ * (m : ℝ) ^ 2) := Finset.sum_le_sum hper_r
        _ = (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) := by simp
    exact (le_div_iff₀' hE).mpr hmul
  -- Helper: every i < m lies in [t r, t (r + 1)) for some r < K
  have hloc : ∀ i < m, ∃ r < K, t r ≤ i ∧ i < t (r + 1) := by
    intro i hi
    have hne : ((Finset.range K).filter (fun r => t r ≤ i)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK, by rw [ht_zero]; exact Nat.zero_le _⟩⟩
    let r := ((Finset.range K).filter (fun r => t r ≤ i)).max' hne
    have hr_mem := Finset.max'_mem _ hne
    have hrK : r < K := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    have htri : t r ≤ i := (Finset.mem_filter.mp hr_mem).2
    refine ⟨r, hrK, htri, ?_⟩
    by_contra hnot
    push Not at hnot
    by_cases hlast : r + 1 = K
    · rw [hlast, ht_K] at hnot; omega
    · have hr1K : r + 1 < K := by omega
      have hmem1 : r + 1 ∈ (Finset.range K).filter (fun r => t r ≤ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1K, hnot⟩
      have hle := Finset.le_max' _ (r + 1) hmem1
      omega
  -- Pointwise bound helper for either sequence
  have hpt : ∀ (i : ℕ) (hi : i < m) (x : ℕ),
      (∀ r ≤ K, i < t r → x ∈ stepSet dA dB (t r)) →
      (∀ r ≤ K, t r ≤ i → x ∉ stepSet dA dB (t r)) →
      1 ≤ x →
      x ∉ V_bad →
      |(x : ℝ) - 2 * (i : ℝ)| ≤ 2 * (((m + K - 1) / K : ℕ) : ℝ) + E := by
    intro i hi x hin hout hx1 hxnot
    rcases hloc i hi with ⟨r, hrK, htri, hitr1⟩
    have hgap_r : t (r + 1) - t r ≤ (m + K - 1) / K := ht_gap r hrK
    have hgapR : (t (r + 1) : ℝ) - (t r : ℝ) ≤ (((m + K - 1) / K : ℕ) : ℝ) := by
      have hle : t r ≤ t (r + 1) := le_trans htri (le_of_lt hitr1)
      have hsub : ((t (r + 1) - t r : ℕ) : ℝ) ≤ (((m + K - 1) / K : ℕ) : ℝ) := by
        exact_mod_cast hgap_r
      rw [Nat.cast_sub hle] at hsub
      exact hsub
    -- Upper bound: x ∉ Over (r + 1)
    have hnot_over : x ∉ Over (r + 1) := by
      intro hmem
      apply hxnot
      exact Finset.mem_biUnion.mpr ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_union_left _ hmem⟩
    have hx_mem_next : x ∈ stepSet dA dB (t (r + 1)) := hin (r + 1) (by omega) hitr1
    have hupper : (x : ℝ) ≤ 2 * (t (r + 1) : ℝ) + E := by
      by_contra hgt
      push Not at hgt
      exact hnot_over (Finset.mem_filter.mpr ⟨hx_mem_next, by simpa using hgt⟩)
    -- Lower bound: x ≥ 2 * t r - E
    have hlower : 2 * (t r : ℝ) - E ≤ (x : ℝ) := by
      by_cases hr0 : r = 0
      · subst hr0
        rw [ht_zero]
        simp only [Nat.cast_zero, mul_zero, zero_sub]
        have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
        linarith
      · have hnot_under : x ∉ Under r := by
          intro hmem
          apply hxnot
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_union_right _ hmem⟩
        by_contra hlt
        push Not at hlt
        have hx_le_2tr : x ≤ 2 * t r := by
          have : (x : ℝ) ≤ ((2 * t r : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hx_not_in : x ∉ stepSet dA dB (t r) := hout r (by omega) htri
        have hx_in_diff : x ∈ Finset.Icc 1 (2 * t r) \ stepSet dA dB (t r) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx_le_2tr⟩, hx_not_in⟩
        exact hnot_under (Finset.mem_filter.mpr ⟨hx_in_diff, by simpa using hlt⟩)
    have htriR : (t r : ℝ) ≤ (i : ℝ) := by exact_mod_cast htri
    have hitr1R : (i : ℝ) ≤ (t (r + 1) : ℝ) := by exact_mod_cast (le_of_lt hitr1)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨B_bad_A, B_bad_B, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hcard_le_V) hV_bound
  · intro i hi hnot
    have hxnot : dA i ∉ V_bad := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hm⟩)
    refine hpt i hi (dA i) ?_ ?_ (hP2.1 i hi) hxnot
    · intro r _ hir
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem dA (Finset.mem_range.mpr hir))
    · intro r hrK htri hmem
      rcases Finset.mem_union.mp hmem with hmA | hmB
      · rcases Finset.mem_image.mp hmA with ⟨i', hi', hEq⟩
        have hi'lt : i' < t r := Finset.mem_range.mp hi'
        have hi'm : i' < m := lt_of_lt_of_le hi'lt (ht_le r hrK)
        have := hP2.2.2.1 i' hi'm i hi hEq
        omega
      · rcases Finset.mem_image.mp hmB with ⟨j', hj', hEq⟩
        have hj'm : j' < m := lt_of_lt_of_le (Finset.mem_range.mp hj') (ht_le r hrK)
        exact hP2.2.2.2.2 i hi j' hj'm hEq.symm
  · intro j hj hnot
    have hxnot : dB j ∉ V_bad := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hm⟩)
    refine hpt j hj (dB j) ?_ ?_ (hP2.2.1 j hj) hxnot
    · intro r _ hjr
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem dB (Finset.mem_range.mpr hjr))
    · intro r hrK htrj hmem
      rcases Finset.mem_union.mp hmem with hmA | hmB
      · rcases Finset.mem_image.mp hmA with ⟨i', hi', hEq⟩
        have hi'm : i' < m := lt_of_lt_of_le (Finset.mem_range.mp hi') (ht_le r hrK)
        exact hP2.2.2.2.2 i' hi'm j hj hEq
      · rcases Finset.mem_image.mp hmB with ⟨j', hj', hEq⟩
        have hj'lt : j' < t r := Finset.mem_range.mp hj'
        have hj'm : j' < m := lt_of_lt_of_le hj'lt (ht_le r hrK)
        have := hP2.2.2.2.1 j' hj'm j hj hEq
        omega

/-- **Theorem 1.2 (Sharp `ε = δ^(1/3)` Form) — Pointwise Step Rigidity under `(P1) + (P2)`:**
    For EVERY `m : ℕ` and `δ : ℝ` satisfying `(P1) + (P2)`, there exist exceptional index sets
    `B_bad_A, B_bad_B ⊆ Finset.range m` such that
    - `|B_bad_A| + |B_bad_B| ≤ 2 * δ ^ (1 / 3) * m`, and
    - for all `i < m` with `i ∉ B_bad_A`, `|dA i - 2 * i| ≤ 4 * δ ^ (1 / 3) * m`, and
    - for all `j < m` with `j ∉ B_bad_B`, `|dB j - 2 * j| ≤ 4 * δ ^ (1 / 3) * m`. -/
theorem pointwise_step_rigidity_P1_P2 (m : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB) :
    ∃ B_bad_A B_bad_B : Finset ℕ,
      B_bad_A ⊆ Finset.range m ∧
      B_bad_B ⊆ Finset.range m ∧
      ((B_bad_A.card + B_bad_B.card : ℕ) : ℝ) ≤ 2 * δ ^ (1 / 3 : ℝ) * (m : ℝ) ∧
      (∀ i < m, i ∉ B_bad_A → |(dA i : ℝ) - 2 * (i : ℝ)| ≤ 4 * δ ^ (1 / 3 : ℝ) * (m : ℝ)) ∧
      (∀ j < m, j ∉ B_bad_B → |(dB j : ℝ) - 2 * (j : ℝ)| ≤ 4 * δ ^ (1 / 3 : ℝ) * (m : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨∅, ∅, by simp, by simp, by simp, fun i hi => by omega, fun j hj => by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hdlb := parabolic_P1_P2_delta_lower_bound m δ dA dB hP1 hP2
  have h2dm : 1 ≤ 2 * δ * (m : ℝ) := hdlb.1 hm1
  have hδpos : 0 < δ := by nlinarith
  set ε : ℝ := δ ^ (1 / 3 : ℝ)
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hδpos _
  have hε3 : ε ^ 3 = δ := by
    dsimp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδpos)]
    norm_num
  by_cases hδ1 : 1 ≤ δ
  · have hε1 : 1 ≤ ε := Real.one_le_rpow hδ1 (by norm_num)
    refine ⟨Finset.range m, Finset.range m, Finset.Subset.rfl, Finset.Subset.rfl, ?_,
      fun i hi hnot => absurd (Finset.mem_range.mpr hi) hnot,
      fun j hj hnot => absurd (Finset.mem_range.mpr hj) hnot⟩
    simp only [Finset.card_range, Nat.cast_add]
    nlinarith
  push Not at hδ1
  have hm2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm_eq1 : m = 1 := by omega
    linarith [hdlb.2 hm_eq1]
  have hε_lt1 : ε < 1 := by
    by_contra hge
    push Not at hge
    have : 1 ≤ ε ^ 3 := one_le_pow₀ hge
    linarith
  -- Helper: given K ≥ 1 such that 2 * ⌈m / K⌉ ≤ (4 - K * ε) * ε * m, apply parametric theorem
  have hfinish : ∀ K : ℕ, 1 ≤ K →
      2 * (((m + K - 1) / K : ℕ) : ℝ) ≤ (4 - (K : ℝ) * ε) * ε * (m : ℝ) →
      ∃ B_bad_A B_bad_B : Finset ℕ,
        B_bad_A ⊆ Finset.range m ∧
        B_bad_B ⊆ Finset.range m ∧
        ((B_bad_A.card + B_bad_B.card : ℕ) : ℝ) ≤ 2 * ε * (m : ℝ) ∧
        (∀ i < m, i ∉ B_bad_A → |(dA i : ℝ) - 2 * (i : ℝ)| ≤ 4 * ε * (m : ℝ)) ∧
        (∀ j < m, j ∉ B_bad_B → |(dB j : ℝ) - 2 * (j : ℝ)| ≤ 4 * ε * (m : ℝ)) := by
    intro K hK hcond
    set E : ℝ := 4 * ε * (m : ℝ) - 2 * (((m + K - 1) / K : ℕ) : ℝ)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hE_ge : (K : ℝ) * ε ^ 2 * (m : ℝ) ≤ E := by dsimp only [E]; nlinarith
    have hEpos : 0 < E := by
      have : 0 < (K : ℝ) * ε ^ 2 * (m : ℝ) := by positivity
      linarith
    rcases pointwise_step_rigidity_parametric m K δ E dA dB hP1 hP2 hK hEpos with
      ⟨BA, BB, hBA, hBB, hcard, hptA, hptB⟩
    refine ⟨BA, BB, hBA, hBB, ?_, ?_, ?_⟩
    · have hnum : (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) ≤ (2 * ε * (m : ℝ)) * E := by
        have : (K : ℝ) * (2 * δ * (m : ℝ) ^ 2) = (2 * ε * (m : ℝ)) * ((K : ℝ) * ε ^ 2 * (m : ℝ)) := by
          rw [← hε3]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hE_ge (by positivity)
      exact le_trans hcard ((div_le_iff₀ hEpos).mpr hnum)
    · intro i hi hnot
      have h1 := hptA i hi hnot
      dsimp only [E] at h1
      linarith
    · intro j hj hnot
      have h1 := hptB j hj hnot
      dsimp only [E] at h1
      linarith
  by_cases hε_half : 1 / 2 ≤ ε
  · refine hfinish 2 (by omega) ?_
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub2]
    have hdiv : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
    have hdivR : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hdiv
    have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hquad : (3 / 2 : ℝ) ≤ (4 - 2 * ε) * ε := by nlinarith
    have h1 : (m : ℝ) + 1 ≤ (3 / 2) * (m : ℝ) := by linarith
    push_cast
    nlinarith
  push Not at hε_half
  by_cases hε_third : 1 / 3 ≤ ε
  · refine hfinish 3 (by omega) ?_
    have hsub3 : m + 3 - 1 = m + 2 := by omega
    rw [hsub3]
    have hdiv : 3 * ((m + 2) / 3) ≤ m + 2 := Nat.mul_div_le (m + 2) 3
    have hdivR : 3 * (((m + 2) / 3 : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hdiv
    have hm4R : (4 : ℝ) ≤ (m : ℝ) := by
      have h1 : 2 * ε ^ 3 * (m : ℝ) ≥ 1 := by rw [hε3]; exact h2dm
      have h2 : ε ^ 2 < 1 / 4 := by nlinarith
      have h3 : ε ^ 3 < 1 / 8 := by nlinarith
      nlinarith
    have hquad : (1 : ℝ) ≤ (4 - 3 * ε) * ε := by nlinarith
    push_cast
    nlinarith
  push Not at hε_third
  -- Case 0 < ε < 1 / 3: choose K = Nat.ceil (1 / ε)
  set K : ℕ := Nat.ceil (1 / ε)
  have h1_div_gt : 3 < 1 / ε := by
    rw [lt_div_iff₀ hεpos]; linarith
  have hK_ge : 1 / ε ≤ (K : ℝ) := Nat.le_ceil (1 / ε)
  have hK_lt : (K : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  refine hfinish K hK1 ?_
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hdiv_le : K * ((m + K - 1) / K) ≤ m + K - 1 := Nat.mul_div_le (m + K - 1) K
  have hdiv_leR : (K : ℝ) * (((m + K - 1) / K : ℕ) : ℝ) ≤ (m : ℝ) + (K : ℝ) := by
    have h1 : K * ((m + K - 1) / K) ≤ m + K := by omega
    exact_mod_cast h1
  have hceil_le : (((m + K - 1) / K : ℕ) : ℝ) ≤ (m : ℝ) / (K : ℝ) + 1 := by
    rw [le_iff_lt_or_eq]
    have h1 : (((m + K - 1) / K : ℕ) : ℝ) ≤ ((m : ℝ) + (K : ℝ)) / (K : ℝ) :=
      (le_div_iff₀' hKpos).mpr hdiv_leR
    rw [add_div, div_self (ne_of_gt hKpos)] at h1
    exact le_iff_lt_or_eq.mp h1
  have hm_div_K : (m : ℝ) / (K : ℝ) ≤ ε * (m : ℝ) := by
    rw [div_le_iff₀ hKpos]
    have : 1 ≤ (K : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hK_ge (le_of_lt hεpos)
      rwa [div_mul_cancel₀ 1 (ne_of_gt hεpos)] at this
    nlinarith
  have hKε_lt : (K : ℝ) * ε < 4 / 3 := by
    have h1 : (K : ℝ) * ε < (1 / ε + 1) * ε := mul_lt_mul_of_pos_right hK_lt hεpos
    have h2 : (1 / ε + 1) * ε = 1 + ε := by field_simp
    linarith
  have hεm_gt : 4 < ε * (m : ℝ) := by
    have h1 : 1 ≤ 2 * ε ^ 3 * (m : ℝ) := by rw [hε3]; exact h2dm
    have h2 : ε ^ 2 < 1 / 9 := by nlinarith
    nlinarith
  nlinarith

/-! ## Section 3: Theorem 2 — Exact Localized Capacity Bound `M ≤ 4` -/

/-- **Theorem 2.1 — Global Residue Capacity Bound inside `{1, …, 2m}`:**
    1. Any subset `X ⊆ {1, …, 2m}` in a single residue class mod `M > 0` satisfies
       `|X| ≤ (2m + M - 1) / M` (and `(|X| - 1) * M ≤ 2m - 1` if nonempty).
    2. For a `K`-piece wing (`m = K * L`) placing at least `L / 2` distinct steps (`2 * |X| ≥ L`)
       from `{1, …, 2m}` into one residue class mod `M`:
       `(L - 2) * M ≤ 4 * K * L - 2`; and whenever `L > 8 * K`, this forces `M ≤ 4 * K`. -/
theorem global_residue_capacity_bound (m K L M c : ℕ) (X : Finset ℕ)
    (hM : 0 < M)
    (hsub : X ⊆ Finset.Icc 1 (2 * m))
    (hmod : ∀ x ∈ X, x % M = c % M) :
    X.card ≤ (2 * m + M - 1) / M ∧
    (m = K * L → L ≤ 2 * X.card → 2 ≤ L → (L - 2) * M ≤ 4 * K * L - 2) ∧
    (m = K * L → L ≤ 2 * X.card → 8 * K < L → M ≤ 4 * K) := by
  let XZ : Finset ℤ := X.image (fun x : ℕ => (x : ℤ))
  have hcardZ : XZ.card = X.card := Finset.card_image_of_injective X Nat.cast_injective
  have hbounds : ∀ x ∈ XZ, (1 : ℤ) ≤ x ∧ x < (1 : ℤ) + ((2 * m : ℕ) : ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have haI := Finset.mem_Icc.mp (hsub ha)
    omega
  have hmodZ : ∀ x ∈ XZ, x ≡ (c : ℤ) [ZMOD (M : ℤ)] := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    change (a : ℤ) % (M : ℤ) = (c : ℤ) % (M : ℤ)
    exact_mod_cast hmod a ha
  have hcap : X.card ≤ (2 * m + M - 1) / M := by
    rw [← hcardZ]
    exact card_residue_class_Ico_le XZ 1 (c : ℤ) (2 * m) M hM hbounds hmodZ
  have hmul : X.card * M ≤ 2 * m + M - 1 :=
    le_trans (Nat.mul_le_mul_right M hcap) (Nat.div_mul_le_self (2 * m + M - 1) M)
  have hmul2 : 2 * X.card * M ≤ 4 * m + 2 * M - 2 := by
    have h2 : 2 * (X.card * M) ≤ 2 * (2 * m + M - 1) := Nat.mul_le_mul_left 2 hmul
    have hassoc : 2 * X.card * M = 2 * (X.card * M) := by ring
    omega
  refine ⟨hcap, ?_, ?_⟩
  · intro hm hL hL2
    have h2 : L * M ≤ 2 * X.card * M := Nat.mul_le_mul_right M hL
    have h3 : (L - 2) * M + 2 * M = L * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hL2]
    subst hm
    have h4 : 4 * (K * L) = 4 * K * L := by ring
    omega
  · intro hm hL hLgt
    have hL2 : 2 ≤ L := by
      by_cases hK0 : K = 0
      · subst hK0; subst hm
        have hX0 : X = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have := Finset.mem_Icc.mp (hsub hx)
          omega
        simp [hX0] at hL; omega
      · omega
    have h2 : L * M ≤ 2 * X.card * M := Nat.mul_le_mul_right M hL
    subst hm
    by_contra hgt
    push Not at hgt
    have hMge : 4 * K + 1 ≤ M := hgt
    have h3 : (L - 2) * (4 * K + 1) ≤ (L - 2) * M := Nat.mul_le_mul_left (L - 2) hMge
    have h4 : (L - 2) * M + 2 * M = L * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hL2]
    have h4KL : 4 * (K * L) = 4 * K * L := by ring
    have h5 : (L - 2) * (4 * K + 1) + 2 ≤ 4 * K * L := by omega
    have h5Z : ((L : ℤ) - 2) * (4 * (K : ℤ) + 1) + 2 ≤ 4 * (K : ℤ) * (L : ℤ) := by
      zify [hL2] at h5
      linarith
    have hLgtZ : 8 * (K : ℤ) < (L : ℤ) := by exact_mod_cast hLgt
    nlinarith

/-- Explicit non-existence of Block-CRT's `M = K^2` for `K > 4`:
    for any `K > 4` and `L ≥ 2 * K` (`m = K * L`), no `L / 2` (`2 * |X| ≥ L`) distinct steps
    in `{1, …, 2m}` can lie in a single residue class mod `K^2`. -/
theorem global_capacity_rules_out_K_sq (K L c : ℕ) (X : Finset ℕ)
    (hK : 4 < K) (hL : 2 * K ≤ L)
    (hsub : X ⊆ Finset.Icc 1 (2 * (K * L)))
    (hmod : ∀ x ∈ X, x % K ^ 2 = c % K ^ 2) :
    ¬ (L ≤ 2 * X.card) := by
  intro hcard
  have hM : 0 < K ^ 2 := by positivity
  have hL2 : 2 ≤ L := by omega
  have hbound := (global_residue_capacity_bound (K * L) K L (K ^ 2) c X hM hsub hmod).2.1 rfl hcard hL2
  have h4KL_ge : 2 ≤ 4 * K * L := by nlinarith
  have h1 : (L - 2) * K ^ 2 + 2 ≤ 4 * K * L := by omega
  have hZ : ((L : ℤ) - 2) * (K : ℤ) ^ 2 + 2 ≤ 4 * (K : ℤ) * (L : ℤ) := by
    zify [hL2] at h1
    linarith
  have hKZ : (5 : ℤ) ≤ (K : ℤ) := by omega
  have hLZ : 2 * (K : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have hKdiff : (K : ℤ) ≤ (K : ℤ) ^ 2 - 4 * (K : ℤ) := by nlinarith
  have hprod : 2 * (K : ℤ) ^ 2 ≤ (L : ℤ) * ((K : ℤ) ^ 2 - 4 * (K : ℤ)) := by nlinarith
  linarith

/-- **Theorem 2.2 (Exact Finite Inequality) — Localized Residue Capacity under `(P1) + (P2)`:**
    If a block subset `I ⊆ [r₀, r₀ + L) ∩ [0, m)` places all its steps `{dA i | i ∈ I}` into a
    single residue class mod `M > 0`, then Theorem 1 confines all non-exceptional steps to a window
    of width `≤ 2 L + 8 δ^(1/3) m`, yielding
    `(|I| - 2 δ^(1/3) m - 1) * M ≤ 2 L + 8 δ^(1/3) m`. -/
theorem localized_residue_capacity_bound (m r₀ L M c : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ) (I : Finset ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB)
    (hM : 0 < M)
    (hI_range : I ⊆ Finset.range m)
    (hI_block : ∀ i ∈ I, r₀ ≤ i ∧ i < r₀ + L)
    (hmod : ∀ i ∈ I, dA i % M = c % M) :
    ((I.card : ℝ) - 2 * δ ^ (1 / 3 : ℝ) * (m : ℝ) - 1) * (M : ℝ) ≤
      2 * (L : ℝ) + 8 * δ ^ (1 / 3 : ℝ) * (m : ℝ) := by
  rcases pointwise_step_rigidity_P1_P2 m δ dA dB hP1 hP2 with
    ⟨BA, BB, _, _, hbad_card, hptA, _⟩
  set ε : ℝ := δ ^ (1 / 3 : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBA_le : (BA.card : ℝ) ≤ 2 * ε * (m : ℝ) := by
    have : (BA.card : ℝ) ≤ ((BA.card + BB.card : ℕ) : ℝ) := by push_cast; linarith
    exact le_trans this hbad_card
  have hεm_nonneg : 0 ≤ ε * (m : ℝ) := by
    have : (0 : ℝ) ≤ (BA.card : ℝ) := Nat.cast_nonneg _
    linarith
  let I_good : Finset ℕ := I \ BA
  let X : Finset ℕ := I_good.image dA
  have hX_card : X.card = I_good.card := by
    refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hEq => ?_
    exact hP2.2.2.1 i₁ (Finset.mem_range.mp (hI_range (Finset.mem_sdiff.mp hi₁).1))
      i₂ (Finset.mem_range.mp (hI_range (Finset.mem_sdiff.mp hi₂).1)) hEq
  have hIgood_lb : (I.card : ℝ) - (BA.card : ℝ) ≤ (I_good.card : ℝ) := by
    have h1 : I.card ≤ (I \ BA).card + BA.card := by
      have := Finset.card_sdiff_add_card_inter I BA
      have h2 : (I ∩ BA).card ≤ BA.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h1R : (I.card : ℝ) ≤ (I_good.card : ℝ) + (BA.card : ℝ) := by exact_mod_cast h1
    linarith
  have hW_nonneg : 0 ≤ 2 * (L : ℝ) + 8 * ε * (m : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) L, hεm_nonneg]
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, (x : ℝ) - (y : ℝ) ≤ 2 * (L : ℝ) + 8 * ε * (m : ℝ) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
    have hi_not : i ∉ BA := (Finset.mem_sdiff.mp hi).2
    have hj_not : j ∉ BA := (Finset.mem_sdiff.mp hj).2
    have hi_pt := abs_le.mp (hptA i (Finset.mem_range.mp (hI_range hiI)) hi_not)
    have hj_pt := abs_le.mp (hptA j (Finset.mem_range.mp (hI_range hjI)) hj_not)
    have hi_blk := hI_block i hiI
    have hj_blk := hI_block j hjI
    have hij : (i : ℝ) - (j : ℝ) ≤ (L : ℝ) := by
      have : i ≤ j + L := by omega
      have hR : (i : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hX_mod : ∀ x ∈ X, x % M = c % M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hmod i (Finset.mem_sdiff.mp hi).1
  have hcap := card_residue_class_diam_le X c M (2 * (L : ℝ) + 8 * ε * (m : ℝ)) hM hW_nonneg hdiam hX_mod
  rw [hX_card] at hcap
  have h1 : (I.card : ℝ) - 2 * ε * (m : ℝ) - 1 ≤ (2 * (L : ℝ) + 8 * ε * (m : ℝ)) / (M : ℝ) := by
    linarith
  exact (le_div_iff₀ hMpos).mp h1

/-- **Theorem 2.2 (Exact Ceiling `M ≤ 4`) — Localized Capacity Bound:**
    Under `(P1) + (P2)`, if a block `I ⊆ [r₀, r₀ + L) ∩ [0, m)` has at least `L / 2` indices whose
    steps lie in a single residue class mod `M > 0`, and `36 δ^(1/3) m + 10 < L`, then **`M ≤ 4`**. -/
theorem localized_residue_capacity_M_le_4 (m r₀ L M c : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ) (I : Finset ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB)
    (hM : 0 < M)
    (hI_range : I ⊆ Finset.range m)
    (hI_block : ∀ i ∈ I, r₀ ≤ i ∧ i < r₀ + L)
    (hmod : ∀ i ∈ I, dA i % M = c % M)
    (hI_half : (L : ℝ) / 2 ≤ (I.card : ℝ))
    (hregime : 36 * δ ^ (1 / 3 : ℝ) * (m : ℝ) + 10 < (L : ℝ)) :
    M ≤ 4 := by
  have hbound := localized_residue_capacity_bound m r₀ L M c δ dA dB I hP1 hP2 hM hI_range hI_block hmod
  set ε : ℝ := δ ^ (1 / 3 : ℝ)
  have hcoeff_pos : 0 < (L : ℝ) / 2 - 2 * ε * (m : ℝ) - 1 := by
    have hεm : 0 ≤ ε * (m : ℝ) := by
      rcases pointwise_step_rigidity_P1_P2 m δ dA dB hP1 hP2 with ⟨BA, BB, _, _, hbc, _, _⟩
      have : (0 : ℝ) ≤ ((BA.card + BB.card : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  by_contra hgt
  push Not at hgt
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hgt
  have h1 : ((L : ℝ) / 2 - 2 * ε * (m : ℝ) - 1) * (M : ℝ) ≤
      ((I.card : ℝ) - 2 * ε * (m : ℝ) - 1) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : ((L : ℝ) / 2 - 2 * ε * (m : ℝ) - 1) * 5 ≤
      ((L : ℝ) / 2 - 2 * ε * (m : ℝ) - 1) * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hM5 (le_of_lt hcoeff_pos)
  linarith

/-! ## Section 4: Theorem 3 — Small-Difference Multiplicity Extinction under `(P1) + (P2)` -/

/-- Set of ordered pairs `(i, j)` with `0 ≤ i < j ≤ m` achieving `A(j) - A(i) = d`. -/
def diffPairs (dA : ℕ → ℕ) (m d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p =>
    p.1 < p.2 ∧ prefixSum dA p.2 - prefixSum dA p.1 = d

/-- Difference multiplicity `r_{A-A}(d) = |{ (i, j) : 0 ≤ i < j ≤ m, A(j) - A(i) = d }|`. -/
def diffMult (dA : ℕ → ℕ) (m d : ℕ) : ℕ :=
  (diffPairs dA m d).card

private lemma prefixSum_sub_eq_sum_Ico (dA : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum dA j - prefixSum dA i = ∑ t ∈ Finset.Ico i j, dA t := by
  unfold prefixSum
  have hadd : (∑ t ∈ Finset.range i, dA t) + (∑ t ∈ Finset.Ico i j, dA t) =
      ∑ t ∈ Finset.range j, dA t := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
  omega

private lemma prefixSum_strictMono {dA : ℕ → ℕ} {m : ℕ} (hpos : ∀ i < m, 1 ≤ dA i)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    prefixSum dA i < prefixSum dA j := by
  have hsub := prefixSum_sub_eq_sum_Ico dA (le_of_lt hij)
  have hle : dA i ≤ ∑ t ∈ Finset.Ico i j, dA t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)
  have hdi : 1 ≤ dA i := hpos i (lt_of_lt_of_le hij hj)
  omega

private lemma diffPairs_fst_injOn {dA : ℕ → ℕ} {m d : ℕ} (hpos : ∀ i < m, 1 ≤ dA i) :
    Set.InjOn Prod.fst (diffPairs dA m d : Set (ℕ × ℕ)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, diffPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hp hq
  have hp1_eq : p.1 = q.1 := hpq
  have hp2_le : p.2 ≤ m := Nat.lt_succ_iff.mp hp.1.2
  have hq2_le : q.2 ≤ m := Nat.lt_succ_iff.mp hq.1.2
  have hp_le : prefixSum dA p.1 ≤ prefixSum dA p.2 :=
    le_of_lt (prefixSum_strictMono hpos hp.2.1 hp2_le)
  have hq_le : prefixSum dA q.1 ≤ prefixSum dA q.2 :=
    le_of_lt (prefixSum_strictMono hpos hq.2.1 hq2_le)
  have hsum_eq : prefixSum dA p.2 = prefixSum dA q.2 := by
    rw [hp1_eq] at hp hp_le
    omega
  have hp2_eq : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact absurd hsum_eq (ne_of_lt (prefixSum_strictMono hpos hlt hq2_le))
    · exact heq
    · exact absurd hsum_eq (ne_of_gt (prefixSum_strictMono hpos hgt hp2_le))
  exact Prod.ext hp1_eq hp2_eq

private lemma diffMult_le_m {dA : ℕ → ℕ} {m d : ℕ} (hpos : ∀ i < m, 1 ≤ dA i) :
    diffMult dA m d ≤ m := by
  unfold diffMult
  have hinj := diffPairs_fst_injOn (d := d) hpos
  have hsub : (diffPairs dA m d).image Prod.fst ⊆ Finset.range m := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
    simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_range]
    omega
  calc (diffPairs dA m d).card
      = ((diffPairs dA m d).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

/-- **Theorem 3.1 — Unconditional Pure-`(P2)` Difference Multiplicity Bound:**
    From `(P2)` alone (distinct positive steps), for EVERY `d : ℕ`,
    `r_{A-A}(d) + r_{B-B}(d) ≤ min d (2 * m)`. -/
theorem diff_mult_sum_le_min_d_2m (m d : ℕ) (dA dB : ℕ → ℕ)
    (hP2 : DistinctPosStepsP2 m dA dB) :
    diffMult dA m d + diffMult dB m d ≤ min d (2 * m) := by
  let SA : Finset ℕ := (diffPairs dA m d).image (fun p => dA p.1)
  let SB : Finset ℕ := (diffPairs dB m d).image (fun p => dB p.1)
  have hA_inj : Set.InjOn (fun p : ℕ × ℕ => dA p.1) (diffPairs dA m d : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    have hp' := hp
    have hq' := hq
    simp only [Finset.mem_coe, diffPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp' hq'
    have hp1m : p.1 < m := by omega
    have hq1m : q.1 < m := by omega
    have hfst : p.1 = q.1 := hP2.2.2.1 p.1 hp1m q.1 hq1m hEq
    exact diffPairs_fst_injOn hP2.1 hp hq hfst
  have hB_inj : Set.InjOn (fun p : ℕ × ℕ => dB p.1) (diffPairs dB m d : Set (ℕ × ℕ)) := by
    intro p hp q hq hEq
    have hp' := hp
    have hq' := hq
    simp only [Finset.mem_coe, diffPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp' hq'
    have hp1m : p.1 < m := by omega
    have hq1m : q.1 < m := by omega
    have hfst : p.1 = q.1 := hP2.2.2.2.1 p.1 hp1m q.1 hq1m hEq
    exact diffPairs_fst_injOn hP2.2.1 hp hq hfst
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨q, hq, hEq⟩
    simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    exact hP2.2.2.2.2 p.1 (by omega) q.1 (by omega) hEq.symm
  have hcard_union : (SA ∪ SB).card = diffMult dA m d + diffMult dB m d := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hA_inj, Finset.card_image_of_injOn hB_inj]
    rfl
  rw [← hcard_union, le_min_iff]
  constructor
  · have hsub_d : SA ∪ SB ⊆ Finset.Icc 1 d := by
      intro x hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
        simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        have h1 : 1 ≤ dA p.1 := hP2.1 p.1 (by omega)
        have hsub := prefixSum_sub_eq_sum_Ico dA (le_of_lt hp.2.1)
        have hle : dA p.1 ≤ ∑ t ∈ Finset.Ico p.1 p.2, dA t :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hp.2.1⟩)
        omega
      · rcases Finset.mem_image.mp hxB with ⟨q, hq, rfl⟩
        simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        have h1 : 1 ≤ dB q.1 := hP2.2.1 q.1 (by omega)
        have hsub := prefixSum_sub_eq_sum_Ico dB (le_of_lt hq.2.1)
        have hle : dB q.1 ≤ ∑ t ∈ Finset.Ico q.1 q.2, dB t :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hq.2.1⟩)
        omega
    calc (SA ∪ SB).card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsub_d
      _ = d := by simp
  · have hsub_S : SA ∪ SB ⊆ stepSet dA dB m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨p, hp, rfl⟩
        simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem dA (Finset.mem_range.mpr (by omega)))
      · rcases Finset.mem_image.mp hxB with ⟨q, hq, rfl⟩
        simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem dB (Finset.mem_range.mpr (by omega)))
    calc (SA ∪ SB).card ≤ (stepSet dA dB m).card := Finset.card_le_card hsub_S
      _ = 2 * m := stepSet_card_eq hP2 le_rfl

private lemma sum_Ico_two_mul (i ℓ : ℕ) :
    ∑ t ∈ Finset.Ico i (i + ℓ), (2 * t : ℝ) =
      2 * (ℓ : ℝ) * (i : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hEq : Finset.Ico i (i + (n + 1)) = insert (i + n) (Finset.Ico i (i + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hEq, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- **Theorem 3.2 (Run-Length Split for Any `K ≥ 1`):**
    Given positive steps `dA` on `0..m-1` and an exceptional set `B_bad` outside which
    `|dA i - 2 i| ≤ E` (`E ≥ 0`), for EVERY `d : ℕ` and EVERY `K ≥ 1`:
    `r_{A-A}(d) ≤ K * |B_bad| + K * (E + 1) + d / (2 * K) + E / 2 + 1`. -/
theorem small_diff_mult_run_split (m d K : ℕ) (E : ℝ) (dA : ℕ → ℕ) (B_bad : Finset ℕ)
    (hpos : ∀ i < m, 1 ≤ dA i)
    (hE : 0 ≤ E) (hK : 1 ≤ K)
    (hgood : ∀ i < m, i ∉ B_bad → |(dA i : ℝ) - 2 * (i : ℝ)| ≤ E) :
    (diffMult dA m d : ℝ) ≤
      (K : ℝ) * (B_bad.card : ℝ) + (K : ℝ) * (E + 1) +
      (d : ℝ) / (2 * (K : ℝ)) + E / 2 + 1 := by
  let P : Finset (ℕ × ℕ) := diffPairs dA m d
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
  have hP_card : P.card ≤ P₁.card + P₂.card + P₃.card := by
    calc P.card ≤ (P₁ ∪ P₂ ∪ P₃).card := Finset.card_le_card hcover
      _ ≤ (P₁ ∪ P₂).card + P₃.card := Finset.card_union_le _ _
      _ ≤ P₁.card + P₂.card + P₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hfst_inj := diffPairs_fst_injOn (d := d) hpos
  -- Bound 1: P₁.card ≤ K * B_bad.card
  have hP₁ : (P₁.card : ℝ) ≤ (K : ℝ) * (B_bad.card : ℝ) := by
    have hinj1 : Set.InjOn Prod.fst (P₁ : Set (ℕ × ℕ)) :=
      hfst_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hsub1 : P₁.image Prod.fst ⊆ (B_bad ×ˢ Finset.range K).image (fun q => q.1 - q.2) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨t, htIco, htB⟩
      have ht := Finset.mem_Ico.mp htIco
      refine Finset.mem_image.mpr ⟨(t, t - p.1), ?_, by omega⟩
      exact Finset.mem_product.mpr ⟨htB, Finset.mem_range.mpr (by omega)⟩
    have hc1 : P₁.card ≤ K * B_bad.card := by
      calc P₁.card = (P₁.image Prod.fst).card := (Finset.card_image_of_injOn hinj1).symm
        _ ≤ ((B_bad ×ˢ Finset.range K).image (fun q => q.1 - q.2)).card := Finset.card_le_card hsub1
        _ ≤ (B_bad ×ˢ Finset.range K).card := Finset.card_image_le
        _ = B_bad.card * K := by simp
        _ = K * B_bad.card := Nat.mul_comm _ _
    exact_mod_cast hc1
  -- Bound 2: P₂.card ≤ K * (E + 1)
  have hP₂ : (P₂.card : ℝ) ≤ (K : ℝ) * (E + 1) := by
    have hsub2 : P₂ ⊆ (Finset.Icc 1 K).biUnion (fun ℓ => P₂.filter (fun p => p.2 - p.1 = ℓ)) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlen_le := (Finset.mem_filter.mp hp).2.2
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2.1
      exact Finset.mem_biUnion.mpr ⟨p.2 - p.1, Finset.mem_Icc.mpr ⟨by omega, hlen_le⟩,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hcard_sum : (P₂.card : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc 1 K, ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) := by
      have hN : P₂.card ≤ ∑ ℓ ∈ Finset.Icc 1 K, (P₂.filter (fun p => p.2 - p.1 = ℓ)).card :=
        le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le
      exact_mod_cast hN
    have hper_l : ∀ ℓ ∈ Finset.Icc 1 K,
        ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) ≤ E + 1 := by
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓK : ℓ ≤ K := (Finset.mem_Icc.mp hℓ).2
      let Q := P₂.filter (fun p => p.2 - p.1 = ℓ)
      let IQ := Q.image Prod.fst
      have hinjQ : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) :=
        hfst_inj.mono (Finset.coe_subset.mpr
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
      have hQ_eq : Q.card = IQ.card := (Finset.card_image_of_injOn hinjQ).symm
      rw [hQ_eq]
      by_cases hne : IQ.Nonempty
      · have happrox : ∀ p ∈ Q,
            |((d : ℝ) - (2 * (ℓ : ℝ) * (p.1 : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1)))| ≤ (ℓ : ℝ) * E := by
          intro p hpQ
          have hp2 := (Finset.mem_filter.mp hpQ).1
          have hplen : p.2 - p.1 = ℓ := (Finset.mem_filter.mp hpQ).2
          have hpP := (Finset.mem_filter.mp hp2).1
          have hgood_p := (Finset.mem_filter.mp hp2).2.1
          simp only [P, diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpP
          have hp2_eq : p.2 = p.1 + ℓ := by omega
          have hp2_le_m : p.1 + ℓ ≤ m := by omega
          have hsum_d : ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), (dA t : ℝ) = (d : ℝ) := by
            have hN : ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), dA t = d := by
              rw [← hp2_eq, ← prefixSum_sub_eq_sum_Ico dA (le_of_lt hpP.2.1)]
              exact hpP.2.2
            exact_mod_cast hN
          have hdiff_eq : (d : ℝ) - (2 * (ℓ : ℝ) * (p.1 : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1)) =
              ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), ((dA t : ℝ) - 2 * (t : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_d, sum_Ico_two_mul]
          rw [hdiff_eq]
          calc |∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), ((dA t : ℝ) - 2 * (t : ℝ))|
              ≤ ∑ t ∈ Finset.Ico p.1 (p.1 + ℓ), |(dA t : ℝ) - 2 * (t : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.Ico p.1 (p.1 + ℓ), E := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htI := Finset.mem_Ico.mp ht
                exact hgood t (by omega)
                  (hgood_p t (Finset.mem_Ico.mpr ⟨htI.1, by omega⟩))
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
        have hba : (b : ℝ) - (a : ℝ) ≤ E := by nlinarith
        have hsub_ab : IQ ⊆ Finset.Icc a b := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le IQ x hx, Finset.le_max' IQ x hx⟩
        have hab_le : a ≤ b := Finset.min'_le IQ b (Finset.max'_mem IQ hne)
        have hcard_ab : IQ.card ≤ b - a + 1 := by
          have := Finset.card_le_card hsub_ab
          simp only [Nat.card_Icc] at this
          omega
        have hcardR : (IQ.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
          have h1 : (IQ.card : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_ab
          rw [Nat.cast_add, Nat.cast_sub hab_le, Nat.cast_one] at h1
          exact h1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
    calc (P₂.card : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 1 K, ((P₂.filter (fun p => p.2 - p.1 = ℓ)).card : ℝ) := hcard_sum
      _ ≤ ∑ _ ∈ Finset.Icc 1 K, (E + 1) := Finset.sum_le_sum hper_l
      _ = (K : ℝ) * (E + 1) := by simp; ring
  -- Bound 3: P₃.card ≤ d / (2 * K) + E / 2 + 1
  have hP₃ : (P₃.card : ℝ) ≤ (d : ℝ) / (2 * (K : ℝ)) + E / 2 + 1 := by
    let I₃ := P₃.image Prod.fst
    have hinj3 : Set.InjOn Prod.fst (P₃ : Set (ℕ × ℕ)) :=
      hfst_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hP3_eq : P₃.card = I₃.card := (Finset.card_image_of_injOn hinj3).symm
    rw [hP3_eq]
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    by_cases hne : I₃.Nonempty
    · set b := I₃.max' hne
      rcases Finset.mem_image.mp (Finset.max'_mem I₃ hne) with ⟨pb, hpb, hpb_eq⟩
      change pb.1 = b at hpb_eq
      have hpbP := (Finset.mem_filter.mp hpb).1
      have hgood_b := (Finset.mem_filter.mp hpb).2.1
      have hlen_gt := (Finset.mem_filter.mp hpb).2.2
      simp only [P, diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpbP
      have hsub_Ico : Finset.Ico pb.1 (pb.1 + K) ⊆ Finset.Ico pb.1 pb.2 := by
        intro t ht
        simp only [Finset.mem_Ico] at ht ⊢
        omega
      have hsum_le_d : ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), (dA t : ℝ) ≤ (d : ℝ) := by
        have hN : ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), dA t ≤ d := by
          calc ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), dA t
              ≤ ∑ t ∈ Finset.Ico pb.1 pb.2, dA t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico (fun _ _ _ => Nat.zero_le _)
            _ = prefixSum dA pb.2 - prefixSum dA pb.1 :=
                (prefixSum_sub_eq_sum_Ico dA (le_of_lt hpbP.2.1)).symm
            _ = d := hpbP.2.2
        exact_mod_cast hN
      have hsum_lb : (K : ℝ) * (2 * (b : ℝ) - E) ≤ ∑ t ∈ Finset.Ico pb.1 (pb.1 + K), (dA t : ℝ) := by
        have h1 : (K : ℝ) * (2 * (b : ℝ) - E) = ∑ _ ∈ Finset.Ico pb.1 (pb.1 + K), (2 * (b : ℝ) - E) := by
          simp; ring
        rw [h1]
        refine Finset.sum_le_sum fun t ht => ?_
        have htI := Finset.mem_Ico.mp ht
        have htm : t < m := by omega
        have hgt := (abs_le.mp (hgood t htm (hgood_b t ht))).1
        have hbt : (b : ℝ) ≤ (t : ℝ) := by
          rw [← hpb_eq]
          exact_mod_cast htI.1
        linarith
      have hb_le : (b : ℝ) ≤ (d : ℝ) / (2 * (K : ℝ)) + E / 2 := by
        have h1 : (K : ℝ) * (2 * (b : ℝ) - E) ≤ (d : ℝ) := le_trans hsum_lb hsum_le_d
        have h2 : 2 * (b : ℝ) - E ≤ (d : ℝ) / (K : ℝ) := (le_div_iff₀' hKpos).mpr h1
        have h3 : (d : ℝ) / (2 * (K : ℝ)) = ((d : ℝ) / (K : ℝ)) / 2 := by ring
        linarith
      have hI3_sub : I₃ ⊆ Finset.range (b + 1) := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I₃ x hx))
      have hcard_le : I₃.card ≤ b + 1 := by
        calc I₃.card ≤ (Finset.range (b + 1)).card := Finset.card_le_card hI3_sub
          _ = b + 1 := Finset.card_range _
      have hcardR : (I₃.card : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ (d : ℝ) / (2 * (K : ℝ)) := by positivity
      linarith
  have hP_cardR : (diffMult dA m d : ℝ) ≤ (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) := by
    exact_mod_cast hP_card
  linarith

/-- **Theorem 3.2 (Optimized `(P1) + (P2)` Extinction Bound):**
    Under `(P1) + (P2)`, for EVERY `d : ℕ`:
    `r_{A-A}(d) ≤ 2 * √(3 * d * δ^(1/3) * m) + 8 * δ^(1/3) * m + 2`
    (and identically for `r_{B-B}(d)` by symmetry). -/
theorem small_diff_mult_extinction_P1_P2 (m d : ℕ) (δ : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB) :
    (diffMult dA m d : ℝ) ≤
      2 * Real.sqrt (3 * (d : ℝ) * δ ^ (1 / 3 : ℝ) * (m : ℝ)) +
      8 * δ ^ (1 / 3 : ℝ) * (m : ℝ) + 2 ∧
    (diffMult dB m d : ℝ) ≤
      2 * Real.sqrt (3 * (d : ℝ) * δ ^ (1 / 3 : ℝ) * (m : ℝ)) +
      8 * δ ^ (1 / 3 : ℝ) * (m : ℝ) + 2 := by
  have hsingle : ∀ (fA fB : ℕ → ℕ), ParabolicP1 m δ fA fB → DistinctPosStepsP2 m fA fB →
      (diffMult fA m d : ℝ) ≤
        2 * Real.sqrt (3 * (d : ℝ) * δ ^ (1 / 3 : ℝ) * (m : ℝ)) +
        8 * δ ^ (1 / 3 : ℝ) * (m : ℝ) + 2 := by
    intro fA fB h1 h2
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : diffMult fA 0 d = 0 := Nat.eq_zero_of_le_zero (diffMult_le_m h2.1)
      simp [h0]
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h2dm : 1 ≤ 2 * δ * (m : ℝ) :=
      (parabolic_P1_P2_delta_lower_bound m δ fA fB h1 h2).1 hm1
    have hδpos : 0 < δ := by nlinarith
    set ε : ℝ := δ ^ (1 / 3 : ℝ)
    have hεpos : 0 < ε := Real.rpow_pos_of_pos hδpos _
    have hε3 : ε ^ 3 = δ := by
      dsimp only [ε]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδpos)]
      norm_num
    set RHS : ℝ := 2 * Real.sqrt (3 * (d : ℝ) * ε * (m : ℝ)) + 8 * ε * (m : ℝ) + 2
    by_cases htriv : (m : ℝ) ≤ RHS
    · have hle : (diffMult fA m d : ℝ) ≤ (m : ℝ) := by exact_mod_cast diffMult_le_m h2.1
      exact le_trans hle htriv
    push Not at htriv
    -- Non-trivial regime: RHS < m
    have hε_lt : ε < 1 / 8 := by
      have hsq_nonneg : 0 ≤ Real.sqrt (3 * (d : ℝ) * ε * (m : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have h2sq_lt : 2 * Real.sqrt (3 * (d : ℝ) * ε * (m : ℝ)) < (m : ℝ) := by
      have : 0 < 8 * ε * (m : ℝ) + 2 := by positivity
      linarith
    rcases pointwise_step_rigidity_P1_P2 m δ fA fB h1 h2 with
      ⟨BA, BB, _, _, hbad_card, hptA, _⟩
    have hBA_le : (BA.card : ℝ) ≤ 2 * ε * (m : ℝ) := by
      have : (BA.card : ℝ) ≤ ((BA.card + BB.card : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans this hbad_card
    set A : ℝ := 6 * ε * (m : ℝ)
    set B : ℝ := (d : ℝ) / 2
    have hApos : 0 < A := by positivity
    have hBnonneg : 0 ≤ B := by positivity
    have hAB : A * B = 3 * (d : ℝ) * ε * (m : ℝ) := by dsimp only [A, B]; ring
    by_cases hBA_cmp : B ≤ A
    · -- Subcase B ≤ A: K = 1
      have hsplit := small_diff_mult_run_split m d 1 (4 * ε * (m : ℝ)) fA BA
        h2.1 (by positivity) le_rfl hptA
      have hB_le_sq : B ≤ Real.sqrt (A * B) :=
        calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hBnonneg).symm
          _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by nlinarith)
      rw [hAB] at hB_le_sq
      have h1_eval : (1 : ℝ) * (BA.card : ℝ) + (1 : ℝ) * (4 * ε * (m : ℝ) + 1) +
          (d : ℝ) / (2 * (1 : ℝ)) + 4 * ε * (m : ℝ) / 2 + 1 ≤
          B + 8 * ε * (m : ℝ) + 2 := by
        dsimp only [B]
        linarith
      have hsq_nonneg : 0 ≤ Real.sqrt (3 * (d : ℝ) * ε * (m : ℝ)) := Real.sqrt_nonneg _
      simp only [Nat.cast_one] at hsplit
      dsimp only [RHS]
      linarith
    · -- Subcase A < B: K = ⌈√(B / A)⌉ ≥ 2
      push Not at hBA_cmp
      set x : ℝ := Real.sqrt (B / A)
      have hx_gt1 : 1 < x := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hApos).mpr hBA_cmp)
      set K : ℕ := Nat.ceil x
      have hK_ge_x : x ≤ (K : ℝ) := Nat.le_ceil x
      have hK_lt : (K : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      have hK_ge2 : 2 ≤ K := by
        have : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le hx_gt1 hK_ge_x
        exact_mod_cast (by
          have hNat : 1 < K := by exact_mod_cast this
          omega : 2 ≤ K)
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_ge2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
      have hsplit := small_diff_mult_run_split m d K (4 * ε * (m : ℝ)) fA BA
        h2.1 (by positivity) (by omega) hptA
      -- Exact AM-GM remainder: K * A + B / K = 2 * √(A * B) + A * (K - x)^2 / K ≤ 2 * √(A * B) + A / 2
      have hx2 : x ^ 2 = B / A := Real.sq_sqrt (div_nonneg hBnonneg (le_of_lt hApos))
      have hB_eq : B = A * x ^ 2 := by
        rw [hx2]; field_simp
      have hAx : A * x = Real.sqrt (A * B) :=
        calc A * x = Real.sqrt (A ^ 2) * Real.sqrt (B / A) := by
              rw [Real.sqrt_sq (le_of_lt hApos)]
          _ = Real.sqrt (A ^ 2 * (B / A)) := (Real.sqrt_mul (sq_nonneg A) _).symm
          _ = Real.sqrt (A * B) := by congr 1; field_simp
      have hrem : (K : ℝ) * A + B / (K : ℝ) ≤ 2 * Real.sqrt (A * B) + A / 2 := by
        have hid : (K : ℝ) * A + B / (K : ℝ) - 2 * (A * x) = A * ((K : ℝ) - x) ^ 2 / (K : ℝ) := by
          rw [hB_eq]; field_simp; ring
        have hdiff_lt1 : ((K : ℝ) - x) ^ 2 ≤ 1 := by
          have h1 : 0 ≤ (K : ℝ) - x := by linarith
          have h2 : (K : ℝ) - x ≤ 1 := by linarith
          nlinarith
        have hfrac : A * ((K : ℝ) - x) ^ 2 / (K : ℝ) ≤ A / 2 := by
          rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        rw [← hAx]
        linarith
      -- Show K ≤ 3 * ε * m + 1
      have hx_lt_3εm : x < 3 * ε * (m : ℝ) := by
        have h2Ax : 2 * A * x < (m : ℝ) := by
          rw [mul_assoc, hAx, hAB]
          exact h2sq_lt
        have h36 : 1 ≤ 36 * ε ^ 2 * (m : ℝ) := by
          have h1 : 1 ≤ 2 * ε ^ 3 * (m : ℝ) := by rw [hε3]; exact h2dm
          nlinarith
        have hprod : 2 * A * (3 * ε * (m : ℝ)) = 36 * ε ^ 2 * (m : ℝ) * (m : ℝ) := by
          dsimp only [A]; ring
        have hm_le : (m : ℝ) ≤ 2 * A * (3 * ε * (m : ℝ)) := by
          rw [hprod]
          nlinarith
        have h2A_pos : 0 < 2 * A := by positivity
        nlinarith
      have hK_le : (K : ℝ) ≤ 3 * ε * (m : ℝ) + 1 := by linarith
      have hdiv_eq : (d : ℝ) / (2 * (K : ℝ)) = B / (K : ℝ) := by dsimp only [B]; ring
      have hstep1 : (K : ℝ) * (BA.card : ℝ) + (K : ℝ) * (4 * ε * (m : ℝ) + 1) +
          (d : ℝ) / (2 * (K : ℝ)) + 4 * ε * (m : ℝ) / 2 + 1 ≤
          ((K : ℝ) * A + B / (K : ℝ)) + (K : ℝ) + 2 * ε * (m : ℝ) + 1 := by
        rw [hdiv_eq]
        have hKBA : (K : ℝ) * (BA.card : ℝ) ≤ (K : ℝ) * (2 * ε * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hBA_le (le_of_lt hKpos)
        dsimp only [A]
        linarith
      rw [hAB] at hrem
      dsimp only [RHS, A] at hrem ⊢
      linarith
  exact ⟨hsingle dA dB hP1 hP2, hsingle dB dA hP1.symm hP2.symm⟩

/-- **Theorem 3.2 (Normalized Ratio Corollary):**
    Under `(P1) + (P2)`, for every `m ≥ 1`, every `C ≥ 0`, and every `d ≤ C * m`:
    `r_{A-A}(d) / m ≤ 2 * √(3 * C) * δ^(1/6) + 8 * δ^(1/3) + 2 / m` (so `= O(√C δ^(1/6)) → 0`). -/
theorem small_diff_mult_ratio_bound (m d : ℕ) (δ C : ℝ) (dA dB : ℕ → ℕ)
    (hP1 : ParabolicP1 m δ dA dB) (hP2 : DistinctPosStepsP2 m dA dB)
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hd : (d : ℝ) ≤ C * (m : ℝ)) :
    (diffMult dA m d : ℝ) / (m : ℝ) ≤
      2 * Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) + 8 * δ ^ (1 / 3 : ℝ) + 2 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2dm : 1 ≤ 2 * δ * (m : ℝ) :=
    (parabolic_P1_P2_delta_lower_bound m δ dA dB hP1 hP2).1 hm
  have hδpos : 0 < δ := by nlinarith
  have hεpos : 0 < δ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδpos _
  have hmain := (small_diff_mult_extinction_P1_P2 m d δ dA dB hP1 hP2).1
  have hsq_le : Real.sqrt (3 * (d : ℝ) * δ ^ (1 / 3 : ℝ) * (m : ℝ)) ≤
      Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) * (m : ℝ) := by
    have hrhs_nonneg : 0 ≤ Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) * (m : ℝ) := by positivity
    rw [← Real.sqrt_sq hrhs_nonneg]
    refine Real.sqrt_le_sqrt ?_
    have hpow : (δ ^ (1 / 6 : ℝ)) ^ 2 = δ ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδpos)]
      norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow]
    have h1 : 3 * (d : ℝ) * δ ^ (1 / 3 : ℝ) * (m : ℝ) ≤
        3 * (C * (m : ℝ)) * δ ^ (1 / 3 : ℝ) * (m : ℝ) := by
      have hfactor : 0 ≤ 3 * δ ^ (1 / 3 : ℝ) * (m : ℝ) := by positivity
      nlinarith
    linarith
  have hnum : (diffMult dA m d : ℝ) ≤
      (2 * Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) + 8 * δ ^ (1 / 3 : ℝ) + 2 / (m : ℝ)) * (m : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hexp : (2 * Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) + 8 * δ ^ (1 / 3 : ℝ) + 2 / (m : ℝ)) * (m : ℝ) =
        2 * (Real.sqrt (3 * C) * δ ^ (1 / 6 : ℝ) * (m : ℝ)) + 8 * δ ^ (1 / 3 : ℝ) * (m : ℝ) + 2 := by
      field_simp
    rw [hexp]
    linarith
  exact (div_le_iff₀ hmpos).mpr hnum

end Erdos34Mathlib

/-! ## Axiom Audits for Every Exported Theorem -/

#print axioms Erdos34Mathlib.prefixSum_zero
#print axioms Erdos34Mathlib.prefixSum_succ
#print axioms Erdos34Mathlib.ParabolicP1.symm
#print axioms Erdos34Mathlib.DistinctPosStepsP2.symm
#print axioms Erdos34Mathlib.stepSet_card_eq
#print axioms Erdos34Mathlib.stepSet_zero_not_mem
#print axioms Erdos34Mathlib.stepSet_sum_eq
#print axioms Erdos34Mathlib.collisionFree_translate_inter_card_le_one
#print axioms Erdos34Mathlib.debruijn_clique_duality_bound
#print axioms Erdos34Mathlib.card_sub_one_mul_le_max_sub_min_of_modEq
#print axioms Erdos34Mathlib.card_residue_class_Icc_le
#print axioms Erdos34Mathlib.card_residue_class_Ico_le
#print axioms Erdos34Mathlib.card_residue_class_diam_le
#print axioms Erdos34Mathlib.block_crt_pair_card_le
#print axioms Erdos34Mathlib.block_crt_pigeonhole_collapse
#print axioms Erdos34Mathlib.parabolic_rho_integral_one
#print axioms Erdos34Mathlib.parabolic_rho_sq_integral_ln2
#print axioms Erdos34Mathlib.distinct_pos_sum_excess_identity
#print axioms Erdos34Mathlib.distinct_pos_sum_excess_sq
#print axioms Erdos34Mathlib.distinct_pos_sum_excess_quantitative
#print axioms Erdos34Mathlib.parabolic_P1_P2_delta_lower_bound
#print axioms Erdos34Mathlib.step_set_rigidity_P1_P2
#print axioms Erdos34Mathlib.pointwise_step_rigidity_parametric
#print axioms Erdos34Mathlib.pointwise_step_rigidity_P1_P2
#print axioms Erdos34Mathlib.global_residue_capacity_bound
#print axioms Erdos34Mathlib.global_capacity_rules_out_K_sq
#print axioms Erdos34Mathlib.localized_residue_capacity_bound
#print axioms Erdos34Mathlib.localized_residue_capacity_M_le_4
#print axioms Erdos34Mathlib.diff_mult_sum_le_min_d_2m
#print axioms Erdos34Mathlib.small_diff_mult_run_split
#print axioms Erdos34Mathlib.small_diff_mult_extinction_P1_P2
#print axioms Erdos34Mathlib.small_diff_mult_ratio_bound

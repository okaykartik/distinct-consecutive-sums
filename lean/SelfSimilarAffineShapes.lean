import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews
import AllAffineOneOverNineAConjecture
import CyclicDelayChain

/-!
# Self-Similar Pairing Decompositions (`self > flat > constant`), Discrete Cauchy–Schwarz
# Macroscopic Shape Inversion at `A ≥ 2`, and Two-Branch `(L, R)` Affine Renormalization

Pure Init-only Core Lean 4 (`v4.37.0`) formalization (ZERO Mathlib, ZERO `Real`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`, ZERO `FloorBridge` / `AnalyticBridge`).

## Mathematical Overview & Main Theorems (`E34SelfSimilarShapes`)

1. **Universal Run-Supply Ceiling (`1/2`) vs. Target-Box Capacity (`A/2`) (`ALL`, `ALL-AFFINE`):**
   - `two_mul_sameLenCount_le` & `two_mul_affineDistinctCount_le`: for EVERY sequence `π` and EVERY
     affine reading `A · v + B`, `2 · S_{A,B}(π) ≤ 2 · E(π) ≤ n(n + 1)` — proving unconditionally
     that no shape functional or construction in any affine reading can ever have a distinct-run
     count ceiling exceeding `1/2` of `n²`.
   - `perm_total_sum_two_mul` & `perm_affine_target_span`: for EVERY permutation `IsPerm n π`
     (`n ≥ 1`), `2 · rangeSum π 0 n = n(n + 1)` and the full-array target in `A · v + B` satisfies
     `2 · segSum (affineSeq A B π) 0 (n - 1) = A · n(n + 1) + 2 B n` (so for every `A ≥ 2`, the
     available integer target box `[A + B, A · n(n + 1)/2 + B n]` has size `(A/2) n² ≥ n²`, at
     least twice the `n(n + 1)/2` run supply).

2. **Discrete Cauchy–Schwarz Macroscopic Short-Run Density Inversion (`ALL`, `THEORY`):**
   - Models `synthesis/shape_ceiling.py`'s `K`-piece stepped macroscopic shapes `[(p_1, a_1), …]`
     in exact cleared-denominator integer arithmetic (`shapeWidth`, `shapeMass`, `shapeProdA`,
     `shapeRho0Num`).
   - `twoPiece_cauchy_schwarz_exact_identity` & `twoPiece_strict_overflow_iff_nonflat`:
     `(p₁ a₁ + p₂ a₂)(p₁ a₂ + p₂ a₁) = a₁ a₂ (p₁ + p₂)² + p₁ p₂ ((a₁ - a₂)² + (a₂ - a₁)²)`,
     strictly exceeding `a₁ a₂ (p₁ + p₂)²` (for `p₁, p₂ > 0`) **if and only if `a₁ ≠ a₂`**.
     For mean height `1/2` (`2(p₁ a₁ + p₂ a₂) = S(p₁ + p₂)`), this proves `ρ_f(0^+) ≥ 2` with
     equality **iff `a₁ = a₂` is macroscopically flat**: `#34` (`A = 1`, grid cap `1`) always
     overflows near `u = 0` and benefits from macroscopic curvature, whereas `2v + 1` (`A = 2`,
     grid cap `2`) has zero macroscopic overflow on flat `f ≡ 1/2` (`Φ_2(flat) = 1/2`) and
     strict short-run overflow `ρ_f(0^+) > 2` on every non-flat macroscopic step shape.
   - `stepShape_cauchy_schwarz_general`: universal `K`-piece induction proving
     `shapeMass pieces * shapeRho0Num pieces ≥ shapeProdA pieces * (shapeWidth pieces)²` for every
     list of step pieces.

3. **Full Two-Branch `(L, R)` Self-Similar Pairing Tree, `METH-98` Step Halving, & Multi-Scale
   Delay-`d` Collapse to `constant` (`ALL-AFFINE`, `DESIGN`, `AFFINE-DESIGN`):**
   - `leftPairSeq_affine_renorm`, `rightPairSeq_affine_renorm`, `iterLeftPairSeq_affine_renorm`:
     exact renormalization laws proving that left/right pairing maps even-even and odd-odd runs in
     view `(A, B)` identically to runs of `leftPairSeq π` and `rightPairSeq π` in view `(A, 2B)`
     (and `2^r`-aligned runs to `iterLeftPairSeq r π` in view `(A, 2^r · B)`), upgrading `METH-73`
     to all affine views `A · v + B`.
   - `step523_collapses_L_and_R_level1` & `step4717_cancels_L_doubles_R_then_zero`: Core Lean 4
     formalization of `METH-98`'s lane-step halving operator on `523` (`(+δ, -δ) → (0)` on both
     `L` and `R` at Level 1) vs. `4717` / `best1` (`(-δ, +δ, +δ, -δ) → (0, 0)` on `L` and
     `(+2δ, -2δ) → (0)` on `R`: `L = flat/const`, `R = self → flat/const`).
   - `cyclicDelayChain_leftPair_d0_const`, `cyclicDelayChain_leftPair_eq`,
     `cyclicDelayChain_rightPair_eq`, & `cyclicDelayChain_iterLeftPair_window_band`: on the cyclic
     delay necklace `cyclicDelayChainPerm m idx d`, `d = 0` (`Welch`) collapses `leftPairSeq` to
     the constant `2m + 1` at Level 1 (`(const, self)`), whereas for `d ≥ 1` both `L` and `R` stay
     non-constant across micro-scales and every `r`-th dyadic level block entry `iterLeftPairSeq r`
     stays uniformly trapped inside `2^{r-1} (2m + 1) ± d · m` (`self` for `2^r ≲ 2d`, collapsing to
     `constant` with relative spread `≤ d / 2^r → 0` for `2^r ≫ 2d`).
-/

set_option autoImplicit false

namespace E34SelfSimilarShapes

open E34OE
open E34TwoAxis
open E34OpenChain
open E34AllAffine1Over9A
open E34CyclicChain

/-! ## Section 1: Universal Run-Supply Ceiling (`1/2`) vs. Target-Box Expansion (`A/2`) -/

private theorem eraseDups_length_le_self {α : Type} [BEq α] :
    ∀ (L : List α), L.eraseDups.length ≤ L.length
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have ih := eraseDups_length_le_self (as.filter fun b => !b == a)
    have hflt := List.length_filter_le (fun b => !b == a) as
    omega
termination_by L => L.length
decreasing_by
  simp_wf
  have hflt := List.length_filter_le (fun b => !b == a) as
  omega

/-- **`ALL`**: Every sequence `π` of length `n` has at most `n(n + 1)/2` distinct `(length, sum)`
    pairs (`2 · E(π) ≤ n(n + 1)`). -/
theorem two_mul_sameLenCount_le (n : Nat) (π : Nat → Nat) :
    2 * sameLenCount n π ≤ n * (n + 1) := by
  unfold sameLenCount
  have hle := eraseDups_length_le_self (allLenSums n π)
  have hlen := allLenSums_length_eq n π
  omega

/-- **`ALL-AFFINE`**: Every sequence `π` of length `n` has `2 · S_{A,B}(π) ≤ n(n + 1)` in EVERY
    affine reading `A · v + B` — no shape cap in run-count units can ever exceed `1/2` of `n²`. -/
theorem two_mul_affineDistinctCount_le (A B n : Nat) (π : Nat → Nat) :
    2 * affineDistinctCount A B n π ≤ n * (n + 1) := by
  have h1 := affine_le_sameLen A B n π
  have h2 := two_mul_sameLenCount_le n π
  omega

private theorem rangeSum_perm_total_aux (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  have hlo := perm_interval_concentration n 0 n π hp (Nat.zero_le n) (Nat.le_refl n)
  simp only [Nat.sub_zero, rangeSum] at hlo
  by_cases hn0 : n = 0
  · subst hn0; simp [rangeSum]
  · let comp : Nat → Nat := fun i => if i < n then n + 1 - π i else 0
    have hcomp_perm : IsPerm n comp := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hb := hp.1 i hi
        simp only [comp, hi, ↓reduceIte]
        omega
      · intro i j hi hj heq
        have hbi := hp.1 i hi
        have hbj := hp.1 j hj
        simp only [comp, hi, hj, ↓reduceIte] at heq
        exact hp.2.1 i j hi hj (by omega)
      · intro y hy1 hyn
        obtain ⟨i, hi, hpi⟩ := hp.2.2 (n + 1 - y) (by omega) (by omega)
        refine ⟨i, hi, ?_⟩
        simp only [comp, hi, ↓reduceIte]
        omega
    have hlo_comp := perm_interval_concentration n 0 n comp hcomp_perm (Nat.zero_le n) (Nat.le_refl n)
    simp only [Nat.sub_zero, rangeSum] at hlo_comp
    have hsum_add : ∀ k ≤ n, rangeSum π 0 k + rangeSum comp 0 k = k * (n + 1) := by
      intro k hk
      induction k with
      | zero => simp [rangeSum]
      | succ k ih =>
        have hklt : k < n := by omega
        have hb := hp.1 k hklt
        have ihk := ih (by omega)
        rw [rangeSum, rangeSum]
        have hc : comp (0 + k) = n + 1 - π k := by
          simp only [Nat.zero_add, comp, hklt, ↓reduceIte]
        have hp0 : π (0 + k) = π k := by simp
        rw [hc, hp0]
        have hmul : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := Nat.succ_mul k (n + 1)
        omega
    have htot := hsum_add n (Nat.le_refl n)
    have hmul2 : 2 * (n * (n + 1)) = n * (n + 1) + n * (n + 1) := Nat.two_mul (n * (n + 1))
    omega

/-- **`ALL`**: Exact total sum of any permutation `IsPerm n π`: `2 · rangeSum π 0 n = n(n + 1)`. -/
theorem perm_total_sum_two_mul (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) :=
  rangeSum_perm_total_aux n π hp

/-- **`ALL-AFFINE`**: Target-box capacity expansion for `A ≥ 2`.
    For any permutation `IsPerm n π` (`n ≥ 1`), the full-length affine target equals
    `A · n(n + 1)/2 + B · n`, so for every `A ≥ 2` the target box spans at least `n(n + 1)`
    integers (`≥ (A/2) n² ≥ 1.0 n²`), strictly exceeding twice the `n(n + 1)/2` run supply. -/
theorem perm_affine_target_span (A B n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hn : 1 ≤ n) :
    2 * segSum (affineSeq A B π) 0 (n - 1) = A * (n * (n + 1)) + 2 * B * n ∧
    (2 ≤ A → n * (n + 1) ≤ segSum (affineSeq A B π) 0 (n - 1)) := by
  have h1 : 0 + (n - 1) = n - 1 := Nat.zero_add (n - 1)
  have hseg := affine_segSum A B π 0 (n - 1)
  rw [h1] at hseg
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hseg
  have hsum : segSum π 0 (n - 1) = rangeSum π 0 n := by
    unfold segSum
    have : n - 1 + 1 - 0 = n := by omega
    rw [this]
  rw [hsum] at hseg
  have htot := perm_total_sum_two_mul n π hp
  have heq : 2 * segSum (affineSeq A B π) 0 (n - 1) = A * (n * (n + 1)) + 2 * B * n := by
    rw [hseg]
    calc 2 * (A * rangeSum π 0 n + B * n)
        = A * (2 * rangeSum π 0 n) + 2 * B * n := by
          rw [Nat.mul_add]
          ac_rfl
      _ = A * (n * (n + 1)) + 2 * B * n := by rw [htot]
  refine ⟨heq, fun hA => ?_⟩
  have hge : 2 * (n * (n + 1)) ≤ A * (n * (n + 1)) := Nat.mul_le_mul_right (n * (n + 1)) hA
  omega

/-! ## Section 2: Discrete Cauchy–Schwarz Short-Run Density Inversion (`shape_ceiling.py`) -/

/-- Exact 2-piece algebraic Cauchy–Schwarz identity in pure `Nat` (`(a₁ - a₂)² + (a₂ - a₁)²` avoids
    signed subtraction): proves `(p₁ a₁ + p₂ a₂)(p₁ a₂ + p₂ a₁) - a₁ a₂ (p₁ + p₂)² = p₁ p₂ |a₁ - a₂|²`. -/
theorem twoPiece_cauchy_schwarz_exact_identity (p1 p2 a1 a2 : Nat) :
    (p1 * a1 + p2 * a2) * (p1 * a2 + p2 * a1) =
      a1 * a2 * ((p1 + p2) * (p1 + p2)) +
      p1 * p2 * ((a1 - a2) * (a1 - a2) + (a2 - a1) * (a2 - a1)) := by
  rcases Nat.le_or_ge a1 a2 with hle | hge
  · have h0 : a1 - a2 = 0 := by omega
    rw [h0]
    have hd : a2 = a1 + (a2 - a1) := by omega
    generalize a2 - a1 = d at hd
    subst hd
    have expand_lhs :
        (p1 * a1 + p2 * (a1 + d)) * (p1 * (a1 + d) + p2 * a1) =
        a1 * (a1 + d) * ((p1 + p2) * (p1 + p2)) + p1 * p2 * (0 * 0 + d * d) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.zero_mul, Nat.zero_add]
      ac_rfl
    exact expand_lhs
  · have h0 : a2 - a1 = 0 := by omega
    rw [h0]
    have hd : a1 = a2 + (a1 - a2) := by omega
    generalize a1 - a2 = d at hd
    subst hd
    have expand_lhs :
        (p1 * (a2 + d) + p2 * a2) * (p1 * a2 + p2 * (a2 + d)) =
        (a2 + d) * a2 * ((p1 + p2) * (p1 + p2)) + p1 * p2 * (d * d + 0 * 0) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.zero_mul, Nat.add_zero]
      ac_rfl
    exact expand_lhs

/-- **`ALL`, `THEORY`**: Strict 2-piece short-run density overflow iff non-flat (`a₁ ≠ a₂`).
    Whenever `p₁, p₂ > 0`, a 2-piece macroscopic step shape has short-run density strictly above
    the flat baseline `2` (`(p₁ a₁ + p₂ a₂)(p₁ a₂ + p₂ a₁) > a₁ a₂ (p₁ + p₂)²`) **iff `a₁ ≠ a₂`**. -/
theorem twoPiece_strict_overflow_iff_nonflat (p1 p2 a1 a2 : Nat)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    a1 * a2 * ((p1 + p2) * (p1 + p2)) < (p1 * a1 + p2 * a2) * (p1 * a2 + p2 * a1) ↔
      a1 ≠ a2 := by
  rw [twoPiece_cauchy_schwarz_exact_identity]
  have hp12 : 0 < p1 * p2 := Nat.mul_pos hp1 hp2
  constructor
  · intro hlt heq
    subst heq
    simp [Nat.sub_self] at hlt
  · intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 0 < a2 - a1 := by omega
      have hsq : 0 < (a1 - a2) * (a1 - a2) + (a2 - a1) * (a2 - a1) := by
        have := Nat.mul_pos hd hd; omega
      have hprod : 0 < p1 * p2 * ((a1 - a2) * (a1 - a2) + (a2 - a1) * (a2 - a1)) :=
        Nat.mul_pos hp12 hsq
      omega
    · have hd : 0 < a1 - a2 := by omega
      have hsq : 0 < (a1 - a2) * (a1 - a2) + (a2 - a1) * (a2 - a1) := by
        have := Nat.mul_pos hd hd; omega
      have hprod : 0 < p1 * p2 * ((a1 - a2) * (a1 - a2) + (a2 - a1) * (a2 - a1)) :=
        Nat.mul_pos hp12 hsq
      omega

/-- Total width `∑ p_i` of a stepped macroscopic shape `[(p_1, a_1), …]`. -/
def shapeWidth : List (Nat × Nat) → Nat
  | [] => 0
  | pa :: rest => pa.1 + shapeWidth rest

/-- Total first moment `∑ p_i · a_i` of a stepped macroscopic shape. -/
def shapeMass : List (Nat × Nat) → Nat
  | [] => 0
  | pa :: rest => pa.1 * pa.2 + shapeMass rest

/-- Common denominator `∏ a_i` of the reciprocal weights `1 / a_i`. -/
def shapeProdA : List (Nat × Nat) → Nat
  | [] => 1
  | pa :: rest => pa.2 * shapeProdA rest

/-- Cleared-denominator short-run density numerator `(∏ a_j) · ∑ (p_i / a_i)`. -/
def shapeRho0Num : List (Nat × Nat) → Nat
  | [] => 0
  | pa :: rest => pa.1 * shapeProdA rest + pa.2 * shapeRho0Num rest

/-- **`ALL`, `THEORY`**: Universal `K`-piece discrete Cauchy–Schwarz short-run density bound.
    For EVERY list of stepped shape pieces `[(p_i, a_i)]`,
    `shapeProdA pieces * (shapeWidth pieces)² ≤ shapeMass pieces * shapeRho0Num pieces`
    (meaning `ρ_f(0^+) = ∑ (p_i / a_i) / (∑ p_i) ≥ (∑ p_i) / (∑ p_i a_i) = 1 / μ = 2`). -/
theorem stepShape_cauchy_schwarz_general :
    ∀ (pieces : List (Nat × Nat)),
      shapeProdA pieces * (shapeWidth pieces * shapeWidth pieces) ≤
        shapeMass pieces * shapeRho0Num pieces
  | [] => by simp [shapeProdA, shapeWidth, shapeMass, shapeRho0Num]
  | (p, a) :: rest => by
    have ih := stepShape_cauchy_schwarz_general rest
    simp only [shapeProdA, shapeWidth, shapeMass, shapeRho0Num]
    generalize shapeWidth rest = W at ih ⊢
    generalize shapeMass rest = M at ih ⊢
    generalize shapeProdA rest = D at ih ⊢
    generalize shapeRho0Num rest = R at ih ⊢
    have h_amgm_sq :
        (2 * W * a * D) * (2 * W * a * D) ≤ (a * a * R + M * D) * (a * a * R + M * D) := by
      have h4 : 4 * (a * a * D * (D * (W * W))) ≤ 4 * (a * a * D * (M * R)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (a * a * D) ih)
      have hlhs : (2 * W * a * D) * (2 * W * a * D) = 4 * (a * a * D * (D * (W * W))) := by
        have e4 : 2 * 2 = 4 := rfl
        calc (2 * W * a * D) * (2 * W * a * D)
            = (2 * 2) * (a * a * D * (D * (W * W))) := by ac_rfl
          _ = 4 * (a * a * D * (D * (W * W))) := by rw [e4]
      have hrhs : 4 * (a * a * D * (M * R)) ≤ (a * a * R + M * D) * (a * a * R + M * D) := by
        have hdiff := twoPiece_cauchy_schwarz_exact_identity 1 1 (a * a * R) (M * D)
        simp only [Nat.one_mul] at hdiff
        have hcomm : (a * a * R + M * D) * (M * D + a * a * R) =
            (a * a * R + M * D) * (a * a * R + M * D) := by rw [Nat.add_comm (M * D)]
        rw [hcomm] at hdiff
        have hxy : (a * a * R) * (M * D) * ((1 + 1) * (1 + 1)) = 4 * (a * a * D * (M * R)) := by
          have e11 : (1 + 1) * (1 + 1) = 4 := rfl
          rw [e11]
          ac_rfl
        rw [hxy] at hdiff
        omega
      exact Nat.le_trans (by rw [hlhs]; exact h4) hrhs
    have h_amgm : 2 * W * a * D ≤ a * a * R + M * D := by
      by_cases hle : 2 * W * a * D ≤ a * a * R + M * D
      · exact hle
      · have hgt : a * a * R + M * D < 2 * W * a * D := by omega
        have hsq_lt : (a * a * R + M * D) * (a * a * R + M * D) <
            (2 * W * a * D) * (2 * W * a * D) :=
          Nat.mul_lt_mul_of_le_of_lt (by omega) hgt (by omega)
        omega
    have h_mid : p * (2 * W * a * D) ≤ p * (a * a * R + M * D) :=
      Nat.mul_le_mul_left p h_amgm
    have h_tail : a * (D * (W * W)) ≤ a * (M * R) :=
      Nat.mul_le_mul_left a ih
    have hexp1 : a * D * ((p + W) * (p + W)) =
        p * p * a * D + p * (2 * W * a * D) + a * (D * (W * W)) := by
      have e2 : 2 * W = W + W := Nat.two_mul W
      rw [e2]
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    have hexp2 : (p * a + M) * (p * D + a * R) =
        p * p * a * D + p * (a * a * R + M * D) + a * (M * R) := by
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    rw [hexp1, hexp2]
    omega

/-! ## Section 3: Full Two-Branch `(L, R)` Self-Similar Pairing Tree & Affine Renormalization -/

/-- **Left pairing (`METH-73`):** `leftPairSeq π j = π(2j) + π(2j + 1)`. -/
def leftPairSeq (π : Nat → Nat) (j : Nat) : Nat :=
  π (2 * j) + π (2 * j + 1)

/-- **Right pairing (`METH-73`):** `rightPairSeq π j = π(2j + 1) + π(2j + 2)`. -/
def rightPairSeq (π : Nat → Nat) (j : Nat) : Nat :=
  π (2 * j + 1) + π (2 * j + 2)

/-- Iterated `r`-level left pairing (`2^r`-block sums). -/
def iterLeftPairSeq : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, π => π
  | r + 1, π => leftPairSeq (iterLeftPairSeq r π)

/-- Iterated `r`-level right pairing (`METH-73` / `METH-98` decomposition level `r`). -/
def iterRightPairSeq : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, π => π
  | r + 1, π => rightPairSeq (iterRightPairSeq r π)

theorem leftPairSeq_rangeSum (π : Nat → Nat) (u : Nat) :
    ∀ (k : Nat), rangeSum (leftPairSeq π) u k = rangeSum π (2 * u) (2 * k)
  | 0 => by simp [rangeSum]
  | k + 1 => by
    have ih := leftPairSeq_rangeSum π u k
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [rangeSum, ih, h2, rangeSum_add π (2 * u) (2 * k) 2]
    simp only [rangeSum, leftPairSeq]
    have e1 : 2 * u + 2 * k + 0 = 2 * (u + k) := by omega
    have e2 : 2 * u + 2 * k + 1 = 2 * (u + k) + 1 := by omega
    rw [e1, e2]
    omega

theorem rightPairSeq_rangeSum (π : Nat → Nat) (u : Nat) :
    ∀ (k : Nat), rangeSum (rightPairSeq π) u k = rangeSum π (2 * u + 1) (2 * k)
  | 0 => by simp [rangeSum]
  | k + 1 => by
    have ih := rightPairSeq_rangeSum π u k
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [rangeSum, ih, h2, rangeSum_add π (2 * u + 1) (2 * k) 2]
    simp only [rangeSum, rightPairSeq]
    have e1 : 2 * u + 1 + 2 * k + 0 = 2 * (u + k) + 1 := by omega
    have e2 : 2 * u + 1 + 2 * k + 1 = 2 * (u + k) + 2 := by omega
    rw [e1, e2]
    omega

/-- **`ALL-AFFINE`**: Exact `(A, B) ↦ (A, 2B)` affine renormalization on the left pairing branch:
    every even-even run `[2u .. 2u + 2k - 1]` of `π` in reading `A · v + B` equals the run
    `[u .. u + k - 1]` of `leftPairSeq π` in reading `A · v + 2B`. -/
theorem leftPairSeq_affine_renorm (A B : Nat) (π : Nat → Nat) (u k : Nat) (hk : 1 ≤ k) :
    segSum (affineSeq A B π) (2 * u) (2 * u + 2 * k - 1) =
      segSum (affineSeq A (2 * B) (leftPairSeq π)) u (u + k - 1) := by
  unfold segSum
  have e1 : 2 * u + 2 * k - 1 + 1 - 2 * u = 2 * k := by omega
  have e2 : u + k - 1 + 1 - u = k := by omega
  rw [e1, e2, affine_rangeSum, affine_rangeSum, leftPairSeq_rangeSum]
  have eB : B * (2 * k) = 2 * B * k := by ac_rfl
  rw [eB]

/-- **`ALL-AFFINE`**: Exact `(A, B) ↦ (A, 2B)` affine renormalization on the right pairing branch:
    every odd-odd run `[2u + 1 .. 2u + 2k]` of `π` in reading `A · v + B` equals the run
    `[u .. u + k - 1]` of `rightPairSeq π` in reading `A · v + 2B`. -/
theorem rightPairSeq_affine_renorm (A B : Nat) (π : Nat → Nat) (u k : Nat) (hk : 1 ≤ k) :
    segSum (affineSeq A B π) (2 * u + 1) (2 * u + 2 * k) =
      segSum (affineSeq A (2 * B) (rightPairSeq π)) u (u + k - 1) := by
  unfold segSum
  have e1 : 2 * u + 2 * k + 1 - (2 * u + 1) = 2 * k := by omega
  have e2 : u + k - 1 + 1 - u = k := by omega
  rw [e1, e2, affine_rangeSum, affine_rangeSum, rightPairSeq_rangeSum]
  have eB : B * (2 * k) = 2 * B * k := by ac_rfl
  rw [eB]

theorem iterLeftPairSeq_rangeSum :
    ∀ (r : Nat) (π : Nat → Nat) (u k : Nat),
      rangeSum (iterLeftPairSeq r π) u k = rangeSum π (2 ^ r * u) (2 ^ r * k)
  | 0, π, u, k => by simp [iterLeftPairSeq]
  | r + 1, π, u, k => by
    simp only [iterLeftPairSeq]
    rw [leftPairSeq_rangeSum, iterLeftPairSeq_rangeSum r π (2 * u) (2 * k)]
    have eu : 2 ^ r * (2 * u) = 2 ^ (r + 1) * u := by
      rw [Nat.pow_succ]; ac_rfl
    have ek : 2 ^ r * (2 * k) = 2 ^ (r + 1) * k := by
      rw [Nat.pow_succ]; ac_rfl
    rw [eu, ek]

/-- **`ALL-AFFINE`**: Iterated `r`-level dyadic renormalization `(A, B) ↦ (A, 2^r · B)`. -/
theorem iterLeftPairSeq_affine_renorm (r A B : Nat) (π : Nat → Nat) (u k : Nat) (hk : 1 ≤ k) :
    segSum (affineSeq A B π) (2 ^ r * u) (2 ^ r * u + 2 ^ r * k - 1) =
      segSum (affineSeq A (2 ^ r * B) (iterLeftPairSeq r π)) u (u + k - 1) := by
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hpk : 1 ≤ 2 ^ r * k := Nat.mul_le_mul hpow hk
  unfold segSum
  have e1 : 2 ^ r * u + 2 ^ r * k - 1 + 1 - 2 ^ r * u = 2 ^ r * k := by omega
  have e2 : u + k - 1 + 1 - u = k := by omega
  rw [e1, e2, affine_rangeSum, affine_rangeSum, iterLeftPairSeq_rangeSum]
  have eB : B * (2 ^ r * k) = 2 ^ r * B * k := by ac_rfl
  rw [eB]

/-! ### `METH-98` Lane-Step Halving Operator (`523` vs. `4717` / `best1`) -/

/-- Left lane-step halving map on a periodic block of `N` lanes: `j ↦ c(2j) + c(2j + 1)`. -/
def leftStepMap (N : Nat) (c : Nat → Int) (j : Nat) : Int :=
  c ((2 * j) % N) + c ((2 * j + 1) % N)

/-- Right lane-step halving map (`METH-98` `right_map`): `j ↦ c(2j + 1) + c(2j + 2)` mod `N`. -/
def rightStepMap (N : Nat) (c : Nat → Int) (j : Nat) : Int :=
  c ((2 * j + 1) % N) + c ((2 * j + 2) % N)

/-- `523`'s 2-lane alternating step block `(+δ, -δ)`. -/
def step523 (δ : Int) (i : Nat) : Int :=
  if i % 2 = 0 then δ else -δ

/-- `4717` / `best1`'s 4-lane palindromic step block `(-δ, +δ, +δ, -δ)`. -/
def step4717 (δ : Int) (i : Nat) : Int :=
  if i % 4 = 0 ∨ i % 4 = 3 then -δ else δ

/-- **`DESIGN`**: `523`'s odd step block `(+δ, -δ)` collapses identically to `0` (`constant`) on
    BOTH the left pairing and the right pairing at Level 1. -/
theorem step523_collapses_L_and_R_level1 (δ : Int) (j : Nat) :
    leftStepMap 2 (step523 δ) j = 0 ∧ rightStepMap 2 (step523 δ) j = 0 := by
  unfold leftStepMap rightStepMap step523
  have h0 : (2 * j) % 2 = 0 := by omega
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 2) % 2 = 0 := by omega
  rw [h0, h1, h2]
  simp
  omega

/-- **`DESIGN`**: `4717` / `best1`'s 4-lane step block `(-δ, +δ, +δ, -δ)` cancels identically to `0`
    on the left pairing (`L = flat/const`, tiling the `#34` even grid), doubles to `(+2δ, -2δ)`
    (`R = self` at Level 1), and collapses to `0` at Level 2. -/
theorem step4717_cancels_L_doubles_R_then_zero (δ : Int) :
    (∀ j < 2, leftStepMap 4 (step4717 δ) j = 0) ∧
    rightStepMap 4 (step4717 δ) 0 = 2 * δ ∧
    rightStepMap 4 (step4717 δ) 1 = -(2 * δ) ∧
    (∀ j < 1, rightStepMap 2 (rightStepMap 4 (step4717 δ)) j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [leftStepMap, step4717] <;> omega
  · simp [rightStepMap, step4717]; omega
  · simp [rightStepMap, step4717]; omega
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [rightStepMap, step4717]; omega

/-! ### Delay-`d` Necklace Two-Branch `(L, R)` Laws & Multi-Scale Collapse to `constant` -/

/-- **`AFFINE-DESIGN`**: Left pairing of `cyclicDelayChainPerm m idx d`:
    `leftPairSeq(t) + idx((t - d) mod m) = (2m + 1) + idx(t)` for every `t < m`. -/
theorem cyclicDelayChain_leftPair_eq (m d : Nat) (idx : Nat → Nat)
    (hp : IsPerm m idx) (t : Nat) (ht : t < m) :
    leftPairSeq (cyclicDelayChainPerm m idx d) t + idx ((t + m - d) % m) =
      (2 * m + 1) + idx t := by
  unfold leftPairSeq
  rw [cyclicDelayChainPerm_even m d idx t ht, cyclicDelayChainPerm_odd m d idx t ht]
  have hm : 0 < m := by omega
  have hb := hp.1 ((t + m - d) % m) (Nat.mod_lt _ hm)
  omega

/-- **`AFFINE-DESIGN`**: At `d = 0` (`Welch` antipodal pairs), the left pairing collapses
    identically to the constant `2m + 1` at Level 1 (`(constant, self)` signature). -/
theorem cyclicDelayChain_leftPair_d0_const (m : Nat) (idx : Nat → Nat)
    (hp : IsPerm m idx) (t : Nat) (ht : t < m) :
    leftPairSeq (cyclicDelayChainPerm m idx 0) t = 2 * m + 1 := by
  have h := cyclicDelayChain_leftPair_eq m 0 idx hp t ht
  have hmod : (t + m - 0) % m = t := by
    have : t + m - 0 = t + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [hmod] at h
  omega

/-- **`AFFINE-DESIGN`**: Right pairing of `cyclicDelayChainPerm m idx d`:
    `rightPairSeq(t) + idx((t - d) mod m) = (2m + 1) + idx(t + 1)` for `t + 1 < m`. -/
theorem cyclicDelayChain_rightPair_eq (m d : Nat) (idx : Nat → Nat)
    (hp : IsPerm m idx) (t : Nat) (ht : t + 1 < m) :
    rightPairSeq (cyclicDelayChainPerm m idx d) t + idx ((t + m - d) % m) =
      (2 * m + 1) + idx (t + 1) := by
  unfold rightPairSeq
  have ht0 : t < m := by omega
  have hev : 2 * t + 2 = 2 * (t + 1) := by omega
  rw [cyclicDelayChainPerm_odd m d idx t ht0, hev, cyclicDelayChainPerm_even m d idx (t + 1) ht]
  have hm : 0 < m := by omega
  have hb := hp.1 ((t + m - d) % m) (Nat.mod_lt _ hm)
  omega

/-- **`AFFINE-DESIGN`**: Multi-scale `self^r → constant` envelope of `cyclicDelayChainPerm m idx d`.
    At EVERY dyadic pairing level `r ≥ 1` (`2^{r-1}` antipodal pairs per block, block size `2^r`),
    every aligned block sum `(iterLeftPairSeq r π) j` (`2^{r-1} · (j + 1) ≤ m`, `d < m`) satisfies:
    `2^{r-1} · (2m + 1) - d · m ≤ (iterLeftPairSeq r π) j ≤ 2^{r-1} · (2m + 1) + d · m`.
    Thus the block fluctuation stays bounded by `± d · m` across ALL levels `r`: macroscopically
    `self` at micro-scales `2^r ≲ 2d`, and collapsing to `constant` with relative spread
    `≤ d / 2^r → 0` at coarse scales `2^r ≫ 2d`. -/
theorem cyclicDelayChain_iterLeftPair_window_band (r m d : Nat) (idx : Nat → Nat)
    (hp : IsPerm m idx) (hd : d < m) (hr : 1 ≤ r) (j : Nat)
    (hj : 2 ^ (r - 1) * (j + 1) ≤ m) :
    2 ^ (r - 1) * (2 * m + 1) ≤
        iterLeftPairSeq r (cyclicDelayChainPerm m idx d) j + d * m ∧
      iterLeftPairSeq r (cyclicDelayChainPerm m idx d) j ≤
        2 ^ (r - 1) * (2 * m + 1) + d * m := by
  let k := 2 ^ (r - 1)
  have hr_eq : 2 ^ r = 2 * k := by
    have : r = (r - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; dsimp [k]; omega
  have hval : iterLeftPairSeq r (cyclicDelayChainPerm m idx d) j =
      rangeSum (cyclicDelayChainPerm m idx d) (2 * (k * j)) (2 * k) := by
    have h1 : rangeSum (iterLeftPairSeq r (cyclicDelayChainPerm m idx d)) j 1 =
        iterLeftPairSeq r (cyclicDelayChainPerm m idx d) j := by
      simp [rangeSum]
    rw [← h1, iterLeftPairSeq_rangeSum, hr_eq]
    have e1 : 2 * k * j = 2 * (k * j) := by ac_rfl
    have e2 : 2 * k * 1 = 2 * k := Nat.mul_one (2 * k)
    rw [e1, e2]
  have ha_le : k * j ≤ m := by
    have : k * j ≤ k * (j + 1) := Nat.mul_le_mul_left k (by omega)
    exact Nat.le_trans this hj
  have hab_le : k * j + k ≤ m := by
    have : k * (j + 1) = k * j + k := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hp_a := cyclicDelayChain_prefix_even m d hd idx hp.1 (k * j) ha_le
  have hp_ab := cyclicDelayChain_prefix_even m d hd idx hp.1 (k * j + k) hab_le
  have hsplit := rangeSum_add (cyclicDelayChainPerm m idx d) 0 (2 * (k * j)) (2 * k)
  have e_ab : 0 + 2 * (k * j) = 2 * (k * j) := Nat.zero_add _
  have e_sum : 2 * (k * j) + 2 * k = 2 * (k * j + k) := by omega
  rw [e_sum, e_ab] at hsplit
  have hd_le : d ≤ m := Nat.le_of_lt hd
  have hw_a := cycWindow_sum_bounds m idx hp (k * j + m - d) d hd_le
  have hw_ab := cycWindow_sum_bounds m idx hp (k * j + k + m - d) d hd_le
  have hw_a_ub : cyclicWindow m idx d (k * j) ≤ d * m := by
    unfold cyclicWindow
    have h2 := hw_a.2
    rw [Nat.mul_assoc 2 d m] at h2
    have hdd : d ≤ d * d := by
      cases d with
      | zero => simp
      | succ d' =>
        have : 1 ≤ d' + 1 := by omega
        exact Nat.le_mul_of_pos_right (d' + 1) this
    omega
  have hw_ab_ub : cyclicWindow m idx d (k * j + k) ≤ d * m := by
    unfold cyclicWindow
    have h2 := hw_ab.2
    rw [Nat.mul_assoc 2 d m] at h2
    have hdd : d ≤ d * d := by
      cases d with
      | zero => simp
      | succ d' =>
        have : 1 ≤ d' + 1 := by omega
        exact Nat.le_mul_of_pos_right (d' + 1) this
    omega
  have hmul_k : (k * j + k) * (2 * m + 1) = (k * j) * (2 * m + 1) + k * (2 * m + 1) :=
    Nat.add_mul (k * j) k (2 * m + 1)
  rw [hval]
  dsimp only [k] at hsplit hp_a hp_ab hmul_k hw_a_ub hw_ab_ub ⊢
  omega

end E34SelfSimilarShapes

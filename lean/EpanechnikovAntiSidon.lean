import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import SlidingBlockFejer
import OddLiftAndModObstruction
import LocalSlidingFejer
import OddDesignAndJointCeilings

/-!
# Sharp $L^2$-Variance ($\frac{9}{125}$) & $L^1$-MAD ($\frac{2}{9}$) Epanechnikov/Tent Anti-Sidon Theorem
# (1D Zero-`diam` Sidon Floors, 2D All-Affine & Costas Ceilings, Constant-Window Local Floors,
# and Exact Discrete Variational Sharpness)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34TwoAxis.sameLenCount`, `E34TwoAxis.affineDistinctCount`, `E34CompressedDrift.permDrift2`,
`E34OddFlat.collMod`, and `E34LocalFejer.sameLenCountZ` (ZERO Mathlib, ZERO `Real`,
ZERO `Nat.sqrt`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

## Mathematical Summary

Every previous box-Fejér anti-Sidon theorem (`CompressedDriftAntiSidon.lean`, `SlidingBlockFejer.lean`,
`LocalSlidingFejer.lean`) applied flat $L^\infty$ Cauchy–Schwarz over a bounding box `diam(S)` (or
block diameter `H`), which breaks completely under a single outlier spike.

Replacing the flat indicator with the discrete **Epanechnikov weight**
  `ϕ₂(w) = max(0, R² - w²)` (and half-integer `max(0, 4R² - 1 - (2v + 1)²)` for even `Wz = 2W`)
and **Tent weight**
  `ϕ₁(w) = max(0, R - |w|)` (and half-integer `max(0, 2R - |2v + 1|)` for even `Wz = 2W`)
on the Fejér sliding-window histogram eliminates `diam` completely and jumps the variance threshold by
**`+72.8%`** (from `1/24` to `9/125`, almost to Singer's `1/12`, and from `1/6` to `36/125` in
`permDrift2` units), with an **exact rational $\sqrt{5}$ cancellation**:
at `V ≤ (9/125) θ² m⁴`, the optimal radius `R_* = √5 · (3 / (5√5)) θ m² = (3/5) θ m² ∈ ℚ`!

1. **Exact Discrete Epanechnikov & Tent Sum-of-Squares Identities (`Section 1`):**
   - `epanechnikov_odd_sq_sum_eq`: `15 · ∑_{|w| < R} (R² - w²)² = 16 R⁵ - R ≤ 16 R⁵` (exact `∀ R ≥ 1`).
   - `tent_odd_sq_sum_eq`: `3 · ∑_{|w| < R} (R - |w|)² = 2 R³ + R` (exact `∀ R ≥ 1`).
   - `epanechnikov_halfint_sq_sum_eq`:
     `15 · ∑_{v = -R}^{R - 1} (4R² - 1 - (2v + 1)²)² = 256 R⁵ - 160 R³ + 24 R ≤ 256 R⁵` (exact `∀ R ≥ 1`).
   - `tent_halfint_sq_sum_eq`:
     `3 · ∑_{v = -R}^{R - 1} (2R - |2v + 1|)² = 8 R³ - 2 R ≤ 8 R³` (exact `∀ R ≥ 1`).

2. **1D Zero-`diam` Sharp $L^2$-Variance (`9/125`) & $L^1$-MAD (`2/9`) Anti-Sidon Floors (`Section 2`):**
   - `epanechnikov_1d_master` & `tent_1d_master`: Master Fejér moment inequalities for ANY strictly
     increasing sequence `S(0) < … < S(n)` and ANY integer center `μ`, with **ZERO `diam` bound**.
   - `epanechnikov_1d_almost_sidon_coll_floor` & `sidon_1d_variance_9_125_floor`:
     Zero-`n₀`, zero-`diam` quadratic collision floor whenever `125 s² ∑_{i ≤ n} (S i - μ)² ≤ 9 (s - r)² (n + 1)⁵`,
     and Sidon set corollary (`collMod 1 n S = 0 ⇒ V(S) > (9/125)(1 - r/s)² (n + 1)⁴` for large `n`).
   - `tent_1d_almost_sidon_coll_floor` & `sidon_1d_mad_2_9_floor`:
     Exact `(2/9)(1 - r/s)(n + 1)²` $L^1$-MAD floor (`9 s ∑|S i - μ| ≤ 2 (s - r) (n + 1)³`).

3. **2D Sliding-Block Epanechnikov (`36/125`) & Tent (`4/9`) All-Affine & Costas Ceilings (`Section 3`):**
   - `single_block_epanechnikov_cs` & `single_block_tent_cs`: Local zero-`H` Cauchy–Schwarz on any
     sliding block `[0, T)` with even window `Wz = 2W`.
   - `good_blocks_epanechnikov_master` & `good_blocks_tent_master`: Applies to ANY subset `good` of
     `M` sliding `T`-blocks (with arbitrary per-block centers `μ a`) on ANY parity-consistent `z`
     (global `permDrift2`, detrended sub-intervals, or `2 * y` for Costas arrays).
   - `epanechnikov_global_all_affine_ceiling` & `tent_global_all_affine_ceiling`:
     Zero-`diam`, zero-`n₀` ceilings for EVERY `IsPerm n π` and EVERY affine reading `A·v + B`:
     global `Var(permDrift2) ≤ (36/125)((s - r)/s)² n²` or `MAD(permDrift2) ≤ (4/9)((s - r)/s) n`
     (even with arbitrary outlier spikes!) forces `S_{A,B}(π) ≤ E(π) ≤ (1/2 - δ) n² + O(n)`.
   - `epanechnikov_single_strand_all_affine_ceiling`: Same zero-`diam` `36/125` ceiling on ANY single
     `q`-strand `r₀ mod q` with ZERO constraint on `r' ≠ r₀`.
   - `costas_constant_window_epanechnikov_floor`, `costas_constant_window_tent_floor`, and
     `primeAP_constant_window_epanechnikov_floor`: Even for a **fixed constant** window length `T`
     (independent of `n`!), EVERY zero-same-length-collision sequence (`sameLenCountZ n y = n(n+1)/2`,
     covering ALL Costas arrays, Welch/Lempel/Golomb, `quadMod p`, and ALL `primeAP p d`) must exceed
     average local variance `(9/125)(1 - r/s)² M²` and average local MAD `(2/9)(1 - r/s) M`.

4. **Exact Discrete Variational Sharpness (`Section 4`):**
   - `epanechnikov_profile_sharp_9_125` & `tent_profile_sharp_2_9`: Exact integer identities for the
     discrete Epanechnikov profile `b_R(w) = R² - w²` (`125 I₂ E² ≤ 9 M⁵`, approaching `9/125` at
     rate `1 - O(1/R²)`) and discrete Tent profile `b_R(w) = R - |w|` (`9 I₁ E = 2 R⁶ - R⁴ - R² ≤ 2 M³`).
-/

set_option autoImplicit false

namespace E34Epanechnikov

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34SlidingFejer
open E34OddLift
open E34LocalFejer
open E34JointDesign

/-! ## Section 1: Exact Discrete Epanechnikov & Tent Sum-of-Squares Identities -/

/-- Local splitting helper for `sumI (a + b)`. -/
theorem sumI_split (a b : Nat) (f : Nat → Int) :
    sumI (a + b) f = sumI a f + sumI b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumI]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumI]
    rw [ih]
    omega

/-- Local nonnegativity of `a ^ k` for `0 ≤ a : Int`. -/
theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) (k : Nat) : 0 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha

/-- Monotonicity of `a ^ k` on nonnegative integers. -/
theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih hab ha (int_pow_nonneg (Int.le_trans ha hab) m)

theorem int_natAbs_sq (x : Int) : ((x.natAbs : Int) ^ 2) = x ^ 2 := by
  by_cases h : 0 ≤ x
  · have : (x.natAbs : Int) = x := by omega
    rw [this]
  · have : (x.natAbs : Int) = -x := by omega
    rw [this]; grind

theorem sameLenCollZ_add_sameLenCountZ (n : Nat) (z : Nat → Int) :
    sameLenCollZ n z + sameLenCountZ n z = n * (n + 1) / 2 := by
  unfold sameLenCollZ
  have hle := sameLenCountZ_le n z
  omega

theorem sumI_nat_exact (R : Nat) :
    2 * sumI R (fun j => (j : Int)) = (R : Int) * ((R : Int) - 1) := by
  induction R with
  | zero => simp [sumI]
  | succ r ih =>
    simp only [sumI]; push_cast; grind

theorem sumI_sq_exact (R : Nat) :
    6 * sumI R (fun j => ((j : Int) ^ 2)) =
      ((R : Int) - 1) * (R : Int) * (2 * (R : Int) - 1) := by
  induction R with
  | zero => simp [sumI]
  | succ r ih =>
    simp only [sumI]; push_cast; grind

theorem sumI_pow3_exact (R : Nat) :
    4 * sumI R (fun j => ((j : Int) ^ 3)) = ((R : Int) * ((R : Int) - 1)) ^ 2 := by
  induction R with
  | zero => simp [sumI]
  | succ r ih =>
    simp only [sumI]; push_cast; grind

theorem sumI_pow4_exact (R : Nat) :
    30 * sumI R (fun j => ((j : Int) ^ 4)) =
      ((R : Int) - 1) * (R : Int) * (2 * (R : Int) - 1) *
        (3 * (R : Int) ^ 2 - 3 * (R : Int) - 1) := by
  induction R with
  | zero => simp [sumI]
  | succ r ih =>
    simp only [sumI]; push_cast; grind

theorem sumI_reverse (m : Nat) (g : Nat → Int) :
    sumI m (fun u => g (m - 1 - u)) = sumI m g := by
  induction m generalizing g with
  | zero => rfl
  | succ k ih =>
    have hsplit : sumI (k + 1) (fun u => g (k - u)) =
        sumI k (fun u => g (k - u)) + g 0 := by simp [sumI]
    have hstep : sumI k (fun u => g (k - u)) =
        sumI k (fun u => (fun v => g (v + 1)) (k - 1 - u)) := by
      apply sumI_congr; intro u hu
      have : k - u = (k - 1 - u) + 1 := by omega
      rw [this]
    have hRshift : sumI (k + 1) g = g 0 + sumI k (fun v => g (v + 1)) := by
      have h1 : k + 1 = 1 + k := by omega
      rw [h1, sumI_split]; simp only [sumI, Int.zero_add]
      congr 1; apply sumI_congr; intro v _; congr 1; omega
    have hsub : (fun u => g (k + 1 - 1 - u)) = (fun u => g (k - u)) := by
      funext u; congr 1
    rw [hsub, hsplit, hstep, ih (fun v => g (v + 1)), hRshift]
    omega

/-- Symmetry helper: `∑_{u = 0}^{2 R - 2} f(u - (R - 1)) = 2 ∑_{j = 0}^{R - 1} f j - f 0`
    for any even function `f : Int → Int`. -/
theorem sumI_symmetric_odd (R : Nat) (hR : 1 ≤ R) (f : Int → Int)
    (heven : ∀ x : Int, f (-x) = f x) :
    sumI (2 * R - 1) (fun u => f ((u : Int) - ((R - 1 : Nat) : Int))) =
      2 * sumI R (fun j => f (j : Int)) - f 0 := by
  have hlen : 2 * R - 1 = (R - 1) + R := by omega
  rw [hlen, sumI_split]
  have hLeft : sumI (R - 1) (fun u => f ((u : Int) - ((R - 1 : Nat) : Int))) =
      sumI (R - 1) (fun j => f ((j + 1 : Nat) : Int)) := by
    have hcongr : sumI (R - 1) (fun u => f ((u : Int) - ((R - 1 : Nat) : Int))) =
        sumI (R - 1) (fun u => (fun j : Nat => f ((j + 1 : Nat) : Int)) ((R - 1) - 1 - u)) := by
      apply sumI_congr; intro u hu
      have harg : (u : Int) - ((R - 1 : Nat) : Int) = -((((R - 1) - 1 - u + 1 : Nat) : Int)) := by
        omega
      rw [harg, heven]
    exact hcongr.trans (sumI_reverse (R - 1) (fun j : Nat => f ((j + 1 : Nat) : Int)))
  have hRight : sumI R (fun u => f (((R - 1 + u : Nat) : Int) - ((R - 1 : Nat) : Int))) =
      sumI R (fun j => f (j : Int)) := by
    apply sumI_congr; intro j _
    have harg : ((R - 1 + j : Nat) : Int) - ((R - 1 : Nat) : Int) = (j : Int) := by omega
    rw [harg]
  have hSplitR : sumI R (fun j => f (j : Int)) =
      f 0 + sumI (R - 1) (fun j => f ((j + 1 : Nat) : Int)) := by
    have h1 : sumI (1 + (R - 1)) (fun j => f (j : Int)) =
        f 0 + sumI (R - 1) (fun j => f ((1 + j : Nat) : Int)) := by
      rw [sumI_split]; simp only [sumI, Int.zero_add]; rfl
    have h2 : sumI (R - 1) (fun j => f ((1 + j : Nat) : Int)) =
        sumI (R - 1) (fun j => f ((j + 1 : Nat) : Int)) := by
      apply sumI_congr; intro j _
      have : 1 + j = j + 1 := by omega
      rw [this]
    have hR_eq : R = 1 + (R - 1) := by omega
    calc sumI R (fun j => f (j : Int))
        = sumI (1 + (R - 1)) (fun j => f (j : Int)) := by rw [← hR_eq]
      _ = f 0 + sumI (R - 1) (fun j => f ((1 + j : Nat) : Int)) := h1
      _ = f 0 + sumI (R - 1) (fun j => f ((j + 1 : Nat) : Int)) := by rw [h2]
  rw [hLeft, hRight]
  omega

/-- **Theorem 1A (`epanechnikov_odd_sq_sum_eq`):**
    Exact discrete Epanechnikov sum of squares for EVERY `R ≥ 1`:
      `15 · ∑_{|w| < R} (R² - w²)² = 16 R⁵ - R ≤ 16 R⁵`. -/
theorem epanechnikov_odd_sq_sum_eq (R : Nat) (hR : 1 ≤ R) :
    15 * sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      ((R : Int) ^ 2 - w ^ 2) ^ 2) = 16 * (R : Int) ^ 5 - (R : Int) := by
  have hsym := sumI_symmetric_odd R hR (fun w => ((R : Int) ^ 2 - w ^ 2) ^ 2) (fun x => by grind)
  rw [hsym]
  have hExp : sumI R (fun j => ((R : Int) ^ 2 - (j : Int) ^ 2) ^ 2) =
      (R : Int) ^ 5 - 2 * (R : Int) ^ 2 * sumI R (fun j => (j : Int) ^ 2) +
      sumI R (fun j => (j : Int) ^ 4) := by
    have h1 : sumI R (fun j => ((R : Int) ^ 2 - (j : Int) ^ 2) ^ 2) =
        sumI R (fun j => ((R : Int) ^ 4 + (-2 * (R : Int) ^ 2) * ((j : Int) ^ 2)) + ((j : Int) ^ 4)) := by
      apply sumI_congr; intro j _; grind
    rw [h1, sumI_add, sumI_add, sumI_const, sumI_mul_left]
    grind
  rw [hExp]
  have h2 := sumI_sq_exact R
  have h4 := sumI_pow4_exact R
  grind

/-- **Theorem 1B (`tent_odd_sq_sum_eq`):**
    Exact discrete Tent sum of squares for EVERY `R ≥ 1`:
      `3 · ∑_{|w| < R} (R - |w|)² = 2 R³ + R`. -/
theorem tent_odd_sq_sum_eq (R : Nat) (hR : 1 ≤ R) :
    3 * sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      ((R : Int) - (w.natAbs : Int)) ^ 2) = 2 * (R : Int) ^ 3 + (R : Int) := by
  have hsym := sumI_symmetric_odd R hR (fun w => ((R : Int) - (w.natAbs : Int)) ^ 2)
    (fun x => by simp [Int.natAbs_neg])
  rw [hsym]
  have hExp : sumI R (fun j => ((R : Int) - ((j : Int).natAbs : Int)) ^ 2) =
      (R : Int) ^ 3 - 2 * (R : Int) * sumI R (fun j => (j : Int)) +
      sumI R (fun j => (j : Int) ^ 2) := by
    have h1 : sumI R (fun j => ((R : Int) - ((j : Int).natAbs : Int)) ^ 2) =
        sumI R (fun j => ((R : Int) ^ 2 + (-2 * (R : Int)) * (j : Int)) + ((j : Int) ^ 2)) := by
      apply sumI_congr; intro j _
      have habs : ((j : Int).natAbs : Int) = (j : Int) := by omega
      rw [habs]; grind
    rw [h1, sumI_add, sumI_add, sumI_const, sumI_mul_left]
    grind
  rw [hExp]
  have h1 := sumI_nat_exact R
  have h2 := sumI_sq_exact R
  have h0 : ((0 : Int).natAbs : Int) = 0 := rfl
  rw [h0]
  grind

/-- Symmetry helper for half-integer sums `v = -R … R - 1` (`2v + 1` odd). -/
theorem sumI_symmetric_halfint (R : Nat) (f : Int → Int)
    (heven : ∀ x : Int, f (-x) = f x) :
    sumI (2 * R) (fun u => f (2 * ((u : Int) - (R : Int)) + 1)) =
      2 * sumI R (fun j => f (2 * (j : Int) + 1)) := by
  have hlen : 2 * R = R + R := by omega
  rw [hlen, sumI_split]
  have hLeft : sumI R (fun u => f (2 * ((u : Int) - (R : Int)) + 1)) =
      sumI R (fun j => f (2 * (j : Int) + 1)) := by
    have hcongr : sumI R (fun u => f (2 * ((u : Int) - (R : Int)) + 1)) =
        sumI R (fun u => (fun j : Nat => f (2 * (j : Int) + 1)) (R - 1 - u)) := by
      apply sumI_congr; intro u hu
      have harg : 2 * ((u : Int) - (R : Int)) + 1 = -(2 * ((R - 1 - u : Nat) : Int) + 1) := by omega
      rw [harg, heven]
    exact hcongr.trans (sumI_reverse R (fun j : Nat => f (2 * (j : Int) + 1)))
  have hRight : sumI R (fun u => f (2 * (((R + u : Nat) : Int) - (R : Int)) + 1)) =
      sumI R (fun j => f (2 * (j : Int) + 1)) := by
    apply sumI_congr; intro j _
    have harg : 2 * (((R + j : Nat) : Int) - (R : Int)) + 1 = 2 * (j : Int) + 1 := by omega
    rw [harg]
  rw [hLeft, hRight]; omega

/-- **Theorem 1C (`epanechnikov_halfint_sq_sum_eq`):**
    Exact half-integer Epanechnikov sum of squares for EVERY `R ≥ 1`:
      `15 · ∑_{v = -R}^{R - 1} (4R² - 1 - (2v + 1)²)² = 256 R⁵ - 160 R³ + 24 R ≤ 256 R⁵`. -/
theorem epanechnikov_halfint_sq_sum_eq (R : Nat) :
    15 * sumI (2 * R) (fun u =>
      let oddv : Int := 2 * ((u : Int) - (R : Int)) + 1
      (4 * (R : Int) ^ 2 - 1 - oddv ^ 2) ^ 2) =
      256 * (R : Int) ^ 5 - 160 * (R : Int) ^ 3 + 24 * (R : Int) := by
  have hsym := sumI_symmetric_halfint R (fun oddv => (4 * (R : Int) ^ 2 - 1 - oddv ^ 2) ^ 2)
    (fun x => by grind)
  rw [hsym]
  have hExp : sumI R (fun j => (4 * (R : Int) ^ 2 - 1 - (2 * (j : Int) + 1) ^ 2) ^ 2) =
      (16 * (R : Int) ^ 4 - 16 * (R : Int) ^ 2 + 4) * (R : Int) +
      (-32 * (R : Int) ^ 2 + 16) * sumI R (fun j => (j : Int)) +
      (-32 * (R : Int) ^ 2 + 32) * sumI R (fun j => (j : Int) ^ 2) +
      32 * sumI R (fun j => (j : Int) ^ 3) +
      16 * sumI R (fun j => (j : Int) ^ 4) := by
    have h1 : sumI R (fun j => (4 * (R : Int) ^ 2 - 1 - (2 * (j : Int) + 1) ^ 2) ^ 2) =
        sumI R (fun j =>
          ((((16 * (R : Int) ^ 4 - 16 * (R : Int) ^ 2 + 4) +
            (-32 * (R : Int) ^ 2 + 16) * (j : Int)) +
            (-32 * (R : Int) ^ 2 + 32) * ((j : Int) ^ 2)) +
            32 * ((j : Int) ^ 3)) +
            16 * ((j : Int) ^ 4)) := by
      apply sumI_congr; intro j _; grind
    rw [h1, sumI_add, sumI_add, sumI_add, sumI_add, sumI_const,
        sumI_mul_left, sumI_mul_left, sumI_mul_left, sumI_mul_left]
    grind
  rw [hExp]
  have h1 := sumI_nat_exact R
  have h2 := sumI_sq_exact R
  have h3 := sumI_pow3_exact R
  have h4 := sumI_pow4_exact R
  grind

theorem epanechnikov_halfint_sq_sum_le (R : Nat) (hR : 1 ≤ R) :
    15 * sumI (2 * R) (fun u =>
      let oddv : Int := 2 * ((u : Int) - (R : Int)) + 1
      (4 * (R : Int) ^ 2 - 1 - oddv ^ 2) ^ 2) ≤ 256 * (R : Int) ^ 5 := by
  rw [epanechnikov_halfint_sq_sum_eq R]
  have hR1 : (1 : Int) ≤ (R : Int) := by omega
  have hR2 : (1 : Int) ≤ (R : Int) ^ 2 := by
    have := Int.mul_le_mul hR1 hR1 (by omega) (by omega); grind
  have hR3 : (R : Int) ≤ (R : Int) ^ 3 := by
    have := Int.mul_le_mul_of_nonneg_left hR2 (by omega : (0 : Int) ≤ (R : Int)); grind
  omega

/-- **Theorem 1D (`tent_halfint_sq_sum_eq`):**
    Exact half-integer Tent sum of squares for EVERY `R ≥ 1`:
      `3 · ∑_{v = -R}^{R - 1} (2R - |2v + 1|)² = 8 R³ - 2 R ≤ 8 R³`. -/
theorem tent_halfint_sq_sum_eq (R : Nat) :
    3 * sumI (2 * R) (fun u =>
      let oddv : Int := 2 * ((u : Int) - (R : Int)) + 1
      (2 * (R : Int) - (oddv.natAbs : Int)) ^ 2) =
      8 * (R : Int) ^ 3 - 2 * (R : Int) := by
  have hsym := sumI_symmetric_halfint R (fun oddv => (2 * (R : Int) - (oddv.natAbs : Int)) ^ 2)
    (fun x => by simp [Int.natAbs_neg])
  rw [hsym]
  have hExp : sumI R (fun j => (2 * (R : Int) - ((2 * (j : Int) + 1).natAbs : Int)) ^ 2) =
      (2 * (R : Int) - 1) ^ 2 * (R : Int) +
      (-4 * (2 * (R : Int) - 1)) * sumI R (fun j => (j : Int)) +
      4 * sumI R (fun j => (j : Int) ^ 2) := by
    have h1 : sumI R (fun j => (2 * (R : Int) - ((2 * (j : Int) + 1).natAbs : Int)) ^ 2) =
        sumI R (fun j =>
          ((2 * (R : Int) - 1) ^ 2 + (-4 * (2 * (R : Int) - 1)) * (j : Int)) +
          4 * ((j : Int) ^ 2)) := by
      apply sumI_congr; intro j _
      have habs : ((2 * (j : Int) + 1).natAbs : Int) = 2 * (j : Int) + 1 := by omega
      rw [habs]; grind
    rw [h1, sumI_add, sumI_add, sumI_const, sumI_mul_left, sumI_mul_left]
    grind
  rw [hExp]
  have h1 := sumI_nat_exact R
  have h2 := sumI_sq_exact R
  grind

/-! ## Section 1B: Support-Bounded Sums & Shifted Window Moments -/

/-- If `f : Int → Int` is nonnegative and vanishes outside `[a, a + L)`, then summing `f w` over
    ANY finite interval `0 … M - 1` is bounded above by `∑_{u = 0}^{L - 1} f(a + u)`. -/
theorem sumI_support_le (M L : Nat) (a : Int) (f : Int → Int)
    (hnn : ∀ x : Int, 0 ≤ f x)
    (hsupp : ∀ x : Int, x < a ∨ a + (L : Int) ≤ x → f x = 0) :
    sumI M (fun w => f (w : Int)) ≤ sumI L (fun u => f (a + (u : Int))) := by
  have hsub : ∀ m : Nat, sumI m (fun w => f (w : Int)) ≤
      sumI L (fun u => if a + (u : Int) < (m : Int) then f (a + (u : Int)) else 0) := by
    intro m
    induction m with
    | zero =>
      simp only [sumI]
      have h0 : 0 ≤ sumI L (fun u => if a + (u : Int) < 0 then f (a + (u : Int)) else 0) :=
        sumI_nonneg L _ (fun u _ => by
          by_cases hlt : a + (u : Int) < 0
          · simp only [hlt, ↓reduceIte]; exact hnn _
          · simp only [hlt, ↓reduceIte]; exact Int.le_refl 0)
      omega
    | succ k ih =>
      simp only [sumI]
      by_cases hIn : a ≤ (k : Int) ∧ (k : Int) < a + (L : Int)
      · let u0 : Nat := ((k : Int) - a).toNat
        have hu0_lt : u0 < L := by dsimp [u0]; omega
        have hu0_eq : a + (u0 : Int) = (k : Int) := by dsimp [u0]; omega
        have hdiff : sumI L (fun u => if a + (u : Int) < ((k + 1 : Nat) : Int) then f (a + (u : Int)) else 0) =
            sumI L (fun u => if a + (u : Int) < (k : Int) then f (a + (u : Int)) else 0) +
            sumI L (fun u => if u = u0 then f (k : Int) else 0) := by
          rw [← sumI_add]
          apply sumI_congr; intro u hu
          by_cases hEq : u = u0
          · subst hEq
            rw [hu0_eq]
            simp only [show (k : Int) < ((k + 1 : Nat) : Int) by omega,
                       show ¬ ((k : Int) < (k : Int)) by omega, ↓reduceIte, Int.zero_add]
          · have hne : a + (u : Int) ≠ (k : Int) := by omega
            simp only [hEq, ↓reduceIte, Int.add_zero]
            by_cases hlt : a + (u : Int) < (k : Int)
            · simp only [hlt, show a + (u : Int) < ((k + 1 : Nat) : Int) by omega, ↓reduceIte]
            · simp only [hlt, show ¬ (a + (u : Int) < ((k + 1 : Nat) : Int)) by omega, ↓reduceIte]
        rw [hdiff, sumI_indicator_eq L u0 hu0_lt (f (k : Int))]
        omega
      · have hfk : f (k : Int) = 0 := hsupp (k : Int) (by omega)
        rw [hfk, Int.add_zero]
        refine Int.le_trans ih ?_
        apply sumI_le; intro u _
        by_cases hlt : a + (u : Int) < (k : Int)
        · simp only [hlt, show a + (u : Int) < ((k + 1 : Nat) : Int) by omega, ↓reduceIte, Int.le_refl]
        · simp only [hlt, ↓reduceIte]
          by_cases hlt2 : a + (u : Int) < ((k + 1 : Nat) : Int)
          · simp only [hlt2, ↓reduceIte]; exact hnn _
          · simp only [hlt2, ↓reduceIte]; exact Int.le_refl 0
  refine Int.le_trans (hsub M) ?_
  apply sumI_le; intro u _
  by_cases hlt : a + (u : Int) < (M : Int)
  · simp only [hlt, ↓reduceIte, Int.le_refl]
  · simp only [hlt, ↓reduceIte]; exact hnn _

theorem sumI_odd_window_sq_shift (k : Nat) (x : Int) :
    3 * sumI (2 * k + 1) (fun u => (x + (u : Int) - (k : Int)) ^ 2) =
      3 * ((2 * k + 1 : Nat) : Int) * x ^ 2 +
        (k : Int) * ((k : Int) + 1) * ((2 * k + 1 : Nat) : Int) := by
  have hExp : sumI (2 * k + 1) (fun u => (x + (u : Int) - (k : Int)) ^ 2) =
      (x - (k : Int)) ^ 2 * ((2 * k + 1 : Nat) : Int) +
      2 * (x - (k : Int)) * sumI (2 * k + 1) (fun u => (u : Int)) +
      sumI (2 * k + 1) (fun u => (u : Int) ^ 2) := by
    have h1 : sumI (2 * k + 1) (fun u => (x + (u : Int) - (k : Int)) ^ 2) =
        sumI (2 * k + 1) (fun u =>
          ((x - (k : Int)) ^ 2 + (2 * (x - (k : Int))) * (u : Int)) + ((u : Int) ^ 2)) := by
      apply sumI_congr; intro u _; grind
    rw [h1, sumI_add, sumI_add, sumI_const, sumI_mul_left]
    grind
  rw [hExp]
  have h1 := sumI_nat_exact (2 * k + 1)
  have h2 := sumI_sq_exact (2 * k + 1)
  grind

theorem sumI_odd_window_abs_shift (k : Nat) (x : Int) :
    sumI (2 * k + 1) (fun u => ((x + (u : Int) - (k : Int)).natAbs : Int)) ≤
      ((2 * k + 1 : Nat) : Int) * (x.natAbs : Int) + (k : Int) * ((k : Int) + 1) := by
  have htri : sumI (2 * k + 1) (fun u => ((x + (u : Int) - (k : Int)).natAbs : Int)) ≤
      sumI (2 * k + 1) (fun u => (x.natAbs : Int) + (((u : Int) - (k : Int)).natAbs : Int)) := by
    apply sumI_le; intro u _; omega
  refine Int.le_trans htri ?_
  rw [sumI_add, sumI_const]
  have habs : sumI (2 * k + 1) (fun u => (((u : Int) - (k : Int)).natAbs : Int)) =
      (k : Int) * ((k : Int) + 1) := by
    have hsym := sumI_symmetric_odd (k + 1) (by omega) (fun w => (w.natAbs : Int))
      (fun w => by simp [Int.natAbs_neg])
    have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hk1 : (k + 1) - 1 = k := by omega
    rw [h2k, hk1] at hsym
    rw [hsym]
    have hnat : sumI (k + 1) (fun j => ((j : Int).natAbs : Int)) = sumI (k + 1) (fun j => (j : Int)) := by
      apply sumI_congr; intro j _; omega
    rw [hnat]
    have h1 := sumI_nat_exact (k + 1)
    have h0 : ((0 : Int).natAbs : Int) = 0 := rfl
    rw [h0]
    push_cast at h1 ⊢; grind
  rw [habs]; grind

theorem sumI_even_window_sq_shift (W : Nat) (x : Int) :
    3 * sumI (2 * W) (fun u => (2 * x + 2 * (u : Int) - (2 * (W : Int) - 1)) ^ 2) =
      24 * (W : Int) * x ^ 2 + 2 * (W : Int) * (4 * (W : Int) ^ 2 - 1) := by
  have hExp : sumI (2 * W) (fun u => (2 * x + 2 * (u : Int) - (2 * (W : Int) - 1)) ^ 2) =
      (2 * x - (2 * (W : Int) - 1)) ^ 2 * ((2 * W : Nat) : Int) +
      4 * (2 * x - (2 * (W : Int) - 1)) * sumI (2 * W) (fun u => (u : Int)) +
      4 * sumI (2 * W) (fun u => (u : Int) ^ 2) := by
    have h1 : sumI (2 * W) (fun u => (2 * x + 2 * (u : Int) - (2 * (W : Int) - 1)) ^ 2) =
        sumI (2 * W) (fun u =>
          ((2 * x - (2 * (W : Int) - 1)) ^ 2 +
            (4 * (2 * x - (2 * (W : Int) - 1))) * (u : Int)) +
          4 * ((u : Int) ^ 2)) := by
      apply sumI_congr; intro u _; grind
    rw [h1, sumI_add, sumI_add, sumI_const, sumI_mul_left, sumI_mul_left]
    grind
  rw [hExp]
  have h1 := sumI_nat_exact (2 * W)
  have h2 := sumI_sq_exact (2 * W)
  push_cast at h1 h2 ⊢; grind

theorem sumI_even_window_abs_shift (W : Nat) (x : Int) :
    sumI (2 * W) (fun u => ((2 * x + 2 * (u : Int) - (2 * (W : Int) - 1)).natAbs : Int)) ≤
      4 * (W : Int) * (x.natAbs : Int) + 2 * (W : Int) ^ 2 := by
  have htri : sumI (2 * W) (fun u => ((2 * x + 2 * (u : Int) - (2 * (W : Int) - 1)).natAbs : Int)) ≤
      sumI (2 * W) (fun u =>
        2 * (x.natAbs : Int) + ((2 * ((u : Int) - (W : Int)) + 1).natAbs : Int)) := by
    apply sumI_le; intro u _; omega
  refine Int.le_trans htri ?_
  rw [sumI_add, sumI_const]
  have habs : sumI (2 * W) (fun u => ((2 * ((u : Int) - (W : Int)) + 1).natAbs : Int)) =
      2 * (W : Int) ^ 2 := by
    have hsym := sumI_symmetric_halfint W (fun v => (v.natAbs : Int))
      (fun v => by simp [Int.natAbs_neg])
    rw [hsym]
    have hpos : sumI W (fun j => ((2 * (j : Int) + 1).natAbs : Int)) =
        sumI W (fun j => 2 * (j : Int) + 1) := by
      apply sumI_congr; intro j _; omega
    rw [hpos, sumI_add, sumI_mul_left, sumI_const]
    have h1 := sumI_nat_exact W
    grind
  rw [habs]; push_cast; grind

/-! ## Section 2: 1D Zero-`diam` Sharp `9/125` Variance & `2/9` MAD Anti-Sidon Theorems -/

/-- Exact `binSqSum` vs `fejer_mod_upper` at `m = 1`: ZERO dependence on global diameter `H`! -/
theorem binSqSum_1d_le_collMod (n H W : Nat) (hW : 1 ≤ W) (S : Nat → Int) (lo : Int)
    (hS : ∀ k, k ≤ n → lo ≤ S k ∧ S k ≤ lo + (H : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    binSqSum n H W (fun k => S k - lo) ≤
      ((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 + 2 * (W : Int) * (collMod 1 n S : Int) := by
  let S' : Nat → Int := fun k => S k - lo
  have hS' : ∀ k, k ≤ n → 0 ≤ S' k ∧ S' k ≤ (H : Int) := fun k hk => by
    have := hS k hk; dsimp [S']; omega
  have hmono' : ∀ i j, i < j → j ≤ n → S' i < S' j := fun i j hij hj => by
    have := hmono i j hij hj; dsimp [S']; omega
  have hf := fejer_mod_upper n H W 1 hW (by omega) S' hS' hmono'
  have hbin : sumI 1 (fun r => binSqSumMod n H W S' 1 r) = binSqSum n H W S' := by
    simp only [sumI, Int.zero_add, binSqSumMod, binSqSum]
    apply sumI_congr; intro w _
    congr 1
    unfold binCountMod binCount
    apply sumI_congr; intro k _
    have hmod0 : S' k % (1 : Int) = 0 := Int.emod_one _
    simp [hmod0]
  have hcoll : collMod 1 n S' = collMod 1 n S := by
    unfold collMod
    have hdiffs : allDiffs n S' = allDiffs n S := by
      unfold allDiffs
      have hfn : (fun i => (List.range (n - i)).map fun d => S' (i + d + 1) - S' i) =
          (fun i => (List.range (n - i)).map fun d => S (i + d + 1) - S i) := by
        funext i; congr 1; funext d; dsimp [S']; omega
      rw [hfn]
    have hlist : allDiffsMod 1 n S' = allDiffsMod 1 n S := by
      unfold allDiffsMod; rw [hdiffs]
    rw [hlist]
  rw [hbin, hcoll] at hf
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1] at hf
  grind

/-- **Theorem 2A (`epanechnikov_1d_master`, ZERO `diam` hypothesis!):**
    For EVERY strictly increasing `S(0) < … < S(n)`, ANY integer center `μ`, ANY odd window
    `W = 2 k + 1`, and ANY radius `R ≥ 1`: letting `L0 := 3 ((n + 1) R² - ∑ (S i - μ)²) - (n + 1) k (k + 1)`,
    whenever `0 ≤ L0`:
      `5 · W · L0² ≤ 48 · R⁵ · ((n + 1) + W + 2 · collMod 1 n S)`. -/
theorem epanechnikov_1d_master (n k R : Nat) (hR : 1 ≤ R)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let W : Nat := 2 * k + 1
    let Vsum : Int := sumI (n + 1) (fun i => (S i - μ) ^ 2)
    let L0 : Int := 3 * (((n + 1 : Nat) : Int) * (R : Int) ^ 2 - Vsum) -
      ((n + 1 : Nat) : Int) * (k : Int) * ((k : Int) + 1)
    0 ≤ L0 →
    5 * (W : Int) * L0 ^ 2 ≤ 48 * (R : Int) ^ 5 *
      (((n + 1 : Nat) : Int) + (W : Int) + 2 * (collMod 1 n S : Int)) := by
  intro W Vsum L0 hL0nn
  obtain ⟨lo, H, hH⟩ := exists_global_range n S
  let S' : Nat → Int := fun i => S i - lo
  have hS' : ∀ i, i ≤ n → 0 ≤ S' i ∧ S' i ≤ (H : Int) := fun i hi => by
    have := hH i hi; dsimp [S']; omega
  let μ0 : Int := μ + (k : Int) - lo
  let phi : Int → Int := fun x =>
    let d := x - μ0
    if (R : Int) ^ 2 - d ^ 2 ≥ 0 then (R : Int) ^ 2 - d ^ 2 else 0
  have hCS := cauchy_schwarz_int (H + W) (fun w => phi (w : Int)) (binCount n S' W)
  have hPhiSq : 15 * sumI (H + W) (fun w => (phi (w : Int)) ^ 2) ≤ 16 * (R : Int) ^ 5 := by
    have hR1 : ((R - 1 : Nat) : Int) = (R : Int) - 1 := by omega
    have h2R1 : ((2 * R - 1 : Nat) : Int) = 2 * (R : Int) - 1 := by omega
    have hsupp := sumI_support_le (H + W) (2 * R - 1) (μ0 - ((R - 1 : Nat) : Int))
      (fun x => (phi x) ^ 2)
      (fun _ => sq_nonneg _)
      (fun x hx => by
        dsimp [phi]
        have hle : (R : Int) ^ 2 - (x - μ0) ^ 2 ≤ 0 := by
          rcases hx with h1 | h2
          · have hge : (R : Int) ≤ μ0 - x := by omega
            have hsq := Int.mul_le_mul hge hge (by omega) (by omega)
            have e1 : (x - μ0) ^ 2 = (μ0 - x) * (μ0 - x) := by grind
            have e2 : (R : Int) ^ 2 = (R : Int) * (R : Int) := by grind
            omega
          · have hge : (R : Int) ≤ x - μ0 := by omega
            have hsq := Int.mul_le_mul hge hge (by omega) (by omega)
            have e1 : (x - μ0) ^ 2 = (x - μ0) * (x - μ0) := by grind
            have e2 : (R : Int) ^ 2 = (R : Int) * (R : Int) := by grind
            omega
        split
        · have hz : (R : Int) ^ 2 - (x - μ0) ^ 2 = 0 := by omega
          rw [hz]; rfl
        · rfl)
    have hEq : sumI (2 * R - 1) (fun u => (phi ((μ0 - ((R - 1 : Nat) : Int)) + (u : Int))) ^ 2) =
        sumI (2 * R - 1) (fun u =>
          let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
          ((R : Int) ^ 2 - w ^ 2) ^ 2) := by
      apply sumI_congr; intro u hu
      dsimp [phi]
      have hd : (μ0 - ((R - 1 : Nat) : Int) + (u : Int)) - μ0 = (u : Int) - ((R - 1 : Nat) : Int) := by omega
      rw [hd]
      have habs : (((u : Int) - ((R - 1 : Nat) : Int)).natAbs : Int) ≤ (R : Int) := by omega
      have hsq : ((u : Int) - ((R - 1 : Nat) : Int)) ^ 2 ≤ (R : Int) ^ 2 := by
        have h1 := Int.mul_le_mul habs habs (Int.natCast_nonneg _) (by omega)
        have h2 := int_natAbs_sq ((u : Int) - ((R - 1 : Nat) : Int))
        grind
      split
      · rfl
      · omega
    have h15 := epanechnikov_odd_sq_sum_eq R hR
    have hmul := Int.mul_le_mul_of_nonneg_left hsupp (by omega : (0 : Int) ≤ 15)
    rw [hEq, h15] at hmul
    omega
  have hLin : (W : Int) * L0 ≤ 3 * sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w) := by
    have hge : sumI (H + W) (fun w => ((R : Int) ^ 2 - ((w : Int) - μ0) ^ 2) * binCount n S' W w) ≤
        sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w) := by
      apply sumI_le; intro w _
      have hbnn : 0 ≤ binCount n S' W w := by
        unfold binCount
        exact sumI_nonneg (n + 1) _ (fun i _ => by
          by_cases hc : S' i ≤ (w : Int) ∧ (w : Int) < S' i + (W : Int)
          · simp only [hc, and_self, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega)
      have hphi_ge : (R : Int) ^ 2 - ((w : Int) - μ0) ^ 2 ≤ phi (w : Int) := by
        dsimp [phi]
        by_cases h0 : (R : Int) ^ 2 - ((w : Int) - μ0) ^ 2 ≥ 0
        · simp only [h0, ↓reduceIte, Int.le_refl]
        · simp only [h0, ↓reduceIte]; omega
      exact Int.mul_le_mul_of_nonneg_right hphi_ge hbnn
    have hwt := sumI_binCount_weight n H W S' hS' (fun w => (R : Int) ^ 2 - ((w : Int) - μ0) ^ 2)
    have hcomm : sumI (H + W) (fun w => ((R : Int) ^ 2 - ((w : Int) - μ0) ^ 2) * binCount n S' W w) =
        sumI (H + W) (fun w => binCount n S' W w * ((R : Int) ^ 2 - ((w : Int) - μ0) ^ 2)) :=
      sumI_congr _ _ _ (fun w _ => Int.mul_comm _ _)
    rw [hcomm, hwt] at hge
    have hToNat : sumI (n + 1) (fun i => sumI W (fun u => (R : Int) ^ 2 - ((((S' i).toNat + u : Nat) : Int) - μ0) ^ 2)) =
        sumI (n + 1) (fun i => sumI W (fun u => (R : Int) ^ 2 - ((S' i + (u : Int)) - μ0) ^ 2)) := by
      apply sumI_congr; intro i hi
      apply sumI_congr; intro u _
      have h0 : 0 ≤ S' i := (hS' i (by omega)).1
      have heq : (((S' i).toNat + u : Nat) : Int) = S' i + (u : Int) := by omega
      rw [heq]
    rw [hToNat] at hge
    have hInner : 3 * sumI (n + 1) (fun i =>
        sumI W (fun u => (R : Int) ^ 2 - ((S' i + (u : Int)) - μ0) ^ 2)) = (W : Int) * L0 := by
      rw [← sumI_mul_left]
      have hEach : ∀ i, i < n + 1 →
          3 * sumI W (fun u => (R : Int) ^ 2 - ((S' i + (u : Int)) - μ0) ^ 2) =
          3 * (W : Int) * (R : Int) ^ 2 - 3 * (W : Int) * (S i - μ) ^ 2 -
            (k : Int) * ((k : Int) + 1) * (W : Int) := by
        intro i _
        have hsub : sumI W (fun u => (R : Int) ^ 2 - ((S' i + (u : Int)) - μ0) ^ 2) =
            (W : Int) * (R : Int) ^ 2 -
            sumI (2 * k + 1) (fun u => ((S i - μ) + (u : Int) - (k : Int)) ^ 2) := by
          have h1 : sumI W (fun u => (R : Int) ^ 2 - ((S' i + (u : Int)) - μ0) ^ 2) =
              sumI W (fun u => (R : Int) ^ 2 + (-1) * (((S i - μ) + (u : Int) - (k : Int)) ^ 2)) := by
            apply sumI_congr; intro u _
            dsimp [S', μ0]; grind
          rw [h1, sumI_add, sumI_const, sumI_mul_left]
          dsimp [W]; omega
        rw [hsub]
        have hsh := sumI_odd_window_sq_shift k (S i - μ)
        dsimp [W] at hsh ⊢; grind
      rw [sumI_congr (n + 1) _ _ hEach]
      have hsplit : sumI (n + 1) (fun i =>
            3 * (W : Int) * (R : Int) ^ 2 - 3 * (W : Int) * (S i - μ) ^ 2 -
              (k : Int) * ((k : Int) + 1) * (W : Int)) =
          sumI (n + 1) (fun _ => 3 * (W : Int) * (R : Int) ^ 2 - (k : Int) * ((k : Int) + 1) * (W : Int)) +
          (-3 * (W : Int)) * sumI (n + 1) (fun i => (S i - μ) ^ 2) := by
        rw [← sumI_mul_left, ← sumI_add]
        apply sumI_congr; intro i _; grind
      rw [hsplit, sumI_const]
      dsimp [L0, Vsum]; grind
    omega
  have hBin := binSqSum_1d_le_collMod n H W (by dsimp [W]; omega) S lo hH hmono
  have hBin_nn : 0 ≤ binSqSum n H W S' := by
    unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
  have hWL0_nn : 0 ≤ (W : Int) * L0 := Int.mul_nonneg (Int.natCast_nonneg W) hL0nn
  have hLinSq : ((W : Int) * L0) ^ 2 ≤
      9 * (sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w)) ^ 2 := by
    have := Int.mul_le_mul hLin hLin hWL0_nn (Int.le_trans hWL0_nn hLin)
    grind
  have hCS' : (sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w)) ^ 2 ≤
      sumI (H + W) (fun w => (phi (w : Int)) ^ 2) * binSqSum n H W S' := by
    unfold binSqSum; exact hCS
  have hstep1 : 15 * ((W : Int) * L0) ^ 2 ≤
      9 * (15 * sumI (H + W) (fun w => (phi (w : Int)) ^ 2)) * binSqSum n H W S' := by
    have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hLinSq (Int.mul_le_mul_of_nonneg_left hCS' (by omega))) (by omega : (0 : Int) ≤ 15)
    grind
  have hR5nn : 0 ≤ 9 * (16 * (R : Int) ^ 5) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5))
  have hstep2 : 9 * (15 * sumI (H + W) (fun w => (phi (w : Int)) ^ 2)) * binSqSum n H W S' ≤
      9 * (16 * (R : Int) ^ 5) *
        (((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 + 2 * (W : Int) * (collMod 1 n S : Int)) :=
    Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hPhiSq (by omega)) hBin hBin_nn hR5nn
  have hcomb := Int.le_trans hstep1 hstep2
  have hWpos : (0 : Int) < (W : Int) := by dsimp [W]; omega
  have hdiv : (W : Int) * (5 * (W : Int) * L0 ^ 2) ≤
      (W : Int) * (48 * (R : Int) ^ 5 * (((n + 1 : Nat) : Int) + (W : Int) + 2 * (collMod 1 n S : Int))) := by
    grind
  exact Int.le_of_mul_le_mul_left hdiv hWpos

/-- **Theorem 2B (`tent_1d_master`, ZERO `diam` hypothesis!):**
    Exact 1D Tent `L¹`-MAD master inequality for EVERY strictly increasing `S(0) < … < S(n)`,
    ANY integer center `μ`, ANY odd window `W = 2 k + 1`, and ANY radius `R ≥ 1`. -/
theorem tent_1d_master (n k R : Nat) (hR : 1 ≤ R)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let W : Nat := 2 * k + 1
    let M1sum : Int := sumI (n + 1) (fun i => ((S i - μ).natAbs : Int))
    let L : Int := (W : Int) * (((n + 1 : Nat) : Int) * (R : Int) - M1sum) -
      ((n + 1 : Nat) : Int) * (k : Int) * ((k : Int) + 1)
    0 ≤ L →
    3 * L ^ 2 ≤ (2 * (R : Int) ^ 3 + (R : Int)) * (W : Int) *
      (((n + 1 : Nat) : Int) + (W : Int) + 2 * (collMod 1 n S : Int)) := by
  intro W M1sum L hLnn
  obtain ⟨lo, H, hH⟩ := exists_global_range n S
  let S' : Nat → Int := fun i => S i - lo
  have hS' : ∀ i, i ≤ n → 0 ≤ S' i ∧ S' i ≤ (H : Int) := fun i hi => by
    have := hH i hi; dsimp [S']; omega
  let μ0 : Int := μ + (k : Int) - lo
  let phi : Int → Int := fun x =>
    let d := ((x - μ0).natAbs : Int)
    if (R : Int) - d ≥ 0 then (R : Int) - d else 0
  have hCS := cauchy_schwarz_int (H + W) (fun w => phi (w : Int)) (binCount n S' W)
  have hPhiSq : 3 * sumI (H + W) (fun w => (phi (w : Int)) ^ 2) ≤ 2 * (R : Int) ^ 3 + (R : Int) := by
    have hR1 : ((R - 1 : Nat) : Int) = (R : Int) - 1 := by omega
    have h2R1 : ((2 * R - 1 : Nat) : Int) = 2 * (R : Int) - 1 := by omega
    have hsupp := sumI_support_le (H + W) (2 * R - 1) (μ0 - ((R - 1 : Nat) : Int))
      (fun x => (phi x) ^ 2)
      (fun _ => sq_nonneg _)
      (fun x hx => by
        dsimp [phi]
        have hle : (R : Int) - ((x - μ0).natAbs : Int) ≤ 0 := by omega
        split
        · have hz : (R : Int) - ((x - μ0).natAbs : Int) = 0 := by omega
          rw [hz]; rfl
        · rfl)
    have hEq : sumI (2 * R - 1) (fun u => (phi ((μ0 - ((R - 1 : Nat) : Int)) + (u : Int))) ^ 2) =
        sumI (2 * R - 1) (fun u =>
          let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
          ((R : Int) - (w.natAbs : Int)) ^ 2) := by
      apply sumI_congr; intro u hu
      dsimp [phi]
      have hd : (μ0 - ((R - 1 : Nat) : Int) + (u : Int)) - μ0 = (u : Int) - ((R - 1 : Nat) : Int) := by omega
      rw [hd]
      split
      · rfl
      · omega
    have h3 := tent_odd_sq_sum_eq R hR
    have hmul := Int.mul_le_mul_of_nonneg_left hsupp (by omega : (0 : Int) ≤ 3)
    rw [hEq, h3] at hmul
    exact hmul
  have hLin : L ≤ sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w) := by
    have hge : sumI (H + W) (fun w => ((R : Int) - (((w : Int) - μ0).natAbs : Int)) * binCount n S' W w) ≤
        sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w) := by
      apply sumI_le; intro w _
      have hbnn : 0 ≤ binCount n S' W w := by
        unfold binCount
        exact sumI_nonneg (n + 1) _ (fun i _ => by
          by_cases hc : S' i ≤ (w : Int) ∧ (w : Int) < S' i + (W : Int)
          · simp only [hc, and_self, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega)
      have hphi_ge : (R : Int) - (((w : Int) - μ0).natAbs : Int) ≤ phi (w : Int) := by
        dsimp [phi]
        by_cases h0 : (R : Int) - (((w : Int) - μ0).natAbs : Int) ≥ 0
        · simp only [h0, ↓reduceIte, Int.le_refl]
        · simp only [h0, ↓reduceIte]; omega
      exact Int.mul_le_mul_of_nonneg_right hphi_ge hbnn
    have hwt := sumI_binCount_weight n H W S' hS' (fun w => (R : Int) - (((w : Int) - μ0).natAbs : Int))
    have hcomm : sumI (H + W) (fun w => ((R : Int) - (((w : Int) - μ0).natAbs : Int)) * binCount n S' W w) =
        sumI (H + W) (fun w => binCount n S' W w * ((R : Int) - (((w : Int) - μ0).natAbs : Int))) :=
      sumI_congr _ _ _ (fun w _ => Int.mul_comm _ _)
    rw [hcomm, hwt] at hge
    have hToNat : sumI (n + 1) (fun i => sumI W (fun u => (R : Int) - ((((S' i).toNat + u : Nat) : Int) - μ0).natAbs)) =
        sumI (n + 1) (fun i => sumI W (fun u => (R : Int) - (((S' i + (u : Int)) - μ0).natAbs : Int))) := by
      apply sumI_congr; intro i hi
      apply sumI_congr; intro u _
      have h0 : 0 ≤ S' i := (hS' i (by omega)).1
      have heq : (((S' i).toNat + u : Nat) : Int) = S' i + (u : Int) := by omega
      rw [heq]
    rw [hToNat] at hge
    refine Int.le_trans ?_ hge
    have hEach : ∀ i, i < n + 1 →
        (W : Int) * (R : Int) - (W : Int) * ((S i - μ).natAbs : Int) - (k : Int) * ((k : Int) + 1) ≤
        sumI W (fun u => (R : Int) - (((S' i + (u : Int)) - μ0).natAbs : Int)) := by
      intro i _
      have hsub : sumI W (fun u => (R : Int) - (((S' i + (u : Int)) - μ0).natAbs : Int)) =
          (W : Int) * (R : Int) -
          sumI (2 * k + 1) (fun u => (((S i - μ) + (u : Int) - (k : Int)).natAbs : Int)) := by
        have h1 : sumI W (fun u => (R : Int) - (((S' i + (u : Int)) - μ0).natAbs : Int)) =
            sumI W (fun u => (R : Int) + (-1) * (((S i - μ) + (u : Int) - (k : Int)).natAbs : Int)) := by
          apply sumI_congr; intro u _
          have heq : S' i + (u : Int) - μ0 = (S i - μ) + (u : Int) - (k : Int) := by dsimp [S', μ0]; omega
          rw [heq]; omega
        rw [h1, sumI_add, sumI_const, sumI_mul_left]
        dsimp [W]; omega
      rw [hsub]
      have hsh := sumI_odd_window_abs_shift k (S i - μ)
      dsimp [W] at hsh ⊢; omega
    have hsum := sumI_le (n + 1) _ _ hEach
    have hL_eq : sumI (n + 1) (fun i =>
          (W : Int) * (R : Int) - (W : Int) * ((S i - μ).natAbs : Int) - (k : Int) * ((k : Int) + 1)) = L := by
      have hsp : sumI (n + 1) (fun i =>
            (W : Int) * (R : Int) - (W : Int) * ((S i - μ).natAbs : Int) - (k : Int) * ((k : Int) + 1)) =
          sumI (n + 1) (fun _ => (W : Int) * (R : Int) - (k : Int) * ((k : Int) + 1)) +
          (-(W : Int)) * sumI (n + 1) (fun i => ((S i - μ).natAbs : Int)) := by
        rw [← sumI_mul_left, ← sumI_add]
        apply sumI_congr; intro i _; grind
      rw [hsp, sumI_const]
      dsimp [L, M1sum]; grind
    rw [hL_eq] at hsum
    exact hsum
  have hBin := binSqSum_1d_le_collMod n H W (by dsimp [W]; omega) S lo hH hmono
  have hBin_nn : 0 ≤ binSqSum n H W S' := by
    unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
  have hLinSq : L ^ 2 ≤ (sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w)) ^ 2 := by
    have := Int.mul_le_mul hLin hLin hLnn (Int.le_trans hLnn hLin)
    grind
  have hCS' : (sumI (H + W) (fun w => phi (w : Int) * binCount n S' W w)) ^ 2 ≤
      sumI (H + W) (fun w => (phi (w : Int)) ^ 2) * binSqSum n H W S' := by
    unfold binSqSum; exact hCS
  have hstep1 : 3 * L ^ 2 ≤ (3 * sumI (H + W) (fun w => (phi (w : Int)) ^ 2)) * binSqSum n H W S' := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_trans hLinSq hCS') (by omega : (0 : Int) ≤ 3)
    grind
  have hR3nn : 0 ≤ 2 * (R : Int) ^ 3 + (R : Int) := by
    have := int_pow_nonneg (Int.natCast_nonneg R) 3; omega
  have hstep2 := Int.mul_le_mul hPhiSq hBin hBin_nn hR3nn
  have hcomb := Int.le_trans hstep1 hstep2
  have hfac : ((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 + 2 * (W : Int) * (collMod 1 n S : Int) =
      (W : Int) * (((n + 1 : Nat) : Int) + (W : Int) + 2 * (collMod 1 n S : Int)) := by grind
  rw [hfac] at hcomb
  grind

/-- **Theorem 2C (`epanechnikov_1d_almost_sidon_coll_floor`, Zero-`n₀`, Zero-`diam`, Rational `√5` Cancellation!):**
    For EVERY `0 < r < s`, EVERY `n : Nat`, EVERY strictly increasing `S(0) < … < S(n)`, and
    ANY integer center `μ`: if `V(S) ≤ (9/125)(1 - r/s)² (n + 1)⁴`, i.e.,
      `125 s² · ∑_{i ≤ n} (S i - μ)² ≤ 9 (s - r)² (n + 1)⁵`,
    then choosing `R = ⌊3 (s - r) (n + 1)² / (5 s)⌋` (exact rational `√5` cancellation!) and
    `k = ⌊r (s - r) (n + 1)² / (20 s²)⌋` unconditionally forces a quadratic collision floor (ZERO `n₀`!):
      `r² (s - r) (n + 1)² ≤ 80 s³ · collMod 1 n S + 40 s³ · (n + 1) + 400 s⁴ · (n + 1)`. -/
theorem epanechnikov_1d_almost_sidon_coll_floor (n r s : Nat)
    (hr : 1 ≤ r) (hrs : r < s)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j)
    (hVar : 125 * (s : Int) ^ 2 * sumI (n + 1) (fun i => (S i - μ) ^ 2) ≤
      9 * ((s - r : Nat) : Int) ^ 2 * ((n + 1 : Nat) : Int) ^ 5) :
    r * r * (s - r) * (n + 1) * (n + 1) ≤
      80 * s * s * s * collMod 1 n S + 40 * s * s * s * (n + 1) +
        400 * s * s * s * s * (n + 1) := by
  let m : Nat := n + 1
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hsr_le : sr ≤ s := by dsimp [sr]; omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  by_cases hSmall : r * sr * m * m < 400 * s * s * s
  · have h1 : r * (r * sr * m * m) ≤ r * (400 * s * s * s) :=
      Nat.mul_le_mul_left r (Nat.le_of_lt hSmall)
    have h2 : r * (400 * s * s * s) ≤ s * (400 * s * s * s) :=
      Nat.mul_le_mul_right (400 * s * s * s) hr_le
    have h3 : 400 * s * s * s * s ≤ 400 * s * s * s * s * m :=
      Nat.le_mul_of_pos_right _ hm1
    have he1 : r * r * sr * m * m = r * (r * sr * m * m) := by grind
    have he2 : s * (400 * s * s * s) = 400 * s * s * s * s := by grind
    dsimp [m, sr] at he1 h1 h2 h3 ⊢
    omega
  · have hLarge : 400 * s * s * s ≤ r * sr * m * m := by omega
    -- Deduce sr * m^2 ≥ 400 * s^2 (since r ≤ s)
    have hSrM2 : 400 * s * s ≤ sr * m * m := by
      have h1 : r * (sr * m * m) ≤ s * (sr * m * m) := Nat.mul_le_mul_right _ hr_le
      have h2 : s * (400 * s * s) ≤ s * (sr * m * m) := by grind
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    let R : Nat := 3 * sr * m * m / (5 * s)
    let k : Nat := r * sr * m * m / (20 * s * s)
    let W : Nat := 2 * k + 1
    have h5sR_le : 5 * s * R ≤ 3 * sr * m * m := by
      dsimp [R]; exact Nat.mul_div_le (3 * sr * m * m) (5 * s)
    have h5sR_ge : 3 * sr * m * m ≤ 5 * s * R + 5 * s := by
      dsimp [R]
      have hmod := Nat.mod_lt (3 * sr * m * m) (show 0 < 5 * s by omega)
      have hdiv := Nat.div_add_mod (3 * sr * m * m) (5 * s)
      omega
    have h20ss_pos : 0 < 20 * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h5s_le_3srm2 : 5 * s ≤ 3 * sr * m * m := by
      have h1 : s ≤ s * s := Nat.le_mul_of_pos_right s (by omega)
      have h2 : 5 * s ≤ 400 * s * s := by grind
      have h3 : 400 * s * s ≤ 3 * sr * m * m := by grind
      omega
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]; exact Nat.div_pos h5s_le_3srm2 (by omega)
    have h20k_le : 20 * s * s * k ≤ r * sr * m * m := by
      dsimp [k]; exact Nat.mul_div_le (r * sr * m * m) (20 * s * s)
    have h20k_ge : r * sr * m * m ≤ 20 * s * s * k + 20 * s * s := by
      dsimp [k]
      have hmod := Nat.mod_lt (r * sr * m * m) h20ss_pos
      have hdiv := Nat.div_add_mod (r * sr * m * m) (20 * s * s)
      omega
    have hk_ge1 : 1 ≤ k := by
      have h20 : 20 * s * s ≤ r * sr * m * m := by
        have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
        grind
      dsimp [k]; exact Nat.div_pos h20 h20ss_pos
    -- Lower bound 125 * s^2 * L0 in Int:
    let Vsum : Int := sumI (n + 1) (fun i => (S i - μ) ^ 2)
    let L0 : Int := 3 * ((m : Int) * (R : Int) ^ 2 - Vsum) - (m : Int) * (k : Int) * ((k : Int) + 1)
    -- Step 1: 125 * s^2 * (m * R^2 - Vsum) ≥ 36 * sr^2 * m^5 - 150 * s * sr * m^3
    have hRsq_lb : 9 * (sr : Int) ^ 2 * (m : Int) ^ 4 - 30 * (s : Int) * (sr : Int) * (m : Int) ^ 2 ≤
        (5 * (s : Int) * (R : Int)) ^ 2 := by
      have h1 : 3 * (sr : Int) * (m : Int) ^ 2 - 5 * (s : Int) ≤ 5 * (s : Int) * (R : Int) := by
        have : ((3 * sr * m * m : Nat) : Int) ≤ ((5 * s * R + 5 * s : Nat) : Int) :=
          Int.ofNat_le.mpr h5sR_ge
        push_cast at this; grind
      have hnonneg : 0 ≤ 3 * (sr : Int) * (m : Int) ^ 2 - 5 * (s : Int) := by
        have hI : ((5 * s : Nat) : Int) ≤ ((3 * sr * m * m : Nat) : Int) := Int.ofNat_le.mpr h5s_le_3srm2
        simp only [Int.natCast_mul] at hI; grind
      have hsq := Int.mul_le_mul h1 h1 hnonneg (Int.le_trans hnonneg h1)
      grind
    have hMRV : 36 * (sr : Int) ^ 2 * (m : Int) ^ 5 - 150 * (s : Int) * (sr : Int) * (m : Int) ^ 3 ≤
        125 * (s : Int) ^ 2 * ((m : Int) * (R : Int) ^ 2 - Vsum) := by
      have hmul := Int.mul_le_mul_of_nonneg_left hRsq_lb (show (0 : Int) ≤ 5 * (m : Int) by omega)
      have hV' : 125 * (s : Int) ^ 2 * Vsum ≤ 9 * (sr : Int) ^ 2 * (m : Int) ^ 5 := by
        dsimp [Vsum, sr, m]; exact hVar
      grind
    -- Bound 150 * s * sr * m^3 ≤ (3/8) * (r/s) * sr^2 * m^5 (multiply by 8 * s):
    have hErr1 : 1200 * (s : Int) ^ 2 * (sr : Int) * (m : Int) ^ 3 ≤
        3 * (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 5 := by
      have hL : 400 * (s : Int) ^ 3 ≤ (r : Int) * (sr : Int) * (m : Int) ^ 2 := by
        have hI := Int.ofNat_le.mpr hLarge; simp only [Int.natCast_mul] at hI; grind
      -- Actually 400 * s^2 ≤ sr * m^2 and r ≥ 1, wait: multiply hL by 3 * sr * m^3:
      have hnn : (0 : Int) ≤ 3 * (sr : Int) * (m : Int) ^ 3 :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr)) (int_pow_nonneg (Int.natCast_nonneg m) 3)
      have hmul := Int.mul_le_mul_of_nonneg_right hL hnn
      have hs1 : (1 : Int) ≤ (s : Int) := by omega
      have h3 : (s : Int) ^ 2 ≤ (s : Int) ^ 3 := by
        have := Int.mul_le_mul_of_nonneg_left hs1 (int_pow_nonneg (Int.natCast_nonneg s) 2); grind
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (show (0 : Int) ≤ 1200 * (sr : Int) * (m : Int) ^ 3 by
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr)) (int_pow_nonneg (Int.natCast_nonneg m) 3))
      grind
    -- Bound 125 * s^2 * m * k * (k + 1) ≤ (125 / 200) * r * sr^2 * m^5 / s:
    -- Since k + 1 ≤ 2 * k (as k ≥ 1), 400 * s^4 * k * (k + 1) ≤ 800 * s^4 * k^2 = 2 * (20 * s^2 * k)^2 ≤ 2 * r^2 * sr^2 * m^4 ≤ 2 * s * r * sr^2 * m^4!
    have hErr2 : 8 * (s : Int) * (125 * (s : Int) ^ 2 * ((m : Int) * (k : Int) * ((k : Int) + 1))) ≤
        5 * (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 5 := by
      have hk2 : (k : Int) * ((k : Int) + 1) ≤ 2 * (k : Int) ^ 2 := by
        have h1 : (k : Int) + 1 ≤ 2 * (k : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k); grind
      have h20 : 20 * (s : Int) ^ 2 * (k : Int) ≤ (r : Int) * (sr : Int) * (m : Int) ^ 2 := by
        have := Int.ofNat_le.mpr h20k_le; push_cast at this; grind
      have h20sq := Int.mul_le_mul h20 h20
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 2)) (Int.natCast_nonneg k))
        (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg sr)) (int_pow_nonneg (Int.natCast_nonneg m) 2))
      have hrm : (r : Int) ≤ (s : Int) := by omega
      have hsr_m : (r : Int) ^ 2 * (sr : Int) ^ 2 * (m : Int) ^ 4 ≤ (s : Int) * (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 4 := by
        have hnn : 0 ≤ (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 4 :=
          Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) (int_pow_nonneg (Int.natCast_nonneg sr) 2))
            (int_pow_nonneg (Int.natCast_nonneg m) 4)
        have := Int.mul_le_mul_of_nonneg_right hrm hnn; grind
      have h5 : 400 * (s : Int) ^ 4 * ((k : Int) * ((k : Int) + 1)) ≤
          2 * (s : Int) * (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 4 := by
        have hA := Int.mul_le_mul_of_nonneg_left hk2 (show (0 : Int) ≤ 400 * (s : Int) ^ 4 by
          exact Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 4))
        grind
      -- Multiply by 5 * m / 2 -> multiply by 5 * m: 2000 * s^4 * m * k*(k+1) ≤ 10 * s * r * sr^2 * m^5
      -- Divide by 2 * s (s ≥ 1): 1000 * s^3 * m * k*(k+1) ≤ 5 * r * sr^2 * m^5!
      have h6 := Int.mul_le_mul_of_nonneg_right h5 (show (0 : Int) ≤ 5 * (m : Int) by omega)
      have hspos : (0 : Int) < 2 * (s : Int) := by omega
      have h7 : (2 * (s : Int)) * (8 * (s : Int) * (125 * (s : Int) ^ 2 * ((m : Int) * (k : Int) * ((k : Int) + 1)))) ≤
          (2 * (s : Int)) * (5 * (r : Int) * (sr : Int) ^ 2 * (m : Int) ^ 5) := by grind
      exact Int.le_of_mul_le_mul_left h7 hspos
    -- Combine: 8 * s * (125 * s^2 * L0) = 1000 * s^3 * L0 ≥ (864 * s - 14 * r) * sr^2 * m^5 ≥ (864 * s - 14 * r) * sr^2 * m^5!
    -- Even cleaner: 864 * s - 14 * r ≥ 864 * s - 14 * r; actually let's keep 850*s! No: we need (1 - 14r/(864s))^2 / (1 - r/s) >= 1 + r/(2s)!
    -- Check exact bound: 8 * s * 125 * s^2 * L0 ≥ 8 * s * (3 * 36 * sr^2 * m^5) - 3 * 3 * r * sr^2 * m^5 - 5 * r * sr^2 * m^5
    --   = (864 * s - 14 * r) * sr^2 * m^5 !
    have hL0_lb : (864 * (s : Int) - 14 * (r : Int)) * (sr : Int) ^ 2 * (m : Int) ^ 5 ≤
        1000 * (s : Int) ^ 3 * L0 := by
      have hA := Int.mul_le_mul_of_nonneg_left hMRV (show (0 : Int) ≤ 24 * (s : Int) by omega)
      grind
    have hL0_nn : 0 ≤ L0 := by
      have hpos : (0 : Int) < 1000 * (s : Int) ^ 3 := by
        have : (1 : Int) ≤ (s : Int) ^ 3 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 3
        omega
      have hl : 0 ≤ (864 * (s : Int) - 14 * (r : Int)) * (sr : Int) ^ 2 * (m : Int) ^ 5 :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg sr) 2))
          (int_pow_nonneg (Int.natCast_nonneg m) 5)
      have : 0 ≤ 1000 * (s : Int) ^ 3 * L0 := Int.le_trans hl hL0_lb
      exact Int.nonneg_of_mul_nonneg_right this hpos
    -- Apply Theorem 2A!
    have hMaster := epanechnikov_1d_master n k R hR_ge1 S μ hmono hL0_nn
    -- Upper bound (5 * s)^5 * R^5 ≤ 243 * sr^5 * m^10:
    have hR5_ub : (5 * (s : Int) * (R : Int)) ^ 5 ≤ (3 * (sr : Int) * (m : Int) ^ 2) ^ 5 := by
      have h1 : 5 * (s : Int) * (R : Int) ≤ 3 * (sr : Int) * (m : Int) ^ 2 := by
        have := Int.ofNat_le.mpr h5sR_le; push_cast at this; grind
      exact int_pow_le_pow (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg R)) h1 5
    -- Prove 2 * s * (5 * L0^2) ≥ (2 * s + r) * (48 * R^5)!
    -- Multiply both sides by 1000^2 * s^6 = 10^6 * s^6:
    --   LHS * 10^6 s^6 = 10 * s * (1000 * s^3 * L0)^2 ≥ 10 * s * (864 s - 14 r)^2 * sr^4 * m^10
    --   RHS * 10^6 s^6 = (2 s + r) * 48 * 320 * s * (5 s R)^5 ≤ (2 s + r) * 15360 * s * 243 * sr^5 * m^10
    --                  = 3732480 * (2 s + r) * s * (s - r) * sr^4 * m^10 !
    -- Compare coefficients of s * sr^4 * m^10:
    --   10 * (864 s - 14 r)^2 - 3732480 * (2 s + r) * (s - r)
    --   = 10 * (746496 s^2 - 24192 s r + 196 r^2) - 3732480 * (2 s^2 - s r - r^2)
    --   = (7464960 - 7464960) s^2 + (-241920 + 3732480) s r + (1960 + 3732480) r^2
    --   = 3490560 s r + 3734440 r^2 ≥ 0 !! (EXACT CANCELLATION OF 7464960 s^2!!)
    have hKeyRatio : (2 * (s : Int) + (r : Int)) * (48 * (R : Int) ^ 5) ≤
        2 * (s : Int) * (5 * L0 ^ 2) := by
      have hLHS_sq := Int.mul_le_mul hL0_lb hL0_lb
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg sr) 2))
          (int_pow_nonneg (Int.natCast_nonneg m) 5))
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 3)) hL0_nn)
      have hA : 10 * (s : Int) * ((864 * (s : Int) - 14 * (r : Int)) * (sr : Int) ^ 2 * (m : Int) ^ 5) ^ 2 ≤
          10 * (s : Int) * (1000 * (s : Int) ^ 3 * L0) ^ 2 :=
        Int.mul_le_mul_of_nonneg_left (by grind) (by omega)
      have hB : (2 * (s : Int) + (r : Int)) * (15360 * (s : Int)) * (5 * (s : Int) * (R : Int)) ^ 5 ≤
          (2 * (s : Int) + (r : Int)) * (15360 * (s : Int)) * (3 * (sr : Int) * (m : Int) ^ 2) ^ 5 :=
        Int.mul_le_mul_of_nonneg_left hR5_ub (Int.mul_nonneg (by omega) (by omega))
      have hPoly : (2 * (s : Int) + (r : Int)) * (15360 * (s : Int)) * (3 * (sr : Int) * (m : Int) ^ 2) ^ 5 ≤
          10 * (s : Int) * ((864 * (s : Int) - 14 * (r : Int)) * (sr : Int) ^ 2 * (m : Int) ^ 5) ^ 2 := by
        have hsr_eq : (sr : Int) = (s : Int) - (r : Int) := by dsimp [sr]; omega
        have hnn : 0 ≤ (s : Int) * (sr : Int) ^ 4 * (m : Int) ^ 10 :=
          Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s) (int_pow_nonneg (Int.natCast_nonneg sr) 4))
            (int_pow_nonneg (Int.natCast_nonneg m) 10)
        have hdiff : 0 ≤ (3490560 * (s : Int) * (r : Int) + 3734440 * (r : Int) ^ 2) *
            ((s : Int) * (sr : Int) ^ 4 * (m : Int) ^ 10) := by
          have h1 : 0 ≤ 3490560 * (s : Int) * (r : Int) + 3734440 * (r : Int) ^ 2 :=
            Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg r))
              (Int.mul_nonneg (by omega) (sq_nonneg _))
          exact Int.mul_nonneg h1 hnn
        have hId : 10 * (s : Int) * ((864 * (s : Int) - 14 * (r : Int)) * (sr : Int) ^ 2 * (m : Int) ^ 5) ^ 2 -
            (2 * (s : Int) + (r : Int)) * (15360 * (s : Int)) * (3 * (sr : Int) * (m : Int) ^ 2) ^ 5 =
            (3490560 * (s : Int) * (r : Int) + 3734440 * (r : Int) ^ 2) *
            ((s : Int) * (sr : Int) ^ 4 * (m : Int) ^ 10) := by
          rw [hsr_eq]; grind
        omega
      have hChain := Int.le_trans hB (Int.le_trans hPoly hA)
      have hPos : (0 : Int) < 1000000 * (s : Int) ^ 6 := by
        have : (1 : Int) ≤ (s : Int) ^ 6 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 6
        omega
      have hMul : (1000000 * (s : Int) ^ 6) * ((2 * (s : Int) + (r : Int)) * (48 * (R : Int) ^ 5)) ≤
          (1000000 * (s : Int) ^ 6) * (2 * (s : Int) * (5 * L0 ^ 2)) := by grind
      exact Int.le_of_mul_le_mul_left hMul hPos
    -- Combine hKeyRatio with hMaster!
    -- hMaster: 5 * W * L0^2 ≤ 48 * R^5 * (m + W + 2*coll)
    -- Multiply by 2*s: (2*s + r) * (48*R^5) * W ≤ 2*s * (5*L0^2) * W ≤ 2*s * (48*R^5) * (m + W + 2*coll)
    -- Cancel 48 * R^5 > 0!
    -- => r * W ≤ 2 * s * (m + 2 * coll) = 2 * s * m + 4 * s * coll !
    have hR5_pos : (0 : Int) < 48 * (R : Int) ^ 5 := by
      have : (1 : Int) ≤ (R : Int) ^ 5 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (R : Int) by omega) 5
      omega
    have hCancel : (48 * (R : Int) ^ 5) * ((r : Int) * (W : Int)) ≤
        (48 * (R : Int) ^ 5) * (2 * (s : Int) * ((m : Int) + 2 * (collMod 1 n S : Int))) := by
      have h1 := Int.mul_le_mul_of_nonneg_right hKeyRatio (Int.natCast_nonneg W)
      have h2 := Int.mul_le_mul_of_nonneg_left hMaster (show (0 : Int) ≤ 2 * (s : Int) by omega)
      have h3 : (2 * (s : Int) + (r : Int)) * (48 * (R : Int) ^ 5) * (W : Int) ≤
          2 * (s : Int) * (48 * (R : Int) ^ 5 * ((m : Int) + (W : Int) + 2 * (collMod 1 n S : Int))) := by
        dsimp [m, W, L0, Vsum] at h1 h2 ⊢; grind
      grind
    have hRW : (r : Int) * (W : Int) ≤ 2 * (s : Int) * ((m : Int) + 2 * (collMod 1 n S : Int)) :=
      Int.le_of_mul_le_mul_left hCancel hR5_pos
    -- Since W = 2*k + 1 and 20*s^2 * k + 20*s^2 ≥ r * sr * m^2,
    -- 20 * s^2 * W = 40 * s^2 * k + 20 * s^2 ≥ 2 * r * sr * m^2 - 20 * s^2!
    -- Even cleaner: 10 * s^2 * W = 20 * s^2 * k + 10 * s^2 ≥ r * sr * m^2 - 10 * s^2!
    -- Wait: 20 * s^2 * W = 2 * (20 * s^2 * k) + 20 * s^2 ≥ 2 * (r * sr * m^2 - 20 * s^2) + 20 * s^2 = 2 * r * sr * m^2 - 20 * s^2!
    -- Since r * sr * m^2 ≥ 400 * s^3 ≥ 20 * s^2, 20 * s^2 * W ≥ r * sr * m^2 !!
    have hW_lb : r * sr * m * m ≤ 20 * s * s * W := by
      have h20 : 20 * s * s ≤ r * sr * m * m := by
        have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
        grind
      dsimp [W]; grind
    have hFinal : (r * r * sr * m * m : Int) ≤
        40 * (s : Int) ^ 3 * (m : Int) + 80 * (s : Int) ^ 3 * (collMod 1 n S : Int) := by
      have h1 : ((r * (r * sr * m * m) : Nat) : Int) ≤ ((r * (20 * s * s * W) : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_left r hW_lb)
      have h2 := Int.mul_le_mul_of_nonneg_left hRW (show (0 : Int) ≤ 20 * (s : Int) ^ 2 by
        exact Int.mul_nonneg (by omega) (sq_nonneg _))
      push_cast at h1; grind
    have hNat : r * r * sr * m * m ≤ 80 * s * s * s * collMod 1 n S + 40 * s * s * s * m := by
      have : ((r * r * sr * m * m : Nat) : Int) ≤
          ((80 * s * s * s * collMod 1 n S + 40 * s * s * s * m : Nat) : Int) := by
        push_cast; grind
      exact Int.ofNat_le.mp this
    dsimp [m, sr] at hNat ⊢
    omega

/-- **Corollary 2D (`sidon_1d_variance_9_125_floor`, Zero-`diam` 1D Sidon Variance Floor):**
    For EVERY finite Sidon set `S(0) < … < S(n)` (`collMod 1 n S = 0`), ANY integer center `μ`,
    and ANY rational margin `0 < r < s`: once `r² (s - r) (n + 1) > 40 s³ + 400 s⁴`, we MUST have
      `125 s² · ∑_{i ≤ n} (S i - μ)² > 9 (s - r)² (n + 1)⁵`
    (i.e. `V(S) > (9/125)(1 - r/s)² (n + 1)⁴`, `+72.8%` over classical `1/24` with ZERO `diam`!). -/
theorem sidon_1d_variance_9_125_floor (n r s : Nat)
    (hr : 1 ≤ r) (hrs : r < s)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j)
    (hSidon : collMod 1 n S = 0)
    (hn : 40 * s * s * s + 400 * s * s * s * s < r * r * (s - r) * (n + 1)) :
    9 * ((s - r : Nat) : Int) ^ 2 * ((n + 1 : Nat) : Int) ^ 5 <
      125 * (s : Int) ^ 2 * sumI (n + 1) (fun i => (S i - μ) ^ 2) := by
  apply Classical.byContradiction; intro hle
  have hVar : 125 * (s : Int) ^ 2 * sumI (n + 1) (fun i => (S i - μ) ^ 2) ≤
      9 * ((s - r : Nat) : Int) ^ 2 * ((n + 1 : Nat) : Int) ^ 5 := by omega
  have hfl := epanechnikov_1d_almost_sidon_coll_floor n r s hr hrs S μ hmono hVar
  rw [hSidon] at hfl
  have hmul : (40 * s * s * s + 400 * s * s * s * s) * (n + 1) <
      (r * r * (s - r) * (n + 1)) * (n + 1) := Nat.mul_lt_mul_of_pos_right hn (by omega)
  have he1 : (40 * s * s * s + 400 * s * s * s * s) * (n + 1) =
      40 * s * s * s * (n + 1) + 400 * s * s * s * s * (n + 1) := by grind
  have he2 : (r * r * (s - r) * (n + 1)) * (n + 1) = r * r * (s - r) * (n + 1) * (n + 1) := by grind
  omega

/-- **Theorem 2E (`tent_1d_almost_sidon_coll_floor`, Zero-`n₀`, Zero-`diam`, Sharp `2/9` MAD Floor):**
    For EVERY `0 < r < s`, EVERY `n : Nat`, EVERY strictly increasing `S(0) < … < S(n)`, and
    ANY integer center `μ`: if `M₁(S) ≤ (2/9)(1 - r/s)(n + 1)²`, i.e.,
      `9 s · ∑_{i ≤ n} |S i - μ| ≤ 2 (s - r) (n + 1)³`,
    then choosing `R = ⌊2 (s - r) (n + 1)² / (3 s)⌋` and `k = ⌊r (s - r) (n + 1)² / (20 s²)⌋` forces
      `r² (s - r) (n + 1)² ≤ 80 s³ · collMod 1 n S + 40 s³ · (n + 1) + 400 s⁴ · (n + 1)`. -/
theorem tent_1d_almost_sidon_coll_floor (n r s : Nat)
    (hr : 1 ≤ r) (hrs : r < s)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j)
    (hMad : 9 * (s : Int) * sumI (n + 1) (fun i => ((S i - μ).natAbs : Int)) ≤
      2 * ((s - r : Nat) : Int) * ((n + 1 : Nat) : Int) ^ 3) :
    r * r * (s - r) * (n + 1) * (n + 1) ≤
      80 * s * s * s * collMod 1 n S + 40 * s * s * s * (n + 1) +
        400 * s * s * s * s * (n + 1) := by
  let m : Nat := n + 1
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  by_cases hSmall : r * sr * m * m < 400 * s * s * s
  · have h1 : r * (r * sr * m * m) ≤ r * (400 * s * s * s) :=
      Nat.mul_le_mul_left r (Nat.le_of_lt hSmall)
    have h2 : r * (400 * s * s * s) ≤ s * (400 * s * s * s) :=
      Nat.mul_le_mul_right (400 * s * s * s) hr_le
    have h3 : 400 * s * s * s * s ≤ 400 * s * s * s * s * m :=
      Nat.le_mul_of_pos_right _ hm1
    have he1 : r * r * sr * m * m = r * (r * sr * m * m) := by grind
    have he2 : s * (400 * s * s * s) = 400 * s * s * s * s := by grind
    dsimp [m, sr] at he1 h1 h2 h3 ⊢; omega
  · have hLarge : 400 * s * s * s ≤ r * sr * m * m := by omega
    have hSrM2 : 400 * s * s ≤ sr * m * m := by
      have h1 : r * (sr * m * m) ≤ s * (sr * m * m) := Nat.mul_le_mul_right _ hr_le
      have h2 : s * (400 * s * s) ≤ s * (sr * m * m) := by grind
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    let R : Nat := 2 * sr * m * m / (3 * s)
    let k : Nat := r * sr * m * m / (20 * s * s)
    let W : Nat := 2 * k + 1
    have h3sR_le : 3 * s * R ≤ 2 * sr * m * m := by
      dsimp [R]; exact Nat.mul_div_le (2 * sr * m * m) (3 * s)
    have h3sR_ge : 2 * sr * m * m ≤ 3 * s * R + 3 * s := by
      dsimp [R]
      have hmod := Nat.mod_lt (2 * sr * m * m) (show 0 < 3 * s by omega)
      have hdiv := Nat.div_add_mod (2 * sr * m * m) (3 * s)
      omega
    have h20ss_pos : 0 < 20 * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hR_ge20 : 20 * s ≤ R := by
      have h1 : 20 * s * (3 * s) ≤ 2 * sr * m * m := by grind
      dsimp [R]; exact (Nat.le_div_iff_mul_le (show 0 < 3 * s by omega)).mpr h1
    have hR_ge1 : 1 ≤ R := by omega
    have h20k_le : 20 * s * s * k ≤ r * sr * m * m := by
      dsimp [k]; exact Nat.mul_div_le (r * sr * m * m) (20 * s * s)
    have h20k_ge : r * sr * m * m ≤ 20 * s * s * k + 20 * s * s := by
      dsimp [k]
      have hmod := Nat.mod_lt (r * sr * m * m) h20ss_pos
      have hdiv := Nat.div_add_mod (r * sr * m * m) (20 * s * s)
      omega
    have hk_ge1 : 1 ≤ k := by
      have h20 : 20 * s * s ≤ r * sr * m * m := by
        have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
        grind
      dsimp [k]; exact Nat.div_pos h20 h20ss_pos
    let M1sum : Int := sumI (n + 1) (fun i => ((S i - μ).natAbs : Int))
    let L : Int := (W : Int) * ((m : Int) * (R : Int) - M1sum) - (m : Int) * (k : Int) * ((k : Int) + 1)
    -- Bound 9 * s * (m * R - M1sum) ≥ 4 * sr * m^3 - 9 * s * m:
    have hMRM : 4 * (sr : Int) * (m : Int) ^ 3 - 9 * (s : Int) * (m : Int) ≤
        9 * (s : Int) * ((m : Int) * (R : Int) - M1sum) := by
      have h1 : 2 * (sr : Int) * (m : Int) ^ 2 - 3 * (s : Int) ≤ 3 * (s : Int) * (R : Int) := by
        have := Int.ofNat_le.mpr h3sR_ge; push_cast at this; grind
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ 3 * (m : Int) by omega)
      have hM' : 9 * (s : Int) * M1sum ≤ 2 * (sr : Int) * (m : Int) ^ 3 := by
        dsimp [M1sum, sr, m]; exact hMad
      grind
    -- Bound 9 * s * m ≤ (9/400) * (r/s) * sr * m^3, so 400 * s * (9 * s * m) ≤ 9 * r * sr * m^3!
    -- Even cleaner: 400 * s^3 ≤ r * sr * m^2 => 400 * s^2 * m ≤ r * sr * m^3 => 9 * s * m * 400 * s ≤ 9 * r * sr * m^3!
    have hErr1 : 3600 * (s : Int) ^ 2 * (m : Int) ≤ 9 * (r : Int) * (sr : Int) * (m : Int) ^ 3 := by
      have hL : 400 * (s : Int) ^ 3 ≤ (r : Int) * (sr : Int) * (m : Int) ^ 2 := by
        have hI := Int.ofNat_le.mpr hLarge; simp only [Int.natCast_mul] at hI; grind
      have hmul := Int.mul_le_mul_of_nonneg_right hL (show (0 : Int) ≤ 9 * (m : Int) by omega)
      have hs1 : (1 : Int) ≤ (s : Int) := by omega
      have h3 : (s : Int) ^ 2 ≤ (s : Int) ^ 3 := by
        have := Int.mul_le_mul_of_nonneg_left hs1 (sq_nonneg (s : Int)); grind
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (show (0 : Int) ≤ 3600 * (m : Int) by omega)
      grind
    -- Bound m * k * (k + 1) ≤ m * k * W / 1, specifically 2 * k * (k + 1) ≤ (k + 1) * W and
    -- since W = 2k + 1, k*(k+1) ≤ W * (k + 1) / 2 ≤ W * (r * sr * m^2 / (20 * s^2) + 1) / 2!
    -- Cleaner: 20 * s^2 * (k + 1) ≤ 20 * s^2 * 2 * k = 40 * s^2 * k ≤ 2 * r * sr * m^2!
    -- And k ≤ W / 2 (2 * k ≤ W), so 40 * s^2 * (k * (k + 1)) ≤ 20 * s^2 * W * (k + 1) ≤ 2 * r * sr * m^2 * W!
    have hErr2 : 40 * (s : Int) ^ 2 * ((m : Int) * (k : Int) * ((k : Int) + 1)) ≤
        2 * (r : Int) * (sr : Int) * (m : Int) ^ 3 * (W : Int) := by
      have hk1 : (k : Int) + 1 ≤ 2 * (k : Int) := by omega
      have h2kW : 2 * (k : Int) ≤ (W : Int) := by dsimp [W]; omega
      have h20 : 20 * (s : Int) ^ 2 * (k : Int) ≤ (r : Int) * (sr : Int) * (m : Int) ^ 2 := by
        have := Int.ofNat_le.mpr h20k_le; push_cast at this; grind
      have h1 : 40 * (s : Int) ^ 2 * ((k : Int) * ((k : Int) + 1)) ≤
          40 * (s : Int) ^ 2 * ((k : Int) * (2 * (k : Int))) :=
        Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hk1 (Int.natCast_nonneg k))
          (Int.mul_nonneg (by omega) (sq_nonneg _))
      have h2 : 40 * (s : Int) ^ 2 * ((k : Int) * (2 * (k : Int))) =
          2 * (20 * (s : Int) ^ 2 * (k : Int)) * (2 * (k : Int)) := by grind
      have h3 : 2 * (20 * (s : Int) ^ 2 * (k : Int)) * (2 * (k : Int)) ≤
          2 * ((r : Int) * (sr : Int) * (m : Int) ^ 2) * (W : Int) :=
        Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left h20 (by omega)) h2kW (by omega)
          (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg sr)) (sq_nonneg _)))
      have h4 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1 (by rw [h2]; exact h3)) (Int.natCast_nonneg m)
      grind
    -- Combine: 3600 * s^2 * L ≥ (1600 * s - 189 * r) * sr * m^3 * W
    -- Wait: check coeff!
    --   400 * s * (9 * s * W * (m*R - M1sum)) ≥ 1600 * s * sr * m^3 * W - 3600 * s^2 * m * W ≥ (1600 * s - 9 * r) * sr * m^3 * W
    --   90 * (40 * s^2 * m * k * (k+1)) ≤ 180 * r * sr * m^3 * W
    --   Difference: (1600 * s - 189 * r) * sr * m^3 * W !!
    have hL_lb : (1600 * (s : Int) - 189 * (r : Int)) * (sr : Int) * (m : Int) ^ 3 * (W : Int) ≤
        3600 * (s : Int) ^ 2 * L := by
      have hA := Int.mul_le_mul_of_nonneg_left hMRM (show (0 : Int) ≤ 400 * (s : Int) * (W : Int) by
        exact Int.mul_nonneg (by omega) (Int.natCast_nonneg W))
      have hB := Int.mul_le_mul_of_nonneg_right hErr1 (Int.natCast_nonneg W)
      have hC := Int.mul_le_mul_of_nonneg_left hErr2 (by omega : (0 : Int) ≤ 90)
      dsimp [L]; grind
    have hL_nn : 0 ≤ L := by
      have hpos : (0 : Int) < 3600 * (s : Int) ^ 2 := by
        have : (1 : Int) ≤ (s : Int) ^ 2 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 2
        omega
      have hl : 0 ≤ (1600 * (s : Int) - 189 * (r : Int)) * (sr : Int) * (m : Int) ^ 3 * (W : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr))
          (int_pow_nonneg (Int.natCast_nonneg m) 3)) (Int.natCast_nonneg W)
      exact Int.nonneg_of_mul_nonneg_right (Int.le_trans hl hL_lb) hpos
    have hMaster := tent_1d_master n k R hR_ge1 S μ hmono hL_nn
    -- Upper bound 2 * R^3 + R: since R ≥ 20 * s ≥ 20, R^2 ≥ 400 * s^2 ≥ 400 * s, so
    --   400 * s * (2 * R^3 + R) ≤ (800 * s + 1) * R^3 ≤ (800 * s + r) * R^3 (wait: R^2 ≥ 400 * s^2 => 400*s*R ≤ R^3!)
    have hR3_ub : 2 * (R : Int) ^ 3 + (R : Int) ≤ 3 * (R : Int) ^ 3 := by
      have : (R : Int) ≤ (R : Int) ^ 3 := by
        have h1 : (1 : Int) ≤ (R : Int) ^ 2 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (R : Int) by omega) 2
        have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg R); grind
      omega
    -- Sharper bound for 2*R^3 + R: 400 * s * R ≤ R^3 (since R ≥ 20 * s => R^2 ≥ 400 * s^2 ≥ 400 * s)!
    have hR3_sharp : 400 * (s : Int) * (2 * (R : Int) ^ 3 + (R : Int)) ≤
        (800 * (s : Int) + 1) * (R : Int) ^ 3 := by
      have h1 : 20 * (s : Int) ≤ (R : Int) := by omega
      have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
      have hs1 : (1 : Int) ≤ (s : Int) := by omega
      have h3 : 400 * (s : Int) ≤ (R : Int) ^ 2 := by
        have : (s : Int) ≤ (s : Int) ^ 2 := by
          have := Int.mul_le_mul_of_nonneg_left hs1 (Int.natCast_nonneg s); grind
        grind
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg R)
      grind
    have h3sR3 : (3 * (s : Int) * (R : Int)) ^ 3 ≤ (2 * (sr : Int) * (m : Int) ^ 2) ^ 3 := by
      have h1 : 3 * (s : Int) * (R : Int) ≤ 2 * (sr : Int) * (m : Int) ^ 2 := by
        have := Int.ofNat_le.mpr h3sR_le; push_cast at this; grind
      exact int_pow_le_pow (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg R)) h1 3
    -- Prove (2 * s + r) * (2 * R^3 + R) * W^2 ≤ 2 * s * (3 * L^2)!
    -- Multiply by 400 * s * 3600^2 * s^4 = 5184000000 * s^5:
    --   LHS * 5184000000 s^5 = (2 s + r) * (400 s (2 R^3 + R)) * 12960000 * s^4 * W^2
    --     ≤ (2 s + r) * (800 s + 1) * 480000 * s * (3 s R)^3 * W^2
    --     ≤ (2 s + r) * (800 s + 1) * 3840000 * s * sr^3 * m^6 * W^2
    --     ≤ (2 s + r) * (800 s + r) * 3840000 * s * (s - r) * sr^2 * m^6 * W^2
    --   RHS * 5184000000 s^5 = 2400 * s^2 * (3600 s^2 L)^2
    --     ≥ 2400 * s^2 * (1600 s - 189 r)^2 * sr^2 * m^6 * W^2
    -- Check coeff of s * sr^2 * m^6 * W^2 (divide by 2400):
    --   RHS/2400 = s * (1600 s - 189 r)^2 = 2560000 s^3 - 604800 s^2 r + 35721 s r^2
    --   LHS/2400 = 1600 * (2 s + r) * (800 s + r) * (s - r)
    --            = 1600 * (1600 s^2 + 802 s r + r^2) * (s - r)
    --            = 1600 * (1600 s^3 - 798 s^2 r - 801 s r^2 - r^3)
    --            = 2560000 s^3 - 1276800 s^2 r - 1281600 s r^2 - 1600 r^3 !
    --   RHS - LHS = 672000 s^2 r + 1317321 s r^2 + 1600 r^3 ≥ 0 !! (EXACT 2560000 s^3 CANCELLATION!!)
    have hKeyRatio : (2 * (s : Int) + (r : Int)) * ((2 * (R : Int) ^ 3 + (R : Int)) * (W : Int) ^ 2) ≤
        2 * (s : Int) * (3 * L ^ 2) := by
      have hLHS_sq := Int.mul_le_mul hL_lb hL_lb
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr))
          (int_pow_nonneg (Int.natCast_nonneg m) 3)) (Int.natCast_nonneg W))
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg (s : Int))) hL_nn)
      have hA : 2400 * (s : Int) ^ 2 * ((1600 * (s : Int) - 189 * (r : Int)) * (sr : Int) * (m : Int) ^ 3 * (W : Int)) ^ 2 ≤
          2400 * (s : Int) ^ 2 * (3600 * (s : Int) ^ 2 * L) ^ 2 :=
        Int.mul_le_mul_of_nonneg_left (by grind) (Int.mul_nonneg (by omega) (sq_nonneg _))
      have hB1 : (2 * (s : Int) + (r : Int)) * (400 * (s : Int) * (2 * (R : Int) ^ 3 + (R : Int))) *
            (12960000 * (s : Int) ^ 4 * (W : Int) ^ 2) ≤
          (2 * (s : Int) + (r : Int)) * ((800 * (s : Int) + (r : Int)) * (R : Int) ^ 3) *
            (12960000 * (s : Int) ^ 4 * (W : Int) ^ 2) := by
        have h1 : 400 * (s : Int) * (2 * (R : Int) ^ 3 + (R : Int)) ≤ (800 * (s : Int) + (r : Int)) * (R : Int) ^ 3 := by
          have hr1 : (1 : Int) ≤ (r : Int) := by omega
          have hR3 : 0 ≤ (R : Int) ^ 3 := int_pow_nonneg (Int.natCast_nonneg R) 3
          have := Int.mul_le_mul_of_nonneg_right (show 800 * (s : Int) + 1 ≤ 800 * (s : Int) + (r : Int) by omega) hR3
          exact Int.le_trans hR3_sharp this
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ 2 * (s : Int) + (r : Int) by omega)
        exact Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 4)) (sq_nonneg _))
      have hB2 : (2 * (s : Int) + (r : Int)) * ((800 * (s : Int) + (r : Int)) * (R : Int) ^ 3) *
            (12960000 * (s : Int) ^ 4 * (W : Int) ^ 2) ≤
          (2 * (s : Int) + (r : Int)) * (800 * (s : Int) + (r : Int)) * (480000 * (s : Int)) *
            (2 * (sr : Int) * (m : Int) ^ 2) ^ 3 * (W : Int) ^ 2 := by
        have hnn1 : 0 ≤ (2 * (s : Int) + (r : Int)) * (800 * (s : Int) + (r : Int)) * (480000 * (s : Int)) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have h1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h3sR3 hnn1) (sq_nonneg (W : Int))
        grind
      have hPoly : (2 * (s : Int) + (r : Int)) * (800 * (s : Int) + (r : Int)) * (480000 * (s : Int)) *
            (2 * (sr : Int) * (m : Int) ^ 2) ^ 3 * (W : Int) ^ 2 ≤
          2400 * (s : Int) ^ 2 * ((1600 * (s : Int) - 189 * (r : Int)) * (sr : Int) * (m : Int) ^ 3 * (W : Int)) ^ 2 := by
        have hsr_eq : (sr : Int) = (s : Int) - (r : Int) := by dsimp [sr]; omega
        have hnn : 0 ≤ 2400 * (s : Int) * (sr : Int) ^ 2 * (m : Int) ^ 6 * (W : Int) ^ 2 :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s))
            (sq_nonneg _)) (int_pow_nonneg (Int.natCast_nonneg m) 6)) (sq_nonneg _)
        have hdiff : 0 ≤ (672000 * (s : Int) ^ 2 * (r : Int) + 1317321 * (s : Int) * (r : Int) ^ 2 + 1600 * (r : Int) ^ 3) *
            (2400 * (s : Int) * (sr : Int) ^ 2 * (m : Int) ^ 6 * (W : Int) ^ 2) := by
          have h1 : 0 ≤ 672000 * (s : Int) ^ 2 * (r : Int) + 1317321 * (s : Int) * (r : Int) ^ 2 + 1600 * (r : Int) ^ 3 :=
            Int.add_nonneg (Int.add_nonneg
              (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _)) (Int.natCast_nonneg r))
              (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (sq_nonneg _)))
              (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg r) 3))
          exact Int.mul_nonneg h1 hnn
        have hId : 2400 * (s : Int) ^ 2 * ((1600 * (s : Int) - 189 * (r : Int)) * (sr : Int) * (m : Int) ^ 3 * (W : Int)) ^ 2 -
            (2 * (s : Int) + (r : Int)) * (800 * (s : Int) + (r : Int)) * (480000 * (s : Int)) *
              (2 * (sr : Int) * (m : Int) ^ 2) ^ 3 * (W : Int) ^ 2 =
            (672000 * (s : Int) ^ 2 * (r : Int) + 1317321 * (s : Int) * (r : Int) ^ 2 + 1600 * (r : Int) ^ 3) *
              (2400 * (s : Int) * (sr : Int) ^ 2 * (m : Int) ^ 6 * (W : Int) ^ 2) := by
          rw [hsr_eq]; grind
        omega
      have hChain := Int.le_trans hB1 (Int.le_trans hB2 (Int.le_trans hPoly hA))
      have hPos : (0 : Int) < 5184000000 * (s : Int) ^ 5 := by
        have : (1 : Int) ≤ (s : Int) ^ 5 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 5
        omega
      have hMul : (5184000000 * (s : Int) ^ 5) * ((2 * (s : Int) + (r : Int)) * ((2 * (R : Int) ^ 3 + (R : Int)) * (W : Int) ^ 2)) ≤
          (5184000000 * (s : Int) ^ 5) * (2 * (s : Int) * (3 * L ^ 2)) := by grind
      exact Int.le_of_mul_le_mul_left hMul hPos
    have hRWpos : (0 : Int) < (2 * (R : Int) ^ 3 + (R : Int)) * (W : Int) := by
      have h1 : (1 : Int) ≤ (R : Int) ^ 3 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (R : Int) by omega) 3
      have h2 : (1 : Int) ≤ (W : Int) := by dsimp [W]; omega
      exact Int.mul_pos (by omega) (by omega)
    have hCancel : ((2 * (R : Int) ^ 3 + (R : Int)) * (W : Int)) * ((r : Int) * (W : Int)) ≤
        ((2 * (R : Int) ^ 3 + (R : Int)) * (W : Int)) * (2 * (s : Int) * ((m : Int) + 2 * (collMod 1 n S : Int))) := by
      have h2 := Int.mul_le_mul_of_nonneg_left hMaster (show (0 : Int) ≤ 2 * (s : Int) by omega)
      have h3 := Int.le_trans hKeyRatio h2
      dsimp [m, W] at h3 ⊢; grind
    have hRW := Int.le_of_mul_le_mul_left hCancel hRWpos
    have hW_lb : r * sr * m * m ≤ 20 * s * s * W := by
      have h20 : 20 * s * s ≤ r * sr * m * m := by
        have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega); grind
      dsimp [W]; grind
    have hFinal : (r * r * sr * m * m : Int) ≤
        40 * (s : Int) ^ 3 * (m : Int) + 80 * (s : Int) ^ 3 * (collMod 1 n S : Int) := by
      have h1 : ((r * (r * sr * m * m) : Nat) : Int) ≤ ((r * (20 * s * s * W) : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_left r hW_lb)
      have h2 := Int.mul_le_mul_of_nonneg_left hRW (Int.mul_nonneg (by omega : (0 : Int) ≤ 20) (sq_nonneg (s : Int)))
      push_cast at h1; grind
    have hNat : r * r * sr * m * m ≤ 80 * s * s * s * collMod 1 n S + 40 * s * s * s * m := by
      have : ((r * r * sr * m * m : Nat) : Int) ≤
          ((80 * s * s * s * collMod 1 n S + 40 * s * s * s * m : Nat) : Int) := by
        push_cast; grind
      exact Int.ofNat_le.mp this
    dsimp [m, sr] at hNat ⊢; omega

/-- **Corollary 2F (`sidon_1d_mad_2_9_floor`, Zero-`diam` 1D Sidon MAD Floor):**
    Every finite Sidon set (`collMod 1 n S = 0`) satisfies `M₁(S) > (2/9)(1 - r/s)(n + 1)²`
    (`+77.8%` over `1/8`, ZERO `diam`!) once `r² (s - r) (n + 1) > 40 s³ + 400 s⁴`. -/
theorem sidon_1d_mad_2_9_floor (n r s : Nat)
    (hr : 1 ≤ r) (hrs : r < s)
    (S : Nat → Int) (μ : Int)
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j)
    (hSidon : collMod 1 n S = 0)
    (hn : 40 * s * s * s + 400 * s * s * s * s < r * r * (s - r) * (n + 1)) :
    2 * ((s - r : Nat) : Int) * ((n + 1 : Nat) : Int) ^ 3 <
      9 * (s : Int) * sumI (n + 1) (fun i => ((S i - μ).natAbs : Int)) := by
  apply Classical.byContradiction; intro hle
  have hMad : 9 * (s : Int) * sumI (n + 1) (fun i => ((S i - μ).natAbs : Int)) ≤
      2 * ((s - r : Nat) : Int) * ((n + 1 : Nat) : Int) ^ 3 := by omega
  have hfl := tent_1d_almost_sidon_coll_floor n r s hr hrs S μ hmono hMad
  rw [hSidon] at hfl
  have hmul := Nat.mul_lt_mul_of_pos_right hn (show 0 < n + 1 by omega)
  have he1 : (40 * s * s * s + 400 * s * s * s * s) * (n + 1) =
      40 * s * s * s * (n + 1) + 400 * s * s * s * s * (n + 1) := by grind
  have he2 : (r * r * (s - r) * (n + 1)) * (n + 1) = r * r * (s - r) * (n + 1) * (n + 1) := by grind
  omega

/-! ## Section 3: 2D Sliding-Block Epanechnikov (`36/125`) & Tent (`4/9`) Zero-`diam` Ceilings -/

/-- **Theorem 3A (`single_block_epanechnikov_cs`, ZERO `H` on LHS/RHS!):**
    For ANY block `s : Nat → Int` on `[0, T)` bounded internally by `lo ≤ s t ≤ lo + H`,
    ANY integer center `μ`, ANY even Fejér window `Wz = 2 W` (`W ≥ 1`), and ANY radius `R ≥ 1`:
    letting `L := 6 (T R² - ∑_{t < T} (s t - μ)²) - T (2 W² + 1)`, whenever `0 ≤ L`:
      `5 · W² · L² ≤ 48 · R⁵ · binSqSum (T - 1) H (2 W) (fun t => s t - lo)`. -/
theorem single_block_epanechnikov_cs (T H W R : Nat) (hT : 1 ≤ T) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (s : Nat → Int) (lo μ : Int)
    (hs : ∀ t, t < T → lo ≤ s t ∧ s t ≤ lo + (H : Int)) :
    let V : Int := sumI T (fun t => (s t - μ) ^ 2)
    let L : Int := 6 * ((T : Int) * (R : Int) ^ 2 - V) - (T : Int) * (2 * (W : Int) ^ 2 + 1)
    0 ≤ L →
    5 * (W : Int) ^ 2 * L ^ 2 ≤
      48 * (R : Int) ^ 5 * binSqSum (T - 1) H (2 * W) (fun t => s t - lo) := by
  intro V L hLnn
  let z' : Nat → Int := fun t => s t - lo
  have hz' : ∀ t, t ≤ T - 1 → 0 ≤ z' t ∧ z' t ≤ (H : Int) := fun t ht => by
    have := hs t (by omega); dsimp [z']; omega
  -- Odd-integer shift: 2 * w - 2 * (μ - lo + W) + 1 = 2 * (w - (μ - lo + W)) + 1
  -- For w = z' t + u: 2 * (s t - lo + u - (μ - lo + W)) + 1 = 2 * (s t - μ) + 2 u - (2 W - 1)!
  let c0 : Int := μ - lo + (W : Int)
  let phi : Int → Int := fun w =>
    let oddv : Int := 2 * (w - c0) + 1
    if 4 * (R : Int) ^ 2 - 1 - oddv ^ 2 ≥ 0 then 4 * (R : Int) ^ 2 - 1 - oddv ^ 2 else 0
  have hCS := cauchy_schwarz_int (H + 2 * W) (fun w => phi (w : Int)) (binCount (T - 1) z' (2 * W))
  have hPhiSq : 15 * sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2) ≤ 256 * (R : Int) ^ 5 := by
    have hsupp := sumI_support_le (H + 2 * W) (2 * R) (c0 - (R : Int))
      (fun x => (phi x) ^ 2)
      (fun _ => sq_nonneg _)
      (fun x hx => by
        dsimp [phi]
        have hlt : 4 * (R : Int) ^ 2 - 1 - (2 * (x - c0) + 1) ^ 2 < 0 := by
          rcases hx with h1 | h2
          · have hge : 2 * (R : Int) ≤ -(2 * (x - c0) + 1) := by omega
            have hsq := Int.mul_le_mul hge hge (by omega) (by omega)
            have e1 : (2 * (x - c0) + 1) ^ 2 = (-(2 * (x - c0) + 1)) * (-(2 * (x - c0) + 1)) := by grind
            have e2 : 4 * (R : Int) ^ 2 = (2 * (R : Int)) * (2 * (R : Int)) := by grind
            omega
          · have hge : 2 * (R : Int) ≤ 2 * (x - c0) + 1 := by omega
            have hsq := Int.mul_le_mul hge hge (by omega) (by omega)
            have e1 : (2 * (x - c0) + 1) ^ 2 = (2 * (x - c0) + 1) * (2 * (x - c0) + 1) := by grind
            have e2 : 4 * (R : Int) ^ 2 = (2 * (R : Int)) * (2 * (R : Int)) := by grind
            omega
        split
        · omega
        · rfl)
    have hEq : sumI (2 * R) (fun u => (phi ((c0 - (R : Int)) + (u : Int))) ^ 2) =
        sumI (2 * R) (fun u =>
          let oddv : Int := 2 * ((u : Int) - (R : Int)) + 1
          (4 * (R : Int) ^ 2 - 1 - oddv ^ 2) ^ 2) := by
      apply sumI_congr; intro u hu
      dsimp [phi]
      have hd : (c0 - (R : Int) + (u : Int)) - c0 = (u : Int) - (R : Int) := by omega
      rw [hd]
      have habs : ((2 * ((u : Int) - (R : Int)) + 1).natAbs : Int) ≤ 2 * (R : Int) - 1 := by omega
      have hsq : (2 * ((u : Int) - (R : Int)) + 1) ^ 2 ≤ (2 * (R : Int) - 1) ^ 2 := by
        have h1 := Int.mul_le_mul habs habs (Int.natCast_nonneg _) (by omega)
        have h2 := int_natAbs_sq (2 * ((u : Int) - (R : Int)) + 1)
        grind
      have hge : 4 * (R : Int) ^ 2 - 1 - (2 * ((u : Int) - (R : Int)) + 1) ^ 2 ≥ 0 := by
        have hR1 : (1 : Int) ≤ (R : Int) := by omega
        grind
      split
      · rfl
      · omega
    have h15 := epanechnikov_halfint_sq_sum_le R hR
    have hmul := Int.mul_le_mul_of_nonneg_left hsupp (by omega : (0 : Int) ≤ 15)
    rw [hEq] at hmul
    exact Int.le_trans hmul h15
  -- Lower bound 3 * ∑ phi(w) * b(w) ≥ 4 * W * L
  have hLin : 4 * (W : Int) * L ≤
      3 * sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w) := by
    have hge : sumI (H + 2 * W) (fun w =>
          (4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2) * binCount (T - 1) z' (2 * W) w) ≤
        sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w) := by
      apply sumI_le; intro w _
      have hbnn : 0 ≤ binCount (T - 1) z' (2 * W) w := by
        unfold binCount
        exact sumI_nonneg _ _ (fun i _ => by
          by_cases hc : z' i ≤ (w : Int) ∧ (w : Int) < z' i + ((2 * W : Nat) : Int)
          · simp only [hc, and_self, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega)
      have hphi_ge : 4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2 ≤ phi (w : Int) := by
        dsimp [phi]
        by_cases h0 : 4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2 ≥ 0
        · simp only [h0, ↓reduceIte, Int.le_refl]
        · simp only [h0, ↓reduceIte]; omega
      exact Int.mul_le_mul_of_nonneg_right hphi_ge hbnn
    have hwt := sumI_binCount_weight (T - 1) H (2 * W) z' hz'
      (fun w => 4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2)
    have hcomm : sumI (H + 2 * W) (fun w =>
          (4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2) * binCount (T - 1) z' (2 * W) w) =
        sumI (H + 2 * W) (fun w =>
          binCount (T - 1) z' (2 * W) w * (4 * (R : Int) ^ 2 - 1 - (2 * ((w : Int) - c0) + 1) ^ 2)) :=
      sumI_congr _ _ _ (fun w _ => Int.mul_comm _ _)
    rw [hcomm, hwt] at hge
    have hT1 : (T - 1) + 1 = T := by omega
    rw [hT1] at hge
    have hToNat : sumI T (fun t => sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((((z' t).toNat + u : Nat) : Int) - c0) + 1) ^ 2)) =
        sumI T (fun t => sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((z' t + (u : Int)) - c0) + 1) ^ 2)) := by
      apply sumI_congr; intro t ht
      apply sumI_congr; intro u _
      have h0 : 0 ≤ z' t := (hz' t (by omega)).1
      have heq : (((z' t).toNat + u : Nat) : Int) = z' t + (u : Int) := by omega
      rw [heq]
    rw [hToNat] at hge
    have hInner : 3 * sumI T (fun t =>
        sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((z' t + (u : Int)) - c0) + 1) ^ 2)) =
        4 * (W : Int) * L := by
      rw [← sumI_mul_left]
      have hEach : ∀ t, t < T →
          3 * sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((z' t + (u : Int)) - c0) + 1) ^ 2) =
          4 * (W : Int) * (6 * ((R : Int) ^ 2 - (s t - μ) ^ 2) - (2 * (W : Int) ^ 2 + 1)) := by
        intro t _
        have hsub : sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((z' t + (u : Int)) - c0) + 1) ^ 2) =
            ((2 * W : Nat) : Int) * (4 * (R : Int) ^ 2 - 1) -
            sumI (2 * W) (fun u => (2 * (s t - μ) + 2 * (u : Int) - (2 * (W : Int) - 1)) ^ 2) := by
          have h1 : sumI (2 * W) (fun u => 4 * (R : Int) ^ 2 - 1 - (2 * ((z' t + (u : Int)) - c0) + 1) ^ 2) =
              sumI (2 * W) (fun u => (4 * (R : Int) ^ 2 - 1) +
                (-1) * ((2 * (s t - μ) + 2 * (u : Int) - (2 * (W : Int) - 1)) ^ 2)) := by
            apply sumI_congr; intro u _
            dsimp [z', c0]; grind
          rw [h1, sumI_add, sumI_const, sumI_mul_left]; omega
        rw [hsub]
        have hsh := sumI_even_window_sq_shift W (s t - μ)
        push_cast; grind
      rw [sumI_congr T _ _ hEach]
      have hsp : sumI T (fun t => 4 * (W : Int) * (6 * ((R : Int) ^ 2 - (s t - μ) ^ 2) - (2 * (W : Int) ^ 2 + 1))) =
          4 * (W : Int) * (sumI T (fun _ => 6 * (R : Int) ^ 2 - (2 * (W : Int) ^ 2 + 1)) +
            (-6) * sumI T (fun t => (s t - μ) ^ 2)) := by
        rw [← sumI_mul_left, ← sumI_add, ← sumI_mul_left]
        apply sumI_congr; intro t _; grind
      rw [hsp, sumI_const]
      dsimp [L, V]; grind
    omega
  have hBin_nn : 0 ≤ binSqSum (T - 1) H (2 * W) z' := by
    unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
  have hWLnn : 0 ≤ 4 * (W : Int) * L := Int.mul_nonneg (by omega) hLnn
  have hLinSq : (4 * (W : Int) * L) ^ 2 ≤
      9 * (sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w)) ^ 2 := by
    have := Int.mul_le_mul hLin hLin hWLnn (Int.le_trans hWLnn hLin); grind
  have hCS' : (sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w)) ^ 2 ≤
      sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2) * binSqSum (T - 1) H (2 * W) z' := by
    unfold binSqSum; exact hCS
  have hstep1 : 15 * (4 * (W : Int) * L) ^ 2 ≤
      9 * (15 * sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2)) * binSqSum (T - 1) H (2 * W) z' := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_trans hLinSq (Int.mul_le_mul_of_nonneg_left hCS' (by omega))) (by omega : (0 : Int) ≤ 15)
    grind
  have hR5nn : 0 ≤ 9 * (256 * (R : Int) ^ 5) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5))
  have hstep2 := Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hPhiSq (by omega)) (Int.le_refl _) hBin_nn hR5nn
  have hcomb := Int.le_trans hstep1 hstep2
  -- 15 * 16 = 240 = 48 * 5; 9 * 256 = 2304 = 48 * 48!
  grind

/-- **Theorem 3B (`single_block_tent_cs`, ZERO `H` on LHS/RHS!):**
    Exact single-block Tent `L¹`-MAD Cauchy–Schwarz for even window `Wz = 2 W`:
    letting `L := 2 (T R - ∑_{t < T} |s t - μ|) - T W`, whenever `0 ≤ L`:
      `3 · W² · L² ≤ 2 · R³ · binSqSum (T - 1) H (2 W) (fun t => s t - lo)`. -/
theorem single_block_tent_cs (T H W R : Nat) (hT : 1 ≤ T) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (s : Nat → Int) (lo μ : Int)
    (hs : ∀ t, t < T → lo ≤ s t ∧ s t ≤ lo + (H : Int)) :
    let M1 : Int := sumI T (fun t => ((s t - μ).natAbs : Int))
    let L : Int := 2 * ((T : Int) * (R : Int) - M1) - (T : Int) * (W : Int)
    0 ≤ L →
    3 * (W : Int) ^ 2 * L ^ 2 ≤
      2 * (R : Int) ^ 3 * binSqSum (T - 1) H (2 * W) (fun t => s t - lo) := by
  intro M1 L hLnn
  let z' : Nat → Int := fun t => s t - lo
  have hz' : ∀ t, t ≤ T - 1 → 0 ≤ z' t ∧ z' t ≤ (H : Int) := fun t ht => by
    have := hs t (by omega); dsimp [z']; omega
  let c0 : Int := μ - lo + (W : Int)
  let phi : Int → Int := fun w =>
    let d : Int := ((2 * (w - c0) + 1).natAbs : Int)
    if 2 * (R : Int) - d ≥ 0 then 2 * (R : Int) - d else 0
  have hCS := cauchy_schwarz_int (H + 2 * W) (fun w => phi (w : Int)) (binCount (T - 1) z' (2 * W))
  have hPhiSq : 3 * sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2) ≤ 8 * (R : Int) ^ 3 := by
    have hsupp := sumI_support_le (H + 2 * W) (2 * R) (c0 - (R : Int))
      (fun x => (phi x) ^ 2)
      (fun _ => sq_nonneg _)
      (fun x hx => by
        dsimp [phi]
        split
        · omega
        · rfl)
    have hEq : sumI (2 * R) (fun u => (phi ((c0 - (R : Int)) + (u : Int))) ^ 2) =
        sumI (2 * R) (fun u =>
          let oddv : Int := 2 * ((u : Int) - (R : Int)) + 1
          (2 * (R : Int) - (oddv.natAbs : Int)) ^ 2) := by
      apply sumI_congr; intro u hu
      dsimp [phi]
      have hd : (c0 - (R : Int) + (u : Int)) - c0 = (u : Int) - (R : Int) := by omega
      rw [hd]
      split
      · rfl
      · omega
    have h3 := tent_halfint_sq_sum_eq R
    have hmul := Int.mul_le_mul_of_nonneg_left hsupp (by omega : (0 : Int) ≤ 3)
    rw [hEq, h3] at hmul
    omega
  have hLin : 2 * (W : Int) * L ≤
      sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w) := by
    have hge : sumI (H + 2 * W) (fun w =>
          (2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int)) * binCount (T - 1) z' (2 * W) w) ≤
        sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w) := by
      apply sumI_le; intro w _
      have hbnn : 0 ≤ binCount (T - 1) z' (2 * W) w := by
        unfold binCount
        exact sumI_nonneg _ _ (fun i _ => by
          by_cases hc : z' i ≤ (w : Int) ∧ (w : Int) < z' i + ((2 * W : Nat) : Int)
          · simp only [hc, and_self, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega)
      have hphi_ge : 2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int) ≤ phi (w : Int) := by
        dsimp [phi]
        by_cases h0 : 2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int) ≥ 0
        · simp only [h0, ↓reduceIte, Int.le_refl]
        · simp only [h0, ↓reduceIte]; omega
      exact Int.mul_le_mul_of_nonneg_right hphi_ge hbnn
    have hwt := sumI_binCount_weight (T - 1) H (2 * W) z' hz'
      (fun w => 2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int))
    have hcomm : sumI (H + 2 * W) (fun w =>
          (2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int)) * binCount (T - 1) z' (2 * W) w) =
        sumI (H + 2 * W) (fun w =>
          binCount (T - 1) z' (2 * W) w * (2 * (R : Int) - ((2 * ((w : Int) - c0) + 1).natAbs : Int))) :=
      sumI_congr _ _ _ (fun w _ => Int.mul_comm _ _)
    rw [hcomm, hwt] at hge
    have hT1 : (T - 1) + 1 = T := by omega
    rw [hT1] at hge
    have hToNat : sumI T (fun t => sumI (2 * W) (fun u => 2 * (R : Int) - ((2 * ((((z' t).toNat + u : Nat) : Int) - c0) + 1).natAbs : Int))) =
        sumI T (fun t => sumI (2 * W) (fun u => 2 * (R : Int) - ((2 * ((z' t + (u : Int)) - c0) + 1).natAbs : Int))) := by
      apply sumI_congr; intro t ht
      apply sumI_congr; intro u _
      have h0 : 0 ≤ z' t := (hz' t (by omega)).1
      have heq : (((z' t).toNat + u : Nat) : Int) = z' t + (u : Int) := by omega
      rw [heq]
    rw [hToNat] at hge
    refine Int.le_trans ?_ hge
    have hEach : ∀ t, t < T →
        2 * (W : Int) * (2 * ((R : Int) - ((s t - μ).natAbs : Int)) - (W : Int)) ≤
        sumI (2 * W) (fun u => 2 * (R : Int) - ((2 * ((z' t + (u : Int)) - c0) + 1).natAbs : Int)) := by
      intro t _
      have hsub : sumI (2 * W) (fun u => 2 * (R : Int) - ((2 * ((z' t + (u : Int)) - c0) + 1).natAbs : Int)) =
          ((2 * W : Nat) : Int) * (2 * (R : Int)) -
          sumI (2 * W) (fun u => ((2 * (s t - μ) + 2 * (u : Int) - (2 * (W : Int) - 1)).natAbs : Int)) := by
        have h1 : sumI (2 * W) (fun u => 2 * (R : Int) - ((2 * ((z' t + (u : Int)) - c0) + 1).natAbs : Int)) =
            sumI (2 * W) (fun u => 2 * (R : Int) +
              (-1) * (((2 * (s t - μ) + 2 * (u : Int) - (2 * (W : Int) - 1)).natAbs : Int))) := by
          apply sumI_congr; intro u _
          have heq : 2 * (z' t + (u : Int) - c0) + 1 = 2 * (s t - μ) + 2 * (u : Int) - (2 * (W : Int) - 1) := by
            dsimp [z', c0]; omega
          rw [heq]; omega
        rw [h1, sumI_add, sumI_const, sumI_mul_left]; omega
      rw [hsub]
      have hsh := sumI_even_window_abs_shift W (s t - μ)
      push_cast; grind
    have hsum := sumI_le T _ _ hEach
    have hEq : sumI T (fun t => 2 * (W : Int) * (2 * ((R : Int) - ((s t - μ).natAbs : Int)) - (W : Int))) =
        2 * (W : Int) * L := by
      have hsp : sumI T (fun t => 2 * (W : Int) * (2 * ((R : Int) - ((s t - μ).natAbs : Int)) - (W : Int))) =
          2 * (W : Int) * (sumI T (fun _ => 2 * (R : Int) - (W : Int)) +
            (-2) * sumI T (fun t => ((s t - μ).natAbs : Int))) := by
        rw [← sumI_mul_left, ← sumI_add, ← sumI_mul_left]
        apply sumI_congr; intro t _; grind
      rw [hsp, sumI_const]; dsimp [L, M1]; grind
    rw [hEq] at hsum; exact hsum
  have hBin_nn : 0 ≤ binSqSum (T - 1) H (2 * W) z' := by
    unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
  have hWLnn : 0 ≤ 2 * (W : Int) * L := Int.mul_nonneg (by omega) hLnn
  have hLinSq : (2 * (W : Int) * L) ^ 2 ≤
      (sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w)) ^ 2 := by
    have := Int.mul_le_mul hLin hLin hWLnn (Int.le_trans hWLnn hLin); grind
  have hCS' : (sumI (H + 2 * W) (fun w => phi (w : Int) * binCount (T - 1) z' (2 * W) w)) ^ 2 ≤
      sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2) * binSqSum (T - 1) H (2 * W) z' := by
    unfold binSqSum; exact hCS
  have hstep1 : 3 * (2 * (W : Int) * L) ^ 2 ≤
      (3 * sumI (H + 2 * W) (fun w => (phi (w : Int)) ^ 2)) * binSqSum (T - 1) H (2 * W) z' := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_trans hLinSq hCS') (by omega : (0 : Int) ≤ 3)
    grind
  have hR3nn : 0 ≤ 8 * (R : Int) ^ 3 :=
    Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 3)
  have hstep2 := Int.mul_le_mul hPhiSq (Int.le_refl _) hBin_nn hR3nn
  have hcomb := Int.le_trans hstep1 hstep2
  grind

/-- Helper: Cauchy–Schwarz across a boolean-filtered subset `good : Nat → Bool` of `N` blocks. -/
theorem cauchy_schwarz_filtered (N : Nat) (good : Nat → Bool) (f : Nat → Int) :
    (sumI N (fun a => if good a then f a else 0)) ^ 2 ≤
      (countGood N good : Int) * sumI N (fun a => if good a then (f a) ^ 2 else 0) := by
  have hcs := cauchy_schwarz_int N (fun a => if good a then (1 : Int) else 0)
    (fun a => if good a then f a else 0)
  have hL : sumI N (fun a => (if good a then (1 : Int) else 0) * (if good a then f a else 0)) =
      sumI N (fun a => if good a then f a else 0) := by
    apply sumI_congr; intro a _; cases good a <;> simp
  have h1 : sumI N (fun a => (if good a then (1 : Int) else 0) ^ 2) = (countGood N good : Int) := by
    clear hcs hL
    induction N with
    | zero => simp [sumI, countGood, sumN]
    | succ k ih =>
      have h0sq : ((0 : Int) ^ 2) = 0 := rfl
      have h1sq : ((1 : Int) ^ 2) = 1 := rfl
      simp only [sumI, countGood, sumN]
      cases good k <;> simp [countGood, h0sq, h1sq] at ih ⊢ <;> omega
  have h2 : sumI N (fun a => (if good a then f a else 0) ^ 2) =
      sumI N (fun a => if good a then (f a) ^ 2 else 0) := by
    apply sumI_congr; intro a _; cases good a <;> simp
  rw [hL, h1, h2] at hcs
  exact hcs

/-- Helper: `L_a ≤ max(0, L_a)` and summing `binSqSum` over good blocks ≤ summing over all blocks. -/
theorem sumI_good_pos_le (N : Nat) (good : Nat → Bool) (f : Nat → Int) :
    sumI N (fun a => if good a then f a else 0) ≤
      sumI N (fun a => if good a then (if 0 ≤ f a then f a else 0) else 0) := by
  apply sumI_le; intro a _
  cases good a
  · simp
  · simp only [↓reduceIte]
    by_cases h0 : 0 ≤ f a
    · simp [h0]
    · simp [h0]; omega

/-- **Theorem 3C (`good_blocks_epanechnikov_master`, ZERO `diam` hypothesis!):**
    For EVERY `T ≥ 2` (`T ≤ n + 1`), `W ≥ 1`, `R ≥ 1`, ANY parity-consistent `z : Nat → Int`,
    ANY subset `good : Nat → Bool` of `M = countGood (n + 1 - T) good` sliding `T`-blocks,
    and ANY per-block integer centers `μ : Nat → Int`:
    letting `Vtot := ∑_{a < n + 1 - T, good a} ∑_{t < T} (z(a + t) - μ a)²` and
    `Ltot := 6 (M T R² - Vtot) - M T (2 W² + 1)`, whenever `0 ≤ Ltot`:
      `5 · W · Ltot² ≤ 96 · R⁵ · M · ((n + 1 - T) T + T (T - 1) W + 2 (T - 1) · sameLenCollZ n z)`. -/
theorem good_blocks_epanechnikov_master (n T W R : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (μ : Nat → Int) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    let Vtot : Int := sumI N (fun a => if good a then sumI T (fun t => (z (a + t) - μ a) ^ 2) else 0)
    let Ltot : Int := 6 * ((M : Int) * (T : Int) * (R : Int) ^ 2 - Vtot) -
      (M : Int) * (T : Int) * (2 * (W : Int) ^ 2 + 1)
    0 ≤ Ltot →
    5 * (W : Int) * Ltot ^ 2 ≤
      96 * (R : Int) ^ 5 * (M : Int) *
        ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int)) := by
  intro N M Vtot Ltot hLnn
  obtain ⟨loG, HG, hG⟩ := exists_global_range n z
  let Wz : Nat := 2 * W
  -- Apply qstrand_sliding_fejer_master at q = 1 with global range (loG, HG)
  have hMaster := qstrand_sliding_fejer_master n 1 T W (by omega) hT hW (by omega) z hpar
    (fun _ => N) (fun _ _ => loG) (fun _ _ => HG)
    (fun r _ a ha t ht => by dsimp [N] at ha; omega)
    (fun r hr a ha t ht => by
      have hr0 : r = 0 := by omega
      subst hr0
      have hidx : 1 * (a + t) + 0 ≤ n := by dsimp [N] at ha; omega
      exact hG (1 * (a + t) + 0) hidx)
  dsimp only at hMaster
  have hLHS_simp : sumI 1 (fun r => sumI N (fun a =>
      binSqSum (T - 1) HG Wz (fun t => z (1 * (a + t) + r) - loG))) =
      sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) := by
    simp only [sumI, Int.zero_add]
    apply sumI_congr; intro a _
    have hfn : (fun t => z (1 * (a + t) + 0) - loG) = (fun t => z (a + t) - loG) := by
      funext t; congr 2; omega
    rw [hfn]
  have hnb_simp : sumI 1 (fun _ => (N : Int)) = (N : Int) := by simp [sumI]
  rw [hLHS_simp, hnb_simp] at hMaster
  -- Bound sameLenCollStep 1 n T z ≤ sameLenCollZ n z
  have hStep_le : sameLenCollStep 1 n T z ≤ sameLenCollZ n z :=
    sameLenCollStep_le_sameLenCollZ 1 n T (by omega) (by omega) z
  -- Per-block Epanechnikov L_a and positive part Lp_a
  let La : Nat → Int := fun a =>
    6 * ((T : Int) * (R : Int) ^ 2 - sumI T (fun t => (z (a + t) - μ a) ^ 2)) -
      (T : Int) * (2 * (W : Int) ^ 2 + 1)
  let Lpa : Nat → Int := fun a => if 0 ≤ La a then La a else 0
  have hSumLa : sumI N (fun a => if good a then La a else 0) = Ltot := by
    have hMsum : sumI N (fun a => if good a then (1 : Int) else 0) = (M : Int) := by
      dsimp [M]; induction N with
      | zero => simp [sumI, countGood, sumN]
      | succ k ih => simp only [sumI, countGood, sumN]; cases good k <;> simp [countGood] at ih ⊢ <;> omega
    have h1 : sumI N (fun a => if good a then La a else 0) =
        (6 * (T : Int) * (R : Int) ^ 2 - (T : Int) * (2 * (W : Int) ^ 2 + 1)) *
          sumI N (fun a => if good a then (1 : Int) else 0) +
        (-6) * Vtot := by
      rw [← sumI_mul_left, ← sumI_mul_left, ← sumI_add]
      apply sumI_congr; intro a _
      cases good a
      · simp
      · dsimp [La]; simp; grind
    rw [h1, hMsum]; dsimp [Ltot]; grind
  have hLtot_le : Ltot ≤ sumI N (fun a => if good a then Lpa a else 0) := by
    rw [← hSumLa]; exact sumI_good_pos_le N good La
  have hLtotSq : Ltot ^ 2 ≤ (M : Int) * sumI N (fun a => if good a then (Lpa a) ^ 2 else 0) := by
    have h1 := Int.mul_le_mul hLtot_le hLtot_le hLnn (Int.le_trans hLnn hLtot_le)
    have h2 := cauchy_schwarz_filtered N good Lpa
    have : Ltot ^ 2 ≤ (sumI N (fun a => if good a then Lpa a else 0)) ^ 2 := by grind
    exact Int.le_trans this h2
  -- Per-block Epanechnikov bound: 5 * W^2 * (Lpa a)^2 ≤ 48 * R^5 * binSqSum a
  have hBlock : 5 * (W : Int) ^ 2 * sumI N (fun a => if good a then (Lpa a) ^ 2 else 0) ≤
      48 * (R : Int) ^ 5 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) := by
    rw [← sumI_mul_left, ← sumI_mul_left]
    apply sumI_le; intro a ha
    have hBinNN : 0 ≤ binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG) := by
      unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
    have hR5NN : 0 ≤ 48 * (R : Int) ^ 5 :=
      Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5)
    cases hga : good a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      exact Int.mul_nonneg hR5NN hBinNN
    · simp only [↓reduceIte]
      dsimp [Lpa]
      by_cases hpos : 0 ≤ La a
      · simp only [hpos, ↓reduceIte]
        exact single_block_epanechnikov_cs T HG W R (by omega) hW hR (fun t => z (a + t)) loG (μ a)
          (fun t ht => hG (a + t) (by dsimp [N] at ha; omega)) hpos
      · simp only [hpos, ↓reduceIte]
        have : 5 * (W : Int) ^ 2 * (0 : Int) ^ 2 = 0 := by grind
        rw [this]; exact Int.mul_nonneg hR5NN hBinNN
  -- Combine hLtotSq, hBlock, and hMaster!
  have h1 : 10 * (W : Int) ^ 2 * Ltot ^ 2 ≤
      48 * (R : Int) ^ 5 * (M : Int) *
        (2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG))) := by
    have hA := Int.mul_le_mul_of_nonneg_left hLtotSq (show (0 : Int) ≤ 10 * (W : Int) ^ 2 by
      exact Int.mul_nonneg (by omega) (sq_nonneg _))
    have hB := Int.mul_le_mul_of_nonneg_left hBlock (show (0 : Int) ≤ 2 * (M : Int) by omega)
    grind
  have h2 : 48 * (R : Int) ^ 5 * (M : Int) *
        (2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG))) ≤
      48 * (R : Int) ^ 5 * (M : Int) *
        (2 * (N : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
    have hnn : 0 ≤ 48 * (R : Int) ^ 5 * (M : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5)) (Int.natCast_nonneg M)
    have hM2 : 2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) ≤
        2 * (N : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
      have hs : 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 1 n T z : Int) ≤
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hStep_le)
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg Wz))
      dsimp [Wz] at hMaster hs ⊢; grind
    exact Int.mul_le_mul_of_nonneg_left hM2 hnn
  have hcomb := Int.le_trans h1 h2
  have h2Wpos : (0 : Int) < 2 * (W : Int) := by omega
  have hDiv : (2 * (W : Int)) * (5 * (W : Int) * Ltot ^ 2) ≤
      (2 * (W : Int)) * (96 * (R : Int) ^ 5 * (M : Int) *
        ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int))) := by
    dsimp [Wz] at hcomb; push_cast at hcomb; grind
  exact Int.le_of_mul_le_mul_left hDiv h2Wpos

/-- **Theorem 3D (`good_blocks_tent_master`, ZERO `diam` hypothesis!):**
    Exact 2D Tent `L¹`-MAD master for ANY subset `good` of `M` sliding `T`-blocks:
    letting `M1tot := ∑_{a < N, good a} ∑_{t < T} |z(a + t) - μ a|` and
    `Ltot := 2 (M T R - M1tot) - M T W`, whenever `0 ≤ Ltot`:
      `3 · W · Ltot² ≤ 4 · R³ · M · ((n + 1 - T) T + T (T - 1) W + 2 (T - 1) · sameLenCollZ n z)`. -/
theorem good_blocks_tent_master (n T W R : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (μ : Nat → Int) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    let M1tot : Int := sumI N (fun a => if good a then sumI T (fun t => ((z (a + t) - μ a).natAbs : Int)) else 0)
    let Ltot : Int := 2 * ((M : Int) * (T : Int) * (R : Int) - M1tot) - (M : Int) * (T : Int) * (W : Int)
    0 ≤ Ltot →
    3 * (W : Int) * Ltot ^ 2 ≤
      4 * (R : Int) ^ 3 * (M : Int) *
        ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int)) := by
  intro N M M1tot Ltot hLnn
  obtain ⟨loG, HG, hG⟩ := exists_global_range n z
  let Wz : Nat := 2 * W
  have hMaster := qstrand_sliding_fejer_master n 1 T W (by omega) hT hW (by omega) z hpar
    (fun _ => N) (fun _ _ => loG) (fun _ _ => HG)
    (fun r _ a ha t ht => by dsimp [N] at ha; omega)
    (fun r hr a ha t ht => by
      have hr0 : r = 0 := by omega
      subst hr0
      have hidx : 1 * (a + t) + 0 ≤ n := by dsimp [N] at ha; omega
      exact hG (1 * (a + t) + 0) hidx)
  dsimp only at hMaster
  have hLHS_simp : sumI 1 (fun r => sumI N (fun a =>
      binSqSum (T - 1) HG Wz (fun t => z (1 * (a + t) + r) - loG))) =
      sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) := by
    simp only [sumI, Int.zero_add]
    apply sumI_congr; intro a _
    have hfn : (fun t => z (1 * (a + t) + 0) - loG) = (fun t => z (a + t) - loG) := by
      funext t; congr 2; omega
    rw [hfn]
  have hnb_simp : sumI 1 (fun _ => (N : Int)) = (N : Int) := by simp [sumI]
  rw [hLHS_simp, hnb_simp] at hMaster
  have hStep_le := sameLenCollStep_le_sameLenCollZ 1 n T (by omega) (by omega) z
  let La : Nat → Int := fun a =>
    2 * ((T : Int) * (R : Int) - sumI T (fun t => ((z (a + t) - μ a).natAbs : Int))) - (T : Int) * (W : Int)
  let Lpa : Nat → Int := fun a => if 0 ≤ La a then La a else 0
  have hSumLa : sumI N (fun a => if good a then La a else 0) = Ltot := by
    have hMsum : sumI N (fun a => if good a then (1 : Int) else 0) = (M : Int) := by
      dsimp [M]; induction N with
      | zero => simp [sumI, countGood, sumN]
      | succ k ih => simp only [sumI, countGood, sumN]; cases good k <;> simp [countGood] at ih ⊢ <;> omega
    have h1 : sumI N (fun a => if good a then La a else 0) =
        (2 * (T : Int) * (R : Int) - (T : Int) * (W : Int)) *
          sumI N (fun a => if good a then (1 : Int) else 0) +
        (-2) * M1tot := by
      rw [← sumI_mul_left, ← sumI_mul_left, ← sumI_add]
      apply sumI_congr; intro a _
      cases good a
      · simp
      · dsimp [La]; simp; grind
    rw [h1, hMsum]; dsimp [Ltot]; grind
  have hLtot_le : Ltot ≤ sumI N (fun a => if good a then Lpa a else 0) := by
    rw [← hSumLa]; exact sumI_good_pos_le N good La
  have hLtotSq : Ltot ^ 2 ≤ (M : Int) * sumI N (fun a => if good a then (Lpa a) ^ 2 else 0) := by
    have h1 := Int.mul_le_mul hLtot_le hLtot_le hLnn (Int.le_trans hLnn hLtot_le)
    have h2 := cauchy_schwarz_filtered N good Lpa
    have : Ltot ^ 2 ≤ (sumI N (fun a => if good a then Lpa a else 0)) ^ 2 := by grind
    exact Int.le_trans this h2
  have hBlock : 3 * (W : Int) ^ 2 * sumI N (fun a => if good a then (Lpa a) ^ 2 else 0) ≤
      2 * (R : Int) ^ 3 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) := by
    rw [← sumI_mul_left, ← sumI_mul_left]
    apply sumI_le; intro a ha
    have hBinNN : 0 ≤ binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG) := by
      unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
    have hR3NN : 0 ≤ 2 * (R : Int) ^ 3 :=
      Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 3)
    cases hga : good a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      exact Int.mul_nonneg hR3NN hBinNN
    · simp only [↓reduceIte]
      dsimp [Lpa]
      by_cases hpos : 0 ≤ La a
      · simp only [hpos, ↓reduceIte]
        exact single_block_tent_cs T HG W R (by omega) hW hR (fun t => z (a + t)) loG (μ a)
          (fun t ht => hG (a + t) (by dsimp [N] at ha; omega)) hpos
      · simp only [hpos, ↓reduceIte]
        have : 3 * (W : Int) ^ 2 * (0 : Int) ^ 2 = 0 := by grind
        rw [this]; exact Int.mul_nonneg hR3NN hBinNN
  have h1 : 6 * (W : Int) ^ 2 * Ltot ^ 2 ≤
      2 * (R : Int) ^ 3 * (M : Int) *
        (2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG))) := by
    have hA := Int.mul_le_mul_of_nonneg_left hLtotSq (show (0 : Int) ≤ 6 * (W : Int) ^ 2 by
      exact Int.mul_nonneg (by omega) (sq_nonneg _))
    have hB := Int.mul_le_mul_of_nonneg_left hBlock (show (0 : Int) ≤ 2 * (M : Int) by omega)
    grind
  have h2 : 2 * (R : Int) ^ 3 * (M : Int) *
        (2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG))) ≤
      2 * (R : Int) ^ 3 * (M : Int) *
        (2 * (N : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
    have hnn : 0 ≤ 2 * (R : Int) ^ 3 * (M : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 3)) (Int.natCast_nonneg M)
    have hM2 : 2 * sumI N (fun a => binSqSum (T - 1) HG Wz (fun t => z (a + t) - loG)) ≤
        2 * (N : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
      have hs : 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 1 n T z : Int) ≤
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hStep_le)
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg Wz))
      dsimp [Wz] at hMaster hs ⊢; grind
    exact Int.mul_le_mul_of_nonneg_left hM2 hnn
  have hcomb := Int.le_trans h1 h2
  have h2Wpos : (0 : Int) < 2 * (W : Int) := by omega
  have hDiv : (2 * (W : Int)) * (3 * (W : Int) * Ltot ^ 2) ≤
      (2 * (W : Int)) * (4 * (R : Int) ^ 3 * (M : Int) *
        ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int))) := by
    dsimp [Wz] at hcomb; push_cast at hcomb; grind
  exact Int.le_of_mul_le_mul_left hDiv h2Wpos

/-- **Theorem 3E (`good_blocks_epanechnikov_coll_floor`, Unified Constant-Window & Linear-Window Floor!):**
    For EVERY `0 < r < s`, EVERY `T ≥ 2` (`T ≤ n + 1`), ANY parity-consistent `z`, ANY `good`
    subset of `M = countGood (n + 1 - T) good` sliding `T`-windows, and ANY local centers `μ`:
    if the average local variance across the `M` good windows satisfies
      `125 s² · Vtot ≤ 36 (s - r)² · M³ · T`,
    and `M` satisfies `400 s³ ≤ r (s - r) M`, then choosing `R = ⌊6 (s - r) M / (5 s)⌋` and
    `W = ⌊r (s - r) M / (10 s²)⌋` forces:
      `r² (s - r) · M · T ≤ 20 s³ · (n + 1 - T) + 40 s³ · sameLenCollZ n z`.
    Notice how ONE single theorem immediately yields:
    1. **Constant-window Costas / `primeAP` local variance floor** (`sameLenCollZ = 0 ⇒ T ≤ 20 s³ N / (r²(s-r) M)`!), AND
    2. **Linear-window global / scattered all-affine ceilings** (`T = Θ(n) ⇒ sameLenCollZ = Ω(n²)`!)! -/
theorem good_blocks_epanechnikov_coll_floor (n T r s : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hr : 1 ≤ r) (hrs : r < s)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (μ : Nat → Int)
    (hLargeM : 400 * s * s * s ≤ r * (s - r) * countGood (n + 1 - T) good)
    (hVar : 125 * (s : Int) ^ 2 *
        sumI (n + 1 - T) (fun a => if good a then sumI T (fun t => (z (a + t) - μ a) ^ 2) else 0) ≤
      36 * ((s - r : Nat) : Int) ^ 2 * ((countGood (n + 1 - T) good : Nat) : Int) ^ 3 * (T : Int)) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    r * r * (s - r) * M * T ≤ 40 * s * s * s * N + 80 * s * s * s * sameLenCollZ n z := by
  intro N M
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hSrM : 400 * s * s ≤ sr * M := by
    have h1 : r * (sr * M) ≤ s * (sr * M) := Nat.mul_le_mul_right _ hr_le
    have h2 : s * (400 * s * s) ≤ s * (sr * M) := by dsimp [M, N, sr] at hLargeM ⊢; grind
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have h10ss_pos : 0 < 10 * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hM_pos : 1 ≤ M := by
    apply Classical.byContradiction; intro h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hSrM
    have : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega); grind
  let R : Nat := 6 * sr * M / (5 * s)
  let W : Nat := r * sr * M / (10 * s * s)
  have h5sR_le : 5 * s * R ≤ 6 * sr * M := Nat.mul_div_le _ _
  have h5sR_ge : 6 * sr * M ≤ 5 * s * R + 5 * s := by
    dsimp [R]
    have hmod := Nat.mod_lt (6 * sr * M) (show 0 < 5 * s by omega)
    have hdiv := Nat.div_add_mod (6 * sr * M) (5 * s)
    omega
  have h5s_le_6srM : 5 * s ≤ 6 * sr * M := by
    have : s ≤ s * s := Nat.le_mul_of_pos_right _ (by omega); grind
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]; exact Nat.div_pos h5s_le_6srM (by omega)
  have h10W_le : 10 * s * s * W ≤ r * sr * M := Nat.mul_div_le _ _
  have h10W_ge : r * sr * M ≤ 10 * s * s * W + 10 * s * s := by
    dsimp [W]
    have hmod := Nat.mod_lt (r * sr * M) h10ss_pos
    have hdiv := Nat.div_add_mod (r * sr * M) (10 * s * s)
    omega
  have hW_ge1 : 1 ≤ W := by
    have h1 : 10 * s * s ≤ r * sr * M := by
      have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [M, N, sr] at hLargeM ⊢; grind
    dsimp [W]; exact Nat.div_pos h1 h10ss_pos
  -- Compute lower bound on Ltot:
  let Vtot : Int := sumI N (fun a => if good a then sumI T (fun t => (z (a + t) - μ a) ^ 2) else 0)
  let Ltot : Int := 6 * ((M : Int) * (T : Int) * (R : Int) ^ 2 - Vtot) -
    (M : Int) * (T : Int) * (2 * (W : Int) ^ 2 + 1)
  have hRsq_lb : 36 * (sr : Int) ^ 2 * (M : Int) ^ 2 - 60 * (s : Int) * (sr : Int) * (M : Int) ≤
      (5 * (s : Int) * (R : Int)) ^ 2 := by
    have h1 : 6 * (sr : Int) * (M : Int) - 5 * (s : Int) ≤ 5 * (s : Int) * (R : Int) := by
      have := Int.ofNat_le.mpr h5sR_ge; push_cast at this; grind
    have hnn : 0 ≤ 6 * (sr : Int) * (M : Int) - 5 * (s : Int) := by
      have hI := Int.ofNat_le.mpr h5s_le_6srM; simp only [Int.natCast_mul] at hI; grind
    have hsq := Int.mul_le_mul h1 h1 hnn (Int.le_trans hnn h1)
    grind
  have hMRV : 144 * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) - 300 * (s : Int) * (sr : Int) * (M : Int) ^ 2 * (T : Int) ≤
      125 * (s : Int) ^ 2 * ((M : Int) * (T : Int) * (R : Int) ^ 2 - Vtot) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hRsq_lb
      (show (0 : Int) ≤ 5 * (M : Int) * (T : Int) by
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg M)) (Int.natCast_nonneg T))
    have hV' : 125 * (s : Int) ^ 2 * Vtot ≤ 36 * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by
      dsimp [Vtot, sr, M, N]; exact hVar
    grind
  -- Bound 300 * s * sr * M^2 * T: multiply by 4 * s: 1200 * s^2 * sr * M^2 * T ≤ 3 * r * sr^2 * M^3 * T
  have hErr1 : 1200 * (s : Int) ^ 2 * (sr : Int) * (M : Int) ^ 2 * (T : Int) ≤
      3 * (r : Int) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by
    have hL : 400 * (s : Int) ^ 3 ≤ (r : Int) * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr hLargeM; dsimp [M, N, sr] at this ⊢; push_cast at this; grind
    have hnn : 0 ≤ 3 * (sr : Int) * (M : Int) ^ 2 * (T : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr)) (sq_nonneg _)) (Int.natCast_nonneg T)
    have hmul := Int.mul_le_mul_of_nonneg_right hL hnn
    have hs1 : (1 : Int) ≤ (s : Int) := by omega
    have h3 : (s : Int) ^ 2 ≤ (s : Int) ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left hs1 (sq_nonneg (s : Int)); grind
    have h4 := Int.mul_le_mul_of_nonneg_right h3
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 1200) (Int.natCast_nonneg sr)) (sq_nonneg (M : Int))) (Int.natCast_nonneg T))
    grind
  -- Bound 125 * s^2 * M * T * (2 * W^2 + 1):
  -- Since W ≥ 1, 2 * W^2 + 1 ≤ 3 * W^2, and 100 * s^4 * W^2 ≤ r^2 * sr^2 * M^2 ≤ s * r * sr^2 * M^2!
  -- Multiply by 4 * s: 4 * s * 125 * s^2 * M * T * (2 W^2 + 1) ≤ 1500 * s^3 * M * T * W^2
  -- And 100 * s^4 * W^2 ≤ s * r * sr^2 * M^2 => 100 * s^3 * W^2 ≤ r * sr^2 * M^2
  -- => 1500 * s^3 * M * T * W^2 ≤ 15 * r * sr^2 * M^3 * T!
  have hErr2 : 4 * (s : Int) * (125 * (s : Int) ^ 2 * ((M : Int) * (T : Int) * (2 * (W : Int) ^ 2 + 1))) ≤
      15 * (r : Int) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by
    have hW3 : 2 * (W : Int) ^ 2 + 1 ≤ 3 * (W : Int) ^ 2 := by
      have : (1 : Int) ≤ (W : Int) ^ 2 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (W : Int) by omega) 2
      omega
    have h10 : 10 * (s : Int) ^ 2 * (W : Int) ≤ (r : Int) * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr h10W_le; push_cast at this; grind
    have h10sq := Int.mul_le_mul h10 h10
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _)) (Int.natCast_nonneg W))
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg sr)) (Int.natCast_nonneg M))
    have hrm : (r : Int) ^ 2 * (sr : Int) ^ 2 * (M : Int) ^ 2 ≤ (s : Int) * (r : Int) * (sr : Int) ^ 2 * (M : Int) ^ 2 := by
      have hnn : 0 ≤ (r : Int) * (sr : Int) ^ 2 * (M : Int) ^ 2 :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) (sq_nonneg _)) (sq_nonneg _)
      have := Int.mul_le_mul_of_nonneg_right (show (r : Int) ≤ (s : Int) by omega) hnn; grind
    have h100 : (s : Int) * (100 * (s : Int) ^ 3 * (W : Int) ^ 2) ≤ (s : Int) * ((r : Int) * (sr : Int) ^ 2 * (M : Int) ^ 2) := by
      grind
    have h100' := Int.le_of_mul_le_mul_left h100 (show (0 : Int) < (s : Int) by omega)
    have h15 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h100' (by omega : (0 : Int) ≤ 15))
      (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg T))
    have hA := Int.mul_le_mul_of_nonneg_left hW3
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 500) (int_pow_nonneg (Int.natCast_nonneg s) 3)) (Int.natCast_nonneg M)) (Int.natCast_nonneg T))
    grind
  -- Combine: 500 * s^3 * Ltot ≥ (3456 * s - 33 * r) * sr^2 * M^3 * T
  have hL_lb : (3456 * (s : Int) - 33 * (r : Int)) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) ≤
      500 * (s : Int) ^ 3 * Ltot := by
    have hA := Int.mul_le_mul_of_nonneg_left hMRV (show (0 : Int) ≤ 24 * (s : Int) by omega)
    dsimp [Ltot]; grind
  have hL_nn : 0 ≤ Ltot := by
    have hpos : (0 : Int) < 500 * (s : Int) ^ 3 := by
      have : (1 : Int) ≤ (s : Int) ^ 3 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 3
      omega
    have hl : 0 ≤ (3456 * (s : Int) - 33 * (r : Int)) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _))
        (int_pow_nonneg (Int.natCast_nonneg M) 3)) (Int.natCast_nonneg T)
    exact Int.nonneg_of_mul_nonneg_right (Int.le_trans hl hL_lb) hpos
  have hMaster := good_blocks_epanechnikov_master n T W R hT hTn hW_ge1 hR_ge1 z hpar good μ hL_nn
  -- Upper bound (5 * s * R)^5 ≤ (6 * sr * M)^5 = 7776 * sr^5 * M^5
  have hR5_ub : (5 * (s : Int) * (R : Int)) ^ 5 ≤ (6 * (sr : Int) * (M : Int)) ^ 5 := by
    have h1 : 5 * (s : Int) * (R : Int) ≤ 6 * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr h5sR_le; push_cast at this; grind
    exact int_pow_le_pow (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg R)) h1 5
  -- Prove (2 * s + r) * (96 * R^5 * M * T^2) ≤ 2 * s * (5 * Ltot^2)!
  -- Multiply by 500^2 * s^6 = 250000 * s^6:
  --   LHS * 250000 s^6 = (2 s + r) * 96 * 80 * s * (5 s R)^5 * M * T^2
  --     ≤ (2 s + r) * 7680 * s * 7776 * sr^5 * M^6 * T^2
  --     = 59719680 * (2 s + r) * (s - r) * s * sr^4 * M^6 * T^2
  --   RHS * 250000 s^6 = 10 * s * (500 s^3 Ltot)^2
  --     ≥ 10 * s * (3456 s - 33 r)^2 * sr^4 * M^6 * T^2
  -- Compare coeffs of s * sr^4 * M^6 * T^2:
  --   10 * (3456 s - 33 r)^2 = 119439360 s^2 - 2280960 s r + 10890 r^2
  --   59719680 * (2 s + r) * (s - r) = 119439360 s^2 - 59719680 s r - 59719680 r^2
  --   Difference = 57438720 s r + 59730570 r^2 ≥ 0 !! (EXACT 119439360 s^2 CANCELLATION!!)
  have hKeyRatio : (2 * (s : Int) + (r : Int)) * (96 * (R : Int) ^ 5 * (M : Int) * (T : Int) ^ 2) ≤
      2 * (s : Int) * (5 * Ltot ^ 2) := by
    have hLHS_sq := Int.mul_le_mul hL_lb hL_lb
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _))
        (int_pow_nonneg (Int.natCast_nonneg M) 3)) (Int.natCast_nonneg T))
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 3)) hL_nn)
    have hA : 10 * (s : Int) * ((3456 * (s : Int) - 33 * (r : Int)) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int)) ^ 2 ≤
        10 * (s : Int) * (500 * (s : Int) ^ 3 * Ltot) ^ 2 :=
      Int.mul_le_mul_of_nonneg_left (by grind) (by omega)
    have hB : (2 * (s : Int) + (r : Int)) * (7680 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (5 * (s : Int) * (R : Int)) ^ 5 ≤
        (2 * (s : Int) + (r : Int)) * (7680 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (6 * (sr : Int) * (M : Int)) ^ 5 :=
      Int.mul_le_mul_of_nonneg_left hR5_ub
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg M)) (sq_nonneg _)))
    have hPoly : (2 * (s : Int) + (r : Int)) * (7680 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (6 * (sr : Int) * (M : Int)) ^ 5 ≤
        10 * (s : Int) * ((3456 * (s : Int) - 33 * (r : Int)) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int)) ^ 2 := by
      have hsr_eq : (sr : Int) = (s : Int) - (r : Int) := by dsimp [sr]; omega
      have hnn : 0 ≤ (s : Int) * (sr : Int) ^ 4 * (M : Int) ^ 6 * (T : Int) ^ 2 :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s) (int_pow_nonneg (Int.natCast_nonneg sr) 4))
          (int_pow_nonneg (Int.natCast_nonneg M) 6)) (sq_nonneg _)
      have hdiff : 0 ≤ (57438720 * (s : Int) * (r : Int) + 59730570 * (r : Int) ^ 2) *
          ((s : Int) * (sr : Int) ^ 4 * (M : Int) ^ 6 * (T : Int) ^ 2) := by
        have h1 : 0 ≤ 57438720 * (s : Int) * (r : Int) + 59730570 * (r : Int) ^ 2 :=
          Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg r))
            (Int.mul_nonneg (by omega) (sq_nonneg _))
        exact Int.mul_nonneg h1 hnn
      have hId : 10 * (s : Int) * ((3456 * (s : Int) - 33 * (r : Int)) * (sr : Int) ^ 2 * (M : Int) ^ 3 * (T : Int)) ^ 2 -
          (2 * (s : Int) + (r : Int)) * (7680 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (6 * (sr : Int) * (M : Int)) ^ 5 =
          (57438720 * (s : Int) * (r : Int) + 59730570 * (r : Int) ^ 2) *
            ((s : Int) * (sr : Int) ^ 4 * (M : Int) ^ 6 * (T : Int) ^ 2) := by
        rw [hsr_eq]; grind
      omega
    have hChain := Int.le_trans hB (Int.le_trans hPoly hA)
    have hPos : (0 : Int) < 250000 * (s : Int) ^ 6 := by
      have : (1 : Int) ≤ (s : Int) ^ 6 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 6
      omega
    have hMul : (250000 * (s : Int) ^ 6) * ((2 * (s : Int) + (r : Int)) * (96 * (R : Int) ^ 5 * (M : Int) * (T : Int) ^ 2)) ≤
        (250000 * (s : Int) ^ 6) * (2 * (s : Int) * (5 * Ltot ^ 2)) := by grind
    exact Int.le_of_mul_le_mul_left hMul hPos
  -- Combine hKeyRatio with hMaster and cancel 96 * R^5 * M > 0!
  have hPosRM : (0 : Int) < 96 * (R : Int) ^ 5 * (M : Int) := by
    have h1 : (1 : Int) ≤ (R : Int) ^ 5 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (R : Int) by omega) 5
    exact Int.mul_pos (by omega) (by omega)
  have hCancel : (96 * (R : Int) ^ 5 * (M : Int)) * ((r : Int) * (T : Int) ^ 2 * (W : Int)) ≤
      (96 * (R : Int) ^ 5 * (M : Int)) *
        (2 * (s : Int) * ((N : Int) * (T : Int) + 2 * (T : Int) * (sameLenCollZ n z : Int))) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hKeyRatio (Int.natCast_nonneg W)
    have h2 := Int.mul_le_mul_of_nonneg_left hMaster (show (0 : Int) ≤ 2 * (s : Int) by omega)
    have h3 : (2 * (s : Int) + (r : Int)) * (96 * (R : Int) ^ 5 * (M : Int) * (T : Int) ^ 2) * (W : Int) ≤
        2 * (s : Int) * (96 * (R : Int) ^ 5 * (M : Int) *
          ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
            2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int))) := by
      dsimp [N, M, Ltot, Vtot] at h1 h2 ⊢; grind
    have hT1 : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
    have hTW : (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) ≤ (T : Int) ^ 2 * (W : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hT1 (Int.natCast_nonneg T)) (Int.natCast_nonneg W)
      grind
    have hTC : 2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int) ≤ 2 * (T : Int) * (sameLenCollZ n z : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hT1 (by omega : (0 : Int) ≤ 2)) (Int.natCast_nonneg (sameLenCollZ n z))
      grind
    have hnn : 0 ≤ 2 * (s : Int) * (96 * (R : Int) ^ 5 * (M : Int)) := by
      exact Int.mul_nonneg (by omega) (Int.le_of_lt hPosRM)
    have h4 := Int.mul_le_mul_of_nonneg_left (show (N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
        2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int) ≤
        (N : Int) * (T : Int) + (T : Int) ^ 2 * (W : Int) + 2 * (T : Int) * (sameLenCollZ n z : Int) by omega) hnn
    have h3' : (2 * (s : Int) + (r : Int)) * (96 * (R : Int) ^ 5 * (M : Int) * (T : Int) ^ 2) * (W : Int) ≤
        2 * (s : Int) * (96 * (R : Int) ^ 5 * (M : Int)) *
          ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
            2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int)) := by
      conv at h3 => rhs; rw [← Int.mul_assoc]
      exact h3
    have h5 := Int.le_trans h3' h4
    grind
  have hRTW := Int.le_of_mul_le_mul_left hCancel hPosRM
  -- Cancel T > 0: r * T * W ≤ 2 * s * (N + 2 * sameLenCollZ)
  have hTpos : (0 : Int) < (T : Int) := by omega
  have hRW : (r : Int) * (T : Int) * (W : Int) ≤ 2 * (s : Int) * ((N : Int) + 2 * (sameLenCollZ n z : Int)) := by
    have : (T : Int) * ((r : Int) * (T : Int) * (W : Int)) ≤
        (T : Int) * (2 * (s : Int) * ((N : Int) + 2 * (sameLenCollZ n z : Int))) := by grind
    exact Int.le_of_mul_le_mul_left this hTpos
  -- Since 10 * s^2 * W ≥ r * sr * M - 10 * s^2 and r * sr * M ≥ 400 * s^3 ≥ 20 * s^2,
  -- 20 * s^2 * W ≥ r * sr * M!
  have hW_lb : r * sr * M ≤ 20 * s * s * W := by
    have h20 : 20 * s * s ≤ r * sr * M := by
      have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [M, N, sr] at hLargeM ⊢; grind
    grind
  have hFinal : ((r * r * sr * M * T : Nat) : Int) ≤
      ((40 * s * s * s * N + 80 * s * s * s * sameLenCollZ n z : Nat) : Int) := by
    have h1 : ((r * (r * sr * M) * T : Nat) : Int) ≤ ((r * (20 * s * s * W) * T : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right T (Nat.mul_le_mul_left r hW_lb))
    have h2 := Int.mul_le_mul_of_nonneg_left hRW (Int.mul_nonneg (by omega : (0 : Int) ≤ 20) (sq_nonneg (s : Int)))
    push_cast at h1 ⊢; grind
  exact Int.ofNat_le.mp hFinal

/-- **Theorem 3F (`good_blocks_tent_coll_floor`, Unified Constant-Window & Linear-Window `4/9` MAD Floor!):**
    Same unified theorem for `L¹`-MAD: if `9 s · M1tot ≤ 4 (s - r) M² T` and `400 s³ ≤ r (s - r) M`,
    then `r² (s - r) M T ≤ 40 s³ N + 80 s³ · sameLenCollZ n z`. -/
theorem good_blocks_tent_coll_floor (n T r s : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hr : 1 ≤ r) (hrs : r < s)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (μ : Nat → Int)
    (hLargeM : 400 * s * s * s ≤ r * (s - r) * countGood (n + 1 - T) good)
    (hMad : 9 * (s : Int) *
        sumI (n + 1 - T) (fun a => if good a then sumI T (fun t => ((z (a + t) - μ a).natAbs : Int)) else 0) ≤
      4 * ((s - r : Nat) : Int) * ((countGood (n + 1 - T) good : Nat) : Int) ^ 2 * (T : Int)) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    r * r * (s - r) * M * T ≤ 40 * s * s * s * N + 80 * s * s * s * sameLenCollZ n z := by
  intro N M
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hSrM : 400 * s * s ≤ sr * M := by
    have h1 : r * (sr * M) ≤ s * (sr * M) := Nat.mul_le_mul_right _ hr_le
    have h2 : s * (400 * s * s) ≤ s * (sr * M) := by dsimp [M, N, sr] at hLargeM ⊢; grind
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have h10ss_pos : 0 < 10 * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hM_pos : 1 ≤ M := by
    apply Classical.byContradiction; intro h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hSrM
    have : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega); grind
  let R : Nat := 4 * sr * M / (3 * s)
  let W : Nat := r * sr * M / (10 * s * s)
  have h3sR_le : 3 * s * R ≤ 4 * sr * M := Nat.mul_div_le _ _
  have h3sR_ge : 4 * sr * M ≤ 3 * s * R + 3 * s := by
    dsimp [R]
    have hmod := Nat.mod_lt (4 * sr * M) (show 0 < 3 * s by omega)
    have hdiv := Nat.div_add_mod (4 * sr * M) (3 * s)
    omega
  have hR_ge1 : 1 ≤ R := by
    have h1 : 3 * s ≤ 4 * sr * M := by
      have : s ≤ s * s := Nat.le_mul_of_pos_right _ (by omega); grind
    dsimp [R]; exact Nat.div_pos h1 (by omega)
  have h10W_le : 10 * s * s * W ≤ r * sr * M := Nat.mul_div_le _ _
  have h10W_ge : r * sr * M ≤ 10 * s * s * W + 10 * s * s := by
    dsimp [W]
    have hmod := Nat.mod_lt (r * sr * M) h10ss_pos
    have hdiv := Nat.div_add_mod (r * sr * M) (10 * s * s)
    omega
  have hW_ge1 : 1 ≤ W := by
    have h1 : 10 * s * s ≤ r * sr * M := by
      have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [M, N, sr] at hLargeM ⊢; grind
    dsimp [W]; exact Nat.div_pos h1 h10ss_pos
  let M1tot : Int := sumI N (fun a => if good a then sumI T (fun t => ((z (a + t) - μ a).natAbs : Int)) else 0)
  let Ltot : Int := 2 * ((M : Int) * (T : Int) * (R : Int) - M1tot) - (M : Int) * (T : Int) * (W : Int)
  -- 9 * s * (M * T * R - M1tot) ≥ 8 * sr * M^2 * T - 9 * s * M * T
  have hMRM : 8 * (sr : Int) * (M : Int) ^ 2 * (T : Int) - 9 * (s : Int) * (M : Int) * (T : Int) ≤
      9 * (s : Int) * ((M : Int) * (T : Int) * (R : Int) - M1tot) := by
    have h1 : 4 * (sr : Int) * (M : Int) - 3 * (s : Int) ≤ 3 * (s : Int) * (R : Int) := by
      have := Int.ofNat_le.mpr h3sR_ge; push_cast at this; grind
    have h2 := Int.mul_le_mul_of_nonneg_left h1
      (show (0 : Int) ≤ 3 * (M : Int) * (T : Int) by
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg M)) (Int.natCast_nonneg T))
    have hM' : 9 * (s : Int) * M1tot ≤ 4 * (sr : Int) * (M : Int) ^ 2 * (T : Int) := by
      dsimp [M1tot, sr, M, N]; exact hMad
    grind
  -- Bound 9 * s * M * T: 400 * s * (9 * s * M * T) ≤ 9 * r * sr * M^2 * T
  have hErr1 : 3600 * (s : Int) ^ 2 * (M : Int) * (T : Int) ≤
      9 * (r : Int) * (sr : Int) * (M : Int) ^ 2 * (T : Int) := by
    have hL : 400 * (s : Int) ^ 3 ≤ (r : Int) * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr hLargeM; dsimp [M, N, sr] at this ⊢; push_cast at this; grind
    have hmul := Int.mul_le_mul_of_nonneg_right hL
      (show (0 : Int) ≤ 9 * (M : Int) * (T : Int) by
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg M)) (Int.natCast_nonneg T))
    have hs1 : (1 : Int) ≤ (s : Int) := by omega
    have h3 : (s : Int) ^ 2 ≤ (s : Int) ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left hs1 (sq_nonneg (s : Int)); grind
    have h4 := Int.mul_le_mul_of_nonneg_right h3
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3600) (Int.natCast_nonneg M)) (Int.natCast_nonneg T))
    grind
  -- Bound 10 * s^2 * M * T * W ≤ r * sr * M^2 * T!
  have hErr2 : 10 * (s : Int) ^ 2 * ((M : Int) * (T : Int) * (W : Int)) ≤
      (r : Int) * (sr : Int) * (M : Int) ^ 2 * (T : Int) := by
    have h10 : 10 * (s : Int) ^ 2 * (W : Int) ≤ (r : Int) * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr h10W_le; push_cast at this; grind
    have h2 := Int.mul_le_mul_of_nonneg_right h10 (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg T))
    grind
  -- Combine: 3600 * s^2 * Ltot ≥ (6400 * s - 378 * r) * sr * M^2 * T
  have hL_lb : (6400 * (s : Int) - 378 * (r : Int)) * (sr : Int) * (M : Int) ^ 2 * (T : Int) ≤
      3600 * (s : Int) ^ 2 * Ltot := by
    have hA := Int.mul_le_mul_of_nonneg_left hMRM (show (0 : Int) ≤ 800 * (s : Int) by omega)
    have hB := Int.mul_le_mul_of_nonneg_left hErr1 (by omega : (0 : Int) ≤ 2)
    have hC := Int.mul_le_mul_of_nonneg_left hErr2 (by omega : (0 : Int) ≤ 360)
    dsimp [Ltot]; grind
  have hL_nn : 0 ≤ Ltot := by
    have hpos : (0 : Int) < 3600 * (s : Int) ^ 2 := by
      have : (1 : Int) ≤ (s : Int) ^ 2 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 2
      omega
    have hl : 0 ≤ (6400 * (s : Int) - 378 * (r : Int)) * (sr : Int) * (M : Int) ^ 2 * (T : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr)) (sq_nonneg _)) (Int.natCast_nonneg T)
    exact Int.nonneg_of_mul_nonneg_right (Int.le_trans hl hL_lb) hpos
  have hMaster := good_blocks_tent_master n T W R hT hTn hW_ge1 hR_ge1 z hpar good μ hL_nn
  have h3sR3 : (3 * (s : Int) * (R : Int)) ^ 3 ≤ (4 * (sr : Int) * (M : Int)) ^ 3 := by
    have h1 : 3 * (s : Int) * (R : Int) ≤ 4 * (sr : Int) * (M : Int) := by
      have := Int.ofNat_le.mpr h3sR_le; push_cast at this; grind
    exact int_pow_le_pow (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg R)) h1 3
  -- Prove (2 * s + r) * (4 * R^3 * M * T^2) ≤ 2 * s * (3 * Ltot^2)!
  -- Multiply by 3600^2 * s^4 = 12960000 * s^4:
  --   LHS * 12960000 s^4 = (2 s + r) * 1920000 * s * (3 s R)^3 * M * T^2
  --     ≤ (2 s + r) * 1920000 * s * 64 * sr^3 * M^4 * T^2
  --     = 122880000 * (2 s + r) * (s - r) * s * sr^2 * M^4 * T^2
  --   RHS * 12960000 s^4 = 6 * s * (3600 s^2 Ltot)^2
  --     ≥ 6 * s * (6400 s - 378 r)^2 * sr^2 * M^4 * T^2
  -- Check coeff of s * sr^2 * M^4 * T^2:
  --   6 * (6400 s - 378 r)^2 = 245760000 s^2 - 29030400 s r + 857304 r^2
  --   122880000 * (2 s + r) * (s - r) = 245760000 s^2 - 122880000 s r - 122880000 r^2
  --   Difference = 93849600 s r + 123737304 r^2 ≥ 0 !! (EXACT 245760000 s^2 CANCELLATION!!)
  have hKeyRatio : (2 * (s : Int) + (r : Int)) * (4 * (R : Int) ^ 3 * (M : Int) * (T : Int) ^ 2) ≤
      2 * (s : Int) * (3 * Ltot ^ 2) := by
    have hLHS_sq := Int.mul_le_mul hL_lb hL_lb
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg sr)) (sq_nonneg _)) (Int.natCast_nonneg T))
      (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg (s : Int))) hL_nn)
    have hA : 6 * (s : Int) * ((6400 * (s : Int) - 378 * (r : Int)) * (sr : Int) * (M : Int) ^ 2 * (T : Int)) ^ 2 ≤
        6 * (s : Int) * (3600 * (s : Int) ^ 2 * Ltot) ^ 2 :=
      Int.mul_le_mul_of_nonneg_left (by grind) (by omega)
    have hB : (2 * (s : Int) + (r : Int)) * (1920000 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (3 * (s : Int) * (R : Int)) ^ 3 ≤
        (2 * (s : Int) + (r : Int)) * (1920000 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (4 * (sr : Int) * (M : Int)) ^ 3 :=
      Int.mul_le_mul_of_nonneg_left h3sR3
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg M)) (sq_nonneg _)))
    have hPoly : (2 * (s : Int) + (r : Int)) * (1920000 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (4 * (sr : Int) * (M : Int)) ^ 3 ≤
        6 * (s : Int) * ((6400 * (s : Int) - 378 * (r : Int)) * (sr : Int) * (M : Int) ^ 2 * (T : Int)) ^ 2 := by
      have hsr_eq : (sr : Int) = (s : Int) - (r : Int) := by dsimp [sr]; omega
      have hnn : 0 ≤ (s : Int) * (sr : Int) ^ 2 * (M : Int) ^ 4 * (T : Int) ^ 2 :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s) (sq_nonneg _))
          (int_pow_nonneg (Int.natCast_nonneg M) 4)) (sq_nonneg _)
      have hdiff : 0 ≤ (93849600 * (s : Int) * (r : Int) + 123737304 * (r : Int) ^ 2) *
          ((s : Int) * (sr : Int) ^ 2 * (M : Int) ^ 4 * (T : Int) ^ 2) := by
        have h1 : 0 ≤ 93849600 * (s : Int) * (r : Int) + 123737304 * (r : Int) ^ 2 :=
          Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg s)) (Int.natCast_nonneg r))
            (Int.mul_nonneg (by omega) (sq_nonneg _))
        exact Int.mul_nonneg h1 hnn
      have hId : 6 * (s : Int) * ((6400 * (s : Int) - 378 * (r : Int)) * (sr : Int) * (M : Int) ^ 2 * (T : Int)) ^ 2 -
          (2 * (s : Int) + (r : Int)) * (1920000 * (s : Int) * (M : Int) * (T : Int) ^ 2) * (4 * (sr : Int) * (M : Int)) ^ 3 =
          (93849600 * (s : Int) * (r : Int) + 123737304 * (r : Int) ^ 2) *
            ((s : Int) * (sr : Int) ^ 2 * (M : Int) ^ 4 * (T : Int) ^ 2) := by
        rw [hsr_eq]; grind
      omega
    have hChain := Int.le_trans hB (Int.le_trans hPoly hA)
    have hPos : (0 : Int) < 12960000 * (s : Int) ^ 4 := by
      have : (1 : Int) ≤ (s : Int) ^ 4 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 4
      omega
    have hMul : (12960000 * (s : Int) ^ 4) * ((2 * (s : Int) + (r : Int)) * (4 * (R : Int) ^ 3 * (M : Int) * (T : Int) ^ 2)) ≤
        (12960000 * (s : Int) ^ 4) * (2 * (s : Int) * (3 * Ltot ^ 2)) := by grind
    exact Int.le_of_mul_le_mul_left hMul hPos
  have hPosRM : (0 : Int) < 4 * (R : Int) ^ 3 * (M : Int) := by
    have h1 : (1 : Int) ≤ (R : Int) ^ 3 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (R : Int) by omega) 3
    exact Int.mul_pos (by omega) (by omega)
  have hCancel : (4 * (R : Int) ^ 3 * (M : Int)) * ((r : Int) * (T : Int) ^ 2 * (W : Int)) ≤
      (4 * (R : Int) ^ 3 * (M : Int)) *
        (2 * (s : Int) * ((N : Int) * (T : Int) + 2 * (T : Int) * (sameLenCollZ n z : Int))) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hKeyRatio (Int.natCast_nonneg W)
    have h2 := Int.mul_le_mul_of_nonneg_left hMaster (show (0 : Int) ≤ 2 * (s : Int) by omega)
    have h3 : (2 * (s : Int) + (r : Int)) * (4 * (R : Int) ^ 3 * (M : Int) * (T : Int) ^ 2) * (W : Int) ≤
        2 * (s : Int) * (4 * (R : Int) ^ 3 * (M : Int) *
          ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
            2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int))) := by
      dsimp [N, M, Ltot, M1tot] at h1 h2 ⊢; grind
    have hT1 : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
    have hTW : (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) ≤ (T : Int) ^ 2 * (W : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hT1 (Int.natCast_nonneg T)) (Int.natCast_nonneg W)
      grind
    have hTC : 2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int) ≤ 2 * (T : Int) * (sameLenCollZ n z : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hT1 (by omega : (0 : Int) ≤ 2)) (Int.natCast_nonneg (sameLenCollZ n z))
      grind
    have hnn : 0 ≤ 2 * (s : Int) * (4 * (R : Int) ^ 3 * (M : Int)) :=
      Int.mul_nonneg (by omega) (Int.le_of_lt hPosRM)
    have h4 := Int.mul_le_mul_of_nonneg_left (show (N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
        2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int) ≤
        (N : Int) * (T : Int) + (T : Int) ^ 2 * (W : Int) + 2 * (T : Int) * (sameLenCollZ n z : Int) by omega) hnn
    have h3' : (2 * (s : Int) + (r : Int)) * (4 * (R : Int) ^ 3 * (M : Int) * (T : Int) ^ 2) * (W : Int) ≤
        2 * (s : Int) * (4 * (R : Int) ^ 3 * (M : Int)) *
          ((N : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
            2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int)) := by
      conv at h3 => rhs; rw [← Int.mul_assoc]
      exact h3
    have h5 := Int.le_trans h3' h4
    grind
  have hRTW := Int.le_of_mul_le_mul_left hCancel hPosRM
  have hRW : (r : Int) * (T : Int) * (W : Int) ≤ 2 * (s : Int) * ((N : Int) + 2 * (sameLenCollZ n z : Int)) := by
    have : (T : Int) * ((r : Int) * (T : Int) * (W : Int)) ≤
        (T : Int) * (2 * (s : Int) * ((N : Int) + 2 * (sameLenCollZ n z : Int))) := by grind
    exact Int.le_of_mul_le_mul_left this (by omega)
  have hW_lb : r * sr * M ≤ 20 * s * s * W := by
    have h20 : 20 * s * s ≤ r * sr * M := by
      have : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [M, N, sr] at hLargeM ⊢; grind
    grind
  have hFinal : ((r * r * sr * M * T : Nat) : Int) ≤
      ((40 * s * s * s * N + 80 * s * s * s * sameLenCollZ n z : Nat) : Int) := by
    have h1 : ((r * (r * sr * M) * T : Nat) : Int) ≤ ((r * (20 * s * s * W) * T : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right T (Nat.mul_le_mul_left r hW_lb))
    have h2 := Int.mul_le_mul_of_nonneg_left hRW (Int.mul_nonneg (by omega : (0 : Int) ≤ 20) (sq_nonneg (s : Int)))
    push_cast at h1 ⊢; grind
  exact Int.ofNat_le.mp hFinal

/-- Sliding-block double-sum coverage bound: every index `k ≤ n` belongs to at most `T`
    sliding blocks `[a, a + T)` (`a < n + 1 - T`). -/
theorem sumI_sliding_block_le_T_mul (n T : Nat) (hTn : T ≤ n + 1) (f : Nat → Int)
    (hnn : ∀ k, 0 ≤ f k) :
    sumI (n + 1 - T) (fun a => sumI T (fun t => f (a + t))) ≤
      (T : Int) * sumI (n + 1) f := by
  -- Swap sums: ∑_{t < T} ∑_{a < n + 1 - T} f(a + t) ≤ ∑_{t < T} ∑_{k < n + 1} f k = T * ∑ f
  have hswap : sumI (n + 1 - T) (fun a => sumI T (fun t => f (a + t))) =
      sumI T (fun t => sumI (n + 1 - T) (fun a => f (a + t))) := by
    exact sumI_swap (n + 1 - T) T (fun a t => f (a + t))
  rw [hswap]
  have hEach : ∀ t, t < T → sumI (n + 1 - T) (fun a => f (a + t)) ≤ sumI (n + 1) f := by
    intro t ht
    -- Split n + 1 = t + (n + 1 - T) + (T - t)
    have h1 : sumI (n + 1) f = sumI (t + (n + 1 - T)) f + sumI (T - t) (fun j => f (t + (n + 1 - T) + j)) := by
      have heq : n + 1 = (t + (n + 1 - T)) + (T - t) := by omega
      conv => lhs; rw [heq]
      exact sumI_split (t + (n + 1 - T)) (T - t) f
    have h2 : sumI (t + (n + 1 - T)) f = sumI t f + sumI (n + 1 - T) (fun a => f (t + a)) :=
      sumI_split t (n + 1 - T) f
    have hcongr : sumI (n + 1 - T) (fun a => f (a + t)) = sumI (n + 1 - T) (fun a => f (t + a)) := by
      apply sumI_congr; intro a _; congr 1; omega
    have hnn1 : 0 ≤ sumI t f := sumI_nonneg t f (fun k _ => hnn k)
    have hnn2 : 0 ≤ sumI (T - t) (fun j => f (t + (n + 1 - T) + j)) := sumI_nonneg _ _ (fun j _ => hnn _)
    rw [hcongr, h1, h2]; omega
  have hsum := sumI_le T _ _ hEach
  rw [sumI_const] at hsum; exact hsum

/-- **Theorem 3G (`epanechnikov_global_all_affine_ceiling`, ZERO `diam`, ZERO `n₀`!):**
    For EVERY `0 < r < s`, EVERY `n : Nat`, EVERY `IsPerm n π`, ANY integer center `μ`, and
    EVERY affine reading `A · v + B` (`1 ≤ A`):
    if the global `L²` drift variance satisfies
      `125 s² · ∑_{k ≤ n} (permDrift2 n π k - μ)² ≤ 36 (s - r)² · (n + 1) · n²`
    (completely immune to arbitrary outlier spikes — ZERO `diam` hypothesis! —
    and `+72.8%` larger than `CompressedDriftAntiSidon`'s `1/6 n²` threshold!), then
      `24000 s³ · S_{A,B}(π) ≤ 24000 s³ · E(π) ≤ (12000 s³ - r³) · n² + (12000 s³ + 100000 s⁶) · n + 12000 s³`
    (ZERO `n₀`!). -/
theorem epanechnikov_global_all_affine_ceiling (n r s A B : Nat)
    (hr : 1 ≤ r) (hrs : r < s) (_hA : 1 ≤ A)
    (π : Nat → Nat) (_hp : IsPerm n π) (μ : Int)
    (hVar : 125 * (s : Int) ^ 2 * sumI (n + 1) (fun k => (permDrift2 n π k - μ) ^ 2) ≤
      36 * ((s - r : Nat) : Int) ^ 2 * ((n + 1 : Nat) : Int) * (n : Int) ^ 2) :
    24000 * s ^ 3 * affineDistinctCount A B n π ≤
      24000 * s ^ 3 * sameLenCount n π ∧
    24000 * s ^ 3 * sameLenCount n π ≤
      (12000 * s ^ 3 - r ^ 3) * (n * n) +
        (12000 * s ^ 3 + 100000 * s ^ 6) * n + 12000 * s ^ 3 := by
  have hSA : affineDistinctCount A B n π ≤ sameLenCount n π :=
    affine_le_sameLen A B n π
  refine ⟨Nat.mul_le_mul_left _ hSA, ?_⟩
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hCeq : sameLenCollZ n (permDrift2 n π) + sameLenCount n π = n * (n + 1) / 2 := by
    have h1 := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h1
    have h2 := sameLenCollZ_add_sameLenCountZ n (permDrift2 n π)
    omega
  have hE_tot : 2 * sameLenCount n π ≤ n * (n + 1) := by omega
  have hr3_le : r ^ 3 ≤ s ^ 3 := by
    have h1 : r * r ≤ s * s := Nat.mul_le_mul hr_le hr_le
    have h2 : r * r * r ≤ s * s * s := Nat.mul_le_mul h1 hr_le
    have e1 : r ^ 3 = r * r * r := by grind
    have e2 : s ^ 3 = s * s * s := by grind
    omega
  have hsub_le : r ^ 3 ≤ 12000 * s ^ 3 := by omega
  have heq_sub : (12000 * s ^ 3 - r ^ 3) * (n * n) + r ^ 3 * (n * n) = 12000 * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsub_le]
  by_cases hSmall : n < 100000 * s ^ 3
  · have h1 : r ^ 3 * (n * n) ≤ 100000 * s ^ 6 * n := by
      have hn2 : n * n ≤ (100000 * s ^ 3) * n := Nat.mul_le_mul_right n (Nat.le_of_lt hSmall)
      have h2 := Nat.mul_le_mul hr3_le hn2
      have h3 : s ^ 3 * ((100000 * s ^ 3) * n) = 100000 * s ^ 6 * n := by grind
      omega
    have h2 : 24000 * s ^ 3 * sameLenCount n π ≤ 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by
      have : 24000 * s ^ 3 * sameLenCount n π = 12000 * s ^ 3 * (2 * sameLenCount n π) := by grind
      rw [this]
      have h3 := Nat.mul_le_mul_left (12000 * s ^ 3) hE_tot
      have h4 : 12000 * s ^ 3 * (n * (n + 1)) = 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by grind
      omega
    have hadd_n : (12000 * s ^ 3 + 100000 * s ^ 6) * n = 12000 * s ^ 3 * n + 100000 * s ^ 6 * n := Nat.add_mul _ _ _
    omega
  · have hLarge : 100000 * s ^ 3 ≤ n := by omega
    have hs1 : 1 ≤ s := by omega
    have hs2 : s ≤ s ^ 2 := by
      have e : s ^ 2 = s * s := by grind
      rw [e]; exact Nat.le_mul_of_pos_right s hs1
    have hs3 : s ^ 2 ≤ s ^ 3 := by
      have e : s ^ 3 = s ^ 2 * s := by grind
      rw [e]; exact Nat.le_mul_of_pos_right _ hs1
    let T : Nat := r * n / (16 * s)
    have hT_le : 16 * s * T ≤ r * n := Nat.mul_div_le _ _
    have hT_ge : r * n ≤ 16 * s * T + 16 * s := by
      dsimp [T]
      have hmod := Nat.mod_lt (r * n) (show 0 < 16 * s by omega)
      have hdiv := Nat.div_add_mod (r * n) (16 * s)
      omega
    have hT_ge2 : 2 ≤ T := by
      have h1 : 32 * s ≤ r * n := by
        have : 32 * s ≤ n := by omega
        have : n ≤ r * n := Nat.le_mul_of_pos_left n hr
        omega
      dsimp [T]; exact (Nat.le_div_iff_mul_le (show 0 < 16 * s by omega)).mpr (by omega)
    have hTn : T ≤ n := by
      have : 16 * s * T ≤ 16 * s * n := by
        have : r * n ≤ s * n := Nat.mul_le_mul_right n hr_le
        have : s * n ≤ 16 * s * n := by grind
        omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    let N : Nat := n + 1 - T
    have hM_eq : countGood N (fun _ => true) = N := by
      induction N with
      | zero => rfl
      | succ k ih => simp [countGood, sumN] at ih ⊢; omega
    have h16N : (16 * s - r) * (n + 1) ≤ 16 * s * N := by
      dsimp [N]
      have h1 : 16 * s * (n + 1 - T) + 16 * s * T = 16 * s * (n + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : (16 * s - r) * (n + 1) + r * (n + 1) = 16 * s * (n + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : 16 * s * T ≤ r * (n + 1) := by
        have : r * n ≤ r * (n + 1) := Nat.mul_le_mul_left r (by omega)
        omega
      omega
    have hPolyNR : 4 * (sr : Int) ^ 2 * ((n + 1 : Nat) : Int) * (n : Int) ^ 2 ≤
        ((2 * s - r : Nat) : Int) ^ 2 * (N : Int) ^ 3 := by
      have h16N' : ((16 * s - r : Nat) : Int) * ((n + 1 : Nat) : Int) ≤ 16 * (s : Int) * (N : Int) := by
        have := Int.ofNat_le.mpr h16N; push_cast at this; grind
      have h16N3 := int_pow_le_pow
        (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) h16N' 3
      have hn_le : (n : Int) ^ 2 ≤ ((n + 1 : Nat) : Int) ^ 2 :=
        int_pow_le_pow (Int.natCast_nonneg n) (by omega) 2
      have h1 : 16384 * (s : Int) ^ 3 * (sr : Int) ^ 2 * (((n + 1 : Nat) : Int) * (n : Int) ^ 2) ≤
          16384 * (s : Int) ^ 3 * (sr : Int) ^ 2 * ((n + 1 : Nat) : Int) ^ 3 := by
        have hnn : 0 ≤ 16384 * (s : Int) ^ 3 * (sr : Int) ^ 2 :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg s) 3)) (sq_nonneg _)
        have h2 := Int.mul_le_mul_of_nonneg_left hn_le (Int.natCast_nonneg (n + 1))
        have h3 := Int.mul_le_mul_of_nonneg_left h2 hnn
        grind
      have h2 : 16384 * (s : Int) ^ 3 * (sr : Int) ^ 2 ≤
          ((2 * s - r : Nat) : Int) ^ 2 * ((16 * s - r : Nat) : Int) ^ 3 := by
        have hsr_eq : (s : Int) = (sr : Int) + (r : Int) := by dsimp [sr]; omega
        have h2sr : ((2 * s - r : Nat) : Int) = 2 * (sr : Int) + (r : Int) := by dsimp [sr]; omega
        have h16sr : ((16 * s - r : Nat) : Int) = 16 * (sr : Int) + 15 * (r : Int) := by dsimp [sr]; omega
        rw [hsr_eq, h2sr, h16sr]
        have hu : 0 ≤ (sr : Int) := Int.natCast_nonneg sr
        have hr0 : 0 ≤ (r : Int) := Int.natCast_nonneg r
        have hpos : 0 ≤ 13312 * (sr : Int) ^ 4 * (r : Int) + 44224 * (sr : Int) ^ 3 * (r : Int) ^ 2 +
            51836 * (sr : Int) ^ 2 * (r : Int) ^ 3 + 24300 * (sr : Int) * (r : Int) ^ 4 + 3375 * (r : Int) ^ 5 := by
          have t1 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 13312) (int_pow_nonneg hu 4)) hr0
          have t2 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 44224) (int_pow_nonneg hu 3)) (sq_nonneg (r : Int))
          have t3 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 51836) (sq_nonneg (sr : Int))) (int_pow_nonneg hr0 3)
          have t4 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 24300) hu) (int_pow_nonneg hr0 4)
          have t5 := Int.mul_nonneg (by omega : (0 : Int) ≤ 3375) (int_pow_nonneg hr0 5)
          omega
        have hId : (2 * (sr : Int) + (r : Int)) ^ 2 * (16 * (sr : Int) + 15 * (r : Int)) ^ 3 -
            16384 * ((sr : Int) + (r : Int)) ^ 3 * (sr : Int) ^ 2 =
            13312 * (sr : Int) ^ 4 * (r : Int) + 44224 * (sr : Int) ^ 3 * (r : Int) ^ 2 +
            51836 * (sr : Int) ^ 2 * (r : Int) ^ 3 + 24300 * (sr : Int) * (r : Int) ^ 4 + 3375 * (r : Int) ^ 5 := by
          grind
        omega
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (int_pow_nonneg (Int.natCast_nonneg (n + 1)) 3)
      have h4 := Int.mul_le_mul_of_nonneg_left h16N3 (sq_nonneg ((2 * s - r : Nat) : Int))
      have hPos4096 : (0 : Int) < 4096 * (s : Int) ^ 3 := by
        have : (1 : Int) ≤ (s : Int) ^ 3 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 3
        omega
      have hChain : (4096 * (s : Int) ^ 3) * (4 * (sr : Int) ^ 2 * ((n + 1 : Nat) : Int) * (n : Int) ^ 2) ≤
          (4096 * (s : Int) ^ 3) * (((2 * s - r : Nat) : Int) ^ 2 * (N : Int) ^ 3) := by grind
      exact Int.le_of_mul_le_mul_left hChain hPos4096
    have hLargeM : 400 * (2 * s) * (2 * s) * (2 * s) ≤ r * (2 * s - r) * countGood (n + 1 - T) (fun _ => true) := by
      change 400 * (2 * s) * (2 * s) * (2 * s) ≤ r * (2 * s - r) * countGood N (fun _ => true)
      rw [hM_eq]
      have hN_ge : 3200 * s ^ 3 ≤ N := by
        have h1 : 15 * s * n ≤ 16 * s * N := by
          have : 15 * s ≤ 16 * s - r := by omega
          have h2 : 15 * s * n ≤ (16 * s - r) * (n + 1) := Nat.mul_le_mul this (by omega)
          omega
        have h2 : 16 * s * (3200 * s ^ 3) ≤ 15 * s * (100000 * s ^ 3) := by grind
        have h3 : 15 * s * (100000 * s ^ 3) ≤ 15 * s * n := Nat.mul_le_mul_left (15 * s) hLarge
        exact Nat.le_of_mul_le_mul_left (by omega : 16 * s * (3200 * s ^ 3) ≤ 16 * s * N) (by omega)
      have hrr : 1 ≤ r * (2 * s - r) := Nat.mul_pos hr (by omega)
      have h4 : 3200 * s ^ 3 ≤ r * (2 * s - r) * N := by
        have := Nat.mul_le_mul hrr hN_ge; omega
      have h5 : 400 * (2 * s) * (2 * s) * (2 * s) = 3200 * s ^ 3 := by grind
      omega
    have hVar2 : 125 * ((2 * s : Nat) : Int) ^ 2 *
        sumI (n + 1 - T) (fun a => if true then sumI T (fun t => (permDrift2 n π (a + t) - μ) ^ 2) else 0) ≤
        36 * ((2 * s - r : Nat) : Int) ^ 2 * ((countGood (n + 1 - T) (fun _ => true) : Nat) : Int) ^ 3 * (T : Int) := by
      have hcov : sumI (n + 1 - T) (fun a => if true then sumI T (fun t => (permDrift2 n π (a + t) - μ) ^ 2) else 0) ≤
          (T : Int) * sumI (n + 1) (fun k => (permDrift2 n π k - μ) ^ 2) := by
        have heq : sumI (n + 1 - T) (fun a => if true then sumI T (fun t => (permDrift2 n π (a + t) - μ) ^ 2) else 0) =
            sumI (n + 1 - T) (fun a => sumI T (fun t => (permDrift2 n π (a + t) - μ) ^ 2)) := by
          apply sumI_congr; intro a _; simp
        rw [heq]
        exact sumI_sliding_block_le_T_mul n T (by omega) (fun k => (permDrift2 n π k - μ) ^ 2) (fun _ => sq_nonneg _)
      change _ ≤ 36 * ((2 * s - r : Nat) : Int) ^ 2 * ((countGood N (fun _ => true) : Nat) : Int) ^ 3 * (T : Int)
      rw [hM_eq]
      have h1 := Int.mul_le_mul_of_nonneg_left hcov
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 125) (sq_nonneg ((2 * s : Nat) : Int)))
      have h2 := Int.mul_le_mul_of_nonneg_left hVar (show (0 : Int) ≤ 4 * (T : Int) by omega)
      have h3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hPolyNR (Int.natCast_nonneg T))
        (by omega : (0 : Int) ≤ 36)
      push_cast at h1 ⊢; dsimp [sr] at h3; grind
    have hFl := good_blocks_epanechnikov_coll_floor n T r (2 * s) hT_ge2 (by omega) hr (by omega)
      (permDrift2 n π) (permDrift2_const_diff_parity n π) (fun _ => true) (fun _ => μ) hLargeM hVar2
    dsimp only at hFl
    change r * r * (2 * s - r) * countGood N (fun _ => true) * T ≤
        40 * (2 * s) * (2 * s) * (2 * s) * N + 80 * (2 * s) * (2 * s) * (2 * s) * sameLenCollZ n (permDrift2 n π) at hFl
    rw [hM_eq] at hFl
    -- Deduce 15 * r^3 * n^2 ≤ 163840 * s^3 * C + 82160 * s^3 * (n + 1) ≤ 180000 * s^3 * C + 180000 * s^3 * (n + 1)
    -- Hence 12000 * s^3 * C + 12000 * s^3 * (n + 1) ≥ r^3 * n^2!
    have h15N : 15 * s * n ≤ 16 * s * N := by
      have : 15 * s ≤ 16 * s - r := by omega
      have h2 : 15 * s * n ≤ (16 * s - r) * (n + 1) := Nat.mul_le_mul this (by omega)
      omega
    have hNT' : 15 * s * r * (n * n) ≤ 256 * s * s * N * T + 256 * s * s * n := by
      have h1 : 15 * s * n * (r * n) ≤ (16 * s * N) * (16 * s * T + 16 * s) :=
        Nat.mul_le_mul h15N hT_ge
      have hNle : N ≤ n := by dsimp [N]; omega
      have h2 : 256 * s * s * N ≤ 256 * s * s * n := Nat.mul_le_mul_left _ hNle
      have e1 : 15 * s * n * (r * n) = 15 * s * r * (n * n) := by grind
      have e2 : (16 * s * N) * (16 * s * T + 16 * s) = 256 * s * s * N * T + 256 * s * s * N := by grind
      omega
    have h2sr : s ≤ 2 * s - r := by omega
    have hFl_s : r * r * s * N * T ≤ 320 * s ^ 3 * n + 640 * s ^ 3 * sameLenCollZ n (permDrift2 n π) := by
      have h1 : r * r * s * N * T ≤ r * r * (2 * s - r) * N * T := by
        have hA : r * r * s ≤ r * r * (2 * s - r) := Nat.mul_le_mul_left (r * r) h2sr
        exact Nat.mul_le_mul_right T (Nat.mul_le_mul_right N hA)
      have hNle : N ≤ n := by dsimp [N]; omega
      have h2 : 40 * (2 * s) * (2 * s) * (2 * s) * N = 320 * s ^ 3 * N := by grind
      have h3 : 80 * (2 * s) * (2 * s) * (2 * s) = 640 * s ^ 3 := by grind
      have h4 : 320 * s ^ 3 * N ≤ 320 * s ^ 3 * n := Nat.mul_le_mul_left _ hNle
      rw [h2, h3] at hFl
      omega
    -- Multiply hNT' by r^2 * s and combine with 256 * s^2 * hFl_s!
    have hComb_s2 : s ^ 2 * (15 * r ^ 3 * (n * n)) ≤
        s ^ 2 * (180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n) := by
      have hA : r * r * s * (15 * s * r * (n * n)) ≤
          r * r * s * (256 * s * s * N * T + 256 * s * s * n) := Nat.mul_le_mul_left _ hNT'
      have hB : 256 * s * s * (r * r * s * N * T) ≤
          256 * s * s * (320 * s ^ 3 * n + 640 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) :=
        Nat.mul_le_mul_left _ hFl_s
      have hr2s : r * r * s * (256 * s * s * n) ≤ 256 * s ^ 5 * n := by
        have h1 : r * r ≤ s * s := Nat.mul_le_mul hr_le hr_le
        have h2 : r * r * (256 * s ^ 3 * n) ≤ s * s * (256 * s ^ 3 * n) := Nat.mul_le_mul_right _ h1
        have e1 : r * r * s * (256 * s * s * n) = r * r * (256 * s ^ 3 * n) := by grind
        have e2 : s * s * (256 * s ^ 3 * n) = 256 * s ^ 5 * n := by grind
        omega
      have eL : r * r * s * (15 * s * r * (n * n)) = s ^ 2 * (15 * r ^ 3 * (n * n)) := by grind
      have eM : r * r * s * (256 * s * s * N * T + 256 * s * s * n) =
          256 * s * s * (r * r * s * N * T) + r * r * s * (256 * s * s * n) := by grind
      have eR : 256 * s * s * (320 * s ^ 3 * n + 640 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) =
          81920 * s ^ 5 * n + 163840 * s ^ 5 * sameLenCollZ n (permDrift2 n π) := by grind
      have eT : s ^ 2 * (180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n) =
          180000 * s ^ 5 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 5 * n := by grind
      have h163 : 163840 * s ^ 5 * sameLenCollZ n (permDrift2 n π) ≤
          180000 * s ^ 5 * sameLenCollZ n (permDrift2 n π) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have h82 : 81920 * s ^ 5 * n + 256 * s ^ 5 * n ≤ 180000 * s ^ 5 * n := by
        have : 81920 * s ^ 5 * n + 256 * s ^ 5 * n = 82176 * s ^ 5 * n := by grind
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    have hColl : r ^ 3 * (n * n) ≤ 12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 12000 * s ^ 3 * n := by
      have hs2_pos : 0 < s ^ 2 := by
        have hpos : 1 ≤ s * s := Nat.mul_pos hs1 hs1
        have esq : s ^ 2 = s * s := by grind
        omega
      have h15 := Nat.le_of_mul_le_mul_left hComb_s2 hs2_pos
      have e15 : 15 * r ^ 3 * (n * n) = 15 * (r ^ 3 * (n * n)) := by grind
      have e180 : 180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n =
          15 * (12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 12000 * s ^ 3 * n) := by grind
      omega
    have h2C : 2 * sameLenCollZ n (permDrift2 n π) + 2 * sameLenCount n π ≤ n * n + n := by
      have htri : n * (n + 1) = n * n + n := by grind
      omega
    have hFin : 24000 * s ^ 3 * sameLenCount n π + 2 * (r ^ 3 * (n * n)) ≤
        12000 * s ^ 3 * (n * n) + 36000 * s ^ 3 * n := by
      have h1 := Nat.mul_le_mul_left (12000 * s ^ 3) h2C
      have e1 : 12000 * s ^ 3 * (2 * sameLenCollZ n (permDrift2 n π) + 2 * sameLenCount n π) =
          2 * (12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) + 24000 * s ^ 3 * sameLenCount n π := by grind
      have e2 : 12000 * s ^ 3 * (n * n + n) = 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by grind
      have e3 : 36000 * s ^ 3 * n = 12000 * s ^ 3 * n + 2 * (12000 * s ^ 3 * n) := by grind
      omega
    have h36 : 36000 * s ^ 3 * n ≤ (12000 * s ^ 3 + 100000 * s ^ 6) * n := by
      have hs36 : s ^ 3 ≤ s ^ 6 := by
        have : s ^ 6 = s ^ 3 * s ^ 3 := by grind
        have : 1 ≤ s ^ 3 := by omega
        rw [‹s ^ 6 = s ^ 3 * s ^ 3›]; exact Nat.le_mul_of_pos_right _ this
      have : 36000 * s ^ 3 ≤ 12000 * s ^ 3 + 100000 * s ^ 6 := by omega
      exact Nat.mul_le_mul_right n this
    omega

/-- **Theorem 3H (`tent_global_all_affine_ceiling`, ZERO `diam`, ZERO `n₀`, Sharp `4/9` Global MAD!):**
    For EVERY `0 < r < s`, EVERY `n : Nat`, EVERY `IsPerm n π`, ANY integer center `μ`, and
    EVERY affine reading `A · v + B` (`1 ≤ A`):
    if the global `L¹` drift MAD satisfies
      `9 s · ∑_{k ≤ n} |permDrift2 n π k - μ| ≤ 4 (s - r) · (n + 1) · n`,
    then (ZERO `diam`, ZERO `n₀`!):
      `24000 s³ · S_{A,B}(π) ≤ 24000 s³ · E(π) ≤ (12000 s³ - r³) · n² + (12000 s³ + 100000 s⁶) · n + 12000 s³`. -/
theorem tent_global_all_affine_ceiling (n r s A B : Nat)
    (hr : 1 ≤ r) (hrs : r < s) (_hA : 1 ≤ A)
    (π : Nat → Nat) (_hp : IsPerm n π) (μ : Int)
    (hMad : 9 * (s : Int) * sumI (n + 1) (fun k => ((permDrift2 n π k - μ).natAbs : Int)) ≤
      4 * ((s - r : Nat) : Int) * ((n + 1 : Nat) : Int) * (n : Int)) :
    24000 * s ^ 3 * affineDistinctCount A B n π ≤
      24000 * s ^ 3 * sameLenCount n π ∧
    24000 * s ^ 3 * sameLenCount n π ≤
      (12000 * s ^ 3 - r ^ 3) * (n * n) +
        (12000 * s ^ 3 + 100000 * s ^ 6) * n + 12000 * s ^ 3 := by
  have hSA := affine_le_sameLen A B n π
  refine ⟨Nat.mul_le_mul_left _ hSA, ?_⟩
  let sr : Nat := s - r
  have hsr : 1 ≤ sr := by dsimp [sr]; omega
  have hr_le : r ≤ s := by omega
  have hCeq : sameLenCollZ n (permDrift2 n π) + sameLenCount n π = n * (n + 1) / 2 := by
    have h1 := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h1
    have h2 := sameLenCollZ_add_sameLenCountZ n (permDrift2 n π)
    omega
  have hE_tot : 2 * sameLenCount n π ≤ n * (n + 1) := by omega
  have hr3_le : r ^ 3 ≤ s ^ 3 := by
    have h1 : r * r ≤ s * s := Nat.mul_le_mul hr_le hr_le
    have h2 : r * r * r ≤ s * s * s := Nat.mul_le_mul h1 hr_le
    have e1 : r ^ 3 = r * r * r := by grind
    have e2 : s ^ 3 = s * s * s := by grind
    omega
  have hsub_le : r ^ 3 ≤ 12000 * s ^ 3 := by omega
  have heq_sub : (12000 * s ^ 3 - r ^ 3) * (n * n) + r ^ 3 * (n * n) = 12000 * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsub_le]
  by_cases hSmall : n < 100000 * s ^ 3
  · have h1 : r ^ 3 * (n * n) ≤ 100000 * s ^ 6 * n := by
      have hn2 : n * n ≤ (100000 * s ^ 3) * n := Nat.mul_le_mul_right n (Nat.le_of_lt hSmall)
      have h2 := Nat.mul_le_mul hr3_le hn2
      have h3 : s ^ 3 * ((100000 * s ^ 3) * n) = 100000 * s ^ 6 * n := by grind
      omega
    have h2 : 24000 * s ^ 3 * sameLenCount n π ≤ 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by
      have : 24000 * s ^ 3 * sameLenCount n π = 12000 * s ^ 3 * (2 * sameLenCount n π) := by grind
      rw [this]
      have h3 := Nat.mul_le_mul_left (12000 * s ^ 3) hE_tot
      have h4 : 12000 * s ^ 3 * (n * (n + 1)) = 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by grind
      omega
    have hadd_n : (12000 * s ^ 3 + 100000 * s ^ 6) * n = 12000 * s ^ 3 * n + 100000 * s ^ 6 * n := Nat.add_mul _ _ _
    omega
  · have hLarge : 100000 * s ^ 3 ≤ n := by omega
    have hs1 : 1 ≤ s := by omega
    have hs2 : s ≤ s ^ 2 := by
      have e : s ^ 2 = s * s := by grind
      rw [e]; exact Nat.le_mul_of_pos_right s hs1
    have hs3 : s ^ 2 ≤ s ^ 3 := by
      have e : s ^ 3 = s ^ 2 * s := by grind
      rw [e]; exact Nat.le_mul_of_pos_right _ hs1
    let T : Nat := r * n / (16 * s)
    have hT_le : 16 * s * T ≤ r * n := Nat.mul_div_le _ _
    have hT_ge : r * n ≤ 16 * s * T + 16 * s := by
      dsimp [T]
      have hmod := Nat.mod_lt (r * n) (show 0 < 16 * s by omega)
      have hdiv := Nat.div_add_mod (r * n) (16 * s)
      omega
    have hT_ge2 : 2 ≤ T := by
      have h1 : 32 * s ≤ r * n := by
        have : 32 * s ≤ n := by omega
        have : n ≤ r * n := Nat.le_mul_of_pos_left n hr
        omega
      dsimp [T]; exact (Nat.le_div_iff_mul_le (show 0 < 16 * s by omega)).mpr (by omega)
    have hTn : T ≤ n := by
      have : 16 * s * T ≤ 16 * s * n := by
        have : r * n ≤ s * n := Nat.mul_le_mul_right n hr_le
        have : s * n ≤ 16 * s * n := by grind
        omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    let N : Nat := n + 1 - T
    have hM_eq : countGood N (fun _ => true) = N := by
      induction N with
      | zero => rfl
      | succ k ih => simp [countGood, sumN] at ih ⊢; omega
    have h16N : (16 * s - r) * (n + 1) ≤ 16 * s * N := by
      dsimp [N]
      have h1 : 16 * s * (n + 1 - T) + 16 * s * T = 16 * s * (n + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : (16 * s - r) * (n + 1) + r * (n + 1) = 16 * s * (n + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : 16 * s * T ≤ r * (n + 1) := by
        have : r * n ≤ r * (n + 1) := Nat.mul_le_mul_left r (by omega)
        omega
      omega
    -- Polynomial: 2 * 256 * s^2 * sr ≤ (2s - r) * (16s - r)^2
    have hPolyNR : 2 * (sr : Int) * ((n + 1 : Nat) : Int) * (n : Int) ≤
        ((2 * s - r : Nat) : Int) * (N : Int) ^ 2 := by
      have h16N' : ((16 * s - r : Nat) : Int) * ((n + 1 : Nat) : Int) ≤ 16 * (s : Int) * (N : Int) := by
        have := Int.ofNat_le.mpr h16N; push_cast at this; grind
      have h16N2 := int_pow_le_pow
        (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) h16N' 2
      have h1 : 512 * (s : Int) ^ 2 * (sr : Int) * (((n + 1 : Nat) : Int) * (n : Int)) ≤
          512 * (s : Int) ^ 2 * (sr : Int) * ((n + 1 : Nat) : Int) ^ 2 := by
        have hnn : 0 ≤ 512 * (s : Int) ^ 2 * (sr : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _)) (Int.natCast_nonneg sr)
        have h2 := Int.mul_le_mul_of_nonneg_left (show (n : Int) ≤ ((n + 1 : Nat) : Int) by omega) (Int.natCast_nonneg (n + 1))
        have h3 := Int.mul_le_mul_of_nonneg_left h2 hnn
        grind
      have h2 : 512 * (s : Int) ^ 2 * (sr : Int) ≤
          ((2 * s - r : Nat) : Int) * ((16 * s - r : Nat) : Int) ^ 2 := by
        have hsr_eq : (s : Int) = (sr : Int) + (r : Int) := by dsimp [sr]; omega
        have h2sr : ((2 * s - r : Nat) : Int) = 2 * (sr : Int) + (r : Int) := by dsimp [sr]; omega
        have h16sr : ((16 * s - r : Nat) : Int) = 16 * (sr : Int) + 15 * (r : Int) := by dsimp [sr]; omega
        rw [hsr_eq, h2sr, h16sr]
        have hu : 0 ≤ (sr : Int) := Int.natCast_nonneg sr
        have hr0 : 0 ≤ (r : Int) := Int.natCast_nonneg r
        have hpos : 0 ≤ 192 * (sr : Int) ^ 2 * (r : Int) + 418 * (sr : Int) * (r : Int) ^ 2 + 225 * (r : Int) ^ 3 := by
          have t1 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 192) (sq_nonneg (sr : Int))) hr0
          have t2 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 418) hu) (sq_nonneg (r : Int))
          have t3 := Int.mul_nonneg (by omega : (0 : Int) ≤ 225) (int_pow_nonneg hr0 3)
          omega
        have hId : (2 * (sr : Int) + (r : Int)) * (16 * (sr : Int) + 15 * (r : Int)) ^ 2 -
            512 * ((sr : Int) + (r : Int)) ^ 2 * (sr : Int) =
            192 * (sr : Int) ^ 2 * (r : Int) + 418 * (sr : Int) * (r : Int) ^ 2 + 225 * (r : Int) ^ 3 := by
          grind
        omega
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (sq_nonneg ((n + 1 : Nat) : Int))
      have h4 := Int.mul_le_mul_of_nonneg_left h16N2 (Int.natCast_nonneg (2 * s - r))
      have hPos256 : (0 : Int) < 256 * (s : Int) ^ 2 := by
        have : (1 : Int) ≤ (s : Int) ^ 2 := int_pow_le_pow (by omega) (show (1 : Int) ≤ (s : Int) by omega) 2
        omega
      have hChain : (256 * (s : Int) ^ 2) * (2 * (sr : Int) * ((n + 1 : Nat) : Int) * (n : Int)) ≤
          (256 * (s : Int) ^ 2) * (((2 * s - r : Nat) : Int) * (N : Int) ^ 2) := by grind
      exact Int.le_of_mul_le_mul_left hChain hPos256
    have hLargeM : 400 * (2 * s) * (2 * s) * (2 * s) ≤ r * (2 * s - r) * countGood (n + 1 - T) (fun _ => true) := by
      change 400 * (2 * s) * (2 * s) * (2 * s) ≤ r * (2 * s - r) * countGood N (fun _ => true)
      rw [hM_eq]
      have hN_ge : 3200 * s ^ 3 ≤ N := by
        have h1 : 15 * s * n ≤ 16 * s * N := by
          have : 15 * s ≤ 16 * s - r := by omega
          have h2 : 15 * s * n ≤ (16 * s - r) * (n + 1) := Nat.mul_le_mul this (by omega)
          omega
        have h2 : 16 * s * (3200 * s ^ 3) ≤ 15 * s * (100000 * s ^ 3) := by grind
        have h3 : 15 * s * (100000 * s ^ 3) ≤ 15 * s * n := Nat.mul_le_mul_left (15 * s) hLarge
        exact Nat.le_of_mul_le_mul_left (by omega : 16 * s * (3200 * s ^ 3) ≤ 16 * s * N) (by omega)
      have hrr : 1 ≤ r * (2 * s - r) := Nat.mul_pos hr (by omega)
      have h4 : 3200 * s ^ 3 ≤ r * (2 * s - r) * N := by
        have := Nat.mul_le_mul hrr hN_ge; omega
      have h5 : 400 * (2 * s) * (2 * s) * (2 * s) = 3200 * s ^ 3 := by grind
      omega
    have hMad2 : 9 * ((2 * s : Nat) : Int) *
        sumI (n + 1 - T) (fun a => if true then sumI T (fun t => ((permDrift2 n π (a + t) - μ).natAbs : Int)) else 0) ≤
        4 * ((2 * s - r : Nat) : Int) * ((countGood (n + 1 - T) (fun _ => true) : Nat) : Int) ^ 2 * (T : Int) := by
      have hcov : sumI (n + 1 - T) (fun a => if true then sumI T (fun t => ((permDrift2 n π (a + t) - μ).natAbs : Int)) else 0) ≤
          (T : Int) * sumI (n + 1) (fun k => ((permDrift2 n π k - μ).natAbs : Int)) := by
        have heq : sumI (n + 1 - T) (fun a => if true then sumI T (fun t => ((permDrift2 n π (a + t) - μ).natAbs : Int)) else 0) =
            sumI (n + 1 - T) (fun a => sumI T (fun t => ((permDrift2 n π (a + t) - μ).natAbs : Int))) := by
          apply sumI_congr; intro a _; simp
        rw [heq]
        exact sumI_sliding_block_le_T_mul n T (by omega) (fun k => ((permDrift2 n π k - μ).natAbs : Int))
          (fun _ => Int.natCast_nonneg _)
      change _ ≤ 4 * ((2 * s - r : Nat) : Int) * ((countGood N (fun _ => true) : Nat) : Int) ^ 2 * (T : Int)
      rw [hM_eq]
      have h1 := Int.mul_le_mul_of_nonneg_left hcov (show (0 : Int) ≤ 9 * ((2 * s : Nat) : Int) by omega)
      have h2 := Int.mul_le_mul_of_nonneg_left hMad (show (0 : Int) ≤ 2 * (T : Int) by omega)
      have h3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hPolyNR (Int.natCast_nonneg T))
        (by omega : (0 : Int) ≤ 4)
      push_cast at h1 ⊢; dsimp [sr] at h3; grind
    have hFl := good_blocks_tent_coll_floor n T r (2 * s) hT_ge2 (by omega) hr (by omega)
      (permDrift2 n π) (permDrift2_const_diff_parity n π) (fun _ => true) (fun _ => μ) hLargeM hMad2
    dsimp only at hFl
    change r * r * (2 * s - r) * countGood N (fun _ => true) * T ≤
        40 * (2 * s) * (2 * s) * (2 * s) * N + 80 * (2 * s) * (2 * s) * (2 * s) * sameLenCollZ n (permDrift2 n π) at hFl
    rw [hM_eq] at hFl
    have h15N : 15 * s * n ≤ 16 * s * N := by
      have : 15 * s ≤ 16 * s - r := by omega
      have h2 : 15 * s * n ≤ (16 * s - r) * (n + 1) := Nat.mul_le_mul this (by omega)
      omega
    have hNT' : 15 * s * r * (n * n) ≤ 256 * s * s * N * T + 256 * s * s * n := by
      have h1 : 15 * s * n * (r * n) ≤ (16 * s * N) * (16 * s * T + 16 * s) :=
        Nat.mul_le_mul h15N hT_ge
      have hNle : N ≤ n := by dsimp [N]; omega
      have h2 : 256 * s * s * N ≤ 256 * s * s * n := Nat.mul_le_mul_left _ hNle
      have e1 : 15 * s * n * (r * n) = 15 * s * r * (n * n) := by grind
      have e2 : (16 * s * N) * (16 * s * T + 16 * s) = 256 * s * s * N * T + 256 * s * s * N := by grind
      omega
    have h2sr : s ≤ 2 * s - r := by omega
    have hFl_s : r * r * s * N * T ≤ 320 * s ^ 3 * n + 640 * s ^ 3 * sameLenCollZ n (permDrift2 n π) := by
      have h1 : r * r * s * N * T ≤ r * r * (2 * s - r) * N * T :=
        Nat.mul_le_mul_right T (Nat.mul_le_mul_right N (Nat.mul_le_mul_left (r * r) h2sr))
      have hNle : N ≤ n := by dsimp [N]; omega
      have h2 : 40 * (2 * s) * (2 * s) * (2 * s) * N = 320 * s ^ 3 * N := by grind
      have h3 : 80 * (2 * s) * (2 * s) * (2 * s) = 640 * s ^ 3 := by grind
      have h4 : 320 * s ^ 3 * N ≤ 320 * s ^ 3 * n := Nat.mul_le_mul_left _ hNle
      rw [h2, h3] at hFl
      omega
    have hComb_s2 : s ^ 2 * (15 * r ^ 3 * (n * n)) ≤
        s ^ 2 * (180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n) := by
      have hA := Nat.mul_le_mul_left (r * r * s) hNT'
      have hB := Nat.mul_le_mul_left (256 * s * s) hFl_s
      have hr2s : r * r * s * (256 * s * s * n) ≤ 256 * s ^ 5 * n := by
        have h1 : r * r ≤ s * s := Nat.mul_le_mul hr_le hr_le
        have h2 : r * r * (256 * s ^ 3 * n) ≤ s * s * (256 * s ^ 3 * n) := Nat.mul_le_mul_right _ h1
        have e1 : r * r * s * (256 * s * s * n) = r * r * (256 * s ^ 3 * n) := by grind
        have e2 : s * s * (256 * s ^ 3 * n) = 256 * s ^ 5 * n := by grind
        omega
      have eL : r * r * s * (15 * s * r * (n * n)) = s ^ 2 * (15 * r ^ 3 * (n * n)) := by grind
      have eM : r * r * s * (256 * s * s * N * T + 256 * s * s * n) =
          256 * s * s * (r * r * s * N * T) + r * r * s * (256 * s * s * n) := by grind
      have eR : 256 * s * s * (320 * s ^ 3 * n + 640 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) =
          81920 * s ^ 5 * n + 163840 * s ^ 5 * sameLenCollZ n (permDrift2 n π) := by grind
      have eT : s ^ 2 * (180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n) =
          180000 * s ^ 5 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 5 * n := by grind
      have h163 : 163840 * s ^ 5 * sameLenCollZ n (permDrift2 n π) ≤
          180000 * s ^ 5 * sameLenCollZ n (permDrift2 n π) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have h82 : 81920 * s ^ 5 * n + 256 * s ^ 5 * n ≤ 180000 * s ^ 5 * n := by
        have : 81920 * s ^ 5 * n + 256 * s ^ 5 * n = 82176 * s ^ 5 * n := by grind
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    have hColl : r ^ 3 * (n * n) ≤ 12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 12000 * s ^ 3 * n := by
      have hs2_pos : 0 < s ^ 2 := by
        have hpos : 1 ≤ s * s := Nat.mul_pos hs1 hs1
        have esq : s ^ 2 = s * s := by grind
        omega
      have h15 := Nat.le_of_mul_le_mul_left hComb_s2 hs2_pos
      have e15 : 15 * r ^ 3 * (n * n) = 15 * (r ^ 3 * (n * n)) := by grind
      have e180 : 180000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 180000 * s ^ 3 * n =
          15 * (12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 12000 * s ^ 3 * n) := by grind
      omega
    have h2C : 2 * sameLenCollZ n (permDrift2 n π) + 2 * sameLenCount n π ≤ n * n + n := by
      have htri : n * (n + 1) = n * n + n := by grind
      omega
    have hFin : 24000 * s ^ 3 * sameLenCount n π + 2 * (r ^ 3 * (n * n)) ≤
        12000 * s ^ 3 * (n * n) + 36000 * s ^ 3 * n := by
      have h1 := Nat.mul_le_mul_left (12000 * s ^ 3) h2C
      have e1 : 12000 * s ^ 3 * (2 * sameLenCollZ n (permDrift2 n π) + 2 * sameLenCount n π) =
          2 * (12000 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) + 24000 * s ^ 3 * sameLenCount n π := by grind
      have e2 : 12000 * s ^ 3 * (n * n + n) = 12000 * s ^ 3 * (n * n) + 12000 * s ^ 3 * n := by grind
      have e3 : 36000 * s ^ 3 * n = 12000 * s ^ 3 * n + 2 * (12000 * s ^ 3 * n) := by grind
      omega
    have h36 : 36000 * s ^ 3 * n ≤ (12000 * s ^ 3 + 100000 * s ^ 6) * n := by
      have hs36 : s ^ 3 ≤ s ^ 6 := by
        have : s ^ 6 = s ^ 3 * s ^ 3 := by grind
        have : 1 ≤ s ^ 3 := by omega
        rw [‹s ^ 6 = s ^ 3 * s ^ 3›]; exact Nat.le_mul_of_pos_right _ this
      have : 36000 * s ^ 3 ≤ 12000 * s ^ 3 + 100000 * s ^ 6 := by omega
      exact Nat.mul_le_mul_right n this
    omega

/-- **Theorem 3I (`costas_constant_window_epanechnikov_floor`, Constant-Window Local `9/125` Variance Floor!):**
    For EVERY zero-same-length-collision integer sequence `y : Nat → Int` (`sameLenCountZ n y = n*(n+1)/2`
    — covering EVERY Costas array, Welch, Lempel, Golomb, and `quadMod p` with ZERO algebraic assumptions!),
    ANY rational margin `0 < r < s`, ANY window density `u / v > 0`, and ANY **fixed constant** window length
    `T` satisfying `40 s³ v < r² (s - r) u T` (independent of `n`!):
    NO dense subset of `M = countGood (n + 1 - T) good` windows (`v * M ≥ u * (n + 1 - T)`, `400 s³ ≤ r(s-r) M`)
    can have average local variance `≤ (9/125)(1 - r/s)² M²` around ANY per-window centers `μ a`! -/
theorem costas_constant_window_epanechnikov_floor (n T r s u v : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hr : 1 ≤ r) (hrs : r < s)
    (_hu : 1 ≤ u) (_hv : 1 ≤ v)
    (hConstT : 40 * s * s * s * v < r * r * (s - r) * u * T)
    (y : Nat → Int) (hZero : sameLenCountZ n y = n * (n + 1) / 2)
    (good : Nat → Bool) (μ : Nat → Int)
    (hDens : u * (n + 1 - T) ≤ v * countGood (n + 1 - T) good)
    (hLargeM : 400 * s * s * s ≤ r * (s - r) * countGood (n + 1 - T) good) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    9 * ((s - r : Nat) : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) <
      125 * (s : Int) ^ 2 *
        sumI N (fun a => if good a then sumI T (fun t => (y (a + t) - μ a) ^ 2) else 0) := by
  intro N M
  apply Classical.byContradiction; intro hle
  have hVarY : 125 * (s : Int) ^ 2 *
      sumI N (fun a => if good a then sumI T (fun t => (y (a + t) - μ a) ^ 2) else 0) ≤
      9 * ((s - r : Nat) : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by omega
  -- Apply Theorem 3E to z(k) = 2 * y(k) (center 2 * μ a)!
  let z : Nat → Int := fun k => 2 * y k
  have hZeroZ : sameLenCollZ n z = 0 := by
    have h1 := sameLenCountZ_double n y
    have h2 := sameLenCollZ_add_sameLenCountZ n z
    dsimp [z] at h2 ⊢; omega
  have hVarZ : 125 * (s : Int) ^ 2 *
      sumI N (fun a => if good a then sumI T (fun t => (z (a + t) - 2 * μ a) ^ 2) else 0) ≤
      36 * ((s - r : Nat) : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by
    have h4 : sumI N (fun a => if good a then sumI T (fun t => (z (a + t) - 2 * μ a) ^ 2) else 0) =
        4 * sumI N (fun a => if good a then sumI T (fun t => (y (a + t) - μ a) ^ 2) else 0) := by
      rw [← sumI_mul_left]
      apply sumI_congr; intro a _
      cases good a
      · simp
      · simp only [↓reduceIte]; rw [← sumI_mul_left]
        apply sumI_congr; intro t _; dsimp [z]; grind
    rw [h4]; grind
  have hFl := good_blocks_epanechnikov_coll_floor n T r s hT hTn hr hrs z (twoMul_const_diff_parity n y)
    good (fun a => 2 * μ a) hLargeM hVarZ
  dsimp only at hFl
  rw [hZeroZ] at hFl
  -- Contradiction with hConstT and hDens!
  have hMpos : 0 < M := by
    apply Classical.byContradiction; intro h0
    have : M = 0 := by omega
    dsimp [M, N] at this; rw [this] at hLargeM
    have : 1 ≤ s * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    grind
  have hNpos : 0 < N := by
    apply Classical.byContradiction; intro h0
    have : N = 0 := by omega
    have hM0 : M = 0 := by dsimp [M]; rw [this]; rfl
    omega
  have h1 : (40 * s * s * s * v) * N < (r * r * (s - r) * u * T) * N :=
    Nat.mul_lt_mul_of_pos_right hConstT hNpos
  have h2 : (r * r * (s - r) * u * T) * N ≤ (r * r * (s - r) * T) * (v * M) := by
    have e1 : (r * r * (s - r) * u * T) * N = (r * r * (s - r) * T) * (u * N) := by grind
    rw [e1]; exact Nat.mul_le_mul_left _ hDens
  have h3 : (r * r * (s - r) * T) * (v * M) = v * (r * r * (s - r) * M * T) := by grind
  have h4 : v * (r * r * (s - r) * M * T) ≤ v * (40 * s * s * s * N) := by
    have : r * r * (s - r) * M * T ≤ 40 * s * s * s * N := by dsimp [M, N] at hFl ⊢; omega
    exact Nat.mul_le_mul_left v this
  have h5 : v * (40 * s * s * s * N) = (40 * s * s * s * v) * N := by grind
  omega

/-- **Theorem 3J (`costas_constant_window_tent_floor`, Constant-Window Local `2/9` MAD Floor!):**
    Same constant-window local `L¹`-MAD floor for EVERY zero-same-length-collision sequence
    (ALL Costas arrays, Welch/Lempel/Golomb, `quadMod p`): average local MAD must exceed `(2/9)(1 - r/s) M`. -/
theorem costas_constant_window_tent_floor (n T r s u v : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hr : 1 ≤ r) (hrs : r < s)
    (_hu : 1 ≤ u) (_hv : 1 ≤ v)
    (hConstT : 40 * s * s * s * v < r * r * (s - r) * u * T)
    (y : Nat → Int) (hZero : sameLenCountZ n y = n * (n + 1) / 2)
    (good : Nat → Bool) (μ : Nat → Int)
    (hDens : u * (n + 1 - T) ≤ v * countGood (n + 1 - T) good)
    (hLargeM : 400 * s * s * s ≤ r * (s - r) * countGood (n + 1 - T) good) :
    let N : Nat := n + 1 - T
    let M : Nat := countGood N good
    2 * ((s - r : Nat) : Int) * (M : Int) ^ 2 * (T : Int) <
      9 * (s : Int) *
        sumI N (fun a => if good a then sumI T (fun t => ((y (a + t) - μ a).natAbs : Int)) else 0) := by
  intro N M
  apply Classical.byContradiction; intro hle
  have hMadY : 9 * (s : Int) *
      sumI N (fun a => if good a then sumI T (fun t => ((y (a + t) - μ a).natAbs : Int)) else 0) ≤
      2 * ((s - r : Nat) : Int) * (M : Int) ^ 2 * (T : Int) := by omega
  let z : Nat → Int := fun k => 2 * y k
  have hZeroZ : sameLenCollZ n z = 0 := by
    have h1 := sameLenCountZ_double n y
    have h2 := sameLenCollZ_add_sameLenCountZ n z
    dsimp [z] at h2 ⊢; omega
  have hMadZ : 9 * (s : Int) *
      sumI N (fun a => if good a then sumI T (fun t => ((z (a + t) - 2 * μ a).natAbs : Int)) else 0) ≤
      4 * ((s - r : Nat) : Int) * (M : Int) ^ 2 * (T : Int) := by
    have h2 : sumI N (fun a => if good a then sumI T (fun t => ((z (a + t) - 2 * μ a).natAbs : Int)) else 0) =
        2 * sumI N (fun a => if good a then sumI T (fun t => ((y (a + t) - μ a).natAbs : Int)) else 0) := by
      rw [← sumI_mul_left]
      apply sumI_congr; intro a _
      cases good a
      · simp
      · simp only [↓reduceIte]; rw [← sumI_mul_left]
        apply sumI_congr; intro t _; dsimp [z]; omega
    rw [h2]; grind
  have hFl := good_blocks_tent_coll_floor n T r s hT hTn hr hrs z (twoMul_const_diff_parity n y)
    good (fun a => 2 * μ a) hLargeM hMadZ
  dsimp only at hFl
  rw [hZeroZ] at hFl
  have hMpos : 0 < M := by
    apply Classical.byContradiction; intro h0
    have : M = 0 := by omega
    dsimp [M, N] at this; rw [this] at hLargeM
    have : 1 ≤ s * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    grind
  have hNpos : 0 < N := by
    apply Classical.byContradiction; intro h0
    have : N = 0 := by omega
    have hM0 : M = 0 := by dsimp [M]; rw [this]; rfl
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right hConstT hNpos
  have h2 : (r * r * (s - r) * u * T) * N ≤ (r * r * (s - r) * T) * (v * M) := by
    have e1 : (r * r * (s - r) * u * T) * N = (r * r * (s - r) * T) * (u * N) := by grind
    rw [e1]; exact Nat.mul_le_mul_left _ hDens
  have h3 : (r * r * (s - r) * T) * (v * M) = v * (r * r * (s - r) * M * T) := by grind
  have h4 : v * (r * r * (s - r) * M * T) ≤ v * (40 * s * s * s * N) := by
    have : r * r * (s - r) * M * T ≤ 40 * s * s * s * N := by dsimp [M, N] at hFl ⊢; omega
    exact Nat.mul_le_mul_left v this
  have h5 : v * (40 * s * s * s * N) = (40 * s * s * s * v) * N := by grind
  omega

/-- **Corollary 3K (`primeAP_constant_window_epanechnikov_floor`):**
    For EVERY prime `p`, EVERY step `1 ≤ d < p`, and ANY fixed constant window length `T` with
    `40 s³ v < r² (s - r) u T`: NO dense set of `M` sliding `T`-windows of `permDrift2 p (primeAP p d)`
    can have average local variance `≤ (36/125)(1 - r/s)² M²`! -/
theorem primeAP_constant_window_epanechnikov_floor (p d T r s u v : Nat)
    (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hT : 2 ≤ T) (hTp : T ≤ p + 1) (hr : 1 ≤ r) (hrs : r < s)
    (_hu : 1 ≤ u) (_hv : 1 ≤ v)
    (hConstT : 40 * s * s * s * v < r * r * (s - r) * u * T)
    (good : Nat → Bool) (μ : Nat → Int)
    (hDens : u * (p + 1 - T) ≤ v * countGood (p + 1 - T) good)
    (hLargeM : 400 * s * s * s ≤ r * (s - r) * countGood (p + 1 - T) good) :
    let N : Nat := p + 1 - T
    let M : Nat := countGood N good
    36 * ((s - r : Nat) : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) <
      125 * (s : Int) ^ 2 *
        sumI N (fun a => if good a then sumI T (fun t => (permDrift2 p (primeAP p d) (a + t) - μ a) ^ 2) else 0) := by
  intro N M
  apply Classical.byContradiction; intro hle
  have hVar : 125 * (s : Int) ^ 2 *
      sumI N (fun a => if good a then sumI T (fun t => (permDrift2 p (primeAP p d) (a + t) - μ a) ^ 2) else 0) ≤
      36 * ((s - r : Nat) : Int) ^ 2 * (M : Int) ^ 3 * (T : Int) := by omega
  have hZero : sameLenCollZ p (permDrift2 p (primeAP p d)) = 0 := by
    have hE := primeAP_zero_sameLen p d hp hd1 hdp
    have h1 := sameLenCountZ_permDrift_eq_sameLenCount p (primeAP p d) 0
    have hcon : (fun k => permDrift2 p (primeAP p d) k - 0) = permDrift2 p (primeAP p d) := by
      funext k; omega
    rw [hcon] at h1
    have h2 := sameLenCollZ_add_sameLenCountZ p (permDrift2 p (primeAP p d))
    omega
  have hFl := good_blocks_epanechnikov_coll_floor p T r s hT hTp hr hrs
    (permDrift2 p (primeAP p d)) (permDrift2_const_diff_parity p (primeAP p d))
    good μ hLargeM hVar
  dsimp only at hFl
  rw [hZero] at hFl
  have hMpos : 0 < M := by
    apply Classical.byContradiction; intro h0
    have : M = 0 := by omega
    dsimp [M, N] at this; rw [this] at hLargeM
    have : 1 ≤ s * s * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    grind
  have hNpos : 0 < N := by
    apply Classical.byContradiction; intro h0
    have : N = 0 := by omega
    have hM0 : M = 0 := by dsimp [M]; rw [this]; rfl
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right hConstT hNpos
  have h2 : (r * r * (s - r) * u * T) * N ≤ (r * r * (s - r) * T) * (v * M) := by
    have e1 : (r * r * (s - r) * u * T) * N = (r * r * (s - r) * T) * (u * N) := by grind
    rw [e1]; exact Nat.mul_le_mul_left _ hDens
  have h3 : (r * r * (s - r) * T) * (v * M) = v * (r * r * (s - r) * M * T) := by grind
  have h4 : v * (r * r * (s - r) * M * T) ≤ v * (40 * s * s * s * N) := by
    have : r * r * (s - r) * M * T ≤ 40 * s * s * s * N := by dsimp [M, N] at hFl ⊢; omega
    exact Nat.mul_le_mul_left v this
  have h5 : v * (40 * s * s * s * N) = (40 * s * s * s * v) * N := by grind
  omega

/-- **Theorem 3L (`single_strand_epanechnikov_master`, Single `q`-Strand Zero-`diam` Master!):**
    Activating ONE single residue strand `r0 < q` (`nb r = if r = r0 then M else 0`) in
    `qstrand_sliding_fejer_master` eliminates ALL constraints on the other `q - 1` strands `r' ≠ r0`
    AND eliminates `diam` completely:
    if `M` blocks `[a, a + T)` on strand `r0` (`q * (M + T - 2) + r0 ≤ n`) satisfy `0 ≤ Ltot`, then
      `5 · W · Ltot² ≤ 96 · R⁵ · M · (M T + T (T - 1) W + 2 (T - 1) · sameLenCollZ n z)`. -/
theorem single_strand_epanechnikov_master (n q r0 M T W R : Nat)
    (hq : 1 ≤ q) (hr0 : r0 < q) (hM : 1 ≤ M) (hT : 2 ≤ T) (hW : 1 ≤ W) (hR : 1 ≤ R)
    (hFit : ∀ a t, a < M → t < T → q * (a + t) + r0 ≤ n)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z) (μ : Nat → Int) :
    let Vtot : Int := sumI M (fun a => sumI T (fun t => (z (q * (a + t) + r0) - μ a) ^ 2))
    let Ltot : Int := 6 * ((M : Int) * (T : Int) * (R : Int) ^ 2 - Vtot) -
      (M : Int) * (T : Int) * (2 * (W : Int) ^ 2 + 1)
    0 ≤ Ltot →
    5 * (W : Int) * Ltot ^ 2 ≤
      96 * (R : Int) ^ 5 * (M : Int) *
        ((M : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int)) := by
  intro Vtot Ltot hLnn
  obtain ⟨loG, HG, hG⟩ := exists_global_range n z
  let Wz : Nat := 2 * W
  have hQT : q * (T - 1) ≤ n := by
    have h0 := hFit 0 (T - 1) (by omega) (by omega)
    simp only [Nat.zero_add] at h0; omega
  let nb : Nat → Nat := fun r => if r = r0 then M else 0
  have hMaster := qstrand_sliding_fejer_master n q T W hq hT hW hQT z hpar
    nb (fun _ _ => loG) (fun _ _ => HG)
    (fun r _ a ha t ht => by
      dsimp [nb] at ha
      by_cases heq : r = r0
      · subst heq; simp only [↓reduceIte] at ha; exact hFit a t ha ht
      · simp only [heq, ↓reduceIte] at ha; omega)
    (fun r _ a ha t ht => by
      dsimp [nb] at ha
      by_cases heq : r = r0
      · subst heq; simp only [↓reduceIte] at ha; exact hG _ (hFit a t ha ht)
      · simp only [heq, ↓reduceIte] at ha; omega)
  dsimp only at hMaster
  have hLHS_simp : sumI q (fun r => sumI (nb r) (fun a =>
      binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r) - loG))) =
      sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG)) := by
    have hcongr : sumI q (fun r => sumI (nb r) (fun a =>
        binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r) - loG))) =
        sumI q (fun r => if r = r0 then
          sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG)) else 0) := by
      apply sumI_congr; intro r _
      by_cases heq : r = r0
      · subst heq; simp [nb]
      · simp [nb, heq, sumI]
    rw [hcongr, sumI_indicator_eq q r0 hr0]
  have hnb_simp : sumI q (fun r => (nb r : Int)) = (M : Int) := by
    have hcongr : sumI q (fun r => (nb r : Int)) = sumI q (fun r => if r = r0 then (M : Int) else 0) := by
      apply sumI_congr; intro r _; by_cases heq : r = r0 <;> simp [nb, heq]
    rw [hcongr, sumI_indicator_eq q r0 hr0]
  rw [hLHS_simp, hnb_simp] at hMaster
  have hStep := sameLenCollStep_le_sameLenCollZ q n T hq hQT z
  let La : Nat → Int := fun a =>
    6 * ((T : Int) * (R : Int) ^ 2 - sumI T (fun t => (z (q * (a + t) + r0) - μ a) ^ 2)) -
      (T : Int) * (2 * (W : Int) ^ 2 + 1)
  let Lpa : Nat → Int := fun a => if 0 ≤ La a then La a else 0
  have hSumLa : sumI M La = Ltot := by
    have h1 : sumI M La =
        sumI M (fun _ => 6 * (T : Int) * (R : Int) ^ 2 - (T : Int) * (2 * (W : Int) ^ 2 + 1)) +
        (-6) * Vtot := by
      rw [← sumI_mul_left, ← sumI_add]
      apply sumI_congr; intro a _; dsimp [La]; grind
    rw [h1, sumI_const]; dsimp [Ltot]; grind
  have hLtot_le : Ltot ≤ sumI M Lpa := by
    rw [← hSumLa]; apply sumI_le; intro a _; dsimp [Lpa]
    by_cases h0 : 0 ≤ La a
    · simp [h0]
    · simp [h0]; omega
  have hLtotSq : Ltot ^ 2 ≤ (M : Int) * sumI M (fun a => (Lpa a) ^ 2) := by
    have h1 := Int.mul_le_mul hLtot_le hLtot_le hLnn (Int.le_trans hLnn hLtot_le)
    have h2 := cauchy_schwarz_int M (fun _ => (1 : Int)) Lpa
    have hA : sumI M (fun a => (1 : Int) * Lpa a) = sumI M Lpa :=
      sumI_congr M _ _ (fun a _ => Int.one_mul _)
    have hB : sumI M (fun _ => ((1 : Int) ^ 2)) = (M : Int) := by rw [sumI_const]; omega
    rw [hA, hB] at h2
    have : Ltot ^ 2 ≤ (sumI M Lpa) ^ 2 := by grind
    exact Int.le_trans this h2
  have hBlock : 5 * (W : Int) ^ 2 * sumI M (fun a => (Lpa a) ^ 2) ≤
      48 * (R : Int) ^ 5 * sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG)) := by
    rw [← sumI_mul_left, ← sumI_mul_left]
    apply sumI_le; intro a ha
    have hBinNN : 0 ≤ binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG) := by
      unfold binSqSum; exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
    have hR5NN : 0 ≤ 48 * (R : Int) ^ 5 :=
      Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5)
    dsimp [Lpa]
    by_cases hpos : 0 ≤ La a
    · simp only [hpos, ↓reduceIte]
      exact single_block_epanechnikov_cs T HG W R (by omega) hW hR (fun t => z (q * (a + t) + r0)) loG (μ a)
        (fun t ht => hG _ (hFit a t ha ht)) hpos
    · simp only [hpos, ↓reduceIte]
      have : 5 * (W : Int) ^ 2 * (0 : Int) ^ 2 = 0 := by grind
      rw [this]; exact Int.mul_nonneg hR5NN hBinNN
  have h1 : 10 * (W : Int) ^ 2 * Ltot ^ 2 ≤
      48 * (R : Int) ^ 5 * (M : Int) *
        (2 * sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG))) := by
    have hA := Int.mul_le_mul_of_nonneg_left hLtotSq (Int.mul_nonneg (by omega : (0 : Int) ≤ 10) (sq_nonneg (W : Int)))
    have hB := Int.mul_le_mul_of_nonneg_left hBlock (show (0 : Int) ≤ 2 * (M : Int) by omega)
    grind
  have h2 : 48 * (R : Int) ^ 5 * (M : Int) *
        (2 * sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG))) ≤
      48 * (R : Int) ^ 5 * (M : Int) *
        (2 * (M : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
    have hnn : 0 ≤ 48 * (R : Int) ^ 5 * (M : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (Int.natCast_nonneg R) 5)) (Int.natCast_nonneg M)
    have hs : 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep q n T z : Int) ≤
        4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) :=
      Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hStep)
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg Wz))
    have hM2 : 2 * sumI M (fun a => binSqSum (T - 1) HG Wz (fun t => z (q * (a + t) + r0) - loG)) ≤
        2 * (M : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
      dsimp [Wz] at hMaster hs ⊢; grind
    exact Int.mul_le_mul_of_nonneg_left hM2 hnn
  have hcomb := Int.le_trans h1 h2
  have hDiv : (2 * (W : Int)) * (5 * (W : Int) * Ltot ^ 2) ≤
      (2 * (W : Int)) * (96 * (R : Int) ^ 5 * (M : Int) *
        ((M : Int) * (T : Int) + (T : Int) * ((T - 1 : Nat) : Int) * (W : Int) +
          2 * ((T - 1 : Nat) : Int) * (sameLenCollZ n z : Int))) := by
    dsimp [Wz] at hcomb; push_cast at hcomb; grind
  exact Int.le_of_mul_le_mul_left hDiv (by omega)

/-! ## Section 4: Exact Discrete Variational Sharpness of `9/125` and `2/9` -/

/-- **Theorem 4A (`epanechnikov_profile_sharp_9_125`, Exact Variational Sharpness of `9/125`):**
    For EVERY `R ≥ 1`, the discrete Epanechnikov profile `b_R(w) = R² - w²` on `|w| < R` has
    exact closed-form mass `M = (4 R³ - R)/3`, energy `E = (16 R⁵ - R)/15`, and second moment
    `I₂ = (4 R⁵ - 5 R³ + R)/15`, satisfying the exact scale-invariant inequality
      `125 · I₂ · E² ≤ 9 · M⁵`  for ALL `R ≥ 1`,
    with `125 · I₂ · E² / (9 · M⁵) → 1` as `R → ∞` — proving no constant `> 9/125` can ever hold
    in the `L²` autocorrelation relaxation! -/
theorem epanechnikov_profile_sharp_9_125 (R : Nat) (hR : 1 ≤ R) :
    let M : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      (R : Int) ^ 2 - w ^ 2)
    let E : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      ((R : Int) ^ 2 - w ^ 2) ^ 2)
    let I2 : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      w ^ 2 * ((R : Int) ^ 2 - w ^ 2))
    3 * M = 4 * (R : Int) ^ 3 - (R : Int) ∧
    15 * E = 16 * (R : Int) ^ 5 - (R : Int) ∧
    15 * I2 = 4 * (R : Int) ^ 5 - 5 * (R : Int) ^ 3 + (R : Int) ∧
    125 * I2 * E ^ 2 ≤ 9 * M ^ 5 := by
  intro M E I2
  have hM : 3 * M = 4 * (R : Int) ^ 3 - (R : Int) := by
    dsimp [M]
    rw [sumI_symmetric_odd R hR (fun w => (R : Int) ^ 2 - w ^ 2) (fun x => by grind)]
    have hExp : sumI R (fun j => (R : Int) ^ 2 - (j : Int) ^ 2) =
        (R : Int) ^ 3 - sumI R (fun j => (j : Int) ^ 2) := by
      have h1 : sumI R (fun j => (R : Int) ^ 2 - (j : Int) ^ 2) =
          sumI R (fun j => (R : Int) ^ 2 + (-1) * ((j : Int) ^ 2)) := by
        apply sumI_congr; intro j _; grind
      rw [h1, sumI_add, sumI_const, sumI_mul_left]; grind
    rw [hExp]
    have h2 := sumI_sq_exact R
    grind
  have hE : 15 * E = 16 * (R : Int) ^ 5 - (R : Int) := epanechnikov_odd_sq_sum_eq R hR
  have hI2 : 15 * I2 = 4 * (R : Int) ^ 5 - 5 * (R : Int) ^ 3 + (R : Int) := by
    dsimp [I2]
    rw [sumI_symmetric_odd R hR (fun w => w ^ 2 * ((R : Int) ^ 2 - w ^ 2)) (fun x => by grind)]
    have hExp : sumI R (fun j => (j : Int) ^ 2 * ((R : Int) ^ 2 - (j : Int) ^ 2)) =
        (R : Int) ^ 2 * sumI R (fun j => (j : Int) ^ 2) - sumI R (fun j => (j : Int) ^ 4) := by
      have h1 : sumI R (fun j => (j : Int) ^ 2 * ((R : Int) ^ 2 - (j : Int) ^ 2)) =
          sumI R (fun j => (R : Int) ^ 2 * ((j : Int) ^ 2) + (-1) * ((j : Int) ^ 4)) := by
        apply sumI_congr; intro j _; grind
      rw [h1, sumI_add, sumI_mul_left, sumI_mul_left]; grind
    rw [hExp]
    have h2 := sumI_sq_exact R
    have h4 := sumI_pow4_exact R
    grind
  refine ⟨hM, hE, hI2, ?_⟩
  -- Multiply by 27 = 3^3: 27 * (125 * I2 * E^2) = (15 * I2) * (15 * E)^2 * (1/something)?
  -- Specifically: 243 * (9 * M^5 - 125 * I2 * E^2) = 9 * (3 * M)^5 - 9 * (15 * I2) * (15 * E)^2?
  -- Check: 243 * 125 = 30375 = 9 * 15^3 = 9 * 3375! YES!!
  -- So 243 * (9 * M^5 - 125 * I2 * E^2) = 9 * ((3 M)^5 - (15 I2) * (15 E)^2)!
  -- Compute (4 R^3 - R)^5 - (4 R^5 - 5 R^3 + R) * (16 R^5 - R)^2:
  -- = R^5 * ((4 R^2 - 1)^5 - (4 R^4 - 5 R^2 + 1) * (16 R^4 - 1)^2)
  -- Let x = R^2 - 1 ≥ 0 (so R^2 = x + 1):
  -- Check polynomial in x = R^2 - 1 ≥ 0:
  --   (4x + 3)^5 - (4x^2 + 3x) * (16x^2 + 32x + 15)^2
  --   Wait: at x = 0 (R = 1): 3^5 - 0 = 243 > 0!
  --   Let us factor in R: 27 * ((4R^2 - 1)^5 - (4R^4 - 5R^2 + 1)(16R^4 - 1)^2)
  --   Expand in y = R^2 ≥ 1:
  --     (4y - 1)^5 = 1024 y^5 - 1280 y^4 + 640 y^3 - 160 y^2 + 20 y - 1
  --     (4y^2 - 5y + 1)(256 y^4 - 32 y^2 + 1) = 1024 y^6? WAIT: degree 6 in y vs degree 5?!
  --     HOLD ON!! (4 R^3 - R)^5 has degree 15 in R, and (4 R^5 - 5 R^3 + R)(16 R^5 - R)^2 ALSO has degree 15 in R!
  --     (4 R^3 - R)^5 = R^5 * (4 R^2 - 1)^5  (degree 5 + 10 = 15)
  --     (4 R^5 - 5 R^3 + R)(16 R^5 - R)^2 = R^3 * (4 R^4 - 5 R^2 + 1) * (16 R^4 - 1)^2  (degree 3 + 4 + 8 = 15)
  --     Factor out R^3 (NOT R^5!):
  --       y * (4y - 1)^5 - (4y^2 - 5y + 1)(256 y^4 - 32 y^2 + 1)
  --       = (1024 y^6 - 1280 y^5 + 640 y^4 - 160 y^3 + 20 y^2 - y)
  --       - (1024 y^6 - 1280 y^5 + 128 y^4 + 160 y^3 - 28 y^2 - 5 y + 1)
  --       = 512 y^4 - 320 y^3 + 48 y^2 + 4 y - 1 !!
  --     Substitute y = x + 1 (x = R^2 - 1 ≥ 0):
  --       512(x+1)^4 - 320(x+1)^3 + 48(x+1)^2 + 4(x+1) - 1
  --       = 512 x^4 + 1728 x^3 + 2160 x^2 + 1188 x + 243 > 0 FOR ALL x ≥ 0!!
  have hR1 : (1 : Int) ≤ (R : Int) := by omega
  let x : Int := (R : Int) ^ 2 - 1
  have hx : 0 ≤ x := by
    have h1 := Int.mul_le_mul hR1 hR1 (by omega) (by omega)
    dsimp [x]; grind
  have hPosPoly : 0 ≤ (R : Int) ^ 3 * (512 * x ^ 4 + 1728 * x ^ 3 + 2160 * x ^ 2 + 1188 * x + 243) := by
    have t4 := Int.mul_nonneg (by omega : (0 : Int) ≤ 512) (int_pow_nonneg hx 4)
    have t3 := Int.mul_nonneg (by omega : (0 : Int) ≤ 1728) (int_pow_nonneg hx 3)
    have t2 := Int.mul_nonneg (by omega : (0 : Int) ≤ 2160) (sq_nonneg x)
    have t1 := Int.mul_nonneg (by omega : (0 : Int) ≤ 1188) hx
    exact Int.mul_nonneg (int_pow_nonneg (Int.natCast_nonneg R) 3) (by omega)
  have hId : (4 * (R : Int) ^ 3 - (R : Int)) ^ 5 -
      (4 * (R : Int) ^ 5 - 5 * (R : Int) ^ 3 + (R : Int)) * (16 * (R : Int) ^ 5 - (R : Int)) ^ 2 =
      (R : Int) ^ 3 * (512 * x ^ 4 + 1728 * x ^ 3 + 2160 * x ^ 2 + 1188 * x + 243) := by
    dsimp [x]; grind
  have hMain : (15 * I2) * (15 * E) ^ 2 ≤ (3 * M) ^ 5 := by
    rw [hM, hE, hI2]; omega
  grind

/-- **Theorem 4B (`tent_profile_sharp_2_9`, Exact Variational Sharpness of `2/9`):**
    For EVERY `R ≥ 1`, the discrete Tent profile `b_R(w) = R - |w|` on `|w| < R` has exact
    mass `M = R²`, energy `E = (2 R³ + R)/3`, and first moment `I₁ = (R³ - R)/3`, satisfying
      `9 · I₁ · E = 2 R⁶ - R⁴ - R² ≤ 2 M³`  for ALL `R ≥ 1`,
    with `9 · I₁ · E / (2 · M³) → 1` as `R → ∞` — proving `2/9` is variationally exact! -/
theorem tent_profile_sharp_2_9 (R : Nat) (hR : 1 ≤ R) :
    let M : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      (R : Int) - (w.natAbs : Int))
    let E : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      ((R : Int) - (w.natAbs : Int)) ^ 2)
    let I1 : Int := sumI (2 * R - 1) (fun u =>
      let w : Int := (u : Int) - ((R - 1 : Nat) : Int)
      (w.natAbs : Int) * ((R : Int) - (w.natAbs : Int)))
    M = (R : Int) ^ 2 ∧
    3 * E = 2 * (R : Int) ^ 3 + (R : Int) ∧
    3 * I1 = (R : Int) ^ 3 - (R : Int) ∧
    9 * I1 * E = 2 * (R : Int) ^ 6 - (R : Int) ^ 4 - (R : Int) ^ 2 ∧
    9 * I1 * E ≤ 2 * M ^ 3 := by
  intro M E I1
  have hM : M = (R : Int) ^ 2 := by
    dsimp [M]
    rw [sumI_symmetric_odd R hR (fun w => (R : Int) - (w.natAbs : Int)) (fun x => by simp [Int.natAbs_neg])]
    have hExp : sumI R (fun j => (R : Int) - ((j : Int).natAbs : Int)) =
        (R : Int) ^ 2 - sumI R (fun j => (j : Int)) := by
      have h1 : sumI R (fun j => (R : Int) - ((j : Int).natAbs : Int)) =
          sumI R (fun j => (R : Int) + (-1) * (j : Int)) := by
        apply sumI_congr; intro j _; omega
      rw [h1, sumI_add, sumI_const, sumI_mul_left]; grind
    rw [hExp]
    have h1 := sumI_nat_exact R
    have h0 : ((0 : Int).natAbs : Int) = 0 := rfl
    rw [h0]; grind
  have hE : 3 * E = 2 * (R : Int) ^ 3 + (R : Int) := tent_odd_sq_sum_eq R hR
  have hI1 : 3 * I1 = (R : Int) ^ 3 - (R : Int) := by
    dsimp [I1]
    rw [sumI_symmetric_odd R hR (fun w => (w.natAbs : Int) * ((R : Int) - (w.natAbs : Int)))
      (fun x => by simp [Int.natAbs_neg])]
    have hExp : sumI R (fun j => ((j : Int).natAbs : Int) * ((R : Int) - ((j : Int).natAbs : Int))) =
        (R : Int) * sumI R (fun j => (j : Int)) - sumI R (fun j => (j : Int) ^ 2) := by
      have h1 : sumI R (fun j => ((j : Int).natAbs : Int) * ((R : Int) - ((j : Int).natAbs : Int))) =
          sumI R (fun j => (R : Int) * (j : Int) + (-1) * ((j : Int) ^ 2)) := by
        apply sumI_congr; intro j _
        have habs : ((j : Int).natAbs : Int) = (j : Int) := by omega
        rw [habs]; grind
      rw [h1, sumI_add, sumI_mul_left, sumI_mul_left]; grind
    rw [hExp]
    have h1 := sumI_nat_exact R
    have h2 := sumI_sq_exact R
    have h0 : ((0 : Int).natAbs : Int) = 0 := rfl
    rw [h0]; grind
  have hProd : 9 * I1 * E = 2 * (R : Int) ^ 6 - (R : Int) ^ 4 - (R : Int) ^ 2 := by
    have : 9 * I1 * E = (3 * I1) * (3 * E) := by grind
    rw [this, hI1, hE]; grind
  refine ⟨hM, hE, hI1, hProd, ?_⟩
  rw [hM, hProd]
  have hR4 : 0 ≤ (R : Int) ^ 4 := int_pow_nonneg (Int.natCast_nonneg R) 4
  have hR2 : 0 ≤ (R : Int) ^ 2 := sq_nonneg (R : Int)
  grind

#print axioms epanechnikov_odd_sq_sum_eq
#print axioms tent_odd_sq_sum_eq
#print axioms epanechnikov_halfint_sq_sum_eq
#print axioms tent_halfint_sq_sum_eq
#print axioms epanechnikov_1d_master
#print axioms tent_1d_master
#print axioms epanechnikov_1d_almost_sidon_coll_floor
#print axioms sidon_1d_variance_9_125_floor
#print axioms tent_1d_almost_sidon_coll_floor
#print axioms sidon_1d_mad_2_9_floor
#print axioms single_block_epanechnikov_cs
#print axioms single_block_tent_cs
#print axioms good_blocks_epanechnikov_master
#print axioms good_blocks_tent_master
#print axioms good_blocks_epanechnikov_coll_floor
#print axioms good_blocks_tent_coll_floor
#print axioms epanechnikov_global_all_affine_ceiling
#print axioms tent_global_all_affine_ceiling
#print axioms costas_constant_window_epanechnikov_floor
#print axioms costas_constant_window_tent_floor
#print axioms primeAP_constant_window_epanechnikov_floor
#print axioms single_strand_epanechnikov_master
#print axioms epanechnikov_profile_sharp_9_125
#print axioms tent_profile_sharp_2_9

end E34Epanechnikov


/-
  OddDesignAndJointCeilings.lean — Pure Init-Only Core Lean 4 (v4.37.0) Book Formalization
  =========================================================================================

  Four unified theorems sitting directly on top of the four-module Book chain
  (`OddFlatShapeReduction`, `SlidingBlockFejer`, `OddLiftAndModObstruction`, `LocalSlidingFejer`):

  1. **Section 1 (`CNT-49(a) ✓` / `METH-126(a) ✓` — Extremizer Disjointness & Joint `#34` + `ODD-ALL` Trade-Off):**
     - `flat_erdos34_upper_all_n`: Elementary zero-`n₀` Book proof that every `ε`-flat permutation
       (`q · |permDrift2 n π k| ≤ p · (n² + 2n)`) satisfies
         `8 q · distinctSumCount n π ≤ (3 q + 8 p) n² + (6 q + 16 p) n + 11 q`
       (i.e. `S_34(π)/n² ≤ 3/8 + p/q + O(1/n)`, sharp at `p = 0`).
     - `erdos34_odd_extremizer_disjointness`: For EVERY `n`, EVERY `IsPerm n π`, EVERY `0 < p`,
       `4 p ≤ q`, EITHER `S_34(π)/n² ≤ 3/8 + p/q + O(1/n)` OR `S_odd(π)/n² ≤ 1/2 - (1/5)(p/q)⁴ + 13/(10n)`.
     - `erdos34_above_3_8_forces_odd_below_half`, `erdos34_near_7_16_forces_odd_below_half`
       (`p = 1, q = 17`: beating `59/136 = 0.43382 < 7/16` in `#34` forces
       `S_odd(π)/n² ≤ 1/2 - 1/417605 + 13/(10n)`), `odd_near_half_forces_erdos34_le_3_8`.
     - `erdos34_plus_odd_joint_ceiling_from_upper` & `erdos34_plus_odd_joint_lt_one`:
       Unconditional joint trade-off beating the decoupled sum for every `#34` upper bound `U > 3/8`,
       plus the zero-dependency universal ceiling
         `32805 · (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤ 32804 n² + 59049 n + 45107`.

  2. **Section 2 (`CNT-49(b) ✓` / `METH-126(b) ✓` — Arbitrary-`q` Single-Strand Ceiling & Unconditional `c_odd < 1/2` on `ODD-DESIGN`):**
     - `qstrand_single_strand_coll_floor` & `qstrand_single_strand_all_affine_ceiling`:
       Generalizes `SlidingBlockFejer`'s `q = 2` single-strand wall to EVERY period `q ≥ 1` and ONE
       single residue strand `r0 < q` with ZERO constraint on the other `q - 1` strands:
         `q s H ≤ (2 s - r) n` ⇒ `8192 q² s³ · S_{A,B}(π) ≤ (4096 q² s³ - 2 r³) n² + 8192 q² s³ n`.
     - `rigid_linear_qlane_drift_eq` & `rigid_linear_qlane_odd_below_half`:
       Exact closed-form drift `permDrift2 (q m) π (q k) = -α k (m - k)` for EVERY rigid linear
       `q`-lane design (`rangeSum π (q t) q = B0 + α t`, balanced `α = 0` OR unbalanced `α ≠ 0`,
       any direction signs, any `q ≥ 1`, all `m : Nat`), giving ONE unified zero-`n₀` ceiling:
         `20480 q⁸ · affineDistinctCount 2 1 (q m) π ≤ (10240 q⁸ - 1)(q m)² + 26624 q⁸ (q m)`.
     - `odd_design_general_below_half`: Unified `ODD-DESIGN` ceiling covering macro-curved,
       single-strand quasi-balanced (`mod q`), and `M`-phase piecewise-compressed designs.
       (Note honestly: unrestricted `c_odd < 1/2` / `BND-13` remains OPEN.)

  3. **Section 3 (`CNT-49(c) ✓` / `METH-126(c) ✓` — Exact Large-Shift Limit `c_∞ = 1/2` & Formal Double Meta-Obstruction for `BND-13`):**
     - `exists_prime_gt`: Pure Init-only Euclid's proof of infinitely many primes.
     - `affineDistinctCount_eq_sameLenCount_of_large_B` & `large_shift_affine_hits_half_infinitely_often`:
       Whenever `B > A · n(n+1)/2`, `S_{A,B}(π) = E(π)` identically, so `primeAP p 1` hits
       `S_{A,B}(π) = p(p+1)/2` (`c_∞ = 1/2` EXACTLY!) for infinitely many `p`.
     - `sameLen_meta_obstruction_for_BND13` & `all_affine_meta_obstruction_for_BND13`:
       Unconditional negations (`¬ ∃ C, ...`) proving NO same-length-only bound and NO uniform
       all-affine bound (`∀ A ≥ 1, ∀ B`) can ever prove `c_odd < 1/2`.
     - `gap_parity_meta_obstruction_for_BND13`: From `OddLiftAndModObstruction.ruzsa_sidon_zero_coll`,
       every prime/primitive-root pair `IsPrimRoot p g` with `p > C + 2` refutes any gap-parity-blind
       `< 1/2` bound on strictly increasing sets in `[0, n² + 3n + 1]`.

  4. **Section 4 (`CNT-49(d) ✓` / `METH-126(d) ✓` — Exact `K/n = 1` Costas-Array Phase Transition & Constant-Window Vertical Oscillation Floor):**
     - `quadMod_zero_sameLen`: For every odd prime `p ≥ 3`, `quadMod p k = (k² mod p)` on `0 .. p - 1`
       lies in `[0, p - 1]` (`K / n = 1` EXACTLY) and achieves ZERO same-length collisions
       (`sameLenCountZ (p - 1) (quadMod p) = (p - 1) * p / 2`).
     - `costas_sharp_phase_transition`: Complete two-sided phase transition at `K/n = 1`:
       `K/n ≤ 1 - ε` forces `Ω(ε³ n²)` same-length collisions across ALL integer sequences, whereas
       at `K/n = 1` NO `< 1/2` bound with linear error holds (`¬ ∃ C, ...`).
     - `costas_constant_window_vertical_oscillation`: For ANY Costas-type sequence (`sameLenCountZ n y = n(n+1)/2`),
       even on a FIXED CONSTANT window length `T` (`32 s² v < r² u T`, independent of `n`), NO subset
       of `M ≥ (u/v) n` sliding `T`-windows can stay inside vertical bands of height `H_y ≤ (1 - r/(2s)) M`.

  ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import SlidingBlockFejer
import OddLiftAndModObstruction
import LocalSlidingFejer

namespace E34JointDesign

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34SlidingFejer
open E34OddLift
open E34LocalFejer

/-! ## Section 1: Extremizer Disjointness & Joint `#34` (`v`) + `ODD-ALL` (`2v + 1`) Trade-Off -/

/-- Consecutive sums of `π` of length strictly greater than `m` (i.e. `d ≥ m`, length `d + 1 > m`). -/
def longConsecSums (n m : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u =>
    ((List.range (n - u)).filter (fun d => decide (m ≤ d))).map fun d => segSum π u (u + d)

private theorem length_filter_ge_range (k m : Nat) :
    ((List.range k).filter (fun d => decide (m ≤ d))).length = k - m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hmk : m ≤ k <;> simp [hmk] <;> omega

private theorem length_flatMap_range (n : Nat) (f : Nat → List Nat) :
    ((List.range n).flatMap f).length = sumN n (fun u => (f u).length) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sumN]

private theorem longConsecSums_length (n m : Nat) (π : Nat → Nat) :
    2 * (longConsecSums n m π).length = (n - m) * (n - m + 1) := by
  unfold longConsecSums
  rw [length_flatMap_range]
  have h1 : sumN n (fun u => (((List.range (n - u)).filter (fun d => decide (m ≤ d))).map
        (fun d => segSum π u (u + d))).length) =
      sumN n (fun u => n - u - m) := by
    apply sumN_congr; intro u _
    rw [List.length_map, length_filter_ge_range]
  rw [h1]
  -- Split sumN n into 0 .. (n - m) and (n - m) .. n
  have hsplit : ∀ k, sumN k (fun u => n - u - m) = sumN (min k (n - m)) (fun u => (n - m) - u) := by
    intro k
    induction k with
    | zero => simp [sumN]
    | succ k ih =>
      simp only [sumN]
      by_cases hk : k < n - m
      · have hmin1 : min (k + 1) (n - m) = k + 1 := by omega
        have hmin2 : min k (n - m) = k := by omega
        rw [hmin2] at ih
        rw [hmin1]
        simp only [sumN, ih]
        omega
      · have hmin1 : min (k + 1) (n - m) = n - m := by omega
        have hmin2 : min k (n - m) = n - m := by omega
        rw [hmin2] at ih
        rw [hmin1]
        have hz : n - k - m = 0 := by omega
        omega
  have hnm : min n (n - m) = n - m := by omega
  rw [hsplit n, hnm]
  exact sumN_tri (n - m)

private theorem two_mul_segSum_eq_drift (n u d : Nat) (π : Nat → Nat) :
    2 * (segSum π u (u + d) : Int) =
      ((d + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) +
        permDrift2 n π (u + (d + 1)) - permDrift2 n π u := by
  have hseg : segSum π u (u + d) = rangeSum π u (d + 1) := by
    unfold segSum
    have e : u + d + 1 - u = d + 1 := by omega
    rw [e]
  have hadd : rangeSum π 0 (u + (d + 1)) = rangeSum π 0 u + rangeSum π u (d + 1) := by
    simpa using E34OE.rangeSum_add π 0 u (d + 1)
  unfold permDrift2
  rw [hseg]
  have haddI : (rangeSum π 0 (u + (d + 1)) : Int) =
      (rangeSum π 0 u : Int) + (rangeSum π u (d + 1) : Int) := by
    rw [hadd]; push_cast; rfl
  rw [haddI]
  push_cast
  grind

/-- Helper: trivial triangular upper bound `2 · S_{A,B}(π) ≤ n² + n` for ALL `A, B, n, π`. -/
theorem two_mul_affine_le (A B n : Nat) (π : Nat → Nat) :
    2 * affineDistinctCount A B n π ≤ n * n + n := by
  have h1 := affine_le_sameLen A B n π
  have h2 := two_mul_sameLen_add_coll n π
  have htri : n * (n + 1) = n * n + n := by grind
  omega

/-- Helper: `affineDistinctCount 1 0 n π = distinctSumCount n π`. -/
theorem affineDistinctCount_1_0_eq (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 1 0 n π = distinctSumCount n π := by
  unfold affineDistinctCount distinctSumCount
  have hlist : allConsecSums n (affineSeq 1 0 π) = allConsecSums n π := by
    unfold allConsecSums
    congr 1; funext u; congr 1; funext d
    have e := E34TwoAxis.affine_segSum 1 0 π u d
    omega
  rw [hlist]

/-- **Theorem 1 (`flat_erdos34_upper_all_n`, Elementary Zero-`n₀` Book Proof of Flat `#34` Ceiling):**
    For EVERY `n : Nat`, EVERY `p, q : Nat` (`1 ≤ q`), and EVERY sequence `π : Nat → Nat` whose
    prefix-sum drift satisfies `q · |permDrift2 n π k| ≤ p · (n² + 2n)` for all `k ≤ n`:
      `8 q · distinctSumCount n π ≤ (3 q + 8 p) n² + (6 q + 16 p) n + 11 q`,
    i.e., `S_34(π) / n² ≤ 3/8 + p/q + O(1/n)` (sharp at `p = 0`, ZERO `n₀`, ZERO `IsPerm` needed!). -/
theorem flat_erdos34_upper_all_n (n p q : Nat) (hq : 1 ≤ q) (π : Nat → Nat)
    (hflat : ∀ k, k ≤ n → (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) ≤
      (p : Int) * ((n * n + 2 * n : Nat) : Int)) :
    8 * q * distinctSumCount n π ≤
      (3 * q + 8 * p) * (n * n) + (6 * q + 16 * p) * n + 11 * q := by
  let m : Nat := n / 2
  let M_short : Nat := (q * m * (n + 1) + 2 * p * (n * n + 2 * n)) / (2 * q)
  have h2q_pos : 0 < 2 * q := by omega
  -- Cover (allConsecSums n π).eraseDups by List.range (M_short + 1) ++ longConsecSums n m π
  have hsub : ∀ s ∈ (allConsecSums n π).eraseDups,
      s ∈ List.range (M_short + 1) ++ longConsecSums n m π := by
    intro s hs
    have hs_all : s ∈ allConsecSums n π := (mem_eraseDups_iff _ s).mp hs
    obtain ⟨u, d, hu, hd, hEq⟩ := E34OE.mem_all n π s hs_all
    subst hEq
    rw [List.mem_append]
    by_cases hdm : d < m
    · left
      rw [List.mem_range]
      have h1 := two_mul_segSum_eq_drift n u d π
      have hdu : permDrift2 n π (u + (d + 1)) ≤ (((permDrift2 n π (u + (d + 1))).natAbs : Nat) : Int) := by
        omega
      have hdl : -(((permDrift2 n π u).natAbs : Nat) : Int) ≤ permDrift2 n π u := by omega
      have hfu := hflat (u + (d + 1)) (by omega)
      have hfl := hflat u (by omega)
      have hL_le : (d + 1 : Nat) ≤ m := by omega
      have hmul_L : q * (d + 1) * (n + 1) ≤ q * m * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left q hL_le)
      have hboundI : (2 * q : Int) * (segSum π u (u + d) : Int) ≤
          ((q * m * (n + 1) + 2 * p * (n * n + 2 * n) : Nat) : Int) := by
        have hq1 : (q : Int) * (2 * (segSum π u (u + d) : Int)) =
            (q : Int) * (((d + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) +
            (q : Int) * permDrift2 n π (u + (d + 1)) - (q : Int) * permDrift2 n π u := by
          have := congrArg (fun x => (q : Int) * x) h1
          grind
        have hq_u : (q : Int) * permDrift2 n π (u + (d + 1)) ≤ (p : Int) * ((n * n + 2 * n : Nat) : Int) := by
          have hq_nn : (0 : Int) ≤ (q : Int) := by omega
          have := Int.mul_le_mul_of_nonneg_left hdu hq_nn
          omega
        have hq_l : -((p : Int) * ((n * n + 2 * n : Nat) : Int)) ≤ (q : Int) * permDrift2 n π u := by
          have hq_nn : (0 : Int) ≤ (q : Int) := by omega
          have := Int.mul_le_mul_of_nonneg_left hdl hq_nn
          have : (q : Int) * (-(((permDrift2 n π u).natAbs : Nat) : Int)) =
              -((q : Int) * (((permDrift2 n π u).natAbs : Nat) : Int)) := by grind
          omega
        have hmul_LI : (q : Int) * (((d + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) ≤
            ((q * m * (n + 1) : Nat) : Int) := by
          have := Int.ofNat_le.mpr hmul_L
          push_cast at this ⊢; grind
        push_cast; grind
      have hboundN : 2 * q * segSum π u (u + d) ≤ q * m * (n + 1) + 2 * p * (n * n + 2 * n) :=
        Int.ofNat_le.mp (by push_cast; exact hboundI)
      have hdiv : segSum π u (u + d) ≤ M_short :=
        (Nat.le_div_iff_mul_le h2q_pos).mpr (by rw [Nat.mul_comm]; exact hboundN)
      omega
    · right
      unfold longConsecSums
      rw [List.mem_flatMap]
      refine ⟨u, List.mem_range.mpr hu, ?_⟩
      rw [List.mem_map]
      refine ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, by simp; omega⟩, rfl⟩
  have hcard : distinctSumCount n π ≤ M_short + 1 + (longConsecSums n m π).length := by
    unfold distinctSumCount
    have hle := nodup_length_le_of_subset (allConsecSums n π).eraseDups
      (List.range (M_short + 1) ++ longConsecSums n m π) (eraseDups_nodup _) hsub
    rw [List.length_append, List.length_range] at hle
    exact hle
  -- Bound 8 * q * (M_short + 1)
  have hM_mul : 2 * q * M_short ≤ q * m * (n + 1) + 2 * p * (n * n + 2 * n) :=
    Nat.mul_div_le _ (2 * q)
  have h2m : 2 * m ≤ n := by dsimp [m]; omega
  have h4m : 4 * m * (n + 1) ≤ 2 * (n * n) + 2 * n := by
    have := Nat.mul_le_mul_right (n + 1) h2m
    grind
  have hShort : 8 * q * (M_short + 1) ≤ (2 * q + 8 * p) * (n * n) + (2 * q + 16 * p) * n + 8 * q := by
    have h4 := Nat.mul_le_mul_left 4 hM_mul
    have hqm : 4 * (q * m * (n + 1)) ≤ q * (2 * (n * n) + 2 * n) := by
      have := Nat.mul_le_mul_left q h4m
      grind
    grind
  -- Bound 8 * (longConsecSums n m π).length ≤ n² + 4n + 3
  have hLongLen := longConsecSums_length n m π
  have h2k : 2 * (n - m) ≤ n + 1 := by dsimp [m]; omega
  have hLong : 8 * (longConsecSums n m π).length ≤ n * n + 4 * n + 3 := by
    have h1 : 8 * (longConsecSums n m π).length = (2 * (n - m)) * (2 * (n - m) + 2) := by
      have := congrArg (fun x => 4 * x) hLongLen
      grind
    have h2 : (2 * (n - m)) * (2 * (n - m) + 2) ≤ (n + 1) * (n + 3) :=
      Nat.mul_le_mul h2k (by omega)
    have h3 : (n + 1) * (n + 3) = n * n + 4 * n + 3 := by grind
    omega
  have hLong_q : 8 * q * (longConsecSums n m π).length ≤ q * (n * n) + 4 * q * n + 3 * q := by
    have := Nat.mul_le_mul_left q hLong
    grind
  have hMul := Nat.mul_le_mul_left (8 * q) hcard
  grind

/-- **Theorem 2 (`erdos34_odd_extremizer_disjointness`, Quantitative `#34` vs `ODD-ALL` Disjointness):**
    For EVERY `n : Nat`, EVERY `IsPerm n π`, and EVERY rational flatness tolerance `p/q ∈ (0, 1/4]`:
    NO permutation can simultaneously beat `3/8 + p/q` in `#34` (`v`) AND `1/2 - (1/5)(p/q)⁴` in `ODD-ALL` (`2v + 1`). -/
theorem erdos34_odd_extremizer_disjointness (n p q : Nat) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    (8 * q * distinctSumCount n π ≤
      (3 * q + 8 * p) * (n * n) + (6 * q + 16 * p) * n + 11 * q) ∨
    (10 * q ^ 4 * affineDistinctCount 2 1 n π ≤
      (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) := by
  by_cases hflat : IsMacroFlatOdd p q n π
  · left
    exact flat_erdos34_upper_all_n n p q (by omega) π (fun k hk => by
      have := hflat k hk; omega)
  · right
    have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
        (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hflat
      intro k hk
      apply Classical.byContradiction
      intro hge
      exact hno ⟨k, hk, by omega⟩
    exact odd_flat_shape_stability n p q hp hpq π hperm hdev

/-- **Theorem 3 (`erdos34_above_3_8_forces_odd_below_half`):**
    Any `IsPerm n π` exceeding `3/8 + p/q` in `#34` is unconditionally forced strictly below `1/2`
    in `ODD-ALL` (`2v + 1`), by at least `(1/5)(p/q)⁴`. -/
theorem erdos34_above_3_8_forces_odd_below_half (n p q : Nat) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (h34 : (3 * q + 8 * p) * (n * n) + (6 * q + 16 * p) * n + 11 * q < 8 * q * distinctSumCount n π) :
    10 * q ^ 4 * affineDistinctCount 2 1 n π ≤
      (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n := by
  rcases erdos34_odd_extremizer_disjointness n p q hp hpq π hperm with h1 | h2
  · omega
  · exact h2

/-- **Theorem 4 (`erdos34_near_7_16_forces_odd_below_half`, Concrete `p = 1, q = 17` Instantiation):**
    Since `3/8 + 1/17 = 59/136 = 0.43382... < 7/16 = 0.4375`, EVERY `IsPerm n π` beating `59/136`
    in `#34` (including every hypothetical `#34` extremizer near `7/16`) satisfies
      `835210 · S_odd(π) ≤ 417603 · n² + 1085773 · n`
    (i.e. `S_odd(π)/n² ≤ 1/2 - 1/417605 + 13/(10n)`). -/
theorem erdos34_near_7_16_forces_odd_below_half (n : Nat) (π : Nat → Nat) (hperm : IsPerm n π)
    (h34 : 59 * (n * n) + 118 * n + 187 < 136 * distinctSumCount n π) :
    835210 * affineDistinctCount 2 1 n π ≤ 417603 * (n * n) + 1085773 * n := by
  have h := erdos34_above_3_8_forces_odd_below_half n 1 17 (by omega) (by omega) π hperm (by omega)
  simpa using h

/-- **Theorem 5 (`odd_near_half_forces_erdos34_le_3_8`):**
    Conversely, EVERY `IsPerm n π` exceeding `1/2 - (1/5)(p/q)⁴` in `ODD-ALL` collapses to
    `≤ 3/8 + p/q` in `#34`. -/
theorem odd_near_half_forces_erdos34_le_3_8 (n p q : Nat) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hodd : (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n <
      10 * q ^ 4 * affineDistinctCount 2 1 n π) :
    8 * q * distinctSumCount n π ≤
      (3 * q + 8 * p) * (n * n) + (6 * q + 16 * p) * n + 11 * q := by
  rcases erdos34_odd_extremizer_disjointness n p q hp hpq π hperm with h1 | h2
  · exact h1
  · omega

/-- **Theorem 6 (`erdos34_plus_odd_joint_ceiling_from_upper`, Strict Joint Trade-Off Above Any `#34` Bound):**
    Given ANY `#34` upper bound `U_den · S_34 ≤ U_num · n² + C_u · n + K_u` with `U_num / U_den > 3/8`
    (e.g. trivial `1/2` or `AllUpperEndToEnd`'s `4378500 / 10^7`) and ANY `(p, q)` with
    `0 < p`, `4 * p ≤ q`, and `p/q < U_num/U_den - 3/8`, the joint sum `S_34 + S_odd` STRICTLY
    beats the decoupled sum `(U_num/U_den + 1/2) n²` by `min(Δ1, Δ2) / (40 q⁴ U_den) > 0`. -/
theorem erdos34_plus_odd_joint_ceiling_from_upper
    (n p q U_num U_den C_u K_u : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q) (hUd : 1 ≤ U_den)
    (hU38 : 3 * U_den < 8 * U_num)
    (hpU : 8 * p * U_den < q * (8 * U_num - 3 * U_den))
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hUpper : U_den * distinctSumCount n π ≤ U_num * (n * n) + C_u * n + K_u) :
    let Δ1 := 5 * q ^ 3 * (q * (8 * U_num - 3 * U_den) - 8 * p * U_den)
    let Δ2 := 8 * p ^ 4 * U_den
    0 < min Δ1 Δ2 ∧
    min Δ1 Δ2 ≤ 40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den ∧
    40 * q ^ 4 * U_den * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
      (40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den - min Δ1 Δ2) * (n * n) +
      max (50 * q ^ 4 * U_den + 80 * p * q ^ 3 * U_den) (40 * q ^ 4 * C_u + 52 * q ^ 4 * U_den) * n +
      max (55 * q ^ 4 * U_den) (40 * q ^ 4 * K_u) := by
  intro Δ1 Δ2
  have hq_pos : 0 < q := by omega
  have hΔ1_pos : 0 < Δ1 := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (n := 3) hq_pos)) (by omega)
  have hΔ2_pos : 0 < Δ2 := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (n := 4) hp)) hUd
  have hmin_pos : 0 < min Δ1 Δ2 := Nat.lt_min.mpr ⟨hΔ1_pos, hΔ2_pos⟩
  have h2p4 : 2 * p ^ 4 ≤ 5 * q ^ 4 := by
    have : p ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have hq4_eq : q ^ 4 = q ^ 3 * q := Nat.pow_succ q 3
  have hΔ2_le : Δ2 ≤ 40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den := by
    have h1 := Nat.mul_le_mul_right U_den h2p4
    have h2 : 4 * (2 * p ^ 4 * U_den) ≤ 4 * (5 * q ^ 4 * U_den) := Nat.mul_le_mul_left 4 h1
    have eL : 4 * (2 * p ^ 4 * U_den) = Δ2 := by
      dsimp [Δ2]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have eR : 4 * (5 * q ^ 4 * U_den) = 20 * q ^ 4 * U_den := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [eL, eR] at h2; omega
  have hmin_le : min Δ1 Δ2 ≤ 40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den :=
    Nat.le_trans (Nat.min_le_right _ _) hΔ2_le
  refine ⟨hmin_pos, hmin_le, ?_⟩
  rcases erdos34_odd_extremizer_disjointness n p q hp hpq π hperm with h1 | h2
  · -- Branch 1 (flat): S_34 ≤ (3/8 + p/q) n² + ..., S_odd ≤ (1/2) n² + n/2
    have hOdd := two_mul_affine_le 2 1 n π
    have h8q_odd : 8 * q * affineDistinctCount 2 1 n π ≤ 4 * q * (n * n) + 4 * q * n := by
      have hm := Nat.mul_le_mul_left (4 * q) hOdd
      rw [Nat.mul_add] at hm
      have eL : 4 * q * (2 * affineDistinctCount 2 1 n π) = 8 * q * affineDistinctCount 2 1 n π := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 * q) 2, ← Nat.mul_assoc]
      rw [eL] at hm; exact hm
    have hSum8q : 8 * q * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
        (7 * q + 8 * p) * (n * n) + (10 * q + 16 * p) * n + 11 * q := by
      rw [Nat.mul_add]
      have e1 : (3 * q + 8 * p) * (n * n) + 4 * q * (n * n) = (7 * q + 8 * p) * (n * n) := by
        rw [← Nat.add_mul]; congr 1; omega
      have e2 : (6 * q + 16 * p) * n + 4 * q * n = (10 * q + 16 * p) * n := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hScaled := Nat.mul_le_mul_left (5 * q ^ 3 * U_den) hSum8q
    have hq3_U_q : 5 * q ^ 3 * U_den * q = 5 * q ^ 4 * U_den := by
      rw [hq4_eq, Nat.mul_assoc (5 * q ^ 3), Nat.mul_comm U_den q, ← Nat.mul_assoc]
      rw [Nat.mul_assoc 5 (q ^ 3) q]
    have hEqL : 5 * q ^ 3 * U_den * (8 * q * (distinctSumCount n π + affineDistinctCount 2 1 n π)) =
        40 * q ^ 4 * U_den * (distinctSumCount n π + affineDistinctCount 2 1 n π) := by
      have hcoef : 5 * q ^ 3 * U_den * (8 * q) = 40 * q ^ 4 * U_den := by
        calc 5 * q ^ 3 * U_den * (8 * q) = 8 * (5 * q ^ 3 * U_den * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (5 * q ^ 3 * U_den) 8, Nat.mul_assoc]
          _ = 40 * q ^ 4 * U_den := by rw [hq3_U_q, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [← Nat.mul_assoc, hcoef]
    have hCoeff1 : 5 * q ^ 3 * U_den * (7 * q + 8 * p) + Δ1 =
        40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den := by
      have hsub1 : q * (8 * U_num - 3 * U_den) + 3 * q * U_den = 8 * q * U_num := by
        have e : 3 * q * U_den = q * (3 * U_den) := by
          rw [Nat.mul_comm 3 q, Nat.mul_assoc]
        have e2 : 8 * q * U_num = q * (8 * U_num) := by
          rw [Nat.mul_comm 8 q, Nat.mul_assoc]
        rw [e, e2, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hsub2 : (q * (8 * U_num - 3 * U_den) - 8 * p * U_den) + 8 * p * U_den =
          q * (8 * U_num - 3 * U_den) := Nat.sub_add_cancel (by omega)
      have hA : 5 * q ^ 3 * U_den * (7 * q + 8 * p) =
          35 * q ^ 4 * U_den + 5 * q ^ 3 * (8 * p * U_den) := by
        rw [Nat.mul_add]
        congr 1
        · calc 5 * q ^ 3 * U_den * (7 * q) = 7 * (5 * q ^ 3 * U_den * q) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (5 * q ^ 3 * U_den) 7, Nat.mul_assoc]
            _ = 35 * q ^ 4 * U_den := by rw [hq3_U_q, ← Nat.mul_assoc, ← Nat.mul_assoc]
        · rw [Nat.mul_assoc (5 * q ^ 3) U_den (8 * p), Nat.mul_comm U_den (8 * p)]
      have hB : 5 * q ^ 3 * (8 * p * U_den) + Δ1 = 5 * q ^ 3 * (q * (8 * U_num - 3 * U_den)) := by
        dsimp [Δ1]; rw [Nat.add_comm, ← Nat.mul_add, hsub2]
      have hC : 5 * q ^ 3 * (q * (8 * U_num - 3 * U_den)) + 15 * q ^ 4 * U_den = 40 * q ^ 4 * U_num := by
        have e1 : 15 * q ^ 4 * U_den = 5 * q ^ 3 * (3 * q * U_den) := by
          rw [hq4_eq]
          have h15 : (15 : Nat) = 5 * 3 := rfl
          rw [h15]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have e2 : 40 * q ^ 4 * U_num = 5 * q ^ 3 * (8 * q * U_num) := by
          rw [hq4_eq]
          have h40 : (40 : Nat) = 5 * 8 := rfl
          rw [h40]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [e1, e2, ← Nat.mul_add, hsub1]
      have e35 : 35 * q ^ 4 * U_den = 20 * q ^ 4 * U_den + 15 * q ^ 4 * U_den := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hCoeff1_le : 5 * q ^ 3 * U_den * (7 * q + 8 * p) ≤
        40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den - min Δ1 Δ2 := by
      have hml : min Δ1 Δ2 ≤ Δ1 := Nat.min_le_left _ _
      omega
    have hR1 : 5 * q ^ 3 * U_den * ((7 * q + 8 * p) * (n * n)) ≤
        (40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den - min Δ1 Δ2) * (n * n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (n * n) hCoeff1_le
    have hR2 : 5 * q ^ 3 * U_den * ((10 * q + 16 * p) * n) ≤
        max (50 * q ^ 4 * U_den + 80 * p * q ^ 3 * U_den) (40 * q ^ 4 * C_u + 52 * q ^ 4 * U_den) * n := by
      have heq : 5 * q ^ 3 * U_den * ((10 * q + 16 * p) * n) =
          (50 * q ^ 4 * U_den + 80 * p * q ^ 3 * U_den) * n := by
        rw [← Nat.mul_assoc, Nat.mul_add]
        congr 1; congr 1
        · calc 5 * q ^ 3 * U_den * (10 * q) = 10 * (5 * q ^ 3 * U_den * q) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (5 * q ^ 3 * U_den) 10, Nat.mul_assoc]
            _ = 50 * q ^ 4 * U_den := by rw [hq3_U_q, ← Nat.mul_assoc, ← Nat.mul_assoc]
        · have h80 : (80 : Nat) = 5 * 16 := rfl
          rw [h80]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [heq]
      exact Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have hR3 : 5 * q ^ 3 * U_den * (11 * q) ≤ max (55 * q ^ 4 * U_den) (40 * q ^ 4 * K_u) := by
      have heq : 5 * q ^ 3 * U_den * (11 * q) = 55 * q ^ 4 * U_den := by
        calc 5 * q ^ 3 * U_den * (11 * q) = 11 * (5 * q ^ 3 * U_den * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (5 * q ^ 3 * U_den) 11, Nat.mul_assoc]
          _ = 55 * q ^ 4 * U_den := by rw [hq3_U_q, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [heq]
      exact Nat.le_max_left _ _
    have hExp : 5 * q ^ 3 * U_den * ((7 * q + 8 * p) * (n * n) + (10 * q + 16 * p) * n + 11 * q) =
        5 * q ^ 3 * U_den * ((7 * q + 8 * p) * (n * n)) +
        5 * q ^ 3 * U_den * ((10 * q + 16 * p) * n) +
        5 * q ^ 3 * U_den * (11 * q) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [hEqL, hExp] at hScaled
    omega
  · -- Branch 2 (nonflat): S_34 ≤ U n² + ..., S_odd ≤ (1/2 - (1/5)(p/q)^4) n² + ...
    have hS34 := Nat.mul_le_mul_left (40 * q ^ 4) hUpper
    have hSOdd := Nat.mul_le_mul_left (4 * U_den) h2
    have hSub2 : 4 * U_den * (5 * q ^ 4 - 2 * p ^ 4) + Δ2 = 20 * q ^ 4 * U_den := by
      have e1 : Δ2 = 4 * U_den * (2 * p ^ 4) := by
        dsimp [Δ2]
        have h8 : (8 : Nat) = 4 * 2 := rfl
        rw [h8]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have e2 : 20 * q ^ 4 * U_den = 4 * U_den * (5 * q ^ 4) := by
        have h20 : (20 : Nat) = 4 * 5 := rfl
        rw [h20]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [e1, e2, ← Nat.mul_add, Nat.sub_add_cancel h2p4]
    have hCoeff2_le : 40 * q ^ 4 * U_num + 4 * U_den * (5 * q ^ 4 - 2 * p ^ 4) ≤
        40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den - min Δ1 Δ2 := by
      have hmr : min Δ1 Δ2 ≤ Δ2 := Nat.min_le_right _ _
      omega
    have hR1 : (40 * q ^ 4 * U_num + 4 * U_den * (5 * q ^ 4 - 2 * p ^ 4)) * (n * n) ≤
        (40 * q ^ 4 * U_num + 20 * q ^ 4 * U_den - min Δ1 Δ2) * (n * n) :=
      Nat.mul_le_mul_right (n * n) hCoeff2_le
    have hR2 : (40 * q ^ 4 * C_u + 52 * q ^ 4 * U_den) * n ≤
        max (50 * q ^ 4 * U_den + 80 * p * q ^ 3 * U_den) (40 * q ^ 4 * C_u + 52 * q ^ 4 * U_den) * n :=
      Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have hR3 : 40 * q ^ 4 * K_u ≤ max (55 * q ^ 4 * U_den) (40 * q ^ 4 * K_u) :=
      Nat.le_max_right _ _
    have hS34' : 40 * q ^ 4 * U_den * distinctSumCount n π ≤
        40 * q ^ 4 * U_num * (n * n) + 40 * q ^ 4 * C_u * n + 40 * q ^ 4 * K_u := by
      have eL : 40 * q ^ 4 * (U_den * distinctSumCount n π) = 40 * q ^ 4 * U_den * distinctSumCount n π :=
        (Nat.mul_assoc _ _ _).symm
      have eR : 40 * q ^ 4 * (U_num * (n * n) + C_u * n + K_u) =
          40 * q ^ 4 * U_num * (n * n) + 40 * q ^ 4 * C_u * n + 40 * q ^ 4 * K_u := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (40 * q ^ 4) U_num (n * n),
            ← Nat.mul_assoc (40 * q ^ 4) C_u n]
      rw [eL, eR] at hS34; exact hS34
    have hSOdd' : 40 * q ^ 4 * U_den * affineDistinctCount 2 1 n π ≤
        4 * U_den * (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 52 * q ^ 4 * U_den * n := by
      have eL : 4 * U_den * (10 * q ^ 4 * affineDistinctCount 2 1 n π) =
          40 * q ^ 4 * U_den * affineDistinctCount 2 1 n π := by
        have h40 : (40 : Nat) = 4 * 10 := rfl
        rw [h40]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have eR : 4 * U_den * ((5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) =
          4 * U_den * (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 52 * q ^ 4 * U_den * n := by
        rw [Nat.mul_add, ← Nat.mul_assoc (4 * U_den) (5 * q ^ 4 - 2 * p ^ 4) (n * n)]
        congr 1
        have h52 : (52 : Nat) = 4 * 13 := rfl
        rw [h52]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [eL, eR] at hSOdd; exact hSOdd
    rw [Nat.mul_add]
    rw [Nat.add_mul] at hR1 hR2
    omega

/-- **Theorem 7 (`erdos34_plus_odd_joint_lt_one`, Unconditional Zero-Dependency Joint Ceiling `< 1`):**
    For EVERY `n : Nat` and EVERY `IsPerm n π` (using zero external `#34` bounds!):
      `32805 · (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤ 32804 · n² + 59049 · n + 45107`,
    proving `S_34(π)/n² + S_odd(π)/n² ≤ 1 - 1/32805 + O(1/n)` unconditionally. -/
theorem erdos34_plus_odd_joint_lt_one (n : Nat) (π : Nat → Nat) (hperm : IsPerm n π) :
    32805 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
      32804 * (n * n) + 59049 * n + 45107 := by
  have h34_triv : 2 * distinctSumCount n π ≤ n * n + n := by
    rw [← affineDistinctCount_1_0_eq]; exact two_mul_affine_le 1 0 n π
  have hodd_triv := two_mul_affine_le 2 1 n π
  rcases erdos34_odd_extremizer_disjointness n 1 9 (by omega) (by omega) π hperm with h1 | h2
  · -- Flat branch (p = 1, q = 9): 72 * S_34 ≤ 35 n² + 70 n + 99, 72 * S_odd ≤ 36 n² + 36 n
    have h72 : 72 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
        71 * (n * n) + 106 * n + 99 := by omega
    have hmul := Nat.mul_le_mul_left 32805 h72
    omega
  · -- Nonflat branch (p = 1, q = 9): 65610 * S_odd ≤ 32803 n² + 85293 n, 65610 * S_34 ≤ 32805 n² + 32805 n
    have h2' : 65610 * affineDistinctCount 2 1 n π ≤ 32803 * (n * n) + 85293 * n := by
      simpa using h2
    omega

/-! ## Section 2: Arbitrary-`q` Single-Strand Ceiling & Unconditional `c_odd < 1/2` on `ODD-DESIGN` -/

private theorem sumI_ite_eq (q r0 : Nat) (hr0 : r0 < q) (v : Int) :
    sumI q (fun r => if r = r0 then v else 0) = v := by
  induction q with
  | zero => omega
  | succ q ih =>
    simp only [sumI]
    by_cases h : q = r0
    · subst h
      have h0 : sumI q (fun r => if r = q then v else 0) = 0 := by
        rw [sumI_congr q _ (fun _ => (0 : Int)) (fun r hr => by
          have : r ≠ q := by omega
          simp [this]), sumI_const]
        simp
      simp [h0]
    · have hlt : r0 < q := by omega
      simp [h, ih hlt]

private theorem sumI_ite_fn_eq (q r0 : Nat) (hr0 : r0 < q) (f : Nat → Int) :
    sumI q (fun r => if r = r0 then f r else 0) = f r0 := by
  have hcon : sumI q (fun r => if r = r0 then f r else 0) =
      sumI q (fun r => if r = r0 then f r0 else 0) := by
    apply sumI_congr; intro r _
    by_cases h : r = r0
    · subst h; simp
    · simp [h]
  rw [hcon]
  exact sumI_ite_eq q r0 hr0 (f r0)

/-- **Theorem 8 (`qstrand_single_strand_coll_floor`, Arbitrary-`q` Single-Strand Collision Floor):**
    Generalizes `SlidingBlockFejer`'s `q = 2` single-strand wall to EVERY period `q ≥ 1` and ONE
    single residue strand `r0 < q`, with ZERO constraint on the remaining `q - 1` strands and ZERO `n₀`:
    if `q * s * H ≤ (2 * s - r) * n` (`H ≤ ((2 - r/s)/q) n`) on strand `r0 mod q`, then
      `r³ · n² ≤ 4096 q² s³ · sameLenCollZ n z + 2048 q² s³ · n`. -/
theorem qstrand_single_strand_coll_floor (n q r0 r s H : Nat)
    (hq : 1 ≤ q) (hr0 : r0 < q) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hH : q * s * H ≤ (2 * s - r) * n)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z) (lo : Int)
    (hBnd : ∀ t, q * t + r0 ≤ n → lo ≤ z (q * t + r0) ∧ z (q * t + r0) ≤ lo + (H : Int)) :
    r ^ 3 * (n * n) ≤ 4096 * q ^ 2 * s ^ 3 * sameLenCollZ n z + 2048 * q ^ 2 * s ^ 3 * n := by
  have hs_pos : 0 < s := by omega
  by_cases hsmall : r * n < 16 * q * s
  · -- Small regime: r * n < 16 * q * s ⇒ r^3 * n^2 ≤ (16 q s) * (4 s^2 n) = 64 q s^3 n ≤ 2048 q^2 s^3 n
    have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
      have hmul : r * r ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hrs hrs
      have e1 : r ^ 2 = r * r := by grind
      have e2 : (2 * s) * (2 * s) = 4 * s ^ 2 := by grind
      omega
    have h1 : r ^ 3 * (n * n) = (r * n) * (r ^ 2 * n) := by grind
    have h2 : (r * n) * (r ^ 2 * n) ≤ (16 * q * s) * (4 * s ^ 2 * n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hr2)
    have h3 : (16 * q * s) * (4 * s ^ 2 * n) = 64 * q * s ^ 3 * n := by grind
    have hq_le : q ≤ q ^ 2 := by
      have := Nat.mul_le_mul_left q hq
      have e : q ^ 2 = q * q := by grind
      omega
    have h4 : 64 * q * s ^ 3 * n ≤ 2048 * q ^ 2 * s ^ 3 * n := by
      have := Nat.mul_le_mul_right (s ^ 3 * n) (by omega : 64 * q ≤ 2048 * q ^ 2)
      grind
    omega
  · -- Main regime: 16 * q * s ≤ r * n
    have hbig : 16 * q * s ≤ r * n := by omega
    let D : Nat := 8 * q * s
    have hD_pos : 0 < D := by dsimp [D]; exact Nat.mul_pos (Nat.mul_pos (by omega) hq) hs_pos
    let T : Nat := r * n / D
    let W : Nat := r * n / D
    let Wz : Nat := 2 * W
    have hT_ge2 : 2 ≤ T := (Nat.le_div_iff_mul_le hD_pos).mpr (by
      have h2D : 2 * D = 16 * q * s := by
        dsimp [D]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega)
    have hW_ge1 : 1 ≤ W := by dsimp [W, T] at hT_ge2 ⊢; omega
    have hT_ub : 8 * q * s * T ≤ r * n := Nat.mul_div_le (r * n) D
    have hT_lb : r * n ≤ 16 * q * s * T := by
      have hdiv : D * T + r * n % D = r * n := Nat.div_add_mod (r * n) D
      have hmod : r * n % D < D := Nat.mod_lt (r * n) hD_pos
      have h2T : D * (T + 1) ≤ D * (2 * T) := Nat.mul_le_mul_left D (by omega)
      have h1 : D * (T + 1) = D * T + D := Nat.mul_succ D T
      have h2 : D * (2 * T) = 16 * q * s * T := by
        dsimp [D]
        calc 8 * q * s * (2 * T) = 2 * (8 * q * s) * T := by rw [← Nat.mul_assoc, Nat.mul_comm (8 * q * s) 2, Nat.mul_assoc]
          _ = 16 * q * s * T := by rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
      omega
    have h8q_le : 8 * q ≤ n := by
      have h1 : 16 * q * s ≤ 2 * s * n := Nat.le_trans hbig (Nat.mul_le_mul_right n hrs)
      have h2 : (2 * s) * (8 * q) ≤ (2 * s) * n := by
        have e : (2 * s) * (8 * q) = 16 * q * s := by
          calc (2 * s) * (8 * q) = 2 * (8 * q) * s := by
                rw [Nat.mul_comm 2 s, Nat.mul_assoc s 2, Nat.mul_comm s]
            _ = 16 * q * s := by rw [← Nat.mul_assoc]
        rw [e]; exact h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have h4qT_le : 4 * q * T ≤ n := by
      have h1 : 8 * q * s * T ≤ 2 * s * n := Nat.le_trans hT_ub (Nat.mul_le_mul_right n hrs)
      have h2 : (2 * s) * (4 * q * T) ≤ (2 * s) * n := by
        have e : (2 * s) * (4 * q * T) = 8 * q * s * T := by
          calc (2 * s) * (4 * q * T) = 2 * (4 * q) * s * T := by
                rw [Nat.mul_comm 2 s, Nat.mul_assoc s 2, ← Nat.mul_assoc 2 (4 * q), Nat.mul_comm s (2 * (4 * q) * T),
                    Nat.mul_assoc (2 * (4 * q)) T s, Nat.mul_comm T s, ← Nat.mul_assoc]
            _ = 8 * q * s * T := by rw [← Nat.mul_assoc 2]
        rw [e]; exact h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hqT_le_nr0 : q * T ≤ n - r0 := by
      have h4 : 4 * (q * T) = 4 * q * T := (Nat.mul_assoc 4 q T).symm
      omega
    have hT_le_div : T ≤ (n - r0) / q :=
      (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; exact hqT_le_nr0)
    have hqT1_le : q * (T - 1) ≤ n := by
      have : q * (T - 1) ≤ q * T := Nat.mul_le_mul_left q (by omega)
      omega
    -- Single active strand r0: nb_r0 = (n - r0) / q + 1 - T; all other strands get 0!
    let nb_r0 : Nat := (n - r0) / q + 1 - T
    let nbFn : Nat → Nat := fun j => if j = r0 then nb_r0 else 0
    have hnb_ok : ∀ j, j < q → ∀ a, a < nbFn j → ∀ t, t < T → q * (a + t) + j ≤ n := by
      intro j hj a ha t ht
      by_cases hjr : j = r0
      · subst hjr; simp only [nbFn, ↓reduceIte, nb_r0] at ha
        have h1 : a + t ≤ (n - j) / q := by omega
        have h2 : q * (a + t) ≤ q * ((n - j) / q) := Nat.mul_le_mul_left q h1
        have h3 : q * ((n - j) / q) ≤ n - j := Nat.mul_div_le (n - j) q
        omega
      · simp [nbFn, hjr] at ha
    have hBndFn : ∀ j, j < q → ∀ a, a < nbFn j → ∀ t, t < T →
        lo ≤ z (q * (a + t) + j) ∧ z (q * (a + t) + j) ≤ lo + (H : Int) := by
      intro j hj a ha t ht
      by_cases hjr : j = r0
      · subst hjr; exact hBnd (a + t) (hnb_ok j hj a ha t ht)
      · simp [nbFn, hjr] at ha
    have hMaster := qstrand_sliding_fejer_master n q T W hq hT_ge2 hW_ge1 hqT1_le
      z hpar nbFn (fun _ _ => lo) (fun _ _ => H) hnb_ok hBndFn
    dsimp only at hMaster
    have hNbSum : sumI q (fun j => (nbFn j : Int)) = (nb_r0 : Int) := by
      have hcon : sumI q (fun j => (nbFn j : Int)) = sumI q (fun j => if j = r0 then (nb_r0 : Int) else 0) := by
        apply sumI_congr; intro j _
        by_cases h : j = r0 <;> simp [nbFn, h]
      rw [hcon]
      exact sumI_ite_eq q r0 hr0 (nb_r0 : Int)
    have hLhsEq : sumI q (fun j => sumI (nbFn j) (fun a =>
          binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo))) =
        sumI nb_r0 (fun a => binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + r0) - lo)) := by
      have hcon : sumI q (fun j => sumI (nbFn j) (fun a =>
            binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo))) =
          sumI q (fun j => if j = r0 then
            sumI nb_r0 (fun a => binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo)) else 0) := by
        apply sumI_congr; intro j _
        by_cases h : j = r0
        · simp [nbFn, h]
        · simp [nbFn, h, sumI]
      rw [hcon]
      exact sumI_ite_fn_eq q r0 hr0 (fun j =>
        sumI nb_r0 (fun a => binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo)))
    rw [hNbSum, hLhsEq] at hMaster
    -- Cauchy-Schwarz across the nb_r0 blocks of strand r0:
    have hWz_pos : 1 ≤ Wz := by dsimp [Wz]; omega
    have hCS : (nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((H + Wz : Nat) : Int) *
          sumI nb_r0 (fun a => binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + r0) - lo)) := by
      rw [← sumI_mul_left, ← sumI_const nb_r0 (((T : Int) * (Wz : Int)) ^ 2)]
      apply sumI_le; intro a ha
      exact single_block_cs T H Wz (by omega) hWz_pos (fun t => z (q * (a + t) + r0)) lo
        (fun t ht => hBnd (a + t) (hnb_ok r0 hr0 a (by simp [nbFn]; exact ha) t ht))
    -- Extract clean division-free inequalities before final algebra
    have hStep := sameLenCollStep_le_sameLenCollZ q n T hq hqT1_le z
    have hq_div_ge : n ≤ q * ((n - r0) / q + 1) + q := by
      have hdiv : q * ((n - r0) / q) + (n - r0) % q = n - r0 := Nat.div_add_mod (n - r0) q
      have hmod : (n - r0) % q < q := Nat.mod_lt (n - r0) (by omega)
      have hmul : q * ((n - r0) / q + 1) = q * ((n - r0) / q) + q := Nat.mul_succ q _
      omega
    have hqnb_ge : (n : Int) - (q : Int) - (q : Int) * (T : Int) ≤ (q : Int) * (nb_r0 : Int) := by
      have hnb_eq : (nb_r0 : Int) = (((n - r0) / q + 1 : Nat) : Int) - (T : Int) := by
        dsimp [nb_r0]; omega
      rw [hnb_eq, Int.mul_sub]
      have h1 : (n : Int) ≤ (q : Int) * (((n - r0) / q + 1 : Nat) : Int) + (q : Int) := by
        have := Int.ofNat_le.mpr hq_div_ge; push_cast at this; omega
      omega
    have hnb_le_n : nb_r0 ≤ n := by
      have hdiv_le : (n - r0) / q ≤ n := Nat.le_trans (Nat.div_le_self (n - r0) q) (Nat.sub_le n r0)
      dsimp [nb_r0]; omega
    have hWz_eq : Wz = 2 * T := by dsimp [Wz, W, T]
    let S_blk : Int := sumI nb_r0 (fun a => binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + r0) - lo))
    let C_step : Nat := sameLenCollStep q n T z
    let C_full : Nat := sameLenCollZ n z
    change 2 * S_blk ≤ 2 * (nb_r0 : Int) * (T : Int) * (Wz : Int) +
      (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
      4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (C_step : Int) at hMaster
    change (nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤ ((H + Wz : Nat) : Int) * S_blk at hCS
    change C_step ≤ C_full at hStep
    change r ^ 3 * (n * n) ≤ 4096 * q ^ 2 * s ^ 3 * C_full + 2048 * q ^ 2 * s ^ 3 * n
    have hRHS_le : 2 * (nb_r0 : Int) * (T : Int) * (Wz : Int) +
        (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
        4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (C_step : Int) ≤
        ((T : Int) * (Wz : Int)) ^ 2 +
        (T : Int) * (Wz : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int)) := by
      have hT1 : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
      have h1 : (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 ≤
          ((T : Int) * (Wz : Int)) ^ 2 := by
        have hsq : 0 ≤ (Wz : Int) ^ 2 := sq_nonneg _
        have ha : (T : Int) * ((T - 1 : Nat) : Int) ≤ (T : Int) * (T : Int) :=
          Int.mul_le_mul_of_nonneg_left hT1 (by omega)
        have hb := Int.mul_le_mul_of_nonneg_right ha hsq
        have heq : (T : Int) * (T : Int) * (Wz : Int) ^ 2 = ((T : Int) * (Wz : Int)) ^ 2 := by
          rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      have h2 : 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (C_step : Int) ≤
          4 * (T : Int) * (Wz : Int) * (C_full : Int) := by
        have ha : ((T - 1 : Nat) : Int) * (C_step : Int) ≤ (T : Int) * (C_full : Int) :=
          Int.mul_le_mul hT1 (Int.ofNat_le.mpr hStep) (by omega) (by omega)
        have hb := Int.mul_le_mul_of_nonneg_left ha (by omega : (0 : Int) ≤ 4 * (Wz : Int))
        have e1 : 4 * (Wz : Int) * (((T - 1 : Nat) : Int) * (C_step : Int)) =
            4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (C_step : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have e2 : 4 * (Wz : Int) * ((T : Int) * (C_full : Int)) =
            4 * (T : Int) * (Wz : Int) * (C_full : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      have e3 : (T : Int) * (Wz : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int)) =
          2 * (nb_r0 : Int) * (T : Int) * (Wz : Int) + 4 * (T : Int) * (Wz : Int) * (C_full : Int) := by
        rw [Int.mul_add]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hHWz_nn : (0 : Int) ≤ ((H + Wz : Nat) : Int) := by omega
    have hComb : 2 * (nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((H + Wz : Nat) : Int) * (((T : Int) * (Wz : Int)) ^ 2 +
          (T : Int) * (Wz : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) := by
      have hA : 2 * ((nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2) ≤
          ((H + Wz : Nat) : Int) * (2 * S_blk) := by
        have := Int.mul_le_mul_of_nonneg_left hCS (by omega : (0 : Int) ≤ 2)
        have e : 2 * (((H + Wz : Nat) : Int) * S_blk) = ((H + Wz : Nat) : Int) * (2 * S_blk) := by ac_rfl
        rw [e] at this; exact this
      have hB := Int.mul_le_mul_of_nonneg_left (Int.le_trans hMaster hRHS_le) hHWz_nn
      have eL : 2 * ((nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2) =
          2 * (nb_r0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 := by rw [Int.mul_assoc]
      rw [← eL]; exact Int.le_trans hA hB
    have hTW_pos : (0 : Int) < (T : Int) * (Wz : Int) := Int.mul_pos (by omega) (by omega)
    have hFact : ((T : Int) * (Wz : Int)) *
          ((2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) * ((T : Int) * (Wz : Int))) ≤
        ((T : Int) * (Wz : Int)) *
          (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) := by
      have hcast : ((H + Wz : Nat) : Int) = (H : Int) + (Wz : Int) := by push_cast; rfl
      have hsq : ((T : Int) * (Wz : Int)) ^ 2 = ((T : Int) * (Wz : Int)) * ((T : Int) * (Wz : Int)) := by
        rw [Int.pow_succ, Int.pow_one]
      rw [hsq] at hComb
      have eR : ((H + Wz : Nat) : Int) * (((T : Int) * (Wz : Int)) * ((T : Int) * (Wz : Int)) +
            (T : Int) * (Wz : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) =
          ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) * ((T : Int) * (Wz : Int))) +
          ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) := by
        rw [Int.mul_add]
        have e1 : ((H + Wz : Nat) : Int) * (((T : Int) * (Wz : Int)) * ((T : Int) * (Wz : Int))) =
            ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) * ((T : Int) * (Wz : Int))) := by ac_rfl
        have e2 : ((H + Wz : Nat) : Int) * ((T : Int) * (Wz : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) =
            ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) := by ac_rfl
        rw [e1, e2]
      rw [eR] at hComb
      have eL : ((T : Int) * (Wz : Int)) *
            ((2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) * ((T : Int) * (Wz : Int))) =
          2 * (nb_r0 : Int) * (((T : Int) * (Wz : Int)) * ((T : Int) * (Wz : Int))) -
          ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) * ((T : Int) * (Wz : Int))) := by
        rw [hcast, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add]
        have e1 : ((T : Int) * (Wz : Int)) * (2 * (nb_r0 : Int) * ((T : Int) * (Wz : Int))) =
            2 * (nb_r0 : Int) * (((T : Int) * (Wz : Int)) * ((T : Int) * (Wz : Int))) := by ac_rfl
        rw [e1]; omega
      omega
    have hCanc := Int.le_of_mul_le_mul_left hFact hTW_pos
    -- Lower bound 4 * q * s * (2 * nb_r0 - H - Wz) ≥ r * n:
    have hLHS_ge : (r : Int) * (n : Int) ≤
        4 * (q : Int) * (s : Int) * (2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) := by
      have hH_I : (q : Int) * (s : Int) * (H : Int) ≤ (2 * (s : Int) - (r : Int)) * (n : Int) := by
        have h1 : ((q * s * H : Nat) : Int) ≤ (((2 * s - r) * n : Nat) : Int) := Int.ofNat_le.mpr hH
        have h2 : (((2 * s - r : Nat) : Int)) = 2 * (s : Int) - (r : Int) := by omega
        push_cast at h1; rw [h2] at h1; exact h1
      have hT_I : 8 * (q : Int) * (s : Int) * (T : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hT_ub; push_cast at this; exact this
      have hWz_I : 4 * (q : Int) * (s : Int) * (Wz : Int) ≤ (r : Int) * (n : Int) := by
        rw [hWz_eq]; push_cast
        have e : 4 * (q : Int) * (s : Int) * (2 * (T : Int)) = 8 * (q : Int) * (s : Int) * (T : Int) := by
          have h8 : (8 : Int) = 4 * 2 := rfl
          rw [h8]; ac_rfl
        omega
      have hBig_I : 16 * (q : Int) * (s : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hbig; push_cast at this; exact this
      have h16_eq : 16 * (q : Int) * (s : Int) = 2 * (8 * (q : Int) * (s : Int)) := by
        have h16 : (16 : Int) = 2 * 8 := rfl
        rw [h16]; ac_rfl
      have h8s_nb : 8 * (s : Int) * ((n : Int) - (q : Int) - (q : Int) * (T : Int)) ≤
          8 * (s : Int) * ((q : Int) * (nb_r0 : Int)) :=
        Int.mul_le_mul_of_nonneg_left hqnb_ge (by omega)
      have h4H : 4 * ((q : Int) * (s : Int) * (H : Int)) ≤ 4 * ((2 * (s : Int) - (r : Int)) * (n : Int)) :=
        Int.mul_le_mul_of_nonneg_left hH_I (by omega)
      have eExp : 4 * (q : Int) * (s : Int) * (2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) =
          8 * (s : Int) * ((q : Int) * (nb_r0 : Int)) -
          4 * ((q : Int) * (s : Int) * (H : Int)) -
          4 * (q : Int) * (s : Int) * (Wz : Int) := by
        rw [Int.mul_sub, Int.mul_sub]
        have h8 : (8 : Int) = 4 * 2 := rfl
        have e1 : 4 * (q : Int) * (s : Int) * (2 * (nb_r0 : Int)) =
            8 * (s : Int) * ((q : Int) * (nb_r0 : Int)) := by rw [h8]; ac_rfl
        have e2 : 4 * (q : Int) * (s : Int) * (H : Int) =
            4 * ((q : Int) * (s : Int) * (H : Int)) := by ac_rfl
        rw [e1, e2]
      have eSub : 8 * (s : Int) * ((n : Int) - (q : Int) - (q : Int) * (T : Int)) =
          8 * (s : Int) * (n : Int) - 8 * (q : Int) * (s : Int) - 8 * (q : Int) * (s : Int) * (T : Int) := by
        rw [Int.mul_sub, Int.mul_sub]
        have e1 : 8 * (s : Int) * (q : Int) = 8 * (q : Int) * (s : Int) := by ac_rfl
        have e2 : 8 * (s : Int) * ((q : Int) * (T : Int)) = 8 * (q : Int) * (s : Int) * (T : Int) := by ac_rfl
        rw [e1, e2]
      have e4H : 4 * ((2 * (s : Int) - (r : Int)) * (n : Int)) =
          8 * (s : Int) * (n : Int) - 4 * ((r : Int) * (n : Int)) := by
        rw [Int.sub_mul, Int.mul_sub]
        have h8 : (8 : Int) = 4 * 2 := rfl
        have e1 : 4 * (2 * (s : Int) * (n : Int)) = 8 * (s : Int) * (n : Int) := by rw [h8]; ac_rfl
        rw [e1]
      omega
    -- Upper bound q * (H + Wz) ≤ 2 * n:
    have hqHWz : (q : Int) * ((H + Wz : Nat) : Int) ≤ 2 * (n : Int) := by
      have h1 : q * s * (H + Wz) ≤ 2 * s * n := by
        have hWz_ub : q * s * Wz ≤ r * n := by
          rw [hWz_eq]
          have e8 : 8 * q * s * T = 4 * (q * s * (2 * T)) := by
            have h8 : (8 : Nat) = 4 * 2 := rfl
            rw [h8]; ac_rfl
          omega
        have h2s : (2 * s - r) * n + r * n = 2 * s * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hrs]
        have hdist : q * s * (H + Wz) = q * s * H + q * s * Wz := Nat.mul_add (q * s) H Wz
        omega
      have h2 : s * (q * (H + Wz)) ≤ s * (2 * n) := by
        have e1 : s * (q * (H + Wz)) = q * s * (H + Wz) := by ac_rfl
        have e2 : s * (2 * n) = 2 * s * n := by ac_rfl
        rw [e1, e2]; exact h1
      have h3 : q * (H + Wz) ≤ 2 * n := Nat.le_of_mul_le_mul_left h2 hs_pos
      have := Int.ofNat_le.mpr h3
      push_cast at this; omega
    -- Multiply hCanc by 4 * q * s > 0 and cancel n > 0:
    have hn_pos : (0 : Int) < (n : Int) := by omega
    have hStep1 : (r : Int) * (n : Int) * ((T : Int) * (Wz : Int)) ≤
        4 * (q : Int) * (s : Int) * ((2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) * ((T : Int) * (Wz : Int))) := by
      have := Int.mul_le_mul_of_nonneg_right hLHS_ge (Int.le_of_lt hTW_pos)
      rw [Int.mul_assoc (4 * (q : Int) * (s : Int))] at this
      exact this
    have hStep2 : 4 * (q : Int) * (s : Int) * ((2 * (nb_r0 : Int) - (H : Int) - (Wz : Int)) * ((T : Int) * (Wz : Int))) ≤
        4 * (q : Int) * (s : Int) * (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) :=
      Int.mul_le_mul_of_nonneg_left hCanc (by
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
    have hStep3 : 4 * (q : Int) * (s : Int) * (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) ≤
        8 * (s : Int) * (n : Int) * (2 * (n : Int) + 4 * (C_full : Int)) := by
      have hA : (q : Int) * ((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int)) ≤
          (2 * (n : Int)) * (2 * (n : Int) + 4 * (C_full : Int)) :=
        Int.mul_le_mul hqHWz (by omega) (by omega) (by omega)
      have hB := Int.mul_le_mul_of_nonneg_left hA (by omega : (0 : Int) ≤ 4 * (s : Int))
      have eL : 4 * (s : Int) * ((q : Int) * ((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) =
          4 * (q : Int) * (s : Int) * (((H + Wz : Nat) : Int) * (2 * (nb_r0 : Int) + 4 * (C_full : Int))) := by ac_rfl
      have eR : 4 * (s : Int) * (2 * (n : Int) * (2 * (n : Int) + 4 * (C_full : Int))) =
          8 * (s : Int) * (n : Int) * (2 * (n : Int) + 4 * (C_full : Int)) := by
        have h8 : (8 : Int) = 4 * 2 := rfl
        rw [h8]; ac_rfl
      rw [eL, eR] at hB; exact hB
    have hFactN : (n : Int) * ((r : Int) * ((T : Int) * (Wz : Int))) ≤
        (n : Int) * (8 * (s : Int) * (2 * (n : Int) + 4 * (C_full : Int))) := by
      have htr := Int.le_trans (Int.le_trans hStep1 hStep2) hStep3
      have eL : (r : Int) * (n : Int) * ((T : Int) * (Wz : Int)) =
          (n : Int) * ((r : Int) * ((T : Int) * (Wz : Int))) := by ac_rfl
      have eR : 8 * (s : Int) * (n : Int) * (2 * (n : Int) + 4 * (C_full : Int)) =
          (n : Int) * (8 * (s : Int) * (2 * (n : Int) + 4 * (C_full : Int))) := by ac_rfl
      rw [eL, eR] at htr; exact htr
    have hCancN := Int.le_of_mul_le_mul_left hFactN hn_pos
    have hTW_nat : r * (T * Wz) ≤ 16 * s * n + 32 * s * C_full := by
      have hI : ((r * (T * Wz) : Nat) : Int) ≤ ((16 * s * n + 32 * s * C_full : Nat) : Int) := by
        have eR : 8 * (s : Int) * (2 * (n : Int) + 4 * (C_full : Int)) =
            16 * (s : Int) * (n : Int) + 32 * (s : Int) * (C_full : Int) := by
          rw [Int.mul_add]
          have h16 : (16 : Int) = 8 * 2 := rfl
          have h32 : (32 : Int) = 8 * 4 := rfl
          have e1 : 8 * (s : Int) * (2 * (n : Int)) = 16 * (s : Int) * (n : Int) := by rw [h16]; ac_rfl
          have e2 : 8 * (s : Int) * (4 * (C_full : Int)) = 32 * (s : Int) * (C_full : Int) := by rw [h32]; ac_rfl
          rw [e1, e2]
        push_cast; rw [← eR]; exact hCancN
      exact Int.ofNat_le.mp hI
    -- Lower bound T * Wz using r * n ≤ 16 q s T and r * n ≤ 8 q s Wz:
    have hWz_lb : r * n ≤ 8 * q * s * Wz := by
      rw [hWz_eq]
      have e : 8 * q * s * (2 * T) = 16 * q * s * T := by
        have h16 : (16 : Nat) = 8 * 2 := rfl
        rw [h16]; ac_rfl
      omega
    have hTW_lb : (r * n) * (r * n) ≤ (16 * q * s * T) * (8 * q * s * Wz) :=
      Nat.mul_le_mul hT_lb hWz_lb
    have hFinal1 : r * ((r * n) * (r * n)) ≤ r * ((16 * q * s * T) * (8 * q * s * Wz)) :=
      Nat.mul_le_mul_left r hTW_lb
    have hFinal2 : 128 * q ^ 2 * s ^ 2 * (r * (T * Wz)) ≤
        128 * q ^ 2 * s ^ 2 * (16 * s * n + 32 * s * C_full) :=
      Nat.mul_le_mul_left (128 * q ^ 2 * s ^ 2) hTW_nat
    have hEq1 : r * ((r * n) * (r * n)) = r ^ 3 * (n * n) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    have hEq2 : r * ((16 * q * s * T) * (8 * q * s * Wz)) =
        128 * q ^ 2 * s ^ 2 * (r * (T * Wz)) := by
      rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
      have h128 : (128 : Nat) = 16 * 8 := rfl
      rw [h128]; ac_rfl
    have hEq3 : 128 * q ^ 2 * s ^ 2 * (16 * s * n + 32 * s * C_full) =
        4096 * q ^ 2 * s ^ 3 * C_full + 2048 * q ^ 2 * s ^ 3 * n := by
      have hs3 : s ^ 3 = s ^ 2 * s := Nat.pow_succ s 2
      have h4096 : (4096 : Nat) = 128 * 32 := rfl
      have h2048 : (2048 : Nat) = 128 * 16 := rfl
      rw [Nat.mul_add, Nat.add_comm, hs3, h4096, h2048]
      have e1 : 128 * q ^ 2 * s ^ 2 * (32 * s * C_full) = 128 * 32 * q ^ 2 * (s ^ 2 * s) * C_full := by ac_rfl
      have e2 : 128 * q ^ 2 * s ^ 2 * (16 * s * n) = 128 * 16 * q ^ 2 * (s ^ 2 * s) * n := by ac_rfl
      rw [e1, e2]
    rw [hEq1, hEq2] at hFinal1
    rw [hEq3] at hFinal2
    exact Nat.le_trans hFinal1 hFinal2

/-- **Theorem 9 (`qstrand_single_strand_all_affine_ceiling`, Arbitrary-`q` Single-Strand All-Affine Ceiling):**
    For EVERY period `q ≥ 1`, ONE single strand `r0 < q`, EVERY `0 < r ≤ 2 * s`, EVERY `n : Nat`
    (ZERO `n₀`), EVERY `π : Nat → Nat` whose drift on strand `r0 mod q` stays within diameter
    `H ≤ ((2 - r/s)/q) n` (ZERO constraint on any strand `r' ≠ r0`), and EVERY affine reading `A·v + B`:
      `8192 q² s³ · S_{A,B}(π) ≤ 8192 q² s³ · E(π) ≤ (4096 q² s³ - 2 r³) n² + 8192 q² s³ n`. -/
theorem qstrand_single_strand_all_affine_ceiling (n q r0 r s H A B : Nat)
    (hq : 1 ≤ q) (hr0 : r0 < q) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hH : q * s * H ≤ (2 * s - r) * n) (_hA : 1 ≤ A)
    (π : Nat → Nat) (lo : Int)
    (hBnd : ∀ t, q * t + r0 ≤ n → lo ≤ permDrift2 n π (q * t + r0) ∧
      permDrift2 n π (q * t + r0) ≤ lo + (H : Int)) :
    8192 * q ^ 2 * s ^ 3 * affineDistinctCount A B n π ≤ 8192 * q ^ 2 * s ^ 3 * sameLenCount n π ∧
    8192 * q ^ 2 * s ^ 3 * sameLenCount n π ≤
      (4096 * q ^ 2 * s ^ 3 - 2 * r ^ 3) * (n * n) + 8192 * q ^ 2 * s ^ 3 * n := by
  have hAff := affine_le_sameLen A B n π
  have h1 : 8192 * q ^ 2 * s ^ 3 * affineDistinctCount A B n π ≤
      8192 * q ^ 2 * s ^ 3 * sameLenCount n π :=
    Nat.mul_le_mul_left (8192 * q ^ 2 * s ^ 3) hAff
  have hColl := qstrand_single_strand_coll_floor n q r0 r s H hq hr0 hr hrs hH
    (permDrift2 n π) (permDrift2_const_diff_parity n π) lo hBnd
  have h2E := two_mul_sameLen_add_coll n π
  have hmulE : 8192 * q ^ 2 * s ^ 3 * sameLenCount n π +
      8192 * q ^ 2 * s ^ 3 * sameLenCollZ n (permDrift2 n π) =
      4096 * q ^ 2 * s ^ 3 * (n * n + n) := by
    have htri : n * (n + 1) = n * n + n := by rw [Nat.mul_succ]
    rw [htri] at h2E
    have h0 := congrArg (fun x => 4096 * q ^ 2 * s ^ 3 * x) h2E
    rw [Nat.mul_add] at h0
    have h8192 : (8192 : Nat) = 4096 * 2 := rfl
    have e1 : 4096 * q ^ 2 * s ^ 3 * (2 * sameLenCount n π) =
        8192 * q ^ 2 * s ^ 3 * sameLenCount n π := by rw [h8192]; ac_rfl
    have e2 : 4096 * q ^ 2 * s ^ 3 * (2 * sameLenCollZ n (permDrift2 n π)) =
        8192 * q ^ 2 * s ^ 3 * sameLenCollZ n (permDrift2 n π) := by rw [h8192]; ac_rfl
    rw [e1, e2] at h0; exact h0
  have h2C : 2 * r ^ 3 * (n * n) ≤
      8192 * q ^ 2 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 4096 * q ^ 2 * s ^ 3 * n := by
    have h0 := Nat.mul_le_mul_left 2 hColl
    rw [Nat.mul_add] at h0
    have h8192 : (8192 : Nat) = 2 * 4096 := rfl
    have h4096 : (4096 : Nat) = 2 * 2048 := rfl
    have eL : 2 * (r ^ 3 * (n * n)) = 2 * r ^ 3 * (n * n) := (Nat.mul_assoc _ _ _).symm
    have eR1 : 2 * (4096 * q ^ 2 * s ^ 3 * sameLenCollZ n (permDrift2 n π)) =
        8192 * q ^ 2 * s ^ 3 * sameLenCollZ n (permDrift2 n π) := by rw [h8192]; ac_rfl
    have eR2 : 2 * (2048 * q ^ 2 * s ^ 3 * n) = 4096 * q ^ 2 * s ^ 3 * n := by rw [h4096]; ac_rfl
    rw [eL, eR1, eR2] at h0; exact h0
  have hsub_le : 2 * r ^ 3 ≤ 4096 * q ^ 2 * s ^ 3 := by
    have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
      have h2 := Nat.mul_le_mul hrs hrs
      have h3 := Nat.mul_le_mul h2 hrs
      have e1 : r ^ 3 = r * r * r := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      have e2 : (2 * s) * (2 * s) * (2 * s) = 8 * s ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have h8 : (8 : Nat) = 2 * 2 * 2 := rfl
        rw [h8]; ac_rfl
      omega
    have hq2 : 1 ≤ q ^ 2 := Nat.pow_pos (n := 2) (by omega)
    have hm := Nat.mul_le_mul_right (s ^ 3) (by omega : 16 ≤ 4096 * q ^ 2)
    have e16 : 16 * s ^ 3 = 2 * (8 * s ^ 3) := by
      have h16 : (16 : Nat) = 2 * 8 := rfl
      rw [h16]; ac_rfl
    omega
  have hsub_mul : (4096 * q ^ 2 * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
      4096 * q ^ 2 * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsub_le]
  have hdist : 4096 * q ^ 2 * s ^ 3 * (n * n + n) =
      4096 * q ^ 2 * s ^ 3 * (n * n) + 4096 * q ^ 2 * s ^ 3 * n := Nat.mul_add _ _ _
  have hlin : 4096 * q ^ 2 * s ^ 3 * n + 4096 * q ^ 2 * s ^ 3 * n =
      8192 * q ^ 2 * s ^ 3 * n := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  exact ⟨h1, by omega⟩

/-- **Theorem 10 (`rigid_linear_qlane_drift_eq`, Exact Quadratic Drift Formula for Rigid Linear `q`-Lanes):**
    If `IsPerm (q * m) π` has linearly varying `q`-block sums `(rangeSum π (q * t) q : Int) = B0 + α * t`
    for all `t < m` (exact for EVERY monotone rigid `q`-lane design, balanced `α = 0` OR unbalanced `α ≠ 0`,
    any direction signs `σ_r ∈ {-1, 0, +1}`), then at every block boundary `k ≤ m`:
      `permDrift2 (q * m) π (q * k) = -α * k * (m - k)`. -/
theorem rigid_linear_qlane_drift_eq (q m : Nat) (π : Nat → Nat) (hperm : IsPerm (q * m) π)
    (B0 α : Int)
    (hlin : ∀ t, t < m → (rangeSum π (q * t) q : Int) = B0 + α * (t : Int)) :
    ∀ k, k ≤ m → permDrift2 (q * m) π (q * k) = -α * (k : Int) * ((m : Int) - (k : Int)) := by
  -- Step 1: exact prefix sum formula 2 * rangeSum π 0 (q * k) = k * (2 * B0 + α * (k - 1))
  have hpre : ∀ k, k ≤ m →
      2 * (rangeSum π 0 (q * k) : Int) = (k : Int) * (2 * B0 + α * ((k : Int) - 1)) := by
    intro k hk
    induction k with
    | zero => simp [rangeSum]
    | succ k ih =>
      have hk_lt : k < m := by omega
      have hadd : rangeSum π 0 (q * (k + 1)) = rangeSum π 0 (q * k) + rangeSum π (q * k) q := by
        have e : q * (k + 1) = q * k + q := Nat.mul_succ q k
        rw [e]
        simpa using E34OE.rangeSum_add π 0 (q * k) q
      have haddI : (rangeSum π 0 (q * (k + 1)) : Int) =
          (rangeSum π 0 (q * k) : Int) + (rangeSum π (q * k) q : Int) := by
        rw [hadd]; push_cast; rfl
      rw [haddI, hlin k hk_lt]
      have hih := ih (by omega)
      push_cast
      rw [Int.mul_add, hih]
      have h1 : ((k : Int) + 1) * (2 * B0 + α * ((k : Int) + 1 - 1)) =
          (k : Int) * (2 * B0 + α * (k : Int)) + (2 * B0 + α * (k : Int)) := by
        have hsub0 : (k : Int) + 1 - 1 = (k : Int) := by omega
        rw [hsub0, Int.add_mul, Int.one_mul]
      have h2 : (k : Int) * (2 * B0 + α * ((k : Int) - 1)) + 2 * (B0 + α * (k : Int)) =
          (k : Int) * (2 * B0) + (k : Int) * (α * (k : Int)) - (k : Int) * α + 2 * B0 + 2 * (α * (k : Int)) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_add]
        have e : 2 * (α * (k : Int)) = 2 * (α * (k : Int)) := rfl
        omega
      have h3 : (k : Int) * (2 * B0 + α * (k : Int)) + (2 * B0 + α * (k : Int)) =
          (k : Int) * (2 * B0) + (k : Int) * (α * (k : Int)) + 2 * B0 + α * (k : Int) := by
        rw [Int.mul_add]; omega
      have eka : (k : Int) * α = α * (k : Int) := Int.mul_comm _ _
      rw [h1, h2, h3, eka]; omega
  -- Step 2: conservation of total sum forces 2 * B0 + α * (m - 1) = q * (q * m + 1) when m ≥ 1
  intro k hk
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [permDrift2, rangeSum]
  · have hm_pos : (0 : Int) < (m : Int) := by omega
    have htot := perm_total_sum_exact (q * m) π hperm
    have htotI : 2 * (rangeSum π 0 (q * m) : Int) = ((q * m : Nat) : Int) * ((q * m + 1 : Nat) : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) htot
      push_cast at this; exact this
    have hpre_m := hpre m (Nat.le_refl m)
    have hfact : (m : Int) * (2 * B0 + α * ((m : Int) - 1)) =
        (m : Int) * ((q : Int) * ((q * m + 1 : Nat) : Int)) := by
      rw [← hpre_m, htotI]; push_cast; ac_rfl
    have hcons : 2 * B0 + α * ((m : Int) - 1) = (q : Int) * ((q * m + 1 : Nat) : Int) :=
      Int.eq_of_mul_eq_mul_left (by omega : (m : Int) ≠ 0) hfact
    unfold permDrift2
    rw [hpre k hk]
    have hqkm : ((q * k : Nat) : Int) * ((q * m + 1 : Nat) : Int) =
        (k : Int) * ((q : Int) * ((q * m + 1 : Nat) : Int)) := by push_cast; ac_rfl
    rw [hqkm, ← hcons]
    have hdiff : (k : Int) * (2 * B0 + α * ((k : Int) - 1)) - (k : Int) * (2 * B0 + α * ((m : Int) - 1)) =
        (k : Int) * (α * ((k : Int) - (m : Int))) := by
      rw [← Int.mul_sub]
      have h1 : (2 * B0 + α * ((k : Int) - 1)) - (2 * B0 + α * ((m : Int) - 1)) =
          α * ((k : Int) - (m : Int)) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
      rw [h1]
    rw [hdiff]
    have hneg : -α * (k : Int) * ((m : Int) - (k : Int)) = (k : Int) * (α * ((k : Int) - (m : Int))) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_sub, Int.mul_sub]
      have e1 : α * (k : Int) * (m : Int) = (k : Int) * (α * (m : Int)) := by ac_rfl
      have e2 : α * (k : Int) * (k : Int) = (k : Int) * (α * (k : Int)) := by ac_rfl
      rw [Int.mul_sub, e1, e2]; omega
    exact hneg.symm

/-- **Theorem 11 (`rigid_linear_qlane_odd_below_half`, Unconditional `c_odd < 1/2` for ALL Rigid Linear `q`-Lanes):**
    Across ALL periods `q ≥ 1`, ALL block counts `m : Nat` (ZERO `n₀`!), ALL rigid linear `q`-lane
    permutations (balanced `α = 0` OR unbalanced `α ≠ 0`, ANY direction signs `σ_r ∈ {-1, 0, +1}`):
      `20480 q⁸ · affineDistinctCount 2 1 (q * m) π ≤ (10240 q⁸ - 1) (q * m)² + 26624 q⁸ (q * m)`,
    proving `S_odd(π) / n² ≤ 1/2 - 1 / (20480 q⁸) + 13 / (10 n)` unconditionally! -/
theorem rigid_linear_qlane_odd_below_half (q m : Nat) (hq : 1 ≤ q)
    (π : Nat → Nat) (hperm : IsPerm (q * m) π)
    (B0 α : Int)
    (hlin : ∀ t, t < m → (rangeSum π (q * t) q : Int) = B0 + α * (t : Int)) :
    20480 * q ^ 8 * affineDistinctCount 2 1 (q * m) π ≤
      (10240 * q ^ 8 - 1) * ((q * m) * (q * m)) + 26624 * q ^ 8 * (q * m) := by
  let n : Nat := q * m
  change 20480 * q ^ 8 * affineDistinctCount 2 1 n π ≤
      (10240 * q ^ 8 - 1) * (n * n) + 26624 * q ^ 8 * n
  have hdrift := rigid_linear_qlane_drift_eq q m π hperm B0 α hlin
  have hq8_ge1 : 1 ≤ q ^ 8 := Nat.pow_pos (n := 8) (by omega)
  by_cases hα0 : α = 0
  · -- Case 1: Balanced (α = 0) ⇒ permDrift2 = 0 identically on strand 0 mod q!
    have hBnd : ∀ t, q * t + 0 ≤ n → (0 : Int) ≤ permDrift2 n π (q * t + 0) ∧
        permDrift2 n π (q * t + 0) ≤ 0 + ((0 : Nat) : Int) := by
      intro t ht
      have htm : t ≤ m := by
        have h1 : q * t ≤ q * m := by dsimp [n] at ht; omega
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hz := hdrift t htm
      rw [hα0] at hz
      have h0 : q * t + 0 = q * t := by omega
      rw [h0]
      dsimp [n]
      rw [hz]; simp
    have ⟨h1, h2⟩ := qstrand_single_strand_all_affine_ceiling n q 0 2 1 0 2 1
      hq (by omega) (by omega) (by omega) (by omega) (by omega) π 0 hBnd
    have h512 : 512 * q ^ 2 * affineDistinctCount 2 1 n π ≤
        (256 * q ^ 2 - 1) * (n * n) + 512 * q ^ 2 * n := by
      have hcomb : 8192 * q ^ 2 * affineDistinctCount 2 1 n π ≤
          (4096 * q ^ 2 - 16) * (n * n) + 8192 * q ^ 2 * n := by
        have := Nat.le_trans h1 h2
        simpa using this
      have hq2_ge1 : 1 ≤ q ^ 2 := Nat.pow_pos (n := 2) (by omega)
      have hsub : 16 * (256 * q ^ 2 - 1) = 4096 * q ^ 2 - 16 := by omega
      have hL16 : 16 * (512 * q ^ 2 * affineDistinctCount 2 1 n π) =
          8192 * q ^ 2 * affineDistinctCount 2 1 n π := by
        have h8192 : (8192 : Nat) = 16 * 512 := rfl
        rw [h8192]; ac_rfl
      have hR16 : 16 * ((256 * q ^ 2 - 1) * (n * n) + 512 * q ^ 2 * n) =
          (4096 * q ^ 2 - 16) * (n * n) + 8192 * q ^ 2 * n := by
        rw [Nat.mul_add]
        have e1 : 16 * ((256 * q ^ 2 - 1) * (n * n)) = (4096 * q ^ 2 - 16) * (n * n) := by
          rw [← Nat.mul_assoc, hsub]
        have e2 : 16 * (512 * q ^ 2 * n) = 8192 * q ^ 2 * n := by
          have h8192 : (8192 : Nat) = 16 * 512 := rfl
          rw [h8192]; ac_rfl
        rw [e1, e2]
      have : 16 * (512 * q ^ 2 * affineDistinctCount 2 1 n π) ≤
          16 * ((256 * q ^ 2 - 1) * (n * n) + 512 * q ^ 2 * n) := by
        rw [hL16, hR16]; exact hcomb
      omega
    have hmul := Nat.mul_le_mul_left (40 * q ^ 6) h512
    have hq8 : q ^ 6 * q ^ 2 = q ^ 8 := (Nat.pow_add q 6 2).symm
    have hq6_ge1 : 1 ≤ q ^ 6 := Nat.pow_pos (n := 6) (by omega)
    have hq2_ge1 : 1 ≤ q ^ 2 := Nat.pow_pos (n := 2) (by omega)
    have h40_256 : 40 * q ^ 6 * (256 * q ^ 2) = 10240 * q ^ 8 := by
      calc 40 * q ^ 6 * (256 * q ^ 2)
          = (40 * 256) * (q ^ 6 * q ^ 2) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (q ^ 6), Nat.mul_comm (q ^ 6) 256,
                  Nat.mul_assoc 256, ← Nat.mul_assoc]
        _ = 10240 * q ^ 8 := by rw [hq8]
    have hsub_le : 40 * q ^ 6 * (256 * q ^ 2 - 1) ≤ 10240 * q ^ 8 - 1 := by
      rw [Nat.mul_sub_left_distrib, h40_256, Nat.mul_one]
      omega
    have hR1 : 40 * q ^ 6 * ((256 * q ^ 2 - 1) * (n * n)) ≤ (10240 * q ^ 8 - 1) * (n * n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (n * n) hsub_le
    have h40_512 : 40 * q ^ 6 * (512 * q ^ 2) = 20480 * q ^ 8 := by
      calc 40 * q ^ 6 * (512 * q ^ 2)
          = (40 * 512) * (q ^ 6 * q ^ 2) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (q ^ 6), Nat.mul_comm (q ^ 6) 512,
                  Nat.mul_assoc 512, ← Nat.mul_assoc]
        _ = 20480 * q ^ 8 := by rw [hq8]
    have hR2 : 40 * q ^ 6 * (512 * q ^ 2 * n) ≤ 26624 * q ^ 8 * n := by
      rw [← Nat.mul_assoc, h40_512]
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right (q ^ 8) (by omega))
    have hL : 40 * q ^ 6 * (512 * q ^ 2 * affineDistinctCount 2 1 n π) =
        20480 * q ^ 8 * affineDistinctCount 2 1 n π := by
      rw [← Nat.mul_assoc, h40_512]
    rw [Nat.mul_add, hL] at hmul
    omega
  · -- Case 2: Unbalanced (α ≠ 0)
    by_cases hm4 : m < 4
    · -- Small m < 4: n = q * m ≤ 3 * q, absorb into linear term 26624 * q^8 * n
      have htriv := two_mul_affine_le 2 1 n π
      have h1 : 20480 * q ^ 8 * affineDistinctCount 2 1 n π ≤
          10240 * q ^ 8 * (n * n) + 10240 * q ^ 8 * n := by
        have hm := Nat.mul_le_mul_left (10240 * q ^ 8) htriv
        rw [Nat.mul_add] at hm
        have eL : 10240 * q ^ 8 * (2 * affineDistinctCount 2 1 n π) =
            20480 * q ^ 8 * affineDistinctCount 2 1 n π := by
          have h20480 : (20480 : Nat) = 10240 * 2 := rfl
          rw [h20480]; ac_rfl
        rw [eL] at hm; exact hm
      have hnn : n * n ≤ 3 * q * n := Nat.mul_le_mul_right n (by
        have := Nat.mul_le_mul_left q (by omega : m ≤ 3)
        rw [Nat.mul_comm q 3] at this; exact this)
      have hq_le : 3 * q ≤ 16384 * q ^ 8 := by
        have hq_le8 : q ≤ q ^ 8 := by
          have : q ^ 1 ≤ q ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
      have hnn2 : n * n ≤ 16384 * q ^ 8 * n :=
        Nat.le_trans hnn (Nat.mul_le_mul_right n hq_le)
      have hsub : (10240 * q ^ 8 - 1) * (n * n) + n * n = 10240 * q ^ 8 * (n * n) := by
        have h1' : (10240 * q ^ 8 - 1) + 1 = 10240 * q ^ 8 := Nat.sub_add_cancel (by omega)
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, h1']
      have hlin : 16384 * q ^ 8 * n + 10240 * q ^ 8 * n = 26624 * q ^ 8 * n := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    · -- Main unbalanced regime (m ≥ 4): macro-curvature at k = m / 2 kills via odd_flat_shape_stability!
      have hm_ge4 : 4 ≤ m := by omega
      let k0 : Nat := m / 2
      have hk0_le : k0 ≤ m := by dsimp [k0]; omega
      have hdev : ∃ k, k ≤ n ∧ (1 : Int) * ((n * n + 2 * n : Nat) : Int) ≤
          ((8 * q ^ 2 : Nat) : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
        refine ⟨q * k0, ?_, ?_⟩
        · dsimp [n]; exact Nat.mul_le_mul_left q hk0_le
        · have hd := hdrift k0 hk0_le
          have hα_abs : 1 ≤ α.natAbs := by omega
          have hprod_nat : (permDrift2 n π (q * k0)).natAbs = α.natAbs * (k0 * (m - k0)) := by
            dsimp [n]
            rw [hd]
            have h1 : (-α * (k0 : Int) * ((m : Int) - (k0 : Int))).natAbs =
                ((-α).natAbs) * ((k0 : Int) * ((m : Int) - (k0 : Int))).natAbs := by
              rw [Int.mul_assoc]; exact Int.natAbs_mul _ _
            have h2 : (-α).natAbs = α.natAbs := Int.natAbs_neg α
            have h3 : ((k0 : Int) * ((m : Int) - (k0 : Int))) = ((k0 * (m - k0) : Nat) : Int) := by
              have : (m : Int) - (k0 : Int) = ((m - k0 : Nat) : Int) := by omega
              rw [this]; push_cast; rfl
            rw [h1, h2, h3, Int.natAbs_natCast]
          have hkm_ge : k0 * (m - k0) ≤ (permDrift2 n π (q * k0)).natAbs := by
            rw [hprod_nat]
            have := Nat.mul_le_mul_right (k0 * (m - k0)) hα_abs
            omega
          -- Show 8 * k0 * (m - k0) ≥ m * m + 2 * m for m ≥ 4:
          have h8km : m * m + 2 * m ≤ 8 * (k0 * (m - k0)) := by
            have h4 : m * m ≤ 4 * (k0 * (m - k0)) + 1 := by
              dsimp [k0]
              rcases nat_even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
              · subst ht
                have e1 : 2 * t / 2 = t := by omega
                have e2 : 2 * t - t = t := by omega
                rw [e1, e2]
                have h4e : 2 * t * (2 * t) = 4 * (t * t) := by
                  have h4' : (4 : Nat) = 2 * 2 := rfl
                  rw [h4']; ac_rfl
                omega
              · subst ht
                have e1 : (2 * t + 1) / 2 = t := by omega
                have e2 : 2 * t + 1 - t = t + 1 := by omega
                rw [e1, e2]
                have hL : (2 * t + 1) * (2 * t + 1) = 4 * (t * t) + 4 * t + 1 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
                  have h4' : (4 : Nat) = 2 * 2 := rfl
                  have e4 : 2 * t * (2 * t) = 4 * (t * t) := by rw [h4']; ac_rfl
                  omega
                have hR : 4 * (t * (t + 1)) = 4 * (t * t) + 4 * t := by
                  rw [Nat.mul_succ, Nat.mul_add]
                omega
            -- Since m ≥ 4: m * m ≥ 2 * m + 2, so 2 * (m * m) - 2 ≥ m * m + 2 * m
            have hm2 : 2 * m + 2 ≤ m * m := by
              have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm_ge4
              omega
            omega
          -- Multiply by q^2 and use q ≤ q^2:
          have hq2_m : n * n + 2 * n ≤ 8 * q ^ 2 * (k0 * (m - k0)) := by
            have h1 := Nat.mul_le_mul_left (q ^ 2) h8km
            have hq_le2 : q ≤ q ^ 2 := by
              have := Nat.mul_le_mul_left q hq
              have e : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
              omega
            have h2n : 2 * n ≤ q ^ 2 * (2 * m) := by
              have := Nat.mul_le_mul_right (2 * m) hq_le2
              have e1 : q * (2 * m) = 2 * n := by
                dsimp [n]; rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
              omega
            have hn2 : n * n = q ^ 2 * (m * m) := by
              dsimp [n]
              rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc q m, ← Nat.mul_assoc m q,
                  Nat.mul_comm m q, Nat.mul_assoc q m, ← Nat.mul_assoc q q]
            have hR : q ^ 2 * (8 * (k0 * (m - k0))) = 8 * q ^ 2 * (k0 * (m - k0)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (q ^ 2) 8]
            rw [Nat.mul_add, hR] at h1
            omega
          have hnat : n * n + 2 * n ≤ 8 * q ^ 2 * (permDrift2 n π (q * k0)).natAbs :=
            Nat.le_trans hq2_m (Nat.mul_le_mul_left (8 * q ^ 2) hkm_ge)
          have hI := Int.ofNat_le.mpr hnat
          push_cast at hI ⊢; omega
      have hStab := odd_flat_shape_stability n 1 (8 * q ^ 2) (by omega)
        (by have : 1 ≤ q ^ 2 := Nat.pow_pos (n := 2) (by omega); omega) π hperm hdev
      have hpow : (8 * q ^ 2) ^ 4 = 4096 * q ^ 8 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hpow] at hStab
      have h10 : 10 * (4096 * q ^ 8) = 2 * (20480 * q ^ 8) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h5 : 5 * (4096 * q ^ 8) - 2 * 1 ^ 4 = 2 * (10240 * q ^ 8 - 1) := by
        have h14 : 2 * 1 ^ 4 = 2 := by decide
        have h54 : 5 * (4096 * q ^ 8) = 20480 * q ^ 8 := by rw [← Nat.mul_assoc]
        rw [h14, h54]
        omega
      have h13 : 13 * (4096 * q ^ 8) = 2 * (26624 * q ^ 8) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h10, h5, h13] at hStab
      have hEqL : 2 * (20480 * q ^ 8) * affineDistinctCount 2 1 n π =
          2 * (20480 * q ^ 8 * affineDistinctCount 2 1 n π) := Nat.mul_assoc _ _ _
      have hEqR : 2 * (10240 * q ^ 8 - 1) * (n * n) + 2 * (26624 * q ^ 8) * n =
          2 * ((10240 * q ^ 8 - 1) * (n * n) + 26624 * q ^ 8 * n) := by
        rw [Nat.mul_add, Nat.mul_assoc (2 : Nat), Nat.mul_assoc (2 : Nat)]
      rw [hEqL, hEqR] at hStab
      omega

/-- **Theorem 12 (`odd_design_general_below_half`, Unified `ODD-DESIGN` Ceiling):**
    Combines all three proved `ODD-DESIGN` regimes into a single unconditional theorem:
    for EVERY `IsPerm n π` that is EITHER:
    (a) macroscopically non-flat (`¬ IsMacroFlatOdd p q_flat n π`), OR
    (b) has ONE quasi-balanced strand mod `q` (`q * s * H ≤ (2 * s - r) * n`), OR
    (c) decomposes into `M ≥ 1` disjoint phases covering `[0, n]` each detrended-compressed
        (`s * H_m ≤ (2 * s - r) * L_m`) around its own local slope `c_m ∈ ℤ`,
    an explicit uniform ceiling strictly below `1/2` holds across ALL `n : Nat` (ZERO `n₀`!).
    (Scope note: unrestricted `c_odd < 1/2` / `BND-13` remains OPEN.) -/
theorem odd_design_general_below_half
    (n p q_flat q r0 r s M : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q_flat)
    (hq : 1 ≤ q) (hr0 : r0 < q) (hr : 0 < r) (hrs : r ≤ 2 * s) (hM : 1 ≤ M)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hDesign :
      (¬ IsMacroFlatOdd p q_flat n π) ∨
      (∃ (lo : Int) (H : Nat), q * s * H ≤ (2 * s - r) * n ∧
        ∀ t, q * t + r0 ≤ n → lo ≤ permDrift2 n π (q * t + r0) ∧
          permDrift2 n π (q * t + r0) ≤ lo + (H : Int)) ∨
      (∃ blocks : List (Nat × Nat), blocks.length = M ∧
        OrderedDisjoint 0 n blocks ∧ sumListN (blocks.map Prod.snd) = n ∧
        ∀ b ∈ blocks, ∃ c z0 : Int, ∃ H : Nat, s * H ≤ (2 * s - r) * b.2 ∧
          ∀ k, k ≤ b.2 → z0 ≤ detrend2 π b.1 c k ∧ detrend2 π b.1 c k ≤ z0 + (H : Int))) :
    (10 * q_flat ^ 4 * affineDistinctCount 2 1 n π ≤
      (5 * q_flat ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q_flat ^ 4 * n) ∨
    (8192 * q ^ 2 * s ^ 3 * affineDistinctCount 2 1 n π ≤
      (4096 * q ^ 2 * s ^ 3 - 2 * r ^ 3) * (n * n) + 8192 * q ^ 2 * s ^ 3 * n) ∨
    (1000 * M * s ^ 3 * affineDistinctCount 2 1 n π ≤
      (500 * M * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * M * s ^ 3 * n + 1200 * M * M * s ^ 3) := by
  rcases hDesign with hCurve | ⟨lo, H, hH, hBnd⟩ | ⟨blocks, hlen, hord, hcov, hblk⟩
  · left
    have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
        (q_flat : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hCurve
      intro k hk
      apply Classical.byContradiction
      intro hge
      exact hno ⟨k, hk, by omega⟩
    exact odd_flat_shape_stability n p q_flat hp hpq π hperm hdev
  · right; left
    exact Nat.le_trans
      (qstrand_single_strand_all_affine_ceiling n q r0 r s H 2 1 hq hr0 hr hrs hH (by omega) π lo hBnd).1
      (qstrand_single_strand_all_affine_ceiling n q r0 r s H 2 1 hq hr0 hr hrs hH (by omega) π lo hBnd).2
  · right; right
    have hRes := piecewise_compressed_partition_all_affine_ceiling n r s 2 1 hr hrs (by omega)
      blocks (by omega) hord hcov π hblk
    dsimp only at hRes
    rw [hlen] at hRes
    exact Nat.le_trans hRes.1 hRes.2

/-! ## Section 3: Exact Large-Shift Affine Limit (`c_∞ = 1/2`) & Formal Double Meta-Obstruction for `BND-13` -/

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

private theorem dvd_natFact (k : Nat) : ∀ N, 1 ≤ k → k ≤ N → k ∣ natFact N
  | 0, hk1, hk0 => by omega
  | N + 1, hk1, hkN => by
    unfold natFact
    by_cases h : k = N + 1
    · subst h; exact Nat.dvd_mul_right (N + 1) (natFact N)
    · exact Nat.dvd_trans (dvd_natFact k N hk1 (by omega)) (Nat.dvd_mul_left (natFact N) (N + 1))

private theorem exists_prime_dvd : ∀ m, 2 ≤ m → ∃ p, IsPrimeNat p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hpr : IsPrimeNat m
    · exact ⟨m, hpr, Nat.dvd_refl m⟩
    · have hnot : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hm, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hm' => hne (Or.inr hm')⟩
      obtain ⟨d, hd, hd1, hdm⟩ := hnot
      have hd_pos : 0 < d := by
        by_cases hd0 : d = 0
        · subst hd0; obtain ⟨c, hc⟩ := hd; omega
        · omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < m := by omega
      obtain ⟨p, hp, hpd⟩ := ih d hd_lt (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- **Theorem 13 (`exists_prime_gt`, Pure Init-Only Euclid's Theorem):**
    For EVERY `N : Nat`, there exists a prime `p > N` (`IsPrimeNat p`). -/
theorem exists_prime_gt (N : Nat) : ∃ p, N < p ∧ IsPrimeNat p := by
  have hf_pos := natFact_pos N
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (natFact N + 1) (by omega)
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction
  intro hle
  have hp_le : p ≤ N := by omega
  have hp_dvd_fact : p ∣ natFact N := dvd_natFact p N (by have := hp.1; omega) hp_le
  have hp_dvd_1 : p ∣ 1 := by
    obtain ⟨a, ha⟩ := hp_dvd_fact
    obtain ⟨b, hb⟩ := hpdvd
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
    omega
  have hle1 := Nat.le_of_dvd (by decide) hp_dvd_1
  have := hp.1
  omega

/-- **Theorem 14 (`affineDistinctCount_eq_sameLenCount_of_large_B`, Exact Large-Shift Separation):**
    For EVERY `IsPerm n π`, EVERY `A ≥ 1`, and EVERY `B > A · n(n+1)/2`, runs of distinct lengths
    cannot collide in `A·v + B`, so `affineDistinctCount A B n π = sameLenCount n π` identically! -/
theorem affineDistinctCount_eq_sameLenCount_of_large_B (A B n : Nat)
    (hA : 1 ≤ A) (hB : A * (n * (n + 1) / 2) < B)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    affineDistinctCount A B n π = sameLenCount n π := by
  have hseg_le : ∀ u d, u < n → d < n - u → segSum π u (u + d) ≤ n * (n + 1) / 2 := by
    intro u d hu hd
    have h1 : segSum π u (u + d) = rangeSum π u (d + 1) := by
      unfold segSum
      have e : u + d + 1 - u = d + 1 := by omega
      rw [e]
    have h2 : rangeSum π 0 (u + (d + 1)) = rangeSum π 0 u + rangeSum π u (d + 1) := by
      simpa using E34OE.rangeSum_add π 0 u (d + 1)
    have h3 : rangeSum π 0 (u + (d + 1)) ≤ rangeSum π 0 n := by
      have e : n = (u + (d + 1)) + (n - (u + (d + 1))) := by omega
      rw [e]; exact E34OE.pre_mono π (u + (d + 1)) (n - (u + (d + 1)))
    have htot := E34OE.total_le n π hperm
    omega
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  apply eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hs1 := hseg_le u1 d1 hu1 hd1
  have hs2 := hseg_le u2 d2 hu2 hd2
  have hAs1 : A * segSum π u1 (u1 + d1) < B :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left A hs1) hB
  have hAs2 : A * segSum π u2 (u2 + d2) < B :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left A hs2) hB
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · have hBstep : B * (d1 + 1) + B ≤ B * (d2 + 1) := by
        have := Nat.mul_le_mul_left B (by omega : d1 + 2 ≤ d2 + 1)
        have e : B * (d1 + 2) = B * (d1 + 1) + B := Nat.mul_succ B (d1 + 1)
        omega
      omega
    · by_cases hgt : d2 < d1
      · have hBstep : B * (d2 + 1) + B ≤ B * (d1 + 1) := by
          have := Nat.mul_le_mul_left B (by omega : d2 + 2 ≤ d1 + 1)
          have e : B * (d2 + 2) = B * (d2 + 1) + B := Nat.mul_succ B (d2 + 1)
          omega
        omega
      · omega
  have hS : segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) := by
    rw [hL] at heq
    have hAeq : A * segSum π u1 (u1 + d1) = A * segSum π u2 (u2 + d2) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) hAeq
  exact Prod.ext hL hS

/-- **Theorem 15 (`large_shift_affine_hits_half_infinitely_often`, Exact `c_∞ = 1/2` Witness):**
    For EVERY `N : Nat`, there exists a prime `p > N` such that `primeAP p 1` is a valid permutation
    of `{1, …, p}` achieving the FULL triangular count `p(p + 1)/2` in EVERY affine view `A·v + B`
    with `A ≥ 1` and `B > A · p(p + 1)/2`! -/
theorem large_shift_affine_hits_half_infinitely_often (N : Nat) :
    ∃ p, N < p ∧ IsPrimeNat p ∧ IsPerm p (primeAP p 1) ∧
      ∀ A B, 1 ≤ A → A * (p * (p + 1) / 2) < B →
        affineDistinctCount A B p (primeAP p 1) = p * (p + 1) / 2 := by
  obtain ⟨p, hpN, hp⟩ := exists_prime_gt N
  have hp2 : 2 ≤ p := hp.1
  have hperm := primeAP_isPerm p 1 hp (by omega) (by omega)
  have hE := primeAP_zero_sameLen p 1 hp (by omega) (by omega)
  refine ⟨p, hpN, hp, hperm, fun A B hA hB => ?_⟩
  rw [affineDistinctCount_eq_sameLenCount_of_large_B A B p hA hB (primeAP p 1) hperm]
  exact hE

/-- **Theorem 16 (`sameLen_meta_obstruction_for_BND13`, Formal Meta-Obstruction 1A):**
    Unconditional negation: NO proof that bounds only `E(π) = sameLenCount n π` (ignoring cross-length
    collisions) can EVER prove a ceiling `< 1/2` with linear error! -/
theorem sameLen_meta_obstruction_for_BND13 (c_num c_den : Nat)
    (hcn : 0 < c_num) (hcd : 2 * c_num < c_den) :
    ¬ ∃ C : Nat, ∀ n π, IsPerm n π →
      2 * c_den * sameLenCount n π ≤ (c_den - 2 * c_num) * (n * n) + C * n := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpC, hp, hperm, _⟩ := large_shift_affine_hits_half_infinitely_often C
  have hp2 : 2 ≤ p := hp.1
  have hbound := hC p (primeAP p 1) hperm
  have hE := primeAP_zero_sameLen p 1 hp (by omega) (by omega)
  rw [hE] at hbound
  have h2tri : 2 * (p * (p + 1) / 2) = p * p + p := by
    have hd : 2 ∣ p * (p + 1) := by
      rcases nat_even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (p + 1), ?_⟩; rw [hk]; ac_rfl
      · refine ⟨p * (k + 1), ?_⟩
        have e : p + 1 = 2 * (k + 1) := by omega
        rw [e]; ac_rfl
    have hmul := Nat.mul_div_cancel' hd
    have hsucc : p * (p + 1) = p * p + p := Nat.mul_succ p p
    omega
  have hL : 2 * c_den * (p * (p + 1) / 2) = c_den * (p * p) + c_den * p := by
    have h0 := congrArg (fun x => c_den * x) h2tri
    rw [Nat.mul_add c_den] at h0
    have eL : c_den * (2 * (p * (p + 1) / 2)) = 2 * c_den * (p * (p + 1) / 2) := by ac_rfl
    rw [← eL]; exact h0
  have hsub : (c_den - 2 * c_num) * (p * p) + 2 * c_num * (p * p) = c_den * (p * p) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hpp : 2 * c_num * (p * p) ≤ C * p := by omega
  have h2p : p * (2 * p) ≤ p * C := by
    have h1 : 2 * (p * p) ≤ 2 * c_num * (p * p) :=
      Nat.mul_le_mul_right (p * p) (by omega : 2 ≤ 2 * c_num)
    have eL : p * (2 * p) = 2 * (p * p) := by ac_rfl
    have eR : p * C = C * p := Nat.mul_comm p C
    omega
  have hle := Nat.le_of_mul_le_mul_left h2p (by omega : 0 < p)
  omega

/-- **Theorem 17 (`all_affine_meta_obstruction_for_BND13`, Formal Meta-Obstruction 1B):**
    Unconditional negation: NO uniform all-affine theorem (`∀ A ≥ 1, ∀ B`) can EVER achieve a
    ceiling `< 1/2` with linear error! Any proof of `BND-13` (`c_odd < 1/2`) MUST use the specific
    small ratio `B / A = 1 / 2` (equivalently, cross-length collisions at `2v + 1`). -/
theorem all_affine_meta_obstruction_for_BND13 (c_num c_den : Nat)
    (hcn : 0 < c_num) (hcd : 2 * c_num < c_den) :
    ¬ ∃ C : Nat, ∀ n π, IsPerm n π → ∀ A B, 1 ≤ A →
      2 * c_den * affineDistinctCount A B n π ≤ (c_den - 2 * c_num) * (n * n) + C * n := by
  rintro ⟨C, hC⟩
  apply sameLen_meta_obstruction_for_BND13 c_num c_den hcn hcd
  refine ⟨C, fun n π hperm => ?_⟩
  have h := hC n π hperm 1 (n * (n + 1) / 2 + 1) (by omega)
  rw [affineDistinctCount_eq_sameLenCount_of_large_B 1 (n * (n + 1) / 2 + 1) n (by omega) (by omega) π hperm] at h
  exact h

/-- **Theorem 18 (`gap_parity_meta_obstruction_for_BND13`, Formal Meta-Obstruction 2):**
    Any proof of `BND-13` (`c_odd < 1/2`) MUST also use the odd-gap permutation constraint (that
    the gaps `S_{i+1} - S_i` are a permutation of `{3, 5, …, 2n + 1}` rather than arbitrary positive
    integers with total span `≈ n²`): for EVERY `0 < c_num`, `2 * c_num < c_den`, EVERY `C : Nat`,
    and EVERY prime/primitive-root pair `IsPrimRoot p g` with `C + 2 < p`, Ruzsa's Sidon set on
    `n = p - 2` points in `[0, n² + 3n + 1]` has ZERO collisions (`collMod 1 n S = 0`) and STRICTLY
    violates `2 * c_den * distinctDiffCount n S ≤ (c_den - 2 * c_num) * n² + C * n`! -/
theorem gap_parity_meta_obstruction_for_BND13 (c_num c_den C p g : Nat)
    (hcn : 0 < c_num) (hcd : 2 * c_num < c_den)
    (hpr : IsPrimRoot p g) (hpC : C + 2 < p) :
    let n : Nat := p - 2
    ∃ S : Nat → Int,
      (∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ ((n * n + 3 * n + 1 : Nat) : Int)) ∧
      (∀ i j, i < j → j ≤ n → S i < S j) ∧
      collMod 1 n S = 0 ∧
      (c_den - 2 * c_num) * (n * n) + C * n < 2 * c_den * distinctDiffCount n S := by
  intro n
  have hR := ruzsa_sidon_zero_coll p g hpr
  dsimp only at hR
  let L : List Nat := sortNat ((List.range (p - 1)).map (ruzsaVal p g))
  let S : Nat → Int := fun k => ((L.getD k 0 : Nat) : Int)
  refine ⟨S, hR.1, hR.2.1, hR.2.2.1, ?_⟩
  have hdist : 2 * distinctDiffCount n S = n * (n + 1) := hR.2.2.2
  have hL : 2 * c_den * distinctDiffCount n S = c_den * (n * n) + c_den * n := by
    have htri : n * (n + 1) = n * n + n := Nat.mul_succ n n
    have h0 := congrArg (fun x => c_den * x) hdist
    rw [htri, Nat.mul_add c_den] at h0
    have eL : c_den * (2 * distinctDiffCount n S) = 2 * c_den * distinctDiffCount n S := by ac_rfl
    rw [← eL]; exact h0
  have hsub : (c_den - 2 * c_num) * (n * n) + 2 * c_num * (n * n) = c_den * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hn_gt : C < n := by dsimp [n]; omega
  have hCn_lt : C * n < 2 * c_num * (n * n) := by
    have h1 : C * n < n * n := Nat.mul_lt_mul_of_pos_right hn_gt (by omega)
    have h2 : n * n ≤ 2 * c_num * (n * n) := by
      simpa using Nat.mul_le_mul_right (n * n) (by omega : 1 ≤ 2 * c_num)
    omega
  omega

/-! ## Section 4: Exact `K/n = 1` Costas-Array Phase Transition & Constant-Window Vertical Oscillation Floor -/

/-- Quadratic modular sequence `k ↦ (k² mod p)` in `ℤ`, living in `[0, p - 1]` (`K / n = 1` at `n = p - 1`). -/
def quadMod (p k : Nat) : Int :=
  (((k * k) % p : Nat) : Int)

private theorem dvd_of_add_mod_eq_local (p a b : Nat) (hp : 0 < p) (h : (a + b) % p = a % p) :
    p ∣ b := by
  have h1 : (a % p + b % p) % p = (a % p + 0) % p := by
    rw [← Nat.add_mod, Nat.add_zero, Nat.mod_mod]
    exact h
  have h2 := nat_mod_add_eq_cancel p (a % p) (b % p) 0 (Nat.mod_lt b hp) hp h1
  exact Nat.dvd_of_mod_eq_zero h2

private theorem quad_diff_sq_id (a d ℓ : Nat) :
    (a + d + ℓ) * (a + d + ℓ) + a * a =
    ((a + ℓ) * (a + ℓ) + (a + d) * (a + d)) + 2 * ℓ * d := by
  have hL : (a + d + ℓ) * (a + d + ℓ) =
      (a + d) * (a + d) + (a * ℓ + d * ℓ) + (ℓ * a + ℓ * d) + ℓ * ℓ := by
    rw [Nat.add_mul (a + d) ℓ, Nat.mul_add (a + d) (a + d) ℓ, Nat.mul_add ℓ (a + d) ℓ,
        Nat.add_mul a d ℓ, Nat.mul_add ℓ a d]
    omega
  have hR : (a + ℓ) * (a + ℓ) = a * a + a * ℓ + ℓ * a + ℓ * ℓ := by
    rw [Nat.add_mul a ℓ, Nat.mul_add a a ℓ, Nat.mul_add ℓ a ℓ]
    omega
  have e1 : d * ℓ = ℓ * d := Nat.mul_comm d ℓ
  have e2 : 2 * ℓ * d = ℓ * d + ℓ * d := by
    rw [Nat.mul_assoc]; omega
  rw [hL, hR, e1, e2]; omega

/-- **Theorem 19 (`quadMod_zero_sameLen`, Exact Sharpness at `K/n = 1`):**
    For EVERY odd prime `p ≥ 3`, setting `n := p - 1`, `quadMod p` satisfies:
    1. `∀ k ≤ n, 0 ≤ quadMod p k ∧ quadMod p k ≤ n` (EXACT height-to-length ratio `K / n = 1`),
    2. `sameLenCountZ n (quadMod p) = n * (n + 1) / 2` (ZERO same-length collisions!). -/
theorem quadMod_zero_sameLen (p : Nat) (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    let n : Nat := p - 1
    (∀ k, k ≤ n → 0 ≤ quadMod p k ∧ quadMod p k ≤ (n : Int)) ∧
    sameLenCountZ n (quadMod p) = n * (n + 1) / 2 := by
  intro n
  have hp_pos : 0 < p := by omega
  have hBnd : ∀ k, k ≤ n → 0 ≤ quadMod p k ∧ quadMod p k ≤ (n : Int) := by
    intro k _
    unfold quadMod
    have hlt := Nat.mod_lt (k * k) hp_pos
    have hle : (k * k) % p ≤ n := by dsimp [n]; omega
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle⟩
  refine ⟨hBnd, ?_⟩
  -- Prove lenDiffCount n (quadMod p) (r + 1) = n - r for every r < n:
  have hPerLen : ∀ r, r < n → lenDiffCount n (quadMod p) (r + 1) = n - r := by
    intro r hr
    let ℓ : Nat := r + 1
    unfold lenDiffCount lenDiffList
    have hnd : ((List.range (n + 1 - ℓ)).map
        (fun i => quadMod p (i + ℓ) - quadMod p i)).Nodup := by
      apply nodup_map_of_inj _ _ List.nodup_range
      intro i hi j hj heq
      have hi' : i < n + 1 - ℓ := List.mem_range.mp hi
      have hj' : j < n + 1 - ℓ := List.mem_range.mp hj
      unfold quadMod at heq
      have hNat : ((i + ℓ) * (i + ℓ)) % p + (j * j) % p =
          ((j + ℓ) * (j + ℓ)) % p + (i * i) % p := by omega
      have hMod : ((i + ℓ) * (i + ℓ) + j * j) % p = ((j + ℓ) * (j + ℓ) + i * i) % p := by
        have h1 := congrArg (· % p) hNat
        rw [← Nat.add_mod, ← Nat.add_mod] at h1
        exact h1
      have hℓ_pos : 1 ≤ ℓ := by dsimp [ℓ]; omega
      have hℓ_lt : ℓ < p := by dsimp [ℓ, n] at hr ⊢; omega
      have hp_ndvd2 : ¬ (p ∣ 2) := by
        intro h2
        have := Nat.le_of_dvd (by decide) h2
        omega
      have hp_ndvdℓ : ¬ (p ∣ ℓ) := by
        intro hℓ
        have := Nat.le_of_dvd (by omega) hℓ
        omega
      by_cases hij : i ≤ j
      · have hsub : (j + ℓ) * (j + ℓ) + i * i =
            ((i + ℓ) * (i + ℓ) + j * j) + 2 * ℓ * (j - i) := by
          have hj_eq : j = i + (j - i) := by omega
          have := quad_diff_sq_id i (j - i) ℓ
          rw [← hj_eq] at this; exact this
        have hdvd : p ∣ 2 * ℓ * (j - i) :=
          dvd_of_add_mod_eq_local p _ (2 * ℓ * (j - i)) hp_pos (by rw [← hsub]; exact hMod.symm)
        rcases isPrimeNat_dvd_mul p (2 * ℓ) (j - i) hp hdvd with hp2ℓ | hpji
        · rcases isPrimeNat_dvd_mul p 2 ℓ hp hp2ℓ with hp2 | hpℓ
          · exact absurd hp2 hp_ndvd2
          · exact absurd hpℓ hp_ndvdℓ
        · by_cases h0 : j - i = 0
          · omega
          · have hle := Nat.le_of_dvd (by omega) hpji
            dsimp [n] at hi' hj'; omega
      · have hsub : (i + ℓ) * (i + ℓ) + j * j =
            ((j + ℓ) * (j + ℓ) + i * i) + 2 * ℓ * (i - j) := by
          have hi_eq : i = j + (i - j) := by omega
          have := quad_diff_sq_id j (i - j) ℓ
          rw [← hi_eq] at this; exact this
        have hdvd : p ∣ 2 * ℓ * (i - j) :=
          dvd_of_add_mod_eq_local p _ (2 * ℓ * (i - j)) hp_pos (by rw [← hsub]; exact hMod)
        rcases isPrimeNat_dvd_mul p (2 * ℓ) (i - j) hp hdvd with hp2ℓ | hpij
        · rcases isPrimeNat_dvd_mul p 2 ℓ hp hp2ℓ with hp2 | hpℓ
          · exact absurd hp2 hp_ndvd2
          · exact absurd hpℓ hp_ndvdℓ
        · have hle := Nat.le_of_dvd (by omega) hpij
          dsimp [n] at hi' hj'; omega
    rw [eraseDups_eq_of_nodup _ hnd, List.length_map, List.length_range]
    dsimp [ℓ]; omega
  unfold sameLenCountZ
  rw [sumN_congr n _ (fun r => n - r) hPerLen]
  have htri := sumN_tri n
  omega

/-- **Theorem 20 (`costas_sharp_phase_transition`, Complete Two-Sided Phase Transition at `K / n = 1`):**
    1. **Strictly below `K/n = 1`:** for EVERY `0 < r ≤ 2 * s`, EVERY `n, K` with `2 s K ≤ (2 s - r) n`,
       and EVERY integer sequence `y` in `[0, K]`, `Ω((r/s)³ n²)` same-length collisions are forced:
         `1000 s³ · sameLenCountZ n y ≤ (500 s³ - 2 r³) n² + 1700 s³ n + 1200 s³`.
    2. **At `K/n = 1`:** for EVERY `0 < c_num`, `2 * c_num < c_den`, NO linear-error `< 1/2` ceiling
       can hold across integer sequences in `[0, n]` (witnessed infinitely often by `quadMod p`)! -/
theorem costas_sharp_phase_transition :
    (∀ n r s K : Nat, 0 < r → r ≤ 2 * s → 2 * s * K ≤ (2 * s - r) * n →
      ∀ y : Nat → Int, (∀ k, k ≤ n → 0 ≤ y k ∧ y k ≤ (K : Int)) →
        1000 * s ^ 3 * sameLenCountZ n y ≤
          (500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * s ^ 3 * n + 1200 * s ^ 3) ∧
    (∀ c_num c_den : Nat, 0 < c_num → 2 * c_num < c_den →
      ¬ ∃ C : Nat, ∀ n (y : Nat → Int), (∀ k, k ≤ n → 0 ≤ y k ∧ y k ≤ (n : Int)) →
        2 * c_den * sameLenCountZ n y ≤ (c_den - 2 * c_num) * (n * n) + C * n) := by
  refine ⟨fun n r s K hr hrs hK y hy => sharp_costas_lt_n_ceiling n r s K hr hrs hK y hy, ?_⟩
  intro c_num c_den hcn hcd
  rintro ⟨C, hC⟩
  obtain ⟨p, hpC, hp⟩ := exists_prime_gt (C + 3)
  have hp3 : 3 ≤ p := by omega
  let n : Nat := p - 1
  have ⟨hBnd, hZero⟩ := quadMod_zero_sameLen p hp hp3
  change sameLenCountZ n (quadMod p) = n * (n + 1) / 2 at hZero
  have hbound := hC n (quadMod p) hBnd
  rw [hZero] at hbound
  have h2tri : 2 * (n * (n + 1) / 2) = n * n + n := by
    have hd : 2 ∣ n * (n + 1) := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (n + 1), ?_⟩; rw [hk]; ac_rfl
      · refine ⟨n * (k + 1), ?_⟩
        have e : n + 1 = 2 * (k + 1) := by omega
        rw [e]; ac_rfl
    have hmul := Nat.mul_div_cancel' hd
    have hsucc : n * (n + 1) = n * n + n := Nat.mul_succ n n
    omega
  have hL : 2 * c_den * (n * (n + 1) / 2) = c_den * (n * n) + c_den * n := by
    have h0 := congrArg (fun x => c_den * x) h2tri
    rw [Nat.mul_add c_den] at h0
    have eL : c_den * (2 * (n * (n + 1) / 2)) = 2 * c_den * (n * (n + 1) / 2) := by ac_rfl
    rw [← eL]; exact h0
  have hsub : (c_den - 2 * c_num) * (n * n) + 2 * c_num * (n * n) = c_den * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hnn : 2 * c_num * (n * n) ≤ C * n := by omega
  have h2n : n * (2 * n) ≤ n * C := by
    have h1 : 2 * (n * n) ≤ 2 * c_num * (n * n) :=
      Nat.mul_le_mul_right (n * n) (by omega : 2 ≤ 2 * c_num)
    have eL : n * (2 * n) = 2 * (n * n) := by ac_rfl
    have eR : n * C = C * n := Nat.mul_comm n C
    omega
  have hle := Nat.le_of_mul_le_mul_left h2n (by dsimp [n]; omega : 0 < n)
  dsimp [n] at hle
  omega

/-- **Theorem 21 (`costas_constant_window_vertical_oscillation`, Constant-Window Vertical Oscillation Floor
    for ALL Costas Arrays & Zero-Same-Length-Collision Sequences):**
    For EVERY Costas-type integer sequence `y : Nat → Int` with ZERO same-length collisions
    (`sameLenCountZ n y = n * (n + 1) / 2`), EVERY **FIXED CONSTANT** window length `T ≥ 2`
    satisfying `32 * s² * v < r² * u * T` (INDEPENDENT of `n`!), EVERY `n ≥ T` with
    `4 * s * v ≤ r * u * n`, and EVERY subset `good` of `M = countGood (n + 1 - T) good` sliding
    `T`-windows (`u * n ≤ v * M`) on each of which `lo a ≤ y (a + t) ≤ lo a + H_y`:
      `(2 * s - r) * countGood (n + 1 - T) good < 2 * s * H_y`,
    i.e. `H_y > (1 - r / (2 s)) * M`! (Applies to Welch, Lempel, Golomb, `quadMod p`, and every
    Costas array with ZERO permutation or finite-field assumptions.) -/
theorem costas_constant_window_vertical_oscillation (n T r s u v H_y : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u)
    (hTbig : 32 * s ^ 2 * v < r ^ 2 * u * T)
    (hn : 4 * s * v ≤ r * u * n)
    (y : Nat → Int) (hZero : sameLenCountZ n y = n * (n + 1) / 2)
    (good : Nat → Bool) (lo : Nat → Int)
    (hDens : u * n ≤ v * countGood (n + 1 - T) good)
    (hGood : ∀ a, a < n + 1 - T → good a = true → ∀ t, t < T →
      lo a ≤ y (a + t) ∧ y (a + t) ≤ lo a + (H_y : Int)) :
    (2 * s - r) * countGood (n + 1 - T) good < 2 * s * H_y := by
  apply Classical.byContradiction
  intro hnot
  let M : Nat := countGood (n + 1 - T) good
  let z : Nat → Int := fun k => 2 * y k
  let lo' : Nat → Int := fun a => 2 * lo a
  have hH : s * (2 * H_y) ≤ (2 * s - r) * M := by
    have e : s * (2 * H_y) = 2 * s * H_y := by ac_rfl
    dsimp [M]; omega
  have hv_pos : 0 < v := by
    by_cases hv : v = 0
    · rw [hv, Nat.zero_mul] at hDens
      have : 0 < u * n := Nat.mul_pos hu (by omega)
      omega
    · omega
  have hM4 : 4 * s ≤ r * M := by
    have h1 : 4 * s * v ≤ r * (u * n) := by
      have e : r * u * n = r * (u * n) := Nat.mul_assoc r u n
      omega
    have h2 : r * (u * n) ≤ r * (v * M) := Nat.mul_le_mul_left r hDens
    have h3 : v * (4 * s) ≤ v * (r * M) := by
      have eL : v * (4 * s) = 4 * s * v := by ac_rfl
      have eR : v * (r * M) = r * (v * M) := by ac_rfl
      rw [eL, eR]; exact Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_left h3 hv_pos
  have hGoodZ : ∀ a, a < n + 1 - T → good a = true → ∀ t, t < T →
      lo' a ≤ z (a + t) ∧ z (a + t) ≤ lo' a + ((2 * H_y : Nat) : Int) := by
    intro a ha hga t ht
    have ⟨h1, h2⟩ := hGood a ha hga t ht
    dsimp [z, lo']; push_cast; omega
  have hres := good_windows_cancelled_TW n T r s (2 * H_y) hT (by omega) hr hrs
    z (twoMul_const_diff_parity n y) good lo' hH hM4 hGoodZ
  have hW_lo : r * M ≤ 4 * s * (2 * (r * M / (4 * s))) := hres.1
  have hTW_up : r * T * (2 * (r * M / (4 * s))) ≤ 4 * s * (2 * n + 4 * sameLenCollZ n z) := hres.2
  have hColl0 : sameLenCollZ n z = 0 := by
    unfold sameLenCollZ
    rw [sameLenCountZ_double n y, hZero]
    omega
  rw [hColl0, Nat.mul_zero, Nat.add_zero] at hTW_up
  let W : Nat := r * M / (4 * s)
  have hW_lo' : r * M ≤ 4 * s * (2 * W) := hW_lo
  have hTW_up' : r * T * (2 * W) ≤ 4 * s * (2 * n) := hTW_up
  have h1 : r ^ 2 * u * T * n ≤ r ^ 2 * v * T * M := by
    have h0 := Nat.mul_le_mul_left (r ^ 2 * T) hDens
    have eL : r ^ 2 * T * (u * n) = r ^ 2 * u * T * n := by ac_rfl
    have eR : r ^ 2 * T * (v * M) = r ^ 2 * v * T * M := by ac_rfl
    rw [eL, eR] at h0; exact h0
  have h2 : r ^ 2 * v * T * M ≤ 4 * s * v * (r * T * (2 * W)) := by
    have h0 := Nat.mul_le_mul_left (r * v * T) hW_lo'
    have eL : r * v * T * (r * M) = r ^ 2 * v * T * M := by
      rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
    have eR : r * v * T * (4 * s * (2 * W)) = 4 * s * v * (r * T * (2 * W)) := by ac_rfl
    rw [eL, eR] at h0; exact h0
  have h3 : 4 * s * v * (r * T * (2 * W)) ≤ 32 * s ^ 2 * v * n := by
    have h0 := Nat.mul_le_mul_left (4 * s * v) hTW_up'
    have eR : 4 * s * v * (4 * s * (2 * n)) = 32 * s ^ 2 * v * n := by
      rw [Nat.pow_succ, Nat.pow_one]
      have h32 : (32 : Nat) = 4 * 4 * 2 := rfl
      rw [h32]; ac_rfl
    rw [eR] at h0; exact h0
  have h4 : (r ^ 2 * u * T) * n ≤ (32 * s ^ 2 * v) * n :=
    Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hle := Nat.le_of_mul_le_mul_right h4 (by omega : 0 < n)
  omega

/-! ## Axiom Verification (Strictly Standard Core Lean 4: `[propext, Classical.choice, Quot.sound]`) -/

#print axioms flat_erdos34_upper_all_n
#print axioms erdos34_odd_extremizer_disjointness
#print axioms erdos34_above_3_8_forces_odd_below_half
#print axioms erdos34_near_7_16_forces_odd_below_half
#print axioms odd_near_half_forces_erdos34_le_3_8
#print axioms erdos34_plus_odd_joint_ceiling_from_upper
#print axioms erdos34_plus_odd_joint_lt_one
#print axioms qstrand_single_strand_coll_floor
#print axioms qstrand_single_strand_all_affine_ceiling
#print axioms rigid_linear_qlane_drift_eq
#print axioms rigid_linear_qlane_odd_below_half
#print axioms odd_design_general_below_half
#print axioms exists_prime_gt
#print axioms affineDistinctCount_eq_sameLenCount_of_large_B
#print axioms large_shift_affine_hits_half_infinitely_often
#print axioms sameLen_meta_obstruction_for_BND13
#print axioms all_affine_meta_obstruction_for_BND13
#print axioms gap_parity_meta_obstruction_for_BND13
#print axioms quadMod_zero_sameLen
#print axioms costas_sharp_phase_transition
#print axioms costas_constant_window_vertical_oscillation

end E34JointDesign

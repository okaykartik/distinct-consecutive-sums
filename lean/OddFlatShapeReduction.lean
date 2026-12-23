import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon

/-!
# Quantitative Flat-Shape Stability, Mod-`m` Almost-Sidon Equidistribution, Dual-End Mesoscopic Trap,
# and Zero-Axiom Conditional `c_odd < 1/2` Reduction (`ODD-ALL`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34TwoAxis.affineDistinctCount 2 1` (`S_odd(π)`), and `E34CompressedDrift.permDrift2`
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

## Mathematical Summary (`CNT-45`, `METH-122`, promoting `METH-32` & `METH-64` to Core Lean 4)

For any permutation `π ∈ S_n` of `{1, …, n}` read in the odd problem `2v + 1`, the prefix sums
`S(k) = ∑_{i < k} (2 π(i) + 1) = 2 P_π(k) + k` satisfy `0 = S(0) < S(1) < ⋯ < S(n) = N = n² + 2n`
and exact drift identity
  `S(k) - k(n + 2) = 2 P_π(k) - k(n + 1) = permDrift2 n π k`.

With ZERO Fourier analysis, ZERO floating-point certificates, and ZERO continuum assumptions,
a single exact integer Fejér-window identity across residue classes modulo any `m ≥ 1`:
  `m ∑_{r < m} ∑_{s < N+W} (c_s^{(r)})² ≤ m(n + 1) W + W² + 2 m W · C_{≡ 0 (mod m)}(S)`
yields four unconditional Book theorems and a zero-axiom conditional reduction for `BND-13`:

1. **Exact Multi-Scale `L²` Flatness & Mod-`m` Collision Ceiling (`fejer_mod_upper`,
   `fejer_multiscale_L2_variance`):**
   For EVERY strictly increasing `0 = S(0) < ⋯ < S(n) = N = n² + 2n`, EVERY scale `W ≥ 1`,
   and EVERY modulus `m ≥ 1`, with `B = N + W` and `M = (n + 1) W`:
     `∑_{s < B} (B c_s - M)² ≤ B · [W²(W - 1) + m B W (n + 1 + 2 C_{≡ 0 (mod m)}(S))]`.

2. **Sharp-Exponent `ε⁴` Flat-Shape Stability Dichotomy (`strict_mono_mod_flat_stability`,
   `odd_flat_shape_stability_mod`, `odd_flat_shape_stability`, promoting `METH-32` ✓):**
   Using exact 2-block integer Cauchy–Schwarz `4(B M₁ - A M)² ≤ B²(B S₂ - M²)` (zero Fourier),
   for EVERY `m ≥ 1`, `0 < p`, `4 p ≤ q`, `n : Nat`, and `IsPerm n π`:
   if `∃ k ≤ n, q |permDrift2 n π k| ≥ p(n² + 2n)` (i.e. macroscopic shape deviates from flat by `ε = p/q`),
   then **collisions among differences divisible by `m` ALONE** satisfy
     `p⁴ n² ≤ 5 m q⁴ · C_{≡ 0 (mod m)}(π) + 4 m q⁴ n`
   (at `m = 2`, **even-sum collisions alone** force flatness; at `m = 1`,
     `10 q⁴ · S_odd(π) ≤ (5 q⁴ - 2 p⁴) n² + 13 q⁴ n`, i.e. `S_odd(π)/n² ≤ 1/2 - (1/5) ε⁴ + O(1/n)`,
   matching the exact continuum 2-step exponent `8 ε⁴` up to a constant factor).

3. **Quantitative Almost-Sidon Mod-`m` Equidistribution (`almost_sidon_mod_equidistribution`,
   `odd_perm_mod_equidistribution`, generalizing Lindström 1998 to all `m ≥ 1` and `C ≥ 0`):**
   Let `A_r = #{k ≤ n : S(k) ≡ r (mod m)}` and `V_m = m ∑_{r < m} A_r² - (n + 1)² ≥ 0`. Then:
   - If `V_m ≤ 2 N`: `V_m² ≤ 8 m N (n + 1 + 2 C_{≡ 0 (mod m)}(S))`
     (for pure Sidon sets `C = 0`, `|A_r - (n+1)/m| = O(N^{3/8})`, Lindström's exact exponent;
     for almost-Sidon sets, any `ε n` residue bias forces `Ω(m ε⁴ n²)` collisions mod `m`).
   - If `2 N < V_m`: `V_m ≤ 4 m (n + 1 + 2 C_{≡ 0 (mod m)}(S))`.

4. **Combined Dual-End Mesoscopic Trap (`odd_mesoscopic_flat_trap`) & Zero-Axiom Conditional
   `c_odd < 1/2` Reductions (`flat_odd_anti_tiling_implies_below_half`,
   `mesoscopic_flat_odd_anti_tiling_implies_below_half`, promoting `METH-64` ✓):**
   Combining `odd_flat_shape_stability` with `CompressedDriftAntiSidon.drift_59_all_affine_ceiling`
   (`CNT-43 ✓`) unconditionally traps every near-`1/2` permutation in `ODD-ALL` (`n ≥ 100000`)
   inside the **mesoscopic flat strip** `1.18 n < diam(permDrift2) ∧ max |permDrift2| < (p/q)(n² + 2n)`
   with `ε`-equidistributed mod-`m` prefix sums. Assuming `FlatOddAntiTiling` (or the strictly
   weaker `MesoscopicFlatOddAntiTiling`) as a pure `Prop` hypothesis (ZERO custom axioms) yields
   unconditional `c_odd ≤ 1/2 - δ < 1/2` (`BND-13`) for all `n : Nat` and all `IsPerm n π`.
-/

set_option autoImplicit false

namespace E34OddFlat

open E34OE
open E34TwoAxis
open E34CompressedDrift

/-! ## Section 1: Basic `Nat` / `Int` / `List` Helpers & Exact Permutation Sum -/

theorem perm_total_sum_exact (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  have hle := E34OE.total_le n π hp
  have hge := E34TwoAxis.perm_interval_concentration n 0 n π hp (Nat.zero_le n) (Nat.le_refl n)
  simp only [rangeSum, Nat.sub_zero] at hge
  omega

/-- Prefix sums of the odd-problem sequence `2 π(i) + 1` in `Int`. -/
def oddPrefix (π : Nat → Nat) (k : Nat) : Int :=
  ((rangeSum (affineSeq 2 1 π) 0 k : Nat) : Int)

theorem oddPrefix_eq (π : Nat → Nat) (k : Nat) :
    oddPrefix π k = 2 * ((rangeSum π 0 k : Nat) : Int) + (k : Int) := by
  unfold oddPrefix
  rw [E34TwoAxis.affine_rangeSum]
  omega

theorem oddPrefix_zero (π : Nat → Nat) : oddPrefix π 0 = 0 := by
  simp [oddPrefix, rangeSum]

theorem oddPrefix_end (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    oddPrefix π n = ((n * n + 2 * n : Nat) : Int) := by
  rw [oddPrefix_eq]
  have htot := perm_total_sum_exact n π hp
  have h1 : 2 * rangeSum π 0 n + n = n * n + 2 * n := by
    have hm : n * (n + 1) = n * n + n := by grind
    omega
  omega

theorem oddPrefix_drift_eq (n : Nat) (π : Nat → Nat) (k : Nat) :
    oddPrefix π k - (k : Int) * ((n + 2 : Nat) : Int) = permDrift2 n π k := by
  rw [oddPrefix_eq]
  unfold permDrift2
  grind

theorem oddPrefix_strict_mono (π : Nat → Nat)
    (i j : Nat) (hij : i < j) :
    oddPrefix π i < oddPrefix π j := by
  unfold oddPrefix
  have hsplit : j = i + (j - i) := by omega
  have hadd := E34OE.rangeSum_add (affineSeq 2 1 π) 0 i (j - i)
  rw [← hsplit] at hadd
  have hpos : 1 ≤ rangeSum (affineSeq 2 1 π) (0 + i) (j - i) := by
    have hge1 : 1 ≤ j - i := by omega
    obtain ⟨t, ht⟩ : ∃ t, j - i = t + 1 := ⟨j - i - 1, by omega⟩
    rw [ht, rangeSum]
    unfold affineSeq
    omega
  omega

theorem oddPrefix_bounds (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (k : Nat) (hk : k ≤ n) :
    0 ≤ oddPrefix π k ∧ oddPrefix π k ≤ ((n * n + 2 * n : Nat) : Int) := by
  constructor
  · unfold oddPrefix; omega
  · by_cases hkn : k = n
    · subst hkn; rw [oddPrefix_end k π hp]; omega
    · have hlt := oddPrefix_strict_mono π k n (by omega)
      rw [oddPrefix_end n π hp] at hlt
      omega

theorem oddPrefix_diff_eq_segSum (π : Nat → Nat) (i d : Nat) :
    oddPrefix π (i + d + 1) - oddPrefix π i = ((segSum (affineSeq 2 1 π) i (i + d) : Nat) : Int) := by
  unfold oddPrefix
  have h := E34OE.seg_eq (affineSeq 2 1 π) i d
  have e : i + (d + 1) = i + d + 1 := by omega
  rw [e] at h
  omega

/-- All positive pairwise differences `S(j) - S(i)` (`0 ≤ i < j ≤ n`) as a list. -/
def allDiffs (n : Nat) (S : Nat → Int) : List Int :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun d => S (i + d + 1) - S i

/-- Differences of `S` divisible by `m`. -/
def allDiffsMod (m n : Nat) (S : Nat → Int) : List Int :=
  (allDiffs n S).filter (fun d => d % (m : Int) == 0)

/-- Number of distinct positive differences of `S`. -/
def distinctDiffCount (n : Nat) (S : Nat → Int) : Nat :=
  (allDiffs n S).eraseDups.length

/-- Total number of pairwise collisions `C_tot(S) = |allDiffs| - |allDiffs.eraseDups|`. -/
def totalColl (n : Nat) (S : Nat → Int) : Nat :=
  (allDiffs n S).length - (allDiffs n S).eraseDups.length

/-- Number of collisions among differences divisible by `m`: `C_{≡ 0 (mod m)}(S)`. -/
def collMod (m n : Nat) (S : Nat → Int) : Nat :=
  (allDiffsMod m n S).length - (allDiffsMod m n S).eraseDups.length

theorem allDiffs_length (n : Nat) (S : Nat → Int) :
    2 * (allDiffs n S).length = n * (n + 1) := by
  induction n with
  | zero => simp [allDiffs]
  | succ n ih =>
    unfold allDiffs at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    have hshift :
        ((List.range n).flatMap fun i =>
          (List.range (n + 1 - i)).map fun d => S (i + d + 1) - S i).length =
        ((List.range n).flatMap fun i =>
          (List.range (n - i)).map fun d => S (i + d + 1) - S i).length + n := by
      have hgen : ∀ (L : List Nat), (∀ i ∈ L, i < n) →
          (L.flatMap fun i => (List.range (n + 1 - i)).map fun d => S (i + d + 1) - S i).length =
          (L.flatMap fun i => (List.range (n - i)).map fun d => S (i + d + 1) - S i).length + L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons a as iha =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons]
          have ha : a < n := hL a (by simp)
          have hrest := iha (fun x hx => hL x (by simp [hx]))
          omega
      have h := hgen (List.range n) (fun i hi => List.mem_range.mp hi)
      rw [List.length_range] at h
      exact h
    rw [hshift]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * n + 2 := by grind
    omega

theorem distinctDiffCount_oddPrefix_eq (n : Nat) (π : Nat → Nat) :
    distinctDiffCount n (oddPrefix π) = affineDistinctCount 2 1 n π := by
  unfold distinctDiffCount affineDistinctCount distinctSumCount
  have hmap : allDiffs n (oddPrefix π) = (allConsecSums n (affineSeq 2 1 π)).map Int.ofNat := by
    unfold allDiffs allConsecSums
    rw [List.map_flatMap]
    congr 1; funext i
    rw [List.map_map]
    congr 1; funext d
    exact oddPrefix_diff_eq_segSum π i d
  rw [hmap]
  exact E34TwoAxis.eraseDups_map_eq_of_inj Int.ofNat _ (fun _ _ _ _ hxy => Int.ofNat.inj hxy)

theorem allDiffsMod_one (n : Nat) (S : Nat → Int) :
    allDiffsMod 1 n S = allDiffs n S := by
  unfold allDiffsMod
  have htrue : ∀ d : Int, (d % ((1 : Nat) : Int) == 0) = true := fun d => by
    simp
  induction (allDiffs n S) with
  | nil => rfl
  | cons a as ih => simp only [List.filter_cons, htrue a, ↓reduceIte, ih]

theorem collMod_one_eq_totalColl (n : Nat) (S : Nat → Int) :
    collMod 1 n S = totalColl n S := by
  unfold collMod totalColl
  rw [allDiffsMod_one]

/-- Filtering a list never increases its duplicate excess `L.length - L.eraseDups.length`. -/
theorem filter_coll_le {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (L : List α) :
    (L.filter p).length - (L.filter p).eraseDups.length ≤ L.length - L.eraseDups.length := by
  have hle_p : (L.filter p).eraseDups.length ≤ (L.filter p).length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have hle_np : (L.filter (fun x => !p x)).eraseDups.length ≤ (L.filter (fun x => !p x)).length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have hlen_split : (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
    clear hle_p hle_np
    induction L with
    | nil => simp
    | cons a as ih =>
      cases hpa : p a <;> simp [hpa] <;> omega
  have hed_split : L.eraseDups.length ≤
      (L.filter p).eraseDups.length + (L.filter (fun x => !p x)).eraseDups.length := by
    have hsub : ∀ x ∈ L.eraseDups,
        x ∈ (L.filter p).eraseDups ++ (L.filter (fun y => !p y)).eraseDups := by
      intro x hx
      rw [E34TwoAxis.mem_eraseDups_iff] at hx
      rw [List.mem_append, E34TwoAxis.mem_eraseDups_iff, E34TwoAxis.mem_eraseDups_iff,
          List.mem_filter, List.mem_filter]
      cases hpx : p x
      · exact Or.inr ⟨hx, by simp⟩
      · exact Or.inl ⟨hx, rfl⟩
    have hle := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup L) hsub
    rw [List.length_append] at hle
    exact hle
  omega

theorem collMod_le_totalColl (m n : Nat) (S : Nat → Int) :
    collMod m n S ≤ totalColl n S :=
  filter_coll_le _ (allDiffs n S)

/-! ## Section 2: Exact Modular Fejér-Window Identity & Multi-Scale `L²` Flatness -/

/-- Window bin count restricted to indices `k ≤ n` with `S(k) % m = r`. -/
def binCountMod (n : Nat) (S : Nat → Int) (W m r : Nat) (w : Nat) : Int :=
  sumI (n + 1) (fun k =>
    if S k % (m : Int) = (r : Int) ∧ S k ≤ (w : Int) ∧ (w : Int) < S k + (W : Int) then 1 else 0)

/-- Sum of squared bin counts in residue class `r (mod m)`. -/
def binSqSumMod (n N W : Nat) (S : Nat → Int) (m r : Nat) : Int :=
  sumI (N + W) (fun w => (binCountMod n S W m r w) ^ 2)

/-- Number of indices `k ≤ n` with `S(k) % m = r`. -/
def resCount (n : Nat) (S : Nat → Int) (m r : Nat) : Int :=
  sumI (n + 1) (fun k => if S k % (m : Int) = (r : Int) then 1 else 0)

theorem sumI_binCountMod (n N W m r : Nat) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int)) :
    sumI (N + W) (binCountMod n S W m r) = (W : Int) * resCount n S m r := by
  unfold binCountMod resCount
  rw [sumI_swap]
  have hpt : ∀ k, k < n + 1 →
      sumI (N + W) (fun w =>
        if S k % (m : Int) = (r : Int) ∧ S k ≤ (w : Int) ∧ (w : Int) < S k + (W : Int)
        then (1 : Int) else 0) =
      (W : Int) * (if S k % (m : Int) = (r : Int) then 1 else 0) := by
    intro k hk
    by_cases hmod : S k % (m : Int) = (r : Int)
    · simp only [hmod, true_and, ↓reduceIte, Int.mul_one]
      have hSk := hS k (by omega)
      let a := (S k).toNat
      have ha_cast : (a : Int) = S k := by dsimp [a]; omega
      have ha_le : a ≤ N := by dsimp [a]; omega
      have hsplit : N + W = a + (W + (N - a)) := by omega
      rw [sumI_split_eq hsplit, sumI_split]
      have hA : sumI a (fun w => if S k ≤ (w : Int) ∧ (w : Int) < S k + (W : Int) then (1 : Int) else 0) = 0 := by
        rw [sumI_congr a _ (fun _ => 0) (fun w hw => by
          have : ¬ (S k ≤ (w : Int) ∧ (w : Int) < S k + (W : Int)) := by omega
          simp [this]), sumI_const]; simp
      have hB : sumI W (fun u =>
          if S k ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S k + (W : Int) then (1 : Int) else 0) =
          (W : Int) := by
        rw [sumI_congr W _ (fun _ => (1 : Int)) (fun u hu => by split <;> omega), sumI_const]; omega
      have hC : sumI (N - a) (fun v =>
          if S k ≤ ((a + (W + v) : Nat) : Int) ∧ ((a + (W + v) : Nat) : Int) < S k + (W : Int)
          then (1 : Int) else 0) = 0 := by
        rw [sumI_congr (N - a) _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
      rw [hA, hB, hC]; omega
    · simp only [hmod, false_and, ↓reduceIte, Int.mul_zero]
      rw [sumI_const]; simp
  rw [sumI_congr (n + 1) _ _ hpt, sumI_mul_left]

theorem sum_resCount (n m : Nat) (hm : 1 ≤ m) (S : Nat → Int) :
    sumI m (fun r => resCount n S m r) = ((n + 1 : Nat) : Int) := by
  unfold resCount
  rw [sumI_swap]
  have hpt : ∀ k, k < n + 1 →
      sumI m (fun r => if S k % (m : Int) = (r : Int) then (1 : Int) else 0) = 1 := by
    intro k _
    let r0 := (S k % (m : Int)).toNat
    have hr0_lt : r0 < m := by
      have h1 : 0 ≤ S k % (m : Int) := Int.emod_nonneg (S k) (by omega)
      have h2 : S k % (m : Int) < (m : Int) := Int.emod_lt_of_pos (S k) (by omega)
      dsimp [r0]; omega
    have hr0_cast : (r0 : Int) = S k % (m : Int) := by
      have h1 : 0 ≤ S k % (m : Int) := Int.emod_nonneg (S k) (by omega)
      dsimp [r0]; omega
    have hcongr : sumI m (fun r => if S k % (m : Int) = (r : Int) then (1 : Int) else 0) =
        sumI m (fun r => if r = r0 then (1 : Int) else 0) :=
      sumI_congr m _ _ (fun r _ => by by_cases h : r = r0 <;> simp [h] <;> omega)
    rw [hcongr, sumI_indicator_eq m r0 hr0_lt 1]
  rw [sumI_congr (n + 1) _ (fun _ => (1 : Int)) hpt, sumI_const]; omega

theorem binCount_eq_sum_binCountMod (n W m w : Nat) (hm : 1 ≤ m) (S : Nat → Int) :
    binCount n S W w = sumI m (fun r => binCountMod n S W m r w) := by
  unfold binCount binCountMod
  rw [sumI_swap]
  apply sumI_congr; intro k _
  by_cases hwin : S k ≤ (w : Int) ∧ (w : Int) < S k + (W : Int)
  · simp only [hwin, and_true, ↓reduceIte]
    let r0 := (S k % (m : Int)).toNat
    have hr0_lt : r0 < m := by
      have h1 : 0 ≤ S k % (m : Int) := Int.emod_nonneg (S k) (by omega)
      have h2 : S k % (m : Int) < (m : Int) := Int.emod_lt_of_pos (S k) (by omega)
      dsimp [r0]; omega
    have hr0_cast : (r0 : Int) = S k % (m : Int) := by
      have h1 : 0 ≤ S k % (m : Int) := Int.emod_nonneg (S k) (by omega)
      dsimp [r0]; omega
    have hcongr : sumI m (fun r => if S k % (m : Int) = (r : Int) then (1 : Int) else 0) =
        sumI m (fun r => if r = r0 then (1 : Int) else 0) :=
      sumI_congr m _ _ (fun r _ => by by_cases h : r = r0 <;> simp [h] <;> omega)
    rw [hcongr, sumI_indicator_eq m r0 hr0_lt 1]
  · simp only [hwin, and_false, ↓reduceIte]
    rw [sumI_const]; simp

/-- Pointwise Cauchy–Schwarz across `m` residue classes: `binSqSum ≤ m ∑_{r < m} binSqSumMod r`. -/
theorem binSqSum_le_mul_sum_mod (n N W m : Nat) (hm : 1 ≤ m) (S : Nat → Int) :
    binSqSum n N W S ≤ (m : Int) * sumI m (fun r => binSqSumMod n N W S m r) := by
  unfold binSqSum binSqSumMod
  rw [sumI_swap, ← sumI_mul_left]
  apply sumI_le; intro w _
  rw [binCount_eq_sum_binCountMod n W m w hm S]
  have hcs := cauchy_schwarz_int m (fun _ => (1 : Int)) (fun r => binCountMod n S W m r w)
  have h1 : sumI m (fun r => (1 : Int) * binCountMod n S W m r w) =
      sumI m (fun r => binCountMod n S W m r w) :=
    sumI_congr m _ _ (fun r _ => Int.one_mul _)
  have h2 : sumI m (fun _ => ((1 : Int) ^ 2)) = (m : Int) := by
    rw [sumI_const]; omega
  rw [h1, h2] at hcs
  exact hcs

/-- Exact Fejér double counting inside all `m` residue classes combined. -/
theorem sum_binSqSumMod_eq_pair_fejer (n N W m : Nat) (hm : 1 ≤ m) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int)) :
    sumI m (fun r => binSqSumMod n N W S m r) =
      sumI (n + 1) (fun i => sumI (n + 1) (fun j =>
        if (S j - S i) % (m : Int) = 0 then fejerKer W (S j - S i) else 0)) := by
  unfold binSqSumMod
  rw [sumI_swap]
  have h1 : sumI (N + W) (fun w => sumI m (fun r => (binCountMod n S W m r w) ^ 2)) =
      sumI (N + W) (fun w => sumI (n + 1) (fun i => sumI (n + 1) (fun j =>
        if (S j - S i) % (m : Int) = 0 ∧
           (S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
           (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) then 1 else 0))) := by
    apply sumI_congr; intro w _
    have hexp : sumI m (fun r => (binCountMod n S W m r w) ^ 2) =
        sumI m (fun r => sumI (n + 1) (fun i => sumI (n + 1) (fun j =>
          if (S i % (m : Int) = (r : Int) ∧ S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
             (S j % (m : Int) = (r : Int) ∧ S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))
          then (1 : Int) else 0))) := by
      apply sumI_congr; intro r _
      have hsq : (binCountMod n S W m r w) ^ 2 = binCountMod n S W m r w * binCountMod n S W m r w := by grind
      rw [hsq]; unfold binCountMod
      rw [← sumI_mul_right]
      apply sumI_congr; intro i _
      rw [← sumI_mul_left]
      apply sumI_congr; intro j _
      split <;> split <;> simp_all
    rw [hexp, sumI_swap]
    apply sumI_congr; intro i _
    rw [sumI_swap]
    apply sumI_congr; intro j _
    by_cases hwin : (S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
                    (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))
    · by_cases hmod : (S j - S i) % (m : Int) = 0
      · have hsame : S j % (m : Int) = S i % (m : Int) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
        let r0 := (S i % (m : Int)).toNat
        have hr0_lt : r0 < m := by
          have hlo : 0 ≤ S i % (m : Int) := Int.emod_nonneg (S i) (by omega)
          have hhi : S i % (m : Int) < (m : Int) := Int.emod_lt_of_pos (S i) (by omega)
          dsimp [r0]; omega
        have hr0_cast : (r0 : Int) = S i % (m : Int) := by
          have hlo : 0 ≤ S i % (m : Int) := Int.emod_nonneg (S i) (by omega)
          dsimp [r0]; omega
        have hcongr : sumI m (fun r =>
            if (S i % (m : Int) = (r : Int) ∧ S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
               (S j % (m : Int) = (r : Int) ∧ S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))
            then (1 : Int) else 0) =
            sumI m (fun r => if r = r0 then (1 : Int) else 0) :=
          sumI_congr m _ _ (fun r _ => by
            rw [hsame]; by_cases h : r = r0 <;> simp [h, hwin.1, hwin.2] <;> omega)
        rw [hcongr, sumI_indicator_eq m r0 hr0_lt 1]
        simp only [hmod, hwin, true_and, ↓reduceIte]
      · have hne : S j % (m : Int) ≠ S i % (m : Int) := fun heq =>
          hmod (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
        simp only [hmod, false_and, ↓reduceIte]
        rw [sumI_congr m _ (fun _ => 0) (fun r _ => by
          have : ¬ ((S i % (m : Int) = (r : Int) ∧ S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
                    (S j % (m : Int) = (r : Int) ∧ S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))) := by
            intro hc; exact hne (hc.2.1.trans hc.1.1.symm)
          simp [this]), sumI_const]; simp
    · simp only [hwin, and_false, ↓reduceIte]
      rw [sumI_congr m _ (fun _ => 0) (fun r _ => by
        have : ¬ ((S i % (m : Int) = (r : Int) ∧ S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
                  (S j % (m : Int) = (r : Int) ∧ S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))) := by
          intro hc; exact hwin ⟨hc.1.2, hc.2.2⟩
        simp [this]), sumI_const]; simp
  rw [h1, sumI_swap]
  apply sumI_congr; intro i hi
  rw [sumI_swap]
  apply sumI_congr; intro j hj
  by_cases hmod : (S j - S i) % (m : Int) = 0
  · simp only [hmod, true_and, ↓reduceIte]
    have hSi := hS i (by omega)
    have hSj := hS j (by omega)
    let lo := max (S i).toNat (S j).toNat
    let hi' := min ((S i).toNat + W) ((S j).toNat + W)
    have hlo_cast : (lo : Int) = max (S i) (S j) := by dsimp [lo]; omega
    have hhi_cast : (hi' : Int) = min (S i + (W : Int)) (S j + (W : Int)) := by dsimp [hi']; omega
    have hhi_le : hi' ≤ N + W := by dsimp [hi']; omega
    by_cases hnon : lo ≤ hi'
    · have hsplit : N + W = lo + ((hi' - lo) + (N + W - hi')) := by omega
      rw [sumI_split_eq hsplit, sumI_split]
      have hA : sumI lo (fun w =>
          if (S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
             (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) then (1 : Int) else 0) = 0 := by
        rw [sumI_congr lo _ (fun _ => 0) (fun w hw => by
          have : ¬ ((S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
                    (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))) := by omega
          simp [this]), sumI_const]; simp
      have hB : sumI (hi' - lo) (fun u =>
          if (S i ≤ ((lo + u : Nat) : Int) ∧ ((lo + u : Nat) : Int) < S i + (W : Int)) ∧
             (S j ≤ ((lo + u : Nat) : Int) ∧ ((lo + u : Nat) : Int) < S j + (W : Int))
          then (1 : Int) else 0) = ((hi' - lo : Nat) : Int) := by
        rw [sumI_congr (hi' - lo) _ (fun _ => (1 : Int)) (fun u hu => by split <;> omega), sumI_const]; omega
      have hC : sumI (N + W - hi') (fun v =>
          if (S i ≤ ((lo + ((hi' - lo) + v) : Nat) : Int) ∧
              ((lo + ((hi' - lo) + v) : Nat) : Int) < S i + (W : Int)) ∧
             (S j ≤ ((lo + ((hi' - lo) + v) : Nat) : Int) ∧
              ((lo + ((hi' - lo) + v) : Nat) : Int) < S j + (W : Int))
          then (1 : Int) else 0) = 0 := by
        rw [sumI_congr (N + W - hi') _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
      rw [hA, hB, hC]
      unfold fejerKer
      split <;> omega
    · have hzero : sumI (N + W) (fun w =>
          if (S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
             (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) then (1 : Int) else 0) = 0 := by
        rw [sumI_congr (N + W) _ (fun _ => 0) (fun w _ => by
          have : ¬ ((S i ≤ (w : Int) ∧ (w : Int) < S i + (W : Int)) ∧
                    (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int))) := by omega
          simp [this]), sumI_const]; simp
      rw [hzero]; unfold fejerKer
      have : ¬ ((S j - S i).natAbs < W) := by omega
      simp [this]
  · simp only [hmod, false_and, ↓reduceIte]
    rw [sumI_const]; simp

/-- Exact decomposition of symmetric double sum into diagonal plus twice strict upper triangle. -/
theorem sumI_symm_diag_tri (n : Nat) (f : Nat → Nat → Int)
    (hsym : ∀ i j, i ≤ n → j ≤ n → f i j = f j i) :
    sumI (n + 1) (fun i => sumI (n + 1) (fun j => f i j)) =
      sumI (n + 1) (fun i => f i i) +
      2 * sumI n (fun i => sumI (n - i) (fun d => f i (i + d + 1))) := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    have hsym' : ∀ i j, i ≤ n → j ≤ n → f i j = f j i := fun i j hi hj => hsym i j (by omega) (by omega)
    have hL : sumI (n + 2) (fun i => sumI (n + 2) (fun j => f i j)) =
        sumI (n + 1) (fun i => sumI (n + 1) (fun j => f i j)) +
        sumI (n + 1) (fun i => f i (n + 1)) +
        sumI (n + 1) (fun j => f (n + 1) j) + f (n + 1) (n + 1) := by
      have hOuter : sumI (n + 2) (fun i => sumI (n + 2) (fun j => f i j)) =
          sumI (n + 1) (fun i => sumI (n + 2) (fun j => f i j)) + sumI (n + 2) (fun j => f (n + 1) j) :=
        sumI_succ (n + 1) (fun i => sumI (n + 2) (fun j => f i j))
      have hA : sumI (n + 1) (fun i => sumI (n + 2) (fun j => f i j)) =
          sumI (n + 1) (fun i => sumI (n + 1) (fun j => f i j)) +
          sumI (n + 1) (fun i => f i (n + 1)) := by
        rw [← sumI_add]
        apply sumI_congr; intro i _
        exact sumI_succ (n + 1) (fun j => f i j)
      have hB : sumI (n + 2) (fun j => f (n + 1) j) =
          sumI (n + 1) (fun j => f (n + 1) j) + f (n + 1) (n + 1) :=
        sumI_succ (n + 1) (fun j => f (n + 1) j)
      rw [hOuter, hA, hB]; omega
    have hEqCross : sumI (n + 1) (fun j => f (n + 1) j) = sumI (n + 1) (fun i => f i (n + 1)) :=
      sumI_congr (n + 1) _ _ (fun i hi => hsym (n + 1) i (by omega) (by omega))
    have hTri : sumI (n + 1) (fun i => sumI (n + 1 - i) (fun d => f i (i + d + 1))) =
        sumI n (fun i => sumI (n - i) (fun d => f i (i + d + 1))) +
        sumI (n + 1) (fun i => f i (n + 1)) := by
      rw [sumI_succ]
      have hlast : sumI (n + 1 - n) (fun d => f n (n + d + 1)) = f n (n + 1) := by
        have h1 : n + 1 - n = 1 := by omega
        rw [h1]; simp [sumI]
      rw [hlast]
      have hbody : sumI n (fun i => sumI (n + 1 - i) (fun d => f i (i + d + 1))) =
          sumI n (fun i => sumI (n - i) (fun d => f i (i + d + 1))) +
          sumI n (fun i => f i (n + 1)) := by
        rw [← sumI_add]
        apply sumI_congr; intro i hi
        have h1 : n + 1 - i = (n - i) + 1 := by omega
        rw [h1, sumI_succ]
        have h2 : i + (n - i) + 1 = n + 1 := by omega
        rw [h2]
      rw [hbody, sumI_succ]; omega
    have hDiag : sumI (n + 2) (fun i => f i i) = sumI (n + 1) (fun i => f i i) + f (n + 1) (n + 1) :=
      sumI_succ (n + 1) (fun i => f i i)
    rw [hL, hEqCross, ih hsym', hTri, hDiag]
    omega

/-- Helper: list sum in `Int`. -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

theorem listSumInt_append (a b : List Int) :
    listSumInt (a ++ b) = listSumInt a + listSumInt b := by
  induction a with
  | nil => simp [listSumInt]
  | cons x xs ih => simp [listSumInt, ih]; omega

theorem listSumInt_map_le {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≤ g x) : listSumInt (L.map f) ≤ listSumInt (L.map g) := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem listSumInt_map_const {α : Type} (L : List α) (c : Int) :
    listSumInt (L.map (fun _ => c)) = (L.length : Int) * c := by
  induction L with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt, ih, List.length_cons]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]; omega

/-- Partition a list sum into its first occurrences (`eraseDups`) plus its duplicates! -/
theorem listSumInt_le_eraseDups_plus_excess {α : Type} [BEq α] [LawfulBEq α]
    (L : List α) (f : α → Int) (M : Int) (hM : ∀ x ∈ L, f x ≤ M) :
    listSumInt (L.map f) ≤
      listSumInt (L.eraseDups.map f) + ((L.length - L.eraseDups.length : Nat) : Int) * M := by
  -- Prove by strong induction on L.length!
  have hgen : ∀ (k : Nat) (L : List α), L.length = k → (∀ x ∈ L, f x ≤ M) →
      listSumInt (L.map f) ≤
        listSumInt (L.eraseDups.map f) + ((L.length - L.eraseDups.length : Nat) : Int) * M := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro L hlen hM
      cases L with
      | nil => simp [listSumInt, List.eraseDups_nil]
      | cons a as =>
        rw [List.eraseDups_cons]
        simp only [List.map_cons, listSumInt, List.length_cons]
        let as_ne := as.filter (fun b => !(b == a))
        let as_eq := as.filter (fun b => b == a)
        have hsplit_sum : listSumInt (as.map f) = listSumInt (as_ne.map f) + listSumInt (as_eq.map f) := by
          dsimp [as_ne, as_eq]
          clear ih hlen hM
          induction as with
          | nil => simp [listSumInt]
          | cons b bs ihb =>
            cases hba : (b == a) <;> simp [List.filter, hba, listSumInt] <;> omega
        have hsplit_len : as.length = as_ne.length + as_eq.length := by
          dsimp [as_ne, as_eq]
          clear ih hlen hM hsplit_sum
          induction as with
          | nil => simp
          | cons b bs ihb =>
            cases hba : (b == a) <;> simp [List.filter, hba] <;> omega
        have hlt : as_ne.length < k := by
          have h1 := List.length_filter_le (fun b => !(b == a)) as
          simp only [List.length_cons] at hlen; omega
        have hM_ne : ∀ x ∈ as_ne, f x ≤ M := fun x hx =>
          hM x (List.mem_cons_of_mem a (List.mem_filter.mp hx).1)
        have hIH := ih as_ne.length hlt as_ne rfl hM_ne
        have hEq_le : listSumInt (as_eq.map f) ≤ (as_eq.length : Int) * M := by
          have hle := listSumInt_map_le as_eq f (fun _ => M) (fun x hx =>
            hM x (List.mem_cons_of_mem a (List.mem_filter.mp hx).1))
          rwa [listSumInt_map_const] at hle
        have hed_le : as_ne.eraseDups.length ≤ as_ne.length :=
          E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
            (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
        have hdiff_eq : ((as.length + 1 - (as_ne.eraseDups.length + 1) : Nat) : Int) =
            ((as_ne.length - as_ne.eraseDups.length : Nat) : Int) + (as_eq.length : Int) := by
          omega
        change f a + listSumInt (as.map f) ≤
          f a + listSumInt (as_ne.eraseDups.map f) + ((as.length + 1 - (as_ne.eraseDups.length + 1) : Nat) : Int) * M
        rw [hsplit_sum, hdiff_eq, Int.add_mul]
        omega
  exact hgen L.length L rfl hM

theorem nodup_filter_local {α : Type} (p : α → Bool) : ∀ (L : List α), L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: as, hnd => by
    cases hnd with
    | cons hnot htail =>
      have ih := nodup_filter_local p as htail
      cases hpa : p a
      · simp [List.filter, hpa, ih]
      · simp only [List.filter, hpa, List.nodup_cons]
        refine ⟨fun hmem => hnot a (List.mem_filter.mp hmem).1 rfl, ih⟩

/-- Upper bound for any `Nodup` list of distinct positive multiples of `m` under `fejerKer W`. -/
theorem listSumInt_fejer_nodup_mod (W m : Nat) (hm : 1 ≤ m) (L : List Int)
    (hnd : L.Nodup)
    (hpos : ∀ d ∈ L, 1 ≤ d ∧ d % (m : Int) = 0) :
    2 * (m : Int) * listSumInt (L.map (fejerKer W)) ≤ (W : Int) ^ 2 := by
  let K := (W - 1) / m
  let targets : List Int := (List.range K).map (fun j => ((j + 1 : Nat) : Int) * (m : Int))
  have hnd_t : targets.Nodup :=
    E34TwoAxis.nodup_range_map (fun j => ((j + 1 : Nat) : Int) * (m : Int)) K (fun i j _ _ heq => by
      have hm0 : (0 : Int) < (m : Int) := by omega
      have h1 : ((i + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) := Int.eq_of_mul_eq_mul_right (by omega) heq
      omega)
  let L_act := L.filter (fun d => decide (d < (W : Int)))
  have hsum_act : listSumInt (L.map (fejerKer W)) = listSumInt (L_act.map (fejerKer W)) := by
    dsimp [L_act]
    clear hnd hnd_t targets K
    induction L with
    | nil => simp [listSumInt]
    | cons d ds ih =>
      have hd1 : 1 ≤ d := (hpos d (by simp)).1
      have ih' := ih (fun x hx => hpos x (by simp [hx]))
      by_cases hlt : d < (W : Int)
      · simp [List.filter, hlt, listSumInt, ih']
      · have hfz : fejerKer W d = 0 := by unfold fejerKer; split <;> omega
        simp [List.filter, hlt, listSumInt, hfz, ih']
  have hnd_act : L_act.Nodup := nodup_filter_local _ L hnd
  have hsub : ∀ d ∈ L_act, d ∈ targets := by
    intro d hd
    rw [List.mem_filter] at hd
    have hlt : d < (W : Int) := of_decide_eq_true hd.2
    obtain ⟨hd1, hdmod⟩ := hpos d hd.1
    let q := (d / (m : Int)).toNat
    have hq_eq : (q : Int) * (m : Int) = d := by
      have hdvd : (m : Int) ∣ d := Int.dvd_of_emod_eq_zero hdmod
      have hdiv : d / (m : Int) * (m : Int) = d := Int.ediv_mul_cancel hdvd
      have hqnn : 0 ≤ d / (m : Int) := Int.ediv_nonneg (by omega) (by omega)
      have hqcast : (q : Int) = d / (m : Int) := by dsimp [q]; omega
      rw [hqcast]; exact hdiv
    have hq_pos : 1 ≤ q := by
      apply Classical.byContradiction; intro h0
      have hq0 : q = 0 := by omega
      rw [hq0] at hq_eq; simp at hq_eq; omega
    have hq_le : q ≤ K := by
      dsimp [K]
      have hqm : q * m ≤ W - 1 := by
        have : ((q * m : Nat) : Int) = d := by rw [Int.natCast_mul]; exact hq_eq
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hqm
    dsimp [targets]
    rw [List.mem_map]
    refine ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
    have hq1 : ((q - 1 : Nat) : Int) + 1 = (q : Int) := by omega
    rw [hq1, hq_eq]
  -- Nonneg sum over a Nodup sublist ≤ sum over Nodup superlist:
  have hnodup_le : ∀ (A B : List Int), A.Nodup → (∀ x ∈ A, x ∈ B) →
      (∀ x ∈ B, 0 ≤ fejerKer W x) →
      listSumInt (A.map (fejerKer W)) ≤ listSumInt (B.map (fejerKer W)) := by
    intro A
    induction A with
    | nil =>
      intro B _ _ _
      simp only [List.map_nil, listSumInt]
      have hpos_list : ∀ L' : List Int, 0 ≤ listSumInt (L'.map (fejerKer W)) := by
        intro L'
        induction L' with
        | nil => simp [listSumInt]
        | cons b bs ihb =>
          simp only [List.map_cons, listSumInt]
          have hb0 : 0 ≤ fejerKer W b := by unfold fejerKer; split <;> omega
          omega
      exact hpos_list B
    | cons a as iha =>
      intro B hndA hsubA hnnB
      cases hndA with
      | cons hnot htail =>
        have haB : a ∈ B := hsubA a (by simp)
        obtain ⟨P, Q, rfl⟩ := List.append_of_mem haB
        have hsub' : ∀ x ∈ as, x ∈ P ++ Q := fun x hx => by
          have hxB := hsubA x (by simp [hx])
          simp only [List.mem_append, List.mem_cons] at hxB ⊢
          rcases hxB with h | rfl | h
          · exact Or.inl h
          · exact absurd rfl (hnot x hx)
          · exact Or.inr h
        have hrec := iha (P ++ Q) htail hsub' (fun x hx => hnnB x (by
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inr h)))
        simp only [List.map_cons, List.map_append, listSumInt, listSumInt_append] at hrec ⊢
        omega
  have hle_t := hnodup_le L_act targets hnd_act hsub (fun x _ => by unfold fejerKer; split <;> omega)
  rw [hsum_act]
  have heval : ∀ (k : Nat), k * m ≤ W →
      2 * listSumInt (((List.range k).map (fun j => ((j + 1 : Nat) : Int) * (m : Int))).map (fejerKer W)) =
      2 * (k : Int) * (W : Int) - (m : Int) * (k : Int) * ((k : Int) + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [listSumInt]
    | succ k ihk =>
      intro hkm
      rw [List.range_succ, List.map_append, List.map_append, listSumInt_append]
      simp only [List.map_cons, List.map_nil, listSumInt]
      have ih' := ihk (by
        have : (k + 1) * m = k * m + m := Nat.succ_mul k m
        omega)
      have hfk : fejerKer W (((k + 1 : Nat) : Int) * (m : Int)) = (W : Int) - ((k + 1 : Nat) : Int) * (m : Int) := by
        unfold fejerKer
        have hna : ((((k + 1 : Nat) : Int) * (m : Int)).natAbs : Int) = ((k + 1 : Nat) : Int) * (m : Int) := by
          have : 0 ≤ ((k + 1 : Nat) : Int) * (m : Int) := Int.mul_nonneg (by omega) (by omega)
          omega
        have hkm_cast : ((k + 1 : Nat) : Int) * (m : Int) = (((k + 1) * m : Nat) : Int) := by
          rw [Int.natCast_mul]
        by_cases hlt : (((k + 1 : Nat) : Int) * (m : Int)).natAbs < W
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]; omega
      rw [hfk]
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk1] at hfk ⊢
      grind
  have hKm : K * m ≤ W := by
    dsimp [K]
    have h1 : (W - 1) / m * m ≤ W - 1 := Nat.div_mul_le_self (W - 1) m
    omega
  have hsum_t := heval K hKm
  have hsq_nn := sq_nonneg ((W : Int) - (K : Int) * (m : Int))
  have hm2K_nn : 0 ≤ (m : Int) ^ 2 * (K : Int) := Int.mul_nonneg (sq_nonneg _) (Int.natCast_nonneg K)
  have h1 : 2 * (m : Int) * listSumInt (L_act.map (fejerKer W)) ≤
      (m : Int) * (2 * listSumInt (targets.map (fejerKer W))) := by
    have := Int.mul_le_mul_of_nonneg_left hle_t (by omega : (0 : Int) ≤ 2 * (m : Int))
    grind
  rw [hsum_t] at h1
  have hid : (m : Int) * (2 * (K : Int) * (W : Int) - (m : Int) * (K : Int) * ((K : Int) + 1)) =
      (W : Int) ^ 2 - ((W : Int) - (K : Int) * (m : Int)) ^ 2 - (m : Int) ^ 2 * (K : Int) := by grind
  rw [hid] at h1
  omega

/-- Connection between double triangle sum and `listSumInt ((allDiffsMod m n S).map (fejerKer W))`. -/
theorem tri_fejer_mod_eq_listSumInt (n W m : Nat) (S : Nat → Int) :
    sumI n (fun i => sumI (n - i) (fun d =>
      if (S (i + d + 1) - S i) % (m : Int) = 0 then fejerKer W (S (i + d + 1) - S i) else 0)) =
    listSumInt ((allDiffsMod m n S).map (fejerKer W)) := by
  have hfilter_sum : ∀ (L : List Int),
      listSumInt ((L.filter (fun d => d % (m : Int) == 0)).map (fejerKer W)) =
      listSumInt (L.map (fun d => if d % (m : Int) = 0 then fejerKer W d else 0)) := by
    intro L
    induction L with
    | nil => simp [listSumInt]
    | cons x xs ih =>
      by_cases hx : x % (m : Int) = 0
      · simp [List.filter, hx, listSumInt, ih]
      · have hb : (x % (m : Int) == 0) = false := by
          cases h : (x % (m : Int) == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hx
        simp [List.filter, hb, hx, listSumInt, ih]
  unfold allDiffsMod
  rw [hfilter_sum]
  unfold allDiffs
  have hrange : ∀ (k : Nat) (g : Nat → Int),
      sumI k g = listSumInt ((List.range k).map g) := by
    intro k g
    induction k with
    | zero => simp [sumI, listSumInt]
    | succ k ih =>
      rw [sumI_succ, List.range_succ, List.map_append, listSumInt_append, ih]
      simp [listSumInt]
  have hflat : ∀ (L : List Nat) (h : Nat → List Int),
      listSumInt ((L.flatMap h).map (fun d => if d % (m : Int) = 0 then fejerKer W d else 0)) =
      listSumInt (L.map (fun i => listSumInt ((h i).map (fun d => if d % (m : Int) = 0 then fejerKer W d else 0)))) := by
    intro L h
    induction L with
    | nil => simp [listSumInt]
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, listSumInt_append, List.map_cons, listSumInt, ih]
  rw [hflat, ← hrange]
  apply sumI_congr; intro i _
  rw [List.map_map, ← hrange]
  rfl

/-- **Theorem 1A (`fejer_mod_upper`):**
    Exact modular Fejér-bin collision ceiling for EVERY strictly increasing `S` on `0 .. n`
    with `0 ≤ S k ≤ N`, EVERY window width `W ≥ 1`, and EVERY modulus `m ≥ 1`:
      `m · ∑_{r < m} binSqSumMod(r) ≤ m(n + 1) W + W² + 2 m W · collMod m n S`. -/
theorem fejer_mod_upper (n N W m : Nat) (hW : 1 ≤ W) (hm : 1 ≤ m) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    (m : Int) * sumI m (fun r => binSqSumMod n N W S m r) ≤
      (m : Int) * ((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 +
      2 * (m : Int) * (W : Int) * (collMod m n S : Int) := by
  rw [sum_binSqSumMod_eq_pair_fejer n N W m hm S hS]
  have hsym : ∀ i j, i ≤ n → j ≤ n →
      (if (S j - S i) % (m : Int) = 0 then fejerKer W (S j - S i) else 0) =
      (if (S i - S j) % (m : Int) = 0 then fejerKer W (S i - S j) else 0) := by
    intro i j _ _
    have hneg : (S j - S i) % (m : Int) = 0 ↔ (S i - S j) % (m : Int) = 0 := by
      constructor
      · intro h
        have h1 : S j - S i = -(S i - S j) := by omega
        have hd : (m : Int) ∣ (S j - S i) := Int.dvd_of_emod_eq_zero h
        exact Int.emod_eq_zero_of_dvd (by rw [h1] at hd; exact Int.dvd_neg.mp hd)
      · intro h
        have h1 : S i - S j = -(S j - S i) := by omega
        have hd : (m : Int) ∣ (S i - S j) := Int.dvd_of_emod_eq_zero h
        exact Int.emod_eq_zero_of_dvd (by rw [h1] at hd; exact Int.dvd_neg.mp hd)
    have hfk : fejerKer W (S j - S i) = fejerKer W (S i - S j) := by
      unfold fejerKer
      have : (S j - S i).natAbs = (S i - S j).natAbs := by omega
      rw [this]
    by_cases h : (S j - S i) % (m : Int) = 0
    · have h' := hneg.mp h; simp [h, h', hfk]
    · have h' : ¬ ((S i - S j) % (m : Int) = 0) := fun h2 => h (hneg.mpr h2)
      simp [h, h']
  rw [sumI_symm_diag_tri n _ hsym]
  have hdiag : sumI (n + 1) (fun i =>
      if (S i - S i) % (m : Int) = 0 then fejerKer W (S i - S i) else 0) =
      ((n + 1 : Nat) : Int) * (W : Int) := by
    have hpt : ∀ i, i < n + 1 →
        (if (S i - S i) % (m : Int) = 0 then fejerKer W (S i - S i) else 0) = (W : Int) := by
      intro i _
      have hz : S i - S i = 0 := by omega
      rw [hz]; simp only [Int.zero_emod, ↓reduceIte]; unfold fejerKer; simp; omega
    rw [sumI_congr (n + 1) _ _ hpt, sumI_const]
  rw [hdiag, tri_fejer_mod_eq_listSumInt n W m S]
  have hsplit := listSumInt_le_eraseDups_plus_excess (allDiffsMod m n S) (fejerKer W) (W : Int)
    (fun d _ => by unfold fejerKer; split <;> omega)
  have hpos_ed : ∀ d ∈ (allDiffsMod m n S).eraseDups, 1 ≤ d ∧ d % (m : Int) = 0 := by
    intro d hd
    rw [E34TwoAxis.mem_eraseDups_iff] at hd
    unfold allDiffsMod at hd
    rw [List.mem_filter] at hd
    refine ⟨?_, beq_iff_eq.mp hd.2⟩
    unfold allDiffs at hd
    rw [List.mem_flatMap] at hd
    obtain ⟨i, hi, hd2⟩ := hd.1
    rw [List.mem_map] at hd2
    obtain ⟨t, ht, rfl⟩ := hd2
    have hi' := List.mem_range.mp hi
    have ht' := List.mem_range.mp ht
    have hlt := hmono i (i + t + 1) (by omega) (by omega)
    omega
  have hnodup := listSumInt_fejer_nodup_mod W m hm (allDiffsMod m n S).eraseDups
    (E34TwoAxis.eraseDups_nodup _) hpos_ed
  have hmul := Int.mul_le_mul_of_nonneg_left hsplit (by omega : (0 : Int) ≤ 2 * (m : Int))
  unfold collMod
  grind

/-- **Corollary 1B (`fejer_binSqSum_upper_mod`):**
    Combining `binSqSum_le_mul_sum_mod` with `fejer_mod_upper` bounds the full `binSqSum` using
    **ONLY** collisions divisible by `m` (`collMod m n S`), for EVERY `m ≥ 1`! -/
theorem fejer_binSqSum_upper_mod (n N W m : Nat) (hW : 1 ≤ W) (hm : 1 ≤ m) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    binSqSum n N W S ≤
      (m : Int) * ((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 +
      2 * (m : Int) * (W : Int) * (collMod m n S : Int) :=
  Int.le_trans (binSqSum_le_mul_sum_mod n N W m hm S) (fejer_mod_upper n N W m hW hm S hS hmono)

/-- **Theorem 1C (`fejer_multiscale_L2_variance`):**
    Exact integer multi-scale `L²` flatness ceiling at EVERY window width `W ≥ 1` and EVERY modulus
    `m ≥ 1`, whenever `N = n² + 2n` (so `(n + 1)² = N + 1`):
      `∑_{w < N + W} (B c_w - (n+1) W)² ≤ B · [W²(W - 1) + m B W (n + 1 + 2 collMod m n S)]`. -/
theorem fejer_multiscale_L2_variance (n W m : Nat) (hW : 1 ≤ W) (hm : 1 ≤ m) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ ((n * n + 2 * n : Nat) : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let N : Nat := n * n + 2 * n
    let B : Int := ((N + W : Nat) : Int)
    let M : Int := ((n + 1 : Nat) : Int) * (W : Int)
    sumI (N + W) (fun w => (B * binCount n S W w - M) ^ 2) ≤
      B * ((W : Int) ^ 2 * ((W : Int) - 1) +
        (m : Int) * B * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by
  intro N B M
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
  have hup := fejer_binSqSum_upper_mod n N W m hW hm S hS hmono
  have hBnn : 0 ≤ B := Int.natCast_nonneg (N + W)
  have hBdef : B = (N : Int) + (W : Int) := by dsimp [B]
  have hM2 : M ^ 2 = ((N : Int) + 1) * (W : Int) ^ 2 := by
    dsimp [M, N]; push_cast; grind
  have hinner : B * binSqSum n N W S - M ^ 2 ≤
      (W : Int) ^ 2 * ((W : Int) - 1) +
        (m : Int) * B * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hup hBnn
    rw [hM2]; grind
  exact Int.mul_le_mul_of_nonneg_left hinner hBnn

/-! ## Section 3: Exact 2-Block Cauchy–Schwarz & Sharp `ε⁴` Flat-Shape Stability (`METH-32`) -/

/-- **2-Block Integer Cauchy–Schwarz (`two_block_cs_int`):**
    For ANY `1 ≤ A < B` and ANY sequence `c : Nat → Int`, with `M = ∑_{w < B} c_w` and
    `M₁ = ∑_{w < A} c_w`:
      `4 (B M₁ - A M)² ≤ B² · (B · ∑_{w < B} c_w² - M²)`. -/
theorem two_block_cs_int (B A : Nat) (hA : 1 ≤ A) (hAB : A < B) (c : Nat → Int) :
    let M : Int := sumI B c
    let M1 : Int := sumI A c
    let S2 : Int := sumI B (fun w => (c w) ^ 2)
    4 * ((B : Int) * M1 - (A : Int) * M) ^ 2 ≤ (B : Int) ^ 2 * ((B : Int) * S2 - M ^ 2) := by
  intro M M1 S2
  let M2 : Int := sumI (B - A) (fun u => c (A + u))
  let S2_1 : Int := sumI A (fun w => (c w) ^ 2)
  let S2_2 : Int := sumI (B - A) (fun u => (c (A + u)) ^ 2)
  have hsplit : B = A + (B - A) := by omega
  have hM : M = M1 + M2 := sumI_split_eq hsplit c
  have hS2 : S2 = S2_1 + S2_2 := sumI_split_eq hsplit (fun w => (c w) ^ 2)
  have hCS1 : M1 ^ 2 ≤ (A : Int) * S2_1 := by
    have h := cauchy_schwarz_int A (fun _ => (1 : Int)) c
    have h1 : sumI A (fun w => (1 : Int) * c w) = M1 := sumI_congr A _ _ (fun w _ => Int.one_mul _)
    have h2 : sumI A (fun _ => ((1 : Int) ^ 2)) = (A : Int) := by rw [sumI_const]; omega
    rw [h1, h2] at h; exact h
  have hCS2 : M2 ^ 2 ≤ ((B - A : Nat) : Int) * S2_2 := by
    have h := cauchy_schwarz_int (B - A) (fun _ => (1 : Int)) (fun u => c (A + u))
    have h1 : sumI (B - A) (fun u => (1 : Int) * c (A + u)) = M2 :=
      sumI_congr (B - A) _ _ (fun u _ => Int.one_mul _)
    have h2 : sumI (B - A) (fun _ => ((1 : Int) ^ 2)) = ((B - A : Nat) : Int) := by
      rw [sumI_const]; omega
    rw [h1, h2] at h; exact h
  have hBA : ((B - A : Nat) : Int) = (B : Int) - (A : Int) := by omega
  rw [hBA] at hCS2
  have hcomb : ((B : Int) - (A : Int)) * M1 ^ 2 + (A : Int) * M2 ^ 2 ≤
      (A : Int) * ((B : Int) - (A : Int)) * S2 := by
    have hm1 := Int.mul_le_mul_of_nonneg_left hCS1 (by omega : 0 ≤ (B : Int) - (A : Int))
    have hm2 := Int.mul_le_mul_of_nonneg_left hCS2 (by omega : 0 ≤ (A : Int))
    rw [hS2]; grind
  have hid : (B : Int) * (((B : Int) - (A : Int)) * M1 ^ 2 + (A : Int) * M2 ^ 2) =
      (A : Int) * ((B : Int) - (A : Int)) * M ^ 2 + ((B : Int) * M1 - (A : Int) * M) ^ 2 := by
    rw [hM]; grind
  have hBcomb := Int.mul_le_mul_of_nonneg_left hcomb (by omega : 0 ≤ (B : Int))
  rw [hid] at hBcomb
  have hVarNN : 0 ≤ (B : Int) * S2 - M ^ 2 := by
    have hcs := cauchy_schwarz_int B (fun _ => (1 : Int)) c
    have h1 : sumI B (fun w => (1 : Int) * c w) = M := sumI_congr B _ _ (fun w _ => Int.one_mul _)
    have h2 : sumI B (fun _ => ((1 : Int) ^ 2)) = (B : Int) := by rw [sumI_const]; omega
    rw [h1, h2] at hcs
    change M ^ 2 ≤ (B : Int) * S2 at hcs
    omega
  have h4AB : 4 * ((A : Int) * ((B : Int) - (A : Int))) ≤ (B : Int) ^ 2 := by
    have hsq := sq_nonneg ((B : Int) - 2 * (A : Int))
    grind
  have h4 := Int.mul_le_mul_of_nonneg_left (by grind : ((B : Int) * M1 - (A : Int) * M) ^ 2 ≤
      (A : Int) * ((B : Int) - (A : Int)) * ((B : Int) * S2 - M ^ 2)) (by omega : (0 : Int) ≤ 4)
  have hstep := Int.mul_le_mul_of_nonneg_right h4AB hVarNN
  grind

/-- Prefix mass of `binCount` below `S(k) + W` is at least `(k + 1) * W`. -/
theorem binCount_prefix_ge_low (n N W k : Nat) (hk : k < n) (S : Nat → Int)
    (hS : ∀ j, j ≤ n → 0 ≤ S j ∧ S j ≤ (N : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let A : Nat := (S k).toNat + W
    ((k + 1 : Nat) : Int) * (W : Int) ≤ sumI A (binCount n S W) := by
  intro A
  unfold binCount
  rw [sumI_swap]
  have hsplit : n + 1 = (k + 1) + (n - k) := by omega
  rw [sumI_split_eq hsplit]
  have htail_nn : 0 ≤ sumI (n - k) (fun t =>
      sumI A (fun w => if S (k + 1 + t) ≤ (w : Int) ∧ (w : Int) < S (k + 1 + t) + (W : Int) then (1 : Int) else 0)) :=
    sumI_nonneg _ _ (fun _ _ => sumI_nonneg _ _ (fun _ _ => by split <;> omega))
  have hhead : sumI (k + 1) (fun j =>
      sumI A (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0)) =
      ((k + 1 : Nat) : Int) * (W : Int) := by
    have hpt : ∀ j, j < k + 1 →
        sumI A (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0) = (W : Int) := by
      intro j hj
      have hSj := hS j (by omega)
      have hSk := hS k (by omega)
      have hle : S j ≤ S k := by
        by_cases hjk : j = k
        · subst hjk; exact Int.le_refl _
        · exact Int.le_of_lt (hmono j k (by omega) (by omega))
      let a := (S j).toNat
      have ha_cast : (a : Int) = S j := by dsimp [a]; omega
      have ha_le : a + W ≤ A := by dsimp [a, A]; omega
      have hsp : A = a + (W + (A - (a + W))) := by omega
      rw [sumI_split_eq hsp, sumI_split]
      have h1 : sumI a (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0) = 0 := by
        rw [sumI_congr a _ (fun _ => 0) (fun w hw => by
          have : ¬ (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) := by omega
          simp [this]), sumI_const]; simp
      have h2 : sumI W (fun u =>
          if S j ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S j + (W : Int) then (1 : Int) else 0) = (W : Int) := by
        rw [sumI_congr W _ (fun _ => (1 : Int)) (fun u hu => by split <;> omega), sumI_const]; omega
      have h3 : sumI (A - (a + W)) (fun v =>
          if S j ≤ ((a + (W + v) : Nat) : Int) ∧ ((a + (W + v) : Nat) : Int) < S j + (W : Int) then (1 : Int) else 0) = 0 := by
        rw [sumI_congr (A - (a + W)) _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
      rw [h1, h2, h3]; omega
    rw [sumI_congr (k + 1) _ (fun _ => (W : Int)) hpt, sumI_const]
  omega

/-- Prefix mass of `binCount` below `S(k)` is at most `k * W` (since all `j ≥ k` land at `≥ S(k)`). -/
theorem binCount_prefix_le_high (n N W k : Nat) (hk : k ≤ n) (S : Nat → Int)
    (hS : ∀ j, j ≤ n → 0 ≤ S j ∧ S j ≤ (N : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let A : Nat := (S k).toNat
    sumI A (binCount n S W) ≤ (k : Int) * (W : Int) := by
  intro A
  unfold binCount
  rw [sumI_swap]
  have hsplit : n + 1 = k + (n + 1 - k) := by omega
  rw [sumI_split_eq hsplit]
  have htail_zero : sumI (n + 1 - k) (fun t =>
      sumI A (fun w => if S (k + t) ≤ (w : Int) ∧ (w : Int) < S (k + t) + (W : Int) then (1 : Int) else 0)) = 0 := by
    rw [sumI_congr (n + 1 - k) _ (fun _ => 0) (fun t ht => by
      have hSk := hS k (by omega)
      have hge : S k ≤ S (k + t) := by
        by_cases ht0 : t = 0
        · subst ht0; simp
        · exact Int.le_of_lt (hmono k (k + t) (by omega) (by omega))
      rw [sumI_congr A _ (fun _ => 0) (fun w hw => by
        have : ¬ (S (k + t) ≤ (w : Int) ∧ (w : Int) < S (k + t) + (W : Int)) := by dsimp [A] at hw; omega
        simp [this]), sumI_const]; simp), sumI_const]; simp
  have hhead_le : sumI k (fun j =>
      sumI A (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0)) ≤
      (k : Int) * (W : Int) := by
    have hpt : ∀ j, j < k →
        sumI A (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0) ≤ (W : Int) := by
      intro j hj
      have hSj := hS j (by omega)
      have hSk := hS k (by omega)
      have hA_le : A ≤ N + W := by dsimp [A]; omega
      have hsp : N + W = A + (N + W - A) := by omega
      have hfull : sumI (N + W) (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0) = (W : Int) := by
        let a := (S j).toNat
        have ha_cast : (a : Int) = S j := by dsimp [a]; omega
        have ha_le : a ≤ N := by dsimp [a]; omega
        have hsp2 : N + W = a + (W + (N - a)) := by omega
        rw [sumI_split_eq hsp2, sumI_split]
        have h1 : sumI a (fun w => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0) = 0 := by
          rw [sumI_congr a _ (fun _ => 0) (fun w hw => by
            have : ¬ (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) := by omega
            simp [this]), sumI_const]; simp
        have h2 : sumI W (fun u =>
            if S j ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S j + (W : Int) then (1 : Int) else 0) = (W : Int) := by
          rw [sumI_congr W _ (fun _ => (1 : Int)) (fun u hu => by split <;> omega), sumI_const]; omega
        have h3 : sumI (N - a) (fun v =>
            if S j ≤ ((a + (W + v) : Nat) : Int) ∧ ((a + (W + v) : Nat) : Int) < S j + (W : Int) then (1 : Int) else 0) = 0 := by
          rw [sumI_congr (N - a) _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
        rw [h1, h2, h3]; omega
      rw [sumI_split_eq hsp] at hfull
      have hrem_nn : 0 ≤ sumI (N + W - A) (fun v =>
          if S j ≤ ((A + v : Nat) : Int) ∧ ((A + v : Nat) : Int) < S j + (W : Int) then (1 : Int) else 0) :=
        sumI_nonneg _ _ (fun _ _ => by split <;> omega)
      omega
    have hle := sumI_le k _ (fun _ => (W : Int)) hpt
    rwa [sumI_const] at hle
  omega

/-- **Theorem 2A (`strict_mono_mod_flat_stability`, Master Quantitative Flat-Shape Dichotomy):**
    For EVERY `n : Nat`, EVERY modulus `m ≥ 1`, EVERY rational tolerance `ε = p / q ∈ (0, 1/4]`
    (`0 < p`, `4 * p ≤ q`), and EVERY strictly increasing `S : Nat → Int` with `S 0 = 0` and
    `S n = n² + 2n`:
    if there exists `k ≤ n` with `q · |S(k) - k(n + 2)| ≥ p · (n² + 2n)`, then
    **collisions among differences divisible by `m` ALONE** satisfy:
      `p⁴ · n² ≤ 5 m q⁴ · collMod m n S + 4 m q⁴ · n`. -/
theorem strict_mono_mod_flat_stability (n m p q : Nat) (hm : 1 ≤ m) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (S : Nat → Int) (hS0 : S 0 = 0) (hSn : S n = ((n * n + 2 * n : Nat) : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j)
    (hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
      (q : Int) * (((S k - (k : Int) * ((n + 2 : Nat) : Int)).natAbs : Nat) : Int)) :
    p ^ 4 * (n * n) ≤ 5 * m * q ^ 4 * collMod m n S + 4 * m * q ^ 4 * n := by
  -- Small n ≤ 7: since 4 p ≤ q, p⁴ n² ≤ (q⁴ / 256) * 7 n ≤ 4 m q⁴ n automatically!
  by_cases hn8 : n < 8
  · cases n with
    | zero => simp
    | succ n' =>
      have h4p4 : 256 * p ^ 4 ≤ q ^ 4 := by
        have h1 : (4 * p) ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hpq 4
        have h2 : (4 * p) ^ 4 = 256 * p ^ 4 := by grind
        omega
      have hnle : n' + 1 ≤ 7 := by omega
      have h1 : p ^ 4 * ((n' + 1) * (n' + 1)) ≤ 7 * p ^ 4 * (n' + 1) := by
        have := Nat.mul_le_mul_left (p ^ 4) (Nat.mul_le_mul_right (n' + 1) hnle)
        grind
      have h2 : 7 * p ^ 4 ≤ 4 * m * q ^ 4 := by
        have hm1 : q ^ 4 ≤ m * q ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
        have hm4 : 4 * m * q ^ 4 = 4 * (m * q ^ 4) := by grind
        omega
      have h3 := Nat.mul_le_mul_right (n' + 1) h2
      omega
  · -- Now n ≥ 8!
    let N : Nat := n * n + 2 * n
    have hS_bounds : ∀ j, j ≤ n → 0 ≤ S j ∧ S j ≤ (N : Int) := fun j hj => by
      constructor
      · by_cases hj0 : j = 0
        · subst hj0; omega
        · have := hmono 0 j (by omega) hj; omega
      · by_cases hjn : j = n
        · subst hjn; dsimp [N]; omega
        · have := hmono j n (by omega) (Nat.le_refl n); dsimp [N]; omega
    let W : Nat := (p * p * N) / (q * q)
    -- If W = 0, then p² N < q², so p⁴ n² ≤ p⁴ N ≤ p² q² ≤ q⁴ ≤ 4 m q⁴ n!
    by_cases hW0 : W = 0
    · have hlt : p * p * N < q * q := by
        dsimp [W] at hW0
        have hq2 : 0 < q * q := Nat.mul_pos (by omega) (by omega)
        exact (Nat.div_eq_zero_iff_lt hq2).mp hW0
      have hnn : n * n ≤ N := by dsimp [N]; omega
      have h1 : p ^ 4 * (n * n) ≤ p ^ 2 * (p * p * N) := by
        have := Nat.mul_le_mul_left (p ^ 2) (Nat.mul_le_mul_left (p * p) hnn)
        have he : p ^ 2 * (p * p) = p ^ 4 := by grind
        grind
      have h2 : p ^ 2 * (p * p * N) ≤ p ^ 2 * (q * q) := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
      have hp2q2 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : p ^ 2 * (q * q) ≤ q ^ 4 := by
        have := Nat.mul_le_mul_right (q * q) hp2q2
        have he : q ^ 2 * (q * q) = q ^ 4 := by grind
        omega
      have h4 : q ^ 4 ≤ 4 * m * q ^ 4 * n := by
        have h4m : 1 ≤ 4 * m * n := by
          have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
          have heq : 4 * m * n = 4 * (m * n) := by grind
          omega
        have := Nat.mul_le_mul_left (q ^ 4) h4m
        grind
      omega
    · -- Main case: n ≥ 8 and W ≥ 1!
      have hW_pos : 1 ≤ W := Nat.pos_of_ne_zero hW0
      have hW_upper : (q : Int) ^ 2 * (W : Int) ≤ (p : Int) ^ 2 * (N : Int) := by
        dsimp [W]
        have h := Nat.div_mul_le_self (p * p * N) (q * q)
        have hc : ((p * p * N / (q * q) * (q * q) : Nat) : Int) ≤ ((p * p * N : Nat) : Int) := by omega
        push_cast at hc; grind
      have hW_lower : (p : Int) ^ 2 * (N : Int) - (q : Int) ^ 2 ≤ (q : Int) ^ 2 * (W : Int) := by
        dsimp [W]
        have hq2 : 0 < q * q := Nat.mul_pos (by omega) (by omega)
        have hmod := Nat.div_add_mod (p * p * N) (q * q)
        have hlt := Nat.mod_lt (p * p * N) hq2
        have hc : ((p * p * N : Nat) : Int) < ((q * q * (p * p * N / (q * q)) + q * q : Nat) : Int) := by omega
        push_cast at hc; grind
      -- Note 16 * W ≤ N (since 16 p² ≤ q²):
      have h16W_le : 16 * (W : Int) ≤ (N : Int) := by
        have h16p2 : 16 * (p : Int) ^ 2 ≤ (q : Int) ^ 2 := by
          have := sq_le_sq_of_nonneg (a := 4 * (p : Int)) (b := (q : Int)) (by omega) (by omega); grind
        have h1 : (q : Int) ^ 2 * (16 * (W : Int)) ≤ (q : Int) ^ 2 * (N : Int) := by
          have := Int.mul_le_mul_of_nonneg_right h16p2 (Int.natCast_nonneg N)
          grind
        have hq2_pos : 0 < (q : Int) ^ 2 := by
          have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (q : Int)) (by omega) (by omega); omega
        exact Int.le_of_mul_le_mul_left h1 hq2_pos
      -- And 4 * q * W ≤ p * N (since 4 p ≤ q ⇒ 4 q W ≤ 4 p² N / q ≤ p N):
      have h4qW_le : 4 * (q : Int) * (W : Int) ≤ (p : Int) * (N : Int) := by
        have h1 : (q : Int) * (4 * (q : Int) * (W : Int)) ≤ (q : Int) * ((p : Int) * (N : Int)) := by
          have h2 : 4 * (p : Int) ^ 2 * (N : Int) ≤ (q : Int) * (p : Int) * (N : Int) := by
            have := Int.mul_le_mul_of_nonneg_right (by omega : 4 * (p : Int) ≤ (q : Int))
              (Int.mul_nonneg (by omega : 0 ≤ (p : Int)) (Int.natCast_nonneg N))
            grind
          grind
        exact Int.le_of_mul_le_mul_left h1 (by omega : 0 < (q : Int))
      have hqW_nn : 0 ≤ (q : Int) * (W : Int) := Int.mul_nonneg (by omega) (by omega)
      have h4qW_eq : 4 * (q : Int) * (W : Int) = 4 * ((q : Int) * (W : Int)) := by grind
      have hqW_le_pN : (q : Int) * (W : Int) ≤ (p : Int) * (N : Int) := by omega
      -- Extract the deviating index k ≤ n and build cut point 1 ≤ A < N + W with large |B M1 - A M|!
      obtain ⟨k, hk_le, hdevk⟩ := hdev
      let B : Nat := N + W
      let M : Int := sumI B (binCount n S W)
      have hM_eq : M = ((n + 1 : Nat) : Int) * (W : Int) := by
        have h := sumI_binCount_weight n N W S hS_bounds (fun _ => (1 : Int))
        have hL : sumI (N + W) (fun w => binCount n S W w * 1) = sumI (N + W) (binCount n S W) :=
          sumI_congr (N + W) _ _ (fun w _ => Int.mul_one _)
        rw [hL] at h; dsimp [M, B]; rw [h]
        rw [sumI_congr (n + 1) _ (fun _ => (W : Int)) (fun _ _ => by rw [sumI_const]; omega), sumI_const]
        push_cast; rfl
      have hCut : ∃ A, 1 ≤ A ∧ A < B ∧
          (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ≤
          (q : Int) * (((B : Int) * sumI A (binCount n S W) - (A : Int) * M).natAbs : Int) := by
        have hNpos : 0 < (N : Int) := Int.natCast_pos.mpr (by dsimp [N]; omega)
        have hpNpos : 0 < (p : Int) * (N : Int) := Int.mul_pos (by omega) hNpos
        have hSk := hS_bounds k hk_le
        have hdevk' : (p : Int) * (N : Int) ≤
            (q : Int) * (((S k - (k : Int) * ((n + 2 : Nat) : Int)).natAbs : Nat) : Int) := hdevk
        have hdrift_ne : S k - (k : Int) * ((n + 2 : Nat) : Int) ≠ 0 := by
          intro hz; rw [hz] at hdevk'; simp at hdevk'; omega
        by_cases hneg : S k < (k : Int) * ((n + 2 : Nat) : Int)
        · -- Case 1: S(k) is LOW! Must have k < n (since S(n) = N = n(n+2)).
          have hkn : k < n := by
            apply Classical.byContradiction; intro hge
            have hkeq : k = n := by omega
            rw [hkeq, hSn] at hneg
            have : ((n * n + 2 * n : Nat) : Int) = (n : Int) * ((n + 2 : Nat) : Int) := by push_cast; grind
            omega
          let A : Nat := (S k).toNat + W
          have hA1 : 1 ≤ A := by dsimp [A]; omega
          have hAB : A < B := by
            have hlt := hmono k n hkn (Nat.le_refl n)
            dsimp [A, B, N]; omega
          have hM1_ge := binCount_prefix_ge_low n N W k hkn S hS_bounds hmono
          have hdev_low : (p : Int) * (N : Int) ≤ (q : Int) * ((k : Int) * ((n + 2 : Nat) : Int) - S k) := by
            have hna : (((S k - (k : Int) * ((n + 2 : Nat) : Int)).natAbs : Nat) : Int) =
                (k : Int) * ((n + 2 : Nat) : Int) - S k := by omega
            rw [hna] at hdevk'; exact hdevk'
          have hA_cast : (A : Int) = S k + (W : Int) := by dsimp [A]; omega
          have hBM1_ge : (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ≤
              (q : Int) * ((B : Int) * sumI A (binCount n S W) - (A : Int) * M) := by
            have hB_ge : (B : Int) * (((k + 1 : Nat) : Int) * (W : Int)) ≤ (B : Int) * sumI A (binCount n S W) :=
              Int.mul_le_mul_of_nonneg_left hM1_ge (Int.natCast_nonneg B)
            have hexp : (B : Int) * (((k + 1 : Nat) : Int) * (W : Int)) - (A : Int) * M =
                (W : Int) * ((n : Int) * ((k : Int) * ((n + 2 : Nat) : Int) - S k) +
                  ((N : Int) - S k) - ((n : Int) - (k : Int)) * (W : Int)) := by
              rw [hM_eq, hA_cast]
              have hB_eq : (B : Int) = (N : Int) + (W : Int) := by dsimp [B]
              have hN_eq : (N : Int) = (n : Int) * ((n + 2 : Nat) : Int) := by dsimp [N]; push_cast; grind
              rw [hB_eq, hN_eq]; push_cast; grind
            have hq_exp := Int.mul_le_mul_of_nonneg_left (by omega :
                (B : Int) * (((k + 1 : Nat) : Int) * (W : Int)) - (A : Int) * M ≤
                (B : Int) * sumI A (binCount n S W) - (A : Int) * M) (by omega : 0 ≤ (q : Int))
            rw [hexp] at hq_exp
            have hterm1 : (n : Int) * ((p : Int) * (N : Int)) ≤
                (n : Int) * ((q : Int) * ((k : Int) * ((n + 2 : Nat) : Int) - S k)) :=
              Int.mul_le_mul_of_nonneg_left hdev_low (by omega)
            have hterm2 : 0 ≤ (q : Int) * ((N : Int) - S k) := Int.mul_nonneg (by omega) (by omega)
            have hterm3 : ((n : Int) - (k : Int)) * ((q : Int) * (W : Int)) ≤ (n : Int) * ((q : Int) * (W : Int)) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) (by omega))
            have hinner : (n : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ≤
                (q : Int) * ((n : Int) * ((k : Int) * ((n + 2 : Nat) : Int) - S k) +
                  ((N : Int) - S k) - ((n : Int) - (k : Int)) * (W : Int)) := by grind
            have hWmul := Int.mul_le_mul_of_nonneg_left hinner (by omega : 0 ≤ (W : Int))
            grind
          refine ⟨A, hA1, hAB, ?_⟩
          have hnn : 0 ≤ (B : Int) * sumI A (binCount n S W) - (A : Int) * M := by
            have hpos_lhs : 0 ≤ (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) :=
              Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
            have : 0 ≤ (q : Int) * ((B : Int) * sumI A (binCount n S W) - (A : Int) * M) := by omega
            have hq0 : (0 : Int) < (q : Int) := by omega
            apply Classical.byContradiction; intro hlt'
            have := Int.mul_neg_of_pos_of_neg hq0 (by omega : (B : Int) * sumI A (binCount n S W) - (A : Int) * M < 0)
            omega
          have habs : (((B : Int) * sumI A (binCount n S W) - (A : Int) * M).natAbs : Int) =
              (B : Int) * sumI A (binCount n S W) - (A : Int) * M := by omega
          rw [habs]; exact hBM1_ge
        · -- Case 2: S(k) is HIGH! Must have k ≥ 1 (since S(0) = 0).
          have hk_pos : 1 ≤ k := by
            apply Classical.byContradiction; intro h0
            have hk0 : k = 0 := by omega
            subst hk0; rw [hS0] at hdrift_ne; simp at hdrift_ne
          let A : Nat := (S k).toNat
          have hA1 : 1 ≤ A := by
            have hlt := hmono 0 k (by omega) hk_le
            dsimp [A]; omega
          have hAB : A < B := by dsimp [A, B]; omega
          have hM1_le := binCount_prefix_le_high n N W k hk_le S hS_bounds hmono
          have hdev_hi : (p : Int) * (N : Int) ≤ (q : Int) * (S k - (k : Int) * ((n + 2 : Nat) : Int)) := by
            have hna : (((S k - (k : Int) * ((n + 2 : Nat) : Int)).natAbs : Nat) : Int) =
                S k - (k : Int) * ((n + 2 : Nat) : Int) := by omega
            rw [hna] at hdevk'; exact hdevk'
          have hA_cast : (A : Int) = S k := by dsimp [A]; omega
          have hAM_ge : (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ≤
              (q : Int) * ((A : Int) * M - (B : Int) * sumI A (binCount n S W)) := by
            have hB_le : (B : Int) * sumI A (binCount n S W) ≤ (B : Int) * ((k : Int) * (W : Int)) :=
              Int.mul_le_mul_of_nonneg_left hM1_le (Int.natCast_nonneg B)
            have hexp : (A : Int) * M - (B : Int) * ((k : Int) * (W : Int)) =
                (W : Int) * ((n : Int) * (S k - (k : Int) * ((n + 2 : Nat) : Int)) +
                  S k - (k : Int) * (W : Int)) := by
              rw [hM_eq, hA_cast]
              have hB_eq : (B : Int) = (N : Int) + (W : Int) := by dsimp [B]
              have hN_eq : (N : Int) = (n : Int) * ((n + 2 : Nat) : Int) := by dsimp [N]; push_cast; grind
              rw [hB_eq, hN_eq]; push_cast; grind
            have hq_exp := Int.mul_le_mul_of_nonneg_left (by omega :
                (A : Int) * M - (B : Int) * ((k : Int) * (W : Int)) ≤
                (A : Int) * M - (B : Int) * sumI A (binCount n S W)) (by omega : 0 ≤ (q : Int))
            rw [hexp] at hq_exp
            have hterm1 : (n : Int) * ((p : Int) * (N : Int)) ≤
                (n : Int) * ((q : Int) * (S k - (k : Int) * ((n + 2 : Nat) : Int))) :=
              Int.mul_le_mul_of_nonneg_left hdev_hi (by omega)
            have hterm2 : 0 ≤ (q : Int) * S k := Int.mul_nonneg (by omega) (by omega)
            have hterm3 : (k : Int) * ((q : Int) * (W : Int)) ≤ (n : Int) * ((q : Int) * (W : Int)) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) (by omega))
            have hinner : (n : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ≤
                (q : Int) * ((n : Int) * (S k - (k : Int) * ((n + 2 : Nat) : Int)) +
                  S k - (k : Int) * (W : Int)) := by grind
            have hWmul := Int.mul_le_mul_of_nonneg_left hinner (by omega : 0 ≤ (W : Int))
            grind
          refine ⟨A, hA1, hAB, ?_⟩
          have hnn : 0 ≤ (A : Int) * M - (B : Int) * sumI A (binCount n S W) := by
            have hpos_lhs : 0 ≤ (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) :=
              Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
            have : 0 ≤ (q : Int) * ((A : Int) * M - (B : Int) * sumI A (binCount n S W)) := by omega
            have hq0 : (0 : Int) < (q : Int) := by omega
            apply Classical.byContradiction; intro hlt'
            have := Int.mul_neg_of_pos_of_neg hq0 (by omega : (A : Int) * M - (B : Int) * sumI A (binCount n S W) < 0)
            omega
          have habs : (((B : Int) * sumI A (binCount n S W) - (A : Int) * M).natAbs : Int) =
              (A : Int) * M - (B : Int) * sumI A (binCount n S W) := by omega
          rw [habs]; exact hAM_ge
      obtain ⟨A, hA1, hAB, hDiscrep⟩ := hCut
      -- Combine 2-block CS + fejer_binSqSum_upper_mod!
      have hCS := two_block_cs_int B A hA1 hAB (binCount n S W)
      have hSqDiscrep :
          4 * (n : Int) ^ 2 * (W : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 ≤
          (q : Int) ^ 2 * (B : Int) ^ 2 * ((B : Int) * binSqSum n N W S - M ^ 2) := by
        have hnn_l : 0 ≤ (n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hsq := sq_le_sq_of_nonneg hnn_l hDiscrep
        have habs_sq : (((B : Int) * sumI A (binCount n S W) - (A : Int) * M).natAbs : Int) ^ 2 =
            ((B : Int) * sumI A (binCount n S W) - (A : Int) * M) ^ 2 := by
          have : ∀ x : Int, ((x.natAbs : Int)) ^ 2 = x ^ 2 := fun x => by
            rcases Int.le_total 0 x with hx | hx
            · have : (x.natAbs : Int) = x := by omega
              rw [this]
            · have : (x.natAbs : Int) = -x := by omega
              rw [this]; grind
          exact this _
        have hmul4 := Int.mul_le_mul_of_nonneg_left hCS (sq_nonneg (q : Int))
        have hmul4' := Int.mul_le_mul_of_nonneg_left hsq (by omega : (0 : Int) ≤ 4)
        have hL_eq : 4 * ((n : Int) * (W : Int) * ((p : Int) * (N : Int) - (q : Int) * (W : Int))) ^ 2 =
            4 * (n : Int) ^ 2 * (W : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 := by grind
        have hM_eq2 : 4 * ((q : Int) * (((B : Int) * sumI A (binCount n S W) - (A : Int) * M).natAbs : Int)) ^ 2 =
            (q : Int) ^ 2 * (4 * ((B : Int) * sumI A (binCount n S W) - (A : Int) * M) ^ 2) := by
          rw [Int.mul_pow, habs_sq]; grind
        have hR_eq : (q : Int) ^ 2 * ((B : Int) ^ 2 * ((B : Int) * binSqSum n N W S - M ^ 2)) =
            (q : Int) ^ 2 * (B : Int) ^ 2 * ((B : Int) * binSqSum n N W S - M ^ 2) := by grind
        rw [← hL_eq]
        refine Int.le_trans hmul4' ?_
        rw [hM_eq2, ← hR_eq]
        exact hmul4
      have hVarUpper : (B : Int) * binSqSum n N W S - M ^ 2 ≤
          (W : Int) ^ 2 * ((W : Int) - 1) +
            (m : Int) * (B : Int) * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int)) := by
        have hup := fejer_binSqSum_upper_mod n N W m hW_pos hm S hS_bounds hmono
        have hBdef : (B : Int) = (N : Int) + (W : Int) := by dsimp [B]
        have hM2 : M ^ 2 = ((N : Int) + 1) * (W : Int) ^ 2 := by rw [hM_eq]; dsimp [N]; push_cast; grind
        have hmul := Int.mul_le_mul_of_nonneg_left hup (Int.natCast_nonneg B)
        rw [hM2]; grind
      have hMain1 :
          4 * (n : Int) ^ 2 * (W : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 ≤
          (q : Int) ^ 2 * (B : Int) ^ 2 *
            ((W : Int) ^ 2 * ((W : Int) - 1) +
              (m : Int) * (B : Int) * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by
        have hmul := Int.mul_le_mul_of_nonneg_left hVarUpper (Int.mul_nonneg (sq_nonneg (q : Int)) (sq_nonneg (B : Int)))
        exact Int.le_trans hSqDiscrep hmul
      -- Cancel W > 0:
      have hMain2 :
          (W : Int) * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
            (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1)) ≤
          (q : Int) ^ 2 * (B : Int) ^ 3 * (m : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int)) := by
        have hrew : (W : Int) * ((W : Int) * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
              (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1))) ≤
            (W : Int) * ((q : Int) ^ 2 * (B : Int) ^ 3 * (m : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by
          grind
        exact Int.le_of_mul_le_mul_left hrew (by omega : 0 < (W : Int))
      -- Bound the LHS bracket ≥ (1/2) * p² * N³ (using n ≥ 8 ⇒ 5 n² ≥ 4 N, 4 q W ≤ p N, 16 B ≤ 17 N):
      have hLHS_lb : (p : Int) ^ 2 * (N : Int) ^ 3 ≤
          2 * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
            (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1)) := by
        have h9 : 9 * (p : Int) ^ 2 * (N : Int) ^ 2 ≤ 16 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 := by
          have h1 : 3 * ((p : Int) * (N : Int)) ≤ 4 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) := by omega
          have h2 := sq_le_sq_of_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.natCast_nonneg N))) h1
          grind
        have h5n2 : 4 * (N : Int) ≤ 5 * (n : Int) ^ 2 := by
          have : 8 * (n : Int) ≤ (n : Int) ^ 2 := by
            have := Int.mul_le_mul_of_nonneg_right (by omega : (8 : Int) ≤ (n : Int)) (by omega : 0 ≤ (n : Int))
            grind
          dsimp [N]; push_cast; grind
        have hTermA : 36 * (p : Int) ^ 2 * (N : Int) ^ 3 ≤
            20 * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2) := by
          have h1 := Int.mul_le_mul_of_nonneg_left h9 (Int.mul_nonneg (by omega : (0 : Int) ≤ 5) (sq_nonneg (n : Int)))
          have h2 := Int.mul_le_mul_of_nonneg_right h5n2
            (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 9) (sq_nonneg (p : Int))) (sq_nonneg (N : Int)))
          grind
        have h16B : 16 * (B : Int) ≤ 17 * (N : Int) := by dsimp [B]; push_cast; omega
        have hB2 : 256 * (B : Int) ^ 2 ≤ 289 * (N : Int) ^ 2 := by
          have := sq_le_sq_of_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (Int.natCast_nonneg B)) h16B; grind
        have hTermB : 256 * ((q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1)) ≤ 289 * (p : Int) ^ 2 * (N : Int) ^ 3 := by
          have hqW1 : (q : Int) ^ 2 * ((W : Int) - 1) ≤ (p : Int) ^ 2 * (N : Int) := by
            have hq2nn : 0 ≤ (q : Int) ^ 2 := sq_nonneg _
            have : (q : Int) ^ 2 * ((W : Int) - 1) ≤ (q : Int) ^ 2 * (W : Int) :=
              Int.mul_le_mul_of_nonneg_left (by omega) hq2nn
            omega
          have h1 := Int.mul_le_mul_of_nonneg_left hqW1 (Int.mul_nonneg (by omega : (0 : Int) ≤ 256) (sq_nonneg (B : Int)))
          have h2 := Int.mul_le_mul_of_nonneg_right hB2 (Int.mul_nonneg (sq_nonneg (p : Int)) (Int.natCast_nonneg N))
          grind
        have hp2N3_nn : 0 ≤ (p : Int) ^ 2 * (N : Int) ^ 3 := by
          have hN3 : (N : Int) ^ 3 = (N : Int) ^ 2 * (N : Int) := by grind
          rw [hN3]; exact Int.mul_nonneg (sq_nonneg _) (Int.mul_nonneg (sq_nonneg _) (Int.natCast_nonneg N))
        have h1280 : 1280 * ((p : Int) ^ 2 * (N : Int) ^ 3) ≤
            1280 * (2 * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
              (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1))) := by grind
        omega
      -- Bound 4 * B³ ≤ 5 * N³ (since 16 B ≤ 17 N and 4 * 17³ = 19652 ≤ 20480 = 5 * 16³):
      have hB3 : 4 * (B : Int) ^ 3 ≤ 5 * (N : Int) ^ 3 := by
        have h16B : 16 * (B : Int) ≤ 17 * (N : Int) := by dsimp [B]; push_cast; omega
        have hc := cube_le_cube_of_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (Int.natCast_nonneg B)) h16B
        have hN3_nn : 0 ≤ (N : Int) ^ 3 := by
          have hN3 : (N : Int) ^ 3 = (N : Int) ^ 2 * (N : Int) := by grind
          rw [hN3]; exact Int.mul_nonneg (sq_nonneg _) (Int.natCast_nonneg N)
        grind
      -- Combine hMain2, hLHS_lb, hB3 and cancel N³ > 0 to get 2 p² W ≤ 5 m q² (n + 1 + 2 collMod):
      have h2p2W : 2 * (p : Int) ^ 2 * (W : Int) ≤
          5 * (m : Int) * (q : Int) ^ 2 * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int)) := by
        have hR_nn : 0 ≤ ((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int) := by omega
        have h1 := Int.mul_le_mul_of_nonneg_left hLHS_lb (by omega : 0 ≤ 2 * (W : Int))
        have h2 := Int.mul_le_mul_of_nonneg_left hMain2 (by omega : (0 : Int) ≤ 4)
        have h3 := Int.mul_le_mul_of_nonneg_right hB3
          (Int.mul_nonneg (Int.mul_nonneg (sq_nonneg (q : Int)) (by omega : 0 ≤ (m : Int))) hR_nn)
        have hN3_pos : 0 < (N : Int) ^ 3 := by
          have h1N : (1 : Int) ≤ (N : Int) := Int.natCast_pos.mpr (by dsimp [N]; omega)
          have := cube_le_cube_of_nonneg (by omega) h1N; omega
        have hL_eq : (N : Int) ^ 3 * (2 * (p : Int) ^ 2 * (W : Int)) =
            2 * (W : Int) * ((p : Int) ^ 2 * (N : Int) ^ 3) := by grind
        have hMid1 : 2 * (W : Int) * (2 * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
              (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1))) =
            4 * ((W : Int) * (4 * (n : Int) ^ 2 * ((p : Int) * (N : Int) - (q : Int) * (W : Int)) ^ 2 -
              (q : Int) ^ 2 * (B : Int) ^ 2 * ((W : Int) - 1))) := by grind
        have hMid2 : 4 * ((q : Int) ^ 2 * (B : Int) ^ 3 * (m : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) =
            (4 * (B : Int) ^ 3) * ((q : Int) ^ 2 * (m : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by grind
        have hR_eq : (5 * (N : Int) ^ 3) * ((q : Int) ^ 2 * (m : Int) * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) =
            (N : Int) ^ 3 * (5 * (m : Int) * (q : Int) ^ 2 * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by grind
        have hcomb : (N : Int) ^ 3 * (2 * (p : Int) ^ 2 * (W : Int)) ≤
            (N : Int) ^ 3 * (5 * (m : Int) * (q : Int) ^ 2 * (((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int))) := by
          rw [hL_eq]
          refine Int.le_trans h1 ?_
          rw [hMid1]
          refine Int.le_trans h2 ?_
          rw [hMid2]
          refine Int.le_trans h3 ?_
          rw [hR_eq]; exact Int.le_refl _
        exact Int.le_of_mul_le_mul_left hcomb hN3_pos
      -- Multiply by q² and substitute q² W ≥ p² N - q²:
      have hFinI : 2 * (p : Int) ^ 4 * ((n : Int) * (n : Int)) ≤
          10 * (m : Int) * (q : Int) ^ 4 * (collMod m n S : Int) + 8 * (m : Int) * (q : Int) ^ 4 * (n : Int) := by
        have hmul := Int.mul_le_mul_of_nonneg_left h2p2W (sq_nonneg (q : Int))
        have hsub := Int.mul_le_mul_of_nonneg_left hW_lower (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (sq_nonneg (p : Int)))
        have hN_ge_n2 : (n : Int) * (n : Int) ≤ (N : Int) := by dsimp [N]; push_cast; grind
        have h4N : 2 * (p : Int) ^ 4 * ((n : Int) * (n : Int)) ≤ 2 * (p : Int) ^ 4 * (N : Int) :=
          Int.mul_le_mul_of_nonneg_left hN_ge_n2 (by
            have : (p : Int) ^ 4 = ((p : Int) ^ 2) ^ 2 := by grind
            rw [this]; exact Int.mul_nonneg (by omega) (sq_nonneg _))
        have hp2q2 : (p : Int) ^ 2 ≤ (q : Int) ^ 2 :=
          sq_le_sq_of_nonneg (by omega) (by omega)
        have h2p2q2 : 2 * (p : Int) ^ 2 * (q : Int) ^ 2 ≤ 2 * (m : Int) * (q : Int) ^ 4 := by
          have h1 := Int.mul_le_mul_of_nonneg_right hp2q2 (sq_nonneg (q : Int))
          have h2 : (q : Int) ^ 4 ≤ (m : Int) * (q : Int) ^ 4 := by
            have hq4nn : 0 ≤ (q : Int) ^ 4 := by
              have : (q : Int) ^ 4 = ((q : Int) ^ 2) ^ 2 := by grind
              rw [this]; exact sq_nonneg _
            have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (m : Int)) hq4nn
            omega
          grind
        have hlin : 5 * (m : Int) * (q : Int) ^ 4 * ((n + 1 : Nat) : Int) + 2 * (m : Int) * (q : Int) ^ 4 ≤
            8 * (m : Int) * (q : Int) ^ 4 * (n : Int) := by
          have hq4nn : 0 ≤ (q : Int) ^ 4 := by
            have : (q : Int) ^ 4 = ((q : Int) ^ 2) ^ 2 := by grind
            rw [this]; exact sq_nonneg _
          have hmq4 : 0 ≤ (m : Int) * (q : Int) ^ 4 := Int.mul_nonneg (by omega) hq4nn
          have h7 : 7 ≤ 3 * (n : Int) := by omega
          have := Int.mul_le_mul_of_nonneg_left h7 hmq4
          grind
        grind
      have hcast : ((p ^ 4 * (n * n) : Nat) : Int) ≤
          ((5 * m * q ^ 4 * collMod m n S + 4 * m * q ^ 4 * n : Nat) : Int) := by
        push_cast
        have h2 : 2 * ((p : Int) ^ 4 * ((n : Int) * (n : Int))) ≤
            2 * (5 * (m : Int) * (q : Int) ^ 4 * (collMod m n S : Int) + 4 * (m : Int) * (q : Int) ^ 4 * (n : Int)) := by
          grind
        omega
      exact Int.ofNat_le.mp hcast

/-- **Theorem 2B (`odd_flat_shape_stability_mod`):**
    Direct on `IsPerm n π` for EVERY modulus `m ≥ 1` (including `m = 2`: **even-sum collisions
    alone** force macroscopic flatness in `2v + 1`!). -/
theorem odd_flat_shape_stability_mod (n m p q : Nat) (hm : 1 ≤ m) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
      (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int)) :
    p ^ 4 * (n * n) ≤ 5 * m * q ^ 4 * collMod m n (oddPrefix π) + 4 * m * q ^ 4 * n := by
  refine strict_mono_mod_flat_stability n m p q hm hp hpq (oddPrefix π)
    (oddPrefix_zero π) (oddPrefix_end n π hperm)
    (fun i j hij _ => oddPrefix_strict_mono π i j hij) ?_
  obtain ⟨k, hk, hdk⟩ := hdev
  exact ⟨k, hk, by rw [oddPrefix_drift_eq]; exact hdk⟩

/-- **Theorem 2C (`odd_flat_shape_stability`, promoting `METH-32` to Quantitative Core Lean 4):**
    For EVERY `n : Nat`, EVERY `IsPerm n π`, and EVERY rational flatness tolerance `ε = p / q ∈ (0, 1/4]`:
    if `∃ k ≤ n, q · |permDrift2 n π k| ≥ p · (n² + 2n)`, then
      `10 q⁴ · affineDistinctCount 2 1 n π ≤ (5 q⁴ - 2 p⁴) n² + 13 q⁴ n`,
    i.e., `S_odd(π) / n² ≤ 1/2 - (1/5) ε⁴ + 13 / (10 n)`. -/
theorem odd_flat_shape_stability (n p q : Nat) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
      (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int)) :
    10 * q ^ 4 * affineDistinctCount 2 1 n π ≤ (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n := by
  have hst := odd_flat_shape_stability_mod n 1 p q (Nat.le_refl 1) hp hpq π hperm hdev
  rw [collMod_one_eq_totalColl] at hst
  unfold totalColl at hst
  have hlen := allDiffs_length n (oddPrefix π)
  have hdist := distinctDiffCount_oddPrefix_eq n π
  unfold distinctDiffCount at hdist
  have hed_le : (allDiffs n (oddPrefix π)).eraseDups.length ≤ (allDiffs n (oddPrefix π)).length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have h2p4 : 2 * p ^ 4 ≤ 5 * q ^ 4 := by
    have : p ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have hsub_mul : (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 2 * p ^ 4 * (n * n) = 5 * q ^ 4 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2p4]
  have htri : n * (n + 1) = n * n + n := by grind
  have h2coll : 2 * ((allDiffs n (oddPrefix π)).length - (allDiffs n (oddPrefix π)).eraseDups.length) =
      n * n + n - 2 * affineDistinctCount 2 1 n π := by
    omega
  have h10 : 10 * q ^ 4 * ((allDiffs n (oddPrefix π)).length - (allDiffs n (oddPrefix π)).eraseDups.length) +
      10 * q ^ 4 * affineDistinctCount 2 1 n π = 5 * q ^ 4 * (n * n) + 5 * q ^ 4 * n := by
    have hmul := congrArg (fun x => 5 * q ^ 4 * x) h2coll
    have hle2 : 2 * affineDistinctCount 2 1 n π ≤ n * n + n := by omega
    have hmul_sub : 5 * q ^ 4 * (n * n + n - 2 * affineDistinctCount 2 1 n π) +
        5 * q ^ 4 * (2 * affineDistinctCount 2 1 n π) = 5 * q ^ 4 * (n * n + n) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle2]
    grind
  grind

/-! ## Section 4: Quantitative Almost-Sidon Mod-`m` Equidistribution (Lindström 1998 + Stability) -/

/-- Exact mod-`m` residue variance `V_m(S) = m · ∑_{r < m} A_r² - (n + 1)² ≥ 0`. -/
def modResVar (n m : Nat) (S : Nat → Int) : Int :=
  (m : Int) * sumI m (fun r => (resCount n S m r) ^ 2) - ((n + 1 : Nat) : Int) ^ 2

theorem modResVar_nonneg (n m : Nat) (hm : 1 ≤ m) (S : Nat → Int) :
    0 ≤ modResVar n m S := by
  unfold modResVar
  have hcs := cauchy_schwarz_int m (fun _ => (1 : Int)) (fun r => resCount n S m r)
  have h1 : sumI m (fun r => (1 : Int) * resCount n S m r) = ((n + 1 : Nat) : Int) := by
    rw [sumI_congr m _ _ (fun r _ => Int.one_mul _), sum_resCount n m hm S]
  have h2 : sumI m (fun _ => ((1 : Int) ^ 2)) = (m : Int) := by rw [sumI_const]; omega
  rw [h1, h2] at hcs; omega

/-- Pointwise single-class bias lower bound: `(m A_{r₀} - (n+1))² ≤ m · V_m(S)` (in fact `(m - 1) · V_m(S)`). -/
theorem single_res_bias_le_modResVar (n m r0 : Nat) (hm : 1 ≤ m) (hr0 : r0 < m) (S : Nat → Int) :
    ((m : Int) * resCount n S m r0 - ((n + 1 : Nat) : Int)) ^ 2 ≤ (m : Int) * modResVar n m S := by
  have hsum := sum_resCount n m hm S
  have hexp : sumI m (fun r => ((m : Int) * resCount n S m r - ((n + 1 : Nat) : Int)) ^ 2) =
      (m : Int) * modResVar n m S := by
    have h1 : sumI m (fun r => ((m : Int) * resCount n S m r - ((n + 1 : Nat) : Int)) ^ 2) =
        sumI m (fun r => (m : Int) ^ 2 * (resCount n S m r) ^ 2 -
          (2 * (m : Int) * ((n + 1 : Nat) : Int)) * resCount n S m r + ((n + 1 : Nat) : Int) ^ 2) :=
      sumI_congr m _ _ (fun r _ => by grind)
    rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const, hsum]
    unfold modResVar; grind
  rw [← hexp]
  have hpt := sumI_le m
    (fun r => if r = r0 then ((m : Int) * resCount n S m r0 - ((n + 1 : Nat) : Int)) ^ 2 else 0)
    (fun r => ((m : Int) * resCount n S m r - ((n + 1 : Nat) : Int)) ^ 2)
    (fun r _ => by
      by_cases h : r = r0
      · subst h; simp
      · simp [h, sq_nonneg])
  rw [sumI_indicator_eq m r0 hr0 _] at hpt
  exact hpt

/-- **Theorem 3A (`almost_sidon_mod_equidistribution`, Lindström 1998 + Quantitative Almost-Sidon):**
    For EVERY `n ≥ 1`, EVERY modulus `m ≥ 1`, and EVERY strictly increasing `S` on `0 .. n` with
    `0 ≤ S k ≤ N = n² + 2n`, let `V = modResVar n m S ≥ 0` and `C_m = collMod m n S`. Then:
    - If `V ≤ 2 N`: `V² ≤ 8 m N (n + 1 + 2 C_m)` (pure Sidon `C_m = 0` ⇒ `|A_r - (n+1)/m| = O(N^{3/8})`).
    - If `2 N < V`: `V ≤ 4 m (n + 1 + 2 C_m)`.
    Consequently, unconditionally in ALL cases:
      `V² ≤ 8 m² N (n + 1 + 2 C_m)`. -/
theorem almost_sidon_mod_equidistribution_split (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ ((n * n + 2 * n : Nat) : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let N : Int := ((n * n + 2 * n : Nat) : Int)
    let V : Int := modResVar n m S
    let R : Int := ((n + 1 : Nat) : Int) + 2 * (collMod m n S : Int)
    (V ≤ 2 * N → V ^ 2 ≤ 8 * (m : Int) * N * R) ∧
    (2 * N < V → V ≤ 4 * (m : Int) * R) := by
  intro N V R
  -- Master inequality for ANY W ≥ 1: W * V ≤ W * (W - 1) + m * (N + W) * R!
  have hMaster : ∀ W : Nat, 1 ≤ W →
      (W : Int) * V ≤ (W : Int) * ((W : Int) - 1) + (m : Int) * (N + (W : Int)) * R := by
    intro W hW
    let B : Int := ((n * n + 2 * n + W : Nat) : Int)
    have hCS_all : (W : Int) ^ 2 * sumI m (fun r => (resCount n S m r) ^ 2) ≤
        B * sumI m (fun r => binSqSumMod n (n * n + 2 * n) W S m r) := by
      rw [← sumI_mul_left, ← sumI_mul_left]
      apply sumI_le; intro r _
      have hcs := cauchy_schwarz_int (n * n + 2 * n + W) (fun _ => (1 : Int)) (binCountMod n S W m r)
      have h1 : sumI (n * n + 2 * n + W) (fun w => (1 : Int) * binCountMod n S W m r w) =
          (W : Int) * resCount n S m r := by
        rw [sumI_congr _ _ _ (fun w _ => Int.one_mul _), sumI_binCountMod n (n * n + 2 * n) W m r S hS]
      have h2 : sumI (n * n + 2 * n + W) (fun _ => ((1 : Int) ^ 2)) = B := by
        rw [sumI_const]; dsimp [B]; omega
      rw [h1, h2] at hcs
      unfold binSqSumMod; grind
    have hup := fejer_mod_upper n (n * n + 2 * n) W m hW hm S hS hmono
    have hBnn : 0 ≤ B := Int.natCast_nonneg (n * n + 2 * n + W)
    have hmulB := Int.mul_le_mul_of_nonneg_left hup hBnn
    have hmulm := Int.mul_le_mul_of_nonneg_left hCS_all (by omega : 0 ≤ (m : Int))
    have hN1 : (((n + 1 : Nat) : Int)) ^ 2 = N + 1 := by dsimp [N]; push_cast; grind
    have hBdef : B = N + (W : Int) := by dsimp [B, N]
    have hVdef : (m : Int) * sumI m (fun r => (resCount n S m r) ^ 2) = (N + 1) + V := by
      unfold V modResVar; rw [hN1]; omega
    have hComb : (W : Int) ^ 2 * ((N + 1) + V) ≤
        (N + (W : Int)) * ((W : Int) ^ 2 + (m : Int) * (W : Int) * R) := by
      have hL : (W : Int) ^ 2 * ((N + 1) + V) =
          (m : Int) * ((W : Int) ^ 2 * sumI m (fun r => (resCount n S m r) ^ 2)) := by
        rw [← hVdef]; grind
      have hMid : (m : Int) * (B * sumI m (fun r => binSqSumMod n (n * n + 2 * n) W S m r)) =
          B * ((m : Int) * sumI m (fun r => binSqSumMod n (n * n + 2 * n) W S m r)) := by grind
      have hR : (m : Int) * ((n + 1 : Nat) : Int) * (W : Int) + (W : Int) ^ 2 +
          2 * (m : Int) * (W : Int) * (collMod m n S : Int) =
          (W : Int) ^ 2 + (m : Int) * (W : Int) * R := by dsimp [R]; grind
      rw [hL]
      refine Int.le_trans hmulm ?_
      rw [hMid]
      refine Int.le_trans hmulB ?_
      rw [hBdef, hR]; exact Int.le_refl _
    have hW2 : (W : Int) * ((W : Int) * V) ≤
        (W : Int) * ((W : Int) * ((W : Int) - 1) + (m : Int) * (N + (W : Int)) * R) := by
      grind
    exact Int.le_of_mul_le_mul_left hW2 (by omega : 0 < (W : Int))
  have hVnn : 0 ≤ V := modResVar_nonneg n m hm S
  have hNpos : 0 < N := by
    have hNatPos : 0 < n * n + 2 * n := by omega
    exact Int.natCast_pos.mpr hNatPos
  have hRpos : 1 ≤ R := by dsimp [R]; omega
  constructor
  · intro hVle
    by_cases hV2 : V < 2
    · have hVsq : V ^ 2 ≤ 1 := by
        have h1 : V = 0 ∨ V = 1 := by omega
        rcases h1 with h | h <;> rw [h] <;> decide
      have h8 : 1 ≤ 8 * (m : Int) * N * R := by
        have h1 : 1 ≤ (m : Int) * N := Int.mul_pos (by omega) hNpos
        have h2 := Int.mul_le_mul_of_nonneg_left hRpos (by omega : 0 ≤ 8 * ((m : Int) * N))
        grind
      omega
    · let W : Nat := V.toNat / 2
      have hW_pos : 1 ≤ W := by dsimp [W]; omega
      have hW_le_N : (W : Int) ≤ N := by dsimp [W]; omega
      have h2W : 2 * (W : Int) ≤ V ∧ V ≤ 2 * (W : Int) + 1 := by dsimp [W]; omega
      have hM := hMaster W hW_pos
      have hquad : V ^ 2 ≤ 4 * (W : Int) * (V - (W : Int) + 1) := by
        have h1 : V = 2 * (W : Int) ∨ V = 2 * (W : Int) + 1 := by omega
        rcases h1 with h | h <;> rw [h] <;> grind
      have hB_le : N + (W : Int) ≤ 2 * N := by omega
      have hMR : (m : Int) * (N + (W : Int)) * R ≤ 2 * (m : Int) * N * R := by
        have := Int.mul_le_mul_of_nonneg_left hB_le (by omega : 0 ≤ (m : Int))
        have := Int.mul_le_mul_of_nonneg_right this (by omega : 0 ≤ R)
        grind
      have hW_step : (W : Int) * (V - (W : Int) + 1) ≤ 2 * (m : Int) * N * R := by grind
      have h4 := Int.mul_le_mul_of_nonneg_left hW_step (by omega : (0 : Int) ≤ 4)
      grind
  · intro hVgt
    have hM := hMaster (n * n + 2 * n) (by omega)
    have hWN : ((n * n + 2 * n : Nat) : Int) = N := rfl
    rw [hWN] at hM
    have hcancel : N * V ≤ N * ((N - 1) + 2 * (m : Int) * R) := by grind
    have hVub := Int.le_of_mul_le_mul_left hcancel hNpos
    have h4eq : 4 * (m : Int) * R = 2 * (2 * (m : Int) * R) := by grind
    omega

/-- **Theorem 3B (`odd_perm_mod_equidistribution`):**
    Direct specialization to `IsPerm n π` in `2v + 1`: ANY residue class `r (mod m)` whose prefix-sum
    count `A_r` deviates from `(n + 1)/m` by `≥ (p/q) n` forces `Ω(m (p/q)⁴ n²)` collisions among
    differences divisible by `m` ALONE! -/
theorem odd_perm_mod_equidistribution (n m r0 : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (hr0 : r0 < m)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    let N : Int := ((n * n + 2 * n : Nat) : Int)
    let V : Int := modResVar n m (oddPrefix π)
    let D : Int := (m : Int) * resCount n (oddPrefix π) m r0 - ((n + 1 : Nat) : Int)
    let R : Int := ((n + 1 : Nat) : Int) + 2 * (collMod m n (oddPrefix π) : Int)
    (V ≤ 2 * N → D ^ 4 ≤ 8 * (m : Int) ^ 3 * N * R) ∧
    (2 * N < V → D ^ 2 ≤ 4 * (m : Int) ^ 2 * R) := by
  intro N V D R
  have hsplit := almost_sidon_mod_equidistribution_split n m hn hm (oddPrefix π)
    (oddPrefix_bounds n π hperm) (fun i j hij _ => oddPrefix_strict_mono π i j hij)
  have hD2 : D ^ 2 ≤ (m : Int) * V := single_res_bias_le_modResVar n m r0 hm hr0 (oddPrefix π)
  constructor
  · intro hle
    have hV2 := hsplit.1 hle
    have hD4 := sq_le_sq_of_nonneg (sq_nonneg D) hD2
    have hmul := Int.mul_le_mul_of_nonneg_left hV2 (sq_nonneg (m : Int))
    grind
  · intro hgt
    have hV := hsplit.2 hgt
    have hmul := Int.mul_le_mul_of_nonneg_left hV (by omega : 0 ≤ (m : Int))
    grind

/-! ## Section 5: Dual-End Mesoscopic Flat Trap & Zero-Axiom Conditional `c_odd < 1/2` (`METH-64`) -/

/-- A permutation `π` is `p/q`-macroscopically flat in `2v + 1` if `|permDrift2 n π k| < (p/q)(n²+2n)`
    for all `k ≤ n`. -/
def IsMacroFlatOdd (p q n : Nat) (π : Nat → Nat) : Prop :=
  ∀ k, k ≤ n → (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) <
    (p : Int) * ((n * n + 2 * n : Nat) : Int)

/-- A permutation `π` has compressed drift `≤ 1.18 n` (the `CNT-43` regime killed unconditionally by
    `CompressedDriftAntiSidon.drift_59_all_affine_ceiling`). -/
def HasCompressedDrift59 (n : Nat) (π : Nat → Nat) : Prop :=
  ∃ z0 H, 100 * H ≤ 118 * n ∧
    ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)

/-- **The Mesoscopic Flat Strip (`InMesoscopicFlatStrip`):**
    Simultaneously macroscopically `(p/q)`-flat AND strictly above the `1.18 n` compressed-drift wall! -/
def InMesoscopicFlatStrip (p q n : Nat) (π : Nat → Nat) : Prop :=
  IsMacroFlatOdd p q n π ∧ ¬ HasCompressedDrift59 n π

/-- **Theorem 4A (`odd_mesoscopic_flat_trap`, Unconditional Dual-End Dichotomy in `ODD-ALL`):**
    For EVERY `0 < p`, `4 * p ≤ q`, EVERY `n ≥ 100000`, and EVERY `IsPerm n π`:
    - EITHER `π` is unconditionally killed strictly below `1/2` by either `CompressedDriftAntiSidon`
      (`CNT-43 ✓`) or `odd_flat_shape_stability` (`METH-32 ✓`):
        `1000000 * S_odd(π) ≤ 499999 n² + 500000 n`  OR
        `10 q⁴ * S_odd(π) ≤ (5 q⁴ - 2 p⁴) n² + 13 q⁴ n`,
    - OR `π` is unconditionally trapped inside `InMesoscopicFlatStrip p q n π`! -/
theorem odd_mesoscopic_flat_trap (n p q : Nat) (hn : 100000 ≤ n) (hp : 0 < p) (hpq : 4 * p ≤ q)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    (1000000 * affineDistinctCount 2 1 n π ≤ 499999 * (n * n) + 500000 * n) ∨
    (10 * q ^ 4 * affineDistinctCount 2 1 n π ≤ (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) ∨
    InMesoscopicFlatStrip p q n π := by
  by_cases hcomp : HasCompressedDrift59 n π
  · obtain ⟨z0, H, hH, hdrift⟩ := hcomp
    exact Or.inl (E34CompressedDrift.drift_59_all_affine_ceiling n H 2 1 hn hH π z0 hdrift)
  · by_cases hflat : IsMacroFlatOdd p q n π
    · exact Or.inr (Or.inr ⟨hflat, hcomp⟩)
    · -- Negation of IsMacroFlatOdd gives ∃ k ≤ n with p * N ≤ q * |permDrift2 n π k|!
      have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
          (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
        apply Classical.byContradiction
        intro hno
        apply hflat
        intro k hk
        apply Classical.byContradiction
        intro hge
        exact hno ⟨k, hk, by omega⟩
      exact Or.inr (Or.inl (odd_flat_shape_stability n p q hp hpq π hperm hdev))

/-- **The Open Flat-Odd Anti-Tiling Bolt (`METH-64` Lemma T, pure `Prop`, ZERO custom axioms):**
    Every `(p/q)`-macroscopically flat permutation in `2v + 1` has `S_odd(π) ≤ (1/2 - c_num/c_den) n² + C n`. -/
def FlatOddAntiTiling (p q c_num c_den : Nat) : Prop :=
  ∃ C : Nat, ∀ n π, IsPerm n π → IsMacroFlatOdd p q n π →
    2 * c_den * affineDistinctCount 2 1 n π ≤ (c_den - 2 * c_num) * (n * n) + C * n

/-- **The Sharper Mesoscopic Flat-Odd Anti-Tiling Bolt (pure `Prop`, ZERO custom axioms):**
    Same ceiling restricted ONLY to permutations in `InMesoscopicFlatStrip p q n π` (`n ≥ 100000`,
    `1.18 n < diam(permDrift2)` AND `max |permDrift2| < (p/q)(n² + 2n)`). -/
def MesoscopicFlatOddAntiTiling (p q c_num c_den : Nat) : Prop :=
  ∃ C : Nat, ∀ n π, 100000 ≤ n → IsPerm n π → InMesoscopicFlatStrip p q n π →
    2 * c_den * affineDistinctCount 2 1 n π ≤ (c_den - 2 * c_num) * (n * n) + C * n

/-- **Theorem 4B (`flat_odd_anti_tiling_implies_below_half`, promoting `METH-64` to Zero-Axiom Core Lean 4):**
    For EVERY `0 < p`, `4 * p ≤ q`, `0 < c_num`, `2 * c_num < c_den`, assuming
    `FlatOddAntiTiling p q c_num c_den` as a theorem hypothesis (ZERO custom axioms!) implies
    unconditional `c_odd ≤ 1/2 - δ < 1/2` (`BND-13`) across ALL `n : Nat` and ALL `IsPerm n π`,
    with explicit positive margin `δ = min(p⁴ / (5 q⁴), c_num / c_den)`. -/
theorem flat_odd_anti_tiling_implies_below_half (p q c_num c_den : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q) (hcn : 0 < c_num) (hcd : 2 * c_num < c_den)
    (hBolt : FlatOddAntiTiling p q c_num c_den) :
    let D : Nat := 5 * q ^ 4 * c_den
    let δ : Nat := min (p ^ 4 * c_den) (5 * q ^ 4 * c_num)
    0 < δ ∧ 2 * δ < D ∧
    ∃ C' : Nat, ∀ n π, IsPerm n π →
      2 * D * affineDistinctCount 2 1 n π ≤ (D - 2 * δ) * (n * n) + C' * n := by
  intro D δ
  obtain ⟨C, hC⟩ := hBolt
  have hq4_pos : 0 < q ^ 4 := Nat.pow_pos (n := 4) (by omega)
  have hp4_pos : 0 < p ^ 4 := Nat.pow_pos (n := 4) hp
  have hcd_pos : 0 < c_den := by omega
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact Nat.lt_min.mpr ⟨Nat.mul_pos hp4_pos hcd_pos, Nat.mul_pos (Nat.mul_pos (by omega) hq4_pos) hcn⟩
  have h2p4_lt : 2 * p ^ 4 < 5 * q ^ 4 := by
    have : p ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have h2δ_lt : 2 * δ < D := by
    dsimp [δ, D]
    have h1 : 2 * min (p ^ 4 * c_den) (5 * q ^ 4 * c_num) ≤ 2 * (5 * q ^ 4 * c_num) :=
      Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)
    have h2 : 2 * (5 * q ^ 4 * c_num) < 5 * q ^ 4 * c_den := by
      have := Nat.mul_lt_mul_of_pos_left hcd (Nat.mul_pos (by omega : 0 < 5) hq4_pos)
      grind
    omega
  refine ⟨hδ_pos, h2δ_lt, max (13 * q ^ 4 * c_den) (5 * q ^ 4 * C), fun n π hperm => ?_⟩
  by_cases hflat : IsMacroFlatOdd p q n π
  · have hb := hC n π hperm hflat
    have hmul := Nat.mul_le_mul_left (5 * q ^ 4) hb
    have h1 : 5 * q ^ 4 * (2 * c_den * affineDistinctCount 2 1 n π) =
        2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
    have h2 : 5 * q ^ 4 * ((c_den - 2 * c_num) * (n * n) + C * n) =
        (D - 2 * (5 * q ^ 4 * c_num)) * (n * n) + (5 * q ^ 4 * C) * n := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_sub_left_distrib]
      dsimp [D]; grind
    have hδ_le : 2 * δ ≤ 2 * (5 * q ^ 4 * c_num) := Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)
    have hsub_le : D - 2 * (5 * q ^ 4 * c_num) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
    have hlin_le : 5 * q ^ 4 * C ≤ max (13 * q ^ 4 * c_den) (5 * q ^ 4 * C) := Nat.le_max_right _ _
    have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
    have hm2 := Nat.mul_le_mul_right n hlin_le
    omega
  · have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
        (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hflat
      intro k hk
      apply Classical.byContradiction
      intro hge
      exact hno ⟨k, hk, by omega⟩
    have hst := odd_flat_shape_stability n p q hp hpq π hperm hdev
    have hmul := Nat.mul_le_mul_right c_den hst
    have h1 : 10 * q ^ 4 * affineDistinctCount 2 1 n π * c_den =
        2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
    have h2 : ((5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) * c_den =
        (D - 2 * (p ^ 4 * c_den)) * (n * n) + (13 * q ^ 4 * c_den) * n := by
      rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_sub_right_distrib]
      dsimp [D]; grind
    have hδ_le : 2 * δ ≤ 2 * (p ^ 4 * c_den) := Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
    have hsub_le : D - 2 * (p ^ 4 * c_den) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
    have hlin_le : 13 * q ^ 4 * c_den ≤ max (13 * q ^ 4 * c_den) (5 * q ^ 4 * C) := Nat.le_max_left _ _
    have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
    have hm2 := Nat.mul_le_mul_right n hlin_le
    omega

/-- **Theorem 4C (`mesoscopic_flat_odd_anti_tiling_implies_below_half`):**
    Even the strictly weaker **mesoscopic** bolt (`MesoscopicFlatOddAntiTiling`, only needing to
    handle `n ≥ 100000` with `1.18 n < diam(permDrift2)` and `max |permDrift2| < (p/q)(n²+2n)`)
    implies unconditional `c_odd ≤ 1/2 - δ < 1/2` (`BND-13`) across ALL `n : Nat` and ALL `IsPerm n π`! -/
theorem mesoscopic_flat_odd_anti_tiling_implies_below_half (p q c_num c_den : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q) (hcn : 0 < c_num) (hcd : 2 * c_num < c_den)
    (hBolt : MesoscopicFlatOddAntiTiling p q c_num c_den) :
    let D : Nat := 1000000 * q ^ 4 * c_den
    let δ : Nat := min (q ^ 4 * c_den) (min (200000 * p ^ 4 * c_den) (1000000 * q ^ 4 * c_num))
    0 < δ ∧ 2 * δ < D ∧
    ∃ C' : Nat, ∀ n π, IsPerm n π →
      2 * D * affineDistinctCount 2 1 n π ≤ (D - 2 * δ) * (n * n) + C' * n := by
  intro D δ
  obtain ⟨C, hC⟩ := hBolt
  have hq4_pos : 0 < q ^ 4 := Nat.pow_pos (n := 4) (by omega)
  have hp4_pos : 0 < p ^ 4 := Nat.pow_pos (n := 4) hp
  have hcd_pos : 0 < c_den := by omega
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine Nat.lt_min.mpr ⟨Nat.mul_pos hq4_pos hcd_pos, Nat.lt_min.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mul_pos (Nat.mul_pos (by omega) hp4_pos) hcd_pos
    · exact Nat.mul_pos (Nat.mul_pos (by omega) hq4_pos) hcn
  have h2δ_lt : 2 * δ < D := by
    dsimp [δ, D]
    have h1 : 2 * δ ≤ 2 * (q ^ 4 * c_den) := Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
    have h2 : 2 * (q ^ 4 * c_den) < 1000000 * q ^ 4 * c_den := by
      have hpos := Nat.mul_pos hq4_pos hcd_pos
      have heq : 1000000 * q ^ 4 * c_den = 1000000 * (q ^ 4 * c_den) := by grind
      omega
    omega
  let C_big : Nat := max (100001 * D)
    (max (1000000 * q ^ 4 * c_den) (max (2600000 * q ^ 4 * c_den) (1000000 * q ^ 4 * C)))
  refine ⟨hδ_pos, h2δ_lt, C_big, fun n π hperm => ?_⟩
  by_cases hn : n < 100000
  · have hS_le : 2 * affineDistinctCount 2 1 n π ≤ n * (n + 1) := by
      have hdist := distinctDiffCount_oddPrefix_eq n π
      unfold distinctDiffCount at hdist
      have hed := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup (allDiffs n (oddPrefix π)))
        (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
      have hlen := allDiffs_length n (oddPrefix π)
      omega
    have h1 : n * (n + 1) ≤ 100001 * n := by
      have := Nat.mul_le_mul_left n (by omega : n + 1 ≤ 100001)
      grind
    have h2 : 2 * D * affineDistinctCount 2 1 n π ≤ (100001 * D) * n := by
      have := Nat.mul_le_mul_left D (Nat.le_trans hS_le h1)
      grind
    have h3 : 100001 * D ≤ C_big := Nat.le_max_left _ _
    have h4 := Nat.mul_le_mul_right n h3
    omega
  · have hn_ge : 100000 ≤ n := by omega
    rcases odd_mesoscopic_flat_trap n p q hn_ge hp hpq π hperm with h1 | h2 | h3
    · -- Branch 1: compressed drift ≤ 1.18 n (`CNT-43`)
      have hmul := Nat.mul_le_mul_right (2 * q ^ 4 * c_den) h1
      have hL : 1000000 * affineDistinctCount 2 1 n π * (2 * q ^ 4 * c_den) =
          2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
      have hR : (499999 * (n * n) + 500000 * n) * (2 * q ^ 4 * c_den) =
          (D - 2 * (q ^ 4 * c_den)) * (n * n) + (1000000 * q ^ 4 * c_den) * n := by
        have hDsub : D - 2 * (q ^ 4 * c_den) = 999998 * q ^ 4 * c_den := by dsimp [D]; grind
        rw [hDsub]; grind
      have hδ_le : 2 * δ ≤ 2 * (q ^ 4 * c_den) := Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
      have hsub_le : D - 2 * (q ^ 4 * c_den) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
      have hlin_le : 1000000 * q ^ 4 * c_den ≤ C_big :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
      have hm2 := Nat.mul_le_mul_right n hlin_le
      omega
    · -- Branch 2: non-flat (`odd_flat_shape_stability`, `METH-32`)
      have hmul := Nat.mul_le_mul_right (200000 * c_den) h2
      have hL : 10 * q ^ 4 * affineDistinctCount 2 1 n π * (200000 * c_den) =
          2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
      have hR : ((5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) * (200000 * c_den) =
          (D - 2 * (200000 * p ^ 4 * c_den)) * (n * n) + (2600000 * q ^ 4 * c_den) * n := by
        rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_sub_right_distrib]
        dsimp [D]; grind
      have hδ_le : 2 * δ ≤ 2 * (200000 * p ^ 4 * c_den) :=
        Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
      have hsub_le : D - 2 * (200000 * p ^ 4 * c_den) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
      have hlin_le : 2600000 * q ^ 4 * c_den ≤ C_big :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
      have hm2 := Nat.mul_le_mul_right n hlin_le
      omega
    · -- Branch 3: mesoscopic flat strip (`hBolt`)
      have hb := hC n π hn_ge hperm h3
      have hmul := Nat.mul_le_mul_left (1000000 * q ^ 4) hb
      have hL : 1000000 * q ^ 4 * (2 * c_den * affineDistinctCount 2 1 n π) =
          2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
      have hR : 1000000 * q ^ 4 * ((c_den - 2 * c_num) * (n * n) + C * n) =
          (D - 2 * (1000000 * q ^ 4 * c_num)) * (n * n) + (1000000 * q ^ 4 * C) * n := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_sub_left_distrib]
        dsimp [D]; grind
      have hδ_le : 2 * δ ≤ 2 * (1000000 * q ^ 4 * c_num) :=
        Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
      have hsub_le : D - 2 * (1000000 * q ^ 4 * c_num) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
      have hlin_le : 1000000 * q ^ 4 * C ≤ C_big :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
      have hm2 := Nat.mul_le_mul_right n hlin_le
      omega

/-! ## Axiom Verification -/
#print axioms fejer_mod_upper
#print axioms fejer_binSqSum_upper_mod
#print axioms fejer_multiscale_L2_variance
#print axioms two_block_cs_int
#print axioms strict_mono_mod_flat_stability
#print axioms odd_flat_shape_stability_mod
#print axioms odd_flat_shape_stability
#print axioms almost_sidon_mod_equidistribution_split
#print axioms odd_perm_mod_equidistribution
#print axioms odd_mesoscopic_flat_trap
#print axioms flat_odd_anti_tiling_implies_below_half
#print axioms mesoscopic_flat_odd_anti_tiling_implies_below_half

end E34OddFlat

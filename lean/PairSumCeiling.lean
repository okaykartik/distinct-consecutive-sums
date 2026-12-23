/-
  PairSumCeiling.lean — unconditional upper bounds on `E34OE.distinctSumCount` for sequences
  with constant or bounded-block consecutive pair sums (left pairing `pairL` or right pairing `pairR`).

  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.
  Imports `OEUpper` so `distinctSumCount` is the exact same S(π) as in `lean1409/Core.lean`
  and `lean_oe/OEUpper.lean`.

  Build (with `LEAN_PATH` set to this folder):
    lean -o OEUpper.olean OEUpper.lean
    lean PairSumCeiling.lean

  Zero assumptions on the values of `v : Nat → Nat` (applies identically to the odd problem
  `{3, 5, …, 2n + 1}`, Erdős #34 `{1, …, n}`, any split level `2^r v + 2^r - 1`, or any
  sequence of natural numbers; zero "pair forced at every level" hypothesis).

  Main theorems proved here (n = 2m):
    1. `const_pair_bound` (K = 1, flat constant pair sum):
         8 * S(v) ≤ 3 n² + 6 n          (S(v) / n² ≤ 3/8 + O(1/n); tight in c_odd via constant-pair-sum
         Welch permutations, BND-16 / `BundleA.odd_welch_pairs_exact`; note `523 rev O1` also hits 3/8
         as 2v + 1 but has 2 left / 4 right pair sums, so it falls under `two_pair_sums_bound`)
    2. `two_pair_sums_bound` (K = 2, ARBITRARY non-contiguous order — covers 2-step shapes AND
       alternating left pairs such as 4717's odd block):
         16 * S(v) ≤ 7 n² + 12 n        (S(v) / n² ≤ 7/16 = 0.4375 + O(1/n) < 11/24 < 1/2)
    3. `blocks_collapse_bound` (exact per-block collapse for any partition into constant-pair-sum blocks):
         2 * S(v) + ∑ len_b² ≤ 4 m² + 3 m
    4. `k_step_blocks_bound` / `k_step_blocks_bound_sub` (general K ≥ 1 contiguous blocks of any lengths):
         8 K * S(v) ≤ (4 K - 1) n² + 6 K n    (S(v) / n² ≤ 1/2 - 1/(8K) + O(1/n) < 1/2)
       Specializations: `three_step_blocks_bound` (≤ 11/24, unconditional), `four_step_blocks_bound` (≤ 15/32).
    5. `single_stretch_bound` (one constant-pair-sum stretch of h pairs anywhere inside an arbitrary sequence):
         2 * S(v) + h² ≤ 4 m² + 2 m + h
    6. Right-pairing (`pairR`) counterparts via `distinctSumCount_shift_pairR`:
         `const_pairR_bound`, `two_pairR_sums_bound`, `k_step_blocksR_bound`.
    7. Flat-half + K-step staircase ceilings (`flat_half_k_steps_bound`, `flat_half_k_steps_bound_sub`,
       `flat_half_any_other_bound`): for ANY arrangement (n = 4h) containing one flat half of h constant
       left pairs (e.g. the odd block) and K other constant-pair-sum blocks (in any order, any lengths),
         32 K * S(v) ≤ (15 K - 1) n² + 24 K n   (S(v) / n² ≤ 15/32 - 1/(32K) + O(1/n) ≤ 15/32 = 0.46875)
       Specializes to 7/16 (K=1), 29/64 (K=2), 11/24 (K=3), 59/128 (K=4), 37/80 (K=5), and 15/32 (K=∞).
    8. Six-colouring `3:1 (mod 2) × 7:4:1 (mod 3)` theorems (`mod6_minor_always_1_32`,
       `mod6_741_cap_le_7_16`, `mod6_741_cap_eq_7_16_iff`, `mod6_741_slack_vs_211`, matching FAM-129):
       including class 3 mod 6 (target 24/288), the minor mod-2 colour always has 1/32 of runs,
       the cap is always ≤ 7/16, and ONLY ONE of the 7 valid splits reaches 7/16 (`E=(4,4,1)/O=(3,0,0)`,
       with zero slack in {2,4} and 3 mod 6); `E=(5,3,1)/O=(2,1,0)` caps at 31/72 (class 3 = 26 > 24),
       and the remaining five at 61/144, 61/144, 5/12, 55/144, 3/8 (vs. 3:1 × 2:1:1 with 1/48 slack).
    9. Stacked K-step continuum cap arithmetic (`stacked_cap_values`, `split_odd_cap_drop`):
       3/8 + (1/48)(1 - 1/K²) = (19 K² - 1)/(48 K²) matches stacked 1..K| for K = 1..6 (limit 19/48),
       while split layouts 1 3 4|2, 1 3 4 5|2, 1 3 4 5 6|2 drop cap_O strictly below 3/16.

  Note on scope: as K grows without a flat half, 1/2 - 1/(8K) → 1/2, so constant-pair-sum collapse alone
  does NOT prove c_odd < 1/2 for all permutations in S_n (indeed `odd_open_chain`, BND-21, achieves
  127/288 ≈ 0.44097 > 7/16 by using n/2 distinct pair sums).
-/
import OEUpper

set_option autoImplicit false

namespace E34PairCeiling

open E34OE

/-! ## 1. Pairings and the L₁ (even-to-even) decomposition -/

/-- Left pair sums: v(0)+v(1), v(2)+v(3), … -/
def pairL (v : Nat → Nat) (i : Nat) : Nat := v (2 * i) + v (2 * i + 1)

/-- Right pair sums: v(1)+v(2), v(3)+v(4), … -/
def pairR (v : Nat → Nat) (i : Nat) : Nat := v (2 * i + 1) + v (2 * i + 2)

theorem rangeSum_two_mul (v : Nat → Nat) (i : Nat) :
    ∀ k, rangeSum v (2 * i) (2 * k) = rangeSum (pairL v) i k
  | 0 => rfl
  | k + 1 => by
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e, rangeSum, rangeSum, rangeSum_two_mul v i k, rangeSum]
    simp only [pairL]
    have h1 : 2 * i + 2 * k = 2 * (i + k) := by omega
    have h2 : 2 * i + (2 * k + 1) = 2 * (i + k) + 1 := by omega
    rw [h1, h2]
    omega

theorem segSum_ee (v : Nat → Nat) (i ℓ : Nat) :
    segSum v (2 * i) (2 * i + (2 * ℓ + 1)) = rangeSum (pairL v) i (ℓ + 1) := by
  unfold segSum
  have e : 2 * i + (2 * ℓ + 1) + 1 - 2 * i = 2 * (ℓ + 1) := by omega
  rw [e, rangeSum_two_mul]

/-- All L₁ (even-to-even) run sums on 0 .. 2m - 1. -/
def eeSums (m : Nat) (v : Nat → Nat) : List Nat :=
  (List.range m).flatMap fun i =>
    (List.range (m - i)).map fun ℓ => rangeSum (pairL v) i (ℓ + 1)

/-- All runs on 0 .. 2m - 1 other than L₁ (even-to-even) runs. -/
def nonEESums (m : Nat) (v : Nat → Nat) : List Nat :=
  (List.range m).flatMap fun i =>
    ((List.range (m - i)).map fun k => segSum v (2 * i) (2 * i + 2 * k)) ++
    ((List.range (2 * (m - i) - 1)).map fun d => segSum v (2 * i + 1) (2 * i + 1 + d))

theorem mem_allConsecSums_split (m : Nat) (v : Nat → Nat) (s : Nat)
    (hs : s ∈ allConsecSums (2 * m) v) : s ∈ eeSums m v ∨ s ∈ nonEESums m v := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (2 * m) v s hs
  rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
    · right
      simp only [nonEESums, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
      refine ⟨u / 2, by omega, Or.inl ⟨d / 2, by omega, ?_⟩⟩
      have h1 : 2 * (u / 2) = u := by omega
      have h2 : 2 * (d / 2) = d := by omega
      rw [h1, h2]
    · left
      simp only [eeSums, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨u / 2, by omega, d / 2, by omega, ?_⟩
      have h1 : 2 * (u / 2) = u := by omega
      have h2 : 2 * (d / 2) + 1 = d := by omega
      rw [← segSum_ee, h1, h2]
  · right
    simp only [nonEESums, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
    refine ⟨u / 2, by omega, Or.inr ⟨d, by omega, ?_⟩⟩
    have h1 : 2 * (u / 2) + 1 = u := by omega
    rw [h1]

theorem sumTo_congr {f g : Nat → Nat} : ∀ N, (∀ i, i < N → f i = g i) → sumTo f N = sumTo g N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr N (fun i hi => h i (by omega)), h N (by omega)]

theorem sumTo_shift (f : Nat → Nat) : ∀ N, sumTo f (N + 1) = f 0 + sumTo (fun i => f (i + 1)) N
  | 0 => by simp [sumTo]
  | N + 1 => by
    have ih := sumTo_shift f N
    simp only [sumTo] at ih ⊢
    omega

theorem length_flatMap_range {α : Type} (f : Nat → List α) (N : Nat) :
    ((List.range N).flatMap f).length = sumTo (fun i => (f i).length) N := by
  rw [List.length_flatMap, sum_map_range]

theorem sumTo_nonEE : ∀ m, 2 * sumTo (fun i => (m - i) + (2 * (m - i) - 1)) m = 3 * (m * m) + m
  | 0 => by simp [sumTo]
  | m + 1 => by
    rw [sumTo_shift]
    have hcongr : sumTo (fun i => (m + 1 - (i + 1)) + (2 * (m + 1 - (i + 1)) - 1)) m =
        sumTo (fun i => (m - i) + (2 * (m - i) - 1)) m :=
      sumTo_congr m (fun i _ => by omega)
    rw [hcongr]
    have ih := sumTo_nonEE m
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hsq]
    omega

theorem length_nonEESums (m : Nat) (v : Nat → Nat) :
    2 * (nonEESums m v).length = 3 * (m * m) + m := by
  unfold nonEESums
  rw [length_flatMap_range]
  have hcongr : sumTo (fun i =>
      (((List.range (m - i)).map fun k => segSum v (2 * i) (2 * i + 2 * k)) ++
       ((List.range (2 * (m - i) - 1)).map fun d => segSum v (2 * i + 1) (2 * i + 1 + d))).length) m =
      sumTo (fun i => (m - i) + (2 * (m - i) - 1)) m :=
    sumTo_congr m (fun i _ => by simp)
  rw [hcongr, sumTo_nonEE]

/-- Master L₁ decomposition lemma: if a list `L` contains every even-to-even run sum of `v`
    on `0 .. 2m - 1`, then `2 * S(v) ≤ 2 * L.length + 3 m² + m`. -/
theorem split_ee_bound (m : Nat) (v : Nat → Nat) (L : List Nat)
    (hL : ∀ i ℓ, i < m → ℓ < m - i → rangeSum (pairL v) i (ℓ + 1) ∈ L) :
    2 * distinctSumCount (2 * m) v ≤ 2 * L.length + (3 * (m * m) + m) := by
  have hsub : ∀ x ∈ (allConsecSums (2 * m) v).eraseDups, x ∈ L ++ nonEESums m v := by
    intro x hx
    have hmem : x ∈ allConsecSums (2 * m) v := List.mem_eraseDups.mp hx
    rw [List.mem_append]
    rcases mem_allConsecSums_split m v x hmem with hee | hne
    · left
      simp only [eeSums, List.mem_flatMap, List.mem_map, List.mem_range] at hee
      obtain ⟨i, hi, ℓ, hℓ, rfl⟩ := hee
      exact hL i ℓ hi hℓ
    · exact Or.inr hne
  have hle : distinctSumCount (2 * m) v ≤ (L ++ nonEESums m v).length :=
    length_le_of_nodup_subset (nodup_eraseDups _) hsub
  rw [List.length_append] at hle
  have hlen := length_nonEESums m v
  omega

/-! ## 2. Theorem 1: Constant pair sum (K = 1, unconditional ≤ 3/8) -/

theorem rangeSum_const (w : Nat → Nat) (i C : Nat) :
    ∀ k, (∀ t, t < k → w (i + t) = C) → rangeSum w i k = k * C
  | 0, _ => by simp [rangeSum]
  | k + 1, h => by
    rw [rangeSum, rangeSum_const w i C k (fun t ht => h t (by omega)), h k (by omega)]
    rw [Nat.add_mul, Nat.one_mul]

/-- Unconditional 3/8 ceiling for any sequence with constant left pair sums.
    Tight in `c_odd` (attained by `523 rev O1`). -/
theorem const_pair_bound (m : Nat) (v : Nat → Nat) (C : Nat)
    (h : ∀ i, i < m → pairL v i = C) :
    8 * distinctSumCount (2 * m) v ≤ 3 * ((2 * m) * (2 * m)) + 6 * (2 * m) := by
  let L : List Nat := (List.range m).map fun ℓ => (ℓ + 1) * C
  have hcov : ∀ i ℓ, i < m → ℓ < m - i → rangeSum (pairL v) i (ℓ + 1) ∈ L := by
    intro i ℓ hi hℓ
    simp only [L, List.mem_map, List.mem_range]
    refine ⟨ℓ, by omega, ?_⟩
    exact (rangeSum_const (pairL v) i C (ℓ + 1) (fun t ht => h (i + t) (by omega))).symm
  have hS := split_ee_bound m v L hcov
  have hlen : L.length = m := by simp [L]
  rw [hlen] at hS
  have hsq : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
  rw [hsq]
  omega

/-! ## 3. Theorem 2: Two pair sums in ARBITRARY non-contiguous order (unconditional ≤ 7/16) -/

theorem rangeSum_two_vals (w : Nat → Nat) (i C₁ C₂ : Nat) :
    ∀ r, (∀ t, t < r → w (i + t) = C₁ ∨ w (i + t) = C₂) →
      ∃ k, k ≤ r ∧ rangeSum w i r = k * C₁ + (r - k) * C₂
  | 0, _ => ⟨0, Nat.le_refl 0, by simp [rangeSum]⟩
  | r + 1, h => by
    obtain ⟨k, hkr, heq⟩ := rangeSum_two_vals w i C₁ C₂ r (fun t ht => h t (by omega))
    rcases h r (by omega) with h1 | h2
    · refine ⟨k + 1, by omega, ?_⟩
      rw [rangeSum, heq, h1]
      have e1 : r + 1 - (k + 1) = r - k := by omega
      rw [e1, Nat.add_mul k 1 C₁, Nat.one_mul]
      omega
    · refine ⟨k, by omega, ?_⟩
      rw [rangeSum, heq, h2]
      have e1 : r + 1 - k = (r - k) + 1 := by omega
      rw [e1, Nat.add_mul (r - k) 1 C₂, Nat.one_mul]
      omega

/-- For pair-length `r = ℓ + 1`, take whichever covering set is smaller:
    the `r + 1` combinations `k*C₁ + (r - k)*C₂` or the `m + 1 - r` actual runs. -/
def twoCoverLen (m : Nat) (v : Nat → Nat) (C₁ C₂ : Nat) (ℓ : Nat) : List Nat :=
  let r := ℓ + 1
  if r + 1 ≤ m + 1 - r then
    (List.range (r + 1)).map fun k => k * C₁ + (r - k) * C₂
  else
    (List.range (m + 1 - r)).map fun i => rangeSum (pairL v) i r

def twoCover (m : Nat) (v : Nat → Nat) (C₁ C₂ : Nat) : List Nat :=
  (List.range m).flatMap (twoCoverLen m v C₁ C₂)

theorem length_twoCoverLen (m : Nat) (v : Nat → Nat) (C₁ C₂ : Nat) (ℓ : Nat) :
    (twoCoverLen m v C₁ C₂ ℓ).length = min (ℓ + 2) (m - ℓ) := by
  unfold twoCoverLen
  dsimp only
  split <;> simp <;> omega

def minSum (m : Nat) : Nat := sumTo (fun ℓ => min (ℓ + 2) (m - ℓ)) m

theorem sumTo_add_const (f : Nat → Nat) (c : Nat) :
    ∀ N, sumTo (fun i => f i + c) N = sumTo f N + N * c
  | 0 => by simp [sumTo]
  | N + 1 => by
    simp only [sumTo, sumTo_add_const f c N, Nat.add_mul, Nat.one_mul]
    omega

theorem minSum_step2 (m : Nat) : minSum (m + 2) = minSum m + m + 3 := by
  unfold minSum
  rw [sumTo_shift]
  have h0 : min (0 + 2) (m + 2 - 0) = 2 := by omega
  rw [h0]
  simp only [sumTo]
  have hlast : min (m + 1 + 2) (m + 2 - (m + 1)) = 1 := by omega
  rw [hlast]
  have hmid : sumTo (fun i => min (i + 1 + 2) (m + 2 - (i + 1))) m =
      sumTo (fun i => min (i + 2) (m - i) + 1) m :=
    sumTo_congr m (fun i hi => by omega)
  rw [hmid, sumTo_add_const, Nat.mul_one]
  omega

theorem four_minSum_le : ∀ m, 4 * minSum m ≤ m * m + 4 * m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih := four_minSum_le m
    rw [minSum_step2]
    have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hsq]
    omega

/-- Unconditional 7/16 ceiling for ANY sequence whose left pair sums take at most two values
    `{C₁, C₂}` in ANY order (contiguous, alternating as in 4717, interleaved, or arbitrary).
    Strictly sharper than the conditional 11/24 bound, with zero conditional hypotheses. -/
theorem two_pair_sums_bound (m : Nat) (v : Nat → Nat) (C₁ C₂ : Nat)
    (h : ∀ i, i < m → pairL v i = C₁ ∨ pairL v i = C₂) :
    16 * distinctSumCount (2 * m) v ≤ 7 * ((2 * m) * (2 * m)) + 12 * (2 * m) := by
  have hcov : ∀ i ℓ, i < m → ℓ < m - i → rangeSum (pairL v) i (ℓ + 1) ∈ twoCover m v C₁ C₂ := by
    intro i ℓ hi hℓ
    simp only [twoCover, List.mem_flatMap, List.mem_range]
    refine ⟨ℓ, by omega, ?_⟩
    unfold twoCoverLen
    dsimp only
    split
    · simp only [List.mem_map, List.mem_range]
      obtain ⟨k, hk, heq⟩ := rangeSum_two_vals (pairL v) i C₁ C₂ (ℓ + 1) (fun t ht => h (i + t) (by omega))
      exact ⟨k, by omega, heq.symm⟩
    · simp only [List.mem_map, List.mem_range]
      exact ⟨i, by omega, rfl⟩
  have hS := split_ee_bound m v (twoCover m v C₁ C₂) hcov
  have hlen : (twoCover m v C₁ C₂).length = minSum m := by
    unfold twoCover minSum
    rw [length_flatMap_range]
    exact sumTo_congr m (fun ℓ _ => length_twoCoverLen m v C₁ C₂ ℓ)
  rw [hlen] at hS
  have hms := four_minSum_le m
  have hsq : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
  rw [hsq]
  omega

/-! ## 4. Theorem 3: General K-step contiguous constant-pair-sum blocks (unconditional ≤ 1/2 − 1/(8K)) -/

def sumLen : List (Nat × Nat) → Nat
  | [] => 0
  | (len, _) :: rest => len + sumLen rest

def sumSq : List (Nat × Nat) → Nat
  | [] => 0
  | (len, _) :: rest => len * len + sumSq rest

/-- `HasConstBlocks v offset bs` says the left pairs starting at `offset` split into contiguous
    blocks `(len, C)` in `bs`, where block `(len, C)` has constant left pair sum `C`. -/
def HasConstBlocks (v : Nat → Nat) (offset : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (len, C) :: rest =>
    (∀ k, k < len → pairL v (offset + k) = C) ∧ HasConstBlocks v (offset + len) rest

/-- Covering list for all L₁ runs within `bs`:
    inside each block of length `len`, keep only the `len` multiples `(r+1)*C`;
    between blocks, keep all crossing L₁ runs. -/
def blocksCover (v : Nat → Nat) (offset : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (len, C) :: rest =>
    ((List.range len).map fun r => (r + 1) * C) ++
    ((List.range len).flatMap fun a =>
      (List.range (sumLen rest)).map fun b =>
        rangeSum (pairL v) (offset + a) ((len - a) + (b + 1))) ++
    blocksCover v (offset + len) rest

theorem sumTo_const (c : Nat) : ∀ n, sumTo (fun _ => c) n = n * c
  | 0 => by simp [sumTo]
  | n + 1 => by simp only [sumTo, sumTo_const c n, Nat.add_mul, Nat.one_mul]

theorem length_blocksCover (v : Nat → Nat) :
    ∀ (bs : List (Nat × Nat)) (offset : Nat),
      2 * (blocksCover v offset bs).length + sumSq bs = sumLen bs * sumLen bs + 2 * sumLen bs
  | [], _ => by simp [blocksCover, sumSq, sumLen]
  | (len, C) :: rest, offset => by
    have ih := length_blocksCover v rest (offset + len)
    simp only [blocksCover, List.length_append, List.length_map, List.length_range, sumSq, sumLen]
    have hcross :
        ((List.range len).flatMap fun a =>
          (List.range (sumLen rest)).map fun b =>
            rangeSum (pairL v) (offset + a) ((len - a) + (b + 1))).length =
        len * sumLen rest := by
      rw [length_flatMap_range, ← sumTo_const (sumLen rest) len]
      exact sumTo_congr len (fun _ _ => by simp)
    rw [hcross]
    have hsq : (len + sumLen rest) * (len + sumLen rest) =
        len * len + 2 * (len * sumLen rest) + sumLen rest * sumLen rest := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hc := Nat.mul_comm (sumLen rest) len
      omega
    rw [hsq]
    omega

theorem mem_blocksCover (v : Nat → Nat) :
    ∀ (bs : List (Nat × Nat)) (offset a ℓ : Nat),
      HasConstBlocks v offset bs → a < sumLen bs → ℓ < sumLen bs - a →
      rangeSum (pairL v) (offset + a) (ℓ + 1) ∈ blocksCover v offset bs
  | [], _, _, _, _, ha, _ => by simp [sumLen] at ha
  | (len, C) :: rest, offset, a, ℓ, ⟨hblk, hrest⟩, ha, hℓ => by
    simp only [sumLen] at ha hℓ
    simp only [blocksCover, List.mem_append]
    by_cases hal : a < len
    · by_cases hend : a + (ℓ + 1) ≤ len
      · left; left
        simp only [List.mem_map, List.mem_range]
        refine ⟨ℓ, by omega, ?_⟩
        have hval := rangeSum_const (pairL v) (offset + a) C (ℓ + 1) (fun t ht => by
          have e : offset + a + t = offset + (a + t) := by omega
          rw [e]; exact hblk (a + t) (by omega))
        exact hval.symm
      · left; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨a, hal, a + ℓ - len, by omega, ?_⟩
        have e : len - a + (a + ℓ - len + 1) = ℓ + 1 := by omega
        rw [e]
    · right
      have hrec := mem_blocksCover v rest (offset + len) (a - len) ℓ hrest (by omega) (by omega)
      have e : offset + len + (a - len) = offset + a := by omega
      rw [e] at hrec
      exact hrec

/-- Exact per-block collapse inequality: zero slack on every partition into constant-pair-sum blocks. -/
theorem blocks_collapse_bound (v : Nat → Nat) (bs : List (Nat × Nat))
    (h : HasConstBlocks v 0 bs) :
    2 * distinctSumCount (2 * sumLen bs) v + sumSq bs ≤
      4 * (sumLen bs * sumLen bs) + 3 * sumLen bs := by
  have hcov : ∀ i ℓ, i < sumLen bs → ℓ < sumLen bs - i →
      rangeSum (pairL v) i (ℓ + 1) ∈ blocksCover v 0 bs := by
    intro i ℓ hi hℓ
    have hm := mem_blocksCover v bs 0 i ℓ h hi hℓ
    simpa [Nat.zero_add] using hm
  have hS := split_ee_bound (sumLen bs) v (blocksCover v 0 bs) hcov
  have hlen := length_blocksCover v bs 0
  omega

theorem two_mul_sumLen_le (a : Nat) :
    ∀ bs : List (Nat × Nat), 2 * (a * sumLen bs) ≤ bs.length * (a * a) + sumSq bs
  | [] => by simp [sumLen, sumSq]
  | (b, _) :: rest => by
    have ih := two_mul_sumLen_le a rest
    have ham := amgm a b
    simp only [sumLen, sumSq, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- Cauchy–Schwarz for block lengths: (∑ len_b)² ≤ K · ∑ len_b². -/
theorem cauchy_schwarz_blocks :
    ∀ bs : List (Nat × Nat), sumLen bs * sumLen bs ≤ bs.length * sumSq bs
  | [] => by simp [sumLen, sumSq]
  | (a, _) :: rest => by
    have ih := cauchy_schwarz_blocks rest
    have hcross := two_mul_sumLen_le a rest
    simp only [sumLen, sumSq, List.length_cons]
    have hlhs : (a + sumLen rest) * (a + sumLen rest) =
        a * a + 2 * (a * sumLen rest) + sumLen rest * sumLen rest := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hc := Nat.mul_comm (sumLen rest) a
      omega
    have hrhs : (rest.length + 1) * (a * a + sumSq rest) =
        rest.length * (a * a) + rest.length * sumSq rest + a * a + sumSq rest := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    rw [hlhs, hrhs]
    omega

theorem k_step_arith (K m S Q : Nat)
    (hcol : 2 * S + Q ≤ 4 * (m * m) + 3 * m) (hcs : m * m ≤ K * Q) :
    8 * K * S + (2 * m) * (2 * m) ≤ 4 * K * ((2 * m) * (2 * m)) + 6 * K * (2 * m) := by
  have hmul : K * (2 * S + Q) ≤ K * (4 * (m * m) + 3 * m) := Nat.mul_le_mul_left K hcol
  have e1 : K * (2 * S + Q) = 2 * (K * S) + K * Q := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc]
  have e2 : K * (4 * (m * m) + 3 * m) = 4 * (K * (m * m)) + 3 * (K * m) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 4, Nat.mul_assoc,
        ← Nat.mul_assoc K 3 m, Nat.mul_comm K 3, Nat.mul_assoc]
  rw [e1, e2] at hmul
  have e3 : 8 * K * S = 4 * (2 * (K * S)) := by
    have : 8 * K * S = 4 * 2 * (K * S) := by rw [Nat.mul_assoc 8 K S]
    rw [this, Nat.mul_assoc 4 2 (K * S)]
  have e4 : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
  have e5 : 4 * K * (4 * (m * m)) = 4 * (4 * (K * (m * m))) := by
    rw [Nat.mul_assoc 4 K (4 * (m * m)), Nat.mul_left_comm K 4 (m * m)]
  have e6 : 6 * K * (2 * m) = 4 * (3 * (K * m)) := by
    rw [Nat.mul_assoc 6 K (2 * m), Nat.mul_left_comm K 2 m, ← Nat.mul_assoc 6 2 (K * m),
        ← Nat.mul_assoc 4 3 (K * m)]
  rw [e3, e4, e5, e6]
  omega

/-- General K-step unconditional bound (no Nat subtraction):
    for any K contiguous constant-pair-sum blocks of any lengths summing to m (n = 2m),
    8K · S(v) + n² ≤ 4K · n² + 6K · n, i.e., S(v)/n² ≤ 1/2 − 1/(8K) + 3/(4n). -/
theorem k_step_blocks_bound (v : Nat → Nat) (bs : List (Nat × Nat))
    (h : HasConstBlocks v 0 bs) :
    8 * bs.length * distinctSumCount (2 * sumLen bs) v + (2 * sumLen bs) * (2 * sumLen bs) ≤
      4 * bs.length * ((2 * sumLen bs) * (2 * sumLen bs)) + 6 * bs.length * (2 * sumLen bs) :=
  k_step_arith bs.length (sumLen bs) (distinctSumCount (2 * sumLen bs) v) (sumSq bs)
    (blocks_collapse_bound v bs h) (cauchy_schwarz_blocks bs)

theorem mul_pred_add (a x : Nat) (ha : 1 ≤ a) : (a - 1) * x + x = a * x := by
  have h1 : (a - 1) * x + 1 * x = ((a - 1) + 1) * x := (Nat.add_mul (a - 1) 1 x).symm
  have h2 : (a - 1) + 1 = a := by omega
  rw [Nat.one_mul, h2] at h1
  exact h1

/-- Subtracted form for K ≥ 1: `8K * S(v) ≤ (4K - 1) n² + 6K n`. -/
theorem k_step_blocks_bound_sub (v : Nat → Nat) (bs : List (Nat × Nat))
    (hK : 1 ≤ bs.length) (h : HasConstBlocks v 0 bs) :
    8 * bs.length * distinctSumCount (2 * sumLen bs) v ≤
      (4 * bs.length - 1) * ((2 * sumLen bs) * (2 * sumLen bs)) +
        6 * bs.length * (2 * sumLen bs) := by
  have hb := k_step_blocks_bound v bs h
  have hsub := mul_pred_add (4 * bs.length) ((2 * sumLen bs) * (2 * sumLen bs)) (by omega)
  omega

/-- Concrete specialization K = 3: unconditional 11/24 ceiling (zero forced-pair hypothesis). -/
theorem three_step_blocks_bound (v : Nat → Nat) (m₁ m₂ m₃ C₁ C₂ C₃ : Nat)
    (h1 : ∀ k, k < m₁ → pairL v k = C₁)
    (h2 : ∀ k, k < m₂ → pairL v (m₁ + k) = C₂)
    (h3 : ∀ k, k < m₃ → pairL v (m₁ + m₂ + k) = C₃) :
    24 * distinctSumCount (2 * (m₁ + m₂ + m₃)) v ≤
      11 * ((2 * (m₁ + m₂ + m₃)) * (2 * (m₁ + m₂ + m₃))) + 18 * (2 * (m₁ + m₂ + m₃)) := by
  let bs : List (Nat × Nat) := [(m₁, C₁), (m₂, C₂), (m₃, C₃)]
  have hlen : sumLen bs = m₁ + m₂ + m₃ := by simp [bs, sumLen]; omega
  have hbl : HasConstBlocks v 0 bs := by
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro k hk; simpa using h1 k hk
    · intro k hk; simpa using h2 k hk
    · intro k hk; have e : 0 + m₁ + m₂ + k = m₁ + m₂ + k := by omega
      rw [e]; exact h3 k hk
  have hb := k_step_blocks_bound_sub v bs (by simp [bs]) hbl
  rw [hlen] at hb
  simpa [bs] using hb

/-- Concrete specialization K = 4: unconditional 15/32 ceiling. -/
theorem four_step_blocks_bound (v : Nat → Nat) (m₁ m₂ m₃ m₄ C₁ C₂ C₃ C₄ : Nat)
    (h1 : ∀ k, k < m₁ → pairL v k = C₁)
    (h2 : ∀ k, k < m₂ → pairL v (m₁ + k) = C₂)
    (h3 : ∀ k, k < m₃ → pairL v (m₁ + m₂ + k) = C₃)
    (h4 : ∀ k, k < m₄ → pairL v (m₁ + m₂ + m₃ + k) = C₄) :
    32 * distinctSumCount (2 * (m₁ + m₂ + m₃ + m₄)) v ≤
      15 * ((2 * (m₁ + m₂ + m₃ + m₄)) * (2 * (m₁ + m₂ + m₃ + m₄))) +
        24 * (2 * (m₁ + m₂ + m₃ + m₄)) := by
  let bs : List (Nat × Nat) := [(m₁, C₁), (m₂, C₂), (m₃, C₃), (m₄, C₄)]
  have hlen : sumLen bs = m₁ + m₂ + m₃ + m₄ := by simp [bs, sumLen]; omega
  have hbl : HasConstBlocks v 0 bs := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · intro k hk; simpa using h1 k hk
    · intro k hk; simpa using h2 k hk
    · intro k hk; have e : 0 + m₁ + m₂ + k = m₁ + m₂ + k := by omega
      rw [e]; exact h3 k hk
    · intro k hk; have e : 0 + m₁ + m₂ + m₃ + k = m₁ + m₂ + m₃ + k := by omega
      rw [e]; exact h4 k hk
  have hb := k_step_blocks_bound_sub v bs (by simp [bs]) hbl
  rw [hlen] at hb
  simpa [bs] using hb

/-! ## 5. Single constant-pair-sum stretch inside an otherwise arbitrary sequence -/

def unitBlocks (v : Nat → Nat) (offset : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (1, pairL v offset) :: unitBlocks v (offset + 1) k

theorem sumLen_unitBlocks (v : Nat → Nat) : ∀ k offset, sumLen (unitBlocks v offset k) = k
  | 0, _ => rfl
  | k + 1, offset => by simp [unitBlocks, sumLen, sumLen_unitBlocks v k (offset + 1)]; omega

theorem sumSq_unitBlocks (v : Nat → Nat) : ∀ k offset, sumSq (unitBlocks v offset k) = k
  | 0, _ => rfl
  | k + 1, offset => by simp [unitBlocks, sumSq, sumSq_unitBlocks v k (offset + 1)]; omega

theorem hasConstBlocks_unitBlocks (v : Nat → Nat) :
    ∀ k offset, HasConstBlocks v offset (unitBlocks v offset k)
  | 0, _ => trivial
  | k + 1, offset => by
    refine ⟨?_, hasConstBlocks_unitBlocks v k (offset + 1)⟩
    intro t ht
    have e : t = 0 := by omega
    subst e; simp

theorem sumLen_append (bs₁ bs₂ : List (Nat × Nat)) :
    sumLen (bs₁ ++ bs₂) = sumLen bs₁ + sumLen bs₂ := by
  induction bs₁ with
  | nil => simp [sumLen]
  | cons x rest ih =>
    rcases x with ⟨len, C⟩
    simp only [List.cons_append, sumLen, ih]
    omega

theorem sumSq_append (bs₁ bs₂ : List (Nat × Nat)) :
    sumSq (bs₁ ++ bs₂) = sumSq bs₁ + sumSq bs₂ := by
  induction bs₁ with
  | nil => simp [sumSq]
  | cons x rest ih =>
    rcases x with ⟨len, C⟩
    simp only [List.cons_append, sumSq, ih]
    omega

theorem hasConstBlocks_append (v : Nat → Nat) :
    ∀ (bs₁ bs₂ : List (Nat × Nat)) (offset : Nat),
      HasConstBlocks v offset bs₁ →
      HasConstBlocks v (offset + sumLen bs₁) bs₂ →
      HasConstBlocks v offset (bs₁ ++ bs₂)
  | [], _, _, _, h2 => by simpa [sumLen] using h2
  | (len, C) :: rest, bs₂, offset, ⟨h1, hrest⟩, h2 => by
    refine ⟨h1, ?_⟩
    apply hasConstBlocks_append v rest bs₂ (offset + len) hrest
    have e : offset + len + sumLen rest = offset + (len + sumLen rest) := by omega
    rw [e]; exact h2

/-- If a sequence of length 2m contains ANY contiguous stretch of `h` left pairs with constant sum `C`
    (with all remaining pairs completely arbitrary), then `2 * S(v) + h² ≤ 4 m² + 2 m + h`. -/
theorem single_stretch_bound (m p h : Nat) (v : Nat → Nat) (C : Nat)
    (hph : p + h ≤ m) (hc : ∀ k, k < h → pairL v (p + k) = C) :
    2 * distinctSumCount (2 * m) v + h * h ≤ 4 * (m * m) + 2 * m + h := by
  let bs := unitBlocks v 0 p ++ [(h, C)] ++ unitBlocks v (p + h) (m - p - h)
  have hlen : sumLen bs = m := by
    simp only [bs, sumLen_append, sumLen_unitBlocks, sumLen]
    omega
  have hsq : sumSq bs = p + h * h + (m - p - h) := by
    simp only [bs, sumSq_append, sumSq_unitBlocks, sumSq]
    omega
  have hbl : HasConstBlocks v 0 bs := by
    unfold bs
    apply hasConstBlocks_append
    · apply hasConstBlocks_append
      · exact hasConstBlocks_unitBlocks v p 0
      · rw [sumLen_unitBlocks, Nat.zero_add]
        exact ⟨hc, trivial⟩
    · rw [sumLen_append, sumLen_unitBlocks]
      simp only [sumLen, Nat.zero_add, Nat.add_zero]
      exact hasConstBlocks_unitBlocks v (m - p - h) (p + h)
  have hb := blocks_collapse_bound v bs hbl
  rw [hlen, hsq] at hb
  omega

/-! ## 6. Right-pairing (`pairR`) counterparts via head/tail dropping -/

def shift1 (v : Nat → Nat) (t : Nat) : Nat := v (t + 1)

theorem pairL_shift1 (v : Nat → Nat) (i : Nat) : pairL (shift1 v) i = pairR v i := rfl

theorem rangeSum_shift1 (v : Nat → Nat) (u : Nat) :
    ∀ k, rangeSum (shift1 v) u k = rangeSum v (u + 1) k
  | 0 => rfl
  | k + 1 => by
    rw [rangeSum, rangeSum, rangeSum_shift1 v u k]
    simp only [shift1]
    have e : u + k + 1 = u + 1 + k := by omega
    rw [e]

theorem segSum_shift1 (v : Nat → Nat) (u d : Nat) :
    segSum (shift1 v) u (u + d) = segSum v (u + 1) (u + 1 + d) := by
  unfold segSum
  have e1 : u + d + 1 - u = d + 1 := by omega
  have e2 : u + 1 + d + 1 - (u + 1) = d + 1 := by omega
  rw [e1, e2, rangeSum_shift1]

theorem distinctSumCount_drop_head (n : Nat) (v : Nat → Nat) :
    distinctSumCount (n + 1) v ≤ (n + 1) + distinctSumCount n (shift1 v) := by
  let headRuns : List Nat := (List.range (n + 1)).map fun d => segSum v 0 d
  have hsub : ∀ x ∈ (allConsecSums (n + 1) v).eraseDups,
      x ∈ headRuns ++ (allConsecSums n (shift1 v)).eraseDups := by
    intro x hx
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (n + 1) v x (List.mem_eraseDups.mp hx)
    rw [List.mem_append]
    cases u with
    | zero =>
      left
      simp only [headRuns, List.mem_map, List.mem_range]
      exact ⟨d, by omega, by simp⟩
    | succ u' =>
      right
      rw [List.mem_eraseDups]
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨u', by omega, d, by omega, segSum_shift1 v u' d⟩
  have hle : distinctSumCount (n + 1) v ≤ (headRuns ++ (allConsecSums n (shift1 v)).eraseDups).length :=
    length_le_of_nodup_subset (nodup_eraseDups _) hsub
  rw [List.length_append] at hle
  have hlen : headRuns.length = n + 1 := by simp [headRuns]
  unfold distinctSumCount at hle ⊢
  omega

theorem distinctSumCount_drop_tail (n : Nat) (v : Nat → Nat) :
    distinctSumCount (n + 1) v ≤ (n + 1) + distinctSumCount n v := by
  let tailRuns : List Nat := (List.range (n + 1)).map fun u => segSum v u n
  have hsub : ∀ x ∈ (allConsecSums (n + 1) v).eraseDups,
      x ∈ tailRuns ++ (allConsecSums n v).eraseDups := by
    intro x hx
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (n + 1) v x (List.mem_eraseDups.mp hx)
    rw [List.mem_append]
    by_cases he : u + d = n
    · left
      simp only [tailRuns, List.mem_map, List.mem_range]
      exact ⟨u, by omega, by rw [he]⟩
    · right
      rw [List.mem_eraseDups]
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨u, by omega, d, by omega, rfl⟩
  have hle : distinctSumCount (n + 1) v ≤ (tailRuns ++ (allConsecSums n v).eraseDups).length :=
    length_le_of_nodup_subset (nodup_eraseDups _) hsub
  rw [List.length_append] at hle
  have hlen : tailRuns.length = n + 1 := by simp [tailRuns]
  unfold distinctSumCount at hle ⊢
  omega

/-- Dropping the first and last entry maps right pairs `pairR v` on `0 .. m - 2`
    to left pairs `pairL (shift1 v)` on `0 .. m - 2`, losing at most `4m - 1` runs. -/
theorem distinctSumCount_shift_pairR (m : Nat) (hm : 1 ≤ m) (v : Nat → Nat) :
    distinctSumCount (2 * m) v ≤ 4 * m + distinctSumCount (2 * (m - 1)) (shift1 v) := by
  have e1 : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
  have h1 := distinctSumCount_drop_head (2 * (m - 1) + 1) v
  have h2 := distinctSumCount_drop_tail (2 * (m - 1)) (shift1 v)
  rw [← e1] at h1
  omega

/-- Right-pairing K = 1 (unconditional ≤ 3/8 + O(1/n)). -/
theorem const_pairR_bound (m : Nat) (v : Nat → Nat) (C : Nat)
    (h : ∀ i, i < m - 1 → pairR v i = C) :
    8 * distinctSumCount (2 * m) v ≤ 3 * ((2 * m) * (2 * m)) + 16 * (2 * m) := by
  cases m with
  | zero => simp [distinctSumCount, allConsecSums]
  | succ k =>
    have hsh := distinctSumCount_shift_pairR (k + 1) (by omega) v
    have hc := const_pair_bound k (shift1 v) C (fun i hi => by
      rw [pairL_shift1]; exact h i (by omega))
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hsh
    have e1 : (2 * k) * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
    have e2 : (2 * (k + 1)) * (2 * (k + 1)) = 4 * (k * k) + 8 * k + 4 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [e1] at hc
    rw [e2]
    omega

/-- Right-pairing K = 2 in arbitrary order (unconditional ≤ 7/16 + O(1/n)). -/
theorem two_pairR_sums_bound (m : Nat) (v : Nat → Nat) (C₁ C₂ : Nat)
    (h : ∀ i, i < m - 1 → pairR v i = C₁ ∨ pairR v i = C₂) :
    16 * distinctSumCount (2 * m) v ≤ 7 * ((2 * m) * (2 * m)) + 32 * (2 * m) := by
  cases m with
  | zero => simp [distinctSumCount, allConsecSums]
  | succ k =>
    have hsh := distinctSumCount_shift_pairR (k + 1) (by omega) v
    have hc := two_pair_sums_bound k (shift1 v) C₁ C₂ (fun i hi => by
      rw [pairL_shift1]; exact h i (by omega))
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hsh
    have e1 : (2 * k) * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
    have e2 : (2 * (k + 1)) * (2 * (k + 1)) = 4 * (k * k) + 8 * k + 4 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [e1] at hc
    rw [e2]
    omega

theorem k_stepR_arith (K r S S' : Nat)
    (hsh : S ≤ 4 * (r + 1) + S')
    (hb : 8 * K * S' + (2 * r) * (2 * r) ≤ 4 * K * ((2 * r) * (2 * r)) + 6 * K * (2 * r)) :
    8 * K * S + (2 * (r + 1)) * (2 * (r + 1)) ≤
      4 * K * ((2 * (r + 1)) * (2 * (r + 1))) + 8 * K * (2 * (r + 1)) + 8 * (r + 1) := by
  have hmul := Nat.mul_le_mul_left (8 * K) hsh
  have eA : 8 * K * (4 * (r + 1) + S') = 32 * (K * r) + 32 * K + 8 * K * S' := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have c1 : 8 * K * (4 * r) = 32 * (K * r) := by
      rw [Nat.mul_assoc 8 K (4 * r), Nat.mul_left_comm K 4 r, ← Nat.mul_assoc 8 4 (K * r)]
    have c2 : 8 * K * 4 = 32 * K := by rw [Nat.mul_comm (8 * K) 4, ← Nat.mul_assoc]
    rw [c1, c2]
  rw [eA] at hmul
  have e1 : (2 * r) * (2 * r) = 4 * (r * r) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
  have e2 : (2 * (r + 1)) * (2 * (r + 1)) = 4 * (r * r) + 8 * r + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [e1] at hb
  rw [e2]
  have eK1 : 4 * K * (4 * (r * r) + 8 * r + 4) =
      4 * K * (4 * (r * r)) + 32 * (K * r) + 16 * K := by
    rw [Nat.mul_add, Nat.mul_add]
    have c1 : 4 * K * (8 * r) = 32 * (K * r) := by
      rw [Nat.mul_assoc 4 K (8 * r), Nat.mul_left_comm K 8 r, ← Nat.mul_assoc 4 8 (K * r)]
    have c2 : 4 * K * 4 = 16 * K := by rw [Nat.mul_comm (4 * K) 4, ← Nat.mul_assoc]
    rw [c1, c2]
  have eK2 : 8 * K * (2 * (r + 1)) = 16 * (K * r) + 16 * K := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have c1 : 8 * K * (2 * r) = 16 * (K * r) := by
      rw [Nat.mul_assoc 8 K (2 * r), Nat.mul_left_comm K 2 r, ← Nat.mul_assoc 8 2 (K * r)]
    have c2 : 8 * K * 2 = 16 * K := by rw [Nat.mul_comm (8 * K) 2, ← Nat.mul_assoc]
    rw [c1, c2]
  have eK3 : 6 * K * (2 * r) = 12 * (K * r) := by
    rw [Nat.mul_assoc 6 K (2 * r), Nat.mul_left_comm K 2 r, ← Nat.mul_assoc 6 2 (K * r)]
  rw [eK3] at hb
  rw [eK1, eK2]
  omega

/-- Right-pairing K-step blocks (unconditional ≤ 1/2 − 1/(8K) + O(1/n)). -/
theorem k_step_blocksR_bound (v : Nat → Nat) (bs : List (Nat × Nat))
    (h : HasConstBlocks (shift1 v) 0 bs) :
    8 * bs.length * distinctSumCount (2 * (sumLen bs + 1)) v +
        (2 * (sumLen bs + 1)) * (2 * (sumLen bs + 1)) ≤
      4 * bs.length * ((2 * (sumLen bs + 1)) * (2 * (sumLen bs + 1))) +
        8 * bs.length * (2 * (sumLen bs + 1)) + 8 * (sumLen bs + 1) := by
  have hsh := distinctSumCount_shift_pairR (sumLen bs + 1) (by omega) v
  have hsub : sumLen bs + 1 - 1 = sumLen bs := by omega
  rw [hsub] at hsh
  exact k_stepR_arith bs.length (sumLen bs)
    (distinctSumCount (2 * (sumLen bs + 1)) v)
    (distinctSumCount (2 * sumLen bs) (shift1 v))
    hsh (k_step_blocks_bound (shift1 v) bs h)

/-! ## 7. Flat-half + K-step staircases: unconditional ceiling 15/32 − 1/(32K) ≤ 15/32 -/

theorem flat_half_arith (K h S Q : Nat)
    (hcol : 2 * S + (h * h + Q) ≤ 4 * ((2 * h) * (2 * h)) + 3 * (2 * h))
    (hcs : h * h ≤ K * Q) :
    32 * K * S + (4 * h) * (4 * h) ≤
      15 * K * ((4 * h) * (4 * h)) + 24 * K * (4 * h) := by
  have h2sq : (2 * h) * (2 * h) = 4 * (h * h) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
  have h4sq : (4 * h) * (4 * h) = 16 * (h * h) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
  rw [h2sq] at hcol
  have hmul : K * (2 * S + (h * h + Q)) ≤ K * (16 * (h * h) + 6 * h) := by
    have h1 : 4 * (4 * (h * h)) + 3 * (2 * h) = 16 * (h * h) + 6 * h := by omega
    rw [h1] at hcol
    exact Nat.mul_le_mul_left K hcol
  have e1 : K * (2 * S + (h * h + Q)) = 2 * (K * S) + K * (h * h) + K * Q := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 2, Nat.mul_assoc, ← Nat.add_assoc]
  have e2 : K * (16 * (h * h) + 6 * h) = 16 * (K * (h * h)) + 6 * (K * h) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 16, Nat.mul_assoc,
        ← Nat.mul_assoc K 6 h, Nat.mul_comm K 6, Nat.mul_assoc]
  rw [e1, e2] at hmul
  have e3 : 32 * K * S = 16 * (2 * (K * S)) := by
    rw [Nat.mul_assoc 32 K S]
    have : 32 * (K * S) = (16 * 2) * (K * S) := rfl
    rw [this, Nat.mul_assoc 16 2 (K * S)]
  have e4 : 15 * K * (16 * (h * h)) = 16 * (15 * (K * (h * h))) := by
    rw [Nat.mul_assoc 15 K (16 * (h * h)), Nat.mul_left_comm K 16 (h * h),
        ← Nat.mul_assoc 15 16 (K * (h * h)), ← Nat.mul_assoc 16 15 (K * (h * h))]
  have e5 : 24 * K * (4 * h) = 16 * (6 * (K * h)) := by
    rw [Nat.mul_assoc 24 K (4 * h), Nat.mul_left_comm K 4 h,
        ← Nat.mul_assoc 24 4 (K * h), ← Nat.mul_assoc 16 6 (K * h)]
  rw [h4sq, e3, e4, e5]
  omega

/-- Any arrangement of length n = 4h consisting of even steps `before` (constant pair sums),
    a flat half of `h` pairs of sum `C_odd`, and even steps `after` (total length `h` pairs
    across `K = before.length + after.length` blocks, of ANY lengths and in ANY order) satisfies:
      32 K · S(v) + n² ≤ 15 K · n² + 24 K · n,
    i.e., S(v)/n² ≤ 15/32 − 1/(32K) + 3/(4n). -/
theorem flat_half_k_steps_bound (v : Nat → Nat) (before after : List (Nat × Nat))
    (h C_odd : Nat)
    (hlen : sumLen before + sumLen after = h)
    (hbl : HasConstBlocks v 0 (before ++ [(h, C_odd)] ++ after)) :
    let K := before.length + after.length
    32 * K * distinctSumCount (4 * h) v + (4 * h) * (4 * h) ≤
      15 * K * ((4 * h) * (4 * h)) + 24 * K * (4 * h) := by
  intro K
  let bs := before ++ [(h, C_odd)] ++ after
  have hsumL : sumLen bs = 2 * h := by
    simp only [bs, sumLen_append, sumLen]
    omega
  have hsumQ : sumSq bs = h * h + sumSq (before ++ after) := by
    simp only [bs, sumSq_append, sumSq]
    omega
  have hcol := blocks_collapse_bound v bs hbl
  have he4 : 2 * sumLen bs = 4 * h := by omega
  rw [he4, hsumL, hsumQ] at hcol
  have hcs := cauchy_schwarz_blocks (before ++ after)
  have hlenBA : sumLen (before ++ after) = h := by rw [sumLen_append]; exact hlen
  have hK : (before ++ after).length = K := List.length_append
  rw [hlenBA, hK] at hcs
  exact flat_half_arith K h (distinctSumCount (4 * h) v) (sumSq (before ++ after)) hcol hcs

/-- Subtracted form for K ≥ 1: `32 K * S(v) ≤ (15 K - 1) n² + 24 K n`.
    Specializes to 7/16 (K=1), 29/64 (K=2), 11/24 (K=3), 59/128 (K=4), 37/80 (K=5). -/
theorem flat_half_k_steps_bound_sub (v : Nat → Nat) (before after : List (Nat × Nat))
    (h C_odd : Nat)
    (hK : 1 ≤ before.length + after.length)
    (hlen : sumLen before + sumLen after = h)
    (hbl : HasConstBlocks v 0 (before ++ [(h, C_odd)] ++ after)) :
    32 * (before.length + after.length) * distinctSumCount (4 * h) v ≤
      (15 * (before.length + after.length) - 1) * ((4 * h) * (4 * h)) +
        24 * (before.length + after.length) * (4 * h) := by
  have hb := flat_half_k_steps_bound v before after h C_odd hlen hbl
  dsimp only at hb
  have hsub := mul_pred_add (15 * (before.length + after.length)) ((4 * h) * (4 * h)) (by omega)
  omega

/-- Limit K = ∞: ANY sequence of length n = 4h with ONE contiguous flat half of `h` left pairs
    of constant sum `C` (at any position `p ≤ h`), and the remaining half completely arbitrary,
    still satisfies `32 * S(v) ≤ 15 n² + 20 n` (asymptotic cap 15/32 = 0.46875 < 1/2). -/
theorem flat_half_any_other_bound (h p : Nat) (v : Nat → Nat) (C : Nat)
    (hp : p ≤ h) (hc : ∀ k, k < h → pairL v (p + k) = C) :
    32 * distinctSumCount (4 * h) v ≤ 15 * ((4 * h) * (4 * h)) + 20 * (4 * h) := by
  have hs := single_stretch_bound (2 * h) p h v C (by omega) hc
  have e1 : 2 * (2 * h) = 4 * h := by omega
  have e2 : (2 * h) * (2 * h) = 4 * (h * h) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
  have e3 : (4 * h) * (4 * h) = 16 * (h * h) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
  rw [e1, e2] at hs
  rw [e3]
  omega

/-! ## 8. Six-colouring `3:1 (mod 2) × 7:4:1 (mod 3)` theorems (fixing PR #99) -/

/-- Whenever the minor mod-2 colour holds 1/4 = 3/12 of the prefix sums (a + b + c = 3 in 12ths),
    its internal OO runs are identically 9/288 = 1/32 regardless of how they split modulo 3:
    `(a² + b² + c²)/288` land in 0 mod 6 and `2(ab + bc + ca)/288` in {2, 4} mod 6. -/
theorem mod6_minor_always_1_32 (a b c : Nat) (h : a + b + c = 3) :
    (a + b + c) * (a + b + c) = 9 ∧
    (a * a + b * b + c * c) + 2 * (a * b + b * c + c * a) = 9 ∧
    9 * 32 = 288 := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  omega

/-- For a 6-colour point table in 12ths with mod-2 marginals (9, 3) = 3:1 and mod-3 marginals
    (7, 4, 1) = 7:4:1, writing O = (a, b, c) (with a + b + c = 3, c ≤ 1) and E = (7 - a, 4 - b, 1 - c):
    `s2_741 a b c` is the numerator over 288 of the 0 mod 6 runs, and `c3_741 a b c` is the
    numerator over 288 of the 3 mod 6 runs (opposite parity, same residue mod 3; cf. FAM-129). -/
def s2_741 (a b c : Nat) : Nat :=
  (7 - a) * (7 - a) + (4 - b) * (4 - b) + (1 - c) * (1 - c) + a * a + b * b + c * c

def c3_741 (a b c : Nat) : Nat :=
  2 * ((7 - a) * a + (4 - b) * b + (1 - c) * c)

/-- Total even runs are (9² + 3²)/288 = 90/288; total odd runs are 2·9·3/288 = 54/288;
    targets are 24/288 in 0 mod 6, 48/288 in {2, 4} mod 6, 24/288 in 3 mod 6, 48/288 in {1, 5} mod 6.
    `cap288_741 a b c` is the full 6-colour counting cap in 288ths (7/16 = 126/288). -/
def cap288_741 (a b c : Nat) : Nat :=
  min (s2_741 a b c) 24 + min (90 - s2_741 a b c) 48 +
  min (c3_741 a b c) 24 + min (54 - c3_741 a b c) 48

/-- Every 3:1 × 7:4:1 6-colour table has counting cap at most 7/16 = 126/288. -/
theorem mod6_741_cap_le_7_16 (a b c : Nat) :
    cap288_741 a b c ≤ 126 := by
  unfold cap288_741 s2_741 c3_741
  omega

/-- Exact uniqueness theorem (matching FAM-129): among all 7 valid 3:1 × 7:4:1 splits,
    ONLY ONE reaches the 7/16 cap: `O = (3, 0, 0), E = (4, 4, 1)` (with zero slack in {2, 4} and 3 mod 6).
    All six other splits drop strictly below 7/16 (including `(5, 3, 1)/(2, 1, 0)` at 31/72 = 124/288
    because class 3 mod 6 has 26 > 24). -/
theorem mod6_741_cap_eq_7_16_iff (a b c : Nat) (hsum : a + b + c = 3) (hc : c ≤ 1) :
    cap288_741 a b c = 126 ↔ a = 3 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc' with rfl | rfl <;>
  first | omega | (simp [cap288_741, s2_741, c3_741])

/-- Complete exact values of all 7 valid 3:1 × 7:4:1 splits vs. 3:1 × 2:1:1 (`E=(5,2,2), O=(1,1,1)`
    and `E=(3,3,3), O=(3,0,0)`): the unique 7/16 split `(4, 4, 1)/(3, 0, 0)` has zero slack in both
    {2, 4} mod 6 and 3 mod 6, `(5, 3, 1)/(2, 1, 0)` drops to 124/288 = 31/72 (c3 = 26 > 24),
    and 3:1 × 2:1:1 keeps 6/288 = 1/48 slack in {2, 4} mod 6 with c3 = 18 ≤ 24. -/
theorem mod6_741_slack_vs_211 :
    -- The unique 7/16-cap split of 3:1 × 7:4:1: E=(4,4,1), O=(3,0,0) (zero slack in c24 and c3):
    (s2_741 3 0 0 = 42 ∧ 90 - s2_741 3 0 0 = 48 ∧ c3_741 3 0 0 = 24 ∧ cap288_741 3 0 0 = 126) ∧
    -- E=(5,3,1), O=(2,1,0): c3 = 26 > 24 drops cap to 124/288 = 31/72:
    (s2_741 2 1 0 = 40 ∧ c3_741 2 1 0 = 26 ∧ cap288_741 2 1 0 = 124 ∧ 124 * 72 = 31 * 288) ∧
    -- The remaining five splits (61/144, 61/144, 5/12, 55/144, 3/8):
    (cap288_741 2 0 1 = 122 ∧ cap288_741 1 2 0 = 122 ∧ cap288_741 1 1 1 = 120 ∧
     cap288_741 0 2 1 = 110 ∧ cap288_741 0 3 0 = 108) ∧
    -- Comparison: 3:1 × 2:1:1 (plain 2-step E=(5,2,2), O=(1,1,1) and E=(3,3,3), O=(3,0,0)):
    (5 * 5 + 2 * 2 + 2 * 2 + 1 * 1 + 1 * 1 + 1 * 1 = 36 ∧
     2 * (5 * 1 + 2 * 1 + 2 * 1) = 18 ∧
     3 * 3 + 3 * 3 + 3 * 3 + 3 * 3 + 0 * 0 + 0 * 0 = 36 ∧
     2 * (3 * 3 + 3 * 0 + 3 * 0) = 18 ∧
     90 - 36 - 48 = 6 ∧ 6 * 48 = 288 ∧ 126 * 16 = 7 * 288) := by
  decide

/-! ## 9. Stacked K-step continuum cap closed form & K ≥ 4 split odd-cap drop -/

/-- Stacked 1 2 … K | continuum cap equals 3/8 + (1/48)(1 − 1/K²) = (19 K² − 1)/(48 K²) → 19/48,
    matching K = 1..6 (3/8, 25/64, 85/216, 101/256, 79/200, 683/1728). -/
theorem stacked_cap_values :
    (19 * 1 * 1 - 1) * 8 = 3 * (48 * 1 * 1) ∧
    (19 * 2 * 2 - 1) * 64 = 25 * (48 * 2 * 2) ∧
    (19 * 3 * 3 - 1) * 216 = 85 * (48 * 3 * 3) ∧
    (19 * 4 * 4 - 1) * 256 = 101 * (48 * 4 * 4) ∧
    (19 * 5 * 5 - 1) * 200 = 79 * (48 * 5 * 5) ∧
    (19 * 6 * 6 - 1) * 1728 = 683 * (48 * 6 * 6) := by
  decide

/-- For K ≥ 4, the StairCeiling optimal split layouts (1 3 4|2, 1 3 4 5|2, 1 3 4 5 6|2)
    push cap_O strictly below 3/16 (91/512, 1457/8000, 4769/25920 < 3/16), so cap(K) − 3/8
    is NOT purely an even-side gain as assumed in the 4/9 extrapolation of WORKING_THEORY §4n. -/
theorem split_odd_cap_drop :
    -- K = 4 (1 3 4|2): cap = 115/512 + 91/512 = 103/256, cap_O = 91/512 < 96/512 = 3/16
    (115 + 91 = 2 * 103 ∧ 91 * 16 < 3 * 512) ∧
    -- K = 5 (1 3 4 5|2): cap = 447/2000 + 1457/8000 = 649/1600, cap_O = 1457/8000 < 1500/8000 = 3/16
    (4 * 447 + 1457 = 5 * 649 ∧ 1457 * 16 < 3 * 8000) ∧
    -- K = 6 (1 3 4 5 6|2): cap = 2/9 + 4769/25920 = 10529/25920, cap_O = 4769/25920 < 4860/25920 = 3/16
    (2 * 2880 + 4769 = 10529 ∧ 4769 * 16 < 3 * 25920) := by
  decide

end E34PairCeiling

#print axioms E34PairCeiling.const_pair_bound
#print axioms E34PairCeiling.two_pair_sums_bound
#print axioms E34PairCeiling.blocks_collapse_bound
#print axioms E34PairCeiling.k_step_blocks_bound
#print axioms E34PairCeiling.k_step_blocks_bound_sub
#print axioms E34PairCeiling.three_step_blocks_bound
#print axioms E34PairCeiling.four_step_blocks_bound
#print axioms E34PairCeiling.single_stretch_bound
#print axioms E34PairCeiling.const_pairR_bound
#print axioms E34PairCeiling.two_pairR_sums_bound
#print axioms E34PairCeiling.k_step_blocksR_bound
#print axioms E34PairCeiling.flat_half_k_steps_bound
#print axioms E34PairCeiling.flat_half_k_steps_bound_sub
#print axioms E34PairCeiling.flat_half_any_other_bound
#print axioms E34PairCeiling.mod6_minor_always_1_32
#print axioms E34PairCeiling.mod6_741_cap_le_7_16
#print axioms E34PairCeiling.mod6_741_cap_eq_7_16_iff
#print axioms E34PairCeiling.mod6_741_slack_vs_211
#print axioms E34PairCeiling.stacked_cap_values
#print axioms E34PairCeiling.split_odd_cap_drop

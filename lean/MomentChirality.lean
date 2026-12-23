/-
MomentChirality.lean — Core Lean 4 formalization of the Universal First-Moment & Chirality Law
for 5:3 `E ‖ O_flat` / `O_flat ‖ E` permutations, exact reversal invariance on `distinctSumCount`,
`FAM-125`'s `1/32` chirality gap, and the `q`-colour / `K`-step moment identities (2026-12-16).

Init-only (no Mathlib, no `sorry`, no `native_decide`). Imports `OEUpper`, `Layouts`, and
`PairedSplitBounds` so every counting bound holds directly on `E34OE.distinctSumCount`.

Build from `erdos34_research/lean_oe`:
  LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean && \
  LEAN_PATH=. lean -o Layouts.olean Layouts.lean && \
  LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean && \
  LEAN_PATH=. lean MomentChirality.lean

Proved results (`CNT-14 ✓`, `METH-93`):
1. **Exact Summation-by-Parts First-Moment & Chirality Identities (`sumTo_rangeSum_eq_moment`,
   `rev_moment_duality`, `rev_pre_duality`):**
   For any sequence `π` of length `L`, `∑_{u < L} P(u) + ∑_{i < L} (i + 1) π(i) = L · P(L)`,
   and reversing `π` maps the normalized junction centre of mass `μ_A ↦ 1 - μ_A`.
2. **Exact Reversal Invariance on `E34OE.distinctSumCount` (`distinctSumCount_rev`):**
   For every `n` and `π : Nat → Nat`, `distinctSumCount n (revPerm n π) = distinctSumCount n π`.
3. **Universal First-Moment Ceiling (`eo_flat_first_moment_bound`):**
   For ANY `E ‖ O_flat` permutation `π` of `{1, …, 4h}` (arbitrary `E` — flat, stepped, curved, or
   unstructured):
   `4h · distinctSumCount (4h) π ≤ 20 h³ + 12 h² + ∑_{i < 2h} (i + 1) π(i)`
   (asymptotically `S/n² ≤ 5/16 + μ_A / 8`, unifying `3/8`, `25/64`, `(19K² - 1)/(48K²)`, `19/48`).
4. **Reversed-Chirality Ceilings (`of_flat_e_2step_up_23_64`, `of_flat_e_sorted_up_17_48`):**
   - Any `O_flat ‖ E_2step_up` permutation (`n = 8q`) satisfies
     `64 · distinctSumCount (8q) π ≤ 23(8q)² + 72(8q) + 32` (`23/64 = 0.359375 < 3/8`),
     deriving `FAM-125`'s `1/32 = 25/64 - 23/64` left-reach drop purely as `(2μ_A - 1)/8`.
   - Any `O_flat ‖ E_sorted_up` permutation (`n = 4h`) satisfies
     `48 · distinctSumCount (4h) π ≤ 17(4h)² + 48(4h) + 16` (`17/48 = 0.354167 < BND-29`).
5. **General `q`-Colour & `K`-Step Moment Identities
   (`q_colour_moment_identities`, `k_step_moment_matches_stacked_cap`).**
-/

import OEUpper
import Layouts
import PairedSplitBounds

open E34OE
open E34PairedSplit

namespace E34MomentChirality

/-! ## 1. Exact Summation-by-Parts First-Moment & Chirality Duality -/

/-- Exact discrete summation by parts for prefix sums:
    `∑_{u < L} P(u) + ∑_{i < L} (i + 1) · π(i) = L · P(L)`. -/
theorem sumTo_rangeSum_eq_moment (π : Nat → Nat) (L : Nat) :
    sumTo (rangeSum π 0) L + sumTo (fun i => (i + 1) * π i) L = L * rangeSum π 0 L := by
  induction L with
  | zero => simp [sumTo, rangeSum]
  | succ L ih =>
    have e1 : sumTo (rangeSum π 0) (L + 1) = sumTo (rangeSum π 0) L + rangeSum π 0 L := rfl
    have e2 : sumTo (fun i => (i + 1) * π i) (L + 1) =
        sumTo (fun i => (i + 1) * π i) L + (L + 1) * π L := rfl
    have e3 : rangeSum π 0 (L + 1) = rangeSum π 0 L + π L := by
      simp [rangeSum]
    rw [e1, e2, e3, Nat.mul_add]
    have e4 : (L + 1) * rangeSum π 0 L = L * rangeSum π 0 L + rangeSum π 0 L := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [e4]
    omega

/-- Reversed sequence on `{0, …, L - 1}`. -/
def revPerm (L : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  π (L - 1 - i)

theorem rangeSum_rev (π : Nat → Nat) (n i len : Nat) (h : i + len ≤ n) :
    rangeSum (revPerm n π) i len = rangeSum π (n - i - len) len := by
  induction len with
  | zero => simp [rangeSum]
  | succ len ih =>
    have ih' := ih (by omega)
    have hstep : rangeSum (revPerm n π) i (len + 1) =
        rangeSum (revPerm n π) i len + revPerm n π (i + len) := rfl
    have hadd := rangeSum_add π (n - i - (len + 1)) 1 len
    have e1 : 1 + len = len + 1 := by omega
    have e2 : n - i - (len + 1) + 1 = n - i - len := by omega
    have e3 : n - 1 - (i + len) = n - i - (len + 1) := by omega
    rw [e1, e2] at hadd
    rw [hstep, ih', hadd]
    simp only [revPerm, rangeSum, Nat.add_zero, e3]
    omega

/-- Reversing a slice of length `L` preserves its total sum. -/
theorem rangeSum_rev_full (π : Nat → Nat) (L : Nat) :
    rangeSum (revPerm L π) 0 L = rangeSum π 0 L := by
  have h := rangeSum_rev π L 0 L (by omega)
  simpa using h

/-- Helper: `sumTo f L = sumTo (fun i => f (L - 1 - i)) L`. -/
theorem sumTo_rev (f : Nat → Nat) (L : Nat) :
    sumTo (fun i => f (L - 1 - i)) L = sumTo f L := by
  have hgen : ∀ (k : Nat) (g : Nat → Nat),
      sumTo (fun i => g (k - 1 - i)) k = sumTo g k := by
    intro k
    induction k with
    | zero => intro g; simp [sumTo]
    | succ k ih =>
      intro g
      have e1 : sumTo (fun i => g (k + 1 - 1 - i)) (k + 1) =
          sumTo (fun i => g (k + 1 - 1 - i)) k + g (k + 1 - 1 - k) := rfl
      have ez : k + 1 - 1 - k = 0 := by omega
      rw [e1, ez]
      have hshift : sumTo (fun i => g (k + 1 - 1 - i)) k =
          sumTo (fun i => g (1 + (k - 1 - i))) k := by
        apply sumTo_ext
        intro i hi
        congr 1; omega
      rw [hshift, ih (fun j => g (1 + j))]
      have hsplit := sumTo_split g 1 k
      have ec : 1 + k = k + 1 := by omega
      rw [ec] at hsplit
      rw [hsplit]
      simp [sumTo]
      omega
  exact hgen L f

/-- **Theorem 1 (Exact First-Moment Chirality Duality):**
    For any sequence `π` of length `L`,
    `M(π) + M(rev π) = (L + 1) · rangeSum π 0 L`,
    i.e., the normalized centre of mass obeys `μ(rev π) = 1 - μ(π)` identically. -/
theorem rev_moment_duality (π : Nat → Nat) (L : Nat) :
    sumTo (fun i => (i + 1) * π i) L +
      sumTo (fun i => (i + 1) * revPerm L π i) L =
    (L + 1) * rangeSum π 0 L := by
  have h1 : sumTo (fun i => (i + 1) * revPerm L π i) L =
      sumTo (fun i => (L - i) * π i) L := by
    have hrev := sumTo_rev (fun i => (L - i) * π i) L
    rw [← hrev]
    apply sumTo_ext
    intro i hi
    have e1 : L - (L - 1 - i) = i + 1 := by omega
    simp only [revPerm, e1]
  rw [h1, ← sumTo_add]
  have h2 : sumTo (fun i => (i + 1) * π i + (L - i) * π i) L =
      sumTo (fun i => (L + 1) * π i) L := by
    apply sumTo_ext
    intro i hi
    rw [← Nat.add_mul]
    congr 1; omega
  rw [h2, sumTo_mul_left]
  congr 1
  clear h1 h2
  induction L with
  | zero => simp [sumTo, rangeSum]
  | succ k ih =>
    simp [sumTo, rangeSum, ih]

/-- Prefix-sum duality corollary:
    `∑_{u < L} P_π(u) + ∑_{u < L} P_{rev π}(u) = (L - 1) · P_π(L)` for `L ≥ 1`. -/
theorem rev_pre_duality (π : Nat → Nat) (L : Nat) (hL : 1 ≤ L) :
    sumTo (rangeSum π 0) L + sumTo (rangeSum (revPerm L π) 0) L =
      (L - 1) * rangeSum π 0 L := by
  have h1 := sumTo_rangeSum_eq_moment π L
  have h2 := sumTo_rangeSum_eq_moment (revPerm L π) L
  rw [rangeSum_rev_full] at h2
  have h3 := rev_moment_duality π L
  have e : (L - 1) * rangeSum π 0 L + (L + 1) * rangeSum π 0 L =
      L * rangeSum π 0 L + L * rangeSum π 0 L := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  omega

/-! ## 2. Exact Reversal Invariance on `E34OE.distinctSumCount` -/

theorem isPerm_rev (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm n (revPerm n π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact hp.1 (n - 1 - i) (by omega)
  · intro i j hi hj heq
    have h := hp.2.1 (n - 1 - i) (n - 1 - j) (by omega) (by omega) heq
    omega
  · intro v hv1 hv2
    obtain ⟨i, hi, hpi⟩ := hp.2.2 v hv1 hv2
    refine ⟨n - 1 - i, by omega, ?_⟩
    rw [← hpi]; simp only [revPerm]; congr 1; omega

theorem allConsecSums_rev_subset (n : Nat) (π : Nat → Nat) :
    ∀ s ∈ allConsecSums n (revPerm n π), s ∈ allConsecSums n π := by
  intro s hs
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hs ⊢
  rcases hs with ⟨i, hi, d, hd, rfl⟩
  refine ⟨n - i - (d + 1), by omega, d, by omega, ?_⟩
  have e1 : n - i - (d + 1) + d + 1 - (n - i - (d + 1)) = d + 1 := by omega
  have e2 : i + d + 1 - i = d + 1 := by omega
  simp only [segSum, e1, e2]
  exact (rangeSum_rev π n i (d + 1) (by omega)).symm

theorem allConsecSums_subset_rev (n : Nat) (π : Nat → Nat) :
    ∀ s ∈ allConsecSums n π, s ∈ allConsecSums n (revPerm n π) := by
  intro s hs
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hs ⊢
  rcases hs with ⟨i, hi, d, hd, rfl⟩
  refine ⟨n - i - (d + 1), by omega, d, by omega, ?_⟩
  have e1 : n - i - (d + 1) + d + 1 - (n - i - (d + 1)) = d + 1 := by omega
  have e2 : i + d + 1 - i = d + 1 := by omega
  have e3 : n - (n - i - (d + 1)) - (d + 1) = i := by omega
  simp only [segSum, e1, e2]
  rw [rangeSum_rev π n (n - i - (d + 1)) (d + 1) (by omega), e3]

/-- **Theorem 2 (Exact Reversal Invariance on `E34OE.distinctSumCount`).**
    Reversing any length-`n` sequence preserves `distinctSumCount` identically. -/
theorem distinctSumCount_rev (n : Nat) (π : Nat → Nat) :
    distinctSumCount n (revPerm n π) = distinctSumCount n π := by
  have h1 : distinctSumCount n (revPerm n π) ≤ distinctSumCount n π := by
    unfold distinctSumCount
    apply length_le_of_nodup_subset (nodup_eraseDups _)
    intro s hs
    rw [List.mem_eraseDups] at hs ⊢
    exact allConsecSums_rev_subset n π s hs
  have h2 : distinctSumCount n π ≤ distinctSumCount n (revPerm n π) := by
    unfold distinctSumCount
    apply length_le_of_nodup_subset (nodup_eraseDups _)
    intro s hs
    rw [List.mem_eraseDups] at hs ⊢
    exact allConsecSums_subset_rev n π s hs
  omega

/-! ## 3. Universal First-Moment Ceiling for ANY `E ‖ O_flat` Permutation -/

/-- **Theorem 3 (Universal First-Moment Ceiling for `E ‖ O_flat`).**
    For ANY permutation `π` of `{1, …, 4h}` with all even entries in `0 .. 2h-1` (in ANY order!)
    and all odd entries in `2h .. 4h-1` in pairs summing to `4h`:
    `4h · distinctSumCount (4h) π ≤ 20 h³ + 12 h² + ∑_{i < 2h} (i + 1) · π(i)`
    (dividing by `64 h³ = 4h · (4h)²` yields `S/n² ≤ 5/16 + μ_A / 8 + 3/(4n)`). -/
theorem eo_flat_first_moment_bound (h : Nat) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ j, j < h → π (2 * h + 2 * j) + π (2 * h + 2 * j + 1) = 4 * h) :
    4 * h * distinctSumCount (4 * h) π ≤
      20 * (h * (h * h)) + 12 * (h * h) + sumTo (fun i => (i + 1) * π i) (2 * h) := by
  by_cases hh0 : h = 0
  · subst hh0; simp [distinctSumCount, allConsecSums, sumTo]
  · have hh : 1 ≤ h := by omega
    have hM := eo_flat_master h hh π hp heven hodd hpairO
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp heven hpairO)
    have hMom := sumTo_rangeSum_eq_moment π (2 * h)
    have hTE := eo_flat_TE_eq h π hp heven hpairO
    rw [hTE] at hMom
    have e2hTE : 2 * h * (4 * (h * h) + 2 * h) = 8 * (h * (h * h)) + 4 * (h * h) := by
      rw [Nat.mul_add]
      have a1 : 2 * h * (4 * (h * h)) = 8 * (h * (h * h)) := by
        rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
      have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2, ← Nat.mul_assoc 2 2]
      rw [a1, a2]
    rw [e2hTE] at hMom
    let Q := sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h)
    let M := sumTo (fun i => (i + 1) * π i) (2 * h)
    have h4hQ : 4 * h * Q ≤ 4 * (h * h) + M := by
      have hD' : 4 * h * Q + sumTo (rangeSum π 0) (2 * h) ≤ 8 * (h * (h * h)) + 8 * (h * h) := hD
      have hMom' : sumTo (rangeSum π 0) (2 * h) + M = 8 * (h * (h * h)) + 4 * (h * h) := hMom
      omega
    have eO : (3 * h + 1) * h = 3 * (h * h) + h := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [eO] at hM
    have hM' : distinctSumCount (4 * h) π ≤ 5 * (h * h) + 2 * h + Q := by
      change distinctSumCount (4 * h) π ≤ 3 * (h * h) + h + (2 * (h * h) + h) + Q at hM
      omega
    have hmul := Nat.mul_le_mul_left (4 * h) hM'
    have e1 : 4 * h * (5 * (h * h) + 2 * h + Q) =
        20 * (h * (h * h)) + 8 * (h * h) + 4 * h * Q := by
      rw [Nat.mul_add, Nat.mul_add]
      have b1 : 4 * h * (5 * (h * h)) = 20 * (h * (h * h)) := by
        rw [Nat.mul_assoc 4 h, Nat.mul_left_comm h 5, ← Nat.mul_assoc 4 5]
      have b2 : 4 * h * (2 * h) = 8 * (h * h) := by
        rw [Nat.mul_assoc 4 h, Nat.mul_left_comm h 2, ← Nat.mul_assoc 4 2]
      rw [b1, b2]
    rw [e1] at hmul
    change 4 * h * distinctSumCount (4 * h) π ≤ 20 * (h * (h * h)) + 12 * (h * h) + M
    omega

/-! ## 4. Reversed-Chirality Ceilings Directly on `O_flat ‖ E` -/

/-- Pair-weighted moment upper bound for a contiguous block of `m` pairs of sum `C`
    starting at index `start`. -/
theorem sumTo_moment_pairs_le (π : Nat → Nat) (start m C : Nat)
    (hpairs : ∀ j, j < m → π (start + 2 * j) + π (start + 2 * j + 1) = C) :
    sumTo (fun t => (start + t + 1) * π (start + t)) (2 * m) ≤
      (m * start + m * (m + 1)) * C := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    have ih' := ih (fun j hj => hpairs j (by omega))
    have e2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e2]
    have s1 : sumTo (fun t => (start + t + 1) * π (start + t)) (2 * m + 1 + 1) =
        sumTo (fun t => (start + t + 1) * π (start + t)) (2 * m) +
        (start + 2 * m + 1) * π (start + 2 * m) +
        (start + (2 * m + 1) + 1) * π (start + (2 * m + 1)) := by
      simp [sumTo]
    rw [s1]
    have hp := hpairs m (by omega)
    have hpair_le :
        (start + 2 * m + 1) * π (start + 2 * m) +
        (start + (2 * m + 1) + 1) * π (start + (2 * m + 1)) ≤
        (start + 2 * m + 2) * C := by
      have e3 : start + (2 * m + 1) = start + 2 * m + 1 := by omega
      rw [e3]
      have e4 : (start + 2 * m + 2) * C =
          (start + 2 * m + 2) * π (start + 2 * m) +
          (start + 2 * m + 2) * π (start + 2 * m + 1) := by
        rw [← hp, Nat.mul_add]
      have e5 : (start + 2 * m + 1) * π (start + 2 * m) ≤
          (start + 2 * m + 2) * π (start + 2 * m) :=
        Nat.mul_le_mul_right _ (by omega)
      have e6 : start + 2 * m + 1 + 1 = start + 2 * m + 2 := by omega
      rw [e6, e4]
      omega
    have hcoef : (m * start + m * (m + 1)) + (start + 2 * m + 2) =
        (m + 1) * start + (m + 1) * (m + 1 + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hrhs : ((m + 1) * start + (m + 1) * (m + 1 + 1)) * C =
        (m * start + m * (m + 1)) * C + (start + 2 * m + 2) * C := by
      rw [← hcoef, Nat.add_mul]
    rw [hrhs]
    omega

/-- **Theorem 4 (`O_flat ‖ E_2step_up` Ceiling: `23/64 = 0.359375 < 3/8`).**
    Any `O_flat ‖ E_2step_up` permutation of `{1, …, 8q}` — odd pairs of sum `8q` first,
    then rising 2-step even slices (first `2q` evens in pairs of sum `4q + 2`, last `2q` evens
    in pairs of sum `12q + 2`, any pair order/flips) — satisfies:
    `64 · distinctSumCount (8q) π ≤ 23(8q)² + 72(8q) + 32`.
    Together with `eo_flat_two_step_25_64`, this derives `FAM-125`'s exact `1/32 = 25/64 - 23/64`
    chirality gap directly from `(2 μ_A - 1) / 8` with `μ_A = 5/8`. -/
theorem of_flat_e_2step_up_23_64 (q : Nat) (π : Nat → Nat)
    (hp : IsPerm (8 * q) π)
    (hodd : ∀ i, i < 4 * q → π i % 2 = 1)
    (heven : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 0)
    (hpairO : ∀ j, j < 2 * q → π (2 * j) + π (2 * j + 1) = 8 * q)
    (hlo : ∀ j, j < q → π (4 * q + 2 * j) + π (4 * q + 2 * j + 1) = 4 * q + 2)
    (hhi : ∀ j, j < q → π (6 * q + 2 * j) + π (6 * q + 2 * j + 1) = 12 * q + 2) :
    64 * distinctSumCount (8 * q) π ≤
      23 * ((8 * q) * (8 * q)) + 72 * (8 * q) + 32 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [distinctSumCount, allConsecSums]
  · have hq : 1 ≤ q := by omega
    let π' := revPerm (8 * q) π
    have hrev_eq : distinctSumCount (8 * q) π = distinctSumCount (8 * q) π' :=
      (distinctSumCount_rev (8 * q) π).symm
    rw [hrev_eq]
    have hp' : IsPerm (4 * (2 * q)) π' := by
      have e : 4 * (2 * q) = 8 * q := by omega
      rw [e]; exact isPerm_rev (8 * q) π hp
    have hev' : ∀ i, i < 2 * (2 * q) → π' i % 2 = 0 := by
      intro i hi; exact heven (8 * q - 1 - i) (by omega) (by omega)
    have hod' : ∀ i, 2 * (2 * q) ≤ i → i < 4 * (2 * q) → π' i % 2 = 1 := by
      intro i hi1 hi2; exact hodd (8 * q - 1 - i) (by omega)
    have hpairO' : ∀ j, j < 2 * q →
        π' (2 * (2 * q) + 2 * j) + π' (2 * (2 * q) + 2 * j + 1) = 4 * (2 * q) := by
      intro j hj
      have h := hpairO (2 * q - 1 - j) (by omega)
      have e1 : 8 * q - 1 - (2 * (2 * q) + 2 * j) = 2 * (2 * q - 1 - j) + 1 := by omega
      have e2 : 8 * q - 1 - (2 * (2 * q) + 2 * j + 1) = 2 * (2 * q - 1 - j) := by omega
      simp only [π', revPerm, e1, e2]
      omega
    have hFM := eo_flat_first_moment_bound (2 * q) π' hp' hev' hod' hpairO'
    have hhi' : ∀ j, j < q → π' (0 + 2 * j) + π' (0 + 2 * j + 1) = 12 * q + 2 := by
      intro j hj
      have h := hhi (q - 1 - j) (by omega)
      have e1 : 8 * q - 1 - (0 + 2 * j) = 6 * q + 2 * (q - 1 - j) + 1 := by omega
      have e2 : 8 * q - 1 - (0 + 2 * j + 1) = 6 * q + 2 * (q - 1 - j) := by omega
      simp only [π', revPerm, e1, e2]
      omega
    have hlo' : ∀ j, j < q → π' (2 * q + 2 * j) + π' (2 * q + 2 * j + 1) = 4 * q + 2 := by
      intro j hj
      have h := hlo (q - 1 - j) (by omega)
      have e1 : 8 * q - 1 - (2 * q + 2 * j) = 4 * q + 2 * (q - 1 - j) + 1 := by omega
      have e2 : 8 * q - 1 - (2 * q + 2 * j + 1) = 4 * q + 2 * (q - 1 - j) := by omega
      simp only [π', revPerm, e1, e2]
      omega
    have hM1 := sumTo_moment_pairs_le π' 0 q (12 * q + 2) hhi'
    have hM2 := sumTo_moment_pairs_le π' (2 * q) q (4 * q + 2) hlo'
    have hsplit : sumTo (fun i => (i + 1) * π' i) (2 * (2 * q)) =
        sumTo (fun t => (0 + t + 1) * π' (0 + t)) (2 * q) +
        sumTo (fun t => (2 * q + t + 1) * π' (2 * q + t)) (2 * q) := by
      have e4 : 2 * (2 * q) = 2 * q + 2 * q := by omega
      rw [e4, sumTo_split]
      congr 1
      · apply sumTo_ext; intro t _; simp
    have hM_bound : sumTo (fun i => (i + 1) * π' i) (2 * (2 * q)) ≤
        24 * (q * (q * q)) + 24 * (q * q) + 4 * q := by
      have b1 : (q * 0 + q * (q + 1)) * (12 * q + 2) =
          12 * (q * (q * q)) + 14 * (q * q) + 2 * q := by
        simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have s1 : q * q * (12 * q) = 12 * (q * (q * q)) := by
          rw [Nat.mul_comm (q * q) (12 * q), Nat.mul_assoc 12 q]
        have s2 : q * (12 * q) = 12 * (q * q) := Nat.mul_left_comm q 12 q
        have s3 : q * q * 2 = 2 * (q * q) := Nat.mul_comm (q * q) 2
        have s4 : q * 2 = 2 * q := Nat.mul_comm q 2
        omega
      have b2 : (q * (2 * q) + q * (q + 1)) * (4 * q + 2) =
          12 * (q * (q * q)) + 10 * (q * q) + 2 * q := by
        have s0 : q * (2 * q) + q * (q + 1) = 3 * (q * q) + q := by
          rw [Nat.mul_left_comm q 2 q, Nat.mul_add, Nat.mul_one]; omega
        rw [s0, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have s1 : 3 * (q * q) * (4 * q) = 12 * (q * (q * q)) := by
          rw [Nat.mul_comm (3 * (q * q)) (4 * q), Nat.mul_assoc 4 q,
              Nat.mul_left_comm q 3, ← Nat.mul_assoc 4 3]
        have s2 : 3 * (q * q) * 2 = 6 * (q * q) := by
          rw [Nat.mul_comm (3 * (q * q)) 2, ← Nat.mul_assoc]
        have s3 : q * (4 * q) = 4 * (q * q) := Nat.mul_left_comm q 4 q
        have s4 : q * 2 = 2 * q := Nat.mul_comm q 2
        omega
      rw [hsplit]
      omega
    have e20 : 20 * (2 * q * (2 * q * (2 * q))) = 160 * (q * (q * q)) := by
      have a1 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
      have a2 : 2 * q * (4 * (q * q)) = 8 * (q * (q * q)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 4, ← Nat.mul_assoc]
      rw [a1, a2, ← Nat.mul_assoc]
    have e12 : 12 * (2 * q * (2 * q)) = 48 * (q * q) := by
      have a1 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
      rw [a1, ← Nat.mul_assoc]
    have e4h : 4 * (2 * q) = 8 * q := by omega
    rw [e4h, e20, e12] at hFM
    have h8qS : 8 * q * distinctSumCount (8 * q) π' ≤
        184 * (q * (q * q)) + 72 * (q * q) + 4 * q := by omega
    have hq64 : q * (64 * distinctSumCount (8 * q) π') ≤
        q * (23 * ((8 * q) * (8 * q)) + 72 * (8 * q) + 32) := by
      have eL : q * (64 * distinctSumCount (8 * q) π') = 8 * (8 * q * distinctSumCount (8 * q) π') := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 64, show (64 : Nat) = 8 * 8 from rfl,
            Nat.mul_assoc 8 8 q, Nat.mul_assoc 8 (8 * q)]
      have eR : q * (23 * ((8 * q) * (8 * q)) + 72 * (8 * q) + 32) =
          1472 * (q * (q * q)) + 576 * (q * q) + 32 * q := by
        have a1 : (8 * q) * (8 * q) = 64 * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q 8 q, ← Nat.mul_assoc]
        rw [a1, ← Nat.mul_assoc 23 64, ← Nat.mul_assoc 72 8,
            show 23 * 64 = 1472 from rfl, show 72 * 8 = 576 from rfl, Nat.mul_add, Nat.mul_add]
        have b1 : q * (1472 * (q * q)) = 1472 * (q * (q * q)) := Nat.mul_left_comm q 1472 (q * q)
        have b2 : q * (576 * q) = 576 * (q * q) := Nat.mul_left_comm q 576 q
        have b3 : q * 32 = 32 * q := Nat.mul_comm q 32
        rw [b1, b2, b3]
      rw [eL, eR]
      omega
    exact Nat.le_of_mul_le_mul_left hq64 (by omega : 0 < q)

/-- Exact identity `6 * ∑_{i < N} (i + 1) * (N - i) = N * (N + 1) * (N + 2)`. -/
theorem six_mul_sum_triangle_moment (N : Nat) :
    6 * sumTo (fun i => (i + 1) * (N - i)) N = N * (N + 1) * (N + 2) := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    have hsplit : sumTo (fun i => (i + 1) * (N + 1 - i)) (N + 1) =
        sumTo (fun i => (i + 1) * (N - i)) N + sumTo (fun i => i + 1) (N + 1) := by
      have e1 : sumTo (fun i => (i + 1) * (N + 1 - i)) (N + 1) =
          sumTo (fun i => (i + 1) * (N + 1 - i)) N + (N + 1) * 1 := by
        have h : sumTo (fun i => (i + 1) * (N + 1 - i)) (N + 1) =
            sumTo (fun i => (i + 1) * (N + 1 - i)) N + (N + 1) * (N + 1 - N) := rfl
        have ez : N + 1 - N = 1 := by omega
        rw [h, ez]
      have e2 : sumTo (fun i => (i + 1) * (N + 1 - i)) N =
          sumTo (fun i => (i + 1) * (N - i) + (i + 1)) N := by
        apply sumTo_ext
        intro i hi
        have h : N + 1 - i = (N - i) + 1 := by omega
        rw [h, Nat.mul_add, Nat.mul_one]
      have e3 : sumTo (fun i => i + 1) (N + 1) = sumTo (fun i => i + 1) N + (N + 1) := rfl
      rw [e1, e2, sumTo_add, e3, Nat.mul_one]
      omega
    have htri : 2 * sumTo (fun i => i + 1) (N + 1) = (N + 1) * (N + 2) := by
      have h1 : sumTo (fun i => i + 1) (N + 1) = sumTo (fun i => i) (N + 1) + (N + 1) := by
        rw [sumTo_add, sumTo_const]; simp
      have h2 := two_mul_sumId (N + 1)
      rw [h1, Nat.mul_add]
      have e : (N + 1) * (N + 2) = (N + 1) * (N + 1) + (N + 1) := by
        rw [show N + 2 = (N + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      omega
    rw [hsplit, Nat.mul_add]
    have e6 : 6 * sumTo (fun i => i + 1) (N + 1) = 3 * (2 * sumTo (fun i => i + 1) (N + 1)) := by
      rw [← Nat.mul_assoc]
    rw [ih, e6, htri]
    have eR : (N + 1) * (N + 1 + 1) * (N + 1 + 2) =
        N * (N + 1) * (N + 2) + 3 * ((N + 1) * (N + 2)) := by
      have a1 : (N + 1) * (N + 1 + 1) * (N + 1 + 2) =
          (N + 1) * (N + 2) * (N + 3) := by congr 1 <;> omega
      rw [a1, Nat.mul_add]
      have a2 : (N + 1) * (N + 2) * N = N * (N + 1) * (N + 2) := by
        rw [Nat.mul_comm ((N + 1) * (N + 2)) N, ← Nat.mul_assoc]
      have a3 : (N + 1) * (N + 2) * 3 = 3 * ((N + 1) * (N + 2)) := Nat.mul_comm _ 3
      rw [a2, a3]
    rw [eR]

/-- **Theorem 5 (`O_flat ‖ E_sorted_up` Ceiling: `17/48 = 0.354167 < BND-29`).**
    Any `O_flat ‖ E_sorted_up` permutation of `{1, …, 4h}` — odd pairs summing to `4h` first,
    followed by sorted rising evens `2, 4, …, 4h` — satisfies:
    `48 · distinctSumCount (4h) π ≤ 17(4h)² + 48(4h) + 16`
    (asymptotically `17/48 = 0.354167`, strictly below `BND-29 = 0.354665` even before counting
    any odd collisions!). -/
theorem of_flat_e_sorted_up_17_48 (h : Nat) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (hodd : ∀ i, i < 2 * h → π i % 2 = 1)
    (hpairO : ∀ j, j < h → π (2 * j) + π (2 * j + 1) = 4 * h)
    (hEsort : ∀ i, i < 2 * h → π (2 * h + i) = 2 * (i + 1)) :
    48 * distinctSumCount (4 * h) π ≤
      17 * ((4 * h) * (4 * h)) + 48 * (4 * h) + 16 := by
  by_cases hh0 : h = 0
  · subst hh0; simp [distinctSumCount, allConsecSums]
  · have hh : 1 ≤ h := by omega
    let π' := revPerm (4 * h) π
    rw [(distinctSumCount_rev (4 * h) π).symm]
    have hp' : IsPerm (4 * h) π' := isPerm_rev (4 * h) π hp
    have hev' : ∀ i, i < 2 * h → π' i = 2 * (2 * h - i) := by
      intro i hi
      have h1 := hEsort (2 * h - 1 - i) (by omega)
      have e1 : 4 * h - 1 - i = 2 * h + (2 * h - 1 - i) := by omega
      have e2 : 2 * h - 1 - i + 1 = 2 * h - i := by omega
      simp only [π', revPerm, e1, h1, e2]
    have hev_mod : ∀ i, i < 2 * h → π' i % 2 = 0 := by
      intro i hi; rw [hev' i hi]; omega
    have hod' : ∀ i, 2 * h ≤ i → i < 4 * h → π' i % 2 = 1 := by
      intro i hi1 hi2; exact hodd (4 * h - 1 - i) (by omega)
    have hpairO' : ∀ j, j < h →
        π' (2 * h + 2 * j) + π' (2 * h + 2 * j + 1) = 4 * h := by
      intro j hj
      have h1 := hpairO (h - 1 - j) (by omega)
      have e1 : 4 * h - 1 - (2 * h + 2 * j) = 2 * (h - 1 - j) + 1 := by omega
      have e2 : 4 * h - 1 - (2 * h + 2 * j + 1) = 2 * (h - 1 - j) := by omega
      simp only [π', revPerm, e1, e2]
      omega
    have hFM := eo_flat_first_moment_bound h π' hp' hev_mod hod' hpairO'
    have hM_eq : 3 * sumTo (fun i => (i + 1) * π' i) (2 * h) =
        8 * (h * (h * h)) + 12 * (h * h) + 4 * h := by
      have hrew : sumTo (fun i => (i + 1) * π' i) (2 * h) =
          2 * sumTo (fun i => (i + 1) * (2 * h - i)) (2 * h) := by
        rw [← sumTo_mul_left]
        apply sumTo_ext
        intro i hi
        rw [hev' i hi, Nat.mul_left_comm (i + 1) 2 (2 * h - i)]
      rw [hrew, ← Nat.mul_assoc, six_mul_sum_triangle_moment (2 * h)]
      have a1 : 2 * h * (2 * h + 1) = 4 * (h * h) + 2 * h := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      rw [a1, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have a2 : 4 * (h * h) * (2 * h) = 8 * (h * (h * h)) := by
        rw [Nat.mul_comm (4 * (h * h)) (2 * h), Nat.mul_assoc 2 h,
            Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
      have a3 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      have a4 : 4 * (h * h) * 2 = 8 * (h * h) := by
        rw [Nat.mul_comm (4 * (h * h)) 2, ← Nat.mul_assoc]
      have a5 : 2 * h * 2 = 4 * h := by omega
      omega
    have hh48 : h * (48 * distinctSumCount (4 * h) π') ≤
        h * (17 * ((4 * h) * (4 * h)) + 48 * (4 * h) + 16) := by
      have eL : h * (48 * distinctSumCount (4 * h) π') =
          12 * (4 * h * distinctSumCount (4 * h) π') := by
        rw [← Nat.mul_assoc, Nat.mul_comm h 48, show (48 : Nat) = 12 * 4 from rfl,
            Nat.mul_assoc 12 4 h, Nat.mul_assoc 12 (4 * h)]
      have eR : h * (17 * ((4 * h) * (4 * h)) + 48 * (4 * h) + 16) =
          272 * (h * (h * h)) + 192 * (h * h) + 16 * h := by
        have a1 : (4 * h) * (4 * h) = 16 * (h * h) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
        rw [a1, ← Nat.mul_assoc 17 16, ← Nat.mul_assoc 48 4,
            show 17 * 16 = 272 from rfl, show 48 * 4 = 192 from rfl, Nat.mul_add, Nat.mul_add]
        have b1 : h * (272 * (h * h)) = 272 * (h * (h * h)) := Nat.mul_left_comm h 272 (h * h)
        have b2 : h * (192 * h) = 192 * (h * h) := Nat.mul_left_comm h 192 h
        have b3 : h * 16 = 16 * h := Nat.mul_comm h 16
        rw [b1, b2, b3]
      rw [eL, eR]
      have h3FM := Nat.mul_le_mul_left 12 hFM
      have e12 : 12 * (20 * (h * (h * h)) + 12 * (h * h) + sumTo (fun i => (i + 1) * π' i) (2 * h)) =
          240 * (h * (h * h)) + 144 * (h * h) + 4 * (3 * sumTo (fun i => (i + 1) * π' i) (2 * h)) := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 12 20, ← Nat.mul_assoc 12 12, ← Nat.mul_assoc 4 3]
      rw [e12, hM_eq] at h3FM
      omega
    exact Nat.le_of_mul_le_mul_left hh48 (by omega : 0 < h)

/-! ## 5. Exact Rational Arithmetic: `FAM-125` `1/32` Gap, `q`-Colour Law, `K`-Step Moment -/

/-- Exact arithmetic of the `q`-colour first-moment law `(3q+1)/(8q) - (1-μ)/(2q²)` and `FAM-125`'s `1/32` gap:
    - `q = 2` (5:3): `25/64 - 23/64 = 1/32` (`FAM-125`: `7/36 - 1/32 = 47/288`), `19/48 - 17/48 = 1/24`,
      and `17/48 < 13074379/36864000` (`BND-29`);
    - `q = 3`: `5/12 - 1/54 = 43/108` (sorted), `5/12 - 1/36 = 7/18` (flat), `5/12 - 1/27 = 41/108` (rev);
    - `q = 5`: `2/5 - 1/150 = 59/150` (sorted), `2/5 - 1/100 = 39/100` (flat);
    - `K`-step equal-slice moment `μ(K) = 2/3 - 1/(6K²)` gives `5/16 + μ(K)/8 = (19K² - 1)/(48K²)`. -/
theorem q_colour_moment_identities :
    -- FAM-125 exact 1/32 gap & 47/288 left reach
    (25 * 1 - 23 * 1 = 2 ∧ 2 * 32 = 64) ∧
    (7 * 8 - 1 * 9 = 47 ∧ 36 * 8 = 288 ∧ 32 * 9 = 288) ∧
    -- 17/48 strictly below BND-29 = 13074379 / 36864000
    (17 * 36864000 < 13074379 * 48) ∧
    -- q = 3 exact caps: 5/12 - (1 - 2/3)/18 = 43/108, flat = 7/18, rev = 41/108
    (5 * 9 - 2 = 43 ∧ 5 * 3 - 1 = 14 ∧ 5 * 9 - 4 = 41) ∧
    -- q = 5 exact caps: 2/5 - 1/150 = 59/150, flat 2/5 - 1/100 = 39/100
    (2 * 30 - 1 = 59 ∧ 2 * 20 - 1 = 39) := by
  decide

/-- For every `K ≥ 1`, the equal-slice `K`-step centre of mass `μ(K) = (4K² - 1) / (6K²)`
    recovers `stacked_cap_values`: `5/16 + μ(K)/8 = (19K² - 1) / (48K²)`. -/
theorem k_step_moment_matches_stacked_cap (K : Nat) (hK : 1 ≤ K) :
    15 * (K * K) + (4 * (K * K) - 1) = 19 * (K * K) - 1 := by
  have : 1 ≤ K * K := Nat.mul_pos hK hK
  omega

end E34MomentChirality

#print axioms E34MomentChirality.sumTo_rangeSum_eq_moment
#print axioms E34MomentChirality.rev_moment_duality
#print axioms E34MomentChirality.rev_pre_duality
#print axioms E34MomentChirality.distinctSumCount_rev
#print axioms E34MomentChirality.eo_flat_first_moment_bound
#print axioms E34MomentChirality.of_flat_e_2step_up_23_64
#print axioms E34MomentChirality.of_flat_e_sorted_up_17_48
#print axioms E34MomentChirality.q_colour_moment_identities
#print axioms E34MomentChirality.k_step_moment_matches_stacked_cap

/-
FiveThreeTuples.lean — Core Lean 4 formalization of the exact 5:3 tuple-to-pair reduction (2026-12-16).

Init-only (no Mathlib, no `sorry`, no `native_decide`). Imports `OEUpper`, `Layouts`, and
`PairedSplitBounds` so every counting bound holds directly on `E34OE.distinctSumCount`.

Build from `erdos34_research/lean_oe`:
  LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean && \
  LEAN_PATH=. lean -o Layouts.olean Layouts.lean && \
  LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean && \
  LEAN_PATH=. lean FiveThreeTuples.lean

Proved results (`CNT-13 ✓`, `METH-92`):
1. **Atomic `(E, (O, O))` Factorization (`five_three_atomic_decomp`, `five_three_atomic_counts`,
   `five_three_perm_atomic_decomp`):**
   Every 5:3 sequence of even total sum (in particular every 5:3 permutation of `{1, …, 4h}`)
   factorizes into valid atomic units `Atom.even e` (even singletons) and `Atom.oddPair x y`
   (adjacent odd pairs), with `2h` even atoms and `h` odd-pair atoms. Every `E`-point (even prefix
   sum) is an atom boundary; every `O`-point (odd prefix sum) sits strictly inside an odd pair.
2. **Zero-Mean Periodic Pair-Sum Drift (`even_block_pair_drifts_zero`,
   `odd_block_fuse2_pair_drifts_zero`, `triple_fused_pair_slopes`):**
   Every constant-sum even-length lane block splits directly into adjacent pairs with zero total
   slope drift; every odd-length lane block fused over two periods (`c ++ c`) yields `L` adjacent
   pairs with zero total drift (for a triple `(c₀, c₁, c₂)`: exact fused pair slopes `(-c₂, -c₁, -c₀)`).
3. **Odd-`L` Parity-of-Slopes Obstruction (`odd_len_uniform_slope_ne_zero`,
   `odd_lane_block_nonuniform`), Odd-`L` Even-Tuple Sum Obstruction
   (`odd_L_no_exact_flat_even_tuple`), & Single-Block Triple Impossibility
   (`no_single_block_triple`):**
   - No odd-length lane block (`L = 3, 5, 7, …`) with uniform step magnitude `|c_l| = q > 0` can
     satisfy `∑ c_l = 0`; every valid odd-`L` block must mix at least two distinct step magnitudes.
   - No odd-`L` tuple of even integers can equal the flat average `L * (2h + 1)` (which is odd),
     so every flat odd-`L` even-tuple block requires at least two distinct tuple sums (tolerance `d ≥ 1`).
   - For every `m ≥ 4`, NO single 3-lane constant-sum block (`c₀ + c₁ + c₂ = 0`, `c_l ≠ 0`) can
     partition `{1, …, 3m}` (hence neither all evens nor all odds), forcing `≥ 2` coupled blocks.
4. **Universal Flat `L`-Tuple `E_L ‖ O_flat` Ceiling (`eo_flat_any_flat_L_tuple_3_8`):**
   For ANY `L ≥ 1` (pairs, triples, non-paired quads, quintuples, sextuples) and any tolerance `d : Nat`
   (`d = 0` for exact flat even `L`; `d = 1` for flat odd `L` such as `18m + 2, 18m + 4`), if `E`
   consists of `k` flat `L`-tuples with `rangeSum π (L * j) L + d ≥ L * (2h + 1)` followed by `O_flat`:
   `8 * distinctSumCount (4 * h) π ≤ 3 * (4 * h)² + (7 + L + d) * (4 * h) + 2 * L` (`≤ 3/8 + O((L+d)/n)`).
-/

import OEUpper
import Layouts
import PairedSplitBounds

open E34OE
open E34PairedSplit

namespace E34FiveThreeTuples

/-! ## 1. Atomic `(E, (O, O))` Factorization of Every 5:3 Permutation -/

/-- Atomic building blocks of any 5:3 sequence: single even values and adjacent odd pairs. -/
inductive Atom where
  | even (e : Nat) : Atom
  | oddPair (x y : Nat) : Atom

def Atom.valid : Atom → Prop
  | .even e => e % 2 = 0
  | .oddPair x y => x % 2 = 1 ∧ y % 2 = 1

def Atom.toList : Atom → List Nat
  | .even e => [e]
  | .oddPair x y => [x, y]

def atomsFlatten : List Atom → List Nat
  | [] => []
  | a :: as => a.toList ++ atomsFlatten as

def countEvenAtoms : List Atom → Nat
  | [] => 0
  | .even _ :: as => countEvenAtoms as + 1
  | .oddPair _ _ :: as => countEvenAtoms as

def countOddPairAtoms : List Atom → Nat
  | [] => 0
  | .even _ :: as => countOddPairAtoms as
  | .oddPair _ _ :: as => countOddPairAtoms as + 1

/-- `IsFiveThreeAt p l` holds iff every even entry of `l` sits at an even running prefix sum,
    starting from initial parity `p % 2`. -/
def IsFiveThreeAt : Nat → List Nat → Prop
  | _, [] => True
  | p, x :: xs => (x % 2 = 0 → p % 2 = 0) ∧ IsFiveThreeAt ((p + x) % 2) xs

/-- Fixed-parity 5:3 condition on `π : Nat → Nat` of length `n`:
    every even value sits at an even prefix sum (`rangeSum π 0 i % 2 = 0`). -/
def FixedParityZero (n : Nat) (π : Nat → Nat) : Prop :=
  ∀ i, i < n → π i % 2 = 0 → rangeSum π 0 i % 2 = 0

/-- Direct consequence: in any 5:3 sequence, an odd value at an even prefix sum must be
    immediately followed by another odd value (no even entry can split an odd pair). -/
theorem five_three_odd_paired_succ (n : Nat) (π : Nat → Nat) (h53 : FixedParityZero n π)
    (i : Nat) (hi : i + 1 < n) (hp : rangeSum π 0 i % 2 = 0) (ho : π i % 2 = 1) :
    π (i + 1) % 2 = 1 := by
  have hnext : rangeSum π 0 (i + 1) % 2 = 1 := by
    simp only [rangeSum, Nat.zero_add]
    omega
  by_cases he : π (i + 1) % 2 = 0
  · have := h53 (i + 1) hi he
    omega
  · omega

/-- List slice `(List.range k).map (fun j => π (start + j))`. -/
def sliceList (π : Nat → Nat) (start k : Nat) : List Nat :=
  (List.range k).map (fun j => π (start + j))

theorem sliceList_succ_left (π : Nat → Nat) (start k : Nat) :
    sliceList π start (k + 1) = π start :: sliceList π (start + 1) k := by
  unfold sliceList
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  have : start + (j + 1) = start + 1 + j := by omega
  simp [Function.comp, this]

theorem sliceList_sum (π : Nat → Nat) (start k : Nat) :
    (sliceList π start k).sum = rangeSum π start k := by
  induction k generalizing start with
  | zero => simp [sliceList, rangeSum]
  | succ k ih =>
    rw [sliceList_succ_left, List.sum_cons, ih]
    have hadd := rangeSum_add π start 1 k
    have e1 : 1 + k = k + 1 := by omega
    rw [e1] at hadd
    rw [hadd]
    simp [rangeSum]

theorem isFiveThreeAt_slice (n : Nat) (π : Nat → Nat) (h53 : FixedParityZero n π) :
    ∀ k start, start + k ≤ n → IsFiveThreeAt (rangeSum π 0 start % 2) (sliceList π start k)
  | 0, _, _ => by simp [sliceList, IsFiveThreeAt]
  | k + 1, start, hle => by
    rw [sliceList_succ_left]
    constructor
    · intro he
      have := h53 start (by omega) he
      omega
    · have hnext : (rangeSum π 0 start % 2 + π start) % 2 = rangeSum π 0 (start + 1) % 2 := by
        simp only [rangeSum, Nat.zero_add]; omega
      rw [hnext]
      exact isFiveThreeAt_slice n π h53 k (start + 1) (by omega)

theorem isFiveThreeAt_of_fixedParityZero (n : Nat) (π : Nat → Nat) (h53 : FixedParityZero n π) :
    IsFiveThreeAt 0 (sliceList π 0 n) := by
  have h := isFiveThreeAt_slice n π h53 n 0 (by omega)
  simpa [rangeSum] using h

/-- **Theorem 1 (Atomic `(E, (O, O))` Factorization).**
    Every 5:3 list of naturals with even total sum factorizes into valid `Atom.even` and
    `Atom.oddPair` units whose flattening equals the original list. -/
theorem five_three_atomic_decomp :
    ∀ (l : List Nat), IsFiveThreeAt 0 l → l.sum % 2 = 0 →
      ∃ atoms : List Atom, (∀ a ∈ atoms, a.valid) ∧ atomsFlatten atoms = l
  | [], _, _ => ⟨[], by simp, rfl⟩
  | x :: xs, h53, hsum => by
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
    · have hxs53 : IsFiveThreeAt 0 xs := by
        have h := h53.2
        have e : (0 + x) % 2 = 0 := by omega
        rwa [e] at h
      have hxs_sum : xs.sum % 2 = 0 := by
        simp only [List.sum_cons] at hsum; omega
      obtain ⟨atoms, hval, hflat⟩ := five_three_atomic_decomp xs hxs53 hxs_sum
      refine ⟨Atom.even x :: atoms, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hm
        · exact hx0
        · exact hval a hm
      · simp [atomsFlatten, Atom.toList, hflat]
    · cases xs with
      | nil =>
        simp only [List.sum_cons, List.sum_nil] at hsum
        omega
      | cons y ys =>
        have h1 : IsFiveThreeAt 1 (y :: ys) := by
          have h := h53.2
          have e : (0 + x) % 2 = 1 := by omega
          rwa [e] at h
        have hy1 : y % 2 = 1 := by
          by_cases hy0 : y % 2 = 0
          · have := h1.1 hy0; omega
          · omega
        have hys53 : IsFiveThreeAt 0 ys := by
          have h := h1.2
          have e : (1 + y) % 2 = 0 := by omega
          rwa [e] at h
        have hys_sum : ys.sum % 2 = 0 := by
          simp only [List.sum_cons] at hsum; omega
        obtain ⟨atoms, hval, hflat⟩ := five_three_atomic_decomp ys hys53 hys_sum
        refine ⟨Atom.oddPair x y :: atoms, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hm
          · exact ⟨hx1, hy1⟩
          · exact hval a hm
        · simp [atomsFlatten, Atom.toList, hflat]
termination_by l => l.length

/-- Exact element counts of any valid atomic decomposition: `#evens = countEvenAtoms`,
    `#odds = 2 * countOddPairAtoms`, and total length = `countEvenAtoms + 2 * countOddPairAtoms`. -/
theorem atoms_counts (atoms : List Atom) (hval : ∀ a ∈ atoms, a.valid) :
    (atomsFlatten atoms).countP (fun x => x % 2 == 0) = countEvenAtoms atoms ∧
    (atomsFlatten atoms).countP (fun x => x % 2 == 1) = 2 * countOddPairAtoms atoms ∧
    (atomsFlatten atoms).length = countEvenAtoms atoms + 2 * countOddPairAtoms atoms := by
  induction atoms with
  | nil => simp [atomsFlatten, countEvenAtoms, countOddPairAtoms]
  | cons a as ih =>
    have ha := hval a List.mem_cons_self
    have ⟨hE, hO, hL⟩ := ih (fun b hb => hval b (List.mem_cons_of_mem a hb))
    cases a with
    | even e =>
      have he0 : e % 2 = 0 := ha
      simp only [atomsFlatten, Atom.toList, List.singleton_append, List.countP_cons,
                 List.length_cons, countEvenAtoms, countOddPairAtoms, he0,
                 show (0 == 0) = true by decide, show (0 == 1) = false by decide,
                 Bool.false_eq_true, ↓reduceIte]
      omega
    | oddPair x y =>
      have hx1 : x % 2 = 1 := ha.1
      have hy1 : y % 2 = 1 := ha.2
      simp only [atomsFlatten, Atom.toList, List.cons_append, List.nil_append, List.countP_cons,
                 List.length_cons, countEvenAtoms, countOddPairAtoms, hx1, hy1,
                 show (1 == 0) = false by decide, show (1 == 1) = true by decide,
                 Bool.false_eq_true, ↓reduceIte]
      omega

/-- Number of even vs. odd entries in `{1, …, 2k}` is `k` each. -/
theorem countP_range_parity (k : Nat) :
    ((List.range (2 * k)).map (· + 1)).countP (fun x => x % 2 == 0) = k ∧
    ((List.range (2 * k)).map (· + 1)).countP (fun x => x % 2 == 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.countP_append,
               List.countP_cons, List.countP_nil]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    simp only [h1, h2, show (0 == 0) = true by decide, show (0 == 1) = false by decide,
               show (1 == 0) = false by decide, show (1 == 1) = true by decide,
               Bool.false_eq_true, ↓reduceIte]
    omega

/-- Any permutation `π` of `{1, …, 4h}` has `2h` even values, `2h` odd values, and even total sum. -/
theorem perm_4h_parity_counts (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) :
    (sliceList π 0 (4 * h)).countP (fun x => x % 2 == 0) = 2 * h ∧
    (sliceList π 0 (4 * h)).countP (fun x => x % 2 == 1) = 2 * h ∧
    (sliceList π 0 (4 * h)).sum % 2 = 0 := by
  have hperm : (sliceList π 0 (4 * h)).Perm ((List.range (4 * h)).map (· + 1)) := by
    have hnd1 : (sliceList π 0 (4 * h)).Nodup := by
      unfold sliceList
      exact nodup_map_on _ _ List.nodup_range (fun a ha b hb e => by
        rw [List.mem_range] at ha hb
        simp only [Nat.zero_add] at e
        exact hp.2.1 a b ha hb e)
    have hnd2 : ((List.range (4 * h)).map (· + 1)).Nodup :=
      nodup_map_on _ _ List.nodup_range (fun a _ b _ e => by omega)
    rw [List.perm_iff_count]
    intro x
    have hiff : x ∈ sliceList π 0 (4 * h) ↔ x ∈ (List.range (4 * h)).map (· + 1) := by
      simp only [sliceList, List.mem_map, List.mem_range, Nat.zero_add]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hb := hp.1 i hi
        exact ⟨π i - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨i, hi, hpi⟩ := hp.2.2 (k + 1) (by omega) (by omega)
        exact ⟨i, hi, hpi⟩
    by_cases hm : x ∈ sliceList π 0 (4 * h)
    · have hm2 := hiff.mp hm
      rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp [hm, hm2]
    · have hm2 : x ∉ (List.range (4 * h)).map (· + 1) := fun hc => hm (hiff.mpr hc)
      rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr hm2]
  have hE := hperm.countP_eq (fun x => x % 2 == 0)
  have hO := hperm.countP_eq (fun x => x % 2 == 1)
  have e4 : 4 * h = 2 * (2 * h) := by omega
  have ⟨hcE, hcO⟩ := countP_range_parity (2 * h)
  rw [← e4] at hcE hcO
  have hsum_eq : (sliceList π 0 (4 * h)).sum = ((List.range (4 * h)).map (· + 1)).sum :=
    hperm.sum_nat
  have hsum_range : 2 * ((List.range (4 * h)).map (· + 1)).sum = (4 * h) * (4 * h + 1) := by
    clear hperm hE hO hcE hcO hsum_eq hp π
    induction h with
    | zero => simp
    | succ k ih =>
      have e : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
      rw [e, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
                 List.sum_cons, List.sum_nil]
      have ea : (4 * k + 4) * (4 * k + 5) = (4 * k) * (4 * k + 1) + 32 * k + 20 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        have h1 : 4 * k * 4 = 16 * k := by omega
        have h2 : 4 * (4 * k) = 16 * k := by omega
        omega
      have eb : (4 * k + 1 + 1 + 1 + 1) * (4 * k + 1 + 1 + 1 + 1 + 1) = (4 * k + 4) * (4 * k + 5) := by
        congr 1 <;> omega
      rw [eb, ea]
      omega
  have htot_even : ((List.range (4 * h)).map (· + 1)).sum % 2 = 0 := by
    have e : (4 * h) * (4 * h + 1) = 4 * (h * (4 * h + 1)) := Nat.mul_assoc 4 h (4 * h + 1)
    rw [e] at hsum_range
    omega
  exact ⟨by omega, by omega, by omega⟩

/-- **Corollary (`five_three_perm_atomic_decomp`).**
    Every 5:3 permutation `π` of `{1, …, 4h}` factorizes into valid atomic units with
    EXACTLY `2h` even singletons `Atom.even` and `h` adjacent odd pairs `Atom.oddPair`. -/
theorem five_three_perm_atomic_decomp (h : Nat) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π) (h53 : FixedParityZero (4 * h) π) :
    ∃ atoms : List Atom,
      (∀ a ∈ atoms, a.valid) ∧
      atomsFlatten atoms = sliceList π 0 (4 * h) ∧
      countEvenAtoms atoms = 2 * h ∧
      countOddPairAtoms atoms = h := by
  have ⟨hE, hO, hsum⟩ := perm_4h_parity_counts h π hp
  have h53l := isFiveThreeAt_of_fixedParityZero (4 * h) π h53
  obtain ⟨atoms, hval, hflat⟩ := five_three_atomic_decomp (sliceList π 0 (4 * h)) h53l hsum
  have ⟨cE, cO, _⟩ := atoms_counts atoms hval
  rw [hflat] at cE cO
  exact ⟨atoms, hval, hflat, by omega, by omega⟩

/-! ## 2. Zero-Mean Periodic Pair-Sum Drift for Any Constant-Sum `L`-Tuple Lane Block -/

/-- Pair consecutive slopes `(c₀, c₁), (c₂, c₃), …` into adjacent pair-sum drift slopes. -/
def pairSlopes : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + b) :: pairSlopes rest

theorem pairSlopes_sum : ∀ l : List Int, (pairSlopes l).sum = l.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairSlopes, List.sum_cons, pairSlopes_sum rest]
    omega

/-- Every constant-sum even-length lane block (`c.sum = 0`) has zero-mean adjacent pair-sum drift. -/
theorem even_block_pair_drifts_zero (c : List Int) (hsum : c.sum = 0) :
    (pairSlopes c).sum = 0 := by
  rw [pairSlopes_sum, hsum]

/-- Every odd-length lane block fused over two consecutive periods (`c ++ c`) produces an
    even-length block whose adjacent pair-sum drifts sum to 0. -/
theorem odd_block_fuse2_pair_drifts_zero (c : List Int) (hsum : c.sum = 0) :
    (c ++ c).length = 2 * c.length ∧ (pairSlopes (c ++ c)).sum = 0 := by
  constructor
  · simp [List.length_append]; omega
  · rw [pairSlopes_sum, List.sum_append, hsum]; omega

/-- For any constant-sum triple `(c₀, c₁, c₂)` (`c₀ + c₁ + c₂ = 0`), fusing two periods yields
    exactly the 3 adjacent pair-sum drift slopes `[-c₂, -c₁, -c₀]`. -/
theorem triple_fused_pair_slopes (c₀ c₁ c₂ : Int) (h : c₀ + c₁ + c₂ = 0) :
    pairSlopes [c₀, c₁, c₂, c₀, c₁, c₂] = [-c₂, -c₁, -c₀] := by
  simp only [pairSlopes, List.cons.injEq, and_true]
  omega

/-! ## 3. Odd-`L` Parity-of-Slopes Obstruction & Single-Block Triple Impossibility -/

theorem uniform_slope_sum_form (q : Int) :
    ∀ c : List Int, (∀ x ∈ c, x = q ∨ x = -q) →
      ∃ k : Int, c.sum = (2 * k - (c.length : Int)) * q
  | [], _ => ⟨0, by simp⟩
  | x :: xs, hunif => by
    have hx := hunif x List.mem_cons_self
    obtain ⟨k, hk⟩ := uniform_slope_sum_form q xs (fun y hy => hunif y (List.mem_cons_of_mem x hy))
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rcases hx with hxq | hxq
    · refine ⟨k + 1, ?_⟩
      simp only [List.sum_cons, List.length_cons, hxq, hk, hlen]
      have e : q + (2 * k - (xs.length : Int)) * q = (1 + (2 * k - (xs.length : Int))) * q := by
        rw [Int.add_mul, Int.one_mul]
      rw [e]; congr 1; omega
    · refine ⟨k, ?_⟩
      simp only [List.sum_cons, List.length_cons, hxq, hk, hlen]
      have e : -q + (2 * k - (xs.length : Int)) * q = (-1 + (2 * k - (xs.length : Int))) * q := by
        rw [Int.add_mul, Int.neg_mul, Int.one_mul]
      rw [e]; congr 1; omega

/-- **Theorem 2 (Odd-`L` Parity-of-Slopes Obstruction).**
    No odd-length list of slopes of equal nonzero magnitude `±q` can sum to `0`. -/
theorem odd_len_uniform_slope_ne_zero (q : Int) (hq : q ≠ 0) (c : List Int)
    (hodd : c.length % 2 = 1) (hunif : ∀ x ∈ c, x = q ∨ x = -q) :
    c.sum ≠ 0 := by
  obtain ⟨k, hk⟩ := uniform_slope_sum_form q c hunif
  intro hzero
  rw [hzero] at hk
  have hmul : (2 * k - (c.length : Int)) * q = 0 := hk.symm
  rcases Int.mul_eq_zero.mp hmul with hcoef | hq0
  · omega
  · exact hq hq0

/-- Corollary: every valid odd-length constant-sum lane block (`L = 3, 5, 7, …`, nonzero slopes)
    must mix at least two lanes with strictly different step magnitudes `|c_i| ≠ |c_j|`. -/
theorem odd_lane_block_nonuniform (c : List Int) (hodd : c.length % 2 = 1)
    (hsum : c.sum = 0) (hnz : ∀ x ∈ c, x ≠ 0) :
    ∃ x ∈ c, ∃ y ∈ c, x.natAbs ≠ y.natAbs := by
  cases c with
  | nil => simp at hodd
  | cons q xs =>
    by_cases hdiff : ∃ y ∈ (q :: xs), q.natAbs ≠ y.natAbs
    · obtain ⟨y, hy, hne⟩ := hdiff
      exact ⟨q, List.mem_cons_self, y, hy, hne⟩
    · exfalso
      have hq : q ≠ 0 := hnz q List.mem_cons_self
      have hunif : ∀ x ∈ (q :: xs), x = q ∨ x = -q := by
        intro x hx
        have hnat : q.natAbs = x.natAbs := by
          by_cases he : q.natAbs = x.natAbs
          · exact he
          · exact absurd ⟨x, hx, he⟩ hdiff
        omega
      exact odd_len_uniform_slope_ne_zero q hq (q :: xs) hodd hunif hsum

/-- **Theorem 2b (Odd-`L` Flat Even-Tuple Parity Obstruction).**
    The flat average sum of `L` even numbers from `{2, 4, …, 4h}` is `L * (2h + 1)`.
    When `L` is odd, `L * (2h + 1)` is odd while every sum of `L` even numbers is even;
    hence NO flat odd-`L` even-tuple partition can have a single constant tuple sum
    (it must mix at least two distinct even tuple sums, e.g., `18m + 2` and `18m + 4`). -/
theorem odd_L_no_exact_flat_even_tuple (h L start : Nat) (π : Nat → Nat)
    (hLodd : L % 2 = 1) (heven : ∀ t, t < L → π (start + t) % 2 = 0) :
    rangeSum π start L ≠ L * (2 * h + 1) := by
  have hsum_even : ∀ k, (∀ t, t < k → π (start + t) % 2 = 0) → rangeSum π start k % 2 = 0 := by
    intro k
    induction k with
    | zero => intro _; simp [rangeSum]
    | succ k ih =>
      intro hk
      have h1 := ih (fun t ht => hk t (by omega))
      have h2 := hk k (by omega)
      simp only [rangeSum]
      omega
  have hL_ev : rangeSum π start L % 2 = 0 := hsum_even L heven
  have hR_od : (L * (2 * h + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hLodd]
    have : (2 * h + 1) % 2 = 1 := by omega
    rw [this]
  omega

/-- A single 3-lane constant-sum block `(x₀, c₀), (x₁, c₁), (x₂, c₂)` of length `m`
    partitioning `{1, …, 3m}` (the exact lane condition for a single-block triple). -/
structure SingleTriplePartition (m : Nat) (x₀ c₀ x₁ c₁ x₂ c₂ : Int) : Prop where
  slopes_nonzero : c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0
  slopes_sum_zero : c₀ + c₁ + c₂ = 0
  in_range : ∀ i : Nat, i < m →
    (1 ≤ x₀ + c₀ * (i : Int) ∧ x₀ + c₀ * (i : Int) ≤ 3 * (m : Int)) ∧
    (1 ≤ x₁ + c₁ * (i : Int) ∧ x₁ + c₁ * (i : Int) ≤ 3 * (m : Int)) ∧
    (1 ≤ x₂ + c₂ * (i : Int) ∧ x₂ + c₂ * (i : Int) ≤ 3 * (m : Int))
  disj01 : ∀ i j : Nat, i < m → j < m → x₀ + c₀ * (i : Int) ≠ x₁ + c₁ * (j : Int)
  disj02 : ∀ i j : Nat, i < m → j < m → x₀ + c₀ * (i : Int) ≠ x₂ + c₂ * (j : Int)
  disj12 : ∀ i j : Nat, i < m → j < m → x₁ + c₁ * (i : Int) ≠ x₂ + c₂ * (j : Int)
  covers : ∀ v : Int, 1 ≤ v → v ≤ 3 * (m : Int) →
    (∃ i : Nat, i < m ∧ x₀ + c₀ * (i : Int) = v) ∨
    (∃ i : Nat, i < m ∧ x₁ + c₁ * (i : Int) = v) ∨
    (∃ i : Nat, i < m ∧ x₂ + c₂ * (i : Int) = v)

/-- Span bound: for `m ≥ 4`, any lane fitting inside `[1, 3m]` has slope `-3 ≤ c ≤ 3`. -/
theorem lane_slope_le_three (m : Nat) (hm : 4 ≤ m) (x c : Int)
    (hr : ∀ i : Nat, i < m → 1 ≤ x + c * (i : Int) ∧ x + c * (i : Int) ≤ 3 * (m : Int)) :
    -3 ≤ c ∧ c ≤ 3 := by
  have h0 := hr 0 (by omega)
  have h1 := hr (m - 1) (by omega)
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  rw [hm1] at h1
  have hz : ((0 : Nat) : Int) = 0 := rfl
  rw [hz, Int.mul_zero, Int.add_zero] at h0
  constructor
  · by_cases hlt : c ≤ -4
    · have hmul : c * ((m : Int) - 1) ≤ (-4) * ((m : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_right hlt (by omega)
      omega
    · omega
  · by_cases hgt : 4 ≤ c
    · have hmul : 4 * ((m : Int) - 1) ≤ c * ((m : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_right hgt (by omega)
      omega
    · omega

/-- Normalize a lane `(x, c)` with `|c| = d` into its increasing form `(s, d)` covering the exact same set. -/
theorem lane_norm_iff (m : Nat) (x c : Int) (d : Int) (hd : c = d ∨ c = -d) :
    ∃ s : Int, ∀ v : Int,
      (∃ i : Nat, i < m ∧ x + c * (i : Int) = v) ↔
      (∃ k : Nat, k < m ∧ s + d * (k : Int) = v) := by
  rcases hd with rfl | rfl
  · exact ⟨x, fun _ => Iff.rfl⟩
  · refine ⟨x + (-d) * ((m - 1 : Nat) : Int), fun v => ?_⟩
    have hn1 : (-d) * ((m - 1 : Nat) : Int) = -(d * ((m - 1 : Nat) : Int)) := Int.neg_mul d _
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨m - 1 - i, by omega, ?_⟩
      have he : ((m - 1 - i : Nat) : Int) = ((m - 1 : Nat) : Int) - (i : Int) := by omega
      have hn2 : (-d) * (i : Int) = -(d * (i : Int)) := Int.neg_mul d _
      rw [he, Int.mul_sub, hn1, hn2]
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨m - 1 - k, by omega, ?_⟩
      have he : ((m - 1 - k : Nat) : Int) = ((m - 1 : Nat) : Int) - (k : Int) := by omega
      have hn2 : (-d) * (((m - 1 : Nat) : Int) - (k : Int)) = -(d * (((m - 1 : Nat) : Int) - (k : Int))) :=
        Int.neg_mul d _
      rw [he, hn1, hn2, Int.mul_sub]
      omega

/-- Gap-pigeonhole impossibility for `{|c₀|, |c₁|, |c₂|} = {1, 1, 2}` (`m ≥ 4`). -/
theorem no_triple_112 (m : Nat) (hm : 4 ≤ m) (sa sb sd : Int)
    (hd_rng : ∀ k : Nat, k < m → 1 ≤ sd + 2 * (k : Int) ∧ sd + 2 * (k : Int) ≤ 3 * (m : Int))
    (hdisj_ad : ∀ i k : Nat, i < m → k < m → sa + (i : Int) ≠ sd + 2 * (k : Int))
    (hdisj_bd : ∀ j k : Nat, j < m → k < m → sb + (j : Int) ≠ sd + 2 * (k : Int))
    (hcov : ∀ v : Int, 1 ≤ v → v ≤ 3 * (m : Int) →
      (∃ i : Nat, i < m ∧ sa + (i : Int) = v) ∨
      (∃ j : Nat, j < m ∧ sb + (j : Int) = v) ∨
      (∃ k : Nat, k < m ∧ sd + 2 * (k : Int) = v)) : False := by
  have hd0 := hd_rng 0 (by omega)
  have hd3 := hd_rng 3 (by omega)
  have hnot_d : ∀ r : Int, r = 1 ∨ r = 3 ∨ r = 5 → ¬∃ k : Nat, k < m ∧ sd + 2 * (k : Int) = sd + r := by
    intro r hr ⟨k, _, he⟩; omega
  have hcov1 : (∃ i : Nat, i < m ∧ sa + (i : Int) = sd + 1) ∨ (∃ j : Nat, j < m ∧ sb + (j : Int) = sd + 1) := by
    rcases hcov (sd + 1) (by omega) (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hnot_d 1 (Or.inl rfl))
  have hcov3 : (∃ i : Nat, i < m ∧ sa + (i : Int) = sd + 3) ∨ (∃ j : Nat, j < m ∧ sb + (j : Int) = sd + 3) := by
    rcases hcov (sd + 3) (by omega) (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hnot_d 3 (Or.inr (Or.inl rfl)))
  have hcov5 : (∃ i : Nat, i < m ∧ sa + (i : Int) = sd + 5) ∨ (∃ j : Nat, j < m ∧ sb + (j : Int) = sd + 5) := by
    rcases hcov (sd + 5) (by omega) (by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hnot_d 5 (Or.inr (Or.inr rfl)))
  -- No contiguous interval `[s, s + m - 1]` disjoint from `{sd + 2k}` can hold two of `{sd+1, sd+3, sd+5}`
  have no_two : ∀ s : Int, (∀ i k : Nat, i < m → k < m → s + (i : Int) ≠ sd + 2 * (k : Int)) →
      ∀ r₁ r₂ : Int, (r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 1 ∧ r₂ = 5) ∨ (r₁ = 3 ∧ r₂ = 5) →
      (∃ i₁ : Nat, i₁ < m ∧ s + (i₁ : Int) = sd + r₁) →
      (∃ i₂ : Nat, i₂ < m ∧ s + (i₂ : Int) = sd + r₂) → False := by
    intro s hdisj r₁ r₂ hr ⟨i₁, hi₁, h1⟩ ⟨i₂, hi₂, h2⟩
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj (i₁ + 1) 1 (by omega) (by omega) (by omega)
    · exact hdisj (i₁ + 1) 1 (by omega) (by omega) (by omega)
    · exact hdisj (i₁ + 1) 2 (by omega) (by omega) (by omega)
  rcases hcov1 with ha1 | hb1 <;> rcases hcov3 with ha3 | hb3 <;> rcases hcov5 with ha5 | hb5
  · exact no_two sa hdisj_ad 1 3 (Or.inl ⟨rfl, rfl⟩) ha1 ha3
  · exact no_two sa hdisj_ad 1 3 (Or.inl ⟨rfl, rfl⟩) ha1 ha3
  · exact no_two sa hdisj_ad 1 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha1 ha5
  · exact no_two sb hdisj_bd 3 5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hb3 hb5
  · exact no_two sa hdisj_ad 3 5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ha3 ha5
  · exact no_two sb hdisj_bd 1 5 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hb1 hb5
  · exact no_two sb hdisj_bd 1 3 (Or.inl ⟨rfl, rfl⟩) hb1 hb3
  · exact no_two sb hdisj_bd 1 3 (Or.inl ⟨rfl, rfl⟩) hb1 hb3

/-- Mod-3 collision impossibility for `{|c₀|, |c₁|, |c₂|} = {1, 2, 3}` (`m ≥ 4`). -/
theorem no_triple_123 (m : Nat) (hm : 4 ≤ m) (sb sd : Int)
    (hb_rng : ∀ j : Nat, j < m → 1 ≤ sb + 2 * (j : Int) ∧ sb + 2 * (j : Int) ≤ 3 * (m : Int))
    (hd_rng : ∀ k : Nat, k < m → 1 ≤ sd + 3 * (k : Int) ∧ sd + 3 * (k : Int) ≤ 3 * (m : Int))
    (hdisj_bd : ∀ j k : Nat, j < m → k < m → sb + 2 * (j : Int) ≠ sd + 3 * (k : Int)) : False := by
  have hd0 := hd_rng 0 (by omega)
  have hdm := hd_rng (m - 1) (by omega)
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  rw [hm1] at hdm
  have hsd : 1 ≤ sd ∧ sd ≤ 3 := by omega
  have hit_of_mod : ∀ j : Nat, j < m → (sb + 2 * (j : Int)) % 3 = sd % 3 → False := by
    intro j hj hmod
    have hbj := hb_rng j hj
    let w := sb + 2 * (j : Int)
    have hge : sd ≤ w := by omega
    have hdiv : 3 * ((w - sd) / 3) = w - sd := by omega
    let k : Nat := ((w - sd) / 3).toNat
    have hk_eq : (k : Int) = (w - sd) / 3 := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < m := by omega
    exact hdisj_bd j k hj hk_lt (by omega)
  by_cases h0 : (sb + 2 * ((0 : Nat) : Int)) % 3 = sd % 3
  · exact hit_of_mod 0 (by omega) h0
  · by_cases h1 : (sb + 2 * ((1 : Nat) : Int)) % 3 = sd % 3
    · exact hit_of_mod 1 (by omega) h1
    · exact hit_of_mod 2 (by omega) (by omega)

/-- Helper: apply `no_triple_112` when lane `2` has `|c₂| = 2` and lanes `0, 1` have `|c₀| = |c₁| = 1`. -/
theorem kill_112 (m : Nat) (hm : 4 ≤ m) (x₀ c₀ x₁ c₁ x₂ c₂ : Int)
    (hp : SingleTriplePartition m x₀ c₀ x₁ c₁ x₂ c₂)
    (h0 : c₀ = 1 ∨ c₀ = -1) (h1 : c₁ = 1 ∨ c₁ = -1) (h2 : c₂ = 2 ∨ c₂ = -2) : False := by
  obtain ⟨sa, hsa⟩ := lane_norm_iff m x₀ c₀ 1 h0
  obtain ⟨sb, hsb⟩ := lane_norm_iff m x₁ c₁ 1 h1
  obtain ⟨sd, hsd⟩ := lane_norm_iff m x₂ c₂ 2 h2
  have hd_rng : ∀ k : Nat, k < m → 1 ≤ sd + 2 * (k : Int) ∧ sd + 2 * (k : Int) ≤ 3 * (m : Int) := by
    intro k hk
    obtain ⟨i, hi, he⟩ := (hsd (sd + 2 * (k : Int))).mpr ⟨k, hk, rfl⟩
    rw [← he]; exact (hp.in_range i hi).2.2
  have had : ∀ i k : Nat, i < m → k < m → sa + (i : Int) ≠ sd + 2 * (k : Int) := by
    intro i k hi hk he
    obtain ⟨i0, hi0, h0e⟩ := (hsa (sa + (i : Int))).mpr ⟨i, hi, by simp⟩
    obtain ⟨k0, hk0, h2e⟩ := (hsd (sd + 2 * (k : Int))).mpr ⟨k, hk, rfl⟩
    exact hp.disj02 i0 k0 hi0 hk0 (by omega)
  have hbd : ∀ j k : Nat, j < m → k < m → sb + (j : Int) ≠ sd + 2 * (k : Int) := by
    intro j k hj hk he
    obtain ⟨j0, hj0, h1e⟩ := (hsb (sb + (j : Int))).mpr ⟨j, hj, by simp⟩
    obtain ⟨k0, hk0, h2e⟩ := (hsd (sd + 2 * (k : Int))).mpr ⟨k, hk, rfl⟩
    exact hp.disj12 j0 k0 hj0 hk0 (by omega)
  have hcov : ∀ v : Int, 1 ≤ v → v ≤ 3 * (m : Int) →
      (∃ i : Nat, i < m ∧ sa + (i : Int) = v) ∨
      (∃ j : Nat, j < m ∧ sb + (j : Int) = v) ∨
      (∃ k : Nat, k < m ∧ sd + 2 * (k : Int) = v) := by
    intro v hv1 hv2
    rcases hp.covers v hv1 hv2 with h | h | h
    · left; obtain ⟨i, hi, he⟩ := (hsa v).mp h; exact ⟨i, hi, by simpa using he⟩
    · right; left; obtain ⟨j, hj, he⟩ := (hsb v).mp h; exact ⟨j, hj, by simpa using he⟩
    · right; right; exact (hsd v).mp h
  exact no_triple_112 m hm sa sb sd hd_rng had hbd hcov

/-- Helper: apply `no_triple_123` when lane `1` has `|c₁| = 2` and lane `2` has `|c₂| = 3`. -/
theorem kill_123 (m : Nat) (hm : 4 ≤ m) (x₁ c₁ x₂ c₂ : Int)
    (hr1 : ∀ i : Nat, i < m → 1 ≤ x₁ + c₁ * (i : Int) ∧ x₁ + c₁ * (i : Int) ≤ 3 * (m : Int))
    (hr2 : ∀ i : Nat, i < m → 1 ≤ x₂ + c₂ * (i : Int) ∧ x₂ + c₂ * (i : Int) ≤ 3 * (m : Int))
    (hdisj : ∀ i j : Nat, i < m → j < m → x₁ + c₁ * (i : Int) ≠ x₂ + c₂ * (j : Int))
    (h1 : c₁ = 2 ∨ c₁ = -2) (h2 : c₂ = 3 ∨ c₂ = -3) : False := by
  obtain ⟨sb, hsb⟩ := lane_norm_iff m x₁ c₁ 2 h1
  obtain ⟨sd, hsd⟩ := lane_norm_iff m x₂ c₂ 3 h2
  have hb_rng : ∀ j : Nat, j < m → 1 ≤ sb + 2 * (j : Int) ∧ sb + 2 * (j : Int) ≤ 3 * (m : Int) := by
    intro j hj
    obtain ⟨i, hi, he⟩ := (hsb (sb + 2 * (j : Int))).mpr ⟨j, hj, rfl⟩
    rw [← he]; exact hr1 i hi
  have hd_rng : ∀ k : Nat, k < m → 1 ≤ sd + 3 * (k : Int) ∧ sd + 3 * (k : Int) ≤ 3 * (m : Int) := by
    intro k hk
    obtain ⟨i, hi, he⟩ := (hsd (sd + 3 * (k : Int))).mpr ⟨k, hk, rfl⟩
    rw [← he]; exact hr2 i hi
  have hbd : ∀ j k : Nat, j < m → k < m → sb + 2 * (j : Int) ≠ sd + 3 * (k : Int) := by
    intro j k hj hk he
    obtain ⟨j0, hj0, h1e⟩ := (hsb (sb + 2 * (j : Int))).mpr ⟨j, hj, rfl⟩
    obtain ⟨k0, hk0, h2e⟩ := (hsd (sd + 3 * (k : Int))).mpr ⟨k, hk, rfl⟩
    exact hdisj j0 k0 hj0 hk0 (by omega)
  exact no_triple_123 m hm sb sd hb_rng hd_rng hbd

/-- Symmetry helpers to permute lanes in `SingleTriplePartition`. -/
theorem stp_swap02 (m : Nat) (x₀ c₀ x₁ c₁ x₂ c₂ : Int)
    (hp : SingleTriplePartition m x₀ c₀ x₁ c₁ x₂ c₂) :
    SingleTriplePartition m x₂ c₂ x₁ c₁ x₀ c₀ :=
  ⟨⟨hp.slopes_nonzero.2.2, hp.slopes_nonzero.2.1, hp.slopes_nonzero.1⟩,
   by have := hp.slopes_sum_zero; omega,
   fun i hi => ⟨(hp.in_range i hi).2.2, (hp.in_range i hi).2.1, (hp.in_range i hi).1⟩,
   fun i j hi hj h => hp.disj12 j i hj hi h.symm,
   fun i j hi hj h => hp.disj02 j i hj hi h.symm,
   fun i j hi hj h => hp.disj01 j i hj hi h.symm,
   fun v hv1 hv2 => by
     rcases hp.covers v hv1 hv2 with h | h | h
     · exact Or.inr (Or.inr h)
     · exact Or.inr (Or.inl h)
     · exact Or.inl h⟩

theorem stp_swap12 (m : Nat) (x₀ c₀ x₁ c₁ x₂ c₂ : Int)
    (hp : SingleTriplePartition m x₀ c₀ x₁ c₁ x₂ c₂) :
    SingleTriplePartition m x₀ c₀ x₂ c₂ x₁ c₁ :=
  ⟨⟨hp.slopes_nonzero.1, hp.slopes_nonzero.2.2, hp.slopes_nonzero.2.1⟩,
   by have := hp.slopes_sum_zero; omega,
   fun i hi => ⟨(hp.in_range i hi).1, (hp.in_range i hi).2.2, (hp.in_range i hi).2.1⟩,
   fun i j hi hj h => hp.disj02 i j hi hj h,
   fun i j hi hj h => hp.disj01 i j hi hj h,
   fun i j hi hj h => hp.disj12 j i hj hi h.symm,
   fun v hv1 hv2 => by
     rcases hp.covers v hv1 hv2 with h | h | h
     · exact Or.inl h
     · exact Or.inr (Or.inr h)
     · exact Or.inr (Or.inl h)⟩

/-- Classification of nonzero integer triples in `[-3, 3]` summing to `0`:
    every such triple is a permutation of `{±1, ±1, ∓2}` or `{±1, ±2, ∓3}`. -/
theorem triple_slopes_classify (c₀ c₁ c₂ : Int)
    (hb0 : -3 ≤ c₀ ∧ c₀ ≤ 3) (hb1 : -3 ≤ c₁ ∧ c₁ ≤ 3) (hb2 : -3 ≤ c₂ ∧ c₂ ≤ 3)
    (hnz : c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0) (hsum : c₀ + c₁ + c₂ = 0) :
    ((c₂ = 2 ∨ c₂ = -2) ∧ (c₀ = 1 ∨ c₀ = -1) ∧ (c₁ = 1 ∨ c₁ = -1)) ∨
    ((c₁ = 2 ∨ c₁ = -2) ∧ (c₀ = 1 ∨ c₀ = -1) ∧ (c₂ = 1 ∨ c₂ = -1)) ∨
    ((c₀ = 2 ∨ c₀ = -2) ∧ (c₂ = 1 ∨ c₂ = -1) ∧ (c₁ = 1 ∨ c₁ = -1)) ∨
    ((c₁ = 2 ∨ c₁ = -2) ∧ (c₂ = 3 ∨ c₂ = -3)) ∨
    ((c₂ = 2 ∨ c₂ = -2) ∧ (c₁ = 3 ∨ c₁ = -3)) ∨
    ((c₀ = 2 ∨ c₀ = -2) ∧ (c₂ = 3 ∨ c₂ = -3)) ∨
    ((c₂ = 2 ∨ c₂ = -2) ∧ (c₀ = 3 ∨ c₀ = -3)) ∨
    ((c₀ = 2 ∨ c₀ = -2) ∧ (c₁ = 3 ∨ c₁ = -3)) ∨
    ((c₁ = 2 ∨ c₁ = -2) ∧ (c₀ = 3 ∨ c₀ = -3)) := by
  have hc0 : c₀ = -3 ∨ c₀ = -2 ∨ c₀ = -1 ∨ c₀ = 1 ∨ c₀ = 2 ∨ c₀ = 3 := by omega
  have hc1 : c₁ = -3 ∨ c₁ = -2 ∨ c₁ = -1 ∨ c₁ = 1 ∨ c₁ = 2 ∨ c₁ = 3 := by omega
  rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  omega

/-- **Theorem 3 (Single-Block Triple Impossibility).**
    For EVERY `m ≥ 4`, NO single 3-lane constant-sum block `(x₀, c₀), (x₁, c₁), (x₂, c₂)`
    with `c₀ + c₁ + c₂ = 0` and nonzero slopes can partition `{1, …, 3m}`.
    Hence every valid 5:3 triple block (in `E` or `O`) requires at least 2 coupled blocks. -/
theorem no_single_block_triple (m : Nat) (hm : 4 ≤ m) (x₀ c₀ x₁ c₁ x₂ c₂ : Int)
    (hp : SingleTriplePartition m x₀ c₀ x₁ c₁ x₂ c₂) : False := by
  have hb0 := lane_slope_le_three m hm x₀ c₀ (fun i hi => (hp.in_range i hi).1)
  have hb1 := lane_slope_le_three m hm x₁ c₁ (fun i hi => (hp.in_range i hi).2.1)
  have hb2 := lane_slope_le_three m hm x₂ c₂ (fun i hi => (hp.in_range i hi).2.2)
  rcases triple_slopes_classify c₀ c₁ c₂ hb0 hb1 hb2 hp.slopes_nonzero hp.slopes_sum_zero with
    ⟨h2, h0, h1⟩ | ⟨h1, h0, h2⟩ | ⟨h0, h2, h1⟩ |
    ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h0, h2⟩ | ⟨h2, h0⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact kill_112 m hm x₀ c₀ x₁ c₁ x₂ c₂ hp h0 h1 h2
  · exact kill_112 m hm x₀ c₀ x₂ c₂ x₁ c₁ (stp_swap12 m _ _ _ _ _ _ hp) h0 h2 h1
  · exact kill_112 m hm x₂ c₂ x₁ c₁ x₀ c₀ (stp_swap02 m _ _ _ _ _ _ hp) h2 h1 h0
  · exact kill_123 m hm x₁ c₁ x₂ c₂ (fun i hi => (hp.in_range i hi).2.1)
      (fun i hi => (hp.in_range i hi).2.2) hp.disj12 h1 h2
  · exact kill_123 m hm x₂ c₂ x₁ c₁ (fun i hi => (hp.in_range i hi).2.2)
      (fun i hi => (hp.in_range i hi).2.1) (fun i j hi hj h => hp.disj12 j i hj hi h.symm) h2 h1
  · exact kill_123 m hm x₀ c₀ x₂ c₂ (fun i hi => (hp.in_range i hi).1)
      (fun i hi => (hp.in_range i hi).2.2) hp.disj02 h0 h2
  · exact kill_123 m hm x₂ c₂ x₀ c₀ (fun i hi => (hp.in_range i hi).2.2)
      (fun i hi => (hp.in_range i hi).1) (fun i j hi hj h => hp.disj02 j i hj hi h.symm) h2 h0
  · exact kill_123 m hm x₀ c₀ x₁ c₁ (fun i hi => (hp.in_range i hi).1)
      (fun i hi => (hp.in_range i hi).2.1) hp.disj01 h0 h1
  · exact kill_123 m hm x₁ c₁ x₀ c₀ (fun i hi => (hp.in_range i hi).2.1)
      (fun i hi => (hp.in_range i hi).1) (fun i j hi hj h => hp.disj01 j i hj hi h.symm) h1 h0

/-! ## 4. Direct Ceiling on `E34OE.distinctSumCount` for ANY Flat `L`-Tuple `E_L ‖ O_flat` -/

theorem rangeSum_L_step_ge (π : Nat → Nat) (L C d k : Nat)
    (hblk : ∀ j, j < k → C ≤ rangeSum π (L * j) L + d) :
    ∀ j, j ≤ k → j * C ≤ rangeSum π 0 (L * j) + j * d := by
  intro j
  induction j with
  | zero => intro _; simp [rangeSum]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hstep := hblk j (by omega)
    have e1 : L * (j + 1) = L * j + L := by rw [Nat.mul_add, Nat.mul_one]
    rw [e1, rangeSum_add, Nat.zero_add, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
    omega

theorem sumTo_L_step_ge_tol (π : Nat → Nat) (L C d k : Nat)
    (hblk : ∀ j, j < k → C ≤ rangeSum π (L * j) L + d) :
    L * sumTo (fun j => j * C) k ≤
      sumTo (rangeSum π 0) (L * k) + L * d * sumTo (fun j => j) k := by
  have hpre := rangeSum_L_step_ge π L C d k hblk
  have hstep : ∀ j, j ≤ k →
      L * sumTo (fun a => a * C) j ≤
        sumTo (rangeSum π 0) (L * j) + L * d * sumTo (fun a => a) j := by
    intro j
    induction j with
    | zero => intro _; simp [sumTo]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have e1 : L * (j + 1) = L * j + L := by rw [Nat.mul_add, Nat.mul_one]
      rw [e1, sumTo_split (rangeSum π 0) (L * j) L]
      have hpiece : L * (j * C) ≤
          sumTo (fun t => rangeSum π 0 (L * j + t)) L + L * (j * d) := by
        have hpt : ∀ t, t < L → j * C ≤ rangeSum π 0 (L * j + t) + j * d := by
          intro t _
          have h1 := hpre j (by omega)
          have h2 := pre_mono π (L * j) t
          omega
        have hs := sumTo_le_of_le (fun _ => j * C)
          (fun t => rangeSum π 0 (L * j + t) + j * d) L hpt
        rw [sumTo_const, sumTo_add, sumTo_const] at hs
        exact hs
      have esC : sumTo (fun a => a * C) (j + 1) = sumTo (fun a => a * C) j + j * C := rfl
      have esId : sumTo (fun a => a) (j + 1) = sumTo (fun a => a) j + j := rfl
      have eLd : L * d * j = L * (j * d) := by
        rw [Nat.mul_assoc, Nat.mul_comm d j]
      rw [esC, esId, Nat.mul_add, Nat.mul_add, eLd]
      omega
  exact hstep k (Nat.le_refl k)

/-- **Theorem 4 (Universal Flat `L`-Tuple `E_L ‖ O_flat` Ceiling: `3/8` for EVERY `L ≥ 1`).**
    For ANY tuple size `L ≥ 1` (pairs `L = 2`, triples `L = 3`, non-paired/irreducible quads `L = 4`,
    quintuples `L = 5`, sextuples `L = 6`, …) and ANY additive tolerance `d : Nat`
    (`d = 0` for exact flat even `L`; `d ≥ 1` for flat odd `L` such as `18m + 2, 18m + 4` where
    `odd_L_no_exact_flat_even_tuple` forbids `d = 0`): if the even half `E` of length `2h = L * k`
    consists of `k` flat `L`-tuples satisfying `L * (2h + 1) ≤ rangeSum π (L * j) L + d`, followed
    by `O_flat`, then
    `8 * distinctSumCount (4 * h) π ≤ 3 * (4 * h)² + (7 + L + d) * (4 * h) + 2 * L` (`≤ 3/8 + O((L+d)/n)`).
    (And for ANY non-flat `E_L`, `PairedSplitBounds.eo_flat_19_48` already gives `≤ 19/48`.) -/
theorem eo_flat_any_flat_L_tuple_3_8 (h L k d : Nat) (hLk : L * k = 2 * h)
    (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hflatE : ∀ j, j < k → L * (2 * h + 1) ≤ rangeSum π (L * j) L + d)
    (hpairO : ∀ j, j < h → π (2 * h + 2 * j) + π (2 * h + 2 * j + 1) = 4 * h) :
    8 * distinctSumCount (4 * h) π ≤
      3 * ((4 * h) * (4 * h)) + (7 + L + d) * (4 * h) + 2 * L := by
  by_cases hh0 : h = 0
  · subst hh0; simp [distinctSumCount, allConsecSums]
  · have hh : 1 ≤ h := by omega
    have hL1 : 1 ≤ L := by
      by_cases hL0 : L = 0
      · subst hL0; simp at hLk; omega
      · omega
    have hM := eo_flat_master h hh π hp heven hodd hpairO
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp heven hpairO)
    let C := L * (2 * h + 1)
    have hGeo := sumTo_L_step_ge_tol π L C d k hflatE
    rw [hLk] at hGeo
    -- Bound the tolerance term: 2 * (L * d * sumTo id k) ≤ 4 * (d * (h * h))
    have htol : 2 * (L * d * sumTo (fun j => j) k) ≤ 4 * (d * (h * h)) := by
      have hi := two_mul_sumId k
      have hk_le : k ≤ 2 * h := by
        have : 1 * k ≤ L * k := Nat.mul_le_mul_right k hL1
        omega
      have hLkk : L * (k * k) ≤ 4 * (h * h) := by
        calc L * (k * k)
            = (L * k) * k := (Nat.mul_assoc L k k).symm
          _ = (2 * h) * k := by rw [hLk]
          _ ≤ (2 * h) * (2 * h) := Nat.mul_le_mul_left (2 * h) hk_le
          _ = 4 * (h * h) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      calc 2 * (L * d * sumTo (fun j => j) k)
          = d * (L * (2 * sumTo (fun j => j) k)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm 2 L, Nat.mul_left_comm 2 d,
                  Nat.mul_left_comm L d]
        _ ≤ d * (L * (k * k)) := by
              apply Nat.mul_le_mul_left d
              apply Nat.mul_le_mul_left L
              omega
        _ ≤ d * (4 * (h * h)) := Nat.mul_le_mul_left d hLkk
        _ = 4 * (d * (h * h)) := Nat.mul_left_comm d 4 (h * h)
    -- Exact sum: 2 * sumTo (fun a => a * C) k + k * C = k * k * C
    have hsumC : 2 * sumTo (fun a => a * C) k + k * C = k * k * C := by
      have hmul : sumTo (fun a => a * C) k = C * sumTo (fun a => a) k := by
        rw [← sumTo_mul_left]
        exact sumTo_ext _ _ k (fun a _ => Nat.mul_comm a C)
      rw [hmul]
      have hi := two_mul_sumId k
      have e1 : 2 * (C * sumTo (fun a => a) k) = C * (2 * sumTo (fun a => a) k) :=
        Nat.mul_left_comm 2 C _
      have e2 : C * (2 * sumTo (fun a => a) k) + C * k = C * (k * k) := by
        rw [← Nat.mul_add, hi]
      have e3 : C * k = k * C := Nat.mul_comm C k
      have e4 : C * (k * k) = k * k * C := Nat.mul_comm C (k * k)
      omega
    have hLmul : L * (2 * sumTo (fun a => a * C) k) + L * (k * C) = L * (k * k * C) := by
      rw [← Nat.mul_add, hsumC]
    have eLkC : L * (k * C) = 4 * (L * (h * h)) + 2 * (L * h) := by
      have a1 : L * (k * C) = (L * k) * C := (Nat.mul_assoc L k C).symm
      rw [a1, hLk]
      show (2 * h) * (L * (2 * h + 1)) = _
      rw [Nat.mul_left_comm (2 * h) L, Nat.mul_add, Nat.mul_one]
      have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      rw [a2, Nat.mul_add, Nat.mul_left_comm L 4 (h * h), Nat.mul_left_comm L 2 h]
    have eLkkC : L * (k * k * C) = 8 * (h * (h * h)) + 4 * (h * h) := by
      have a1 : L * (k * k * C) = (L * k) * (L * k) * (2 * h + 1) := by
        show L * (k * k * (L * (2 * h + 1))) = _
        calc L * (k * k * (L * (2 * h + 1)))
            = L * (k * (k * (L * (2 * h + 1)))) := by rw [Nat.mul_assoc k k]
          _ = L * (k * ((L * k) * (2 * h + 1))) := by rw [← Nat.mul_assoc k L, Nat.mul_comm k L]
          _ = (L * k) * ((L * k) * (2 * h + 1)) := by rw [← Nat.mul_assoc L k]
          _ = (L * k) * (L * k) * (2 * h + 1) := by rw [← Nat.mul_assoc]
      have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      have a3 : 4 * (h * h) * (2 * h) = 8 * (h * (h * h)) := by
        rw [Nat.mul_comm (4 * (h * h)) (2 * h), Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
      rw [a1, hLk, a2, Nat.mul_add, Nat.mul_one, a3]
    have e2L : L * (2 * sumTo (fun a => a * C) k) = 2 * (L * sumTo (fun a => a * C) k) :=
      Nat.mul_left_comm L 2 _
    rw [e2L, eLkC, eLkkC] at hLmul
    let Q := sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h)
    have hD' : 4 * h * Q + sumTo (rangeSum π 0) (2 * h) ≤ 8 * (h * (h * h)) + 8 * (h * h) := hD
    have h8hQ : h * (8 * Q) ≤ h * (8 * (h * h) + (12 + 4 * L + 4 * d) * h + 2 * L) := by
      have ea : h * (8 * Q) = 2 * (4 * h * Q) := by
        have : 8 * Q = 2 * (4 * Q) := by omega
        rw [this, Nat.mul_left_comm h 2, Nat.mul_left_comm h 4, Nat.mul_assoc]
      have eb : h * (8 * (h * h) + (12 + 4 * L + 4 * d) * h + 2 * L) =
          8 * (h * (h * h)) + 12 * (h * h) + 4 * (L * (h * h)) + 4 * (d * (h * h)) + 2 * (L * h) := by
        simp only [Nat.mul_add, Nat.add_mul]
        have b1 : h * (8 * (h * h)) = 8 * (h * (h * h)) := Nat.mul_left_comm h 8 (h * h)
        have b2 : h * (12 * h) = 12 * (h * h) := Nat.mul_left_comm h 12 h
        have b3 : h * (4 * L * h) = 4 * (L * (h * h)) := by
          rw [Nat.mul_assoc 4 L h, Nat.mul_left_comm h 4, Nat.mul_left_comm h L]
        have b4 : h * (4 * d * h) = 4 * (d * (h * h)) := by
          rw [Nat.mul_assoc 4 d h, Nat.mul_left_comm h 4, Nat.mul_left_comm h d]
        have b5 : h * (2 * L) = 2 * (L * h) := by
          rw [Nat.mul_left_comm h 2 L, Nat.mul_comm h L]
        omega
      rw [ea, eb]
      omega
    have hQ : 8 * Q ≤ 8 * (h * h) + (12 + 4 * L + 4 * d) * h + 2 * L :=
      Nat.le_of_mul_le_mul_left h8hQ (by omega : 0 < h)
    have eO : (3 * h + 1) * h = 3 * (h * h) + h := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have eN2 : (4 * h) * (4 * h) = 16 * (h * h) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
    have eLin : (7 + L + d) * (4 * h) = 28 * h + 4 * (L * h) + 4 * (d * h) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_left_comm L 4 h, Nat.mul_left_comm d 4 h]; omega
    have eQlin : (12 + 4 * L + 4 * d) * h = 12 * h + 4 * (L * h) + 4 * (d * h) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4 L h, Nat.mul_assoc 4 d h]
    rw [eQlin] at hQ
    rw [eO] at hM
    change distinctSumCount (4 * h) π ≤ 3 * (h * h) + h + (2 * (h * h) + h) + Q at hM
    rw [eN2, eLin]
    omega

end E34FiveThreeTuples

#print axioms E34FiveThreeTuples.five_three_odd_paired_succ
#print axioms E34FiveThreeTuples.five_three_atomic_decomp
#print axioms E34FiveThreeTuples.five_three_perm_atomic_decomp
#print axioms E34FiveThreeTuples.even_block_pair_drifts_zero
#print axioms E34FiveThreeTuples.odd_block_fuse2_pair_drifts_zero
#print axioms E34FiveThreeTuples.triple_fused_pair_slopes
#print axioms E34FiveThreeTuples.odd_len_uniform_slope_ne_zero
#print axioms E34FiveThreeTuples.odd_lane_block_nonuniform
#print axioms E34FiveThreeTuples.odd_L_no_exact_flat_even_tuple
#print axioms E34FiveThreeTuples.no_single_block_triple
#print axioms E34FiveThreeTuples.eo_flat_any_flat_L_tuple_3_8

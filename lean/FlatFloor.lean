/-
  FlatFloor.lean — the floor of the flat class (FAM-148, CNT-18).

  Scope `PAIRED`: any sequence `v` of positive values, distinct on positions 0 … 2m-1, in which every adjacent pair
  (positions 2k, 2k+1) has the same sum C.  No parity assumption, and the values need not be a permutation of 1 … n.

  Main theorem `E34OE.flat_floor`:   (m + 1) · m ≤ distinctSumCount (2m) v,   so   S ≥ n²/4 + n/2   for n = 2m.

  Corollary `E34OE.flat_floor_perm`: the same for a permutation of 1 … 2m in adjacent pairs of sum 2m + 1.

  Proof.  For 0 ≤ a ≤ b < m the run from position 2a to 2b has the sum (b - a)·C + v(2b); for 0 ≤ b < a ≤ m the run
  from 2b+1 to 2a-1 has the sum (a - 1 - b)·C + v(2b+1).  Every value is below C, so such a sum determines its
  multiple of C and its last term; the values are distinct, so the last term determines the position, hence a and b.
  That is (m + 1)·m different sums.

  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.  Imports `OEUpper`, so `distinctSumCount` is the S(π)
  of the 7/16 proof and of the lower-bound proofs.

  Build (with LEAN_PATH set to this folder):   lean -o OEUpper.olean OEUpper.lean ;  lean FlatFloor.lean
-/
import OEUpper
set_option autoImplicit false

namespace E34OE

/-- A run of j whole pairs starting at an even position has the sum j·C. -/
theorem pairs_sum (v : Nat → Nat) (C m : Nat) (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C) :
    ∀ j a, a + j ≤ m → rangeSum v (2 * a) (2 * j) = j * C := by
  intro j
  induction j with
  | zero => intro a _; simp [rangeSum]
  | succ j ih =>
    intro a h
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [e, rangeSum, rangeSum, ih a (by omega)]
    have hp := hpair (a + j) (by omega)
    have e1 : 2 * a + 2 * j = 2 * (a + j) := by omega
    have e2 : 2 * a + (2 * j + 1) = 2 * (a + j) + 1 := by omega
    have e3 : (j + 1) * C = j * C + C := by rw [Nat.add_mul, Nat.one_mul]
    rw [e1, e2, e3]; omega

/-- The run from position 2a to 2b. -/
theorem seg_even (v : Nat → Nat) (C m : Nat) (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C)
    (a b : Nat) (hab : a ≤ b) (hb : b < m) : segSum v (2 * a) (2 * b) = (b - a) * C + v (2 * b) := by
  unfold segSum
  have e : 2 * b + 1 - 2 * a = 2 * (b - a) + 1 := by omega
  rw [e, rangeSum, pairs_sum v C m hpair (b - a) a (by omega)]
  have e1 : 2 * a + 2 * (b - a) = 2 * b := by omega
  rw [e1]

/-- The run from position 2b+1 to 2a-1, for b < a. -/
theorem seg_odd (v : Nat → Nat) (C m : Nat) (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C)
    (a b : Nat) (hba : b < a) (ha : a ≤ m) :
    segSum v (2 * b + 1) (2 * a - 1) = (a - 1 - b) * C + v (2 * b + 1) := by
  unfold segSum
  have e : 2 * a - 1 + 1 - (2 * b + 1) = 1 + 2 * (a - 1 - b) := by omega
  rw [e, rangeSum_add]
  have e1 : 2 * b + 1 + 1 = 2 * (b + 1) := by omega
  rw [e1, pairs_sum v C m hpair (a - 1 - b) (b + 1) (by omega)]
  simp [rangeSum]; omega

/-- A run inside positions 0 … n-1 is in the list of all runs. -/
theorem seg_mem (n : Nat) (π : Nat → Nat) (u w : Nat) (huw : u ≤ w) (hw : w < n) :
    segSum π u w ∈ allConsecSums n π := by
  unfold allConsecSums
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨w - u, List.mem_range.mpr (by omega), ?_⟩
  have e : u + (w - u) = w := by omega
  rw [e]

/-- The sum attached to the index i = a·m + b (a ≤ m, b < m). -/
def flatSum (v : Nat → Nat) (C m i : Nat) : Nat :=
  if i / m ≤ i % m then (i % m - i / m) * C + v (2 * (i % m)) else (i / m - 1 - i % m) * C + v (2 * (i % m) + 1)

/-- q·C + x = q'·C + x' with x, x' < C gives q = q' and x = x'. -/
theorem div_unique (C q q' x x' : Nat) (hx : x < C) (hx' : x' < C) (h : q * C + x = q' * C + x') :
    q = q' ∧ x = x' := by
  have hC : 0 < C := by omega
  have h1 : (q * C + x) / C = q := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hx]; rfl
  have h2 : (q' * C + x') / C = q' := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hx']; rfl
  have hq : q = q' := by rw [← h1, ← h2, h]
  subst hq
  exact ⟨rfl, by omega⟩

/-- **The floor of the flat class.**  Positive values, distinct on positions 0 … 2m-1, in adjacent pairs of one
    sum C, have at least (m + 1)·m distinct run sums. -/
theorem flat_floor (m C : Nat) (v : Nat → Nat)
    (hpos : ∀ i, i < 2 * m → 1 ≤ v i)
    (hinj : ∀ i j, i < 2 * m → j < 2 * m → v i = v j → i = j)
    (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C) :
    (m + 1) * m ≤ distinctSumCount (2 * m) v := by
  -- every value is below C
  have hlt : ∀ i, i < 2 * m → v i < C := by
    intro i hi
    have hp := hpair (i / 2) (by omega)
    have h0 := hpos (2 * (i / 2)) (by omega)
    have h1 := hpos (2 * (i / 2) + 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have e : 2 * (i / 2) = i := by omega
      rw [e] at hp h1; omega
    · have e : 2 * (i / 2) + 1 = i := by omega
      rw [e] at hp; omega
  let L := (List.range ((m + 1) * m)).map (flatSum v C m)
  have hlen : L.length = (m + 1) * m := by simp [L]
  -- the index i = a·m + b
  have hidx : ∀ i, i < (m + 1) * m → 0 < m ∧ i % m < m ∧ i / m ≤ m ∧ i = (i / m) * m + i % m := by
    intro i hi
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hi
      · exact h
    refine ⟨hm, Nat.mod_lt _ hm, ?_, ?_⟩
    · have := (Nat.div_lt_iff_lt_mul hm).mpr hi; omega
    · have := Nat.div_add_mod i m; rw [Nat.mul_comm] at this; omega
  have hnd : L.Nodup := by
    refine nodup_map_on (flatSum v C m) _ List.nodup_range ?_
    intro i hi j hj hf
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    obtain ⟨hm, hbi, hai, hei⟩ := hidx i hi'
    obtain ⟨_, hbj, haj, hej⟩ := hidx j hj'
    unfold flatSum at hf
    -- positions of the last terms
    by_cases ci : i / m ≤ i % m <;> by_cases cj : j / m ≤ j % m
    · simp only [ci, cj, ↓reduceIte] at hf
      have ⟨hq, hx⟩ := div_unique C _ _ _ _ (hlt _ (by omega)) (hlt _ (by omega)) hf
      have hb := hinj _ _ (by omega) (by omega) hx
      have hbb : i % m = j % m := by omega
      have haa : i / m = j / m := by omega
      rw [hei, hej, haa, hbb]
    · simp only [ci, cj, ↓reduceIte] at hf
      have ⟨_, hx⟩ := div_unique C _ _ _ _ (hlt _ (by omega)) (hlt _ (by omega)) hf
      have hb := hinj _ _ (by omega) (by omega) hx
      omega
    · simp only [ci, cj, ↓reduceIte] at hf
      have ⟨_, hx⟩ := div_unique C _ _ _ _ (hlt _ (by omega)) (hlt _ (by omega)) hf
      have hb := hinj _ _ (by omega) (by omega) hx
      omega
    · simp only [ci, cj, ↓reduceIte] at hf
      have ⟨hq, hx⟩ := div_unique C _ _ _ _ (hlt _ (by omega)) (hlt _ (by omega)) hf
      have hb := hinj _ _ (by omega) (by omega) hx
      have hbb : i % m = j % m := by omega
      have haa : i / m = j / m := by omega
      rw [hei, hej, haa, hbb]
  have hsub : ∀ s ∈ L, s ∈ (allConsecSums (2 * m) v).eraseDups := by
    intro s hs
    rw [List.mem_eraseDups]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi' := List.mem_range.mp hi
    obtain ⟨hm, hb, ha, _⟩ := hidx i hi'
    unfold flatSum
    by_cases c : i / m ≤ i % m
    · simp only [c, ↓reduceIte]
      rw [← seg_even v C m hpair (i / m) (i % m) c hb]
      exact seg_mem (2 * m) v _ _ (by omega) (by omega)
    · simp only [c, ↓reduceIte]
      rw [← seg_odd v C m hpair (i / m) (i % m) (by omega) ha]
      exact seg_mem (2 * m) v _ _ (by omega) (by omega)
  have := length_le_of_nodup_subset hnd hsub
  unfold distinctSumCount
  omega

/-- The same for a permutation of 1 … 2m in adjacent pairs of sum 2m + 1: S ≥ (m + 1)·m = n²/4 + n/2. -/
theorem flat_floor_perm (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair : ∀ k, k < m → π (2 * k) + π (2 * k + 1) = 2 * m + 1) :
    (m + 1) * m ≤ distinctSumCount (2 * m) π :=
  flat_floor m (2 * m + 1) π (fun i hi => (hp.1 i hi).1) hp.2.1 hpair

/-- In n = 2m: 4·(m + 1)·m = n² + 2n. -/
theorem flat_floor_form (m : Nat) : 4 * ((m + 1) * m) = (2 * m) * (2 * m) + 2 * (2 * m) := by
  have h : 2 * m * (2 * m) = 4 * (m * m) := by rw [Nat.mul_mul_mul_comm]
  rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega

end E34OE

#print axioms E34OE.flat_floor
#print axioms E34OE.flat_floor_perm

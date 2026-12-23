/-
  SnakeRetention.lean (2026-12-16):
  Core Lean 4 formalization of:
    1. Exact 1/4 snake `snakeSeq m` (`1, 2m, 2, 2m-1, ..., m, m+1`), its `IsPerm`,
       exact `FixedParityOne` (`5:3` in the odd colour, `oddPos % 2 = 1` on every even entry),
       and complete `1/4` sandwich `m(m + 1) ≤ S(snakeSeq m) ≤ m² + 3m`.
    2. Generalized `L`-periodic constant-block-sum `r`-edit dead-triangle retention
       (`periodic_block_r_edit_bound`, scope `ALL` / `DESIGN`): if `π` agrees with any
       constant-block-sum `L`-periodic sequence (block sum `C`) off at most `r` broken
       blocks `B`, then all block-boundary runs `(L·p₁, L·p₂)` (`0 ≤ p₁ < p₂ ≤ M`) take
       at most `M · (r + 1)(r + 2) / 2` distinct sums.
    3. Snake `r`-broken-pairs & arbitrary `k`-swap retention theorems
       (`snake_r_broken_pairs_bound`, `snake_k_swaps_bound`, scope `ALL` around `snakeSeq m`):
       for ANY `k` arbitrary transpositions applied to `snakeSeq m` (`n = 2m`),
         `4 · S(applySwaps sws (snakeSeq m)) ≤ n² + 2(4k² + 10k + 3)n`,
       proving `S(π)/n² ≤ 1/4 + O(k²/n) → 1/4` on the entire `o(√n)`-swap ball around the
       1/4 snake directly on `E34OE.distinctSumCount`.
    4. Reverse `min_digit` quarter ceiling (`minDigit_all_patterns_quarter_cap`, scope `DESIGN`):
       for EVERY base `b ≥ 2`, EVERY depth `k ≥ 1`, and EVERY valid pattern `(pi, e)` — even
       when maximizing over all `b!(b-1)!` patterns — `FF, GG ≤ b(b-1) + 1` and `GF ≤ b²`,
       so `S(2·b^k) ≤ ((b(b-1)+1)^k - 1)/2 + ((b(b-1)+1)^k - 1)/2 + b^(2k) + 2·b^k`
       (`≤ 1/4 + O((1 - 1/b)^k)` asymptotically).

  Core Lean 4.37.0 (Init-only): no Mathlib, no `sorry`, no `native_decide`.
  Standard axioms only: `[propext, Classical.choice, Quot.sound]`.
  Build from `erdos34_research/lean_oe/`:
    LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean
    LEAN_PATH=. lean -o Layouts.olean Layouts.lean
    LEAN_PATH=. lean -o FixedParity.olean FixedParity.lean
    LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean
    LEAN_PATH=. lean -o QColourAtomicDefect.olean QColourAtomicDefect.lean
    LEAN_PATH=. lean -o DigitAdditiveDefect.olean DigitAdditiveDefect.lean
    LEAN_PATH=. lean SnakeRetention.lean
-/
import FixedParity
import DigitAdditiveDefect

set_option autoImplicit false

namespace E34SnakeRetention

open E34OE
open E34DigitAdditiveDefect

/-! ## Section 1: Strictly sorted lists and segment counting -/

/-- `StrictSorted l` means `l` is strictly increasing: `b₀ < b₁ < … < b_{r-1}`. -/
def StrictSorted : List Nat → Prop
  | [] => True
  | a :: as => (∀ x ∈ as, a < x) ∧ StrictSorted as

theorem strictSorted_nodup : ∀ {l : List Nat}, StrictSorted l → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, ⟨hgt, hs⟩ =>
    List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hgt a hmem), strictSorted_nodup hs⟩

/-- Insert `x` into a strictly sorted list without creating duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as =>
    if x < a then x :: a :: as
    else if x = a then a :: as
    else a :: insertSorted x as

theorem mem_insertSorted (x y : Nat) :
    ∀ l : List Nat, y ∈ insertSorted x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertSorted]
  | a :: as => by
    simp only [insertSorted]
    by_cases h1 : x < a
    · simp [h1]
    · by_cases h2 : x = a
      · subst h2
        have hlt : ¬ x < x := Nat.lt_irrefl x
        simp only [hlt, ↓reduceIte, List.mem_cons]
        constructor
        · intro h; rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | (rfl | h)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, mem_insertSorted x y as]
        constructor
        · intro h; rcases h with rfl | (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem insertSorted_strictSorted (x : Nat) :
    ∀ {l : List Nat}, StrictSorted l → StrictSorted (insertSorted x l)
  | [], _ => ⟨fun _ h => by simp at h, trivial⟩
  | a :: as, ⟨hgt, hs⟩ => by
    simp only [insertSorted]
    split
    · next h1 =>
      simp only [StrictSorted]
      refine ⟨?_, hgt, hs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact Nat.lt_trans h1 (hgt y hy')
    · next h1 =>
      split
      · exact ⟨hgt, hs⟩
      · next h2 =>
        simp only [StrictSorted]
        refine ⟨?_, insertSorted_strictSorted x hs⟩
        intro y hy
        rcases (mem_insertSorted x y as).mp hy with rfl | hy'
        · omega
        · exact hgt y hy'

theorem length_insertSorted_le (x : Nat) :
    ∀ l : List Nat, (insertSorted x l).length ≤ l.length + 1
  | [] => by simp [insertSorted]
  | a :: as => by
    simp only [insertSorted]
    split
    · simp
    · split
      · exact Nat.le_succ _
      · simp only [List.length_cons]
        have := length_insertSorted_le x as
        omega

/-- Number of broken indices strictly below `p`. -/
def segId (B : List Nat) (p : Nat) : Nat := (B.filter (· < p)).length

/-- Sum of block sums for the first `s` broken blocks in `B`. -/
def brokenPrefixSum (π : Nat → Nat) (L : Nat) (B : List Nat) (s : Nat) : Nat :=
  ((B.take s).map fun b => rangeSum π (L * b) L).sum

theorem segId_le_len (B : List Nat) (p : Nat) : segId B p ≤ B.length :=
  List.length_filter_le _ _

theorem segId_mono (B : List Nat) {p1 p2 : Nat} (hle : p1 ≤ p2) :
    segId B p1 ≤ segId B p2 := by
  induction B with
  | nil => simp [segId]
  | cons a as ih =>
    simp only [segId, List.filter_cons]
    by_cases h1 : a < p1
    · have h2 : a < p2 := by omega
      simp only [decide_eq_true h1, decide_eq_true h2]
      simp only [↓reduceIte, List.length_cons]
      exact Nat.add_le_add_right ih 1
    · by_cases h2 : a < p2
      · simp only [decide_eq_false h1, decide_eq_true h2]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        exact Nat.le_trans ih (Nat.le_succ _)
      · simp only [decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem segId_le_self {B : List Nat} (hs : StrictSorted B) (p : Nat) : segId B p ≤ p := by
  have hnd : (B.filter (· < p)).Nodup := (strictSorted_nodup hs).filter _
  have hsub : ∀ x ∈ B.filter (· < p), x ∈ List.range p := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.mem_range.mpr (by simpa using hx.2)
  have hle := length_le_of_nodup_subset hnd hsub
  simpa [segId, List.length_range] using hle

theorem filter_lt_eq_take_segId :
    ∀ {B : List Nat}, StrictSorted B → ∀ p : Nat, B.filter (· < p) = B.take (segId B p)
  | [], _, _ => by simp [segId]
  | a :: as, ⟨hgt, hs⟩, p => by
    by_cases hap : a < p
    · have ht : decide (a < p) = true := decide_eq_true hap
      simp only [segId, List.filter_cons, ht, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg (a :: ·) (filter_lt_eq_take_segId hs p)
    · have hf : decide (a < p) = false := decide_eq_false hap
      have hall : as.filter (· < p) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hax := hgt x hx
        simp; omega
      simp only [segId, List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, hall, List.length_nil,
        List.take_zero]

theorem filter_lt_succ_of_not_mem (B : List Nat) (p : Nat) (hnot : p ∉ B) :
    B.filter (· < p + 1) = B.filter (· < p) := by
  induction B with
  | nil => simp
  | cons a as ih =>
    have hne : a ≠ p := fun h => hnot (by simp [h])
    have hnot' : p ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
    have hiff : (a < p + 1) ↔ (a < p) := by omega
    have hdec : decide (a < p + 1) = decide (a < p) := by
      by_cases h : a < p
      · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
      · rw [decide_eq_false (fun h' => h (hiff.mp h')), decide_eq_false h]
    simp only [List.filter_cons, hdec]
    cases decide (a < p) <;> simp [ih hnot']

theorem filter_lt_succ_of_mem :
    ∀ {B : List Nat}, StrictSorted B → ∀ p : Nat, p ∈ B →
      B.filter (· < p + 1) = B.filter (· < p) ++ [p]
  | [], _, _, h => by simp at h
  | a :: as, ⟨hgt, hs⟩, p, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have h1 : decide (p < p + 1) = true := decide_eq_true (by omega)
      have h2 : decide (p < p) = false := decide_eq_false (by omega)
      have hall1 : as.filter (· < p + 1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx; have := hgt x hx; simp; omega
      have hall2 : as.filter (· < p) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx; have := hgt x hx; simp; omega
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, hall1, hall2,
        List.nil_append]
    · have hap : a < p := hgt p hmem'
      have h1 : decide (a < p + 1) = true := decide_eq_true (by omega)
      have h2 : decide (a < p) = true := decide_eq_true hap
      simp only [List.filter_cons, h1, h2, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (filter_lt_succ_of_mem hs p hmem')

theorem brokenPrefixSum_mono (π : Nat → Nat) (L : Nat) (B : List Nat) {s1 s2 : Nat}
    (hle : s1 ≤ s2) :
    brokenPrefixSum π L B s1 ≤ brokenPrefixSum π L B s2 := by
  induction B generalizing s1 s2 with
  | nil => simp [brokenPrefixSum]
  | cons a as ih =>
    cases s1 with
    | zero => simp [brokenPrefixSum]
    | succ s1' =>
      cases s2 with
      | zero => omega
      | succ s2' =>
        simp only [brokenPrefixSum, List.take_succ_cons, List.map_cons, List.sum_cons]
        have := ih (by omega : s1' ≤ s2')
        simp only [brokenPrefixSum] at this
        omega

/-! ## Section 2: Generalized `L`-Periodic Constant-Block-Sum `r`-Edit Dead-Triangle Retention -/

/-- Exact prefix-sum identity at block boundaries `L * p` when every block `p ∉ B` has sum `C`. -/
theorem rangeSum_blocks_eq (π : Nat → Nat) (L M C : Nat) (B : List Nat)
    (hB : StrictSorted B)
    (hblk : ∀ p, p < M → p ∉ B → rangeSum π (L * p) L = C) :
    ∀ p, p ≤ M →
      rangeSum π 0 (L * p) = (p - segId B p) * C + brokenPrefixSum π L B (segId B p) := by
  intro p
  induction p with
  | zero =>
    intro _
    have hseg0 : segId B 0 = 0 := by
      unfold segId
      have hnil : B.filter (· < 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _
        simp
      rw [hnil]
      rfl
    simp [rangeSum, brokenPrefixSum, hseg0]
  | succ p ih =>
    intro hp
    have ih' := ih (by omega)
    have hmul : L * (p + 1) = L * p + L := by rw [Nat.mul_add, Nat.mul_one]
    have hstep : rangeSum π 0 (L * (p + 1)) = rangeSum π 0 (L * p) + rangeSum π (L * p) L := by
      rw [hmul, rangeSum_add, Nat.zero_add]
    rw [hstep, ih']
    have hsp : segId B p ≤ p := segId_le_self hB p
    by_cases hmem : p ∈ B
    · have hf := filter_lt_succ_of_mem hB p hmem
      have hseg : segId B (p + 1) = segId B p + 1 := by
        simp only [segId, hf, List.length_append, List.length_singleton]
      have htake : B.take (segId B (p + 1)) = B.take (segId B p) ++ [p] := by
        rw [← filter_lt_eq_take_segId hB (p + 1), ← filter_lt_eq_take_segId hB p, hf]
      have hbps : brokenPrefixSum π L B (segId B (p + 1)) =
          brokenPrefixSum π L B (segId B p) + rangeSum π (L * p) L := by
        simp only [brokenPrefixSum, htake, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      rw [hbps, hseg]
      have hsub : p + 1 - (segId B p + 1) = p - segId B p := by omega
      rw [hsub]; omega
    · have hf := filter_lt_succ_of_not_mem B p hmem
      have hseg : segId B (p + 1) = segId B p := by simp only [segId, hf]
      have hC := hblk p (by omega) hmem
      rw [hseg, hC]
      have hsub : p + 1 - segId B p = (p - segId B p) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

/-- Closed-form ladder value for block-boundary runs `(L*p₁, L*p₂)` given `(s₁, s₂, d = p₂ - p₁)`. -/
def blockLadderVal (π : Nat → Nat) (L C : Nat) (B : List Nat) (s1 s2 d : Nat) : Nat :=
  (d - (s2 - s1)) * C + (brokenPrefixSum π L B s2 - brokenPrefixSum π L B s1)

theorem segSum_blocks_eq_ladder (π : Nat → Nat) (L M C : Nat) (hL : 1 ≤ L) (B : List Nat)
    (hB : StrictSorted B)
    (hblk : ∀ p, p < M → p ∉ B → rangeSum π (L * p) L = C)
    (p1 p2 : Nat) (hp12 : p1 < p2) (hp2 : p2 ≤ M) :
    segSum π (L * p1) (L * p2 - 1) =
      blockLadderVal π L C B (segId B p1) (segId B p2) (p2 - p1) := by
  have h1 := rangeSum_blocks_eq π L M C B hB hblk p1 (by omega)
  have h2 := rangeSum_blocks_eq π L M C B hB hblk p2 hp2
  have hadd : rangeSum π 0 (L * p2) = rangeSum π 0 (L * p1) + segSum π (L * p1) (L * p2 - 1) := by
    have hpos : 1 ≤ L * p2 := by
      have : L * 1 ≤ L * p2 := Nat.mul_le_mul_left L (by omega)
      omega
    have hlt : L * p1 < L * p2 := Nat.mul_lt_mul_of_pos_left hp12 (by omega)
    have e1 : L * p2 - 1 + 1 - L * p1 = L * p2 - L * p1 := by omega
    have e2 : L * p1 + (L * p2 - L * p1) = L * p2 := by omega
    simp only [segSum, e1]
    have h := rangeSum_add π 0 (L * p1) (L * p2 - L * p1)
    rw [Nat.zero_add, e2] at h
    exact h
  have hsm : segId B p1 ≤ segId B p2 := segId_mono B (by omega)
  have hdiff : segId B p2 - segId B p1 ≤ p2 - p1 := by
    have hnd : (B.filter (fun x => p1 ≤ x && x < p2)).Nodup := (strictSorted_nodup hB).filter _
    have hsub : ∀ x ∈ B.filter (fun x => p1 ≤ x && x < p2),
        x ∈ (List.range (p2 - p1)).map (· + p1) := by
      intro x hx
      rw [List.mem_filter] at hx
      have hcond : p1 ≤ x ∧ x < p2 := by simpa using hx.2
      rw [List.mem_map]
      exact ⟨x - p1, List.mem_range.mpr (by omega), by omega⟩
    have hle := length_le_of_nodup_subset hnd hsub
    rw [List.length_map, List.length_range] at hle
    have hsplit : ∀ l : List Nat,
        (l.filter (· < p2)).length =
          (l.filter (· < p1)).length + (l.filter (fun x => p1 ≤ x && x < p2)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihl =>
        simp only [List.filter_cons]
        by_cases hlt1 : a < p1
        · have hlt2 : a < p2 := by omega
          have hge1 : ¬(p1 ≤ a) := by omega
          simp only [decide_eq_true hlt1, decide_eq_true hlt2, decide_eq_false hge1,
            Bool.false_and, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · by_cases hlt2 : a < p2
          · have hge1 : p1 ≤ a := by omega
            simp only [decide_eq_false hlt1, decide_eq_true hlt2, decide_eq_true hge1,
              Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · simp only [decide_eq_false hlt1, decide_eq_false hlt2,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ihl
    have hs := hsplit B
    simp only [segId] at hsm ⊢
    omega
  have hbm := brokenPrefixSum_mono π L B hsm
  have hmul_sub : (p2 - segId B p2) * C = (p1 - segId B p1) * C + ((p2 - p1) - (segId B p2 - segId B p1)) * C := by
    have h1s := segId_le_self hB p1
    have h2s := segId_le_self hB p2
    have heq : p2 - segId B p2 = (p1 - segId B p1) + ((p2 - p1) - (segId B p2 - segId B p1)) := by omega
    rw [heq, Nat.add_mul]
  unfold blockLadderVal
  omega

/-- Triangular index list of all pairs `(s₁, s₂)` with `0 ≤ s₁ ≤ s₂ ≤ r`. -/
def triPairs (r : Nat) : List (Nat × Nat) :=
  (List.range (r + 1)).flatMap fun s1 =>
    (List.range (r + 1 - s1)).map fun dt => (s1, s1 + dt)

theorem mem_triPairs (r s1 s2 : Nat) (h12 : s1 ≤ s2) (h2 : s2 ≤ r) :
    (s1, s2) ∈ triPairs r := by
  simp only [triPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨s1, by omega, s2 - s1, by omega, by ext <;> dsimp <;> omega⟩

theorem list_range_succ_eq_cons_map (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 2)
      _ = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := List.cons_append ..
      _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append, List.map_singleton]
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]

theorem two_mul_tri_flatMap_length (n : Nat) :
    2 * ((List.range n).flatMap fun i => List.range (n - i)).length = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_range_succ_eq_cons_map n, List.flatMap_cons, List.length_append, List.length_range,
      Nat.sub_zero, List.flatMap_map]
    have hinner : ((List.range n).flatMap fun x => List.range (n + 1 - (x + 1))) =
        ((List.range n).flatMap fun x => List.range (n - x)) := by
      congr 1; funext x; congr 1; omega
    rw [hinner, Nat.mul_add, ih]
    calc 2 * (n + 1) + n * (n + 1) = (2 + n) * (n + 1) := (Nat.add_mul 2 n (n + 1)).symm
      _ = (n + 1) * (n + 2) := by rw [Nat.mul_comm]; congr 1; omega

theorem length_triPairs (r : Nat) : 2 * (triPairs r).length = (r + 1) * (r + 2) := by
  have hlen : (triPairs r).length =
      ((List.range (r + 1)).flatMap fun i => List.range (r + 1 - i)).length := by
    unfold triPairs
    have hmap : ∀ (l : List Nat) (f : Nat → List (Nat × Nat)) (g : Nat → List Nat),
        (∀ x, (f x).length = (g x).length) → (l.flatMap f).length = (l.flatMap g).length := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, hfg x, ih]
    exact hmap _ _ _ (fun s1 => List.length_map ..)
  rw [hlen]
  exact two_mul_tri_flatMap_length (r + 1)

/-- All candidate block-boundary ladder sums for `(L, M, C, B)` (`≤ M · (r+1)(r+2)/2` entries). -/
def blockLadderList (π : Nat → Nat) (L M C : Nat) (B : List Nat) : List Nat :=
  (triPairs B.length).flatMap fun p =>
    (List.range M).map fun d0 => blockLadderVal π L C B p.1 p.2 (d0 + 1)

theorem length_blockLadderList (π : Nat → Nat) (L M C : Nat) (B : List Nat) :
    2 * (blockLadderList π L M C B).length = M * ((B.length + 1) * (B.length + 2)) := by
  have hfm : ∀ (l : List (Nat × Nat)),
      (l.flatMap fun p => (List.range M).map fun d0 => blockLadderVal π L C B p.1 p.2 (d0 + 1)).length =
        l.length * M := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  unfold blockLadderList
  rw [hfm, ← Nat.mul_assoc, length_triPairs, Nat.mul_comm _ M]

/-- **Theorem 1 (`periodic_block_r_edit_bound` — Scope `ALL` / `DESIGN`):**
    If `π` has constant block sum `C` on all `L`-blocks `< M` outside a sorted list `B` of
    `r = B.length` broken blocks, then ALL block-boundary run sums `(L·p₁, L·p₂)` (`0 ≤ p₁ < p₂ ≤ M`)
    belong to `blockLadderList π L M C B`, so their distinct count satisfies
      `2 · distinctBlockSums ≤ M · (r + 1)(r + 2)`. -/
theorem periodic_block_r_edit_bound (π : Nat → Nat) (L M C : Nat) (hL : 1 ≤ L) (B : List Nat)
    (hB : StrictSorted B)
    (hblk : ∀ p, p < M → p ∉ B → rangeSum π (L * p) L = C) :
    let blockRuns :=
      (List.range M).flatMap fun p1 =>
        (List.range (M - p1)).map fun d0 => segSum π (L * p1) (L * (p1 + d0 + 1) - 1)
    2 * blockRuns.eraseDups.length ≤ M * ((B.length + 1) * (B.length + 2)) := by
  intro blockRuns
  have hsub : ∀ s ∈ blockRuns.eraseDups, s ∈ blockLadderList π L M C B := by
    intro s hs
    rw [List.mem_eraseDups] at hs
    simp only [blockRuns, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨p1, hp1, d0, hd0, rfl⟩ := hs
    rw [segSum_blocks_eq_ladder π L M C hL B hB hblk p1 (p1 + d0 + 1) (by omega) (by omega)]
    have heq : p1 + d0 + 1 - p1 = d0 + 1 := by omega
    rw [heq]
    simp only [blockLadderList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨(segId B p1, segId B (p1 + d0 + 1)), ?_, d0, by omega, rfl⟩
    exact mem_triPairs B.length (segId B p1) (segId B (p1 + d0 + 1))
      (segId_mono B (by omega)) (segId_le_len B _)
  have hle := length_le_of_nodup_subset (nodup_eraseDups blockRuns) hsub
  have hlen := length_blockLadderList π L M C B
  omega

/-! ## Section 3: The Exact `1/4` Snake (`snakeSeq m`) & `FixedParityOne` (`5:3`) -/

/-- Exact `1/4` snake of length `2m`: `1, 2m, 2, 2m - 1, …, m, m + 1`. -/
def snakeSeq (m i : Nat) : Nat :=
  if i % 2 = 0 then i / 2 + 1 else 2 * m - i / 2

theorem snakeSeq_even (m p : Nat) : snakeSeq m (2 * p) = p + 1 := by
  simp [snakeSeq, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

theorem snakeSeq_odd (m p : Nat) : snakeSeq m (2 * p + 1) = 2 * m - p := by
  have hm : (2 * p + 1) % 2 = 1 := by omega
  have hd : (2 * p + 1) / 2 = p := by omega
  simp [snakeSeq, hm, hd]

theorem snakeSeq_pair_sum (m p : Nat) (hp : p < m) :
    snakeSeq m (2 * p) + snakeSeq m (2 * p + 1) = 2 * m + 1 := by
  rw [snakeSeq_even, snakeSeq_odd]; omega

theorem snakeSeq_isPerm (m : Nat) : IsPerm (2 * m) (snakeSeq m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold snakeSeq
    split <;> omega
  · intro i j hi hj heq
    unfold snakeSeq at heq
    by_cases h1 : i % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
  · intro y hy1 hy2
    by_cases hlo : y ≤ m
    · refine ⟨2 * (y - 1), by omega, ?_⟩
      rw [snakeSeq_even]; omega
    · refine ⟨2 * (2 * m - y) + 1, by omega, ?_⟩
      rw [snakeSeq_odd]; omega

theorem snakeSeq_oddPos_even (m : Nat) : ∀ p, p ≤ m → oddPos (snakeSeq m) (2 * p) = p := by
  intro p
  induction p with
  | zero => intro _; simp [oddPos]
  | succ p ih =>
    intro hp
    have hstep : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [hstep, oddPos_succ, oddPos_succ, ih (by omega), snakeSeq_even, snakeSeq_odd]
    omega

/-- **Theorem 2 (`snakeSeq_fixed_parity_one` — Scope `5:3` / `DESIGN`):**
    For EVERY `m`, every even value of `snakeSeq m` sits at an odd prefix sum (`oddPos % 2 = 1`),
    so `snakeSeq m` is strictly `5:3` in the odd colour (`FixedParity` with `c = 0`), with
    `16 · S ≤ 7(2m)² + 26(2m) + 81` from `FixedParity.fixed_parity_upper`. -/
theorem snakeSeq_fixed_parity_one (m : Nat) :
    ∀ i, i < 2 * m → snakeSeq m i % 2 = 0 → oddPos (snakeSeq m) i % 2 = 1 := by
  intro i hi heven
  by_cases hpar : i % 2 = 0
  · have hi_eq : i = 2 * (i / 2) := by omega
    rw [hi_eq] at heven ⊢
    rw [snakeSeq_even] at heven
    rw [snakeSeq_oddPos_even m (i / 2) (by omega)]
    omega
  · have hi_eq : i = 2 * (i / 2) + 1 := by omega
    rw [hi_eq] at heven ⊢
    rw [snakeSeq_odd] at heven
    rw [oddPos_succ, snakeSeq_oddPos_even m (i / 2) (by omega), snakeSeq_even]
    omega

/-! ## Section 4: Snake `r`-Broken-Pairs & Arbitrary `k`-Swap Retention Theorems -/

/-- Candidate list for clean `odd → odd` runs `(2p₁ + 1, 2p₂ + 1)` with `p₁, p₂ ∉ B`. -/
def ooCleanList (π : Nat → Nat) (m : Nat) (B : List Nat) : List Nat :=
  (triPairs B.length).flatMap fun p =>
    (List.range m).map fun d0 => blockLadderVal π 2 (2 * m + 1) B p.1 p.2 (d0 + 1) + (d0 + 1)

theorem length_ooCleanList (π : Nat → Nat) (m : Nat) (B : List Nat) :
    2 * (ooCleanList π m B).length = m * ((B.length + 1) * (B.length + 2)) := by
  have hfm : ∀ (l : List (Nat × Nat)),
      (l.flatMap fun p => (List.range m).map fun d0 =>
        blockLadderVal π 2 (2 * m + 1) B p.1 p.2 (d0 + 1) + (d0 + 1)).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  unfold ooCleanList
  rw [hfm, ← Nat.mul_assoc, length_triPairs, Nat.mul_comm _ m]

/-- Candidate list for all `mixed`-parity endpoint runs `(even, odd)` and `(odd, even)`. -/
def mixedRunsList (π : Nat → Nat) (m : Nat) : List Nat :=
  ((List.range m).flatMap fun p1 =>
    (List.range (m - p1)).map fun d => segSum π (2 * p1) (2 * (p1 + d))) ++
  ((List.range m).flatMap fun p1 =>
    (List.range (m - p1)).map fun d => segSum π (2 * p1 + 1) (2 * (p1 + d) + 1))

theorem length_mixedRunsList (π : Nat → Nat) (m : Nat) :
    (mixedRunsList π m).length = m * (m + 1) := by
  have hhalf : ∀ (f : Nat → Nat → Nat),
      2 * ((List.range m).flatMap fun p1 => (List.range (m - p1)).map (f p1)).length = m * (m + 1) := by
    intro f
    have hmap : ∀ (l : List Nat),
        (l.flatMap fun p1 => (List.range (m - p1)).map (f p1)).length =
          (l.flatMap fun p1 => List.range (m - p1)).length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]
    rw [hmap]
    exact two_mul_tri_flatMap_length m
  unfold mixedRunsList
  rw [List.length_append]
  have h1 := hhalf (fun p1 d => segSum π (2 * p1) (2 * (p1 + d)))
  have h2 := hhalf (fun p1 d => segSum π (2 * p1 + 1) (2 * (p1 + d) + 1))
  omega

/-- Candidate lists for broken-endpoint `odd → odd` runs (`p₁ ∈ B` or `p₂ ∈ B`). -/
def ooBrokenLeft (π : Nat → Nat) (m : Nat) (B : List Nat) : List Nat :=
  B.flatMap fun p1 => (List.range m).map fun p2 => segSum π (2 * p1 + 1) (2 * p2)

def ooBrokenRight (π : Nat → Nat) (m : Nat) (B : List Nat) : List Nat :=
  B.flatMap fun p2 => (List.range m).map fun p1 => segSum π (2 * p1 + 1) (2 * p2)

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx)),
      Nat.add_mul, Nat.one_mul]
    omega

/-- **Theorem 3 (`snake_r_broken_pairs_bound` — Scope `ALL` around `snakeSeq m`):**
    If `π` agrees with `snakeSeq m` on all pairs `p < m` outside a strictly sorted list `B` of
    `r = B.length` broken pair indices, then
      `distinctSumCount (2 * m) π ≤ m² + (r² + 5r + 3) · m`. -/
theorem snake_r_broken_pairs_bound (m : Nat) (π : Nat → Nat) (B : List Nat)
    (hB : StrictSorted B)
    (hagree : ∀ p, p < m → p ∉ B → π (2 * p) = p + 1 ∧ π (2 * p + 1) = 2 * m - p) :
    distinctSumCount (2 * m) π ≤ m * m + (B.length * B.length + 5 * B.length + 3) * m := by
  have hblk : ∀ p, p < m → p ∉ B → rangeSum π (2 * p) 2 = 2 * m + 1 := by
    intro p hp hnot
    have ha := hagree p hp hnot
    simp only [rangeSum, Nat.add_zero]
    omega
  let cover : List Nat :=
    mixedRunsList π m ++
    blockLadderList π 2 m (2 * m + 1) B ++
    ooCleanList π m B ++
    ooBrokenLeft π m B ++
    ooBrokenRight π m B
  have hsub : ∀ s ∈ (allConsecSums (2 * m) π).eraseDups, s ∈ cover := by
    intro s hs
    rw [List.mem_eraseDups] at hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (2 * m) π s hs
    let v := u + d
    have huv : u ≤ v := by omega
    have hv : v < 2 * m := by omega
    by_cases hu_even : u % 2 = 0 <;> by_cases hv_even : v % 2 = 0
    · -- Case 1: u = 2*p1, v = 2*p2 (mixed: even start, odd end `v + 1 = 2*p2 + 1`)
      have hm_mem : segSum π u v ∈ mixedRunsList π m := by
        simp only [mixedRunsList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        left
        refine ⟨u / 2, by omega, v / 2 - u / 2, by omega, ?_⟩
        have e1 : 2 * (u / 2) = u := by omega
        have e2 : 2 * (u / 2 + (v / 2 - u / 2)) = v := by omega
        rw [e1, e2]
      simp only [cover, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hm_mem)))
    · -- Case 2: u = 2*p1, v = 2*p2 - 1 (`ee`: both prefix endpoints even!)
      let p1 := u / 2
      let p2 := (v + 1) / 2
      have hp12 : p1 < p2 := by omega
      have hp2 : p2 ≤ m := by omega
      have eu : 2 * p1 = u := by omega
      have ev : 2 * p2 - 1 = v := by omega
      have hlad := segSum_blocks_eq_ladder π 2 m (2 * m + 1) (by omega) B hB hblk p1 p2 hp12 hp2
      rw [eu, ev] at hlad
      have hee : segSum π u v ∈ blockLadderList π 2 m (2 * m + 1) B := by
        rw [hlad]
        simp only [blockLadderList, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨(segId B p1, segId B p2), ?_, p2 - p1 - 1, by omega, ?_⟩
        · exact mem_triPairs B.length (segId B p1) (segId B p2) (segId_mono B (by omega))
            (segId_le_len B _)
        · have e : p2 - p1 - 1 + 1 = p2 - p1 := by omega
          rw [e]
      simp only [cover, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr hee)))
    · -- Case 3: u = 2*p1 + 1, v = 2*p2 (`oo`: both prefix endpoints odd!)
      let p1 := u / 2
      let p2 := v / 2
      have hp12 : p1 < p2 := by omega
      have hp2 : p2 < m := by omega
      have eu : 2 * p1 + 1 = u := by omega
      have ev : 2 * p2 = v := by omega
      by_cases hb1 : p1 ∈ B
      · have hmem : segSum π u v ∈ ooBrokenLeft π m B := by
          simp only [ooBrokenLeft, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨p1, hb1, p2, hp2, by rw [eu, ev]⟩
        simp only [cover, List.mem_append]
        exact Or.inl (Or.inr hmem)
      · by_cases hb2 : p2 ∈ B
        · have hmem : segSum π u v ∈ ooBrokenRight π m B := by
            simp only [ooBrokenRight, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨p2, hb2, p1, by omega, by rw [eu, ev]⟩
          simp only [cover, List.mem_append]
          exact Or.inr hmem
        · -- Both endpoints untouched snake pairs:
          -- `segSum π (2*p1+1) (2*p2) = segSum π (2*p1) (2*p2 - 1) + (p2 - p1)`!
          have ha1 := (hagree p1 (by omega) hb1).1
          have ha2 := (hagree p2 hp2 hb2).1
          have hseg_oo : segSum π u v = segSum π (2 * p1) (2 * p2 - 1) + (p2 - p1) := by
            have hleft : rangeSum π 0 (2 * p2 + 1) = rangeSum π 0 (2 * p1 + 1) + segSum π u v := by
              have h := seg_eq π u d
              have e1 : u + (d + 1) = 2 * p2 + 1 := by omega
              have e2 : u + d = v := rfl
              rw [e1, e2] at h
              simpa [eu] using h
            have hright : rangeSum π 0 (2 * p2) =
                rangeSum π 0 (2 * p1) + segSum π (2 * p1) (2 * p2 - 1) := by
              have h := seg_eq π (2 * p1) (2 * p2 - 1 - 2 * p1)
              have e1 : 2 * p1 + (2 * p2 - 1 - 2 * p1 + 1) = 2 * p2 := by omega
              have e2 : 2 * p1 + (2 * p2 - 1 - 2 * p1) = 2 * p2 - 1 := by omega
              rw [e1, e2] at h
              exact h
            have hpre1 : rangeSum π 0 (2 * p1 + 1) = rangeSum π 0 (2 * p1) + π (2 * p1) := by
              simp [rangeSum]
            have hpre2 : rangeSum π 0 (2 * p2 + 1) = rangeSum π 0 (2 * p2) + π (2 * p2) := by
              simp [rangeSum]
            omega
          have hlad := segSum_blocks_eq_ladder π 2 m (2 * m + 1) (by omega) B hB hblk p1 p2 hp12 (by omega)
          have hoo : segSum π u v ∈ ooCleanList π m B := by
            rw [hseg_oo, hlad]
            simp only [ooCleanList, List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨(segId B p1, segId B p2), ?_, p2 - p1 - 1, by omega, ?_⟩
            · exact mem_triPairs B.length (segId B p1) (segId B p2) (segId_mono B (by omega))
                (segId_le_len B _)
            · have e : p2 - p1 - 1 + 1 = p2 - p1 := by omega
              rw [e]
          simp only [cover, List.mem_append]
          exact Or.inl (Or.inl (Or.inr hoo))
    · -- Case 4: u = 2*p1 + 1, v = 2*p2 + 1 (mixed: odd start, even end `v + 1 = 2*(p2 + 1)`)
      have hm_mem : segSum π u v ∈ mixedRunsList π m := by
        simp only [mixedRunsList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        right
        refine ⟨u / 2, by omega, v / 2 - u / 2, by omega, ?_⟩
        have e1 : 2 * (u / 2) + 1 = u := by omega
        have e2 : 2 * (u / 2 + (v / 2 - u / 2)) + 1 = v := by omega
        rw [e1, e2]
      simp only [cover, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hm_mem)))
  have hle := length_le_of_nodup_subset (nodup_eraseDups (allConsecSums (2 * m) π)) hsub
  have hlen_cov : cover.length =
      (mixedRunsList π m).length +
      (blockLadderList π 2 m (2 * m + 1) B).length +
      (ooCleanList π m B).length +
      (ooBrokenLeft π m B).length +
      (ooBrokenRight π m B).length := by
    simp only [cover, List.length_append]
  have h1 := length_mixedRunsList π m
  have h2 := length_blockLadderList π 2 m (2 * m + 1) B
  have h3 := length_ooCleanList π m B
  have h4 : (ooBrokenLeft π m B).length = B.length * m :=
    length_flatMap_const B _ m (fun _ _ => by simp)
  have h5 : (ooBrokenRight π m B).length = B.length * m :=
    length_flatMap_const B _ m (fun _ _ => by simp)
  have hquad : m * (m + 1) + m * ((B.length + 1) * (B.length + 2)) + 2 * (B.length * m) =
      m * m + (B.length * B.length + 5 * B.length + 3) * m := by
    let r := B.length
    change m * (m + 1) + m * ((r + 1) * (r + 2)) + 2 * (r * m) =
      m * m + (r * r + 5 * r + 3) * m
    have e1 : (r + 1) * (r + 2) = r * r + 3 * r + 2 := by
      calc (r + 1) * (r + 2) = r * (r + 2) + 1 * (r + 2) := Nat.add_mul r 1 (r + 2)
        _ = (r * r + r * 2) + (r + 2) := by rw [Nat.mul_add, Nat.one_mul]
        _ = r * r + 3 * r + 2 := by omega
    rw [e1, Nat.mul_add m m 1, Nat.mul_one, Nat.mul_comm m (r * r + 3 * r + 2)]
    rw [Nat.add_mul (r * r + 3 * r) 2 m, Nat.add_mul (r * r) (3 * r) m,
      Nat.add_mul (r * r + 5 * r) 3 m, Nat.add_mul (r * r) (5 * r) m]
    have e2 : 3 * r * m = 3 * (r * m) := Nat.mul_assoc 3 r m
    have e3 : 5 * r * m = 5 * (r * m) := Nat.mul_assoc 5 r m
    omega
  unfold distinctSumCount
  omega

/-- **Corollary 3a (`snakeSeq_exact_sandwich` — Scope `DESIGN`):**
    The exact `1/4` snake satisfies `m(m + 1) ≤ S(snakeSeq m) ≤ m² + 3m` (`1/4` on both sides!). -/
theorem snakeSeq_exact_sandwich (m : Nat) :
    m * (m + 1) ≤ distinctSumCount (2 * m) (snakeSeq m) ∧
    distinctSumCount (2 * m) (snakeSeq m) ≤ m * m + 3 * m := by
  refine ⟨flat_pair_sum_lower_bound m (snakeSeq m) (snakeSeq_isPerm m) (snakeSeq_pair_sum m), ?_⟩
  have h := snake_r_broken_pairs_bound m (snakeSeq m) [] trivial (fun p _ _ => ⟨snakeSeq_even m p, snakeSeq_odd m p⟩)
  simpa using h

/-! ### Arbitrary `k`-Swap Transposition Operator -/

/-- Apply one transposition swapping positions `a` and `b`. -/
def swapFn (a b : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i = a then π b else if i = b then π a else π i

/-- Apply a finite sequence of transpositions. -/
def applySwaps : List (Nat × Nat) → (Nat → Nat) → (Nat → Nat)
  | [], π => π
  | (a, b) :: rest, π => applySwaps rest (swapFn a b π)

private def swapPos (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private theorem swapPos_involutive (a b x : Nat) : swapPos a b (swapPos a b x) = x := by
  unfold swapPos
  split
  · next h1 =>
    split
    · omega
    · split
      · omega
      · contradiction
  · next h1 =>
    split
    · next h2 =>
      split
      · omega
      · contradiction
    · next h2 =>
      rfl

private theorem swapPos_lt (n a b x : Nat) (ha : a < n) (hb : b < n) (hx : x < n) :
    swapPos a b x < n := by
  unfold swapPos
  split
  · exact hb
  · split
    · exact ha
    · exact hx

private theorem swapFn_eq_comp (a b : Nat) (π : Nat → Nat) (x : Nat) :
    swapFn a b π x = π (swapPos a b x) := by
  unfold swapFn swapPos
  split
  · rfl
  · split <;> rfl

theorem swapFn_isPerm (n a b : Nat) (ha : a < n) (hb : b < n) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm n (swapFn a b π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [swapFn_eq_comp]
    exact hp.1 _ (swapPos_lt n a b i ha hb hi)
  · intro i j hi hj heq
    rw [swapFn_eq_comp, swapFn_eq_comp] at heq
    have hind := hp.2.1 _ _ (swapPos_lt n a b i ha hb hi) (swapPos_lt n a b j ha hb hj) heq
    have hinv := congrArg (swapPos a b) hind
    rw [swapPos_involutive, swapPos_involutive] at hinv
    exact hinv
  · intro y hy1 hy2
    obtain ⟨i, hi, rfl⟩ := hp.2.2 y hy1 hy2
    refine ⟨swapPos a b i, swapPos_lt n a b i ha hb hi, ?_⟩
    rw [swapFn_eq_comp, swapPos_involutive]

theorem applySwaps_isPerm (n : Nat) :
    ∀ (sws : List (Nat × Nat)) (π : Nat → Nat),
      IsPerm n π → (∀ ab ∈ sws, ab.1 < n ∧ ab.2 < n) → IsPerm n (applySwaps sws π)
  | [], π, hp, _ => hp
  | (a, b) :: rest, π, hp, hvalid => by
    have hab := hvalid (a, b) (List.mem_cons_self ..)
    exact applySwaps_isPerm n rest (swapFn a b π)
      (swapFn_isPerm n a b hab.1 hab.2 π hp)
      (fun xy hxy => hvalid xy (List.mem_cons_of_mem _ hxy))

/-- Collect the strictly sorted list of pair indices touched by `sws`. -/
def brokenPairsOfSwaps : List (Nat × Nat) → List Nat
  | [] => []
  | (a, b) :: rest => insertSorted (a / 2) (insertSorted (b / 2) (brokenPairsOfSwaps rest))

theorem brokenPairsOfSwaps_strictSorted :
    ∀ sws : List (Nat × Nat), StrictSorted (brokenPairsOfSwaps sws)
  | [] => trivial
  | (a, b) :: rest =>
    insertSorted_strictSorted (a / 2) (insertSorted_strictSorted (b / 2) (brokenPairsOfSwaps_strictSorted rest))

theorem brokenPairsOfSwaps_length_le :
    ∀ sws : List (Nat × Nat), (brokenPairsOfSwaps sws).length ≤ 2 * sws.length
  | [] => by simp [brokenPairsOfSwaps]
  | (a, b) :: rest => by
    simp only [brokenPairsOfSwaps, List.length_cons]
    have h1 := length_insertSorted_le (a / 2) (insertSorted (b / 2) (brokenPairsOfSwaps rest))
    have h2 := length_insertSorted_le (b / 2) (brokenPairsOfSwaps rest)
    have h3 := brokenPairsOfSwaps_length_le rest
    omega

theorem applySwaps_untouched :
    ∀ (sws : List (Nat × Nat)) (π : Nat → Nat) (p : Nat),
      p ∉ brokenPairsOfSwaps sws →
      applySwaps sws π (2 * p) = π (2 * p) ∧ applySwaps sws π (2 * p + 1) = π (2 * p + 1)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | (a, b) :: rest, π, p, hnot => by
    have hnot1 : p ≠ a / 2 ∧ p ≠ b / 2 ∧ p ∉ brokenPairsOfSwaps rest := by
      simp only [brokenPairsOfSwaps, mem_insertSorted] at hnot
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
        fun h => hnot (Or.inr (Or.inr h))⟩
    have ih := applySwaps_untouched rest (swapFn a b π) p hnot1.2.2
    have hne0a : 2 * p ≠ a := by omega
    have hne0b : 2 * p ≠ b := by omega
    have hne1a : 2 * p + 1 ≠ a := by omega
    have hne1b : 2 * p + 1 ≠ b := by omega
    simpa [applySwaps, swapFn, hne0a, hne0b, hne1a, hne1b] using ih

/-- **Theorem 4 (`snake_k_swaps_bound` — Scope `ALL` around `snakeSeq m`):**
    For EVERY `m` and EVERY sequence `sws` of `k = sws.length` arbitrary transpositions
    in `[0, 2m)` applied to the `1/4` snake `snakeSeq m`:
      1. `applySwaps sws (snakeSeq m)` is a valid permutation of `{1, …, 2m}`, and
      2. `4 · S(applySwaps sws (snakeSeq m)) ≤ (2m)² + 2 · (4k² + 10k + 3) · (2m)`.
    Hence every permutation within `k = o(√n)` arbitrary swaps of the `1/4` snake satisfies
    `S(π)/n² ≤ 1/4 + O(k²/n) → 1/4`. -/
theorem snake_k_swaps_bound (m : Nat) (sws : List (Nat × Nat))
    (hvalid : ∀ ab ∈ sws, ab.1 < 2 * m ∧ ab.2 < 2 * m) :
    IsPerm (2 * m) (applySwaps sws (snakeSeq m)) ∧
    4 * distinctSumCount (2 * m) (applySwaps sws (snakeSeq m)) ≤
      (2 * m) * (2 * m) + 2 * (4 * sws.length * sws.length + 10 * sws.length + 3) * (2 * m) := by
  refine ⟨applySwaps_isPerm (2 * m) sws (snakeSeq m) (snakeSeq_isPerm m) hvalid, ?_⟩
  let B := brokenPairsOfSwaps sws
  have hB := brokenPairsOfSwaps_strictSorted sws
  have hagree : ∀ p, p < m → p ∉ B →
      applySwaps sws (snakeSeq m) (2 * p) = p + 1 ∧
      applySwaps sws (snakeSeq m) (2 * p + 1) = 2 * m - p := by
    intro p _ hnot
    have hu := applySwaps_untouched sws (snakeSeq m) p hnot
    rw [hu.1, hu.2, snakeSeq_even, snakeSeq_odd]
    exact ⟨rfl, rfl⟩
  have hbound := snake_r_broken_pairs_bound m (applySwaps sws (snakeSeq m)) B hB hagree
  have hr : B.length ≤ 2 * sws.length := brokenPairsOfSwaps_length_le sws
  let k := sws.length
  let r := B.length
  have hr' : r ≤ 2 * k := hr
  have hr2 : r * r ≤ (2 * k) * (2 * k) := Nat.mul_le_mul hr' hr'
  have hcoeff : r * r + 5 * r + 3 ≤ 4 * k * k + 10 * k + 3 := by
    have e : (2 * k) * (2 * k) = 4 * k * k := by
      calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (k * k)) := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
        _ = 4 * (k * k) := by rw [← Nat.mul_assoc]
        _ = 4 * k * k := by rw [Nat.mul_assoc]
    omega
  have hstep : (r * r + 5 * r + 3) * m ≤ (4 * k * k + 10 * k + 3) * m :=
    Nat.mul_le_mul_right m hcoeff
  have h4 : 4 * (m * m + (4 * k * k + 10 * k + 3) * m) =
      (2 * m) * (2 * m) + 2 * (4 * k * k + 10 * k + 3) * (2 * m) := by
    have e1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (m * m)) := by rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    have e2 : 2 * (4 * k * k + 10 * k + 3) * (2 * m) = 4 * ((4 * k * k + 10 * k + 3) * m) := by
      calc 2 * (4 * k * k + 10 * k + 3) * (2 * m)
          = 2 * ((4 * k * k + 10 * k + 3) * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * ((4 * k * k + 10 * k + 3) * m)) := by
            rw [← Nat.mul_assoc _ 2 m, Nat.mul_comm _ 2, Nat.mul_assoc]
        _ = 4 * ((4 * k * k + 10 * k + 3) * m) := by rw [← Nat.mul_assoc]
    rw [e1, e2, Nat.mul_add]
  have hbound' : distinctSumCount (2 * m) (applySwaps sws (snakeSeq m)) ≤ m * m + (r * r + 5 * r + 3) * m := hbound
  change 4 * distinctSumCount (2 * m) (applySwaps sws (snakeSeq m)) ≤
    (2 * m) * (2 * m) + 2 * (4 * k * k + 10 * k + 3) * (2 * m)
  omega

/-! ## Section 5: Reverse `min_digit` Quarter Ceiling (`minDigit_all_patterns_quarter_cap`) -/

theorem tablePairs_length_le_sq (b : Nat) (f : Nat → Nat → Int × Int) :
    (tablePairs b f).length ≤ b * b := by
  let raw := (List.range b).flatMap fun d0 => (List.range b).map fun d1 => f d0 d1
  have hsub : ∀ p ∈ raw.eraseDups, p ∈ raw := fun p hp => (List.mem_eraseDups).mp hp
  have hle := length_le_of_nodup_subset (nodup_eraseDups_gen raw) hsub
  have hlen : raw.length = b * b := by
    have h := length_flatMap_const (List.range b)
      (fun d0 => (List.range b).map fun d1 => f d0 d1) b (fun _ _ => by simp)
    simpa [raw] using h
  unfold tablePairs
  change raw.eraseDups.length ≤ b * b
  omega

theorem tablePairs_diag_zero_length_le (b : Nat) (f : Nat → Nat → Int × Int)
    (hdiag : ∀ d, d < b → f d d = (0, 0)) :
    (tablePairs b f).length ≤ b * (b - 1) + 1 := by
  let offDiag := (0, 0) ::
    ((List.range b).flatMap fun d0 =>
      ((List.range b).filter (· != d0)).map fun d1 => f d0 d1)
  let raw := (List.range b).flatMap fun d0 => (List.range b).map fun d1 => f d0 d1
  have hsub : ∀ p ∈ raw.eraseDups, p ∈ offDiag := by
    intro p hp
    rw [List.mem_eraseDups] at hp
    simp only [raw, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨d0, hd0, d1, hd1, rfl⟩ := hp
    by_cases heq : d1 = d0
    · subst heq; rw [hdiag d1 hd1]; exact List.mem_cons_self ..
    · apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨d0, List.mem_range.mpr hd0, ?_⟩
      rw [List.mem_map]
      refine ⟨d1, List.mem_filter.mpr ⟨List.mem_range.mpr hd1, by simp [heq]⟩, rfl⟩
  have hle := length_le_of_nodup_subset (nodup_eraseDups_gen raw) hsub
  have hfilt : ∀ d0, d0 < b → ((List.range b).filter (· != d0)).length = b - 1 := by
    intro d0 hd0
    have hpart : ∀ (l : List Nat),
        (l.filter (· != d0)).length + (l.filter (· == d0)).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : x = d0
        · subst hx
          have hb1 : (x != x) = false := by simp
          have hb2 : (x == x) = true := by simp
          simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hb1 : (x != d0) = true := by simp [hx]
          have hb2 : (x == d0) = false := by simp [hx]
          simp only [List.filter_cons, hb1, hb2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
    have hcount1 : ((List.range b).filter (· == d0)).length = 1 := by
      have hnd := List.nodup_range (n := b)
      have hmem : d0 ∈ List.range b := List.mem_range.mpr hd0
      have hgen : ∀ (l : List Nat), l.Nodup → d0 ∈ l → (l.filter (· == d0)).length = 1 := by
        intro l hnd' hmem'
        induction l with
        | nil => simp at hmem'
        | cons x xs ih =>
          rcases List.nodup_cons.mp hnd' with ⟨hnot, hndxs⟩
          rcases List.mem_cons.mp hmem' with rfl | hxs
          · have hnil : xs.filter (· == d0) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro y hy; simp; intro heq; subst heq; exact hnot hy
            have hb : (d0 == d0) = true := by simp
            simp only [List.filter_cons, hb, ↓reduceIte, hnil, List.length_cons, List.length_nil]
          · have hne : x ≠ d0 := fun h => hnot (h ▸ hxs)
            have hf : (x == d0) = false := by simp [hne]
            simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
            exact ih hndxs hxs
      exact hgen (List.range b) hnd hmem
    have hp := hpart (List.range b)
    rw [List.length_range, hcount1] at hp
    omega
  have hlen : offDiag.length = b * (b - 1) + 1 := by
    simp only [offDiag, List.length_cons]
    have h := length_flatMap_const (List.range b)
      (fun d0 => ((List.range b).filter (· != d0)).map fun d1 => f d0 d1)
      (b - 1)
      (fun d0 hd0 => by rw [List.length_map]; exact hfilt d0 (List.mem_range.mp hd0))
    rw [h, List.length_range]
  unfold tablePairs
  change raw.eraseDups.length ≤ b * (b - 1) + 1
  omega

/-- **Theorem 5 (`minDigit_all_patterns_quarter_cap` — Scope `DESIGN`):**
    Even when **maximizing** over all `b!(b-1)!` patterns `(pi, e)` in `min_digit`, EVERY base `b ≥ 2`,
    EVERY depth `k ≥ 1`, and EVERY valid `(pi, e)` satisfies:
      `FF ≤ b(b - 1) + 1`, `GG ≤ b(b - 1) + 1`, `GF ≤ b²`, and
      `distinctSumCount (2·b^k) (minDigitSeq b k pi e) ≤ ((b(b-1)+1)^k - 1)/2 + ((b(b-1)+1)^k - 1)/2 + b^(2k) + 2·b^k`.
    Since `(2·b^k)² = 4·b^(2k)` and `b(b-1)+1 < b²`, every `min_digit` construction — even
    maximized in reverse — is asymptotically capped at `≤ 1/4` (the snake ceiling). -/
theorem minDigit_all_patterns_quarter_cap (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤
      ((b * (b - 1) + 1) ^ k - 1) / 2 +
      ((b * (b - 1) + 1) ^ k - 1) / 2 +
      (b * b) ^ k + 2 * b ^ k := by
  have hbase := minDigit_tablePairs_bound b k hk pi e hpat
  have hff : (tablePairs b (ffPair pi e)).length ≤ b * (b - 1) + 1 :=
    tablePairs_diag_zero_length_le b (ffPair pi e) (fun d _ => by simp [ffPair])
  have hgg : (tablePairs b (ggPair pi e)).length ≤ b * (b - 1) + 1 :=
    tablePairs_diag_zero_length_le b (ggPair pi e) (fun d _ => by simp [ggPair])
  have hgf : (tablePairs b (gfPair pi e)).length ≤ b * b :=
    tablePairs_length_le_sq b (gfPair pi e)
  have hpff : (tablePairs b (ffPair pi e)).length ^ k ≤ (b * (b - 1) + 1) ^ k :=
    Nat.pow_le_pow_left hff k
  have hpgg : (tablePairs b (ggPair pi e)).length ^ k ≤ (b * (b - 1) + 1) ^ k :=
    Nat.pow_le_pow_left hgg k
  have hpgf : (tablePairs b (gfPair pi e)).length ^ k ≤ (b * b) ^ k :=
    Nat.pow_le_pow_left hgf k
  have hdiv1 : ((tablePairs b (ffPair pi e)).length ^ k - 1) / 2 ≤ ((b * (b - 1) + 1) ^ k - 1) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hpff 1)
  have hdiv2 : ((tablePairs b (ggPair pi e)).length ^ k - 1) / 2 ≤ ((b * (b - 1) + 1) ^ k - 1) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hpgg 1)
  omega

/-! ## Axiom Audit -/

#print axioms periodic_block_r_edit_bound
#print axioms snakeSeq_isPerm
#print axioms snakeSeq_fixed_parity_one
#print axioms snake_r_broken_pairs_bound
#print axioms snakeSeq_exact_sandwich
#print axioms snake_k_swaps_bound
#print axioms minDigit_all_patterns_quarter_cap

end E34SnakeRetention

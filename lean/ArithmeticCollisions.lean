/-
  Arithmetic collisions inside designs, in every affine reading (2026-12-17; CNT-38, METH-115;
  `synthesis/arithmetic_collisions.md`).  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.
  Check it with `lean -M 4000 ArithmeticCollisions.lean` (about 3 s); it prints the axioms of the four main theorems,
  `[propext, Classical.choice, Quot.sound]`.

  **Scope.** `DESIGN` (#34, the snake read as v), `ODD-DESIGN` (read as 2v + 1), and every other affine reading
  `A·v + B` with `A ≥ 1` (4v + 3 included), which has no tag in `SCOPES.md` and is stated in words, as in
  `AllNMinBounds.lean`.  Not `ALL`: whether the best permutations must have arithmetic collisions (METH-30 (2),
  c < sup Φ0) is not touched.

  **The finite form of METH-30.**  Cut the sum range into windows.  The *ideal* of the partition is
  `Σ_w min(|w|, N_w)`, `N_w` the runs (with multiplicity) whose sums lie in `w`: the most distinct sums the run
  counts of the windows allow.  `ideal − S` are the *arithmetic collisions* at that partition: repeats where the
  window has room.  `distinct_le_windowIdeal`: they are never negative.  `windowIdeal_ge_cells`: a coarser partition
  (windows made of whole cells) has at least the ideal of its cells.

  **Theorem 1** (`snake_arith`, `snake_arith_two`, `snake_arith_one`).  The snake `1, 2m, 2, 2m − 1, …` read as
  `A·v + B`, `A ≥ 1`, at every size `n = 2m`: cut the sums into the cells of the pair index `⌊t/2⌋ − ⌊u/2⌋`.  Cell
  `d` (1 ≤ d ≤ m − 1) has length `W + A` (`W = A(2m + 1) + 2B`), holds `4(m − d) + 2` runs and at most `2(m − d) + 3`
  distinct sums, because its dead triangle puts `m − d + 1` runs on the one sum `d·W`.  So every partition into
  whole cells has
      S + Σ_{d=1}^{m-1} min(W + A − (2(m − d) + 3), 2(m − d) − 1) ≤ ideal,
  at least `(m − 1)²` arithmetic collisions when `A ≥ 2` (the odd problem, 4v + 3, …) and `(m − 1)²/2` when `A = 1`
  (#34): `n²/4` and `n²/8` up to O(n).

  `rangeSum`, `segSum`, `allConsecSums`, `distinctSumCount` and the list lemmas are copied verbatim from
  `OEUpper.lean`, and `snakeSeq` from `SnakeRetention.lean`, so `S` means what it means there.
-/
set_option autoImplicit false

namespace E34Arith

/-! ## 0. Definitions copied verbatim from `OEUpper.lean` -/

def rangeSum (π : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rangeSum π u k + π (u + k)

def segSum (π : Nat → Nat) (u v : Nat) : Nat := rangeSum π u (v + 1 - u)

def allConsecSums (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u => (List.range (n - u)).map fun d => segSum π u (u + d)

/-- S(π): the number of distinct consecutive sums of π on positions 0..n-1. -/
def distinctSumCount (n : Nat) (π : Nat → Nat) : Nat := (allConsecSums n π).eraseDups.length

theorem rangeSum_add (π : Nat → Nat) (u a b : Nat) :
    rangeSum π u (a + b) = rangeSum π u a + rangeSum π (u + a) b := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
    rw [← Nat.add_assoc, rangeSum, rangeSum, ih]
    have : u + (a + b) = u + a + b := by omega
    rw [this]; omega

theorem seg_eq (π : Nat → Nat) (u d : Nat) :
    rangeSum π 0 (u + (d + 1)) = rangeSum π 0 u + segSum π u (u + d) := by
  have h := rangeSum_add π 0 u (d + 1)
  have e : u + d + 1 - u = d + 1 := by omega
  simp only [segSum, e]
  simpa using h

/-! ### List lemmas copied verbatim from `OEUpper.lean` -/

theorem nodup_eraseDups : (l : List Nat) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

theorem length_erase_lt {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} (ha : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hax : (x == a) = true
    · have hEq : x = a := by simpa using hax
      subst hEq; simp
    · have hf : (x == a) = false := Bool.eq_false_iff.mpr hax
      simp [hf]
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · simp at hax
        · exact hmem
      have := ih ha'; omega

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α} (h : b ∈ l)
    (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hax : (x == a) = true
    · have hEq : x = a := by simpa using hax
      subst hEq
      simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · have hf : (x == a) = false := Bool.eq_false_iff.mpr hax
      simp [hf]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (ih hmem)

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ xs, x ∈ l₂.erase a := fun x hx =>
      mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) (fun hEq => hna (hEq ▸ hx))
    have hle := ih hnd' hsub'
    have her := length_erase_lt ha2
    simp only [List.length_cons]; omega

/-! ## 1. Cells, windows, the ideal and the arithmetic collisions

A *cut function* `c` with `c d < c (d + 1)` splits the integers into cells `[c d, c (d + 1))`.  A partition of the sum
range into windows made of whole cells is a composition `ws` of the cells: the first window is the first `ws[0]` cells,
and so on.  The *ideal* of the partition is `Σ_w min(|w|, N_w)`, where `N_w` counts the runs (with multiplicity) whose
sum lies in the window `w`.  `ideal − S` is the number of **arithmetic collisions** at that partition: repeats beyond
the ones the window counts force (METH-30 made finite; `synthesis/arithmetic_collisions.md` §1). -/

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

/-- `v` lies in the window `[c a, c b)`. -/
def inWin (c : Nat → Nat) (a b v : Nat) : Bool := decide (c a ≤ v ∧ v < c b)

/-- The ideal of the partition of the cells from `s` on into windows of `ws[0], ws[1], …` cells. -/
def windowIdeal (c : Nat → Nat) (l : List Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | s, w :: ws => min (c (s + w) - c s) (l.countP (inWin c s (s + w))) + windowIdeal c l (s + w) ws

/-- Runs in cell `d` (with multiplicity). -/
def cellCount (c : Nat → Nat) (l : List Nat) (d : Nat) : Nat := l.countP (inWin c d (d + 1))

/-- Distinct sums in cell `d`. -/
def cellDistinct (c : Nat → Nat) (l : List Nat) (d : Nat) : Nat := l.eraseDups.countP (inWin c d (d + 1))

theorem sumTo_shift (f : Nat → Nat) : ∀ k, sumTo f (k + 1) = f 0 + sumTo (fun i => f (i + 1)) k
  | 0 => by simp [sumTo]
  | k + 1 => by
    rw [sumTo, sumTo_shift f k, sumTo]; omega

theorem sumTo_congr (f g : Nat → Nat) : ∀ k, (∀ j, j < k → f j = g j) → sumTo f k = sumTo g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [sumTo, sumTo, sumTo_congr f g k (fun j hj => h j (by omega)), h k (by omega)]

theorem sumTo_le (f g : Nat → Nat) : ∀ k, (∀ j, j < k → f j ≤ g j) → sumTo f k ≤ sumTo g k
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    have := sumTo_le f g k (fun j hj => h j (by omega)); have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_add (f g : Nat → Nat) : ∀ k, sumTo (fun j => f j + g j) k = sumTo f k + sumTo g k
  | 0 => rfl
  | k + 1 => by simp only [sumTo, sumTo_add f g k]; omega

theorem sumTo_mono_len (f : Nat → Nat) : ∀ a b, a ≤ b → sumTo f a ≤ sumTo f b
  | a, 0, h => by have : a = 0 := by omega
                  subst this; exact Nat.le_refl _
  | a, b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := sumTo_mono_len f a b (by omega); simp only [sumTo]; omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem list_sum_map_range (g : Nat → Nat) : ∀ k, ((List.range k).map g).sum = sumTo g k
  | 0 => by simp [sumTo]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range g k]
    simp [sumTo]

theorem min_sum_ge (a x : Nat → Nat) : ∀ k, sumTo (fun j => min (a j) (x j)) k ≤ min (sumTo a k) (sumTo x k)
  | 0 => by simp [sumTo]
  | k + 1 => by
    have ih := min_sum_ge a x k
    simp only [sumTo]
    have h1 : min (a k) (x k) ≤ a k := Nat.min_le_left _ _
    have h2 : min (a k) (x k) ≤ x k := Nat.min_le_right _ _
    have h3 : min (sumTo a k) (sumTo x k) ≤ sumTo a k := Nat.min_le_left _ _
    have h4 : min (sumTo a k) (sumTo x k) ≤ sumTo x k := Nat.min_le_right _ _
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- Strictly increasing cut functions are monotone. -/
theorem cut_mono (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) : ∀ a b, a ≤ b → c a ≤ c b
  | a, 0, h => by have : a = 0 := by omega
                  subst this; exact Nat.le_refl _
  | a, b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := cut_mono c hc a b (by omega); have := hc b; omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

/-- A value lies in at most one cell. -/
theorem cell_unique (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (d e v : Nat)
    (h1 : c d ≤ v ∧ v < c (d + 1)) (h2 : c e ≤ v ∧ v < c (e + 1)) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · have := cut_mono c hc (d + 1) e (by omega); omega
  · exact h
  · have := cut_mono c hc (e + 1) d (by omega); omega

theorem countP_or_disjoint (p q : Nat → Bool) (l : List Nat) (hd : ∀ v, ¬(p v = true ∧ q v = true)) :
    l.countP (fun v => p v || q v) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    have := hd x
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- The runs of a window are the runs of its cells. -/
theorem countP_win_split (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (l : List Nat) (s : Nat) :
    ∀ w, l.countP (inWin c s (s + w)) = sumTo (fun j => l.countP (inWin c (s + j) (s + j + 1))) w
  | 0 => by
    have : l.countP (inWin c s (s + 0)) = 0 := by
      rw [List.countP_eq_zero]; intro v _; simp [inWin]
    simpa [sumTo] using this
  | w + 1 => by
    have ih := countP_win_split c hc l s w
    have hsplit : l.countP (inWin c s (s + (w + 1))) =
        l.countP (fun v => inWin c s (s + w) v || inWin c (s + w) (s + w + 1) v) := by
      apply List.countP_congr; intro v _
      have := cut_mono c hc s (s + w) (by omega)
      have := hc (s + w)
      simp only [inWin, Bool.or_eq_true, decide_eq_true_eq]
      have e : s + (w + 1) = s + w + 1 := by omega
      rw [e]; omega
    rw [hsplit, countP_or_disjoint, ih]
    · simp [sumTo]
    · intro v ⟨h1, h2⟩; simp [inWin] at h1 h2; omega

/-- The length of a window is the sum of the lengths of its cells. -/
theorem cut_telescope (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (s : Nat) :
    ∀ w, c (s + w) - c s = sumTo (fun j => c (s + j + 1) - c (s + j)) w
  | 0 => by simp [sumTo]
  | w + 1 => by
    have ih := cut_telescope c hc s w
    have h1 := cut_mono c hc s (s + w) (by omega)
    have h2 := hc (s + w)
    have e : s + (w + 1) = s + w + 1 := by omega
    rw [e, sumTo, ← ih]; omega

/-- **Coarsening.** A partition into windows of whole cells has at least the ideal of the cells it is made of. -/
theorem windowIdeal_ge_cells (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (l : List Nat) :
    ∀ (ws : List Nat) (s : Nat), sumTo (fun j => min (c (s + j + 1) - c (s + j)) (cellCount c l (s + j))) ws.sum
      ≤ windowIdeal c l s ws
  | [], s => by simp [sumTo, windowIdeal]
  | w :: ws, s => by
    have ih := windowIdeal_ge_cells c hc l ws (s + w)
    simp only [windowIdeal, List.sum_cons]
    -- split the sum over the first window and the rest
    have hsplit : ∀ k, sumTo (fun j => min (c (s + j + 1) - c (s + j)) (cellCount c l (s + j))) (w + k) =
        sumTo (fun j => min (c (s + j + 1) - c (s + j)) (cellCount c l (s + j))) w +
        sumTo (fun j => min (c (s + w + j + 1) - c (s + w + j)) (cellCount c l (s + w + j))) k := by
      intro k
      induction k with
      | zero => simp [sumTo]
      | succ k ihk =>
        rw [← Nat.add_assoc, sumTo, ihk, sumTo]
        have e1 : s + (w + k) = s + w + k := by omega
        rw [e1]; omega
    rw [hsplit]
    have hfirst := min_sum_ge (fun j => c (s + j + 1) - c (s + j)) (fun j => cellCount c l (s + j)) w
    rw [← cut_telescope c hc s w] at hfirst
    have hcnt := countP_win_split c hc l s w
    have hfirst' : sumTo (fun j => min (c (s + j + 1) - c (s + j)) (cellCount c l (s + j))) w ≤
        min (c (s + w) - c s) (l.countP (inWin c s (s + w))) := by
      rw [hcnt]; exact hfirst
    omega

/-- Every element in `[c 0, c K)`: the cells partition the list. -/
theorem length_eq_cells (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (l : List Nat) (K : Nat)
    (hall : ∀ v ∈ l, c 0 ≤ v ∧ v < c K) : l.length = sumTo (cellCount c l) K := by
  have h := countP_win_split c hc l 0 K
  have hall' : l.countP (inWin c 0 (0 + K)) = l.length := by
    rw [List.countP_eq_length]; intro v hv; have := hall v hv; simp [inWin]; omega
  rw [← hall', h]
  apply sumTo_congr; intro j _; simp [cellCount]

/-- The distinct sums of a cell are at most its length and at most its runs. -/
theorem cellDistinct_le (c : Nat → Nat) (l : List Nat) (d : Nat) :
    cellDistinct c l d ≤ min (c (d + 1) - c d) (cellCount c l d) := by
  have hnd : (l.eraseDups.filter (inWin c d (d + 1))).Nodup :=
    List.Nodup.sublist List.filter_sublist (nodup_eraseDups l)
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · rw [cellDistinct, List.countP_eq_length_filter]
    have := length_le_of_nodup_subset (l₂ := List.range' (c d) (c (d + 1) - c d)) hnd (by
      intro x hx
      rw [List.mem_filter] at hx
      have h2 := hx.2; simp [inWin] at h2
      rw [List.mem_range']; exact ⟨x - c d, by omega, by omega⟩)
    simpa using this
  · rw [cellDistinct, cellCount, List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset hnd
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨List.mem_eraseDups.mp hx.1, hx.2⟩

/-- **Arithmetic collisions are never negative** (finite METH-30): the distinct sums are at most the ideal of every
    partition of the sum range into windows of whole cells. -/
theorem distinct_le_windowIdeal (c : Nat → Nat) (hc : ∀ d, c d < c (d + 1)) (l : List Nat) (K : Nat)
    (hall : ∀ v ∈ l, c 0 ≤ v ∧ v < c K) (ws : List Nat) (hws : ws.sum = K) :
    l.eraseDups.length ≤ windowIdeal c l 0 ws := by
  have hall' : ∀ v ∈ l.eraseDups, c 0 ≤ v ∧ v < c K := fun v hv => hall v (List.mem_eraseDups.mp hv)
  have hS := length_eq_cells c hc l.eraseDups K hall'
  have hI := windowIdeal_ge_cells c hc l ws 0
  rw [hws] at hI
  have hle : sumTo (cellCount c l.eraseDups) K ≤
      sumTo (fun j => min (c (0 + j + 1) - c (0 + j)) (cellCount c l (0 + j))) K := by
    apply sumTo_le; intro j _
    have := cellDistinct_le c l j
    simp only [Nat.zero_add]; exact this
  omega


/-! ## 2. The snake read as `A·v + B`

`snakeSeq m` is `1, 2m, 2, 2m − 1, …` (as in `SnakeRetention.lean`); read as `A·v + B` its pairs sum to
`W = A(2m + 1) + 2B`.  Its prefix sums are `Q(2i) = iW` and `Q(2i + 1) = iW + A(i + 1) + B`. -/

/-- The snake of length `2m` (verbatim from `SnakeRetention.lean`). -/
def snakeSeq (m i : Nat) : Nat :=
  if i % 2 = 0 then i / 2 + 1 else 2 * m - i / 2

/-- The snake read as `A·v + B`. -/
def snakeRead (A B m : Nat) (i : Nat) : Nat := A * snakeSeq m i + B

/-- The pair sum of the reading. -/
def perW (A B m : Nat) : Nat := A * (2 * m + 1) + 2 * B

/-- The cells: cell `d ≥ 1` holds the runs from pair `i` to pair `i + d`; cell `0` the single small values. -/
def snakeCut (A B m d : Nat) : Nat :=
  if d = 0 then 0 else if d ≤ m then (d - 1) * perW A B m + A * (m + d) + B else m * perW A B m + d - m

theorem snakeSeq_even (m p : Nat) : snakeSeq m (2 * p) = p + 1 := by
  simp [snakeSeq, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

theorem snakeSeq_odd (m p : Nat) : snakeSeq m (2 * p + 1) = 2 * m - p := by
  have hm : (2 * p + 1) % 2 = 1 := by omega
  have hd : (2 * p + 1) / 2 = p := by omega
  simp [snakeSeq, hm, hd]

theorem pre_snake (A B m : Nat) : ∀ i, i ≤ m →
    rangeSum (snakeRead A B m) 0 (2 * i) = i * perW A B m ∧
    (i < m → rangeSum (snakeRead A B m) 0 (2 * i + 1) = i * perW A B m + A * (i + 1) + B)
  | 0, _ => by
    refine ⟨by simp [rangeSum], fun _ => ?_⟩
    simp [rangeSum, snakeRead, snakeSeq_even m 0]
  | i + 1, h => by
    have ih := pre_snake A B m i (by omega)
    have hodd := ih.2 (by omega)
    have h2 : rangeSum (snakeRead A B m) 0 (2 * (i + 1)) = (i + 1) * perW A B m := by
      have e : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [e, rangeSum, hodd, Nat.zero_add, snakeRead, snakeSeq_odd]
      have hsplit : A * (i + 1) + A * (2 * m - i) = A * (2 * m + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have e2 : (i + 1) * perW A B m = i * perW A B m + perW A B m := Nat.succ_mul _ _
      have hW : perW A B m = A * (2 * m + 1) + 2 * B := rfl
      omega
    refine ⟨h2, fun _ => ?_⟩
    rw [rangeSum, h2, Nat.zero_add, snakeRead, snakeSeq_even]; omega

/-- One formula for every prefix sum. -/
theorem pre_snake_all (A B m t : Nat) (ht : t ≤ 2 * m) :
    rangeSum (snakeRead A B m) 0 t =
      t / 2 * perW A B m + (if t % 2 = 1 then A * (t / 2 + 1) + B else 0) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have e : t = 2 * (t / 2) := by omega
    have := (pre_snake A B m (t / 2) (by omega)).1
    rw [← e] at this; rw [this]; simp [h]
  · have e : t = 2 * (t / 2) + 1 := by omega
    have := (pre_snake A B m (t / 2) (by omega)).2 (by omega)
    rw [← e] at this; rw [this]; simp [h]; omega

theorem snakeCut_zero (A B m : Nat) : snakeCut A B m 0 = 0 := by
  unfold snakeCut; rw [ite_eq_left rfl]

theorem snakeCut_pos (A B m d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ m) :
    snakeCut A B m d = (d - 1) * perW A B m + A * (m + d) + B := by
  unfold snakeCut; rw [ite_eq_right (by omega), ite_eq_left h2]

theorem snakeCut_big (A B m d : Nat) (h : m < d) : snakeCut A B m d = m * perW A B m + d - m := by
  unfold snakeCut; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem snakeCut_strict (A B m : Nat) (hA : 1 ≤ A) : ∀ d, snakeCut A B m d < snakeCut A B m (d + 1) := by
  intro d
  have hW : perW A B m = A * (2 * m + 1) + 2 * B := rfl
  have hAm : A * (m + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
  rcases Nat.lt_or_ge m d with hd | hd
  · rw [snakeCut_big A B m d hd, snakeCut_big A B m (d + 1) (by omega)]; omega
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [snakeCut_zero]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; rw [snakeCut_big A B 0 1 (by omega)]; omega
      · rw [snakeCut_pos A B m 1 (by omega) hm]; omega
    · rcases Nat.lt_or_ge d m with hdm | hdm
      · rw [snakeCut_pos A B m d h0 (by omega), snakeCut_pos A B m (d + 1) (by omega) hdm]
        have e1 : (d + 1 - 1) * perW A B m = (d - 1) * perW A B m + perW A B m := by
          rw [show d + 1 - 1 = (d - 1) + 1 by omega, Nat.succ_mul]
        have e2 : A * (m + (d + 1)) = A * (m + d) + A := by
          rw [show m + (d + 1) = (m + d) + 1 by omega, Nat.mul_succ]
        rw [e1, e2]; omega
      · have hdm' : d = m := by omega
        subst hdm'
        rw [snakeCut_pos A B d d h0 (Nat.le_refl _), snakeCut_big A B d (d + 1) (by omega)]
        have e1 : d * perW A B d = (d - 1) * perW A B d + perW A B d := by
          rw [show d * perW A B d = ((d - 1) + 1) * perW A B d by rw [show (d - 1) + 1 = d by omega],
            Nat.succ_mul]
        have e2 : A * (d + d) ≤ A * (2 * d + 1) := Nat.mul_le_mul_left A (by omega)
        have hW' : perW A B d = A * (2 * d + 1) + 2 * B := rfl
        omega

/-- **Every run's sum lies in the cell of its two pair indices.** -/
theorem snake_run_in_cell (A B m u t : Nat) (hA : 1 ≤ A) (hut : u < t) (ht : t ≤ 2 * m) :
    snakeCut A B m (t / 2 - u / 2) ≤ rangeSum (snakeRead A B m) 0 t - rangeSum (snakeRead A B m) 0 u ∧
    rangeSum (snakeRead A B m) 0 t - rangeSum (snakeRead A B m) 0 u < snakeCut A B m (t / 2 - u / 2 + 1) := by
  rw [pre_snake_all A B m t ht, pre_snake_all A B m u (by omega)]
  have cutd : ∀ e, 1 ≤ e → e ≤ m → snakeCut A B m e = (e - 1) * perW A B m + A * (m + e) + B :=
    fun e h1 h2 => snakeCut_pos A B m e h1 h2
  have cut0 : snakeCut A B m 0 = 0 := snakeCut_zero A B m
  have cutm : snakeCut A B m (m + 1) = m * perW A B m + 1 := by
    rw [snakeCut_big A B m (m + 1) (by omega)]; omega
  have hW : perW A B m = A * (2 * m + 1) + 2 * B := rfl
  have hi : u / 2 ≤ t / 2 := Nat.div_le_div_right (by omega)
  have hsub : t / 2 * perW A B m = u / 2 * perW A B m + (t / 2 - u / 2) * perW A B m := by
    rw [← Nat.add_mul]; congr 1; omega
  have Aad : ∀ x y, x ≤ y → A * x ≤ A * y := fun x y h => Nat.mul_le_mul_left A h
  have dmul : ∀ e, 1 ≤ e → e * perW A B m = (e - 1) * perW A B m + perW A B m := by
    intro e h; rw [show e * perW A B m = ((e - 1) + 1) * perW A B m by rw [show (e - 1) + 1 = e by omega],
      Nat.succ_mul]
  have u2 : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
  have t2 : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  generalize hd : t / 2 - u / 2 = d at hsub ⊢
  generalize perW A B m = W at hW hsub cutd cutm dmul ⊢
  generalize hu' : u / 2 = i at hi hd hsub u2 ⊢
  generalize ht' : t / 2 = j at hi hd hsub t2 ⊢
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;> rcases Nat.mod_two_eq_zero_or_one t with htt | htt
  · -- EE: v = dW, 1 ≤ d ≤ m
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ m := by omega
    rw [cutd d hd1 hdm]
    have h1 := Aad (m + d) (2 * m + 1) (by omega)
    have h2 := dmul d hd1
    constructor
    · omega
    · rcases Nat.lt_or_ge d m with hlt | hge
      · rw [cutd (d + 1) (by omega) (by omega)]
        have h3 := Aad 1 (m + (d + 1)) (by omega)
        rw [show d + 1 - 1 = d by omega]; omega
      · have : d = m := by omega
        subst this; rw [cutm]; omega
  · -- EO: v = dW + A(j + 1) + B, 0 ≤ d ≤ m − 1
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have hv : j * W + (A * (j + 1) + B) - (i * W + 0) = d * W + (A * (j + 1) + B) := by
      have key : ∀ x y z : Nat, x + y + z - (x + 0) = y + z := by intro x y z; omega
      rw [hsub]; exact key _ _ _
    rw [hv]
    have hdm : d + 1 ≤ m := by omega
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · subst hd0
      rw [cut0, cutd 1 (by omega) (by omega)]
      have h3 : A * (j + 1) + A ≤ A * (m + 1) := by rw [← Nat.mul_succ]; exact Aad _ _ (by omega)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_self]
      constructor <;> omega
    · rw [cutd d hd1 (by omega), cutd (d + 1) (by omega) hdm]
      have h1 := Aad (m + d) (2 * m + 1) (by omega)
      have h2 := dmul d hd1
      have h3 : A * (j + 1) + A ≤ A * (m + (d + 1)) := by rw [← Nat.mul_succ]; exact Aad _ _ (by omega)
      rw [show d + 1 - 1 = d by omega]; constructor <;> omega
  · -- OE: v = dW − A(i + 1) − B, 1 ≤ d ≤ m
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hv : j * W + 0 - (i * W + (A * (i + 1) + B)) = d * W - (A * (i + 1) + B) := by
      have key : ∀ x y z : Nat, x + y + 0 - (x + z) = y - z := by intro x y z; omega
      rw [hsub]; exact key _ _ _
    rw [hv]
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ m := by omega
    rw [cutd d hd1 hdm]
    have h1 : A * (m + d) + A * (i + 1) ≤ A * (2 * m + 1) := by
      rw [← Nat.mul_add]; exact Aad _ _ (by omega)
    have h2 := dmul d hd1
    constructor
    · omega
    · rcases Nat.lt_or_ge d m with hlt | hge
      · rw [cutd (d + 1) (by omega) (by omega)]
        have h3 := Aad 1 (m + (d + 1)) (by omega)
        rw [show d + 1 - 1 = d by omega]; omega
      · have : d = m := by omega
        subst this; rw [cutm]; omega
  · -- OO: v = dW + A·d, 1 ≤ d ≤ m − 1
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hd1 : 1 ≤ d := by omega
    have hdm : d + 1 ≤ m := by omega
    have hAd : A * (j + 1) = A * (i + 1) + A * d := by rw [← Nat.mul_add]; congr 1; omega
    rw [cutd d hd1 (by omega), cutd (d + 1) (by omega) hdm]
    have h1 := Aad (m + d) (2 * m + 1 + d) (by omega)
    have h1' : A * (2 * m + 1 + d) = A * (2 * m + 1) + A * d := Nat.mul_add _ _ _
    have h2 := dmul d hd1
    have h3 : A * (m + (d + 1)) = A * d + A * (m + 1) := by rw [← Nat.mul_add]; congr 1; omega
    have h4 := Aad 1 (m + 1) (by omega)
    rw [show d + 1 - 1 = d by omega]; constructor <;> omega


/-- The value of each run, by the parities of its ends. -/
theorem snake_run_value (A B m u t : Nat) (hut : u < t) (ht : t ≤ 2 * m) :
    let v := rangeSum (snakeRead A B m) 0 t - rangeSum (snakeRead A B m) 0 u
    let W := perW A B m
    let d := t / 2 - u / 2
    (u % 2 = 0 → t % 2 = 0 → v = d * W) ∧
    (u % 2 = 0 → t % 2 = 1 → v = d * W + (A * (t / 2 + 1) + B)) ∧
    (u % 2 = 1 → t % 2 = 0 → v = d * W - (A * (u / 2 + 1) + B)) ∧
    (u % 2 = 1 → t % 2 = 1 → v = d * W + A * d) := by
  intro v W d
  have hv : v = (t / 2 * W + (if t % 2 = 1 then A * (t / 2 + 1) + B else 0)) -
      (u / 2 * W + (if u % 2 = 1 then A * (u / 2 + 1) + B else 0)) := by
    show rangeSum (snakeRead A B m) 0 t - rangeSum (snakeRead A B m) 0 u = _
    rw [pre_snake_all A B m t ht, pre_snake_all A B m u (by omega)]
  have hi : u / 2 ≤ t / 2 := Nat.div_le_div_right (by omega)
  have hsub : t / 2 * W = u / 2 * W + d * W := by
    show t / 2 * W = u / 2 * W + (t / 2 - u / 2) * W
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨fun hu htt => ?_, fun hu htt => ?_, fun hu htt => ?_, fun hu htt => ?_⟩
  · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), hsub]; omega
  · rw [hv, ite_eq_left htt, ite_eq_right (by omega), hsub]
    have key : ∀ x y z : Nat, x + y + z - (x + 0) = y + z := by intro x y z; omega
    exact key _ _ _
  · rw [hv, ite_eq_right (by omega), ite_eq_left hu, hsub]
    have key : ∀ x y z : Nat, x + y + 0 - (x + z) = y - z := by intro x y z; omega
    exact key _ _ _
  · rw [hv, ite_eq_left htt, ite_eq_left hu, hsub]
    have hAd : A * (t / 2 + 1) = A * (u / 2 + 1) + A * d := by
      rw [← Nat.mul_add]; congr 1; show t / 2 + 1 = u / 2 + 1 + (t / 2 - u / 2); omega
    rw [hAd]
    have key : ∀ x y z w b : Nat, x + y + (z + w + b) - (x + (z + b)) = y + w := by intro x y z w b; omega
    exact key _ _ _ _ _

/-- A run lies in cell `d` exactly when `⌊t/2⌋ − ⌊u/2⌋ = d`. -/
theorem snake_cell_iff (A B m u t d : Nat) (hA : 1 ≤ A) (hut : u < t) (ht : t ≤ 2 * m) :
    inWin (snakeCut A B m) d (d + 1)
      (rangeSum (snakeRead A B m) 0 t - rangeSum (snakeRead A B m) 0 u) = true ↔ t / 2 - u / 2 = d := by
  have hin := snake_run_in_cell A B m u t hA hut ht
  constructor
  · intro h
    simp only [inWin, decide_eq_true_eq] at h
    exact cell_unique _ (snakeCut_strict A B m hA) _ _ _ hin h
  · intro h; subst h; simp only [inWin, decide_eq_true_eq]; exact hin

theorem segSum_eq_diff (π : Nat → Nat) (u k : Nat) :
    segSum π u (u + k) = rangeSum π 0 (u + k + 1) - rangeSum π 0 u := by
  have := seg_eq π u k
  rw [show u + (k + 1) = u + k + 1 by omega] at this; omega

theorem range_countP_two (P : Nat → Bool) (a : Nat) (hP : ∀ k, P k = true ↔ (k = a ∨ k = a + 1)) :
    ∀ L, (List.range L).countP P = (if a < L then 1 else 0) + (if a + 1 < L then 1 else 0)
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ, List.countP_append, range_countP_two P a hP L]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h1 : L = a
    · subst h1
      have : P L = true := (hP L).mpr (Or.inl rfl)
      simp [this]
    · by_cases h2 : L = a + 1
      · subst h2
        have : P (a + 1) = true := (hP (a + 1)).mpr (Or.inr rfl)
        simp [this]; omega
      · have : P L = false := by
          cases hpl : P L
          · rfl
          · have := (hP L).mp hpl; omega
        simp [this]
        by_cases h3 : a < L
        · rw [ite_eq_left h3, ite_eq_left (show a + 1 < L by omega), ite_eq_left (show a < L + 1 by omega)]
        · rw [ite_eq_right h3, ite_eq_right (show ¬ a + 1 < L by omega), ite_eq_right (show ¬ a < L + 1 by omega)]

theorem half_count (x : Nat) : ∀ k, sumTo (fun u => if u / 2 ≤ x then 1 else 0) (2 * k) = 2 * min k (x + 1)
  | 0 => by simp [sumTo]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sumTo, sumTo, half_count x k]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    by_cases hk : k ≤ x
    · simp [hk]; omega
    · simp [hk]; omega

/-- **Cell `d` (1 ≤ d ≤ m − 1) holds exactly `4(m − d) + 2` runs.** -/
theorem snake_cellCount (A B m d : Nat) (hA : 1 ≤ A) (hd1 : 1 ≤ d) (hdm : d + 1 ≤ m) :
    cellCount (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) d = 4 * (m - d) + 2 := by
  unfold cellCount allConsecSums
  rw [List.countP_flatMap, list_sum_map_range]
  have hper : ∀ u, u < 2 * m →
      (List.countP (inWin (snakeCut A B m) d (d + 1)) ∘ fun u =>
        (List.range (2 * m - u)).map fun k => segSum (snakeRead A B m) u (u + k)) u =
      (if u / 2 + d ≤ m then 1 else 0) + (if u / 2 + d + 1 ≤ m then 1 else 0) := by
    intro u hu
    simp only [Function.comp, List.countP_map]
    have hc : (List.range (2 * m - u)).countP
        ((inWin (snakeCut A B m) d (d + 1)) ∘ fun k => segSum (snakeRead A B m) u (u + k)) =
        (List.range (2 * m - u)).countP (fun k => decide ((u + k + 1) / 2 - u / 2 = d)) := by
      apply List.countP_congr
      intro k hk
      rw [List.mem_range] at hk
      simp only [Function.comp, segSum_eq_diff, decide_eq_true_eq]
      exact snake_cell_iff A B m u (u + k + 1) d hA (by omega) (by omega)
    rw [hc, range_countP_two _ (2 * (u / 2 + d) - u - 1)]
    · have e1 : (2 * (u / 2 + d) - u - 1 < 2 * m - u) ↔ (u / 2 + d ≤ m) := by omega
      have e2 : (2 * (u / 2 + d) - u - 1 + 1 < 2 * m - u) ↔ (u / 2 + d + 1 ≤ m) := by omega
      by_cases h1 : u / 2 + d ≤ m <;> by_cases h2 : u / 2 + d + 1 ≤ m <;> simp [h1, h2, e1, e2]
    · intro k; simp only [decide_eq_true_eq]; omega
  rw [sumTo_congr _ _ (2 * m) hper, sumTo_add]
  have c1 : sumTo (fun u => if u / 2 + d ≤ m then 1 else 0) (2 * m) =
      sumTo (fun u => if u / 2 ≤ m - d then 1 else 0) (2 * m) := by
    apply sumTo_congr; intro u _; by_cases h : u / 2 + d ≤ m <;> simp [h] <;> omega
  have c2 : sumTo (fun u => if u / 2 + d + 1 ≤ m then 1 else 0) (2 * m) =
      sumTo (fun u => if u / 2 ≤ m - d - 1 then 1 else 0) (2 * m) := by
    apply sumTo_congr; intro u _; by_cases h : u / 2 + d + 1 ≤ m <;> simp [h] <;> omega
  rw [c1, c2, half_count, half_count]
  have m1 : min m (m - d + 1) = m - d + 1 := Nat.min_eq_right (by omega)
  have m2 : min m (m - d - 1 + 1) = m - d := by rw [Nat.min_eq_right (by omega)]; omega
  rw [m1, m2]; omega

/-- The sums a cell can hold: its dead triangle (one value), the other repeated value, and two progressions. -/
def cellList (A B m d : Nat) : List Nat :=
  [d * perW A B m, d * perW A B m + A * d] ++
  (List.range (m - d)).map (fun j => d * perW A B m + (A * (d + j + 1) + B)) ++
  (List.range (m - d + 1)).map (fun j => d * perW A B m - (A * (j + 1) + B))

/-- **Cell `d` holds at most `2(m − d) + 3` distinct sums.** -/
theorem snake_cellDistinct (A B m d : Nat) (hA : 1 ≤ A) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    cellDistinct (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) d ≤ 2 * (m - d) + 3 := by
  have hlen : (cellList A B m d).length = 2 * (m - d) + 3 := by simp [cellList]; omega
  rw [← hlen, cellDistinct, List.countP_eq_length_filter]
  apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist (nodup_eraseDups _))
  intro v hv
  rw [List.mem_filter] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hvl := List.mem_eraseDups.mp hv1
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hvl
  obtain ⟨u, hu, k, hk, rfl⟩ := hvl
  rw [segSum_eq_diff] at hv2 ⊢
  have hcell := (snake_cell_iff A B m u (u + k + 1) d hA (by omega) (by omega)).mp hv2
  have hval := snake_run_value A B m u (u + k + 1) (by omega) (by omega)
  simp only at hval
  rw [hcell] at hval
  obtain ⟨vEE, vEO, vOE, vOO⟩ := hval
  simp only [cellList, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil]
  rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
    rcases Nat.mod_two_eq_zero_or_one (u + k + 1) with ht2 | ht2
  · exact Or.inl (Or.inl (Or.inl (vEE hu2 ht2)))
  · refine Or.inl (Or.inr ⟨(u + k + 1) / 2 - d, by omega, ?_⟩)
    rw [vEO hu2 ht2]
    have : d + ((u + k + 1) / 2 - d) + 1 = (u + k + 1) / 2 + 1 := by omega
    rw [this]
  · refine Or.inr ⟨u / 2, by omega, ?_⟩
    rw [vOE hu2 ht2]
  · exact Or.inl (Or.inl (Or.inr (Or.inl (vOO hu2 ht2))))


/-! ## 3. Theorem 1: the snake has arithmetic collisions in every reading -/

/-- The bound, cell by cell over `d = 1, …, m − 1`: `min(W + A − (2(m − d) + 3), 2(m − d) − 1)`. -/
def arithBound (A B m : Nat) : Nat :=
  sumTo (fun j => min (perW A B m + A - (2 * (m - (j + 1)) + 3)) (2 * (m - (j + 1)) - 1)) (m - 1)

theorem snake_cell_len (A B m d : Nat) (hd1 : 1 ≤ d) (hdm : d + 1 ≤ m) :
    snakeCut A B m (d + 1) - snakeCut A B m d = perW A B m + A := by
  rw [snakeCut_pos A B m (d + 1) (by omega) hdm, snakeCut_pos A B m d hd1 (by omega)]
  have e1 : (d + 1 - 1) * perW A B m = (d - 1) * perW A B m + perW A B m := by
    rw [show d + 1 - 1 = (d - 1) + 1 by omega, Nat.succ_mul]
  have e2 : A * (m + (d + 1)) = A * (m + d) + A := by
    rw [show m + (d + 1) = (m + d) + 1 by omega, Nat.mul_succ]
  rw [e1, e2]; omega

/-- **Theorem 1 (`DESIGN`, every reading `A·v + B` with `A ≥ 1`, every size `n = 2m`).**  For every partition of the
    sum range into windows made of whole cells, the snake read as `A·v + B` has at least `arithBound A B m`
    arithmetic collisions: `S + arithBound ≤ Σ_windows min(|w|, N_w)`. -/
theorem snake_arith (A B m : Nat) (hA : 1 ≤ A) (ws : List Nat) (hws : ws.sum = m + 1) :
    distinctSumCount (2 * m) (snakeRead A B m) + arithBound A B m ≤
      windowIdeal (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) 0 ws := by
  have hc := snakeCut_strict A B m hA
  have hall : ∀ v ∈ allConsecSums (2 * m) (snakeRead A B m),
      snakeCut A B m 0 ≤ v ∧ v < snakeCut A B m (m + 1) := by
    intro v hv
    simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    obtain ⟨u, hu, k, hk, rfl⟩ := hv
    rw [segSum_eq_diff, snakeCut_zero]
    have hin := snake_run_in_cell A B m u (u + k + 1) hA (by omega) (by omega)
    have := cut_mono _ hc ((u + k + 1) / 2 - u / 2 + 1) (m + 1) (by omega)
    omega
  have hall' : ∀ v ∈ (allConsecSums (2 * m) (snakeRead A B m)).eraseDups,
      snakeCut A B m 0 ≤ v ∧ v < snakeCut A B m (m + 1) := fun v hv => hall v (List.mem_eraseDups.mp hv)
  have hS := length_eq_cells _ hc _ (m + 1) hall'
  have hI := windowIdeal_ge_cells _ hc (allConsecSums (2 * m) (snakeRead A B m)) ws 0
  rw [hws] at hI
  simp only [Nat.zero_add] at hI
  unfold distinctSumCount
  rw [hS]
  -- split each cell's ideal into its distinct sums and its arithmetic collisions
  have hsplit : sumTo (fun j => min (snakeCut A B m (j + 1) - snakeCut A B m j)
        (cellCount (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j)) (m + 1) =
      sumTo (cellCount (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)).eraseDups) (m + 1) +
      sumTo (fun j => min (snakeCut A B m (j + 1) - snakeCut A B m j)
        (cellCount (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j) -
        cellDistinct (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j) (m + 1) := by
    rw [← sumTo_add]; apply sumTo_congr; intro j _
    have := cellDistinct_le (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j
    show _ = cellDistinct _ _ j + _
    omega
  have hgap : arithBound A B m ≤
      sumTo (fun j => min (snakeCut A B m (j + 1) - snakeCut A B m j)
        (cellCount (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j) -
        cellDistinct (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) j) (m + 1) := by
    rw [sumTo_shift]
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    refine Nat.le_trans ?_ (sumTo_mono_len _ (m - 1) m (by omega))
    unfold arithBound
    apply sumTo_le; intro j hj
    have hlen := snake_cell_len A B m (j + 1) (by omega) (by omega)
    have hN := snake_cellCount A B m (j + 1) hA (by omega) (by omega)
    have hD := snake_cellDistinct A B m (j + 1) hA (by omega) (by omega)
    show _ ≤ min (snakeCut A B m (j + 1 + 1) - snakeCut A B m (j + 1)) _ - _
    rw [hlen, hN]
    omega
  omega

theorem sumTo_const (c : Nat) : ∀ K, sumTo (fun _ => c) K = K * c
  | 0 => by simp [sumTo]
  | K + 1 => by rw [sumTo, sumTo_const c K, Nat.succ_mul]

theorem odd_sum : ∀ K, sumTo (fun j => 2 * (K - j) - 1) K = K * K
  | 0 => by simp [sumTo]
  | K + 1 => by
    rw [sumTo]
    have hc : sumTo (fun j => 2 * (K + 1 - j) - 1) K = sumTo (fun j => (2 * (K - j) - 1) + 2) K := by
      apply sumTo_congr; intro j hj; omega
    rw [hc, sumTo_add, odd_sum K, sumTo_const]
    have e : (K + 1) * (K + 1) = K * K + 2 * K + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [e]; omega

/-- **Corollary (`A ≥ 2`: the odd problem 2v + 1, 4v + 3 and every steeper reading).**  At least `(m − 1)²`
    arithmetic collisions, `n²/4 − O(n)`. -/
theorem snake_arith_two (A B m : Nat) (hA : 2 ≤ A) (ws : List Nat) (hws : ws.sum = m + 1) :
    distinctSumCount (2 * m) (snakeRead A B m) + (m - 1) * (m - 1) ≤
      windowIdeal (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) 0 ws := by
  have h := snake_arith A B m (by omega) ws hws
  have hb : (m - 1) * (m - 1) ≤ arithBound A B m := by
    unfold arithBound
    have hW : perW A B m ≥ 2 * (2 * m + 1) := by
      unfold perW; have := Nat.mul_le_mul_right (2 * m + 1) hA; omega
    rw [← odd_sum (m - 1)]
    apply sumTo_le; intro j hj
    omega
  omega

/-- `H K = Σ_{j < K} min(2j + 1, 2(K − 1 − j) + 1)`, the cells' bound at `A = 1`. -/
def halfSum (K : Nat) : Nat := sumTo (fun j => min (2 * j + 1) (2 * (K - 1 - j) + 1)) K

theorem halfSum_step (K : Nat) : halfSum (K + 2) = halfSum K + 2 * K + 2 := by
  unfold halfSum
  rw [show K + 2 = (K + 1) + 1 by omega, sumTo, sumTo_shift]
  have hmid : sumTo (fun i => min (2 * (i + 1) + 1) (2 * (K + 1 + 1 - 1 - (i + 1)) + 1)) K =
      sumTo (fun i => min (2 * i + 1) (2 * (K - 1 - i) + 1) + 2) K := by
    apply sumTo_congr; intro i hi; omega
  rw [hmid, sumTo_add, sumTo_const]
  have h0 : min (2 * 0 + 1) (2 * (K + 1 + 1 - 1 - 0) + 1) = 1 := by omega
  have h1 : min (2 * (K + 1) + 1) (2 * (K + 1 + 1 - 1 - (K + 1)) + 1) = 1 := by omega
  rw [h0, h1]; omega

theorem halfSum_ge : ∀ K, K * K ≤ 2 * halfSum K ∧ (K + 1) * (K + 1) ≤ 2 * halfSum (K + 1)
  | 0 => by simp [halfSum, sumTo]
  | K + 1 => by
    obtain ⟨_, h2⟩ := halfSum_ge K
    refine ⟨h2, ?_⟩
    have hs := halfSum_step K
    have hk1 := halfSum_ge K
    rw [show K + 1 + 1 = K + 2 by omega, hs]
    have e : (K + 2) * (K + 2) = K * K + 4 * K + 4 := by
      rw [show K + 2 = (K + 1) + 1 by omega, Nat.succ_mul, Nat.mul_succ, Nat.succ_mul, Nat.mul_succ]; omega
    rw [e]; omega

/-- **Corollary (`A = 1`, #34 itself and every reading `v + B`).**  At least `(m − 1)²/2` arithmetic collisions,
    `n²/8 − O(n)`: twice the collisions are at least `(m − 1)²`. -/
theorem snake_arith_one (B m : Nat) (ws : List Nat) (hws : ws.sum = m + 1) :
    2 * distinctSumCount (2 * m) (snakeRead 1 B m) + (m - 1) * (m - 1) ≤
      2 * windowIdeal (snakeCut 1 B m) (allConsecSums (2 * m) (snakeRead 1 B m)) 0 ws := by
  have h := snake_arith 1 B m (Nat.le_refl 1) ws hws
  have hb : halfSum (m - 1) ≤ arithBound 1 B m := by
    unfold arithBound halfSum perW
    apply sumTo_le; intro j hj
    omega
  have := (halfSum_ge (m - 1)).1
  omega

/-- **Arithmetic collisions are never negative**, for every arrangement and partition into whole cells (the
    definition of `synthesis/arithmetic_collisions.md` §1 is sound). -/
theorem arith_nonneg_snake (A B m : Nat) (hA : 1 ≤ A) (ws : List Nat) (hws : ws.sum = m + 1) :
    distinctSumCount (2 * m) (snakeRead A B m) ≤
      windowIdeal (snakeCut A B m) (allConsecSums (2 * m) (snakeRead A B m)) 0 ws := by
  have := snake_arith A B m hA ws hws; omega

/-- #34 itself: the snake `snakeSeq m` read as `1·v + 0`. -/
theorem snakeRead_one_zero (m i : Nat) : snakeRead 1 0 m i = snakeSeq m i := by simp [snakeRead]

end E34Arith

#print axioms E34Arith.distinct_le_windowIdeal
#print axioms E34Arith.snake_arith
#print axioms E34Arith.snake_arith_two
#print axioms E34Arith.snake_arith_one

import OEUpper

/-!
# Two-Axis Shape–Noise Landscape, Universal V-Valley Concentration, Affine Views (`6v + k`),
# Constant-Pair-Sum Freeze at `A ≥ 3`, and Base-3 / Mod-3 Structure (Erdős #34)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34TwoAxis`)

1. **Universal Discrete Prefix-Sum Concentration & Symmetric V-Valley Equality (`ALL`):**
   - `sum_distinct_pos_ge`: any `Nodup` list `L` of positive integers satisfies
     `L.length * (L.length + 1) ≤ 2 * listSum L`.
   - `perm_interval_concentration`: for EVERY permutation `IsPerm n π` and `a ≤ b ≤ n`,
     `(b - a) * (b - a + 1) ≤ 2 * (rangeSum π 0 b - rangeSum π 0 a)`.
   - `perm_multi_interval_concentration`: for EVERY permutation `IsPerm n π` and ANY list of
     pairwise disjoint intervals `I = [(a_1, b_1), …, (a_r, b_r)] ⊆ [0, n]`,
     `K * (K + 1) ≤ 2 * W` where `K = ∑ (b_m - a_m)` and `W = ∑ (P(b_m) - P(a_m))`
     (exact finite-`n` foundation of Konieczny's class-`P` bound `μ(A) ≤ √(2|A|)`).
   - `vValleyEO_isPerm`, `vValleyEO_central_eq`, `vValleyEO_parity_split`, `vValleyBal_isPerm`,
     `vValleyBal_central_eq`: both the parity-split (`E | O`, in scope `E‖O` / `5:3`) and
     parity-balanced symmetric V-valley permutations of `{1, …, 2m}` attain exact equality
     `2 * (P(m + j) - P(m - j)) = (2j)(2j + 1)` on every central window `[m - j, m + j]`.

2. **Exact Affine-View Algebra & Sharp Freeze Hierarchy at `A ≥ 3` (`PAIRED`) and `A ≥ 5` (`E_1‖O_flat`):**
   - `affine_gcd_invariance`: `affineDistinctCount (g * A) (g * B) n π = affineDistinctCount A B n π`
     for all `g > 0`, giving `view_6v0_eq_v`, `view_6v3_eq_2v1`, `view_6v2_eq_3v1`, `view_6v4_eq_3v2`.
   - `affine_le_sameLen` & `affine_eq_sameLen_of_coprime_gt`: universal permanent same-length
     ceiling `affineDistinctCount A B n π ≤ sameLenCount n π` (`METH-62`), attained identically
     whenever `Nat.gcd A B = 1` and `n < A`.
   - `constPairSum_affine_eq_sameLen` & `constPairSum_mod6_freeze`: for EVERY single-pair-sum
     permutation `π` of `{1, …, 2m}` (`π(2k) + π(2k + 1) = 2m + 1`, scope `PAIRED` `K = 1`,
     covering `the snake` and all antipodal pair permutations) and EVERY coprime affine reading
     `Nat.gcd A B = 1` with `3 ≤ A` (`6v + 1`, `6v + 2 = 3v + 1`, `6v + 4 = 3v + 2`, `6v + 5`,
     `4v + 3`), `affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π`.
   - `nonfreeze_mod6_implies_not_constPairSum`: contrapositive detector (`two snakes` breaks `6v + 2`
     by `-196` at `n = 320`, certifying that `A ≥ 3` freeze is sharp for `K = 1`).
   - `flatPairBand_affine_eq_sameLen` & `flatPairBand_mod6_freeze`: for EVERY flat pair-band
     permutation `π` of `{1, …, 4h}` with `π(2k) + π(2k + 1) ≥ 4h` for all `k < 2h` (covering
     ALL `E_1‖O_flat` and `O_flat‖E_1` permutations including `523`, `6277`, `two snakes`,
     arbitrary interleavings of `4h` and `4h + 2` pairs, and `the snake`) and EVERY coprime affine
     reading `Nat.gcd A B = 1` with `5 ≤ A` (in particular `6v + 1` and `6v + 5`),
     `affineDistinctCount A B (4 * h) π = sameLenCount (4 * h) π`.

3. **Base-3 / Mod-3 Algebraic Structure & Exact Polynomial Proofs of Strict Colour Drops:**
   - `mod3_doubling_involution`: doubling modulo 3 is an involution fixing `0` and swapping `1 ↔ 2`.
   - `vValley_eo_strictly_below_blind_poly`: exact palindromic polynomial identity proving
     `Φ_{E‖O}(f_V) < Φ_1(f_V)` strictly for EVERY `s = e^{-2u/3} ∈ (0, 1)`.
   - `flat_eo_poisson_strictly_below_blind`: exact algebraic proof that
     `(4 + y + y^3)/16 < (1 + y^2)/4` for every `y ∈ [1/3, 1)` (Pattern 5 strict drop).
   - `vValley_floor_strictly_above_flat_poisson`: exact algebraic proof that
     `(1 + y^2)/4 < 1 / (2(1 + t))` whenever `0 < t < 2/3` and `0 < y < 2/5` (`Ψ_1(flat) < Φ_1(f_V)`).
   - `base6_terminating_square_triangle_constants`: exact integer identities certifying that every
     core square-and-triangle constant terminates in base 6 (`= 2 · 3`).
-/

set_option autoImplicit false

namespace E34TwoAxis

open E34OE

/-! ## Section 1: Universal Discrete Prefix-Sum Concentration & Symmetric V-Valley Equality -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (L1 L2 : List Nat) :
    listSum (L1 ++ L2) = listSum L1 + listSum L2 := by
  induction L1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

/-- Extract a minimum element from a non-empty list of natural numbers. -/
theorem list_extract_min :
    ∀ (L : List Nat), L ≠ [] →
      ∃ m L1 L2, L = L1 ++ m :: L2 ∧ ∀ x ∈ L, m ≤ x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, [], [], rfl, fun y hy => by simp at hy; omega⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, L1, L2, heq, hmin⟩ := list_extract_min (y :: rest) (by simp)
    by_cases hxm : x ≤ m
    · refine ⟨x, [], y :: rest, rfl, fun z hz => ?_⟩
      simp at hz
      rcases hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_trans hxm (hmin z (by simp [hz]))
    · refine ⟨m, x :: L1, L2, by simp [heq], fun z hz => ?_⟩
      simp at hz
      rcases hz with rfl | hz
      · omega
      · exact hmin z (by simp [hz])

theorem nodup_split_remove {α : Type} (L1 L2 : List α) (m : α)
    (hnd : (L1 ++ m :: L2).Nodup) :
    (L1 ++ L2).Nodup ∧ ∀ x ∈ L1 ++ L2, x ≠ m := by
  induction L1 with
  | nil =>
    simp only [List.nil_append] at hnd ⊢
    cases hnd with
    | cons hnot htail =>
      exact ⟨htail, fun x hx heq => hnot x hx heq.symm⟩
  | cons a as ih =>
    simp only [List.cons_append] at hnd ⊢
    cases hnd with
    | cons hnot htail =>
      obtain ⟨hnd', hne'⟩ := ih htail
      refine ⟨List.Pairwise.cons ?_ hnd', ?_⟩
      · intro b hb
        exact hnot b (by simp only [List.mem_append, List.mem_cons] at hb ⊢; rcases hb with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hnot m (by simp)
        · exact hne' x hx

theorem nodup_map_pred (L : List Nat) (hnd : L.Nodup) (hge : ∀ x ∈ L, 2 ≤ x) :
    (L.map (· - 1)).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    cases hnd with
    | cons hnot htail =>
      refine List.Pairwise.cons ?_ (ih htail (fun x hx => hge x (by simp [hx])))
      intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨y, hy, rfl⟩ := hb
      have ha : 2 ≤ a := hge a (by simp)
      have hy2 : 2 ≤ y := hge y (by simp [hy])
      have hne : a ≠ y := hnot y hy
      dsimp; omega

theorem listSum_map_pred (L : List Nat) (hge : ∀ x ∈ L, 1 ≤ x) :
    listSum (L.map (· - 1)) + L.length = listSum L := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih =>
    have ha : 1 ≤ a := hge a (by simp)
    have hrest := ih (fun x hx => hge x (by simp [hx]))
    simp only [List.map_cons, listSum, List.length_cons]
    omega

/-- Any `Nodup` list `L` of positive integers satisfies `L.length * (L.length + 1) ≤ 2 * listSum L`. -/
theorem sum_distinct_pos_ge_aux :
    ∀ (k : Nat) (L : List Nat), L.length = k → L.Nodup → (∀ x ∈ L, 1 ≤ x) →
      k * (k + 1) ≤ 2 * listSum L
  | 0, L, hlen, _, _ => by simp
  | k + 1, L, hlen, hnd, hpos => by
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨m, L1, L2, hsplit, hmin⟩ := list_extract_min L hne
    rw [hsplit] at hnd hpos hlen
    obtain ⟨hnd', hne'⟩ := nodup_split_remove L1 L2 m hnd
    have hm1 : 1 ≤ m := hpos m (by simp)
    have hge2 : ∀ x ∈ L1 ++ L2, 2 ≤ x := fun x hx => by
      have hxm : m ≤ x := hmin x (by
        rw [hsplit]
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
      have hxne : x ≠ m := hne' x hx
      omega
    have hlen12 : (L1 ++ L2).length = k := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hlen' : ((L1 ++ L2).map (· - 1)).length = k := by
      rw [List.length_map, hlen12]
    have hnd'2 : ((L1 ++ L2).map (· - 1)).Nodup := nodup_map_pred (L1 ++ L2) hnd' hge2
    have hpos' : ∀ x ∈ (L1 ++ L2).map (· - 1), 1 ≤ x := fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hge2 y hy; omega
    have ih := sum_distinct_pos_ge_aux k ((L1 ++ L2).map (· - 1)) hlen' hnd'2 hpos'
    have hsum' := listSum_map_pred (L1 ++ L2) (fun x hx => by have := hge2 x hx; omega)
    rw [hlen12] at hsum'
    have hsumL : listSum L = m + listSum (L1 ++ L2) := by
      rw [hsplit, listSum_append, listSum_append]; simp [listSum]; omega
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * k + 2 := by
      have h1 : (k + 1) * (k + 1 + 1) = k * (k + 2) + (k + 2) := Nat.succ_mul k (k + 2)
      have h2 : k * (k + 2) = k * (k + 1) + k := Nat.mul_succ k (k + 1)
      omega
    omega

theorem sum_distinct_pos_ge (L : List Nat) (hnd : L.Nodup) (hpos : ∀ x ∈ L, 1 ≤ x) :
    L.length * (L.length + 1) ≤ 2 * listSum L :=
  sum_distinct_pos_ge_aux L.length L rfl hnd hpos

def rangeList (π : Nat → Nat) (a k : Nat) : List Nat :=
  (List.range k).map fun i => π (a + i)

theorem rangeList_length (π : Nat → Nat) (a k : Nat) :
    (rangeList π a k).length = k := by
  simp [rangeList]

theorem listSum_rangeList (π : Nat → Nat) (a k : Nat) :
    listSum (rangeList π a k) = rangeSum π a k := by
  induction k with
  | zero => simp [rangeList, listSum, rangeSum]
  | succ k ih =>
    simp only [rangeList, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      listSum_append, listSum, rangeSum]
    rw [← rangeList, ih]; omega

theorem mem_rangeList (π : Nat → Nat) (a k x : Nat) :
    x ∈ rangeList π a k ↔ ∃ i, i < k ∧ π (a + i) = x := by
  simp [rangeList]

theorem nodup_range_map {α : Type} (f : Nat → α) (k : Nat)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j) :
    ((List.range k).map f).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hleft : ((List.range k).map f).Nodup :=
      ih (fun i j hi hj heq => hinj i j (by omega) (by omega) heq)
    rw [List.nodup_append]
    refine ⟨hleft, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_map, List.mem_range] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨i, hi, rfl⟩ := ha
    subst hb
    intro heq
    have := hinj i k (by omega) (by omega) heq
    omega

/-- **Single-interval discrete prefix-sum concentration (`ALL`):**
    For EVERY permutation `π ∈ S_n` and ANY `a ≤ b ≤ n`,
    `(b - a)(b - a + 1) ≤ 2 (P(b) - P(a))`. -/
theorem perm_interval_concentration (n a b : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hab : a ≤ b) (hbn : b ≤ n) :
    (b - a) * (b - a + 1) ≤ 2 * (rangeSum π 0 b - rangeSum π 0 a) := by
  have hsum_eq : rangeSum π 0 b - rangeSum π 0 a = rangeSum π a (b - a) := by
    have h := rangeSum_add π 0 a (b - a)
    have hba : a + (b - a) = b := by omega
    rw [hba] at h
    have hz : 0 + a = a := by omega
    rw [hz] at h
    omega
  rw [hsum_eq, ← listSum_rangeList]
  have hnd : (rangeList π a (b - a)).Nodup :=
    nodup_range_map (fun i => π (a + i)) (b - a) fun i j hi hj heq => by
      have := hp.2.1 (a + i) (a + j) (by omega) (by omega) heq; omega
  have hpos : ∀ x ∈ rangeList π a (b - a), 1 ≤ x := fun x hx => by
    rw [mem_rangeList] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hp.1 (a + i) (by omega)).1
  have h := sum_distinct_pos_ge (rangeList π a (b - a)) hnd hpos
  rwa [rangeList_length] at h

/-- Disjointness predicate on a list of contiguous index intervals `[a, b) ⊆ [0, n)`. -/
def IntervalsDisjointIn (n : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest =>
    a ≤ b ∧ b ≤ n ∧
    (∀ p ∈ rest, b ≤ p.1 ∨ p.2 ≤ a) ∧
    IntervalsDisjointIn n rest

def intervalsCount : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (b - a) + intervalsCount rest

def intervalsWidth (π : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (rangeSum π 0 b - rangeSum π 0 a) + intervalsWidth π rest

def intervalsEntries (π : Nat → Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a, b) :: rest => rangeList π a (b - a) ++ intervalsEntries π rest

theorem intervalsEntries_length (π : Nat → Nat) (I : List (Nat × Nat)) :
    (intervalsEntries π I).length = intervalsCount I := by
  induction I with
  | nil => simp [intervalsEntries, intervalsCount]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [intervalsEntries, intervalsCount, rangeList_length, ih]

theorem mem_intervalsEntries (π : Nat → Nat) (I : List (Nat × Nat)) (x : Nat) :
    x ∈ intervalsEntries π I ↔ ∃ p ∈ I, ∃ i, p.1 ≤ i ∧ i < p.2 ∧ π i = x := by
  induction I with
  | nil => simp [intervalsEntries]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [intervalsEntries, List.mem_append, mem_rangeList, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with ⟨i, hi, rfl⟩ | ⟨q, hq, j, hj1, hj2, rfl⟩
      · exact ⟨(a, b), Or.inl rfl, a + i, by omega, by omega, rfl⟩
      · exact ⟨q, Or.inr hq, j, hj1, hj2, rfl⟩
    · intro ⟨q, hq, j, hj1, hj2, hjeq⟩
      subst hjeq
      rcases hq with rfl | hq
      · exact Or.inl ⟨j - a, by omega, by congr 1; omega⟩
      · exact Or.inr ⟨q, hq, j, hj1, hj2, rfl⟩

theorem intervalsEntries_sum (n : Nat) (π : Nat → Nat) (I : List (Nat × Nat))
    (hI : IntervalsDisjointIn n I) :
    listSum (intervalsEntries π I) = intervalsWidth π I := by
  induction I with
  | nil => simp [intervalsEntries, intervalsWidth, listSum]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases hI with ⟨hab, _, _, hrest⟩
    simp only [intervalsEntries, intervalsWidth, listSum_append, listSum_rangeList, ih hrest]
    have h := rangeSum_add π 0 a (b - a)
    have hba : a + (b - a) = b := by omega
    rw [hba] at h
    have hz : 0 + a = a := by omega
    rw [hz] at h
    omega

theorem intervalsDisjointIn_snd_le (n : Nat) :
    ∀ (I : List (Nat × Nat)), IntervalsDisjointIn n I → ∀ q ∈ I, q.2 ≤ n
  | [], _, _, hq => by simp at hq
  | r :: rs, ⟨_, hrn, _, hrs⟩, q, hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hrn
    · exact intervalsDisjointIn_snd_le n rs hrs q hq

theorem intervalsEntries_nodup (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (I : List (Nat × Nat)) (hI : IntervalsDisjointIn n I) :
    (intervalsEntries π I).Nodup := by
  induction I with
  | nil => simp [intervalsEntries]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases hI with ⟨hab, hbn, hdisj, hrest⟩
    simp only [intervalsEntries, List.nodup_append]
    refine ⟨?_, ih hrest, ?_⟩
    · exact nodup_range_map (fun i => π (a + i)) (b - a) fun i j hi hj heq => by
        have := hp.2.1 (a + i) (a + j) (by omega) (by omega) heq; omega
    · intro x hx y hy heq
      subst heq
      rw [mem_rangeList] at hx
      rw [mem_intervalsEntries] at hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨q, hq, j, hj1, hj2, hj_eq⟩ := hy
      have hqn : q.2 ≤ n := intervalsDisjointIn_snd_le n rest hrest q hq
      have hidx : a + i = j := hp.2.1 (a + i) j (by omega) (by omega) hj_eq.symm
      have hd := hdisj q hq
      omega

/-- **Universal Multi-Interval Prefix-Sum Concentration (`ALL`):**
    For EVERY permutation `π ∈ S_n` and ANY finite family of pairwise disjoint index intervals
    `I = [(a_1, b_1), …, (a_r, b_r)] ⊆ [0, n]` (corresponding to prefix sums in `r` disjoint
    target intervals of total width `W = intervalsWidth π I`), letting `K = intervalsCount I`,
      `K * (K + 1) ≤ 2 * W`.
    This is the exact finite-`n` combinatorial foundation of `μ(A) ≤ √(2|A|)`. -/
theorem perm_multi_interval_concentration (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (I : List (Nat × Nat)) (hI : IntervalsDisjointIn n I) :
    intervalsCount I * (intervalsCount I + 1) ≤ 2 * intervalsWidth π I := by
  rw [← intervalsEntries_length π I, ← intervalsEntries_sum n π I hI]
  refine sum_distinct_pos_ge (intervalsEntries π I) (intervalsEntries_nodup n π hp I hI) ?_
  intro x hx
  rw [mem_intervalsEntries] at hx
  obtain ⟨q, hq, j, hj1, hj2, rfl⟩ := hx
  have hqn : q.2 ≤ n := intervalsDisjointIn_snd_le n I hI q hq
  exact (hp.1 j (by omega)).1

/-- Parity-split (`E | O`) symmetric V-valley permutation of `{1, …, 2m}`:
    `2m, 2m-2, …, 2, 1, 3, …, 2m-1`. -/
def vValleyEO (m i : Nat) : Nat :=
  if i < m then 2 * (m - i) else 2 * (i - m) + 1

theorem vValleyEO_isPerm (m : Nat) : IsPerm (2 * m) (vValleyEO m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold vValleyEO
    split <;> omega
  · intro i j hi hj heq
    unfold vValleyEO at heq
    split at heq <;> split at heq <;> omega
  · intro y hy1 hy2
    by_cases hev : y % 2 = 0
    · refine ⟨m - y / 2, by omega, ?_⟩
      unfold vValleyEO
      have hlt : m - y / 2 < m := by omega
      simp only [hlt, ↓reduceIte]; omega
    · refine ⟨m + (y - 1) / 2, by omega, ?_⟩
      unfold vValleyEO
      have hge : ¬ (m + (y - 1) / 2 < m) := by omega
      simp only [hge, ↓reduceIte]; omega

theorem vValleyEO_left_sum (m j : Nat) (hjm : j ≤ m) :
    rangeSum (vValleyEO m) (m - j) j = j * (j + 1) := by
  induction j with
  | zero => simp [rangeSum]
  | succ j ih =>
    have h1 := rangeSum_add (vValleyEO m) (m - (j + 1)) 1 j
    have h1j : 1 + j = j + 1 := by omega
    rw [h1j] at h1
    rw [h1]
    have hadj : m - (j + 1) + 1 = m - j := by omega
    rw [hadj, ih (by omega)]
    have h1s : rangeSum (vValleyEO m) (m - (j + 1)) 1 = vValleyEO m (m - (j + 1)) := by
      simp [rangeSum]
    rw [h1s]
    unfold vValleyEO
    have hlt : m - (j + 1) < m := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : m - (m - (j + 1)) = j + 1 := by omega
    rw [hsub]
    have hmul : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by
      have ha : (j + 1) * (j + 1 + 1) = j * (j + 2) + (j + 2) := Nat.succ_mul j (j + 2)
      have hb : j * (j + 2) = j * (j + 1) + j := Nat.mul_succ j (j + 1)
      omega
    omega

theorem vValleyEO_right_sum (m j : Nat) :
    rangeSum (vValleyEO m) m j = j * j := by
  induction j with
  | zero => simp [rangeSum]
  | succ j ih =>
    simp only [rangeSum, ih, vValleyEO]
    have hge : ¬ (m + j < m) := by omega
    simp only [hge, ↓reduceIte]
    have hmul : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
      have ha : (j + 1) * (j + 1) = j * (j + 1) + (j + 1) := Nat.succ_mul j (j + 1)
      have hb : j * (j + 1) = j * j + j := Nat.mul_succ j j
      omega
    omega

/-- **Exact attainment of `perm_interval_concentration` by `vValleyEO`:**
    On every central window `[m - j, m + j]` (`0 ≤ j ≤ m`),
    `2 * (P(m + j) - P(m - j)) = (2j)(2j + 1)`. -/
theorem vValleyEO_central_eq (m j : Nat) (hjm : j ≤ m) :
    2 * (rangeSum (vValleyEO m) 0 (m + j) - rangeSum (vValleyEO m) 0 (m - j)) =
      (2 * j) * (2 * j + 1) := by
  have h1 := rangeSum_add (vValleyEO m) 0 (m - j) (2 * j)
  have he1 : m - j + 2 * j = m + j := by omega
  rw [he1] at h1
  have hz : 0 + (m - j) = m - j := by omega
  rw [hz] at h1
  have h2 := rangeSum_add (vValleyEO m) (m - j) j j
  have he2 : j + j = 2 * j := by omega
  have he3 : m - j + j = m := by omega
  rw [he2, he3] at h2
  rw [vValleyEO_left_sum m j hjm, vValleyEO_right_sum m j] at h2
  have hmul : (2 * j) * (2 * j + 1) = 2 * (j * (j + 1) + j * j) := by
    have ha : (2 * j) * (2 * j + 1) = (2 * j) * (2 * j) + 2 * j := Nat.mul_succ (2 * j) (2 * j)
    have hb : (2 * j) * (2 * j) = 4 * (j * j) := by grind
    have hc : j * (j + 1) = j * j + j := Nat.mul_succ j j
    omega
  omega

/-- `vValleyEO m` lies in scope `E‖O` (and hence `5:3`): every entry in `[0, m)` is even and
    every entry in `[m, 2m)` is odd. -/
theorem vValleyEO_parity_split (m : Nat) :
    (∀ i, i < m → vValleyEO m i % 2 = 0) ∧
    (∀ i, m ≤ i → i < 2 * m → vValleyEO m i % 2 = 1) := by
  refine ⟨fun i hi => ?_, fun i hi1 _ => ?_⟩
  · unfold vValleyEO; split <;> omega
  · unfold vValleyEO; split <;> omega

/-- Parity-balanced symmetric V-valley permutation of `{1, …, 2m}`:
    at distance `d` from the center, places `{2d + 1, 2d + 2}` on opposite wings with
    alternating parity on each wing. -/
def vValleyBal (m i : Nat) : Nat :=
  if i < m then
    let d := m - 1 - i
    if d % 2 = 0 then 2 * d + 2 else 2 * d + 1
  else
    let d := i - m
    if d % 2 = 0 then 2 * d + 1 else 2 * d + 2

theorem vValleyBal_isPerm (m : Nat) : IsPerm (2 * m) (vValleyBal m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold vValleyBal
    split <;> dsimp <;> split <;> omega
  · intro i j hi hj heq
    unfold vValleyBal at heq
    split at heq <;> split at heq <;> dsimp at heq <;> split at heq <;> split at heq <;> omega
  · intro y hy1 hy2
    let d := (y - 1) / 2
    have hdm : d < m := by omega
    by_cases hpar : d % 2 = 0
    · by_cases hyodd : y % 2 = 1
      · refine ⟨m + d, by omega, ?_⟩
        unfold vValleyBal
        have hge : ¬ (m + d < m) := by omega
        simp only [hge, ↓reduceIte]
        have hd : m + d - m = d := by omega
        simp only [hd, hpar, ↓reduceIte]; omega
      · refine ⟨m - 1 - d, by omega, ?_⟩
        unfold vValleyBal
        have hlt : m - 1 - d < m := by omega
        simp only [hlt, ↓reduceIte]
        have hd : m - 1 - (m - 1 - d) = d := by omega
        simp only [hd, hpar, ↓reduceIte]; omega
    · by_cases hyodd : y % 2 = 1
      · refine ⟨m - 1 - d, by omega, ?_⟩
        unfold vValleyBal
        have hlt : m - 1 - d < m := by omega
        simp only [hlt, ↓reduceIte]
        have hd : m - 1 - (m - 1 - d) = d := by omega
        simp only [hd, hpar, ↓reduceIte]; omega
      · refine ⟨m + d, by omega, ?_⟩
        unfold vValleyBal
        have hge : ¬ (m + d < m) := by omega
        simp only [hge, ↓reduceIte]
        have hd : m + d - m = d := by omega
        simp only [hd, hpar, ↓reduceIte]; omega

theorem vValleyBal_pair_sum (m d : Nat) (hdm : d < m) :
    vValleyBal m (m - 1 - d) + vValleyBal m (m + d) = 4 * d + 3 := by
  unfold vValleyBal
  have hlt : m - 1 - d < m := by omega
  have hge : ¬ (m + d < m) := by omega
  simp only [hlt, hge, ↓reduceIte]
  have hd1 : m - 1 - (m - 1 - d) = d := by omega
  have hd2 : m + d - m = d := by omega
  simp only [hd1, hd2]
  split <;> omega

theorem vValleyBal_central_sum (m j : Nat) (hjm : j ≤ m) :
    rangeSum (vValleyBal m) (m - j) (2 * j) = j * (2 * j + 1) := by
  induction j with
  | zero => simp [rangeSum]
  | succ j ih =>
    have hsplit1 := rangeSum_add (vValleyBal m) (m - (j + 1)) 1 (2 * j + 1)
    have h1 : 1 + (2 * j + 1) = 2 * (j + 1) := by omega
    rw [h1] at hsplit1
    rw [hsplit1]
    have hadj : m - (j + 1) + 1 = m - j := by omega
    rw [hadj]
    have hsplit2 := rangeSum_add (vValleyBal m) (m - j) (2 * j) 1
    rw [hsplit2, ih (by omega)]
    have htop : m - j + 2 * j = m + j := by omega
    rw [htop]
    simp only [rangeSum]
    have hz1 : m - (j + 1) + 0 = m - 1 - j := by omega
    have hz2 : m + j + 0 = m + j := by omega
    rw [hz1, hz2]
    have hpair := vValleyBal_pair_sum m j (by omega)
    have hmul : (j + 1) * (2 * (j + 1) + 1) = j * (2 * j + 1) + (4 * j + 3) := by
      have h2j : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
      rw [h2j]
      have ha : (j + 1) * (2 * j + 3) = j * (2 * j + 3) + (2 * j + 3) := Nat.succ_mul j (2 * j + 3)
      have hb : j * (2 * j + 3) = j * (2 * j + 1) + 2 * j := by grind
      omega
    omega

/-- **Exact attainment of `perm_interval_concentration` by `vValleyBal`:**
    On every central window `[m - j, m + j]` (`0 ≤ j ≤ m`),
    `2 * (P(m + j) - P(m - j)) = (2j)(2j + 1)`. -/
theorem vValleyBal_central_eq (m j : Nat) (hjm : j ≤ m) :
    2 * (rangeSum (vValleyBal m) 0 (m + j) - rangeSum (vValleyBal m) 0 (m - j)) =
      (2 * j) * (2 * j + 1) := by
  have h1 := rangeSum_add (vValleyBal m) 0 (m - j) (2 * j)
  have he1 : m - j + 2 * j = m + j := by omega
  rw [he1] at h1
  have hz : 0 + (m - j) = m - j := by omega
  rw [hz] at h1
  rw [vValleyBal_central_sum m j hjm] at h1
  have hmul : (2 * j) * (2 * j + 1) = 2 * (j * (2 * j + 1)) := by grind
  omega

/-! ## Section 2: Exact Affine-View Algebra & Constant-Pair-Sum `A ≥ 3` Freeze Theorem -/

/-- Affine reading `v ↦ A * v + B` applied entrywise to a sequence `π`. -/
def affineSeq (A B : Nat) (π : Nat → Nat) (i : Nat) : Nat := A * π i + B

/-- Distinct consecutive sums of `π` in the affine reading `A * v + B`. -/
def affineDistinctCount (A B n : Nat) (π : Nat → Nat) : Nat :=
  distinctSumCount n (affineSeq A B π)

/-- List of all `(length, v-sum)` pairs across consecutive runs of `π` on `0 .. n-1`. -/
def allLenSums (n : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u =>
    (List.range (n - u)).map fun d => (d + 1, segSum π u (u + d))

/-- Full-depth permanent ceiling `E(π)` (`METH-62`): count of distinct `(length, v-sum)` pairs. -/
def sameLenCount (n : Nat) (π : Nat → Nat) : Nat :=
  (allLenSums n π).eraseDups.length

theorem affine_rangeSum (A B : Nat) (π : Nat → Nat) (u k : Nat) :
    rangeSum (affineSeq A B π) u k = A * rangeSum π u k + B * k := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    simp only [rangeSum, ih, affineSeq]
    have hm1 : A * (rangeSum π u k + π (u + k)) = A * rangeSum π u k + A * π (u + k) :=
      Nat.mul_add A _ _
    have hm2 : B * (k + 1) = B * k + B := Nat.mul_succ B k
    omega

theorem affine_segSum (A B : Nat) (π : Nat → Nat) (u d : Nat) :
    segSum (affineSeq A B π) u (u + d) = A * segSum π u (u + d) + B * (d + 1) := by
  have e : u + d + 1 - u = d + 1 := by omega
  simp only [segSum, e, affine_rangeSum]

theorem allConsecSums_affine_eq_map (A B n : Nat) (π : Nat → Nat) :
    allConsecSums n (affineSeq A B π) =
      (allLenSums n π).map (fun p => A * p.2 + B * p.1) := by
  unfold allConsecSums allLenSums
  rw [List.map_flatMap]
  congr 1; funext u
  rw [List.map_map]
  congr 1; funext d
  exact affine_segSum A B π u d

/-! ### `List.eraseDups` length lemmas under arbitrary and injective maps -/

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (L1 L2 : List α), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, L2, hnd, hsub => by
    cases hnd with
    | cons hnot htail =>
      have ha : a ∈ L2 := hsub a (by simp)
      obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
      have hsub' : ∀ x ∈ as, x ∈ P ++ Q := fun x hx => by
        have hx2 := hsub x (by simp [hx])
        simp only [List.mem_append, List.mem_cons] at hx2 ⊢
        rcases hx2 with h | rfl | h
        · exact Or.inl h
        · exact absurd rfl (hnot x hx)
        · exact Or.inr h
      have ih := nodup_length_le_of_subset as (P ++ Q) htail hsub'
      simp only [List.length_cons, List.length_append] at ih ⊢
      omega

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    (L : List α) → L.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := eraseDups_nodup (as.filter fun b => !(b == a))
    refine List.Pairwise.cons (fun b hb heq => ?_) ih
    rw [List.mem_eraseDups, List.mem_filter] at hb
    subst heq
    simp at hb
termination_by L => L.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (L : List α) (x : α) :
    x ∈ L.eraseDups ↔ x ∈ L :=
  List.mem_eraseDups

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => by simp
  | a :: as, hnd, hinj => by
    cases hnd with
    | cons hnot htail =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj_on f as htail fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hba⟩ := hmem
      have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
      exact hnot b hb heq.symm

theorem eraseDups_map_le {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (L : List α) :
    (L.map f).eraseDups.length ≤ L.eraseDups.length := by
  have hsub : ∀ y ∈ (L.map f).eraseDups, y ∈ L.eraseDups.map f := fun y hy => by
    rw [mem_eraseDups_iff, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact List.mem_map.mpr ⟨x, (mem_eraseDups_iff L x).mpr hx, rfl⟩
  have hle := nodup_length_le_of_subset (L.map f).eraseDups (L.eraseDups.map f)
    (eraseDups_nodup _) hsub
  simpa [List.length_map] using hle

theorem eraseDups_map_eq_of_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (L : List α)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).eraseDups.length = L.eraseDups.length := by
  apply Nat.le_antisymm (eraseDups_map_le f L)
  have hnd_map : (L.eraseDups.map f).Nodup :=
    nodup_map_of_inj_on f L.eraseDups (eraseDups_nodup L) fun x hx y hy hxy =>
      hinj x ((mem_eraseDups_iff L x).mp hx) y ((mem_eraseDups_iff L y).mp hy) hxy
  have hsub : ∀ y ∈ L.eraseDups.map f, y ∈ (L.map f).eraseDups := fun y hy => by
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_eraseDups_iff]
    exact List.mem_map.mpr ⟨x, (mem_eraseDups_iff L x).mp hx, rfl⟩
  have hle := nodup_length_le_of_subset (L.eraseDups.map f) (L.map f).eraseDups hnd_map hsub
  simpa [List.length_map] using hle

/-- **GCD invariance of affine views (`ALL`):**
    Scaling `(A, B)` by any positive integer `g > 0` leaves `distinctSumCount` unchanged. -/
theorem affine_gcd_invariance (g A B n : Nat) (hg : 0 < g) (π : Nat → Nat) :
    affineDistinctCount (g * A) (g * B) n π = affineDistinctCount A B n π := by
  unfold affineDistinctCount distinctSumCount
  have hmap : allConsecSums n (affineSeq (g * A) (g * B) π) =
      (allConsecSums n (affineSeq A B π)).map (fun s => g * s) := by
    rw [allConsecSums_affine_eq_map, allConsecSums_affine_eq_map, List.map_map]
    congr 1; funext p; dsimp
    have h1 : g * (A * p.2 + B * p.1) = g * (A * p.2) + g * (B * p.1) := Nat.mul_add g _ _
    have h2 : g * (A * p.2) = g * A * p.2 := (Nat.mul_assoc g A p.2).symm
    have h3 : g * (B * p.1) = g * B * p.1 := (Nat.mul_assoc g B p.1).symm
    omega
  rw [hmap]
  exact eraseDups_map_eq_of_inj (fun s => g * s) _ fun x _ y _ hxy =>
    Nat.eq_of_mul_eq_mul_left hg hxy

theorem view_6v0_eq_v (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 6 0 n π = distinctSumCount n π := by
  have h := affine_gcd_invariance 6 1 0 n (by decide) π
  have h1 : affineDistinctCount 1 0 n π = distinctSumCount n π := by
    unfold affineDistinctCount distinctSumCount
    have hlist : allConsecSums n (affineSeq 1 0 π) = allConsecSums n π := by
      unfold allConsecSums
      congr 1; funext u; congr 1; funext d
      have e := affine_segSum 1 0 π u d; omega
    rw [hlist]
  simpa using h.trans h1

theorem view_6v3_eq_2v1 (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 6 3 n π = affineDistinctCount 2 1 n π := by
  simpa using affine_gcd_invariance 3 2 1 n (by decide) π

theorem view_6v2_eq_3v1 (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 6 2 n π = affineDistinctCount 3 1 n π := by
  simpa using affine_gcd_invariance 2 3 1 n (by decide) π

theorem view_6v4_eq_3v2 (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 6 4 n π = affineDistinctCount 3 2 n π := by
  simpa using affine_gcd_invariance 2 3 2 n (by decide) π

/-- **Universal permanent same-length ceiling (`ALL`, `METH-62`):**
    For EVERY affine reading `A·v + B` and EVERY sequence `π`,
    `affineDistinctCount A B n π ≤ sameLenCount n π`. -/
theorem affine_le_sameLen (A B n : Nat) (π : Nat → Nat) :
    affineDistinctCount A B n π ≤ sameLenCount n π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  exact eraseDups_map_le _ _

theorem coprime_dvd_of_mul_eq (A B Δs ΔL : Nat) (hcop : Nat.gcd A B = 1)
    (heq : A * Δs = B * ΔL) : A ∣ ΔL := by
  have hdvd : A ∣ B * ΔL := ⟨Δs, heq.symm⟩
  exact (Nat.Coprime.dvd_of_dvd_mul_left (show Nat.Coprime A B from hcop) hdvd)

/-- **Full-depth attainment (`ALL`, `METH-62`):**
    Whenever `Nat.gcd A B = 1` and `n < A`, every cross-length collision is impossible, so
    `affineDistinctCount A B n π = sameLenCount n π`. -/
theorem affine_eq_sameLen_of_coprime_gt (A B n : Nat) (π : Nat → Nat)
    (hcop : Nat.gcd A B = 1) (hA : n < A) :
    affineDistinctCount A B n π = sameLenCount n π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  apply eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · have hs : segSum π u2 (u2 + d2) ≤ segSum π u1 (u1 + d1) :=
        Classical.byContradiction fun hgt => by
          have hgt' : segSum π u1 (u1 + d1) < segSum π u2 (u2 + d2) := by omega
          have hmul1 : A * segSum π u1 (u1 + d1) < A * segSum π u2 (u2 + d2) :=
            Nat.mul_lt_mul_of_pos_left hgt' (by omega)
          have hmul2 : B * (d1 + 1) ≤ B * (d2 + 1) := Nat.mul_le_mul_left B (by omega)
          omega
      have hmul : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
          B * ((d2 + 1) - (d1 + 1)) := by
        have h1 : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
            A * segSum π u1 (u1 + d1) - A * segSum π u2 (u2 + d2) := Nat.mul_sub A _ _
        have h2 : B * ((d2 + 1) - (d1 + 1)) = B * (d2 + 1) - B * (d1 + 1) := Nat.mul_sub B _ _
        omega
      have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
      have hpos : 0 < (d2 + 1) - (d1 + 1) := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · by_cases hgt : d2 < d1
      · have hs : segSum π u1 (u1 + d1) ≤ segSum π u2 (u2 + d2) :=
          Classical.byContradiction fun hlt2 => by
            have hlt2' : segSum π u2 (u2 + d2) < segSum π u1 (u1 + d1) := by omega
            have hmul1 : A * segSum π u2 (u2 + d2) < A * segSum π u1 (u1 + d1) :=
              Nat.mul_lt_mul_of_pos_left hlt2' (by omega)
            have hmul2 : B * (d2 + 1) ≤ B * (d1 + 1) := Nat.mul_le_mul_left B (by omega)
            omega
        have hmul : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
            B * ((d1 + 1) - (d2 + 1)) := by
          have h1 : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
              A * segSum π u2 (u2 + d2) - A * segSum π u1 (u1 + d1) := Nat.mul_sub A _ _
          have h2 : B * ((d1 + 1) - (d2 + 1)) = B * (d1 + 1) - B * (d2 + 1) := Nat.mul_sub B _ _
          omega
        have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
        have hpos : 0 < (d1 + 1) - (d2 + 1) := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · omega
  have hS : segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) := by
    rw [hL] at heq
    have hApos : 0 < A := by omega
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  exact Prod.ext hL hS

/-! ### Universal Constant-Pair-Sum Freeze Theorem at `A ≥ 3` (`PAIRED`) -/

def ConstPairSum (m : Nat) (π : Nat → Nat) : Prop :=
  IsPerm (2 * m) π ∧ ∀ k, k < m → π (2 * k) + π (2 * k + 1) = 2 * m + 1

theorem constPairSum_prefix_even (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π) :
    ∀ k, k ≤ m → rangeSum π 0 (2 * k) = k * (2 * m + 1) := by
  intro k hk
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, rangeSum, rangeSum, ih (by omega)]
    have hp := hc.2 k (by omega)
    have h0 : 0 + 2 * k = 2 * k := by omega
    have h1 : 0 + (2 * k + 1) = 2 * k + 1 := by omega
    rw [h0, h1]
    have hm : (k + 1) * (2 * m + 1) = k * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul k (2 * m + 1)
    omega

theorem constPairSum_prefix_odd (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (k : Nat) (hk : k < m) :
    k * (2 * m + 1) + 1 ≤ rangeSum π 0 (2 * k + 1) ∧
    rangeSum π 0 (2 * k + 1) + 1 ≤ (k + 1) * (2 * m + 1) := by
  rw [rangeSum, constPairSum_prefix_even m π hc k (by omega)]
  have h0 : 0 + 2 * k = 2 * k := by omega
  rw [h0]
  have hb := hc.1.1 (2 * k) (by omega)
  have hm : (k + 1) * (2 * m + 1) = k * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul k (2 * m + 1)
  omega

/-- Exact upper and lower sum bounds for every run of length `L ≥ 1` inside a constant-pair-sum
    permutation (`W = 2m + 1`). -/
theorem constPairSum_run_bounds (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (u L : Nat) (hL : 1 ≤ L) (huL : u + L ≤ 2 * m) :
    (L % 2 = 1 → (L / 2) * (2 * m + 1) + 1 ≤ rangeSum π u L ∧
      rangeSum π u L + 1 ≤ (L / 2 + 1) * (2 * m + 1)) ∧
    (L % 2 = 0 → (L / 2 - 1) * (2 * m + 1) + 2 ≤ rangeSum π u L ∧
      rangeSum π u L + 2 ≤ (L / 2 + 1) * (2 * m + 1)) := by
  have hdiff : rangeSum π 0 u + rangeSum π u L = rangeSum π 0 (u + L) := by
    have h := rangeSum_add π 0 u L
    have hz : 0 + u = u := by omega
    rw [hz] at h; exact h.symm
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hodd
    by_cases hu : u % 2 = 0
    · have hua : u = 2 * (u / 2) := by omega
      have huv : u + L = 2 * (u / 2 + L / 2) + 1 := by omega
      have hdiff' : rangeSum π 0 (2 * (u / 2)) + rangeSum π u L =
          rangeSum π 0 (2 * (u / 2 + L / 2) + 1) := by
        rw [← hua, ← huv]; exact hdiff
      have hpe := constPairSum_prefix_even m π hc (u / 2) (by omega)
      have hpo := constPairSum_prefix_odd m π hc (u / 2 + L / 2) (by omega)
      have hmul : (u / 2 + L / 2) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2) * (2 * m + 1) := Nat.add_mul (u / 2) (L / 2) (2 * m + 1)
      have hmul2 : (u / 2 + L / 2 + 1) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2 + 1) * (2 * m + 1) := by
        have hx : u / 2 + L / 2 + 1 = u / 2 + (L / 2 + 1) := by omega
        rw [hx, Nat.add_mul]
      omega
    · have hua : u = 2 * (u / 2) + 1 := by omega
      have huv : u + L = 2 * (u / 2 + L / 2 + 1) := by omega
      have hdiff' : rangeSum π 0 (2 * (u / 2) + 1) + rangeSum π u L =
          rangeSum π 0 (2 * (u / 2 + L / 2 + 1)) := by
        rw [← hua, ← huv]; exact hdiff
      have hpo := constPairSum_prefix_odd m π hc (u / 2) (by omega)
      have hpe := constPairSum_prefix_even m π hc (u / 2 + L / 2 + 1) (by omega)
      have hmul1 : (u / 2 + 1) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul (u / 2) (2 * m + 1)
      have hmul2 : (u / 2 + L / 2 + 1) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2 + 1) * (2 * m + 1) := by
        have hx : u / 2 + L / 2 + 1 = u / 2 + (L / 2 + 1) := by omega
        rw [hx, Nat.add_mul]
      have hmul3 : (L / 2 + 1) * (2 * m + 1) =
          (L / 2) * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul (L / 2) (2 * m + 1)
      omega
  · intro heven
    have hd1 : 1 ≤ L / 2 := by omega
    have hmd1 : (L / 2 - 1) * (2 * m + 1) + (2 * m + 1) = (L / 2) * (2 * m + 1) := by
      have hx : (L / 2 - 1) + 1 = L / 2 := by omega
      calc (L / 2 - 1) * (2 * m + 1) + (2 * m + 1)
          = ((L / 2 - 1) + 1) * (2 * m + 1) := (Nat.succ_mul (L / 2 - 1) (2 * m + 1)).symm
        _ = (L / 2) * (2 * m + 1) := by rw [hx]
    have hmd2 : (L / 2 + 1) * (2 * m + 1) =
        (L / 2) * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul (L / 2) (2 * m + 1)
    by_cases hu : u % 2 = 0
    · have hua : u = 2 * (u / 2) := by omega
      have huv : u + L = 2 * (u / 2 + L / 2) := by omega
      have hdiff' : rangeSum π 0 (2 * (u / 2)) + rangeSum π u L =
          rangeSum π 0 (2 * (u / 2 + L / 2)) := by
        rw [← hua, ← huv]; exact hdiff
      have hp1 := constPairSum_prefix_even m π hc (u / 2) (by omega)
      have hp2 := constPairSum_prefix_even m π hc (u / 2 + L / 2) (by omega)
      have hmul : (u / 2 + L / 2) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2) * (2 * m + 1) := Nat.add_mul (u / 2) (L / 2) (2 * m + 1)
      omega
    · have hua : u = 2 * (u / 2) + 1 := by omega
      have huv : u + L = 2 * (u / 2 + L / 2) + 1 := by omega
      have hdiff' : rangeSum π 0 (2 * (u / 2) + 1) + rangeSum π u L =
          rangeSum π 0 (2 * (u / 2 + L / 2) + 1) := by
        rw [← hua, ← huv]; exact hdiff
      have hp1 := constPairSum_prefix_odd m π hc (u / 2) (by omega)
      have hp2 := constPairSum_prefix_odd m π hc (u / 2 + L / 2) (by omega)
      have hmul : (u / 2 + L / 2) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2) * (2 * m + 1) := Nat.add_mul (u / 2) (L / 2) (2 * m + 1)
      have hmul1 : (u / 2 + 1) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul (u / 2) (2 * m + 1)
      have hmul2 : (u / 2 + L / 2 + 1) * (2 * m + 1) =
          (u / 2) * (2 * m + 1) + (L / 2 + 1) * (2 * m + 1) := by
        have hx : u / 2 + L / 2 + 1 = u / 2 + (L / 2 + 1) := by omega
        rw [hx, Nat.add_mul]
      omega

/-- **Gap-3 strict monotonicity for constant-pair-sum permutations:**
    Whenever two runs differ in length by at least `3` (`L1 + 3 ≤ L2`), the longer run
    STRICTLY exceeds the shorter run in `#34`-sum (`rangeSum π u1 L1 < rangeSum π u2 L2`). -/
theorem constPairSum_gap3_strict_mono (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (u1 L1 u2 L2 : Nat) (hL1 : 1 ≤ L1) (hu1 : u1 + L1 ≤ 2 * m) (hu2 : u2 + L2 ≤ 2 * m)
    (hgap : L1 + 3 ≤ L2) :
    rangeSum π u1 L1 < rangeSum π u2 L2 := by
  have hb1 := constPairSum_run_bounds m π hc u1 L1 hL1 hu1
  have hb2 := constPairSum_run_bounds m π hc u2 L2 (by omega) hu2
  by_cases h1 : L1 % 2 = 1 <;> by_cases h2 : L2 % 2 = 1
  · have hu := (hb1.1 h1).2
    have hl := (hb2.1 h2).1
    have hd : L1 / 2 + 1 ≤ L2 / 2 := by omega
    have hmul : (L1 / 2 + 1) * (2 * m + 1) ≤ (L2 / 2) * (2 * m + 1) :=
      Nat.mul_le_mul_right (2 * m + 1) hd
    omega
  · have h2e : L2 % 2 = 0 := by omega
    have hu := (hb1.1 h1).2
    have hl := (hb2.2 h2e).1
    have hd : L1 / 2 + 1 ≤ L2 / 2 - 1 := by omega
    have hmul : (L1 / 2 + 1) * (2 * m + 1) ≤ (L2 / 2 - 1) * (2 * m + 1) :=
      Nat.mul_le_mul_right (2 * m + 1) hd
    omega
  · have h1e : L1 % 2 = 0 := by omega
    have hu := (hb1.2 h1e).2
    have hl := (hb2.1 h2).1
    have hd : L1 / 2 + 1 ≤ L2 / 2 := by omega
    have hmul : (L1 / 2 + 1) * (2 * m + 1) ≤ (L2 / 2) * (2 * m + 1) :=
      Nat.mul_le_mul_right (2 * m + 1) hd
    omega
  · have h1e : L1 % 2 = 0 := by omega
    have h2e : L2 % 2 = 0 := by omega
    have hu := (hb1.2 h1e).2
    have hl := (hb2.2 h2e).1
    have hd : L1 / 2 + 1 ≤ L2 / 2 - 1 := by omega
    have hmul : (L1 / 2 + 1) * (2 * m + 1) ≤ (L2 / 2 - 1) * (2 * m + 1) :=
      Nat.mul_le_mul_right (2 * m + 1) hd
    omega

/-- **Universal Constant-Pair-Sum Freeze Theorem at `A ≥ 3` (`PAIRED`):**
    For EVERY constant-pair-sum permutation `π` of `{1, …, 2m}` (`π(2k) + π(2k+1) = 2m + 1`)
    and EVERY coprime affine reading `A·v + B` with `Nat.gcd A B = 1` and `3 ≤ A`,
    100% of cross-length collisions vanish:
      `affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π`. -/
theorem constPairSum_affine_eq_sameLen (m A B : Nat) (π : Nat → Nat)
    (hc : ConstPairSum m π) (hcop : Nat.gcd A B = 1) (hA : 3 ≤ A) :
    affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  apply eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hseg1 : segSum π u1 (u1 + d1) = rangeSum π u1 (d1 + 1) := by
    have e : u1 + d1 + 1 - u1 = d1 + 1 := by omega
    simp [segSum, e]
  have hseg2 : segSum π u2 (u2 + d2) = rangeSum π u2 (d2 + 1) := by
    have e : u2 + d2 + 1 - u2 = d2 + 1 := by omega
    simp [segSum, e]
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · have hs : segSum π u2 (u2 + d2) ≤ segSum π u1 (u1 + d1) :=
        Classical.byContradiction fun hgt => by
          have hgt' : segSum π u1 (u1 + d1) < segSum π u2 (u2 + d2) := by omega
          have hmul1 : A * segSum π u1 (u1 + d1) < A * segSum π u2 (u2 + d2) :=
            Nat.mul_lt_mul_of_pos_left hgt' (by omega)
          have hmul2 : B * (d1 + 1) ≤ B * (d2 + 1) := Nat.mul_le_mul_left B (by omega)
          omega
      have hmul : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
          B * ((d2 + 1) - (d1 + 1)) := by
        have h1 : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
            A * segSum π u1 (u1 + d1) - A * segSum π u2 (u2 + d2) := Nat.mul_sub A _ _
        have h2 : B * ((d2 + 1) - (d1 + 1)) = B * (d2 + 1) - B * (d1 + 1) := Nat.mul_sub B _ _
        omega
      have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
      have hpos : 0 < (d2 + 1) - (d1 + 1) := by omega
      have hgap : (d1 + 1) + 3 ≤ d2 + 1 := by
        have := Nat.le_of_dvd hpos hdvd; omega
      have hstrict := constPairSum_gap3_strict_mono m π hc u1 (d1 + 1) u2 (d2 + 1)
        (by omega) (by omega) (by omega) hgap
      rw [← hseg1, ← hseg2] at hstrict
      omega
    · by_cases hgt : d2 < d1
      · have hs : segSum π u1 (u1 + d1) ≤ segSum π u2 (u2 + d2) :=
          Classical.byContradiction fun hlt2 => by
            have hlt2' : segSum π u2 (u2 + d2) < segSum π u1 (u1 + d1) := by omega
            have hmul1 : A * segSum π u2 (u2 + d2) < A * segSum π u1 (u1 + d1) :=
              Nat.mul_lt_mul_of_pos_left hlt2' (by omega)
            have hmul2 : B * (d2 + 1) ≤ B * (d1 + 1) := Nat.mul_le_mul_left B (by omega)
            omega
        have hmul : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
            B * ((d1 + 1) - (d2 + 1)) := by
          have h1 : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
              A * segSum π u2 (u2 + d2) - A * segSum π u1 (u1 + d1) := Nat.mul_sub A _ _
          have h2 : B * ((d1 + 1) - (d2 + 1)) = B * (d1 + 1) - B * (d2 + 1) := Nat.mul_sub B _ _
          omega
        have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
        have hpos : 0 < (d1 + 1) - (d2 + 1) := by omega
        have hgap : (d2 + 1) + 3 ≤ d1 + 1 := by
          have := Nat.le_of_dvd hpos hdvd; omega
        have hstrict := constPairSum_gap3_strict_mono m π hc u2 (d2 + 1) u1 (d1 + 1)
          (by omega) (by omega) (by omega) hgap
        rw [← hseg1, ← hseg2] at hstrict
        omega
      · omega
  have hS : segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) := by
    rw [hL] at heq
    have hApos : 0 < A := by omega
    have hmul_eq : A * segSum π u1 (u1 + d1) = A * segSum π u2 (u2 + d2) := by omega
    exact Nat.eq_of_mul_eq_mul_left hApos hmul_eq
  exact Prod.ext hL hS

/-- **Exact Mod-6 & `4v + 3` Freeze Corollary (`PAIRED`, `K = 1`):**
    On EVERY single-pair-sum permutation (`the snake` and all antipodal pair permutations with
    `π(2k) + π(2k + 1) = 2m + 1`), all four `A_eff ≥ 3` mod-6 views (`6v+1, 6v+2, 6v+4, 6v+5`)
    and `4v+3` coincide identically with `sameLenCount (2 * m) π`. -/
theorem constPairSum_mod6_freeze (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π) :
    affineDistinctCount 6 1 (2 * m) π = sameLenCount (2 * m) π ∧
    affineDistinctCount 6 2 (2 * m) π = sameLenCount (2 * m) π ∧
    affineDistinctCount 6 4 (2 * m) π = sameLenCount (2 * m) π ∧
    affineDistinctCount 6 5 (2 * m) π = sameLenCount (2 * m) π ∧
    affineDistinctCount 4 3 (2 * m) π = sameLenCount (2 * m) π := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact constPairSum_affine_eq_sameLen m 6 1 π hc (by decide) (by decide)
  · rw [view_6v2_eq_3v1]
    exact constPairSum_affine_eq_sameLen m 3 1 π hc (by decide) (by decide)
  · rw [view_6v4_eq_3v2]
    exact constPairSum_affine_eq_sameLen m 3 2 π hc (by decide) (by decide)
  · exact constPairSum_affine_eq_sameLen m 6 5 π hc (by decide) (by decide)
  · exact constPairSum_affine_eq_sameLen m 4 3 π hc (by decide) (by decide)

/-- **Contrapositive detector (`ALL`):**
    Any permutation whose `6v + 2` (`3v + 1`) and `6v + 4` (`3v + 2`) counts differ (or whose
    `6v + 1` and `6v + 2` counts differ) CANNOT have constant adjacent pair sums. -/
theorem nonfreeze_mod6_implies_not_constPairSum (m : Nat) (π : Nat → Nat)
    (hne : affineDistinctCount 6 2 (2 * m) π ≠ affineDistinctCount 6 4 (2 * m) π ∨
           affineDistinctCount 6 1 (2 * m) π ≠ affineDistinctCount 6 2 (2 * m) π) :
    ¬ ConstPairSum m π := by
  intro hc
  obtain ⟨h1, h2, h4, _, _⟩ := constPairSum_mod6_freeze m π hc
  rcases hne with h | h
  · exact h (h2.trans h4.symm)
  · exact h (h1.trans h2.symm)

/-! ### Universal Flat-Pair-Band Freeze Theorem at `A ≥ 5` (`PAIRED` / `E_1‖O_flat`) -/

/-- Flat pair-band predicate: a permutation of `{1, …, 4h}` whose every adjacent pair has sum
    at least `4h`. Covers ALL `E_1‖O_flat` and `O_flat‖E_1` permutations (`523`, `6277`,
    `two snakes`, arbitrary interleavings of `4h` and `4h + 2` pairs) as well as `the snake`. -/
def FlatPairBand (h : Nat) (π : Nat → Nat) : Prop :=
  IsPerm (4 * h) π ∧ ∀ k, k < 2 * h → 4 * h ≤ π (2 * k) + π (2 * k + 1)

theorem flatPairBand_even_ge (h : Nat) (π : Nat → Nat) (hf : FlatPairBand h π) (a : Nat) :
    ∀ d, a + d ≤ 2 * h → d * (4 * h) ≤ rangeSum π (2 * a) (2 * d)
  | 0, _ => by simp [rangeSum]
  | d + 1, had => by
    have h2 : 2 * (d + 1) = 2 * d + 2 := by omega
    rw [h2, rangeSum, rangeSum]
    have ih := flatPairBand_even_ge h π hf a d (by omega)
    have hidx0 : 2 * a + 2 * d = 2 * (a + d) := by omega
    have hidx1 : 2 * a + (2 * d + 1) = 2 * (a + d) + 1 := by omega
    rw [hidx0, hidx1]
    have hp := hf.2 (a + d) (by omega)
    have hm : (d + 1) * (4 * h) = d * (4 * h) + 4 * h := Nat.succ_mul d (4 * h)
    omega

theorem flatPairBand_even_le (h : Nat) (π : Nat → Nat) (hf : FlatPairBand h π) (a d : Nat)
    (had : a + d ≤ 2 * h) :
    rangeSum π (2 * a) (2 * d) ≤ d * (4 * h) + 2 * h := by
  have htot := total_le (4 * h) π hf.1
  have hsplit1 := rangeSum_add π 0 (2 * a) (2 * d)
  have hz : 0 + 2 * a = 2 * a := by omega
  rw [hz] at hsplit1
  have hsplit2 := rangeSum_add π 0 (2 * a + 2 * d) (2 * (2 * h - (a + d)))
  have hz2 : 0 + (2 * a + 2 * d) = 2 * (a + d) := by omega
  have he4 : 2 * a + 2 * d + 2 * (2 * h - (a + d)) = 4 * h := by omega
  rw [hz2, he4] at hsplit2
  have hL := flatPairBand_even_ge h π hf 0 a (by omega)
  have h20 : 2 * 0 = 0 := rfl
  rw [h20] at hL
  have hR := flatPairBand_even_ge h π hf (a + d) (2 * h - (a + d)) (by omega)
  have hmul : a * (4 * h) + d * (4 * h) + (2 * h - (a + d)) * (4 * h) = (2 * h) * (4 * h) := by
    have h1 : a * (4 * h) + d * (4 * h) = (a + d) * (4 * h) := (Nat.add_mul a d (4 * h)).symm
    have h2 : (a + d) * (4 * h) + (2 * h - (a + d)) * (4 * h) =
        ((a + d) + (2 * h - (a + d))) * (4 * h) := (Nat.add_mul (a + d) _ (4 * h)).symm
    have h3 : (a + d) + (2 * h - (a + d)) = 2 * h := by omega
    rw [h1, h2, h3]
  have h4 : (4 * h) * (4 * h + 1) = 2 * ((2 * h) * (4 * h) + 2 * h) := by grind
  omega

theorem flatPairBand_run_bounds (h : Nat) (π : Nat → Nat) (hf : FlatPairBand h π)
    (u L : Nat) (hL : 1 ≤ L) (huL : u + L ≤ 4 * h) :
    (L % 2 = 1 → (L / 2) * (4 * h) + 1 ≤ rangeSum π u L ∧
      rangeSum π u L ≤ (L / 2 + 1) * (4 * h) + 2 * h) ∧
    (L % 2 = 0 → (L / 2 - 1) * (4 * h) + 2 ≤ rangeSum π u L ∧
      rangeSum π u L + 2 ≤ (L / 2 + 1) * (4 * h) + 2 * h) := by
  have hh1 : 1 ≤ h := by omega
  constructor
  · intro hodd
    by_cases hu : u % 2 = 0
    · have hua : u = 2 * (u / 2) := by omega
      have hLe : L = 2 * (L / 2) + 1 := by omega
      have hsplit : rangeSum π u L = rangeSum π (2 * (u / 2)) (2 * (L / 2)) + π (u + 2 * (L / 2)) := by
        rw [← hua]
        have hs := rangeSum_add π u (2 * (L / 2)) 1
        rw [← hLe] at hs
        have h1 : rangeSum π (u + 2 * (L / 2)) 1 = π (u + 2 * (L / 2)) := by simp [rangeSum]
        rw [h1] at hs; exact hs
      have hge := flatPairBand_even_ge h π hf (u / 2) (L / 2) (by omega)
      have hle := flatPairBand_even_le h π hf (u / 2) (L / 2) (by omega)
      have hb := hf.1.1 (u + 2 * (L / 2)) (by omega)
      have hm : (L / 2 + 1) * (4 * h) = (L / 2) * (4 * h) + 4 * h := Nat.succ_mul (L / 2) (4 * h)
      omega
    · have hua : u = 2 * (u / 2) + 1 := by omega
      have hL1 : L = 1 + 2 * (L / 2) := by omega
      have hlow : rangeSum π u L = π u + rangeSum π (2 * (u / 2 + 1)) (2 * (L / 2)) := by
        have hs := rangeSum_add π u 1 (2 * (L / 2))
        have hu1 : u + 1 = 2 * (u / 2 + 1) := by omega
        rw [← hL1, hu1] at hs
        have h1 : rangeSum π u 1 = π u := by simp [rangeSum]
        rw [h1] at hs; exact hs
      have hge := flatPairBand_even_ge h π hf (u / 2 + 1) (L / 2) (by omega)
      have hbu := hf.1.1 u (by omega)
      have hup : π (2 * (u / 2)) + rangeSum π u L = rangeSum π (2 * (u / 2)) (2 * (L / 2 + 1)) := by
        have hs := rangeSum_add π (2 * (u / 2)) 1 L
        have h1L : 1 + L = 2 * (L / 2 + 1) := by omega
        have h1 : rangeSum π (2 * (u / 2)) 1 = π (2 * (u / 2)) := by simp [rangeSum]
        have hu' : 2 * (u / 2) + 1 = u := by omega
        rw [h1L, h1, hu'] at hs; exact hs.symm
      have hle := flatPairBand_even_le h π hf (u / 2) (L / 2 + 1) (by omega)
      have hbp := hf.1.1 (2 * (u / 2)) (by omega)
      omega
  · intro heven
    have hd1 : 1 ≤ L / 2 := by omega
    have hmd1 : (L / 2 - 1) * (4 * h) + 4 * h = (L / 2) * (4 * h) := by
      have hx : (L / 2 - 1) + 1 = L / 2 := by omega
      calc (L / 2 - 1) * (4 * h) + 4 * h
          = ((L / 2 - 1) + 1) * (4 * h) := (Nat.succ_mul (L / 2 - 1) (4 * h)).symm
        _ = (L / 2) * (4 * h) := by rw [hx]
    have hmd2 : (L / 2 + 1) * (4 * h) = (L / 2) * (4 * h) + 4 * h := Nat.succ_mul (L / 2) (4 * h)
    by_cases hu : u % 2 = 0
    · have hua : u = 2 * (u / 2) := by omega
      have hLe : L = 2 * (L / 2) := by omega
      have hge := flatPairBand_even_ge h π hf (u / 2) (L / 2) (by omega)
      have hle := flatPairBand_even_le h π hf (u / 2) (L / 2) (by omega)
      rw [← hua, ← hLe] at hge hle
      omega
    · have hua : u = 2 * (u / 2) + 1 := by omega
      have hlow : rangeSum π u L =
          π u + rangeSum π (2 * (u / 2 + 1)) (2 * (L / 2 - 1)) + π (u + 1 + 2 * (L / 2 - 1)) := by
        have hLsplit : L = 1 + (2 * (L / 2 - 1) + 1) := by omega
        have hs := rangeSum_add π u 1 (2 * (L / 2 - 1) + 1)
        have h1 : rangeSum π u 1 = π u := by simp [rangeSum]
        have hu1 : u + 1 = 2 * (u / 2 + 1) := by omega
        rw [← hLsplit, h1] at hs
        rw [hs, rangeSum, hu1]; omega
      have hge := flatPairBand_even_ge h π hf (u / 2 + 1) (L / 2 - 1) (by omega)
      have hb1 := hf.1.1 u (by omega)
      have hb2 := hf.1.1 (u + 1 + 2 * (L / 2 - 1)) (by omega)
      have hup : π (2 * (u / 2)) + rangeSum π u L + π (2 * (u / 2) + (1 + L)) =
          rangeSum π (2 * (u / 2)) (2 * (L / 2 + 1)) := by
        have h1L : 2 * (L / 2 + 1) = (1 + L) + 1 := by omega
        rw [h1L, rangeSum]
        have hs := rangeSum_add π (2 * (u / 2)) 1 L
        have h1 : rangeSum π (2 * (u / 2)) 1 = π (2 * (u / 2)) := by simp [rangeSum]
        have hu' : 2 * (u / 2) + 1 = u := by omega
        rw [h1, hu'] at hs; omega
      have hle := flatPairBand_even_le h π hf (u / 2) (L / 2 + 1) (by omega)
      have hba := hf.1.1 (2 * (u / 2)) (by omega)
      have hbb := hf.1.1 (2 * (u / 2) + (1 + L)) (by omega)
      omega

/-- **Gap-5 strict monotonicity for `FlatPairBand` permutations:**
    Whenever `L1 + 5 ≤ L2`, `rangeSum π u1 L1 < rangeSum π u2 L2`. -/
theorem flatPairBand_gap5_strict_mono (h : Nat) (π : Nat → Nat) (hf : FlatPairBand h π)
    (u1 L1 u2 L2 : Nat) (hL1 : 1 ≤ L1) (hu1 : u1 + L1 ≤ 4 * h) (hu2 : u2 + L2 ≤ 4 * h)
    (hgap : L1 + 5 ≤ L2) :
    rangeSum π u1 L1 < rangeSum π u2 L2 := by
  have hb1 := flatPairBand_run_bounds h π hf u1 L1 hL1 hu1
  have hb2 := flatPairBand_run_bounds h π hf u2 L2 (by omega) hu2
  have hh1 : 1 ≤ h := by omega
  by_cases h1 : L1 % 2 = 1 <;> by_cases h2 : L2 % 2 = 1
  · have hu := (hb1.1 h1).2
    have hl := (hb2.1 h2).1
    have hd : L1 / 2 + 2 ≤ L2 / 2 := by omega
    have hmul : (L1 / 2 + 2) * (4 * h) ≤ (L2 / 2) * (4 * h) :=
      Nat.mul_le_mul_right (4 * h) hd
    have hstep : (L1 / 2 + 2) * (4 * h) = (L1 / 2 + 1) * (4 * h) + 4 * h :=
      Nat.succ_mul (L1 / 2 + 1) (4 * h)
    omega
  · have h2e : L2 % 2 = 0 := by omega
    have hu := (hb1.1 h1).2
    have hl := (hb2.2 h2e).1
    have hd : L1 / 2 + 2 ≤ L2 / 2 - 1 := by omega
    have hmul : (L1 / 2 + 2) * (4 * h) ≤ (L2 / 2 - 1) * (4 * h) :=
      Nat.mul_le_mul_right (4 * h) hd
    have hstep : (L1 / 2 + 2) * (4 * h) = (L1 / 2 + 1) * (4 * h) + 4 * h :=
      Nat.succ_mul (L1 / 2 + 1) (4 * h)
    omega
  · have h1e : L1 % 2 = 0 := by omega
    have hu := (hb1.2 h1e).2
    have hl := (hb2.1 h2).1
    have hd : L1 / 2 + 2 ≤ L2 / 2 := by omega
    have hmul : (L1 / 2 + 2) * (4 * h) ≤ (L2 / 2) * (4 * h) :=
      Nat.mul_le_mul_right (4 * h) hd
    have hstep : (L1 / 2 + 2) * (4 * h) = (L1 / 2 + 1) * (4 * h) + 4 * h :=
      Nat.succ_mul (L1 / 2 + 1) (4 * h)
    omega
  · have h1e : L1 % 2 = 0 := by omega
    have h2e : L2 % 2 = 0 := by omega
    have hu := (hb1.2 h1e).2
    have hl := (hb2.2 h2e).1
    have hd : L1 / 2 + 2 ≤ L2 / 2 - 1 := by omega
    have hmul : (L1 / 2 + 2) * (4 * h) ≤ (L2 / 2 - 1) * (4 * h) :=
      Nat.mul_le_mul_right (4 * h) hd
    have hstep : (L1 / 2 + 2) * (4 * h) = (L1 / 2 + 1) * (4 * h) + 4 * h :=
      Nat.succ_mul (L1 / 2 + 1) (4 * h)
    omega

/-- **Universal Flat-Pair-Band Freeze Theorem at `A ≥ 5` (`PAIRED` / `E_1‖O_flat`):**
    For EVERY flat pair-band permutation `π` of `{1, …, 4h}` (`π(2k) + π(2k + 1) ≥ 4h`,
    covering `523`, `6277`, `two snakes`, all `E_1‖O_flat` and `O_flat‖E_1` permutations,
    and `the snake`) and EVERY coprime affine reading `Nat.gcd A B = 1` with `5 ≤ A`,
    100% of cross-length collisions vanish:
      `affineDistinctCount A B (4 * h) π = sameLenCount (4 * h) π`. -/
theorem flatPairBand_affine_eq_sameLen (h A B : Nat) (π : Nat → Nat)
    (hf : FlatPairBand h π) (hcop : Nat.gcd A B = 1) (hA : 5 ≤ A) :
    affineDistinctCount A B (4 * h) π = sameLenCount (4 * h) π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  apply eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hseg1 : segSum π u1 (u1 + d1) = rangeSum π u1 (d1 + 1) := by
    have e : u1 + d1 + 1 - u1 = d1 + 1 := by omega
    simp [segSum, e]
  have hseg2 : segSum π u2 (u2 + d2) = rangeSum π u2 (d2 + 1) := by
    have e : u2 + d2 + 1 - u2 = d2 + 1 := by omega
    simp [segSum, e]
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · have hs : segSum π u2 (u2 + d2) ≤ segSum π u1 (u1 + d1) :=
        Classical.byContradiction fun hgt => by
          have hgt' : segSum π u1 (u1 + d1) < segSum π u2 (u2 + d2) := by omega
          have hmul1 : A * segSum π u1 (u1 + d1) < A * segSum π u2 (u2 + d2) :=
            Nat.mul_lt_mul_of_pos_left hgt' (by omega)
          have hmul2 : B * (d1 + 1) ≤ B * (d2 + 1) := Nat.mul_le_mul_left B (by omega)
          omega
      have hmul : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
          B * ((d2 + 1) - (d1 + 1)) := by
        have h1 : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
            A * segSum π u1 (u1 + d1) - A * segSum π u2 (u2 + d2) := Nat.mul_sub A _ _
        have h2 : B * ((d2 + 1) - (d1 + 1)) = B * (d2 + 1) - B * (d1 + 1) := Nat.mul_sub B _ _
        omega
      have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
      have hpos : 0 < (d2 + 1) - (d1 + 1) := by omega
      have hgap : (d1 + 1) + 5 ≤ d2 + 1 := by
        have := Nat.le_of_dvd hpos hdvd; omega
      have hstrict := flatPairBand_gap5_strict_mono h π hf u1 (d1 + 1) u2 (d2 + 1)
        (by omega) (by omega) (by omega) hgap
      rw [← hseg1, ← hseg2] at hstrict
      omega
    · by_cases hgt : d2 < d1
      · have hs : segSum π u1 (u1 + d1) ≤ segSum π u2 (u2 + d2) :=
          Classical.byContradiction fun hlt2 => by
            have hlt2' : segSum π u2 (u2 + d2) < segSum π u1 (u1 + d1) := by omega
            have hmul1 : A * segSum π u2 (u2 + d2) < A * segSum π u1 (u1 + d1) :=
              Nat.mul_lt_mul_of_pos_left hlt2' (by omega)
            have hmul2 : B * (d2 + 1) ≤ B * (d1 + 1) := Nat.mul_le_mul_left B (by omega)
            omega
        have hmul : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
            B * ((d1 + 1) - (d2 + 1)) := by
          have h1 : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
              A * segSum π u2 (u2 + d2) - A * segSum π u1 (u1 + d1) := Nat.mul_sub A _ _
          have h2 : B * ((d1 + 1) - (d2 + 1)) = B * (d1 + 1) - B * (d2 + 1) := Nat.mul_sub B _ _
          omega
        have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
        have hpos : 0 < (d1 + 1) - (d2 + 1) := by omega
        have hgap : (d2 + 1) + 5 ≤ d1 + 1 := by
          have := Nat.le_of_dvd hpos hdvd; omega
        have hstrict := flatPairBand_gap5_strict_mono h π hf u2 (d2 + 1) u1 (d1 + 1)
          (by omega) (by omega) (by omega) hgap
        rw [← hseg1, ← hseg2] at hstrict
        omega
      · omega
  have hS : segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) := by
    rw [hL] at heq
    have hApos : 0 < A := by omega
    have hmul_eq : A * segSum π u1 (u1 + d1) = A * segSum π u2 (u2 + d2) := by omega
    exact Nat.eq_of_mul_eq_mul_left hApos hmul_eq
  exact Prod.ext hL hS

/-- **Exact `6v + 1` / `6v + 5` Freeze Corollary (`PAIRED` / `E_1‖O_flat`):**
    On EVERY flat pair-band permutation (`523`, `6277`, `two snakes`, all `E_1‖O_flat` and
    `O_flat‖E_1` permutations), `6v + 1` and `6v + 5` coincide identically with `sameLenCount`. -/
theorem flatPairBand_mod6_freeze (h : Nat) (π : Nat → Nat) (hf : FlatPairBand h π) :
    affineDistinctCount 6 1 (4 * h) π = sameLenCount (4 * h) π ∧
    affineDistinctCount 6 5 (4 * h) π = sameLenCount (4 * h) π :=
  ⟨flatPairBand_affine_eq_sameLen h 6 1 π hf (by decide) (by decide),
   flatPairBand_affine_eq_sameLen h 6 5 π hf (by decide) (by decide)⟩

/-! ## Section 3: Base-3 / Mod-3 Algebraic Structure & Exact Polynomial Proofs of Strict Drops -/

/-- Doubling modulo 3 is an involution fixing `0` and swapping `1 ↔ 2`
    (the algebraic mechanism behind level-by-level mod-3 colour alternation). -/
theorem mod3_doubling_involution (x : Nat) :
    (2 * (2 * x)) % 3 = x % 3 ∧
    (2 * 0) % 3 = 0 ∧ (2 * 1) % 3 = 2 ∧ (2 * 2) % 3 = 1 := by
  omega

/-- **Exact Palindromic Polynomial Proof of `Φ_{E‖O}(f_V) < Φ_1(f_V)`:**
    Setting `s = e^{-2u/3} = p / q ∈ (0, 1)` (`0 < p < q`), the three hyperbolic tangents satisfy
    `tanh(2u/3) = (q² - p²)/(q² + p²)`, `tanh(u) = (q³ - p³)/(q³ + p³)`,
    `tanh(2u) = (q⁶ - p⁶)/(q⁶ + p⁶)`. Clearing denominators yields the exact identity
      `4(q³ - p³)(q² + p²)(q⁶ + p⁶) - 3(q² - p²)(q³ + p³)(q⁶ + p⁶) - (q⁶ - p⁶)(q² + p²)(q³ + p³)`
      `= 2 p² q² (q - p)³ (3q⁴ + 5q³p + 6q²p² + 5qp³ + 3p⁴) > 0`,
    proving strictly that `5:3` parity splitting beats the parity-blind global V-valley floor
    for EVERY `u > 0` without relying on any real-number or transcendental axiom. -/
theorem vValley_eo_strictly_below_blind_poly (p q : Int) (hp : 0 < p) (hpq : p < q) :
    3 * (q ^ 2 - p ^ 2) * (q ^ 3 + p ^ 3) * (q ^ 6 + p ^ 6) +
    (q ^ 6 - p ^ 6) * (q ^ 2 + p ^ 2) * (q ^ 3 + p ^ 3) <
    4 * (q ^ 3 - p ^ 3) * (q ^ 2 + p ^ 2) * (q ^ 6 + p ^ 6) := by
  have hid :
      4 * (q ^ 3 - p ^ 3) * (q ^ 2 + p ^ 2) * (q ^ 6 + p ^ 6) -
      (3 * (q ^ 2 - p ^ 2) * (q ^ 3 + p ^ 3) * (q ^ 6 + p ^ 6) +
       (q ^ 6 - p ^ 6) * (q ^ 2 + p ^ 2) * (q ^ 3 + p ^ 3)) =
      2 * (p * p) * (q * q) * ((q - p) * (q - p) * (q - p)) *
      (3 * (q * q * q * q) + 5 * (q * q * q * p) + 6 * (q * q * p * p) +
       5 * (q * p * p * p) + 3 * (p * p * p * p)) := by
    grind
  have hq : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * q * q := Int.mul_pos hq2 hq
  have hq4 : 0 < q * q * q * q := Int.mul_pos hq3 hq
  have hp3 : 0 < p * p * p := Int.mul_pos hp2 hp
  have hp4 : 0 < p * p * p * p := Int.mul_pos hp3 hp
  have hqp3 : 0 < (q - p) * (q - p) * (q - p) := Int.mul_pos (Int.mul_pos hqp hqp) hqp
  have hpal : 0 < 3 * (q * q * q * q) + 5 * (q * q * q * p) + 6 * (q * q * p * p) +
      5 * (q * p * p * p) + 3 * (p * p * p * p) := by
    have t1 : 0 < q * q * q * p := Int.mul_pos hq3 hp
    have t2 : 0 < q * q * p * p := Int.mul_pos (Int.mul_pos hq2 hp) hp
    have t3 : 0 < q * p * p * p := Int.mul_pos (Int.mul_pos (Int.mul_pos hq hp) hp) hp
    omega
  have hpos : 0 < 2 * (p * p) * (q * q) * ((q - p) * (q - p) * (q - p)) *
      (3 * (q * q * q * q) + 5 * (q * q * q * p) + 6 * (q * q * p * p) +
       5 * (q * p * p * p) + 3 * (p * p * p * p)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hp2) hq2) hqp3) hpal
  omega

/-- **Pattern 5 Exact Algebraic Proof (`Ψ_{E‖O}(flat) < Ψ_1(flat)`):**
    For every `y = p / q ∈ [1/3, 1)` (covering `y = e^{-1} ≈ 0.36788`),
      `(4 + y + y^3) / 16 < (1 + y^2) / 4`. -/
theorem flat_eo_poisson_strictly_below_blind (p q : Int)
    (hq : 0 < q) (hlo : q ≤ 3 * p) (hhi : p < q) :
    4 * q ^ 3 + p * q ^ 2 + p ^ 3 < 4 * (q ^ 3 + p ^ 2 * q) := by
  have hid : 4 * (q ^ 3 + p ^ 2 * q) - (4 * q ^ 3 + p * q ^ 2 + p ^ 3) =
      p * (4 * p * q - q * q - p * p) := by grind
  have hp : 0 < p := by omega
  have hquad : 0 < 9 * (4 * p * q - q * q - p * p) := by
    have hq2 : 9 * (4 * p * q - q * q - p * p) =
        (3 * p - q) * (11 * q - 3 * p) + 2 * (q * q) := by grind
    have h1 : 0 ≤ 3 * p - q := by omega
    have h2 : 0 ≤ 11 * q - 3 * p := by omega
    have h3 : 0 ≤ (3 * p - q) * (11 * q - 3 * p) := Int.mul_nonneg h1 h2
    have h4 : 0 < q * q := Int.mul_pos hq hq
    omega
  have hmid : 0 < 4 * p * q - q * q - p * p := by omega
  have hpos : 0 < p * (4 * p * q - q * q - p * p) := Int.mul_pos hp hmid
  omega

/-- **Exact Algebraic Proof that `Ψ_1(flat) < Φ_1(f_V)` (No Shape Has Cap `0.283`):**
    Writing `Φ_1(f_V) = 1 / (2(1 + t))` with `t = e^{π/2 - 2} < 2/3` and
    `Ψ_1(flat) = (1 + y^2) / 4` with `y = e^{-1} < 2/5`,
      `(1 + y^2) / 4 < 1 / (2(1 + t))`. -/
theorem vValley_floor_strictly_above_flat_poisson (pt qt py qy : Int)
    (hqt : 0 < qt) (hqy : 0 < qy) (hpt0 : 0 ≤ pt) (hpy0 : 0 ≤ py)
    (hpt : 3 * pt < 2 * qt) (hpy : 5 * py < 2 * qy) :
    (qt + pt) * (qy ^ 2 + py ^ 2) < 2 * qt * qy ^ 2 := by
  have h1 : 3 * (qt + pt) < 5 * qt := by omega
  have h2 : 25 * (qy ^ 2 + py ^ 2) < 29 * qy ^ 2 := by
    have hsq : 25 * py * py < 4 * qy * qy := by
      have ha : 0 ≤ 5 * py := by omega
      have hb : 5 * py < 2 * qy := by omega
      have hmul : (5 * py) * (5 * py) < (2 * qy) * (2 * qy) := by
        have hle1 : (5 * py) * (5 * py) ≤ (5 * py) * (2 * qy) := Int.mul_le_mul_of_nonneg_left (by omega) ha
        have hlt2 : (5 * py) * (2 * qy) < (2 * qy) * (2 * qy) := Int.mul_lt_mul_of_pos_right hb (by omega)
        omega
      grind
    grind
  have hlhs_pos : 0 < 3 * (qt + pt) := by omega
  have hrhs_pos : 0 < 25 * (qy ^ 2 + py ^ 2) := by
    have := Int.mul_pos hqy hqy
    have := Int.mul_nonneg hpy0 hpy0
    grind
  have hprod : (3 * (qt + pt)) * (25 * (qy ^ 2 + py ^ 2)) < (5 * qt) * (29 * qy ^ 2) := by
    have hle1 : (3 * (qt + pt)) * (25 * (qy ^ 2 + py ^ 2)) < (3 * (qt + pt)) * (29 * qy ^ 2) :=
      Int.mul_lt_mul_of_pos_left h2 hlhs_pos
    have hq2p : 0 < 29 * qy ^ 2 := by
      have := Int.mul_pos hqy hqy; grind
    have hlt2 : (3 * (qt + pt)) * (29 * qy ^ 2) < (5 * qt) * (29 * qy ^ 2) :=
      Int.mul_lt_mul_of_pos_right h1 hq2p
    omega
  have h145 : (5 * qt) * (29 * qy ^ 2) < 75 * (2 * qt * qy ^ 2) := by
    have hq3 : 0 < qt * qy ^ 2 := Int.mul_pos hqt (by have := Int.mul_pos hqy hqy; grind)
    grind
  have heq : (3 * (qt + pt)) * (25 * (qy ^ 2 + py ^ 2)) = 75 * ((qt + pt) * (qy ^ 2 + py ^ 2)) := by grind
  omega

/-- **Base-6 (`2 · 3`) Exact Terminating Representation of Core Square-and-Triangle Constants:**
    Every constant whose denominator has only prime factors `2` and `3` terminates cleanly in
    base `6` (whereas every factor of `3` produces an infinite repeating expansion in base `10`). -/
theorem base6_terminating_square_triangle_constants :
    1 * 6 ^ 2 = 4 * 9 ∧
    3 * 6 ^ 3 = 8 * 81 ∧
    7 * 6 ^ 4 = 16 * 567 ∧
    1 * 6 ^ 5 = 32 * 243 ∧
    1 * 6 ^ 3 = 72 * 3 ∧
    49 * 6 ^ 4 = 144 * 441 ∧
    173 * 6 ^ 6 = 576 * 14013 ∧
    523 * 6 ^ 9 = 1536 * 3431403 ∧
    4717 * 6 ^ 9 = 13824 * 3438693 ∧
    9161 * 6 ^ 10 = 27648 * 20035107 ∧
    127 * 6 ^ 5 = 288 * 3429 := by
  decide

end E34TwoAxis

#print axioms E34TwoAxis.sum_distinct_pos_ge
#print axioms E34TwoAxis.perm_interval_concentration
#print axioms E34TwoAxis.perm_multi_interval_concentration
#print axioms E34TwoAxis.vValleyEO_isPerm
#print axioms E34TwoAxis.vValleyEO_central_eq
#print axioms E34TwoAxis.vValleyEO_parity_split
#print axioms E34TwoAxis.vValleyBal_isPerm
#print axioms E34TwoAxis.vValleyBal_central_eq
#print axioms E34TwoAxis.affine_gcd_invariance
#print axioms E34TwoAxis.affine_le_sameLen
#print axioms E34TwoAxis.affine_eq_sameLen_of_coprime_gt
#print axioms E34TwoAxis.constPairSum_affine_eq_sameLen
#print axioms E34TwoAxis.constPairSum_mod6_freeze
#print axioms E34TwoAxis.nonfreeze_mod6_implies_not_constPairSum
#print axioms E34TwoAxis.flatPairBand_affine_eq_sameLen
#print axioms E34TwoAxis.flatPairBand_mod6_freeze
#print axioms E34TwoAxis.mod3_doubling_involution
#print axioms E34TwoAxis.vValley_eo_strictly_below_blind_poly
#print axioms E34TwoAxis.flat_eo_poisson_strictly_below_blind
#print axioms E34TwoAxis.vValley_floor_strictly_above_flat_poisson
#print axioms E34TwoAxis.base6_terminating_square_triangle_constants

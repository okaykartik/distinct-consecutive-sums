/-
ForcedPair.lean — arrangements that cannot avoid a pair, for every size (assembled 2026-12-15).

Core Lean 4 only (no Mathlib).  Compile with:  lean ForcedPair.lean

`pre v j` is the sum of the first j values; a run is two positions a < b, its sum pre v b - pre v a.
A position is an E point if its prefix sum is even, an O point if odd.  Left runs join two E points,
right runs two O points, cross runs join the colours.  A pair is two different runs with one sum
(`SameSum`, written with additions so that nothing is truncated).

The file assembles three existing proofs and the lane lemmas:
  (1) pairs of one sum give dead runs         FlatForm.lean  `stretch`, `dead_run`, `left_dead`
  (2) a covered right run gives a cross pair  PairsLemma.lean `pairs`, `forced_of_cover`, `five_three_forced`
  (3) the lane spacing and the three-run      FlatForm.lean `right_point`, `equal_length_collision`,
                                              `left_right_apart`; ColourCap.lean `three_run_is_value`
  (4) the counting of P5 (`left_live_is_targets`) with the pigeonhole of OEUpper.lean
      (`length_le_of_nodup_subset`, `nodup_map_on`, `evensUpTo`)

Proved here:
  A. Any arrangement, any size, any place in it (no hypothesis on colours or values):
     * `block_prefix`, `dead_pairs`   h pairs of one sum from place p on: for 1 <= i < j <= h the run
                                      (p + 2i, p + 2j) and the different run (p, p + 2(j - i)) have one
                                      sum.  These are C(h, 2) repeated runs.
     * `dead_same_colour`             if the pair sum is even all the ends have one colour: the pairs
                                      are inside one family (the left one when p is an E point)
     * `lane_left_pair`               a block of at least two pairs has a pair
  B. The lane (left pairs of one sum C from the start, x(k) = v(2k)):
     * `right_point`                  pre v (2j + 1) = j C + x(j)
     * `lane_collision`               if the lane repeats a difference at lag d, the two right runs of
                                      d pairs there are a pair
     * `right_run_misses_block`       a right run of the block between two different lane values has a
                                      sum that no left run of the block has: whatever covers it is live
  C. The cover step with positions bounded (`link_forces`): a left run and a right run with one sum
     give two different cross runs with one sum, through the ends of the right run.
  D. The hole step (`hole_gives_pair`): a duplicate-free list of runs with even positive sums at most
     T, at least T/2 of them, that misses one even number in 2..T, has two different runs with one sum.
  E. `flat_five_three`: the 5:3 flat class.  2t odd values first, in t pairs of one sum, then u even
     values, with total at most u(2t + 1 + u) (for a permutation of 1..4t, u = 2t, this is an
     equality).  For EVERY 0 <= i < j < t, with no hypothesis on the cover:
       - the left run (2(i+1), 2(j+1)) and the run (0, 2(j - i)) are a pair (dead), AND
       - the right run (2i+1, 2j+1) is the end pair of two different cross runs with one sum
         (`CrossPair`), OR two different live left runs have one sum (`LivePair`).
     So C(t, 2) pairs unconditionally, and for each of the C(t, 2) right runs a cross pair of its
     own or a hole, and one hole already costs a live left pair.
     `live_count`: the live left runs number u(2t + 1 + u)/2.
  F. `three_run_pair` (odd problem, values 3, 5, ..., 2n + 1): three consecutive values with sum at
     most 2n + 1 are a pair with a single value.

  G. `c_odd_above_cap`: the window 127/288 <= c_odd <= 11/24 as 7/16 + x, 1/288 <= x <= 1/48
     (arithmetic in 1152ths).

Not proved here (stated, not assumed): in the hole branch of E the live pair is one pair for the
arrangement, not one for each right run; and nothing is proved for an arrangement whose odd values
are not first, or whose left pairs are not of one sum.  See the report of 2026-12-15.
-/

namespace ForcedPair

def pre (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pre v j + v j

theorem pre_lt_add (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (a d : Nat) :
    pre v a < pre v (a + d + 1) := by
  induction d with
  | zero =>
    have := hpos a
    show pre v a < pre v a + v a
    omega
  | succ d ih =>
    have := hpos (a + d + 1)
    show pre v a < pre v (a + d + 1) + v (a + d + 1)
    omega

theorem pre_lt (v : Nat → Nat) (hpos : ∀ t, 0 < v t) {a b : Nat} (h : a < b) : pre v a < pre v b := by
  have := pre_lt_add v hpos a (b - a - 1)
  have e : a + (b - a - 1) + 1 = b := by omega
  rw [e] at this; exact this

theorem pre_le (v : Nat → Nat) (hpos : ∀ t, 0 < v t) {a b : Nat} (h : a ≤ b) : pre v a ≤ pre v b := by
  rcases Nat.lt_or_ge a b with h1 | h1
  · exact Nat.le_of_lt (pre_lt v hpos h1)
  · have : a = b := by omega
    rw [this]; exact Nat.le_refl _

theorem lt_of_pre_lt (v : Nat → Nat) (hpos : ∀ t, 0 < v t) {a b : Nat} (h : pre v a < pre v b) : a < b := by
  rcases Nat.lt_or_ge a b with h1 | h1
  · exact h1
  · have := pre_le v hpos h1; omega

/-- Two different runs (a, b) and (c, d) with one sum. -/
def SameSum (v : Nat → Nat) (a b c d : Nat) : Prop :=
  a < b ∧ c < d ∧ (a ≠ c ∨ b ≠ d) ∧ pre v b + pre v c = pre v d + pre v a

/-! ### A. Pairs of one sum give dead runs, anywhere, at every size -/

/-- h pairs of one sum C from place p on: the prefix sums at the pair boundaries. -/
theorem block_prefix (v : Nat → Nat) (C p h : Nat) (hc : ∀ k, k < h → v (p + 2 * k) + v (p + 2 * k + 1) = C) :
    ∀ i, i ≤ h → pre v (p + 2 * i) = pre v p + i * C := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have e : p + 2 * (i + 1) = p + 2 * i + 1 + 1 := by omega
    rw [e]
    show pre v (p + 2 * i) + v (p + 2 * i) + v (p + 2 * i + 1) = pre v p + (i + 1) * C
    have h1 := ih (by omega)
    have h2 := hc i (by omega)
    have h3 : (i + 1) * C = i * C + C := Nat.succ_mul i C
    omega

/-- The dead runs: for 1 ≤ i < j ≤ h the run (p + 2i, p + 2j) has the sum of the different run
    (p, p + 2(j − i)).  So the C(h + 1, 2) runs between the boundaries of the block take h values, and
    C(h, 2) of them are repeats. -/
theorem dead_pairs (v : Nat → Nat) (C p h : Nat) (hc : ∀ k, k < h → v (p + 2 * k) + v (p + 2 * k + 1) = C)
    (i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ h) :
    SameSum v (p + 2 * i) (p + 2 * j) p (p + 2 * (j - i)) := by
  have e1 := block_prefix v C p h hc i (by omega)
  have e2 := block_prefix v C p h hc j hj
  have e3 := block_prefix v C p h hc (j - i) (by omega)
  have e4 : j * C = i * C + (j - i) * C := by
    rw [← Nat.add_mul]; congr 1; omega
  exact ⟨by omega, by omega, Or.inl (by omega), by omega⟩

/-- With an even pair sum every boundary of the block has the colour of its first place: the dead
    pairs are pairs inside one family. -/
theorem dead_same_colour (v : Nat → Nat) (C p h : Nat) (hc : ∀ k, k < h → v (p + 2 * k) + v (p + 2 * k + 1) = C)
    (hC : C % 2 = 0) (i : Nat) (hi : i ≤ h) : pre v (p + 2 * i) % 2 = pre v p % 2 := by
  have e1 := block_prefix v C p h hc i hi
  have e2 : (i * C) % 2 = 0 := by rw [Nat.mul_mod, hC]; simp
  omega

/-- A lane with pairs of one sum has a pair for every block of at least two pairs. -/
theorem lane_left_pair (v : Nat → Nat) (C p h : Nat) (hc : ∀ k, k < h → v (p + 2 * k) + v (p + 2 * k + 1) = C)
    (hh : 2 ≤ h) : SameSum v (p + 2 * 1) (p + 2 * 2) p (p + 2 * (2 - 1)) :=
  dead_pairs v C p h hc 1 2 (by omega) (by omega) hh

/-! ### B. The lane: the right points are the left lattice shifted by the lane -/

theorem block_prefix0 (v : Nat → Nat) (C t : Nat) (hC : ∀ k, k < t → v (2 * k) + v (2 * k + 1) = C) :
    ∀ i, i ≤ t → pre v (2 * i) = i * C := by
  intro i hi
  have h := block_prefix v C 0 t (by intro k hk; simp only [Nat.zero_add]; exact hC k hk) i hi
  simp only [Nat.zero_add] at h
  have e0 : pre v 0 = 0 := rfl
  omega

/-- The right point of pair j sits at j·C + x(j), x(j) = v(2j). -/
theorem right_point (v : Nat → Nat) (C t : Nat) (hC : ∀ k, k < t → v (2 * k) + v (2 * k + 1) = C)
    (j : Nat) (hj : j ≤ t) : pre v (2 * j + 1) = j * C + v (2 * j) := by
  have h := block_prefix0 v C t hC j hj
  show pre v (2 * j) + v (2 * j) = j * C + v (2 * j)
  omega

/-- If the lane repeats a difference at lag d, x(i + d) − x(i) = x(i' + d) − x(i'), the two right runs
    of d pairs from pairs i and i' are a pair. -/
theorem lane_collision (v : Nat → Nat) (C t : Nat) (hC : ∀ k, k < t → v (2 * k) + v (2 * k + 1) = C)
    (i i' d : Nat) (hd : 1 ≤ d) (hne : i ≠ i') (h1 : i + d ≤ t) (h2 : i' + d ≤ t)
    (hx : v (2 * (i + d)) + v (2 * i') = v (2 * (i' + d)) + v (2 * i)) :
    SameSum v (2 * i + 1) (2 * (i + d) + 1) (2 * i' + 1) (2 * (i' + d) + 1) := by
  have a1 := right_point v C t hC i (by omega)
  have a2 := right_point v C t hC (i + d) h1
  have a3 := right_point v C t hC i' (by omega)
  have a4 := right_point v C t hC (i' + d) h2
  have b1 : (i + d) * C = i * C + d * C := Nat.add_mul i d C
  have b2 : (i' + d) * C = i' * C + d * C := Nat.add_mul i' d C
  exact ⟨by omega, by omega, Or.inl (by omega), by omega⟩

/-- A left run (e·C) and a right run (d·C + b − a) never have one sum when the lane values a, b differ
    and are below C  (`FlatForm.left_right_apart`). -/
theorem left_right_apart (C d e a b : Nat) (ha : a < C) (hb : b < C) (hab : a ≠ b) : d * C + a ≠ e * C + b := by
  intro heq
  rcases Nat.lt_trichotomy d e with hlt | hEq | hgt
  · obtain ⟨k, rfl⟩ : ∃ k, e = d + 1 + k := ⟨e - d - 1, by omega⟩
    have h : (d + 1 + k) * C = d * C + C + k * C := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · subst hEq; omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = e + 1 + k := ⟨d - e - 1, by omega⟩
    have h : (e + 1 + k) * C = e * C + C + k * C := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- The right run (2i + 1, 2j + 1) of the block, between two different lane values, has a sum that is
    not a multiple of C: no left run inside the block has it.  A left run that covers it is live. -/
theorem right_run_misses_block (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (C t : Nat)
    (hC : ∀ k, k < t → v (2 * k) + v (2 * k + 1) = C)
    (i j : Nat) (hij : i < j) (hj : j < t) (hx : v (2 * i) ≠ v (2 * j)) (e : Nat) :
    pre v (2 * j + 1) - pre v (2 * i + 1) ≠ e * C := by
  have a1 := right_point v C t hC i (by omega)
  have a2 := right_point v C t hC j (by omega)
  have c1 := hC i (by omega)
  have c2 := hC j (by omega)
  have p1 := hpos (2 * i + 1)
  have p2 := hpos (2 * j + 1)
  have lt := pre_lt v hpos (show 2 * i + 1 < 2 * j + 1 by omega)
  have b : j * C = i * C + (j - i) * C := by
    rw [← Nat.add_mul]; congr 1; omega
  have ap := left_right_apart C e (j - i) (v (2 * i)) (v (2 * j)) (by omega) (by omega) hx
  intro heq
  apply ap
  omega

/-! ### C. The cover step: a link gives a cross pair through the ends of the right run -/

/-- The right run (l, j) is the end pair of two different cross runs with one (odd) sum, all positions
    at most N. -/
def CrossPair (v : Nat → Nat) (N l j : Nat) : Prop :=
  ∃ k i, k ≤ N ∧ i ≤ N ∧
    ((k < l ∧ i < j ∧ pre v l - pre v k = pre v j - pre v i ∧ (pre v l - pre v k) % 2 = 1) ∨
     (l < k ∧ j < i ∧ pre v k - pre v l = pre v i - pre v j ∧ (pre v k - pre v l) % 2 = 1))

/-- The pairs lemma (`PairsLemma.pairs`) with the positions bounded. -/
theorem link_forces (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (N k i l j : Nat)
    (hki : k < i) (hiN : i ≤ N) (hlj : l < j)
    (hk : pre v k % 2 = 0) (hi : pre v i % 2 = 0) (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1)
    (heq : pre v i - pre v k = pre v j - pre v l) : CrossPair v N l j := by
  have h1 := pre_lt v hpos hki
  have h2 := pre_lt v hpos hlj
  refine ⟨k, i, by omega, hiN, ?_⟩
  rcases Nat.lt_or_ge k l with hkl | hkl
  · left
    have h3 := pre_lt v hpos hkl
    have h4 : pre v i < pre v j := by omega
    exact ⟨hkl, lt_of_pre_lt v hpos h4, by omega, by omega⟩
  · right
    have hne : l ≠ k := by
      intro e; rw [e] at hl; omega
    have hlk : l < k := by omega
    have h3 := pre_lt v hpos hlk
    have h4 : pre v j < pre v i := by omega
    exact ⟨hlk, lt_of_pre_lt v hpos h4, by omega, by omega⟩

/-! ### D. The hole step: as many runs as targets, one target missed, so two runs share a sum -/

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

theorem nodup_map_on {α : Type} (f : α → Nat) : (l : List α) → l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: as, hnd, hinj => by
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on f as hnd' (fun x hx y hy e =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) e)⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, e⟩ := hm
    have := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self e
    exact hna (this ▸ hb)

def evensUpTo (T : Nat) : List Nat := (List.range (T / 2)).map fun j => 2 * j + 2

theorem mem_evensUpTo (T x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ T) (he : x % 2 = 0) : x ∈ evensUpTo T := by
  simp only [evensUpTo, List.mem_map, List.mem_range]
  exact ⟨x / 2 - 1, by omega, by omega⟩

/-- A duplicate-free list L of objects with even positive sums at most T, at least T/2 of them, that
    misses the even number s ≤ T: two different objects of L have one sum. -/
theorem hole_gives_pair {α : Type} (f : α → Nat) (L : List α) (T s : Nat) (hnd : L.Nodup)
    (hf : ∀ r ∈ L, 0 < f r ∧ f r ≤ T ∧ f r % 2 = 0) (hlen : T ≤ 2 * L.length)
    (hs : 0 < s) (hsT : s ≤ T) (hs2 : s % 2 = 0) (hole : ∀ r ∈ L, f r ≠ s) :
    ∃ r1, r1 ∈ L ∧ ∃ r2, r2 ∈ L ∧ r1 ≠ r2 ∧ f r1 = f r2 := by
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := fun a ha b hb e =>
    Classical.byContradiction (fun hne => hno ⟨a, ha, b, hb, hne, e⟩)
  have hnd' := nodup_map_on f L hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ (evensUpTo T).erase s := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have h := hf r hr
    exact mem_erase_of_ne (mem_evensUpTo T (f r) (by omega) h.2.1 h.2.2) (hole r hr)
  have hle := length_le_of_nodup_subset hnd' hsub
  have her := length_erase_lt (mem_evensUpTo T s (by omega) hsT hs2)
  have hev : (evensUpTo T).length = T / 2 := by simp [evensUpTo]
  rw [List.length_map] at hle
  omega

/-! ### E. The 5:3 flat class: 2t odd values first in t pairs of one sum, then u even values -/

/-- The live left runs with right end 2t + b + 1: from the t + 1 boundaries of the odd block and from
    the b earlier places of the even part. -/
def liveAt (t b : Nat) : List (Nat × Nat) :=
  (List.range (t + 1)).map (fun a => (2 * a, 2 * t + b + 1)) ++
  (List.range b).map (fun c => (2 * t + 1 + c, 2 * t + b + 1))

/-- The live left runs with right end among the first B places of the even part. -/
def live (t : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | b+1 => live t b ++ liveAt t b

theorem mem_liveAt (t b : Nat) (r : Nat × Nat) (h : r ∈ liveAt t b) :
    r.2 = 2 * t + b + 1 ∧ ((∃ a, a ≤ t ∧ r.1 = 2 * a) ∨ (∃ c, c < b ∧ r.1 = 2 * t + 1 + c)) := by
  simp only [liveAt, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨rfl, Or.inl ⟨a, by omega, rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨c, hc, rfl⟩⟩

theorem mem_live (t : Nat) : ∀ (B : Nat) (r : Nat × Nat), r ∈ live t B →
    ∃ b, b < B ∧ r.2 = 2 * t + b + 1 ∧ ((∃ a, a ≤ t ∧ r.1 = 2 * a) ∨ (∃ c, c < b ∧ r.1 = 2 * t + 1 + c))
  | 0, r, h => by simp [live] at h
  | B+1, r, h => by
    simp only [live, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b, hb, h2⟩ := mem_live t B r h
      exact ⟨b, by omega, h2⟩
    · exact ⟨B, by omega, mem_liveAt t B r h⟩

theorem nodup_map_range (g : Nat → Nat × Nat) (hg : ∀ a b, g a = g b → a = b) (n : Nat) :
    ((List.range n).map g).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} (h : a < b) e => by have := hg a b e; omega) List.pairwise_lt_range

theorem nodup_liveAt (t b : Nat) : (liveAt t b).Nodup := by
  unfold liveAt
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_map_range _ (fun a b e => by have := congrArg Prod.fst e; simp at this; omega) _
  · exact nodup_map_range _ (fun a b e => by have := congrArg Prod.fst e; simp at this; omega) _
  · intro x hx y hy e
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := hy
    have := congrArg Prod.fst e
    simp at this
    omega

theorem nodup_live (t : Nat) : ∀ B, (live t B).Nodup
  | 0 => by simp [live]
  | B+1 => by
    show (live t B ++ liveAt t B).Nodup
    rw [List.nodup_append]
    refine ⟨nodup_live t B, nodup_liveAt t B, ?_⟩
    intro x hx y hy e
    obtain ⟨b, hb, h2, _⟩ := mem_live t B x hx
    have h3 := (mem_liveAt t B y hy).1
    rw [e] at h2
    omega

theorem length_liveAt (t b : Nat) : (liveAt t b).length = t + 1 + b := by
  simp [liveAt]

/-- The live left runs number u(2t + 1 + u)/2: for u = 2t that is t(4t + 1), the even targets of
    1..4t (`FlatForm.left_live_is_targets`). -/
theorem live_count (t : Nat) : ∀ B, 2 * (live t B).length = B * (2 * t + 1 + B)
  | 0 => by simp [live]
  | B+1 => by
    have ih := live_count t B
    show 2 * (live t B ++ liveAt t B).length = (B + 1) * (2 * t + 1 + (B + 1))
    rw [List.length_append, length_liveAt]
    have e : (B + 1) * (2 * t + 1 + (B + 1)) = B * (2 * t + 1 + B) + B + (2 * t + 1 + (B + 1)) := by
      rw [Nat.succ_mul, ← Nat.add_assoc (2 * t + 1) B 1, Nat.mul_succ]
    omega

/-- The colours of the class: in the odd block the prefix sum has the parity of the place
    (`PairsLemma.odd_block_parity`); in the even part every prefix sum is even. -/
theorem odd_block_parity (v : Nat → Nat) (m : Nat) (hodd : ∀ p, p < m → v p % 2 = 1) :
    ∀ j, j ≤ m → pre v j % 2 = j % 2 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have := ih (by omega)
    have := hodd j (by omega)
    simp only [pre]; omega

theorem even_part_parity (v : Nat → Nat) (t u : Nat) (hodd : ∀ p, p < 2 * t → v p % 2 = 1)
    (hev : ∀ p, 2 * t ≤ p → p < 2 * t + u → v p % 2 = 0) :
    ∀ d, d ≤ u → pre v (2 * t + d) % 2 = 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    have := odd_block_parity v (2 * t) hodd (2 * t) (Nat.le_refl _)
    simp only [Nat.add_zero]; omega
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := hev (2 * t + d) (by omega) (by omega)
    show (pre v (2 * t + d) + v (2 * t + d)) % 2 = 0
    omega

/-- A live run is a left run that ends in the even part. -/
theorem live_facts (v : Nat → Nat) (t u : Nat) (hodd : ∀ p, p < 2 * t → v p % 2 = 1)
    (hev : ∀ p, 2 * t ≤ p → p < 2 * t + u → v p % 2 = 0) (r : Nat × Nat) (hr : r ∈ live t u) :
    r.1 < r.2 ∧ 2 * t < r.2 ∧ r.2 ≤ 2 * t + u ∧ pre v r.1 % 2 = 0 ∧ pre v r.2 % 2 = 0 := by
  obtain ⟨b, hb, h2, h1⟩ := mem_live t u r hr
  have e2 := even_part_parity v t u hodd hev (b + 1) (by omega)
  have e2' : pre v r.2 % 2 = 0 := by
    rw [h2]
    have : 2 * t + b + 1 = 2 * t + (b + 1) := by omega
    rw [this]; exact e2
  rcases h1 with ⟨a, ha, h1⟩ | ⟨c, hc, h1⟩
  · have e1 := odd_block_parity v (2 * t) hodd (2 * a) (by omega)
    rw [h1]
    exact ⟨by omega, by omega, by omega, by omega, e2'⟩
  · have e1 := even_part_parity v t u hodd hev (1 + c) (by omega)
    have : 2 * t + 1 + c = 2 * t + (1 + c) := by omega
    rw [h1, this]
    exact ⟨by omega, by omega, by omega, e1, e2'⟩

/-- Two different live left runs with one sum: both join E points, both end in the even part. -/
def LivePair (v : Nat → Nat) (t u : Nat) : Prop :=
  ∃ a b c d, a < b ∧ c < d ∧ (a ≠ c ∨ b ≠ d) ∧ 2 * t < b ∧ 2 * t < d ∧ b ≤ 2 * t + u ∧ d ≤ 2 * t + u ∧
    pre v a % 2 = 0 ∧ pre v b % 2 = 0 ∧ pre v c % 2 = 0 ∧ pre v d % 2 = 0 ∧
    pre v b - pre v a = pre v d - pre v c

/-- **The flat 5:3 class has pairs at every size, covered or not.**  2t odd values first, in t pairs of
    one sum C, then u even values, total at most u(2t + 1 + u).  For every 0 ≤ i < j < t:
    the left run (2(i+1), 2(j+1)) repeats the run (0, 2(j − i)); and the right run (2i+1, 2j+1) is the
    end pair of two different cross runs with one sum, or else two different live left runs have one
    sum. -/
theorem flat_five_three (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (t u C : Nat)
    (hodd : ∀ p, p < 2 * t → v p % 2 = 1)
    (hev : ∀ p, 2 * t ≤ p → p < 2 * t + u → v p % 2 = 0)
    (hC : ∀ k, k < t → v (2 * k) + v (2 * k + 1) = C)
    (hT : pre v (2 * t + u) ≤ u * (2 * t + 1 + u))
    (i j : Nat) (hij : i < j) (hj : j < t) :
    SameSum v (2 * (i + 1)) (2 * (j + 1)) 0 (2 * (j - i)) ∧
    (CrossPair v (2 * t + u) (2 * i + 1) (2 * j + 1) ∨ LivePair v t u) := by
  constructor
  · have e1 := block_prefix0 v C t hC (i + 1) (by omega)
    have e2 := block_prefix0 v C t hC (j + 1) (by omega)
    have e3 := block_prefix0 v C t hC (j - i) (by omega)
    have e4 : (j + 1) * C = (i + 1) * C + (j - i) * C := by
      rw [← Nat.add_mul]; congr 1; omega
    have e0 : pre v 0 = 0 := rfl
    exact ⟨by omega, by omega, Or.inl (by omega), by omega⟩
  · have hl := odd_block_parity v (2 * t) hodd (2 * i + 1) (by omega)
    have hr := odd_block_parity v (2 * t) hodd (2 * j + 1) (by omega)
    have hlt := pre_lt v hpos (show 2 * i + 1 < 2 * j + 1 by omega)
    have htop := pre_le v hpos (show 2 * j + 1 ≤ 2 * t + u by omega)
    apply Classical.byCases (p := ∃ r, r ∈ live t u ∧ pre v r.2 - pre v r.1 = pre v (2 * j + 1) - pre v (2 * i + 1))
    · rintro ⟨r, hr', hs⟩
      obtain ⟨f1, _, f3, f4, f5⟩ := live_facts v t u hodd hev r hr'
      exact Or.inl (link_forces v hpos (2 * t + u) r.1 r.2 (2 * i + 1) (2 * j + 1) f1 f3 (by omega)
        f4 f5 (by omega) (by omega) hs)
    · intro hno
      right
      have hlen : pre v (2 * t + u) ≤ 2 * (live t u).length := by
        rw [live_count]; exact hT
      obtain ⟨r1, m1, r2, m2, hne, hs⟩ := hole_gives_pair (fun r : Nat × Nat => pre v r.2 - pre v r.1)
        (live t u) (pre v (2 * t + u)) (pre v (2 * j + 1) - pre v (2 * i + 1)) (nodup_live t u)
        (by
          intro r hr'
          obtain ⟨f1, _, f3, f4, f5⟩ := live_facts v t u hodd hev r hr'
          have g1 := pre_lt v hpos f1
          have g2 := pre_le v hpos f3
          exact ⟨by omega, by omega, by omega⟩)
        hlen (by omega) (by omega) (by omega)
        (fun r hr' e => hno ⟨r, hr', e⟩)
      obtain ⟨f1, f2, f3, f4, f5⟩ := live_facts v t u hodd hev r1 m1
      obtain ⟨g1, g2, g3, g4, g5⟩ := live_facts v t u hodd hev r2 m2
      refine ⟨r1.1, r1.2, r2.1, r2.2, f1, g1, ?_, f2, g2, f3, g3, f4, f5, g4, g5, hs⟩
      apply Classical.byContradiction
      intro hc
      apply hne
      have h1 : r1.1 = r2.1 := Classical.byContradiction (fun h => hc (Or.inl h))
      have h2 : r1.2 = r2.2 := Classical.byContradiction (fun h => hc (Or.inr h))
      exact Prod.ext h1 h2

/-- The size the class is made for: a permutation of 1..4t has total 2t(4t + 1), which is the bound
    u(2t + 1 + u) at u = 2t exactly. -/
theorem total_is_bound (t : Nat) : 2 * (2 * t * (2 * t + 1 + 2 * t)) = 4 * t * (4 * t + 1) := by
  have : 2 * t + 1 + 2 * t = 4 * t + 1 := by omega
  rw [this, ← Nat.mul_assoc]
  have : 2 * (2 * t) = 4 * t := by omega
  rw [this]

/-! ### F. The odd problem: three small values in a row are a pair with a single value -/

/-- Values 3, 5, …, 2n + 1 at the places 0, …, n − 1 (every one of them occurs).  If three consecutive
    values sum to at most 2n + 1, their run and a run of one value are a pair
    (`ColourCap.three_run_is_value`). -/
theorem three_run_pair (v : Nat → Nat) (n a : Nat)
    (hsurj : ∀ k, 1 ≤ k → k ≤ n → ∃ p, p < n ∧ v p = 2 * k + 1)
    (h0 : v a % 2 = 1) (h1 : v (a + 1) % 2 = 1) (h2 : v (a + 2) % 2 = 1) (h3 : 3 ≤ v a)
    (hs : v a + v (a + 1) + v (a + 2) ≤ 2 * n + 1) :
    ∃ p, p < n ∧ SameSum v a (a + 3) p (p + 1) := by
  obtain ⟨p, hp, hv⟩ := hsurj ((v a + v (a + 1) + v (a + 2) - 1) / 2) (by omega) (by omega)
  refine ⟨p, hp, by omega, by omega, by omega, ?_⟩
  show pre v a + v a + v (a + 1) + v (a + 2) + pre v p = pre v p + v p + pre v a
  omega

/-! ### G. The window of c_odd above the flat cap, in 1152ths (WORKING_THEORY.md §4d) -/

/-- 7/16 = 504, 127/288 = 508, 11/24 = 528, 1/2 = 576 (in 1152ths).  So c_odd = 7/16 + x with
    1/288 ≤ x ≤ 1/48: 508 − 504 = 4 = 1/288 and 528 − 504 = 24 = 1/48.  The upper end is 1/2 − 1/24,
    1/24 = 48 = (4/3)·(1/32) with 1/32 = 36: the level recursion L = σ + 1/32 + L/4 with the pair
    forced at every level (`ColourCap.pair_alone_bound`); 7/16 is the flat cap (`FlatForm.two_block_cap`).
    Arithmetic only: that the pair is forced at every level of an odd arrangement is not proved here. -/
theorem c_odd_above_cap :
    7 * 1152 = 504 * 16 ∧ 127 * 1152 = 508 * 288 ∧ 11 * 1152 = 528 * 24 ∧ 2 * 576 = 1152 ∧
    508 - 504 = 4 ∧ 4 * 288 = 1152 ∧ 528 - 504 = 24 ∧ 24 * 48 = 1152 ∧
    576 - 48 = 528 ∧ 48 * 24 = 1152 ∧ 36 * 32 = 1152 ∧ 3 * 48 = 4 * 36 := by decide

end ForcedPair

#print axioms ForcedPair.dead_pairs
#print axioms ForcedPair.lane_collision
#print axioms ForcedPair.right_run_misses_block
#print axioms ForcedPair.hole_gives_pair
#print axioms ForcedPair.flat_five_three
#print axioms ForcedPair.three_run_pair
#print axioms ForcedPair.c_odd_above_cap

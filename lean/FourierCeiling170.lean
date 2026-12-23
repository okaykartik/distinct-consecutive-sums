import StableLeech
import ColourBound

/-!
# The Fourier ceiling of Erdős #170, and where rulers pay for being 0/1

`fourier_ceiling_170` note (2026-12-17). Core Lean 4, Init-only (imports `StableLeech` for the ruler definitions
and the Bochner machinery over `Q[i]`, and `ColourBound` for the colour bound). No `sorry`, no `native_decide`.

* `tiling_forces_ap`: if every integer of `[lo, hi]` lies in exactly one window `[b, b + w]`, `b ∈ B`, then every
  `b ∈ B` is `≡ lo (mod w + 1)`: an exact cover against a cluster of width `w + 1` is one colour mod `w + 1`.
* `class_zero_waste`: for every ruler `A ⊂ {0, …, N}` and modulus `q`, the distinct positive differences plus the
  pairs whose difference is divisible by `q` are at most all pairs plus `N / q`: every pair in difference class 0
  beyond the `N / q` targets there repeats a difference.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34FC

open E34SL E34FK

/-! ## Section 1: list and sum helpers -/

theorem two_le_length_of_ne {L : List Nat} {x y : Nat} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    2 ≤ L.length := by
  match L, hx, hy with
  | [], hx, _ => simp at hx
  | [a], hx, hy =>
    simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | _ :: _ :: _, _, _ => simp

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le (l : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    omega

theorem countP_eq_sum_ite (l : List Nat) (p : Nat → Bool) :
    l.countP p = (l.map fun i => if p i then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-- In `{1, …, N}` the multiples of `q` number exactly `N / q`. -/
theorem zero_targets (N q : Nat) :
    (List.range N).countP (fun i => (i + 1) % q == 0) = N / q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    by_cases hd : q ∣ N + 1
    · rw [Nat.succ_div_of_dvd hd]
      have : (N + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
      simp [this]
    · rw [Nat.succ_div_of_not_dvd hd]
      have : (N + 1) % q ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [this]

/-! ## Section 2: an exact cover against an interval is an arithmetic progression -/

/-- How many windows `[b, b + w]`, `b ∈ B`, contain `x`. -/
def coverCount (B : List Nat) (w x : Nat) : Nat :=
  (B.filter fun b => decide (b ≤ x ∧ x ≤ b + w)).length

/-- **Tiling lemma.** If `B + {0, …, w}` covers every integer of `[lo, hi]` exactly once (and every window lies in
    `[lo, hi]`), then every element of `B` is `≡ lo (mod w + 1)`. So `B` is one colour modulo `w + 1`. -/
theorem tiling_forces_ap (B : List Nat) (lo hi w : Nat)
    (hin : ∀ b ∈ B, lo ≤ b ∧ b + w ≤ hi)
    (hcov : ∀ x, lo ≤ x → x ≤ hi → coverCount B w x = 1) :
    ∀ b ∈ B, (b - lo) % (w + 1) = 0 := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro hb
    obtain ⟨hlo, hhi⟩ := hin b hb
    by_cases hbl : b = lo
    · subst hbl; simp
    · have hc := hcov (b - 1) (by omega) (by omega)
      have hpos : 0 < (B.filter fun c => decide (c ≤ b - 1 ∧ b - 1 ≤ c + w)).length := by
        unfold coverCount at hc; omega
      obtain ⟨b', hb'mem⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter] at hb'mem
      obtain ⟨hb'B, hb'c⟩ := hb'mem
      simp only [decide_eq_true_eq] at hb'c
      have hgap : b' + w < b := by
        apply Nat.lt_of_not_le
        intro hcon
        have hcb := hcov b hlo (by omega)
        have hm1 : b ∈ B.filter (fun c => decide (c ≤ b ∧ b ≤ c + w)) := by
          rw [List.mem_filter]; exact ⟨hb, by simp⟩
        have hm2 : b' ∈ B.filter (fun c => decide (c ≤ b ∧ b ≤ c + w)) := by
          rw [List.mem_filter]; exact ⟨hb'B, by simp; omega⟩
        have h2 := two_le_length_of_ne hm1 hm2 (by omega)
        unfold coverCount at hcb; omega
      have hrec := ih b' (by omega) hb'B
      have hlo' := (hin b' hb'B).1
      have e : b - lo = (b' - lo) + (w + 1) := by omega
      rw [e, Nat.add_mod_right]; exact hrec

/-! ## Section 3: pair counts, and the waste forced in difference class 0 -/

/-- Ordered pairs `(a, b)` of elements of `L` with `P a b`. -/
def pairCount (P : Nat → Nat → Bool) (L : List Nat) : Nat :=
  (L.flatMap fun a => L.filter fun b => P a b).length

/-- All pairs `b < a`. -/
def totalPairs (A : List Nat) : Nat := pairCount (fun a b => decide (b < a)) A

/-- Pairs `b < a` whose difference is divisible by `q` (difference class 0 mod `q`). -/
def pairsDiv (A : List Nat) (q : Nat) : Nat :=
  pairCount (fun a b => decide (b < a) && (a - b) % q == 0) A

/-- Pairs `b < a` whose difference is not divisible by `q`. -/
def pairsNotDiv (A : List Nat) (q : Nat) : Nat :=
  pairCount (fun a b => decide (b < a) && (a - b) % q != 0) A

theorem pairCount_eq_sum (P : Nat → Nat → Bool) (L : List Nat) :
    pairCount P L = (L.map fun a => (L.filter fun b => P a b).length).sum := by
  unfold pairCount; rw [List.length_flatMap]

theorem filter_split_length (l : List Nat) (p r : Nat → Bool) :
    (l.filter p).length = (l.filter fun b => p b && r b).length + (l.filter fun b => p b && !r b).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hr : r x <;> simp [hp, hr, ih] <;> omega

theorem totalPairs_split (A : List Nat) (q : Nat) :
    totalPairs A = pairsDiv A q + pairsNotDiv A q := by
  unfold totalPairs pairsDiv pairsNotDiv
  rw [pairCount_eq_sum, pairCount_eq_sum, pairCount_eq_sum, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro a _
  have h := filter_split_length A (fun b => decide (b < a)) (fun b => (a - b) % q == 0)
  have e : ∀ b, (!((a - b) % q == 0)) = ((a - b) % q != 0) := by intro b; simp [bne]
  simp only [e] at h
  exact h

/-- For one point `a ≤ N`: summing over the lags `d ∈ {1, …, N}` with `R d`, the points `b < a` of `Bs` at
    distance exactly `d` give the points `b < a` of `Bs` whose distance satisfies `R`. -/
theorem sum_lags_one (N a : Nat) (ha : a ≤ N) (R : Nat → Bool) (Bs : List Nat) :
    ((List.range N).map fun i =>
      if R (i + 1) then (Bs.filter fun b => decide (b < a) && a - b == i + 1).length else 0).sum =
    (Bs.filter fun b => decide (b < a) && R (a - b)).length := by
  induction Bs with
  | nil =>
    have h0 : ((List.range N).map fun i =>
        if R (i + 1) then ([].filter fun b => decide (b < a) && a - b == i + 1).length else 0) =
        (List.range N).map fun _ => 0 := by
      apply List.map_congr_left; intro i _; split <;> simp
    rw [h0]
    apply sum_eq_zero_of_forall
    intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  | cons b bs ih =>
    have hstep : ∀ i, (if R (i + 1) then ((b :: bs).filter fun c => decide (c < a) && a - c == i + 1).length
        else 0) =
        (if decide (b < a) && R (i + 1) && (a - b == i + 1) then 1 else 0) +
        (if R (i + 1) then (bs.filter fun c => decide (c < a) && a - c == i + 1).length else 0) := by
      intro i
      simp only [List.filter_cons]
      by_cases hR : R (i + 1) = true <;> by_cases hba : b < a <;> by_cases he : a - b = i + 1 <;>
        simp [hR, hba, he] <;> omega
    have hmap : ((List.range N).map fun i =>
        if R (i + 1) then ((b :: bs).filter fun c => decide (c < a) && a - c == i + 1).length else 0) =
        (List.range N).map (fun i =>
          (if decide (b < a) && R (i + 1) && (a - b == i + 1) then 1 else 0) +
          (if R (i + 1) then (bs.filter fun c => decide (c < a) && a - c == i + 1).length else 0)) := by
      apply List.map_congr_left; intro i _; exact hstep i
    rw [hmap, sum_map_add, ih]
    simp only [List.filter_cons]
    by_cases hba : b < a
    · have hk1 : 1 ≤ a - b := by omega
      have hk2 : a - b ≤ N := by omega
      have hind : ((List.range N).map fun i =>
          if decide (b < a) && R (i + 1) && (a - b == i + 1) then 1 else 0).sum =
          (if R (a - b) then 1 else 0) := by
        have hmap2 : ((List.range N).map fun i =>
            if decide (b < a) && R (i + 1) && (a - b == i + 1) then 1 else 0) =
            (List.range N).map (fun i => (if R (a - b) then 1 else 0) * (if i + 1 = a - b then 1 else 0)) := by
          apply List.map_congr_left; intro i _
          by_cases he : i + 1 = a - b
          · have he' : a - b = i + 1 := he.symm
            simp [hba, he']
          · have he' : ¬ a - b = i + 1 := fun h => he h.symm
            simp [he, he']
        rw [hmap2]
        have hfac : ∀ (l : List Nat) (c : Nat) (f : Nat → Nat),
            (l.map fun i => c * f i).sum = c * (l.map f).sum := by
          intro l c f; induction l with
          | nil => simp
          | cons x xs ihl => simp only [List.map_cons, List.sum_cons, ihl, Nat.mul_add]
        rw [hfac, sum_indicator_range N (a - b) hk1 hk2, Nat.mul_one]
      rw [hind]
      by_cases hR : R (a - b) = true <;> simp [hba, hR]; omega
    · have hzero : ((List.range N).map fun i =>
          if decide (b < a) && R (i + 1) && (a - b == i + 1) then 1 else 0).sum = 0 := by
        apply sum_eq_zero_of_forall
        intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; simp [hba]
      rw [hzero]; simp [hba]

/-- Summing `diffMult` over the lags with property `R` counts the pairs whose difference has property `R`. -/
theorem sum_lags (A : List Nat) (N : Nat) (hb : ∀ a ∈ A, a ≤ N) (R : Nat → Bool) :
    ((List.range N).map fun i => if R (i + 1) then diffMult A (i + 1) else 0).sum =
    pairCount (fun a b => decide (b < a) && R (a - b)) A := by
  rw [pairCount_eq_sum]
  -- diffMult A d = Σ_{a ∈ A} #{b ∈ A : b < a, a - b = d}; swap the two sums
  have hdm : ∀ d, diffMult A d = (A.map fun a => (A.filter fun b => decide (b < a) && a - b == d).length).sum := by
    intro d; unfold diffMult; rw [List.length_flatMap]
  have hswap : ∀ (outer : List Nat) (L : List Nat), (∀ a ∈ L, a ≤ N) →
      ((List.range N).map fun i =>
        if R (i + 1) then (L.map fun a => (outer.filter fun b => decide (b < a) && a - b == i + 1).length).sum
        else 0).sum =
      (L.map fun a => (outer.filter fun b => decide (b < a) && R (a - b)).length).sum := by
    intro outer L hL
    induction L with
    | nil =>
      apply sum_eq_zero_of_forall
      intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; split <;> simp
    | cons a as ih =>
      have hmap : ((List.range N).map fun i =>
          if R (i + 1) then ((a :: as).map fun c => (outer.filter fun b => decide (b < c) && c - b == i + 1).length).sum
          else 0) =
          (List.range N).map (fun i =>
            (if R (i + 1) then (outer.filter fun b => decide (b < a) && a - b == i + 1).length else 0) +
            (if R (i + 1) then (as.map fun c => (outer.filter fun b => decide (b < c) && c - b == i + 1).length).sum
             else 0)) := by
        apply List.map_congr_left; intro i _
        simp only [List.map_cons, List.sum_cons]; split <;> simp
      rw [hmap, sum_map_add, sum_lags_one N a (hL a List.mem_cons_self) R outer,
        ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
      simp
  have hmap : ((List.range N).map fun i => if R (i + 1) then diffMult A (i + 1) else 0) =
      (List.range N).map (fun i =>
        if R (i + 1) then (A.map fun a => (A.filter fun b => decide (b < a) && a - b == i + 1).length).sum
        else 0) := by
    apply List.map_congr_left; intro i _; rw [hdm]
  rw [hmap, hswap A A hb]

/-- **Forced waste in difference class 0.** For every ruler `A ⊂ {0, …, N}` and every `q`:
    `posDiffCount A N + pairsDiv A q ≤ totalPairs A + N / q`. The pairs in class 0 can reach at most the `N / q`
    targets there; all the others repeat a difference. -/
theorem class_zero_waste (A : List Nat) (N q : Nat) (hb : ∀ a ∈ A, a ≤ N) :
    posDiffCount A N + pairsDiv A q ≤ totalPairs A + N / q := by
  have hpos : posDiffCount A N =
      ((List.range N).map fun i => if decide (0 < diffMult A (i + 1)) then 1 else 0).sum := by
    unfold posDiffCount; exact countP_eq_sum_ite _ _
  have hpt : ∀ i ∈ List.range N, (if decide (0 < diffMult A (i + 1)) then 1 else 0) ≤
      (if (i + 1) % q == 0 then 1 else 0) +
      (if ((i + 1) % q != 0) then diffMult A (i + 1) else 0) := by
    intro i _
    by_cases h0 : (i + 1) % q = 0 <;> by_cases hm : 0 < diffMult A (i + 1) <;> simp [h0, hm, bne] <;> omega
  have hle := sum_map_le (List.range N) _ _ hpt
  have hz : ((List.range N).map fun i => if ((i + 1) % q == 0) = true then 1 else 0).sum = N / q := by
    rw [← countP_eq_sum_ite, zero_targets]
  rw [sum_map_add, hz, sum_lags A N hb (fun d => d % q != 0)] at hle
  have hsplit := totalPairs_split A q
  unfold pairsNotDiv at hsplit
  rw [hpos]
  omega

/-! ## Section 4: rulers from their gaps; the colour bound; progressions are one colour -/

/-- The marks of a ruler with gap list `gs`, starting at `p`: the prefix sums. -/
def marksFrom : Nat → List Nat → List Nat
  | p, [] => [p]
  | p, g :: t => p :: marksFrom (p + g) t

theorem marksFrom_length (p : Nat) (gs : List Nat) : (marksFrom p gs).length = gs.length + 1 := by
  induction gs generalizing p with
  | nil => rfl
  | cons g t ih => simp [marksFrom, ih]

theorem marksFrom_ge (p : Nat) (gs : List Nat) : ∀ m ∈ marksFrom p gs, p ≤ m := by
  induction gs generalizing p with
  | nil => intro m hm; simp [marksFrom] at hm; omega
  | cons g t ih =>
    intro m hm
    simp only [marksFrom, List.mem_cons] at hm
    rcases hm with h | h
    · omega
    · have := ih (p + g) m h; omega

theorem marksFrom_le (p : Nat) (gs : List Nat) : ∀ m ∈ marksFrom p gs, m ≤ p + gs.sum := by
  induction gs generalizing p with
  | nil => intro m hm; simp [marksFrom] at hm; omega
  | cons g t ih =>
    intro m hm
    simp only [marksFrom, List.mem_cons, List.sum_cons] at hm ⊢
    rcases hm with h | h
    · omega
    · have := ih (p + g) m h; omega

/-- Positive gaps give distinct marks. -/
theorem marksFrom_nodup (p : Nat) (gs : List Nat) (hpos : ∀ g ∈ gs, 0 < g) : (marksFrom p gs).Nodup := by
  induction gs generalizing p with
  | nil => simp [marksFrom]
  | cons g t ih =>
    simp only [marksFrom, List.nodup_cons]
    have hg := hpos g List.mem_cons_self
    refine ⟨fun hm => ?_, ih (p + g) (fun x hx => hpos x (List.mem_cons_of_mem g hx))⟩
    have := marksFrom_ge (p + g) t p hm; omega

/-- Concatenating gap lists: the first part's marks without its last, then the second part from there. -/
theorem marksFrom_append (p : Nat) (g1 g2 : List Nat) :
    marksFrom p (g1 ++ g2) = (marksFrom p g1).dropLast ++ marksFrom (p + g1.sum) g2 := by
  induction g1 generalizing p with
  | nil => simp [marksFrom]
  | cons g t ih =>
    simp only [List.cons_append, marksFrom, List.sum_cons]
    rw [ih (p + g)]
    cases t with
    | nil => simp [marksFrom, Nat.add_assoc]
    | cons g' t' => simp [marksFrom, Nat.add_assoc]

/-- The colours of the marks are `ColourBound.cols`. -/
theorem cols_eq_marks (q p : Nat) (gs : List Nat) :
    ColourBound.cols q p gs = (marksFrom p gs).map (· % q) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g t ih => simp [ColourBound.cols, marksFrom, ih]

/-- **The colour bound for rulers.** For any ruler, given by its gaps, the marks of one colour mod `q` number at
    most `Z + ⌈M/2⌉ + 1`, `Z` the gaps divisible by `q` and `M` the others (`ColourBound.colour_bound`, which holds
    for any list of steps, applied to the gaps). -/
theorem ruler_colour_bound (q a : Nat) (gs : List Nat) :
    2 * ColourBound.cnt a ((marksFrom 0 gs).map (· % q)) ≤
      2 * ColourBound.zeros q gs + (gs.length - ColourBound.zeros q gs) + 3 := by
  rw [← cols_eq_marks]; exact ColourBound.colour_bound q a gs

/-- A run of gaps all divisible by `q` (a progression whose step is a multiple of `q`) is one colour mod `q`. -/
theorem marksFrom_one_colour (q p : Nat) (gs : List Nat) (h : ∀ g ∈ gs, g % q = 0) :
    ∀ m ∈ marksFrom p gs, m % q = p % q := by
  induction gs generalizing p with
  | nil => intro m hm; simp [marksFrom] at hm; subst hm; rfl
  | cons g t ih =>
    intro m hm
    simp only [marksFrom, List.mem_cons] at hm
    rcases hm with hm | hm
    · subst hm; rfl
    · have h1 := ih (p + g) (fun x hx => h x (List.mem_cons_of_mem g hx)) m hm
      have hg := h g List.mem_cons_self
      rw [h1, Nat.add_mod, hg, Nat.add_zero, Nat.mod_mod]

/-! ## Section 5: pairs inside a block -/

theorem pairCount_infix (P : Nat → Nat → Bool) (X M Y : List Nat) :
    pairCount P M ≤ pairCount P (X ++ M ++ Y) := by
  rw [pairCount_eq_sum, pairCount_eq_sum]
  simp only [List.map_append, List.sum_append]
  have hle : (M.map fun a => (M.filter fun b => P a b).length).sum ≤
      (M.map fun a => ((X ++ M ++ Y).filter fun b => P a b).length).sum := by
    apply sum_map_le
    intro a _
    simp only [List.filter_append, List.length_append]
    omega
  omega

/-- For distinct marks inside `[0, N]`, the pairs `b < a` number `|A|(|A| - 1)/2`. -/
theorem totalPairs_nodup (A : List Nat) (N : Nat) (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N) :
    2 * totalPairs A + A.length = A.length * A.length := by
  have h1 := sum_diffMult_eq A N hnd hb
  have h2 := sum_lags A N hb (fun _ => true)
  have e : ((List.range N).map fun i => if (fun _ => true) (i + 1) = true then diffMult A (i + 1) else 0) =
      (List.range N).map (fun i => diffMult A (i + 1)) := by
    apply List.map_congr_left; intro i _; simp
  rw [e] at h2
  have e2 : pairCount (fun a b => decide (b < a) && (fun _ => true) (a - b)) A = totalPairs A := by
    unfold totalPairs; simp
  rw [e2] at h2
  omega

/-- In a block of one colour mod `q`, every pair `b < a` is in difference class 0. -/
theorem pairsDiv_one_colour (M : List Nat) (q c : Nat) (h : ∀ m ∈ M, m % q = c) :
    pairsDiv M q = totalPairs M := by
  unfold pairsDiv totalPairs
  rw [pairCount_eq_sum, pairCount_eq_sum]
  congr 1
  apply List.map_congr_left
  intro a ha
  congr 1
  apply List.filter_congr
  intro b hb
  by_cases hlt : b < a
  · have e : a % q = b % q := by rw [h a ha, h b hb]
    have : (a - b) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq e
    simp [hlt, this]
  · simp [hlt]

/-! ## Section 6: Wichmann's rulers W(r, 2r) -/

/-- The gaps of W(r, 2r): `1^r, r + 1, (2r + 1)^r, (4r + 3)^(2r), (2r + 2)^(r + 1), 1^r`. -/
def wichGaps (r : Nat) : List Nat :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++ List.replicate (2 * r) (4 * r + 3) ++
    List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

def wichMarks (r : Nat) : List Nat := marksFrom 0 (wichGaps r)

/-- The length of W(r, 2r). -/
def wichN (r : Nat) : Nat := 12 * r * r + 14 * r + 3

theorem sum_replicate_nat (k v : Nat) : (List.replicate k v).sum = k * v := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem wichGaps_sum (r : Nat) : (wichGaps r).sum = wichN r := by
  simp only [wichGaps, List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil, wichN]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have : r * (4 * r) = 4 * (r * r) := by rw [Nat.mul_comm r (4 * r), Nat.mul_assoc]
  have h2 : 2 * r * (4 * r) = 8 * (r * r) := by rw [Nat.mul_assoc, Nat.mul_comm r (4 * r), Nat.mul_assoc]; omega
  have h3 : r * (2 * r) = 2 * (r * r) := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
  have h4 : 12 * r * r = 12 * (r * r) := Nat.mul_assoc 12 r r
  omega

theorem wichGaps_length (r : Nat) : (wichGaps r).length = 6 * r + 2 := by
  simp [wichGaps]; omega

theorem wichMarks_length (r : Nat) : (wichMarks r).length = 6 * r + 3 := by
  rw [wichMarks, marksFrom_length, wichGaps_length]

theorem wichGaps_pos (r : Nat) : ∀ g ∈ wichGaps r, 0 < g := by
  intro g hg
  simp only [wichGaps, List.mem_append, List.mem_replicate, List.mem_singleton] at hg
  omega

theorem wichMarks_nodup (r : Nat) : (wichMarks r).Nodup := marksFrom_nodup 0 _ (wichGaps_pos r)

theorem wichMarks_le (r : Nat) : ∀ m ∈ wichMarks r, m ≤ wichN r := by
  intro m hm
  have := marksFrom_le 0 (wichGaps r) m hm
  rw [wichGaps_sum] at this; omega

theorem marksFrom_head (p : Nat) (gs : List Nat) : marksFrom p gs = p :: (marksFrom p gs).tail := by
  cases gs <;> rfl

/-- The last mark of `marksFrom p gs` is `p + gs.sum`. -/
theorem marksFrom_snoc (p : Nat) (gs : List Nat) :
    (marksFrom p gs).dropLast ++ [p + gs.sum] = marksFrom p gs := by
  induction gs generalizing p with
  | nil => simp [marksFrom]
  | cons g t ih =>
    have hh := marksFrom_head (p + g) t
    simp only [marksFrom, List.sum_cons]
    rw [hh, List.dropLast_cons_cons, List.cons_append, ← hh, ← Nat.add_assoc, ih (p + g)]

/-- W(r, 2r) = (marks before the long progression) ++ (its 2r + 1 marks) ++ (the rest). -/
theorem wichMarks_split (r : Nat) : ∃ X Y : List Nat,
    wichMarks r = X ++ marksFrom ((r + 1) * (2 * r + 1)) (List.replicate (2 * r) (4 * r + 3)) ++ Y := by
  let g1 := List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1)
  let g2 := List.replicate (2 * r) (4 * r + 3)
  let g3 := List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1
  have hg : wichGaps r = g1 ++ (g2 ++ g3) := by simp [wichGaps, g1, g2, g3, List.append_assoc]
  have hs1 : g1.sum = (r + 1) * (2 * r + 1) := by
    simp only [g1, List.sum_append, sum_replicate_nat, List.sum_cons, List.sum_nil]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  refine ⟨(marksFrom 0 g1).dropLast, (marksFrom ((r + 1) * (2 * r + 1) + g2.sum) g3).tail, ?_⟩
  rw [wichMarks, hg, marksFrom_append 0 g1 (g2 ++ g3), Nat.zero_add, hs1, marksFrom_append _ g2 g3,
    List.append_assoc]
  congr 1
  have hh := marksFrom_head ((r + 1) * (2 * r + 1) + g2.sum) g3
  have hsn := marksFrom_snoc ((r + 1) * (2 * r + 1)) g2
  have key := congrArg (· ++ (marksFrom ((r + 1) * (2 * r + 1) + g2.sum) g3).tail) hsn
  simp only [List.append_assoc, List.singleton_append] at key
  rw [← key, ← hh]

/-- **Wichmann's long progression is one colour mod `4r + 3`, and its pairs are forced waste.**
    For every `r`: `2·posDiffCount + 2r(2r + 1) + (6r + 3) ≤ (6r + 3)² + 2·⌊N/(4r + 3)⌋`, `N = 12r² + 14r + 3`.
    With all `N` differences present (the ruler is complete), at least `r(2r + 1) − ⌊N/(4r + 3)⌋` pairs repeat
    a difference, about `N/6`. -/
theorem wichmann_class_zero_waste (r : Nat) :
    2 * posDiffCount (wichMarks r) (wichN r) + 2 * (r * (2 * r + 1)) + (6 * r + 3) ≤
      (6 * r + 3) * (6 * r + 3) + 2 * (wichN r / (4 * r + 3)) := by
  obtain ⟨X, Y, hsplit⟩ := wichMarks_split r
  let M := marksFrom ((r + 1) * (2 * r + 1)) (List.replicate (2 * r) (4 * r + 3))
  have hcz := class_zero_waste (wichMarks r) (wichN r) (4 * r + 3) (wichMarks_le r)
  have htot := totalPairs_nodup (wichMarks r) (wichN r) (wichMarks_nodup r) (wichMarks_le r)
  rw [wichMarks_length] at htot
  -- the block M: one colour, distinct, 2r + 1 marks
  have hcol : ∀ m ∈ M, m % (4 * r + 3) = ((r + 1) * (2 * r + 1)) % (4 * r + 3) :=
    marksFrom_one_colour (4 * r + 3) _ _ (by intro g hg; rw [List.mem_replicate] at hg; rw [hg.2, Nat.mod_self])
  have hMnd : M.Nodup := marksFrom_nodup _ _ (by intro g hg; rw [List.mem_replicate] at hg; omega)
  have hMle : ∀ m ∈ M, m ≤ wichN r := by
    intro m hm; apply wichMarks_le; rw [hsplit]
    simp only [List.mem_append]; exact Or.inl (Or.inr hm)
  have hMtot := totalPairs_nodup M (wichN r) hMnd hMle
  have hMlen : M.length = 2 * r + 1 := by simp [M, marksFrom_length]
  rw [hMlen] at hMtot
  have hMdiv := pairsDiv_one_colour M (4 * r + 3) _ hcol
  have hinf : pairsDiv M (4 * r + 3) ≤ pairsDiv (wichMarks r) (4 * r + 3) := by
    unfold pairsDiv; rw [hsplit]; exact pairCount_infix _ X M Y
  have hsq : (2 * r + 1) * (2 * r + 1) = 2 * (r * (2 * r + 1)) + (2 * r + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    rw [Nat.mul_assoc]
  omega

/-- W(r, 2r) has `N + 6r² + r` pairs `b < a`; so when it is complete, `6r² + r` of them repeat a difference. -/
theorem wichmann_totalPairs (r : Nat) : totalPairs (wichMarks r) = wichN r + (6 * (r * r) + r) := by
  have htot := totalPairs_nodup (wichMarks r) (wichN r) (wichMarks_nodup r) (wichMarks_le r)
  rw [wichMarks_length] at htot
  unfold wichN
  have e1 : (6 * r + 3) * (6 * r + 3) = 36 * (r * r) + 36 * r + 9 := by grind
  have e2 : 12 * r * r = 12 * (r * r) := Nat.mul_assoc 12 r r
  omega

/-- With all `N` differences present, W(r, 2r) wastes exactly `6r² + r` pairs. -/
theorem wichmann_waste_of_complete (r : Nat) (h : posDiffCount (wichMarks r) (wichN r) = wichN r) :
    totalPairs (wichMarks r) - posDiffCount (wichMarks r) (wichN r) = 6 * (r * r) + r := by
  rw [wichmann_totalPairs, h]; omega

/-- W(5, 10): 33 marks, length 373, every difference 1 … 373 present (kernel check). -/
theorem wichmann_complete_5 : posDiffCount (wichMarks 5) (wichN 5) = wichN 5 := by decide +kernel

/-! ## Section 7: integer weights as marks with repeats -/

/-- Weight `w` at position `p`, then the next weights at `p + 1, p + 2, …`: `w` copies of `p`, and so on. -/
def expandAt : Nat → List Nat → List Nat
  | _, [] => []
  | p, w :: W => List.replicate w p ++ expandAt (p + 1) W

/-- The autocorrelation of a weight list at lag `d`: `Σ_i W_i W_{i+d}`. -/
def corr (W : List Nat) (d : Nat) : Nat := (List.zipWith (· * ·) W (W.drop d)).sum

theorem expandAt_length (p : Nat) (W : List Nat) : (expandAt p W).length = W.sum := by
  induction W generalizing p with
  | nil => rfl
  | cons w W ih => simp [expandAt, ih]

theorem expandAt_ge (p : Nat) (W : List Nat) : ∀ x ∈ expandAt p W, p ≤ x := by
  induction W generalizing p with
  | nil => simp [expandAt]
  | cons w W ih =>
    intro x hx
    simp only [expandAt, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, h⟩ | h
    · omega
    · have := ih (p + 1) x h; omega

theorem expandAt_le (p : Nat) (W : List Nat) : ∀ x ∈ expandAt p W, x + 1 ≤ p + W.length := by
  induction W generalizing p with
  | nil => simp [expandAt]
  | cons w W ih =>
    intro x hx
    simp only [expandAt, List.mem_append, List.mem_replicate, List.length_cons] at hx ⊢
    rcases hx with ⟨_, h⟩ | h
    · omega
    · have := ih (p + 1) x h; omega

/-- How often the value `p + d` (`d ≥ 1`) occurs among the marks of the weights after position `p`. -/
theorem count_expandAt (p d : Nat) (hd : 1 ≤ d) (W : List Nat) :
    ((expandAt (p + 1) W).filter fun b => b == p + d).length = W.getD (d - 1) 0 := by
  induction W generalizing p d with
  | nil => simp [expandAt]
  | cons w W ih =>
    simp only [expandAt, List.filter_append, List.length_append]
    by_cases h1 : d = 1
    · subst h1
      have hrep : ((List.replicate w (p + 1)).filter fun b => b == p + 1).length = w := by simp
      have hrest : ((expandAt (p + 1 + 1) W).filter fun b => b == p + 1).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        have := expandAt_ge (p + 1 + 1) W x hx
        simp; omega
      rw [hrep, hrest]; simp
    · have hrep : ((List.replicate w (p + 1)).filter fun b => b == p + d).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; rw [List.mem_replicate] at hx; simp; omega
      have e : p + d = (p + 1) + (d - 1) := by omega
      rw [hrep, e, ih (p + 1) (d - 1) (by omega)]
      have e2 : d - 1 = (d - 1 - 1) + 1 := by omega
      rw [e2]; simp

/-- Prepending `w` copies of `p` below every other mark adds `w · #(marks equal to p + d)` pairs at lag `d`. -/
theorem diffMult_replicate_append (w p d : Nat) (hd : 1 ≤ d) (L : List Nat) (hL : ∀ x ∈ L, p < x) :
    diffMult (List.replicate w p ++ L) d = w * (L.filter fun b => b == p + d).length + diffMult L d := by
  unfold diffMult
  rw [List.length_flatMap, List.length_flatMap]
  simp only [List.map_append, List.sum_append, List.filter_append, List.length_append]
  have hfirst : ((List.replicate w p).map fun a =>
      ((List.replicate w p).filter fun b => decide (b < a) && a - b == d).length +
      (L.filter fun b => decide (b < a) && a - b == d).length).sum = 0 := by
    apply sum_eq_zero_of_forall
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [List.mem_replicate] at ha
    obtain ⟨_, rfl⟩ := ha
    have h1 : ((List.replicate w a).filter fun b => decide (b < a) && a - b == d) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
    have h2 : (L.filter fun b => decide (b < a) && a - b == d) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := hL x hx; simp; omega
    rw [h1, h2]; rfl
  rw [hfirst, Nat.zero_add]
  have hsecond : (L.map fun a =>
      ((List.replicate w p).filter fun b => decide (b < a) && a - b == d).length +
      (L.filter fun b => decide (b < a) && a - b == d).length) =
      L.map (fun a => w * (if a == p + d then 1 else 0) +
        (L.filter fun b => decide (b < a) && a - b == d).length) := by
    apply List.map_congr_left
    intro a ha
    have hpa := hL a ha
    congr 1
    by_cases he : a = p + d
    · subst he
      have : ((List.replicate w p).filter fun b => decide (b < p + d) && p + d - b == d) =
          List.replicate w p := by
        rw [List.filter_eq_self]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]; omega
      rw [this]; simp
    · have : ((List.replicate w p).filter fun b => decide (b < a) && a - b == d) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]; omega
      rw [this]; simp [he]
  rw [hsecond, sum_map_add]
  have hfac : ∀ (l : List Nat), (l.map fun a => w * (if a == p + d then 1 else 0)).sum =
      w * (l.filter fun b => b == p + d).length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ihl =>
      simp only [List.map_cons, List.sum_cons, ihl, List.filter_cons]
      by_cases hx : x = p + d <;> simp [hx, Nat.mul_add]; omega
  rw [hfac]

/-- **Weights as marks.** The marks of `expandAt p W` have exactly `corr W d` pairs at every lag `d ≥ 1`. -/
theorem diffMult_expandAt (p d : Nat) (hd : 1 ≤ d) (W : List Nat) :
    diffMult (expandAt p W) d = corr W d := by
  induction W generalizing p with
  | nil => simp [expandAt, diffMult, corr]
  | cons w W ih =>
    simp only [expandAt]
    rw [diffMult_replicate_append w p d hd (expandAt (p + 1) W)
      (fun x hx => by have := expandAt_ge (p + 1) W x hx; omega)]
    have hc := count_expandAt p d hd W
    rw [hc, ih (p + 1)]
    unfold corr
    have e : (w :: W).drop d = W.drop (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      rw [this]; rfl
    rw [e]
    cases hW : W.drop (d - 1) with
    | nil =>
      have hlen : W.length ≤ d - 1 := by rw [List.drop_eq_nil_iff] at hW; exact hW
      have hget : W.getD (d - 1) 0 = 0 := by simp [List.getD, List.getElem?_eq_none hlen]
      have hdrop : W.drop d = [] := by rw [List.drop_eq_nil_iff]; omega
      rw [hget, hdrop]; simp
    | cons y ys =>
      have hget : W.getD (d - 1) 0 = y := by
        have h := congrArg List.head? hW
        simp only [List.head?_drop, List.head?_cons] at h
        simp [List.getD, h]
      have hdrop : W.drop d = ys := by
        have h := congrArg List.tail hW
        simp only [List.tail_drop, List.tail_cons] at h
        have : d = d - 1 + 1 := by omega
        rw [this]; exact h
      rw [hget, hdrop]; simp [List.zipWith]


/-! ## Section 8: Bochner positivity and Leech's bound for marks with repeats (nonnegative integer weights) -/

/-- Marks of `L` equal to `a`. -/
def eqCount (a : Nat) (L : List Nat) : Nat := (L.filter fun b => b == a).length

/-- Ordered pairs of equal marks, each mark with itself included: `Σ_x mult(x)²`. For distinct marks, `|A|`. -/
def selfPairs : List Nat → Nat
  | [] => 0
  | a :: as => 1 + 2 * eqCount a as + selfPairs as

theorem qnat_add (x y : Nat) : Q.ofNat (x + y) ≈ Q.ofNat x + Q.ofNat y := by
  simp only [Q.add_def, Q.ofNat, Q.eq, Q.add]; grind

theorem innerRe_expSum_multi (z : QC) (hu : QC.normSq z ≈ Q.one) (N a : Nat) (as : List Nat)
    (ha : a ≤ N) (hb : ∀ b ∈ as, b ≤ N) :
    innerRe (QC.pow z a) (expSum z as) ≈
      Q.ofNat (eqCount a as) +
      Q.sumRange (fun i =>
        Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                 (as.filter fun b => a < b && b - a == i + 1).length) *
        (QC.pow z (i + 1)).re) N := by
  induction as with
  | nil =>
    have hr : Q.sumRange (fun i => Q.ofNat 0 * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      have h1 := Q.sumRange_eq (fun i => Q.ofNat 0 * (QC.pow z (i + 1)).re) (fun _ => Q.zero) N
        (fun i _ => Q.zero_mul _)
      exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_const Q.zero N) (Q.mul_zero _))
    have h0 : Q.ofNat 0 + Q.sumRange (fun i => Q.ofNat 0 * (QC.pow z (i + 1)).re) N ≈ Q.zero :=
      Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hr) (Q.add_zero _)
    exact Q.eq_trans (innerRe_zero_right _) h0.symm
  | cons b bs ih =>
    have hb_le : b ≤ N := hb b List.mem_cons_self
    have hbs_le : ∀ x ∈ bs, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem b hx)
    simp only [expSum]
    have hsplit := innerRe_add_right (QC.pow z a) (QC.pow z b) (expSum z bs)
    have hih := ih hbs_le
    by_cases hab : b = a
    · subst hab
      have hself : innerRe (QC.pow z b) (QC.pow z b) ≈ Q.one := QC.normSq_pow z hu b
      have hfilt : ∀ i : Nat,
          ((b :: bs).filter fun y => y < b && b - y == i + 1).length +
          ((b :: bs).filter fun y => b < y && y - b == i + 1).length =
          (bs.filter fun y => y < b && b - y == i + 1).length +
          (bs.filter fun y => b < y && y - b == i + 1).length := by
        intro i; simp [List.filter_cons]
      have hcnt : eqCount b (b :: bs) = eqCount b bs + 1 := by simp [eqCount, List.filter_cons]
      simp only [hfilt, hcnt]
      have h1 := Q.eq_trans hsplit (Q.add_eq_add hself hih)
      refine Q.eq_trans h1 ?_
      have hn := qnat_add (eqCount b bs) 1
      have hone : Q.ofNat 1 ≈ Q.one := by simp [Q.ofNat, Q.one, Q.ofInt, Q.eq]
      have hc1 : Q.one + Q.ofNat (eqCount b bs) ≈ Q.ofNat (eqCount b bs + 1) :=
        Q.eq_trans (Q.add_comm _ _) (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hone.symm) hn.symm)
      exact Q.eq_trans (Q.add_assoc _ _ _).symm (Q.add_eq_add hc1 (Q.eq_refl _))
    · have hnot : b ≠ a := hab
      let d := if b < a then a - b else b - a
      have hd1 : 1 ≤ d := by dsimp [d]; split <;> omega
      have hd2 : d ≤ N := by dsimp [d]; split <;> omega
      have hterm1 : innerRe (QC.pow z a) (QC.pow z b) ≈
          Q.sumRange (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re) N := by
        have h1 := innerRe_pow_dist z hu a b
        have h2 := sumRange_indicator_Q N d hd1 hd2 (fun i => (QC.pow z (i + 1)).re)
        have hd_eq : d - 1 + 1 = d := by omega
        rw [hd_eq] at h2
        exact Q.eq_trans h1 h2.symm
      have hcnt : eqCount a (b :: bs) = eqCount a bs := by
        simp [eqCount, List.filter_cons, hnot]
      rw [hcnt]
      have hcomb := Q.eq_trans hsplit (Q.add_eq_add hterm1 hih)
      -- T1 + (c + S) ≈ c + (T1 + S)
      have hre : Q.sumRange (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re) N +
          (Q.ofNat (eqCount a bs) + Q.sumRange (fun i =>
            Q.ofNat ((bs.filter fun y => y < a && a - y == i + 1).length +
                     (bs.filter fun y => a < y && y - a == i + 1).length) * (QC.pow z (i + 1)).re) N) ≈
          Q.ofNat (eqCount a bs) +
          (Q.sumRange (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re) N +
           Q.sumRange (fun i =>
            Q.ofNat ((bs.filter fun y => y < a && a - y == i + 1).length +
                     (bs.filter fun y => a < y && y - a == i + 1).length) * (QC.pow z (i + 1)).re) N) := by
        simp only [Q.add_def, Q.eq, Q.add]; grind
      refine Q.eq_trans hcomb (Q.eq_trans hre (Q.add_eq_add (Q.eq_refl _) ?_))
      have hsum := (Q.sumRange_add
        (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re)
        (fun i => Q.ofNat ((bs.filter fun y => y < a && a - y == i + 1).length +
                           (bs.filter fun y => a < y && y - a == i + 1).length) *
                  (QC.pow z (i + 1)).re) N).symm
      refine Q.eq_trans hsum (Q.sumRange_eq _ _ N fun i _ => ?_)
      have hcnt2 :
          ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
          ((b :: bs).filter fun y => a < y && y - a == i + 1).length =
          (if i + 1 = d then 1 else 0) +
          ((bs.filter fun y => y < a && a - y == i + 1).length +
           (bs.filter fun y => a < y && y - a == i + 1).length) := by
        simp only [List.filter_cons, d]
        by_cases hlt : b < a
        · have hgt : ¬(a < b) := by omega
          have h1 : (a < b && b - a == i + 1) = false := by simp [hgt]
          simp only [hlt, h1, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
          by_cases heq : a - b = i + 1
          · simp [heq]; omega
          · have hne : (a - b == i + 1) = false := by simp [heq]
            have hne' : i + 1 ≠ a - b := fun h => heq h.symm
            simp [hne, hne']
        · have hgt : a < b := by omega
          have h1 : (b < a && a - b == i + 1) = false := by simp [hlt]
          simp only [hlt, h1, hgt, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
          by_cases heq : b - a = i + 1
          · simp [heq]; omega
          · have hne : (b - a == i + 1) = false := by simp [heq]
            have hne' : i + 1 ≠ b - a := fun h => heq h.symm
            simp [hne, hne']
      rw [hcnt2]
      exact Q.eq_trans (Q.right_distrib _ _ _).symm
        (Q.mul_eq_mul (qnat_add _ _).symm (Q.eq_refl _))

/-- **Bochner identity for marks with repeats:** `|Σ_{a ∈ A} z^a|² = selfPairs A + 2 Σ_d r_A(d) Re z^d`. -/
theorem bochner_multi_eq (A : List Nat) (N : Nat) (hb : ∀ a ∈ A, a ≤ N)
    (z : QC) (hu : QC.normSq z ≈ Q.one) :
    QC.normSq (expSum z A) ≈
      Q.ofNat (selfPairs A) +
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N := by
  induction A with
  | nil =>
    have hL : QC.normSq (expSum z []) ≈ Q.zero := by
      simp only [expSum, QC.normSq, QC.zero, Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul, Q.zero, Q.ofInt]
      grind
    have hR0 : Q.sumRange (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      have h1 := Q.sumRange_eq (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re)
        (fun _ => Q.zero) N (fun i _ => Q.zero_mul _)
      exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_const Q.zero N) (Q.mul_zero _))
    have hR : Q.ofNat 0 + Q.ofInt 2 * Q.sumRange
        (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hR0) (Q.mul_zero _)))
        (Q.add_zero _)
    exact Q.eq_trans hL hR.symm
  | cons a as ih =>
    have ha : a ≤ N := hb a List.mem_cons_self
    have hbs : ∀ x ∈ as, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem a hx)
    simp only [expSum]
    have h1 := normSq_add_qc (QC.pow z a) (expSum z as)
    have h2 := QC.normSq_pow z hu a
    have h3 := ih hbs
    have h4 := innerRe_expSum_multi z hu N a as ha hbs
    have hsum_cons :
        Q.sumRange (fun i => Q.ofNat (diffMult (a :: as) (i + 1)) * (QC.pow z (i + 1)).re) N ≈
        Q.sumRange (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re) N +
        Q.sumRange (fun i => Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N := by
      have heq := Q.sumRange_eq
        (fun i => Q.ofNat (diffMult (a :: as) (i + 1)) * (QC.pow z (i + 1)).re)
        (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re +
          Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N (by
            intro i _
            rw [diffMult_cons]
            exact Q.eq_trans (Q.mul_eq_mul (qnat_add _ _) (Q.eq_refl _)) (Q.right_distrib _ _ _))
      exact Q.eq_trans heq (Q.sumRange_add _ _ N)
    have hstep1 := Q.eq_trans h1
      (Q.add_eq_add (Q.add_eq_add h2 h3) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) h4))
    refine Q.eq_trans hstep1 ?_
    refine Q.eq_trans ?_ (Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hsum_cons.symm))
    have hsp : selfPairs (a :: as) = 1 + 2 * eqCount a as + selfPairs as := rfl
    rw [hsp]
    have hgen : ∀ (c sp : Nat) (S1 S2 : Q),
        (Q.one + (Q.ofNat sp + Q.ofInt 2 * S2)) + Q.ofInt 2 * (Q.ofNat c + S1) ≈
        Q.ofNat (1 + 2 * c + sp) + Q.ofInt 2 * (S1 + S2) := by
      intro c sp S1 S2
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add, Q.mul]
      push_cast
      grind
    exact hgen _ _ _ _

/-- **Bochner positivity for marks with repeats** (so for every nonnegative integer weighting). -/
theorem bochner_multi_identity (A : List Nat) (N : Nat) (hb : ∀ a ∈ A, a ≤ N)
    (z : QC) (hu : QC.normSq z ≈ Q.one) :
    Q.zero ≤q Q.ofNat (selfPairs A) +
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N := by
  have hnn : Q.zero ≤q QC.normSq (expSum z A) :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
  exact Q.le_of_le_of_eq hnn (bochner_multi_eq A N hb z hu)


/-- Each other mark `b ≠ a` sits at exactly one lag from `a`; equal marks sit at lag 0. -/
theorem sum_pair_filters_multi (N a : Nat) (as : List Nat) (ha : a ≤ N) (hb : ∀ b ∈ as, b ≤ N) :
    ((List.range N).map fun i =>
      (as.filter fun b => b < a && a - b == i + 1).length +
      (as.filter fun b => a < b && b - a == i + 1).length).sum + eqCount a as = as.length := by
  induction as with
  | nil =>
    have h0 : ((List.range N).map fun i =>
        (([] : List Nat).filter fun b => b < a && a - b == i + 1).length +
        (([] : List Nat).filter fun b => a < b && b - a == i + 1).length).sum = 0 := by
      apply sum_eq_zero_of_forall
      intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    rw [h0]; rfl
  | cons b bs ih =>
    have hb_le : b ≤ N := hb b List.mem_cons_self
    have hbs_le : ∀ x ∈ bs, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem b hx)
    have hih := ih hbs_le
    by_cases hab : b = a
    · subst hab
      have hmap : ((List.range N).map fun i =>
          ((b :: bs).filter fun y => y < b && b - y == i + 1).length +
          ((b :: bs).filter fun y => b < y && y - b == i + 1).length) =
          ((List.range N).map fun i =>
          (bs.filter fun y => y < b && b - y == i + 1).length +
          (bs.filter fun y => b < y && y - b == i + 1).length) := by
        apply List.map_congr_left; intro i _; simp [List.filter_cons]
      have hcnt : eqCount b (b :: bs) = eqCount b bs + 1 := by simp [eqCount, List.filter_cons]
      rw [hmap, hcnt]; simp only [List.length_cons]; omega
    · have hcnt : eqCount a (b :: bs) = eqCount a bs := by simp [eqCount, List.filter_cons, hab]
      have hstep : ∀ i : Nat,
          ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
          ((b :: bs).filter fun y => a < y && y - a == i + 1).length =
          (if i + 1 = (if b < a then a - b else b - a) then 1 else 0) +
          ((bs.filter fun y => y < a && a - y == i + 1).length +
           (bs.filter fun y => a < y && y - a == i + 1).length) := by
        intro i
        simp only [List.filter_cons]
        by_cases hlt : b < a
        · have hgt : ¬(a < b) := by omega
          have h1 : (a < b && b - a == i + 1) = false := by simp [hgt]
          simp only [hlt, h1, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
          by_cases heq : a - b = i + 1
          · simp [heq]; omega
          · have hne : (a - b == i + 1) = false := by simp [heq]
            have hne' : i + 1 ≠ a - b := fun h => heq h.symm
            simp [hne, hne']
        · have hgt : a < b := by omega
          have h1 : (b < a && a - b == i + 1) = false := by simp [hlt]
          simp only [hlt, h1, hgt, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
          by_cases heq : b - a = i + 1
          · simp [heq]; omega
          · have hne : (b - a == i + 1) = false := by simp [heq]
            have hne' : i + 1 ≠ b - a := fun h => heq h.symm
            simp [hne, hne']
      have hmap :
          ((List.range N).map fun i =>
            ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
            ((b :: bs).filter fun y => a < y && y - a == i + 1).length) =
          ((List.range N).map fun i =>
            (if i + 1 = (if b < a then a - b else b - a) then 1 else 0) +
            ((bs.filter fun y => y < a && a - y == i + 1).length +
             (bs.filter fun y => a < y && y - a == i + 1).length)) := by
        apply List.map_congr_left; intro i _; exact hstep i
      rw [hmap, sum_map_add, hcnt]
      have hdist1 : 1 ≤ (if b < a then a - b else b - a) := by split <;> omega
      have hdist2 : (if b < a then a - b else b - a) ≤ N := by split <;> omega
      rw [sum_indicator_range N _ hdist1 hdist2]
      simp only [List.length_cons]; omega

/-- **Pair count for marks with repeats:** `selfPairs A + 2 Σ_d r_A(d) = |A|²`. -/
theorem sum_diffMult_multi (A : List Nat) (N : Nat) (hb : ∀ a ∈ A, a ≤ N) :
    selfPairs A + 2 * ((List.range N).map (fun i => diffMult A (i + 1))).sum = A.length * A.length := by
  induction A with
  | nil =>
    have h0 : ((List.range N).map (fun i => diffMult [] (i + 1))).sum = 0 := by
      apply sum_eq_zero_of_forall
      intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    simp [h0, selfPairs]
  | cons a as ih =>
    have ha : a ≤ N := hb a List.mem_cons_self
    have hbs : ∀ x ∈ as, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem a hx)
    have hsplit : ((List.range N).map (fun i => diffMult (a :: as) (i + 1))).sum =
        ((List.range N).map fun i =>
          (as.filter fun b => b < a && a - b == i + 1).length +
          (as.filter fun b => a < b && b - a == i + 1).length).sum +
        ((List.range N).map (fun i => diffMult as (i + 1))).sum := by
      have hmap : ((List.range N).map (fun i => diffMult (a :: as) (i + 1))) =
          ((List.range N).map fun i =>
            ((as.filter fun b => b < a && a - b == i + 1).length +
             (as.filter fun b => a < b && b - a == i + 1).length) +
            diffMult as (i + 1)) := by
        apply List.map_congr_left; intro i _; exact diffMult_cons a as (i + 1)
      rw [hmap, sum_map_add]
    have hp := sum_pair_filters_multi N a as ha hbs
    have hih := ih hbs
    rw [hsplit]
    simp only [selfPairs, List.length_cons]
    have hsq : (as.length + 1) * (as.length + 1) = as.length * as.length + 2 * as.length + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem sum_sub_threshold (f : Nat → Nat) (T : Nat) :
    ∀ N, (∀ i, i < N → T ≤ f i) →
      ((List.range N).map fun i => f i - T).sum + T * N = ((List.range N).map f).sum := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro h
    have hN := h N (by omega)
    have hih := ih (fun i hi => h i (by omega))
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [Nat.mul_succ]
    omega

/-- **Leech's inequality for marks with repeats, with a coverage threshold.** If every lag `1 … N` is hit at
    least `T` times, then `2TN ≤ |A|² + T · 2 Re Σ_{d=1}^N z^d` for every unit `z`. -/
theorem multi_leech_dirichlet (A : List Nat) (N T : Nat) (hb : ∀ a ∈ A, a ≤ N)
    (hcov : ∀ i, i < N → T ≤ diffMult A (i + 1)) (z : QC) (hu : QC.normSq z ≈ Q.one) :
    Q.ofNat (2 * (T * N)) ≤q
      Q.ofNat (A.length * A.length) + Q.ofNat T * (Q.ofInt 2 * (QC.sumPow z N).re) := by
  have hboch := bochner_multi_identity A N hb z hu
  have hpt : ∀ i, i < N → Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re ≤q
      Q.ofNat T * (QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1) - T) := by
    intro i hi
    have hc : Q.abs (QC.pow z (i + 1)).re ≤q Q.one :=
      QC.unit_abs_re_le_one _ (QC.normSq_pow z hu (i + 1))
    have hhi := (Q.abs_le_iff.mp hc).2
    obtain ⟨e, he⟩ : ∃ e, diffMult A (i + 1) = T + e :=
      ⟨diffMult A (i + 1) - T, by have := hcov i hi; omega⟩
    rw [he, show T + e - T = e by omega]
    have he_nn : Q.zero ≤q Q.ofNat e := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    have h1 : Q.ofNat e * (QC.pow z (i + 1)).re ≤q Q.ofNat e * Q.one :=
      Q.mul_le_mul_of_nonneg_left he_nn hhi
    have hL : Q.ofNat (T + e) * (QC.pow z (i + 1)).re ≈
        Q.ofNat T * (QC.pow z (i + 1)).re + Q.ofNat e * (QC.pow z (i + 1)).re :=
      Q.eq_trans (Q.mul_eq_mul (qnat_add T e) (Q.eq_refl _)) (Q.right_distrib _ _ _)
    have hR : Q.ofNat T * (QC.pow z (i + 1)).re + Q.ofNat e * Q.one ≈
        Q.ofNat T * (QC.pow z (i + 1)).re + Q.ofNat e :=
      Q.add_eq_add (Q.eq_refl _) (Q.mul_one _)
    exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq (Q.add_le_add (Q.le_refl _) h1) hR)
  have hsum_le := Q.sumRange_add_le _ _ N hpt
  have hs1 := Q.sumRange_add (fun i => Q.ofNat T * (QC.pow z (i + 1)).re)
    (fun i => Q.ofNat (diffMult A (i + 1) - T)) N
  have hs2 := Q.sumRange_mul_left (Q.ofNat T) (fun i => (QC.pow z (i + 1)).re) N
  have hs3 := sumPow_re_eq_sumRange z N
  have hs4 := sumRange_ofNat_eq (fun i => diffMult A (i + 1) - T) N
  have hrhs : Q.sumRange (fun i => Q.ofNat T * (QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1) - T)) N ≈
      Q.ofNat T * (QC.sumPow z N).re +
        Q.ofNat (((List.range N).map fun i => diffMult A (i + 1) - T).sum) :=
    Q.eq_trans hs1 (Q.add_eq_add (Q.eq_trans hs2 (Q.mul_eq_mul (Q.eq_refl _) hs3.symm)) hs4)
  have hsum := Q.le_of_le_of_eq hsum_le hrhs
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hbound := Q.le_trans hboch
    (Q.add_le_add (Q.le_refl (Q.ofNat (selfPairs A))) (Q.mul_le_mul_of_nonneg_left h2_nn hsum))
  have hnat := sum_sub_threshold (fun i => diffMult A (i + 1)) T N hcov
  have hpair := sum_diffMult_multi A N hb
  have hgen : ∀ (sp D TN L T' : Nat) (sre : Q), sp + 2 * D + 2 * TN = L →
      Q.ofNat sp + Q.ofInt 2 * (Q.ofNat T' * sre + Q.ofNat D) ≈
      (Q.ofNat L + Q.ofNat T' * (Q.ofInt 2 * sre)) - Q.ofNat (2 * TN) := by
    intro sp D TN L T' sre hp
    have hp' : (sp : Int) + 2 * (D : Int) + 2 * (TN : Int) = (L : Int) := by
      have := congrArg Int.ofNat hp
      push_cast at this
      exact this
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.eq,
      Q.add, Q.sub, Q.neg, Q.mul]
    push_cast
    grind
  have halg := hgen (selfPairs A) (((List.range N).map fun i => diffMult A (i + 1) - T).sum) (T * N)
    (A.length * A.length) T (QC.sumPow z N).re (by omega)
  have hsub_nn := Q.le_of_le_of_eq hbound halg
  have hadd := Q.add_le_add hsub_nn (Q.le_refl (Q.ofNat (2 * (T * N))))
  have hL : Q.zero + Q.ofNat (2 * (T * N)) ≈ Q.ofNat (2 * (T * N)) := Q.zero_add _
  have hR : ((Q.ofNat (A.length * A.length) + Q.ofNat T * (Q.ofInt 2 * (QC.sumPow z N).re)) -
      Q.ofNat (2 * (T * N))) + Q.ofNat (2 * (T * N)) ≈
      Q.ofNat (A.length * A.length) + Q.ofNat T * (Q.ofInt 2 * (QC.sumPow z N).re) := by
    simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
  exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)

theorem leech_arith (x y t n : Nat)
    (h : Q.ofNat x ≤q Q.ofNat y + Q.ofNat t * (-(leechAlpha * Q.ofNat n) + Q.ofNat 20000)) :
    1000000 * x + 434467 * (t * n) ≤ 1000000 * y + 20000000000 * t := by
  unfold Q.le at h
  simp only [Q.add_def, Q.mul_def, Q.neg_def] at h
  simp only [Q.add, Q.mul, Q.neg, Q.ofNat, leechAlpha] at h
  have e : ((t * n : Nat) : Int) = (t : Int) * (n : Int) := by push_cast; rfl
  grind

/-- **Leech (1956) for nonnegative integer weights.** If the marks of `A ⊂ {0, …, N}` (repeats allowed) hit every
    lag `1 … N` at least `T` times, then `2434467 · T · N ≤ 10⁶ · |A|² + 2·10¹⁰ · T`. Leech's argument never uses
    that marks are distinct: it holds for every weighting `u ≥ 0` with `Σ_i u_i u_{i+d} ≥ T`. -/
theorem multi_leech_bound (A : List Nat) (N T : Nat) (hb : ∀ a ∈ A, a ≤ N)
    (hcov : ∀ i, i < N → T ≤ diffMult A (i + 1)) :
    2434467 * (T * N) ≤ 1000000 * (A.length * A.length) + 20000000000 * T := by
  obtain ⟨z, hu, hdir⟩ := dirichlet_kernel_leech_bound N
  have hst := multi_leech_dirichlet A N T hb hcov z hu
  have hT : Q.zero ≤q Q.ofNat T := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
  have hmul := Q.mul_le_mul_of_nonneg_left hT hdir
  have hcomb := Q.le_trans hst (Q.add_le_add (Q.le_refl _) hmul)
  have h := leech_arith (2 * (T * N)) (A.length * A.length) T N hcomb
  omega

end E34FC

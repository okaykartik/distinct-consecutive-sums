/-
ClassSplit.lean — the odd loss by direction and by class (FAM-94), in the form of the triples
theorem of the odd problem (FAM-42) with blocks of two.

Core Lean 4 only (no Mathlib).  Compile with:  lean ClassSplit.lean

An odd-sum run joins an even prefix sum and an odd one.  It is E>O if the even one comes first and
O>E otherwise.  On an odd sum s let a(s), b(s) be the numbers of E>O and O>E runs.

Proved here:
  1. Counting (any a, b, any list of sums):
     * `lost_one`            a + b - 1 = (a - 1) + (b - 1) + [a > 0 and b > 0]
     * `loss_split`          odd loss = same + both, summed over the sums
     * `same_le_pairs`, `two_same_le_pairs2`, `no_piling_iff`
                             twice the sums lost to runs of one direction is at most twice the
                             pairs, a(a - 1), with equality exactly when a <= 2
     * `loss_pairs_piled_both`  2 loss + piled2 = pairs2 + 2 both, i.e. loss = pairs - piled + both
  2. Directions (any positive numbers as prefix sums):
     * `one_direction_EO`, `one_direction_OE`   two runs of one direction have one sum exactly when
                             the EE run between their even ends and the OO run between their odd ends
                             have one sum (the pairs of ODD-1, both ways)
     * `both_directions`     an E>O run and an O>E run have one sum exactly when the two odd ends
                             and the two even ends have one total
  3. Classes, for an odd block in pairs of one sum σ (the E points are i·σ, the O points j·σ + x j,
     0 < x j < σ the first value of pair j, all values distinct):
     * `cell_unique`         c·σ + r with r < σ determines c and r (the cell of a run)
     * `class_A_inj`         two E>O runs inside the block with one sum are the same run
     * `class_B_inj`         two O>E runs inside the block with one sum are the same run
     * `class_A_B_disjoint`  an E>O run and an O>E run inside the block never have one sum
     * `A_C_cell`, `A_C_residue`   an inside E>O run meets a run that leaves the block for an even
                             point h·σ + e exactly when e + (h + i)σ = (j + l)σ + x j + x l; so
                             e = x j + x l modulo σ
     * `B_C_cell`, `C_C_cell`  the same for the pairs: a pair of leaving runs is an OO run of the
                             block equal to an EE run inside the even part
     * `pre_even`, `pre_odd`, `inside_runs_distinct`   for an arrangement that begins with h pairs
                             (x j, σ − x j) of distinct values: two runs of odd length inside those
                             2h values with one sum are the same run
     So inside the odd block no two odd-sum runs share a sum: every coincidence of odd-sum runs
     involves a run that leaves the block.
  4. The tables of luck_split.md as closed arithmetic (by `decide`): `split_*`, `drop_*`,
     `classes_*`, `more_pairs_*`.

Not in Lean: the constants themselves (they are counts, fitted on three sizes and checked at a
fourth, recounted by sequences/check_sequences.py), anything about 4717's two pair sums, why the
staircases' leaving runs miss the inside runs, and any bound on the odd loss.
-/

namespace ClassSplit

/-! ### 1. Counting: lost sums, pairs, piling -/

/-- On one sum reached by a runs E>O and b runs O>E, the sums lost are those lost inside each
    direction, and one more if both directions reach it. -/
theorem lost_one (a b : Nat) :
    a + b - 1 = (a - 1) + (b - 1) + (if 0 < a ∧ 0 < b then 1 else 0) := by
  split <;> omega

/-- Twice the sums lost to a runs of one direction is at most twice their pairs, a(a - 1). -/
theorem same_le_pairs (a : Nat) : 2 * (a - 1) ≤ a * (a - 1) := by
  rcases Nat.lt_or_ge a 2 with h | h
  · have e : a - 1 = 0 := by omega
    rw [e]; simp
  · exact Nat.mul_le_mul_right (a - 1) h

/-- Nothing is piled exactly when at most two runs of the direction share the sum. -/
theorem no_piling_iff (a : Nat) : a * (a - 1) = 2 * (a - 1) ↔ a ≤ 2 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge a 3 with h3 | h3
    · omega
    · have := Nat.mul_le_mul_right (a - 1) h3
      generalize a * (a - 1) = t at *
      omega
  · intro h
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- Three runs of one direction on one sum: three pairs, two lost sums. -/
theorem three_runs : 3 * (3 - 1) = 2 * 3 ∧ 3 - 1 = 2 := by decide

/-- The total of f over a list of sums. -/
def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | s :: L => f s + total f L

theorem total_add (f g : Nat → Nat) (L : List Nat) :
    total (fun s => f s + g s) L = total f L + total g L := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [total]; omega

theorem total_two (f : Nat → Nat) (L : List Nat) :
    total (fun s => 2 * f s) L = 2 * total f L := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [total]; omega

theorem total_le (f g : Nat → Nat) (h : ∀ s, f s ≤ g s) (L : List Nat) : total f L ≤ total g L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons s L ih => have := h s; simp only [total]; omega

theorem total_congr (f g : Nat → Nat) (h : ∀ s, f s = g s) (L : List Nat) : total f L = total g L := by
  induction L with
  | nil => rfl
  | cons s L ih => have := h s; simp only [total]; omega

/-- The sums lost at s, the part lost inside the directions, the part lost to both directions
    reaching s, and twice the pairs. -/
def lost (a b : Nat → Nat) (s : Nat) : Nat := a s + b s - 1
def same (a b : Nat → Nat) (s : Nat) : Nat := (a s - 1) + (b s - 1)
def both (a b : Nat → Nat) (s : Nat) : Nat := if 0 < a s ∧ 0 < b s then 1 else 0
def pairs2 (a b : Nat → Nat) (s : Nat) : Nat := a s * (a s - 1) + b s * (b s - 1)

/-- odd loss = same + both. -/
theorem loss_split (a b : Nat → Nat) (L : List Nat) :
    total (lost a b) L = total (same a b) L + total (both a b) L := by
  rw [← total_add]
  exact total_congr _ _ (fun s => lost_one (a s) (b s)) L

/-- The sums lost inside the directions are at most the pairs (both doubled). -/
theorem two_same_le_pairs2 (a b : Nat → Nat) (L : List Nat) :
    2 * total (same a b) L ≤ total (pairs2 a b) L := by
  rw [← total_two]
  apply total_le
  intro s
  have h1 := same_le_pairs (a s)
  have h2 := same_le_pairs (b s)
  show 2 * ((a s - 1) + (b s - 1)) ≤ a s * (a s - 1) + b s * (b s - 1)
  omega

/-- odd loss = pairs − piled + both, doubled: piled2 = pairs2 − 2·same is what sharing a sum saves. -/
theorem loss_pairs_piled_both (a b : Nat → Nat) (L : List Nat) :
    2 * total (lost a b) L + (total (pairs2 a b) L - 2 * total (same a b) L)
      = total (pairs2 a b) L + 2 * total (both a b) L := by
  have h1 := loss_split a b L
  have h2 := two_same_le_pairs2 a b L
  omega

/-! ### 2. Directions -/

/-- Two E>O runs (e, o) and (e', o') have one sum exactly when the EE run (e, e') and the OO run
    (o, o') have one sum. -/
theorem one_direction_EO (e o e' o' : Nat) (h1 : e < o) (h2 : e' < o') (he : e < e') :
    o - e = o' - e' ↔ (o < o' ∧ e' - e = o' - o) := by omega

/-- The same for two O>E runs (o, e) and (o', e'). -/
theorem one_direction_OE (o e o' e' : Nat) (h1 : o < e) (h2 : o' < e') (ho : o < o') :
    e - o = e' - o' ↔ (e < e' ∧ o' - o = e' - e) := by omega

/-- An E>O run (e, o) and an O>E run (o', e') have one sum exactly when the two odd ends and the
    two even ends have one total. -/
theorem both_directions (e o o' e' : Nat) (h1 : e < o) (h2 : o' < e') :
    o - e = e' - o' ↔ o + o' = e + e' := by omega

/-! ### 3. Classes, for an odd block in pairs of one sum σ -/

/-- The cell of a run: c·σ + r with r < σ determines c and r. -/
theorem cell_unique (σ c c' r r' : Nat) (hr : r < σ) (hr' : r' < σ)
    (h : c * σ + r = c' * σ + r') : c = c' ∧ r = r' := by
  rcases Nat.lt_trichotomy c c' with hc | hc | hc
  · have := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this
    generalize c * σ = A at *
    generalize c' * σ = B at *
    omega
  · subst hc
    generalize c * σ = A at *
    exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this
    generalize c * σ = A at *
    generalize c' * σ = B at *
    omega

/-- Class A: an E>O run inside the block goes from the E point i·σ to the O point j·σ + x j, i ≤ j.
    Two of them with one sum are the same run. -/
theorem class_A_inj (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ)
    (hinj : ∀ j j', x j = x j' → j = j') (i j i' j' : Nat) (hij : i ≤ j) (hij' : i' ≤ j')
    (h : (j * σ + x j) - i * σ = (j' * σ + x j') - i' * σ) : i = i' ∧ j = j' := by
  have h1 := Nat.mul_le_mul_right σ hij
  have h2 := Nat.mul_le_mul_right σ hij'
  have key : (j + i') * σ + x j = (j' + i) * σ + x j' := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize j * σ = a at *
    generalize i * σ = b at *
    generalize j' * σ = a' at *
    generalize i' * σ = b' at *
    omega
  obtain ⟨hc, hr⟩ := cell_unique σ (j + i') (j' + i) (x j) (x j') (hx j) (hx j') key
  have hj := hinj j j' hr
  subst hj
  exact ⟨by omega, rfl⟩

/-- Class B: an O>E run inside the block goes from the O point j·σ + x j to the E point i·σ, j < i.
    Two of them with one sum are the same run. -/
theorem class_B_inj (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ)
    (hinj : ∀ j j', x j = x j' → j = j') (i j i' j' : Nat) (hji : j < i) (hji' : j' < i')
    (h : i * σ - (j * σ + x j) = i' * σ - (j' * σ + x j')) : i = i' ∧ j = j' := by
  have h1 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hji)
  have h2 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hji')
  rw [Nat.succ_mul] at h1 h2
  have hxj := hx j
  have hxj' := hx j'
  have key : (i + j') * σ + x j' = (i' + j) * σ + x j := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize j * σ = a at *
    generalize i * σ = b at *
    generalize j' * σ = a' at *
    generalize i' * σ = b' at *
    omega
  obtain ⟨hc, hr⟩ := cell_unique σ (i + j') (i' + j) (x j') (x j) (hx j') (hx j) key
  have hj := hinj j' j hr
  subst hj
  exact ⟨by omega, rfl⟩

/-- Classes A and B never meet.  The first value of a pair is never the second value of a pair
    (`hsum`: the values of the block are distinct), so the two classes use different residues. -/
theorem class_A_B_disjoint (σ : Nat) (x : Nat → Nat) (hpos : ∀ j, 0 < x j) (hx : ∀ j, x j < σ)
    (hsum : ∀ j j', x j + x j' ≠ σ) (i j i' j' : Nat) (hij : i ≤ j) (hji' : j' < i')
    (h : (j * σ + x j) - i * σ = i' * σ - (j' * σ + x j')) : False := by
  have h1 := Nat.mul_le_mul_right σ hij
  have h2 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hji')
  rw [Nat.succ_mul] at h2
  have hxj := hx j
  have hxj' := hx j'
  have hpj := hpos j
  have hpj' := hpos j'
  have hs := hsum j j'
  rcases Nat.lt_or_ge (x j + x j') σ with hlt | hge
  · have key : (j + j') * σ + (x j + x j') = (i + i') * σ + 0 := by
      rw [Nat.add_mul, Nat.add_mul]
      generalize j * σ = a at *
      generalize i * σ = b at *
      generalize j' * σ = a' at *
      generalize i' * σ = b' at *
      omega
    have := (cell_unique σ (j + j') (i + i') (x j + x j') 0 hlt (by omega) key).2
    omega
  · have key : (j + j' + 1) * σ + (x j + x j' - σ) = (i + i') * σ + 0 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      generalize j * σ = a at *
      generalize i * σ = b at *
      generalize j' * σ = a' at *
      generalize i' * σ = b' at *
      omega
    have := (cell_unique σ (j + j' + 1) (i + i') (x j + x j' - σ) 0 (by omega) (by omega) key).2
    omega

/-- Class C: an O>E run from the O point l·σ + x l (l < h) to the even point h·σ + e past the block.
    An inside E>O run (class A) has the same sum exactly when e + (h + i)σ = (j + l)σ + x j + x l. -/
theorem A_C_cell (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ) (h e i j l : Nat)
    (hij : i ≤ j) (hl : l < h) :
    (j * σ + x j) - i * σ = (h * σ + e) - (l * σ + x l)
      ↔ e + (h + i) * σ = (j + l) * σ + (x j + x l) := by
  have h1 := Nat.mul_le_mul_right σ hij
  have h2 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h2
  have hxl := hx l
  rw [Nat.add_mul, Nat.add_mul]
  generalize j * σ = a at *
  generalize i * σ = b at *
  generalize l * σ = c at *
  generalize h * σ = d at *
  omega

/-- So the even point's offset e has the residue of x j + x l modulo σ. -/
theorem A_C_residue (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ) (h e i j l : Nat)
    (hij : i ≤ j) (hl : l < h)
    (heq : (j * σ + x j) - i * σ = (h * σ + e) - (l * σ + x l)) :
    e % σ = (x j + x l) % σ := by
  have key := (A_C_cell σ x hx h e i j l hij hl).mp heq
  have e1 : (e + (h + i) * σ) % σ = e % σ := Nat.add_mul_mod_self_right e (h + i) σ
  have e2 : ((x j + x l) + (j + l) * σ) % σ = (x j + x l) % σ :=
    Nat.add_mul_mod_self_right (x j + x l) (j + l) σ
  rw [← e1, key, Nat.add_comm ((j + l) * σ) (x j + x l), e2]

/-- An inside O>E run (class B, from O point j to E point i, j < i) and a leaving run (class C)
    have one sum exactly when the OO run between the two O points equals the EE run from the E point
    i·σ to the even point h·σ + e. -/
theorem B_C_cell (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ) (h e i j l : Nat)
    (hji : j < i) (hl : l < h) :
    i * σ - (j * σ + x j) = (h * σ + e) - (l * σ + x l)
      ↔ i * σ + (l * σ + x l) = (h * σ + e) + (j * σ + x j) := by
  have h1 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hji)
  have h2 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at h1 h2
  have hxl := hx l
  have hxj := hx j
  generalize j * σ = a at *
  generalize i * σ = b at *
  generalize l * σ = c at *
  generalize h * σ = d at *
  omega

/-- Two leaving runs (class C), from the O points l and l' to the even points e and e', have one
    sum exactly when the EE run inside the even part, e' − e, equals the OO run of the block. -/
theorem C_C_cell (σ : Nat) (x : Nat → Nat) (hx : ∀ j, x j < σ) (h e e' l l' : Nat)
    (hl : l < h) (hl' : l' < h) :
    (h * σ + e) - (l * σ + x l) = (h * σ + e') - (l' * σ + x l')
      ↔ e + (l' * σ + x l') = e' + (l * σ + x l) := by
  have h1 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hl)
  have h2 := Nat.mul_le_mul_right σ (Nat.succ_le_of_lt hl')
  rw [Nat.succ_mul] at h1 h2
  have hxl := hx l
  have hxl' := hx l'
  generalize l * σ = c at *
  generalize l' * σ = c' at *
  generalize h * σ = d at *
  omega

/-! ### 3b. The same for an arrangement: no two odd-length runs inside the block share a sum -/

/-- `pre v j` is the sum of the first j values (as in PairsLemma.lean). -/
def pre (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pre v j + v j

/-- If the first 2h values are the pairs (x j, σ − x j), the prefix sum after i pairs is i·σ. -/
theorem pre_even (v : Nat → Nat) (σ : Nat) (x : Nat → Nat) (h : Nat) (hx : ∀ j, x j < σ)
    (h0 : ∀ j, j < h → v (2 * j) = x j) (h1 : ∀ j, j < h → v (2 * j + 1) = σ - x j) :
    ∀ i, i ≤ h → pre v (2 * i) = i * σ := by
  intro i
  induction i with
  | zero => intro _; simp [pre]
  | succ i ih =>
    intro hi
    have e : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    rw [e]
    show pre v (2 * i) + v (2 * i) + v (2 * i + 1) = (i + 1) * σ
    rw [ih (by omega), h0 i (by omega), h1 i (by omega), Nat.add_mul, Nat.one_mul]
    have := hx i
    omega

/-- and inside pair j it is j·σ + x j. -/
theorem pre_odd (v : Nat → Nat) (σ : Nat) (x : Nat → Nat) (h : Nat) (hx : ∀ j, x j < σ)
    (h0 : ∀ j, j < h → v (2 * j) = x j) (h1 : ∀ j, j < h → v (2 * j + 1) = σ - x j) :
    ∀ j, j < h → pre v (2 * j + 1) = j * σ + x j := by
  intro j hj
  show pre v (2 * j) + v (2 * j) = j * σ + x j
  rw [pre_even v σ x h hx h0 h1 j (by omega), h0 j hj]

/-- An arrangement that begins with h pairs of one sum σ, all 2h values distinct (`hinj`, `hsum`):
    two runs of odd length inside those 2h values with one sum are the same run.  With odd values
    these are exactly the odd-sum runs of the odd block, so the block alone loses no odd sum, and
    every coincidence of odd-sum runs involves a run that leaves it. -/
theorem inside_runs_distinct (v : Nat → Nat) (σ : Nat) (x : Nat → Nat) (h : Nat)
    (hpos : ∀ j, 0 < x j) (hx : ∀ j, x j < σ) (hinj : ∀ j j', x j = x j' → j = j')
    (hsum : ∀ j j', x j + x j' ≠ σ)
    (h0 : ∀ j, j < h → v (2 * j) = x j) (h1 : ∀ j, j < h → v (2 * j + 1) = σ - x j)
    (p q p' q' : Nat) (hpq : p < q) (hpq' : p' < q') (hq : q ≤ 2 * h) (hq' : q' ≤ 2 * h)
    (hodd : (q - p) % 2 = 1) (hodd' : (q' - p') % 2 = 1)
    (heq : pre v q - pre v p = pre v q' - pre v p') : p = p' ∧ q = q' := by
  have e_pt := pre_even v σ x h hx h0 h1
  have o_pt := pre_odd v σ x h hx h0 h1
  have cp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have cp' : p' % 2 = 0 ∨ p' % 2 = 1 := by omega
  rcases cp with hp | hp <;> rcases cp' with hp' | hp'
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, p' = 2 * i := ⟨p' / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j, q' = 2 * j + 1 := ⟨q' / 2, by omega⟩
    rw [o_pt j (by omega), e_pt i (by omega), o_pt j' (by omega), e_pt i' (by omega)] at heq
    have := class_A_inj σ x hx hinj i j i' j' (by omega) (by omega) heq
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j, p' = 2 * j + 1 := ⟨p' / 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, q' = 2 * i := ⟨q' / 2, by omega⟩
    rw [o_pt j (by omega), e_pt i (by omega), o_pt j' (by omega), e_pt i' (by omega)] at heq
    exact (class_A_B_disjoint σ x hpos hx hsum i j i' j' (by omega) (by omega) heq).elim
  · obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, q = 2 * i := ⟨q / 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, p' = 2 * i := ⟨p' / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j, q' = 2 * j + 1 := ⟨q' / 2, by omega⟩
    rw [o_pt j (by omega), e_pt i (by omega), o_pt j' (by omega), e_pt i' (by omega)] at heq
    exact (class_A_B_disjoint σ x hpos hx hsum i' j' i j (by omega) (by omega) heq.symm).elim
  · obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 1 := ⟨p / 2, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, q = 2 * i := ⟨q / 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j, p' = 2 * j + 1 := ⟨p' / 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, q' = 2 * i := ⟨q' / 2, by omega⟩
    rw [o_pt j (by omega), e_pt i (by omega), o_pt j' (by omega), e_pt i' (by omega)] at heq
    have := class_B_inj σ x hx hinj i j i' j' (by omega) (by omega) heq
    omega

/-! ### 4. The tables of luck_split.md, as closed arithmetic -/

/-- pairs − piled + both = odd loss, and constant = 3/8 − odd loss, in 27648ths. -/
theorem split_4717_good : 864 - 69 + 139 = 934 ∧ 2 * 4717 + 934 = 3 * 27648 / 8 := by decide
theorem split_4717_bad : 1248 - 169 + 128 = 1207 ∧ 9161 + 1207 = 3 * 27648 / 8 := by decide
theorem split_523_good : 864 - 54 + 144 = 954 ∧ 18 * 523 + 954 = 3 * 27648 / 8 := by decide
theorem split_523_bad : 1248 - 150 + 120 = 1218 ∧ 6 * 1525 + 1218 = 3 * 27648 / 8 := by decide
/-- 6277 in 55296ths (its piling is a half in 27648ths). -/
theorem split_6277_good : 1728 - 63 + 240 = 1905 ∧ 3 * 6277 + 1905 = 3 * 55296 / 8 := by decide
theorem split_6277_bad : 2496 - 591 + 216 = 2121 ∧ 3 * 6205 + 2121 = 3 * 55296 / 8 := by decide
/-- 523 with one odd half reversed: no piling in two classes, 49/144 in all three, 1/288 below 11/32. -/
theorem split_523_moved : 864 - 0 + 96 = 960 ∧ 1056 - 192 + 96 = 960 ∧ 192 * 49 + 960 = 3 * 27648 / 8
    ∧ 11 * 288 - 32 * (2 * 49) = 32 := by decide
/-- best1 in 1600ths, and 503/1440 = 25/64 − 1/144 − 11/320 in 2880ths. -/
theorem split_best1 : 69 - 14 + 0 = 55 ∧ 55 * 320 = 11 * 1600 ∧ 1125 - 20 - 99 = 2 * 503 := by decide

/-- The drop at a bad size is more pairs, less more piling, plus the change of both. -/
theorem drop_4717 : 384 - 100 - 11 = 273 ∧ 273 * 9216 = 91 * 27648 := by decide
theorem drop_523 : 384 - 96 - 24 = 264 ∧ 264 * 1152 = 11 * 27648 := by decide
theorem drop_6277 : 768 - 528 - 24 = 216 ∧ 216 * 256 = 55296 := by decide

/-- The class table: B–C1, B–C2, C1–C1, C1–C2, C2–C2 add up to the pairs (1/32 good, 13/288 bad),
    and A–C1, A–C2 to the both-direction pairs. -/
theorem classes_4717 : 29 + 3 + 20 + 5 + 15 = 2304 / 32 ∧ 29 + 3 + 28 + 21 + 23 = 13 * 2304 / 288
    ∧ (8 + 4) * 192 = 2304 := by decide
theorem classes_523 : 47 + 9 + 40 + 8 + 40 = 4608 / 32 ∧ 47 + 9 + 56 + 40 + 56 = 13 * 4608 / 288
    ∧ (17 + 7) * 192 = 4608 := by decide
theorem classes_6277 : 30 + 8 + 48 + 26 + 32 = 4608 / 32 ∧ 30 + 8 + 60 + 66 + 44 = 13 * 4608 / 288
    ∧ (13 + 7) * 1152 = 5 * 4608 := by decide
theorem classes_523_moved : 9 + 7 + 40 + 48 + 40 = 4608 / 32 ∧ 9 + 7 + 40 + 80 + 40 = 11 * 4608 / 288
    ∧ (9 + 7) * 288 = 4608 := by decide
theorem classes_best1 : 24 + 89 + 25 = 2 * 69 ∧ 3200 = 2 * 1600 := by decide

/-- A bad size changes only C with C: the n²/72 more pairs, on C1–C1, C1–C2, C2–C2. -/
theorem more_pairs_4717 : (28 - 20) + (21 - 5) + (23 - 15) = 2304 / 72 ∧ 28 - 20 = 2304 / 288
    ∧ 21 - 5 = 2304 / 144 := by decide
theorem more_pairs_523 : (56 - 40) + (40 - 8) + (56 - 40) = 4608 / 72 ∧ 56 - 40 = 4608 / 288
    ∧ 40 - 8 = 4608 / 144 := by decide
theorem more_pairs_6277 : (60 - 48) + (66 - 26) + (44 - 32) = 4608 / 72 ∧ 60 - 48 = 4608 / 384
    ∧ (66 - 26) * 576 = 5 * 4608 := by decide

end ClassSplit

#print axioms ClassSplit.loss_pairs_piled_both
#print axioms ClassSplit.no_piling_iff
#print axioms ClassSplit.class_A_inj
#print axioms ClassSplit.class_B_inj
#print axioms ClassSplit.class_A_B_disjoint
#print axioms ClassSplit.inside_runs_distinct
#print axioms ClassSplit.A_C_residue
#print axioms ClassSplit.C_C_cell
#print axioms ClassSplit.classes_4717

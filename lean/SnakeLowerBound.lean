/-
  SnakeLowerBound.lean — core Lean 4, no Mathlib, no `sorry`.

  Claim checked here: agent_13's "split-snake" permutation for the MINIMUM side of
  Erdős #34 has at least as many distinct consecutive sums as the identity-like run
  (1+t, 2+t, ..., q+t), where q is the number of snake rows (about n/m).

  For t = 0 this is literally  S(id_q) ≤ S(snake).

  The snake (from `_build_split_snake(n, q, m, off)` in solution.py) is
      positions 0..off-1        : 1, 2, ..., off
      positions off..off+qm-1   : a q×m grid of the values off+1..off+qm, read column by
                                  column; row r holds off+rm+1 .. off+(r+1)m, even rows
                                  ascending in the column index, odd rows descending
      positions off+qm..        : off+qm+1, off+qm+2, ...
  agent_13's selector always uses m odd and off = t*m + (m-1)/2 with t ∈ {0, 1}, which
  is the hypothesis below (m = 2h+1, off = t*m + h).

  Idea: in the first column, row r holds m*(r+1+t) ∓ h, so a run of rows r1..r2 sums to
  m*(identity run sum) + e with |e| ≤ h < m/2. Rounding (s+h)/m recovers the identity
  run sum, so distinct identity sums force distinct snake sums.
-/

set_option autoImplicit false

namespace SnakeLB

/-! ### Definitions (same as Erdos34.lean) -/

def rangeSum (π : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rangeSum π u k + π (u + k)

def segSum (π : Nat → Nat) (u v : Nat) : Nat :=
  rangeSum π u (v + 1 - u)

def allConsecSums (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u =>
    (List.range (n - u)).map fun d => segSum π u (u + d)

def distinctSumCount (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).eraseDups.length

/-- agent_13's split snake, 0-based position `i` ↦ value. -/
def snake (q m off : Nat) (i : Nat) : Nat :=
  if i < off then i + 1
  else if i < off + q * m then
    if ((i - off) % q) % 2 = 0 then off + ((i - off) % q) * m + (i - off) / q + 1
    else off + ((i - off) % q + 1) * m - (i - off) / q
  else i + 1

-- Sanity: matches the Python `_build_split_snake` output on two small cases.
example : (List.range 15).map (snake 4 3 1) = [1, 2, 7, 8, 13, 3, 6, 9, 12, 4, 5, 10, 11, 14, 15] := by
  decide
example : (List.range 30).map (snake 4 5 7) =
    [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 27, 9, 16, 19, 26, 10, 15, 20, 25, 11, 14, 21, 24,
     12, 13, 22, 23, 28, 29, 30] := by
  decide

/-! ### List helpers (core only) -/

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

theorem nodup_eraseDups_aux : ∀ (k : Nat) (l : List Nat), l.length ≤ k → l.eraseDups.Nodup
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [List.eraseDups]
  | k + 1, [], _ => by simp [List.eraseDups]
  | k + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      rw [List.mem_eraseDups, List.mem_filter] at hm
      simp at hm
    · apply nodup_eraseDups_aux k
      have := List.length_filter_le (fun b => !b == a) as
      simp only [List.length_cons] at h
      omega

theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux l.length l (Nat.le_refl _)

theorem rangeSum_mem_allConsecSums {n : Nat} {π : Nat → Nat} {u d : Nat} (h : u + d < n) :
    rangeSum π u (d + 1) ∈ allConsecSums n π := by
  unfold allConsecSums
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨u, by omega, d, by omega, ?_⟩
  unfold segSum
  have : u + d + 1 - u = d + 1 := by omega
  rw [this]

/-! ### The first snake column -/

theorem snake_col0 (q m off r : Nat) (hr : r < q) (hm : 1 ≤ m) :
    snake q m off (off + r) = if r % 2 = 0 then off + r * m + 1 else off + (r + 1) * m := by
  have hqm : q ≤ q * m := Nat.le_mul_of_pos_right q (by omega)
  unfold snake
  have h1 : ¬ (off + r < off) := by omega
  have h2 : off + r < off + q * m := by omega
  have hk : off + r - off = r := by omega
  rw [ite_eq_right h1, ite_eq_left h2, hk, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  split <;> omega

/-- Even rows: value + h = m*(r+1+t). -/
theorem snake_col0_even (q m off h t r : Nat) (hm : m = 2 * h + 1) (hoff : off = t * m + h)
    (hr : r < q) (hpar : r % 2 = 0) : snake q m off (off + r) + h = m * (r + 1 + t) := by
  rw [snake_col0 q m off r hr (by omega), ite_eq_left hpar, hoff]
  have e1 : m * (r + 1 + t) = r * m + m + t * m := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm m r, Nat.mul_comm m t]
  omega

/-- Odd rows: value = m*(r+1+t) + h. -/
theorem snake_col0_odd (q m off h t r : Nat) (hm : m = 2 * h + 1) (hoff : off = t * m + h)
    (hr : r < q) (hpar : r % 2 = 1) : snake q m off (off + r) = m * (r + 1 + t) + h := by
  rw [snake_col0 q m off r hr (by omega), ite_eq_right (by omega), hoff]
  have e1 : m * (r + 1 + t) = (r + 1) * m + t * m := by
    rw [Nat.mul_add, Nat.mul_comm m (r + 1), Nat.mul_comm m t]
  omega

/-! ### Parity counts in a run of rows -/

def evC (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evC r k + (if (r + k) % 2 = 0 then 1 else 0)

def odC (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => odC r k + (if (r + k) % 2 = 1 then 1 else 0)

theorem evC_eq (r k : Nat) : evC r k = (k + 1 - r % 2) / 2 := by
  induction k with
  | zero => simp [evC] <;> omega
  | succ k ih => simp only [evC, ih]; split <;> omega

theorem odC_eq (r k : Nat) : odC r k = (k + r % 2) / 2 := by
  induction k with
  | zero => simp [odC] <;> omega
  | succ k ih => simp only [odC, ih]; split <;> omega

/-! ### Run sums in the first column -/

/-- For rows r1 .. r1+len-1 of column 0:
    snakeSum + h*evens = m * (sum of (r+1+t)) + h*odds. -/
theorem col0_run (q m off h t r1 : Nat) (hm : m = 2 * h + 1) (hoff : off = t * m + h) :
    ∀ len, r1 + len ≤ q →
      rangeSum (snake q m off) (off + r1) len + h * evC r1 len =
        m * rangeSum (fun i => i + 1 + t) r1 len + h * odC r1 len := by
  intro len
  induction len with
  | zero => intro _; simp [rangeSum, evC, odC]
  | succ len ih =>
    intro hlen
    have ih' := ih (by omega)
    have hr : r1 + len < q := by omega
    have hidx : off + r1 + len = off + (r1 + len) := by omega
    simp only [rangeSum, evC, odC, hidx]
    rw [Nat.mul_add m]
    by_cases hpar : (r1 + len) % 2 = 0
    · have hv := snake_col0_even q m off h t (r1 + len) hm hoff hr hpar
      rw [ite_eq_left hpar, ite_eq_right (by omega)]
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero] at hv ih' ⊢
      omega
    · have hpar1 : (r1 + len) % 2 = 1 := by omega
      have hv := snake_col0_odd q m off h t (r1 + len) hm hoff hr hpar1
      rw [ite_eq_right hpar, ite_eq_left hpar1]
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero] at hv ih' ⊢
      omega

/-- Rounding recovers the identity run sum from the snake run sum. -/
theorem decode (s T E O h m : Nat) (hm : m = 2 * h + 1) (heq : s + h * E = m * T + h * O)
    (hEO : E ≤ O + 1) (hOE : O ≤ E + 1) : (s + h) / m = T := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm T m]
    rcases (by omega : O = E ∨ O = E + 1 ∨ E = O + 1) with h1 | h1 | h1
    · subst h1; omega
    · subst h1; rw [Nat.mul_add h, Nat.mul_one] at heq; omega
    · subst h1; rw [Nat.mul_add h, Nat.mul_one] at heq; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm T m]
    rcases (by omega : O = E ∨ O = E + 1 ∨ E = O + 1) with h1 | h1 | h1
    · subst h1; omega
    · subst h1; rw [Nat.mul_add h, Nat.mul_one] at heq; omega
    · subst h1; rw [Nat.mul_add h, Nat.mul_one] at heq; omega

/-! ### Main theorem -/

/-- **agent_13's split snake has at least as many distinct consecutive sums as the run
    (1+t, ..., q+t).** Hypotheses are exactly the shape agent_13's selector produces:
    m = 2h+1 odd, off = t*m + h, and the grid fits inside the first n positions. -/
theorem snake_ge_run (n q m off h t : Nat) (hm : m = 2 * h + 1) (hoff : off = t * m + h)
    (hn : off + q * m ≤ n) :
    distinctSumCount q (fun i => i + 1 + t) ≤ distinctSumCount n (snake q m off) := by
  have hqm : q ≤ q * m := Nat.le_mul_of_pos_right q (by omega)
  let g : Nat → Nat := fun s => (s + h) / m
  have hsub : ∀ T ∈ (allConsecSums q (fun i => i + 1 + t)).eraseDups,
      T ∈ ((allConsecSums n (snake q m off)).eraseDups).map g := by
    intro T hT
    rw [List.mem_eraseDups] at hT
    unfold allConsecSums at hT
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hT
    obtain ⟨u, hu, d, hd, rfl⟩ := hT
    have hseg : segSum (fun i => i + 1 + t) u (u + d) = rangeSum (fun i => i + 1 + t) u (d + 1) := by
      unfold segSum
      have : u + d + 1 - u = d + 1 := by omega
      rw [this]
    rw [hseg]
    refine List.mem_map.mpr ⟨rangeSum (snake q m off) (off + u) (d + 1), ?_, ?_⟩
    · rw [List.mem_eraseDups]
      exact rangeSum_mem_allConsecSums (by omega)
    · have hrun := col0_run q m off h t u hm hoff (d + 1) (by omega)
      have hE := evC_eq u (d + 1)
      have hO := odC_eq u (d + 1)
      exact decode _ _ _ _ h m hm hrun (by omega) (by omega)
  have hle := length_le_of_nodup_subset (nodup_eraseDups _) hsub
  rw [List.length_map] at hle
  exact hle

/-- t = 0 case: the snake has at least as many distinct sums as the identity on q elements. -/
theorem snake_ge_identity (n q m off h : Nat) (hm : m = 2 * h + 1) (hoff : off = h)
    (hn : off + q * m ≤ n) :
    distinctSumCount q (fun i => i + 1) ≤ distinctSumCount n (snake q m off) := by
  have := snake_ge_run n q m off h 0 hm (by rw [hoff, Nat.zero_mul, Nat.zero_add]) hn
  simpa using this

end SnakeLB

#print axioms SnakeLB.snake_ge_run
#print axioms SnakeLB.snake_ge_identity

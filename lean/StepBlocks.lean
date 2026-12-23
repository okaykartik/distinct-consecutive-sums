/-
StepBlocks.lean — an even block in B steps loses at most n^2/(48 B^2) crossing runs
against the fully sorted block.

Core Lean 4 only (no Mathlib).  Compile with:  lean StepBlocks.lean

Setting (see CrossingRuns.lean and synthesis/crossing_runs.md).  The odd values come in pairs
of sum q, so a crossing run with an even sum is worth q*(i+1) plus a prefix sum v of the even
block.  `col q I T v` is the number of i < I with q*(i+1) + v > T.

Proved here:
  * `col_eq`          col q I T v = I - (T - v)/q
  * `col_step`        if v' <= v + d then q * col v' <= q * col v + d + q
  * `six_shortfall`   6 * sum_{t<s} t(s-t) <= s^3
  * `block_bound`     one step of s columns whose prefix sums fall short by at most t(s-t) + s
                      loses at most (s^3 + 6 s^2 + 6 q s)/(6q) crossing runs
  * `steps_bound`     B such steps lose at most B (s^3 + 6 s^2 + 6 q s)/(6q)
  * `sorted_prefix`, `snake_even`, `snake_shortfall`
                      a snake step (pairs of one sum, high value first) of the values
                      2M, 2M-2, ..., falls short of the sorted step by at most t(s-t)

With m = B s even values and q = 2m = n the loss is at most
    B s^3 / (12 m) + O(m) = m^2/(12 B^2) + O(m) = n^2/(48 B^2) + O(n).
Not in Lean: the assembly of the B snake steps into one list, and the count for the sorted
block itself (n^2/12, by hand in the note).
-/

namespace StepBlocks

def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N+1 => cnt p N + (if p N then 1 else 0)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumTo f k + f k

theorem cnt_thr (a : Nat) : ∀ I, cnt (fun i => decide (a ≤ i)) I = I - a := by
  intro I
  induction I with
  | zero => simp [cnt]
  | succ I ih =>
    simp only [cnt, ih]
    by_cases h : a ≤ I <;> simp [h] <;> omega

/-- Number of i < I with q*(i+1) + v > T. -/
def col (q I T v : Nat) : Nat := cnt (fun i => decide (T < q * (i+1) + v)) I

theorem col_eq (q I T v : Nat) (hq : 0 < q) : col q I T v = I - (T - v) / q := by
  unfold col
  have : (fun i => decide (T < q * (i+1) + v)) = (fun i => decide ((T - v) / q ≤ i)) := by
    funext i
    apply decide_eq_decide.2
    have e : (i + 1) * q = q * (i + 1) := Nat.mul_comm _ _
    have h : (T - v) / q < i + 1 ↔ T - v < (i + 1) * q := Nat.div_lt_iff_lt_mul hq
    rw [e] at h
    have hb : 0 < q * (i + 1) := Nat.mul_pos hq (by omega)
    constructor
    · intro h1; have := h.2 (by omega); omega
    · intro h1; have := h.1 (by omega); omega
  rw [this, cnt_thr]

theorem add_div_le (a d q : Nat) (hq : 0 < q) : (a + d) / q ≤ a / q + d / q + 1 := by
  have h1 := Nat.lt_mul_div_succ a hq
  have h2 := Nat.lt_mul_div_succ d hq
  have : (a + d) / q < a / q + d / q + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]
    have e : q * (a / q + d / q + 2) = q * (a / q + 1) + q * (d / q + 1) := by
      simp only [Nat.mul_add]; omega
    omega
  omega

theorem col_step (q I T v v' d : Nat) (hq : 0 < q) (h : v' ≤ v + d) :
    q * col q I T v' ≤ q * col q I T v + d + q := by
  rw [col_eq _ _ _ _ hq, col_eq _ _ _ _ hq]
  have h1 : (T - v) / q ≤ ((T - v') + d) / q := Nat.div_le_div_right (by omega)
  have h2 := add_div_le (T - v') d q hq
  have h3 : I - (T - v') / q ≤ (I - (T - v) / q) + d / q + 1 := by
    generalize (T - v) / q = x at *
    generalize (T - v') / q = x' at *
    generalize (T - v' + d) / q = y at *
    generalize d / q = dq at *
    omega
  have h4 := Nat.mul_le_mul_left q h3
  have h5 : q * (d / q) ≤ d := Nat.mul_div_le d q
  simp only [Nat.mul_add, Nat.mul_one] at h4
  omega

/-! ### Sums -/

theorem sumTo_le_add (f g e : Nat → Nat) : ∀ k, (∀ i, i < k → f i ≤ g i + e i) →
    sumTo f k ≤ sumTo g k + sumTo e k := by
  intro k
  induction k with
  | zero => intro _; simp [sumTo]
  | succ k ih =>
    intro h
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_mul (c : Nat) (f : Nat → Nat) : ∀ k, c * sumTo f k = sumTo (fun i => c * f i) k := by
  intro k
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, Nat.mul_add, ih]

theorem sumTo_add_const (e : Nat → Nat) (c : Nat) : ∀ k,
    sumTo (fun t => e t + c) k = sumTo e k + k * c := by
  intro k
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih, Nat.add_mul]; omega

theorem two_sum_id : ∀ k, 2 * sumTo (fun t => t) k + k = k * k := by
  intro k
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega

theorem six_sum_sq : ∀ k, 6 * sumTo (fun t => t * t) k + 3 * (k * k) = 2 * (k * (k * k)) + k := by
  intro k
  induction k with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega

theorem shortfall_split (s : Nat) : ∀ k, k ≤ s + 1 →
    sumTo (fun t => t * (s - t)) k + sumTo (fun t => t * t) k = s * sumTo (fun t => t) k := by
  intro k
  induction k with
  | zero => intro _; simp [sumTo]
  | succ k ih =>
    intro hk
    have := ih (by omega)
    have e : k * (s - k) + k * k = s * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    simp only [sumTo, Nat.mul_add]; omega

/-- 6 * sum_{t<s} t (s - t) ≤ s^3  (it equals s^3 - s). -/
theorem six_shortfall (s : Nat) : 6 * sumTo (fun t => t * (s - t)) s ≤ s * (s * s) := by
  have a := shortfall_split s s (by omega)
  have b := two_sum_id s
  have c := six_sum_sq s
  have d : s * (2 * sumTo (fun t => t) s + s) = s * (s * s) := by rw [b]
  rw [Nat.mul_add, Nat.mul_left_comm] at d
  omega

/-! ### One step, then B steps -/

theorem block_bound (q I T s : Nat) (hq : 0 < q) (v vs : Nat → Nat)
    (h : ∀ t, t < s → vs t ≤ v t + (t * (s - t) + s)) :
    6 * (q * sumTo (fun t => col q I T (vs t)) s)
      ≤ 6 * (q * sumTo (fun t => col q I T (v t)) s) + (s * (s * s) + 6 * (s * s) + 6 * (s * q)) := by
  rw [sumTo_mul q, sumTo_mul q]
  have key := sumTo_le_add (fun t => q * col q I T (vs t)) (fun t => q * col q I T (v t))
    (fun t => t * (s - t) + (s + q)) s (fun t ht => by
      have := col_step q I T (v t) (vs t) (t * (s - t) + s) hq (h t ht)
      omega)
  rw [sumTo_add_const] at key
  have := six_shortfall s
  simp only [Nat.mul_add] at *
  omega

theorem steps_bound (q I T s : Nat) (hq : 0 < q) (V Vs : Nat → Nat) : ∀ B,
    (∀ b, b < B → ∀ t, t < s → Vs (b * s + t) ≤ V (b * s + t) + (t * (s - t) + s)) →
    6 * (q * sumTo (fun b => sumTo (fun t => col q I T (Vs (b * s + t))) s) B)
      ≤ 6 * (q * sumTo (fun b => sumTo (fun t => col q I T (V (b * s + t))) s) B)
        + B * (s * (s * s) + 6 * (s * s) + 6 * (s * q)) := by
  intro B
  induction B with
  | zero => intro _; simp [sumTo]
  | succ B ih =>
    intro h
    have h1 := ih (fun b hb => h b (by omega))
    have h2 := block_bound q I T s hq (fun t => V (B * s + t)) (fun t => Vs (B * s + t)) (h B (by omega))
    simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.one_mul] at *
    omega

/-! ### A snake step against the sorted step -/

/-- The sorted step: 2M, 2M-2, ...; its first t values sum to t(2M+1-t). -/
theorem sorted_prefix (M : Nat) : ∀ t, t ≤ M + 1 →
    sumTo (fun u => 2 * (M - u)) t + t * t = t * (2 * M + 1) := by
  intro t
  induction t with
  | zero => intro _; simp [sumTo]
  | succ t ih =>
    intro ht
    have := ih (by omega)
    simp only [sumTo, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
    have e : 2 * (M - t) + 2 * t = 2 * M := by omega
    omega

/-- The snake step of s values below 2M: high, low, next high, next low, ... -/
def snakeVal (M s t : Nat) : Nat := if t % 2 = 0 then 2 * (M - t / 2) else 2 * (M - s + 1 + t / 2)

theorem snakeVal_even (M s r : Nat) : snakeVal M s (2 * r) = 2 * (M - r) := by
  have p0 : (2 * r) % 2 = 0 := by omega
  have d0 : (2 * r) / 2 = r := by omega
  simp [snakeVal, p0, d0]

theorem snakeVal_odd (M s r : Nat) : snakeVal M s (2 * r + 1) = 2 * (M - s + 1 + r) := by
  have d1 : (2 * r + 1) / 2 = r := by omega
  simp [snakeVal, d1]

theorem snake_even (M s : Nat) (hs : s ≤ M) : ∀ r, 2 * r ≤ s →
    sumTo (snakeVal M s) (2 * r) + 2 * (r * s) = r * (4 * M + 2) := by
  intro r
  induction r with
  | zero => intro _; simp [sumTo]
  | succ r ih =>
    intro hr
    have := ih (by omega)
    have e : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [e]
    simp only [sumTo, snakeVal_even, snakeVal_odd, Nat.add_mul, Nat.one_mul]
    omega

/-- A snake step falls short of the sorted step by at most t (s - t). -/
theorem snake_shortfall (M s : Nat) (hs : s ≤ M) (t : Nat) (ht : t ≤ s) :
    sumTo (fun u => 2 * (M - u)) t ≤ sumTo (snakeVal M s) t + t * (s - t) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, s = 2 * r + c := ⟨s - 2 * r, by omega⟩
    have a := sorted_prefix M (2 * r) (by omega)
    have b := snake_even M (2 * r + c) hs r (by omega)
    have e : 2 * r + c - 2 * r = c := by omega
    have e1 : 2 * r * (2 * r) = 4 * (r * r) := by grind
    have e2 : 2 * r * (2 * M + 1) = 4 * (r * M) + 2 * r := by grind
    have e3 : r * (2 * r + c) = 2 * (r * r) + r * c := by grind
    have e4 : r * (4 * M + 2) = 4 * (r * M) + 2 * r := by grind
    have e5 : 2 * r * c = 2 * (r * c) := by grind
    rw [e, e5]
    rw [e1, e2] at a
    rw [e3, e4] at b
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, s = 2 * r + 1 + c := ⟨s - (2 * r + 1), by omega⟩
    have a := sorted_prefix M (2 * r) (by omega)
    have b := snake_even M (2 * r + 1 + c) hs r (by omega)
    have e : 2 * r + 1 + c - (2 * r + 1) = c := by omega
    have e1 : 2 * r * (2 * r) = 4 * (r * r) := by grind
    have e2 : 2 * r * (2 * M + 1) = 4 * (r * M) + 2 * r := by grind
    have e3 : r * (2 * r + 1 + c) = 2 * (r * r) + r + r * c := by grind
    have e4 : r * (4 * M + 2) = 4 * (r * M) + 2 * r := by grind
    have e5 : (2 * r + 1) * c = 2 * (r * c) + c := by grind
    rw [e, e5]
    rw [e1, e2] at a
    rw [e3, e4] at b
    simp only [sumTo, snakeVal_even]
    omega

end StepBlocks

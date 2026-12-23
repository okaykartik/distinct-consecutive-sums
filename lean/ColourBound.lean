/-!
# One colour holds at most the keeping steps, half the moving steps, and the start

`WORKING_THEORY.md` §4an, claim FAM-130.  A list of colours is the colours of the points in order.  A step keeps the
colour or moves it.  A colour cannot be entered by a moving step twice running, since it has to be left in between.
So the number of points of one colour `a` is at most `keep + (mov + 1)/2 + 1`.

For the prefix sums of a list of values modulo `q`, the keeping steps are exactly the values divisible by `q`
(`keep_cols`), which gives the bound for arrangements (`colour_bound`): with `n/q` multiples of `q` among `n` values
the share of one colour tends to `1/q + (1 - 1/q)/2 = (q + 1)/(2q)`.

Core Lean only; no `sorry`.
-/
namespace ColourBound

/-- the number of points of colour `a` -/
def cnt (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: t => (if x = a then 1 else 0) + cnt a t

/-- moving steps that arrive at `a` -/
def arr (a : Nat) : List Nat → Nat
  | x :: y :: t => (if y = a ∧ x ≠ a then 1 else 0) + arr a (y :: t)
  | _ => 0

/-- keeping steps taken at `a` -/
def karr (a : Nat) : List Nat → Nat
  | x :: y :: t => (if y = a ∧ x = a then 1 else 0) + karr a (y :: t)
  | _ => 0

/-- all moving steps -/
def mov : List Nat → Nat
  | x :: y :: t => (if x ≠ y then 1 else 0) + mov (y :: t)
  | _ => 0

/-- all keeping steps -/
def keep : List Nat → Nat
  | x :: y :: t => (if x = y then 1 else 0) + keep (y :: t)
  | _ => 0

/-- A colour is not entered twice running: twice the moving arrivals at `a` is at most the moving steps, plus one
    if the list does not start at `a`. -/
theorem arr_le (a : Nat) : ∀ (l : List Nat) (x : Nat),
    (x = a → 2 * arr a (x :: l) ≤ mov (x :: l)) ∧ (x ≠ a → 2 * arr a (x :: l) ≤ mov (x :: l) + 1) := by
  intro l
  induction l with
  | nil => intro x; simp [arr, mov]
  | cons y t ih =>
    intro x
    have h := ih y
    by_cases hx : x = a <;> by_cases hy : y = a
    · subst hx; subst hy
      have h1 := h.1 rfl
      simp only [arr, mov] at *
      simp
      omega
    · subst hx
      have h2 := h.2 hy
      have hxy : x ≠ y := fun e => hy (e ▸ rfl)
      simp only [arr, mov] at *
      simp [hy, hxy]
      omega
    · subst hy
      have h1 := h.1 rfl
      simp only [arr, mov] at *
      simp [hx]
      omega
    · have h2 := h.2 hy
      simp only [arr, mov] at *
      simp [hx, hy]
      by_cases hxy : x = y <;> simp [hxy] <;> omega

/-- The points of colour `a` are the start (if it is `a`), the moving arrivals and the keeping steps at `a`. -/
theorem cnt_split (a : Nat) : ∀ (l : List Nat) (x : Nat),
    cnt a (x :: l) = (if x = a then 1 else 0) + arr a (x :: l) + karr a (x :: l) := by
  intro l
  induction l with
  | nil => intro x; simp [cnt, arr, karr]
  | cons y t ih =>
    intro x
    have h := ih y
    simp only [cnt, arr, karr] at *
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at * <;> omega

/-- The keeping steps at `a` are among the keeping steps. -/
theorem karr_le (a : Nat) : ∀ (l : List Nat) (x : Nat), karr a (x :: l) ≤ keep (x :: l) := by
  intro l
  induction l with
  | nil => intro x; simp [karr, keep]
  | cons y t ih =>
    intro x
    have h := ih y
    simp only [karr, keep] at *
    by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hxy : x = y <;> simp [hx, hy, hxy] at * <;> omega

/-- **The bound.**  Twice the points of one colour is at most twice the keeping steps, the moving steps, and three:
    `cnt ≤ keep + (mov + 1)/2 + 1`. -/
theorem one_colour (a x : Nat) (l : List Nat) : 2 * cnt a (x :: l) ≤ 2 * keep (x :: l) + mov (x :: l) + 3 := by
  have h1 := cnt_split a l x
  have h2 := karr_le a l x
  have h3 := arr_le a l x
  by_cases hx : x = a
  · subst hx
    have := h3.1 rfl
    simp at h1
    omega
  · have := h3.2 hx
    simp [hx] at h1
    omega

/-! ### Prefix sums modulo q -/

/-- the colours of the prefix sums of `vs`, started from the sum `p` -/
def cols (q : Nat) : Nat → List Nat → List Nat
  | p, [] => [p % q]
  | p, v :: t => (p % q) :: cols q (p + v) t

/-- the values divisible by `q` -/
def zeros (q : Nat) : List Nat → Nat
  | [] => 0
  | v :: t => (if v % q = 0 then 1 else 0) + zeros q t

theorem cols_head (q p : Nat) (vs : List Nat) : ∃ t, cols q p vs = (p % q) :: t := by
  cases vs with
  | nil => exact ⟨[], rfl⟩
  | cons v t => exact ⟨cols q (p + v) t, rfl⟩

/-- A value keeps the colour exactly when it is divisible by `q`. -/
theorem keeps_iff (p v q : Nat) : (p + v) % q = p % q ↔ v % q = 0 := by
  constructor
  · intro h
    have := Nat.sub_mod_eq_zero_of_mod_eq h
    simpa using this
  · intro h
    rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod]

/-- The keeping steps of the colour list are the values divisible by `q`; the moving steps are the others. -/
theorem keep_cols (q : Nat) : ∀ (vs : List Nat) (p : Nat),
    keep (cols q p vs) = zeros q vs ∧ keep (cols q p vs) + mov (cols q p vs) = vs.length := by
  intro vs
  induction vs with
  | nil => intro p; simp [cols, keep, mov, zeros]
  | cons v t ih =>
    intro p
    obtain ⟨u, hu⟩ := cols_head q (p + v) t
    have h := ih (p + v)
    have hk := keeps_iff p v q
    simp only [cols, zeros, List.length_cons]
    rw [hu] at h ⊢
    simp only [keep, mov]
    by_cases hv : v % q = 0
    · have e : (p + v) % q = p % q := hk.2 hv
      simp [hv, e] at *
      omega
    · have e : ¬ (p % q = (p + v) % q) := fun e => hv (hk.1 e.symm)
      simp [hv, e] at *
      omega

/-- **For an arrangement.**  Among the prefix sums of `vs` modulo `q` (one more than the number of values), the points
    of any one colour `a` number at most `Z + (M + 1)/2 + 1`, where `Z` values are divisible by `q` and `M` are not:
    `2·cnt ≤ 2Z + M + 3` with `Z + M` the number of values. -/
theorem colour_bound (q a : Nat) (vs : List Nat) :
    2 * cnt a (cols q 0 vs) ≤ 2 * zeros q vs + (vs.length - zeros q vs) + 3 := by
  obtain ⟨u, hu⟩ := cols_head q 0 vs
  have h := keep_cols q vs 0
  have b := one_colour a (0 % q) u
  rw [← hu] at b
  omega

/-- With n = q·m values of which m are divisible by q: 2·cnt ≤ 2m + (q − 1)m + 3 = (q + 1)m + 3, so the share of one
    colour among the n + 1 points is at most ((q + 1)m + 3)/(2(qm + 1)), which tends to (q + 1)/(2q). -/
theorem colour_bound_share (q a m : Nat) (vs : List Nat) (hl : vs.length = q * m) (hz : zeros q vs = m) :
    2 * cnt a (cols q 0 vs) ≤ (q + 1) * m + 3 := by
  have h := colour_bound q a vs
  rw [hl, hz] at h
  have e : (q + 1) * m = q * m + m := by rw [Nat.add_mul, Nat.one_mul]
  have le : m ≤ q * m := by
    cases q with
    | zero =>
      have h0 : vs.length = 0 := by simpa using hl
      have hv : vs = [] := List.eq_nil_of_length_eq_zero h0
      subst hv
      have : zeros 0 [] = 0 := rfl
      omega
    | succ k => rw [Nat.succ_mul]; omega
  omega

/-! ### The same, step by step and for the arrangements of 1 … n -/

/-- Step 1, in one line: two moving arrivals at `a` cannot be consecutive steps.  If the step into `y` arrives at `a`
    (so `y = a`), the next step cannot also arrive at `a` by moving, because it would have to start away from `a`. -/
theorem no_double_entry (a x y z : Nat) : ¬ ((y = a ∧ x ≠ a) ∧ (z = a ∧ y ≠ a)) := by
  intro h; exact h.2.2 h.1.1

/-- Step 2: every step either keeps or moves, so `keep + mov` is the number of steps. -/
theorem keep_add_mov : ∀ (l : List Nat) (x : Nat), keep (x :: l) + mov (x :: l) = l.length := by
  intro l
  induction l with
  | nil => intro x; simp [keep, mov]
  | cons y t ih =>
    intro x
    have h := ih y
    simp only [keep, mov, List.length_cons] at *
    by_cases hxy : x = y <;> simp [hxy] <;> omega

/-- Step 3: the count of one colour, in terms of the number of steps `N` and the keeping steps `K`:
    `2·cnt ≤ N + K + 3`, that is `cnt ≤ K + (N − K + 1)/2 + 1`. -/
theorem one_colour_steps (a x : Nat) (l : List Nat) : 2 * cnt a (x :: l) ≤ l.length + keep (x :: l) + 3 := by
  have h1 := one_colour a x l
  have h2 := keep_add_mov l x
  omega

/-- The multiples of `q` are the same whatever the order of the values. -/
theorem zeros_perm (q : Nat) {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : zeros q l₁ = zeros q l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [zeros, ih]
  | swap x y l => simp only [zeros]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Among 1, …, n the multiples of `q` number at most n/q: `q` times their number is at most `n`. -/
theorem zeros_range (q : Nat) : ∀ n, q * zeros q (List.range' 1 n) ≤ n := by
  intro n
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have e : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat]; simp [Nat.add_comm]
    have app : ∀ (l₁ l₂ : List Nat), zeros q (l₁ ++ l₂) = zeros q l₁ + zeros q l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [zeros]
      | cons v t ih' => simp only [List.cons_append, zeros, ih']; omega
    rw [e, app]
    simp only [zeros]
    by_cases hd : (n + 1) % q = 0
    · -- q divides n + 1 and q * Z ≤ n, with q * Z a multiple of q below n + 1: so q * Z ≤ n + 1 - q
      simp [hd]
      have hdvd : q ∣ n + 1 := Nat.dvd_of_mod_eq_zero hd
      obtain ⟨k, hk⟩ := hdvd
      have hz : zeros q (List.range' 1 n) < k := by
        apply Nat.lt_of_mul_lt_mul_left (a := q)
        omega
      have : q * (zeros q (List.range' 1 n) + 1) ≤ q * k := Nat.mul_le_mul_left q hz
      rw [Nat.mul_add, Nat.mul_one] at this ⊢
      omega
    · simp [hd]; omega

/-- **The explicit bound for an arrangement of 1 … n.**  Let `vs` be any ordering of 1, …, n and colour its n + 1
    prefix sums by their residue modulo `q`.  For every colour `a`,

        2q · (points of colour a) ≤ (q + 1) · n + 3q.

    Dividing by 2q(n + 1): the share of one colour is at most (q + 1)/(2q) + (2q − 1)/(2q(n + 1)), which tends to
    (q + 1)/(2q). -/
theorem colour_share_explicit (q a n : Nat) (vs : List Nat) (hp : vs.Perm (List.range' 1 n)) :
    q * (2 * cnt a (cols q 0 vs)) ≤ (q + 1) * n + 3 * q := by
  have hlen : vs.length = n := by rw [hp.length_eq]; simp
  have hz : q * zeros q vs ≤ n := by rw [zeros_perm q hp]; exact zeros_range q n
  have hzl : zeros q vs ≤ vs.length := by
    have : ∀ l : List Nat, zeros q l ≤ l.length := by
      intro l
      induction l with
      | nil => simp [zeros]
      | cons v t ih => simp only [zeros, List.length_cons]; split <;> omega
    exact this vs
  have h := colour_bound q a vs
  rw [hlen] at h hzl
  have h' : 2 * cnt a (cols q 0 vs) ≤ n + zeros q vs + 3 := by omega
  have m := Nat.mul_le_mul_left q h'
  rw [Nat.mul_add, Nat.mul_add] at m
  have e : (q + 1) * n = q * n + n := by rw [Nat.add_mul, Nat.one_mul]
  have c : q * 3 = 3 * q := Nat.mul_comm q 3
  omega

end ColourBound

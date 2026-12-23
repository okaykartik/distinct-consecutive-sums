/-
SizeRules.lean — the arithmetic behind the rules for reading a count (COLLABORATING.md §7, METH-65).

Core Lean 4 only (no Mathlib).  Compile with:  lean SizeRules.lean

Proved here:
  * `second_diff`, `third_diff`
        if D*S(x) = a x^2 + b x + c at the sizes n, n+d, n+2d (one size class), then
        D*(S3 - 2 S2 + S1) = 2 a d^2, so the constant a/D is the second difference over 2 d^2;
        and at a fourth size n+3d the third difference is 0 (the check)
  * `leading_denominator`, `lowest_terms_dvd`, `denominator_factor`
        with D*S(x) = a x^2 + b x + c at three sizes of a class, the denominator of the constant a/D in lowest terms,
        D / gcd(D, a), divides 2 d^2 (METH-79); `period_table` checks it on the stored designs, `tent4_table` has the
        eight constants of the tent with four steps a side (FAM-101), `proper_divisors_420` the step from the four
        tested steps to every proper divisor of 420
  * `three_sizes_unique`
        two quadratic forms that agree at n, n+d, n+2d (d not 0) have the same leading coefficient
  * the snake 1, n, 2, n-1, ... :  `snake_pair`, `snake_pair_shifted`, `snake_run`, `snake_run_shifted`
        a run of 2k values starting at an even place has sum k(n+1), and starting at an odd place k(n+2):
        the runs of even length take only these values
  * the table of constants (closed arithmetic, by `decide`):
        `drop_*`    the drop from a design's good class to its bad class, in 9216ths
        `degree_*`  the shape limit written over a family's degree, and the constant as limit minus loss
        `ladder_*`  the three top constants of the eight-lane staircases are 1/1152 apart

Not in Lean: that any design's count is a quadratic on a size class (FAM-73, counts), the snake's count
n^2/4 + 3n/2 - 1 (it needs the odd-length runs to be distinct), and every shape limit.
-/

namespace SizeRules

/-! ### Three sizes of one class -/

def q (a b c x : Int) : Int := a * (x * x) + b * x + c

theorem second_diff (a b c n d : Int) :
    q a b c (n + 2 * d) - 2 * q a b c (n + d) + q a b c n = 2 * (a * (d * d)) := by
  unfold q; grind

theorem third_diff (a b c n d : Int) :
    q a b c (n + 3 * d) - 3 * q a b c (n + 2 * d) + 3 * q a b c (n + d) - q a b c n = 0 := by
  unfold q; grind

/-- With D * S = q at three sizes: D * (S3 - 2 S2 + S1) = 2 a d^2. -/
theorem three_sizes (D S1 S2 S3 a b c n d : Int)
    (h1 : D * S1 = q a b c n) (h2 : D * S2 = q a b c (n + d)) (h3 : D * S3 = q a b c (n + 2 * d)) :
    D * (S3 - 2 * S2 + S1) = 2 * (a * (d * d)) := by
  have := second_diff a b c n d
  rw [← h1, ← h2, ← h3] at this
  rw [← this]; grind

/-- The fourth size: D * (S4 - 3 S3 + 3 S2 - S1) = 0. -/
theorem fourth_size (D S1 S2 S3 S4 a b c n d : Int)
    (h1 : D * S1 = q a b c n) (h2 : D * S2 = q a b c (n + d)) (h3 : D * S3 = q a b c (n + 2 * d))
    (h4 : D * S4 = q a b c (n + 3 * d)) : D * (S4 - 3 * S3 + 3 * S2 - S1) = 0 := by
  have := third_diff a b c n d
  rw [← h1, ← h2, ← h3, ← h4] at this
  rw [← this]; grind

theorem three_sizes_unique (a b c a' b' c' n d : Int) (hd : d ≠ 0)
    (h1 : q a b c n = q a' b' c' n) (h2 : q a b c (n + d) = q a' b' c' (n + d))
    (h3 : q a b c (n + 2 * d) = q a' b' c' (n + 2 * d)) : a = a' := by
  have e1 := second_diff a b c n d
  have e2 := second_diff a' b' c' n d
  rw [h1, h2, h3, e2] at e1
  have hdd : d * d ≠ 0 := Int.mul_ne_zero hd hd
  have e3 : a' * (d * d) = a * (d * d) := by omega
  exact (Int.eq_of_mul_eq_mul_right hdd e3).symm

/-! ### The denominator of a class constant divides 2 d² (METH-79) -/

/-- If D divides a·e, then D with its common factor with a taken out divides e. -/
theorem lowest_terms_dvd (D a e : Nat) (hD : 0 < D) (h : D ∣ a * e) : D / Nat.gcd D a ∣ e := by
  have hg : 0 < Nat.gcd D a := Nat.gcd_pos_of_pos_left a hD
  have hcop : Nat.Coprime (D / Nat.gcd D a) (a / Nat.gcd D a) := Nat.coprime_div_gcd_div_gcd hg
  have hDg : Nat.gcd D a * (D / Nat.gcd D a) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D a)
  have hag : Nat.gcd D a * (a / Nat.gcd D a) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right D a)
  have h2 : Nat.gcd D a * (D / Nat.gcd D a) ∣ Nat.gcd D a * ((a / Nat.gcd D a) * e) := by
    rw [hDg, ← Nat.mul_assoc, hag]; exact h
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop (Nat.dvd_of_mul_dvd_mul_left hg h2)

/-- A count that is (a x² + b x + c)/D at the three sizes n, n + d, n + 2d of one size class has the constant a/D.
    In lowest terms the denominator of a/D is D / gcd(D, a), and it divides 2 d².  So only the primes of 2d can occur
    in it, each to at most twice its power in d (once more for 2). -/
theorem leading_denominator (D a d : Nat) (hD : 0 < D) (S1 S2 S3 b c n : Int)
    (h1 : (D : Int) * S1 = q a b c n) (h2 : (D : Int) * S2 = q a b c (n + d))
    (h3 : (D : Int) * S3 = q a b c (n + 2 * d)) : D / Nat.gcd D a ∣ 2 * (d * d) := by
  have h := three_sizes D S1 S2 S3 a b c n d h1 h2 h3
  have hdvd : (D : Int) ∣ ((a * (2 * (d * d)) : Nat) : Int) := by
    refine ⟨S3 - 2 * S2 + S1, ?_⟩
    rw [h]; push_cast; grind
  exact lowest_terms_dvd D a (2 * (d * d)) hD (Int.natCast_dvd_natCast.mp hdvd)

/-- Anything that divides the denominator divides 2 d². -/
theorem denominator_factor (D a d p : Nat) (hD : 0 < D) (S1 S2 S3 b c n : Int)
    (h1 : (D : Int) * S1 = q a b c n) (h2 : (D : Int) * S2 = q a b c (n + d))
    (h3 : (D : Int) * S3 = q a b c (n + 2 * d)) (hp : p ∣ D / Nat.gcd D a) : p ∣ 2 * (d * d) :=
  Nat.dvd_trans hp (leading_denominator D a d hD S1 S2 S3 b c n h1 h2 h3)

/-! ### The snake 1, n, 2, n-1, ... -/

/-- The value at place i (from 0): 1, n, 2, n-1, ... -/
def sv (n i : Nat) : Nat := if i % 2 = 0 then i / 2 + 1 else n - i / 2

def run (n : Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => run n s L + sv n (s + L)

theorem snake_pair (n j : Nat) (h : j ≤ n) : sv n (2 * j) + sv n (2 * j + 1) = n + 1 := by
  have a : (2 * j) % 2 = 0 := by omega
  have c : (2 * j) / 2 = j := by omega
  have d : (2 * j + 1) / 2 = j := by omega
  simp [sv, a, c, d]; omega

theorem snake_pair_shifted (n j : Nat) (h : j ≤ n) : sv n (2 * j + 1) + sv n (2 * j + 2) = n + 2 := by
  have a : (2 * j + 2) % 2 = 0 := by omega
  have c : (2 * j + 2) / 2 = j + 1 := by omega
  have d : (2 * j + 1) / 2 = j := by omega
  simp [sv, a, c, d]; omega

/-- A run of 2k values from an even place has sum k(n+1). -/
theorem snake_run (n j : Nat) : ∀ k, j + k ≤ n → run n (2 * j) (2 * k) = k * (n + 1) := by
  intro k
  induction k with
  | zero => intro _; simp [run]
  | succ k ih =>
    intro h
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have p := snake_pair n (j + k) (by omega)
    have e1 : 2 * (j + k) = 2 * j + 2 * k := by omega
    rw [e1] at p
    rw [e]; simp only [run]; rw [ih (by omega), Nat.add_mul]
    have e2 : 2 * j + (2 * k + 1) = 2 * j + 2 * k + 1 := by omega
    rw [e2]; omega

/-- A run of 2k values from an odd place has sum k(n+2). -/
theorem snake_run_shifted (n j : Nat) : ∀ k, j + k ≤ n → run n (2 * j + 1) (2 * k) = k * (n + 2) := by
  intro k
  induction k with
  | zero => intro _; simp [run]
  | succ k ih =>
    intro h
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have p := snake_pair_shifted n (j + k) (by omega)
    have e1 : 2 * (j + k) + 1 = 2 * j + 1 + 2 * k := by omega
    have e2 : 2 * (j + k) + 2 = 2 * j + 1 + (2 * k + 1) := by omega
    rw [e1, e2] at p
    rw [e]; simp only [run]; rw [ih (by omega), Nat.add_mul]
    omega

/-! ### The table of constants -/

-- good class minus bad class, in 9216ths:  x/D - x'/D' = k/9216  is  9216 * (x*D' - x'*D) = k * (D*D')
theorem drop_4717 : 9216 * (4717 * 27648 - 9161 * 13824) = 91 * (13824 * 27648) := by decide
theorem drop_523 : 9216 * (523 * 4608 - 1525 * 1536) = 88 * (1536 * 4608) := by decide
theorem drop_6277 : 9216 * (6277 - 6205) = 36 * 18432 := by decide
theorem drop_agent16 : 9216 * (5663 * 2048 - 607 * 18432) = 100 * (18432 * 2048) := by decide
theorem drop_two_snakes : 9216 * (173 * 64 - 19 * 576) = 32 * (576 * 64) := by decide

-- the shape limit over the family's degree, and the constant as limit minus loss
theorem degree_4717 : 3 * 13824 = 8 * 5184 ∧ 5184 - 467 = 4717 := by decide
theorem degree_523 : 3 * 1536 = 8 * 576 ∧ 576 - 53 = 523 := by decide
theorem degree_6277 : 3 * 18432 = 8 * 6912 ∧ 6912 - 635 = 6277 := by decide
theorem degree_two_snakes : 3 * 576 = 8 * 216 ∧ 216 - 43 = 173 ∧ 3 * 64 = 8 * 24 ∧ 24 - 5 = 19 := by decide
theorem degree_best1 : 13 * 1440 = 32 * 585 ∧ 585 - 82 = 503 := by decide
theorem degree_record : 13 * 1393920 = 32 * 566280 ∧ 566280 - 74117 = 492163 := by decide
theorem degree_tent2 : 41 * 1152 = 96 * 492 ∧ 492 - 181 = 311 := by decide
/-- agent03: the limit 61/171 is not a whole number of 324ths. -/
theorem degree_agent03_fails : ¬ (171 ∣ 61 * 324) := by decide

-- the three top constants of the eight-lane staircases: 503/1440, 223/640, 1001/2880 are 1/1152 apart
theorem ladder_1 : 1152 * (503 * 640 - 223 * 1440) = 1440 * 640 := by decide
theorem ladder_2 : 1152 * (223 * 2880 - 1001 * 640) = 640 * 2880 := by decide

/-- METH-79 on the stored designs with a period: every denominator of a class constant divides 2 d², d = lanes × period.
    In order: 523 (d = 96), 6277 (192), 4717 (576), agent16 (576), the two snakes (48), agent03 (72), best1 (960), the
    stair of snakes (960), the tents with 3, 2 and 1 steps (720, 192, 48), the balanced shape with one step (96); and
    last the tail-reversed 3-phase O_4 on its sizes n = 31680 t, which are not a period (FAM-73). -/
theorem period_table :
    (2 * (96 * 96)) % 1536 = 0 ∧ (2 * (96 * 96)) % 4608 = 0
    ∧ (2 * (192 * 192)) % 18432 = 0
    ∧ (2 * (576 * 576)) % 13824 = 0 ∧ (2 * (576 * 576)) % 27648 = 0
    ∧ (2 * (576 * 576)) % 2048 = 0 ∧ (2 * (576 * 576)) % 4608 = 0 ∧ (2 * (576 * 576)) % 6144 = 0
    ∧ (2 * (576 * 576)) % 18432 = 0
    ∧ (2 * (48 * 48)) % 64 = 0 ∧ (2 * (48 * 48)) % 576 = 0
    ∧ (2 * (72 * 72)) % 324 = 0
    ∧ (2 * (960 * 960)) % 1440 = 0
    ∧ (2 * (960 * 960)) % 230400 = 0 ∧ (2 * (960 * 960)) % 460800 = 0 ∧ (2 * (960 * 960)) % 921600 = 0
    ∧ (2 * (720 * 720)) % 207360 = 0 ∧ (2 * (720 * 720)) % 1036800 = 0
    ∧ (2 * (192 * 192)) % 18 = 0 ∧ (2 * (192 * 192)) % 36864 = 0
    ∧ (2 * (48 * 48)) % 1152 = 0
    ∧ (2 * (96 * 96)) % 4608 = 0
    ∧ (2 * (31680 * 31680)) % 1393920 = 0 := by decide

/-- The tent with four steps a side (FAM-101): d = 16·420 = 6720 and 2 d² = 90316800 = 2¹³·3²·5²·7²; the eight
    constants are numerators over 2 d² (four of them over 2 d²/5); a multiple of 5 adds 2394 to the numerator, a
    multiple of 7 adds 18000 (m odd) or 18900 (m even), a multiple of 35 adds both; odd m has 74250 more than even m;
    these are 19/716800, 5/25088, 3/14336 and 165/200704; and the classes are 420 in all. -/
theorem tent4_table :
    16 * 420 = 6720 ∧ 2 * (6720 * 6720) = 90316800 ∧ 90316800 = 8192 * 9 * 25 * 49 ∧ 5 * 18063360 = 90316800
    ∧ 5 * 4808927 = 24042241 + 2394 ∧ 24060241 = 24042241 + 18000 ∧ 5 * 4812527 = 24042241 + 2394 + 18000
    ∧ 5 * 4794077 = 23967991 + 2394 ∧ 23986891 = 23967991 + 18900 ∧ 5 * 4797857 = 23967991 + 2394 + 18900
    ∧ 24042241 = 23967991 + 74250
    ∧ 2394 * 716800 = 19 * 90316800 ∧ 18000 * 25088 = 5 * 90316800 ∧ 18900 * 14336 = 3 * 90316800
    ∧ 74250 * 200704 = 165 * 90316800
    ∧ 144 + 144 + 36 + 36 + 24 + 24 + 6 + 6 = 420 := by decide

set_option maxRecDepth 20000 in
/-- Every proper divisor of 420 divides 60, 84, 140 or 210: a period below 420 would show at one of these four steps. -/
theorem proper_divisors_420 : ∀ k, k < 420 → 420 % k = 0 → 60 % k = 0 ∨ 84 % k = 0 ∨ 140 % k = 0 ∨ 210 % k = 0 := by
  decide

end SizeRules

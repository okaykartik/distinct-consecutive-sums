/-
ColourCap.lean — the statements of synthesis/colour_cap.md and synthesis/luck_split.md §8–10 that
FlatForm.lean and ClassSplit.lean do not hold (METH-76; for METH-72, METH-75, FAM-95 to FAM-98, CAND-29).

Core Lean 4 only (no Mathlib).  Compile with:  lean ColourCap.lean

`pre v j` is the sum of the first j values; the colour of a prefix sum is its parity.

Proved here:
  1. The kinds of a repeat (METH-72), for any positive values:
     * `same_sum_same_grid`   two runs with one sum are both same-colour runs or both cross runs
     * `link_gives_cross`     an EE run and an OO run with one sum give two different cross runs of
                              one direction with one sum (the pairs lemma)
     * `cross_gives_link_EO`, `cross_gives_link_OE`
                              two different cross runs of one direction with one sum give an EE run
                              and an OO run with one sum: so a link is a repeat on both grids
  2. Two elementary facts about the odd problem (METH-72):
     * `alternation`          among the lengths 1, …, l there are (l + 1)/2 odd and l/2 even: from one
                              start the cross runs outnumber the same-colour runs by 0 or 1
     * `three_run_is_value`, `three_run_large`
                              three odd values from 3 up with sum at most 2n + 1 sum to one of the
                              values 3, 5, …, 2n + 1; so if no three consecutive values repeat a single
                              value, they sum to at least 2n + 3
  3. The count as if every decomposition were perfect (METH-75), in 96ths of n²:
     * `as_if_fixed`          L = 1/16 + 1/32 + L/4 has the one solution L = 1/8
     * `as_if_closes`         1/16 + 1/32 + 1/32 = 1/8, and 1/2 − 1/8 = 3/8; the right side is 1/32
     * `as_if_no_pair`        without the pair: L = 1/12, the right side 1/48
     * `as_if_values`, `as_if_record`, `as_if_386`   11/32, 23/64, 493607/1393920, and the shape
                              loss 81/4000 that 0.386 allows
     * `piled_*`              what n²/32 pairs cost with 2, 3, 4, 7 runs to a sum
  4. The sequences of the collapse test (FAM-98):
     * `lift_left`, `lift_right`   the lift of b has left pairs of one sum K and right pairs b
     * `collapse_counts`      the recursion's 173,238 and the counted 14,873 of 522,753
  5. `six_sizes_12`, `six_sizes_36`   sizes m₀ + 12k or m₀ + 36k, k < 5, pass through every residue
     modulo 5 (the test of FAM-95)
  6. `three_at_bad_sizes`, `three_only_there`, `three_4717`   where 3 divides the right pair sums of
     the decomposition (FAM-97)
  7. The tables as closed arithmetic (by `decide`): `area_*`, `colours_*`, `sum_*` (colour_cap.md §5),
     `odd_drop_*` (FAM-95), `odd_total_*` (FAM-96, FAM-99), `right_parts_*`, `margin_4717` (FAM-97).

  8. `tri_add`, `five_three_split`, `sq_sum`, `ramp_sum`, `denominators_triangular`, `independent_values`:
     T(a + b) = T(a) + T(b) + a b, the sum of d^2 and of d (t - d) in closed form, and eight root denominators as
     a triangular number times a square (denominator_forms.md, METH-77);  `bad_size_split`, `forced_triangle`,
     `class_multiples`: the class fractions of that note;  `as_if_staircases`: the table of CAND-30;
     `as_if_contracts`, `as_if_small_sizes`: any bottom of the as-if count gives 1/32 (ruler_decomp.md, METH-80).
  9. `flats_pay_no_tax`, `second_step_tax`, `working_theory_table`: the arithmetic of the owner's working theory
     (WORKING_THEORY.md, CAND-31); with `as_if_nested_fixed`, `as_if_nested_values`, `as_if_4717_levels`.

Not in Lean: every constant that is a count (they are fitted on three sizes, checked at a fourth and
recounted by sequences/check_sequences.py); the run densities as functions of the sum (the areas
here are their integrals, done by synthesis/shape_density.py in exact fractions); that 1/32 is a
floor for the odd loss; c_odd < 1/2.
-/

namespace ColourCap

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

theorem lt_of_pre_lt (v : Nat → Nat) (hpos : ∀ t, 0 < v t) {a b : Nat} (h : pre v a < pre v b) : a < b := by
  rcases Nat.lt_or_ge a b with h1 | h1
  · exact h1
  · rcases Nat.lt_or_ge b a with h2 | h2
    · have := pre_lt v hpos h2; omega
    · have : a = b := by omega
      rw [this] at h; omega

/-! ### 1. The kinds of a repeat -/

/-- Two runs with one sum lie on one grid: both join two points of one colour, or both join the
    two colours. -/
theorem same_sum_same_grid (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (a b c d : Nat)
    (hab : a < b) (hcd : c < d) (h : pre v b - pre v a = pre v d - pre v c) :
    (pre v a % 2 = pre v b % 2 ↔ pre v c % 2 = pre v d % 2) := by
  have h1 := pre_lt v hpos hab
  have h2 := pre_lt v hpos hcd
  omega

/-- A link: an EE run (k, i) and an OO run (l, j) with one sum.  It gives two different cross runs
    of one direction with one sum (the pairs lemma, ODD-1). -/
theorem link_gives_cross (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (k i l j : Nat)
    (hki : k < i) (hlj : l < j)
    (hk : pre v k % 2 = 0) (hl : pre v l % 2 = 1)
    (heq : pre v i - pre v k = pre v j - pre v l) :
    (k < l ∧ i < j ∧ pre v l - pre v k = pre v j - pre v i) ∨
    (l < k ∧ j < i ∧ pre v k - pre v l = pre v i - pre v j) := by
  have h1 := pre_lt v hpos hki
  have h2 := pre_lt v hpos hlj
  rcases Nat.lt_or_ge k l with hkl | hkl
  · left
    have h3 := pre_lt v hpos hkl
    have h4 : pre v i < pre v j := by omega
    exact ⟨hkl, lt_of_pre_lt v hpos h4, by omega⟩
  · right
    have hne : l ≠ k := by
      intro e; rw [e] at hl; omega
    have hlk : l < k := by omega
    have h3 := pre_lt v hpos hlk
    have h4 : pre v j < pre v i := by omega
    exact ⟨hlk, lt_of_pre_lt v hpos h4, by omega⟩

/-- Conversely, two cross runs (k, l) and (i, j) with the even end first, k < i, and one sum: the
    EE run (k, i) and the OO run (l, j) have one sum. -/
theorem cross_gives_link_EO (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (k l i j : Nat)
    (hkl : k < l) (hij : i < j) (hki : k < i)
    (heq : pre v l - pre v k = pre v j - pre v i) :
    l < j ∧ pre v i - pre v k = pre v j - pre v l := by
  have h1 := pre_lt v hpos hkl
  have h2 := pre_lt v hpos hij
  have h3 := pre_lt v hpos hki
  have h4 : pre v l < pre v j := by omega
  exact ⟨lt_of_pre_lt v hpos h4, by omega⟩

/-- The same with the odd end first: cross runs (l, k) and (j, i), l < j, one sum. -/
theorem cross_gives_link_OE (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (l k j i : Nat)
    (hlk : l < k) (hji : j < i) (hlj : l < j)
    (heq : pre v k - pre v l = pre v i - pre v j) :
    k < i ∧ pre v j - pre v l = pre v i - pre v k := by
  have h1 := pre_lt v hpos hlk
  have h2 := pre_lt v hpos hji
  have h3 := pre_lt v hpos hlj
  have h4 : pre v k < pre v i := by omega
  exact ⟨lt_of_pre_lt v hpos h4, by omega⟩

/-! ### 2. Two elementary facts about the odd problem -/

/-- Among the lengths 1, …, l there are (l + 1)/2 odd ones and l/2 even ones. -/
theorem alternation (l : Nat) : (l + 1) / 2 - l / 2 = l % 2 ∧ l / 2 ≤ (l + 1) / 2 := by omega

/-- Three odd values, each at least 3, with sum at most 2n + 1, sum to one of 3, 5, …, 2n + 1. -/
theorem three_run_is_value (n a b c : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hs : a + b + c ≤ 2 * n + 1) (ha3 : 3 ≤ a) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ a + b + c = 2 * k + 1 :=
  ⟨(a + b + c - 1) / 2, by omega, by omega, by omega⟩

/-- So if the sum of three consecutive values is none of the values, it is at least 2n + 3. -/
theorem three_run_large (n a b c : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (ha3 : 3 ≤ a) (hno : ∀ k, 1 ≤ k → k ≤ n → a + b + c ≠ 2 * k + 1) : 2 * n + 3 ≤ a + b + c := by
  rcases Nat.lt_or_ge (a + b + c) (2 * n + 2) with h | h
  · obtain ⟨k, h1, h2, h3⟩ := three_run_is_value n a b c ha hb hc (by omega) ha3
    exact absurd h3 (hno k h1 h2)
  · omega

/-! ### 3. The count as if every decomposition were perfect, in 96ths of n² -/

/-- L = 1/16 + 1/32 + L/4, times 96·4: the one solution is L = 12/96 = 1/8. -/
theorem as_if_fixed (L : Nat) (h : 4 * L = 4 * 6 + 4 * 3 + L) : L = 12 := by omega

/-- 1/16 + 1/32 + 1/32 = 1/8; a flat object keeps 1/2 − 1/8 = 3/8; the right side is L/4 = 1/32. -/
theorem as_if_closes : 6 + 3 + 3 = 12 ∧ (48 - 12) * 8 = 3 * 96 ∧ 4 * 3 = 12 ∧ 3 * 32 = 96 := by decide

/-- Without the pair: L = 1/16 + L/4 gives L = 8/96 = 1/12, and the right side 2/96 = 1/48. -/
theorem as_if_no_pair (L : Nat) (h : 4 * L = 4 * 6 + L) : L = 8 := by omega
theorem as_if_no_pair_values : 8 * 12 = 96 ∧ 4 * 2 = 8 ∧ 2 * 48 = 96 := by decide

/-- 7/16 − 1/16 − 1/32 = 11/32 and 7/16 − 3/64 − 1/32 = 23/64, in 64ths. -/
theorem as_if_values : (28 - 4 - 2) * 32 = 11 * 64 ∧ 28 - 3 - 2 = 23 := by decide

/-- With the tail-reversed 3-phase O_4's even loss, over 1393920: 7/16 − 3/64 − 7333/1393920 − 1/32. -/
theorem as_if_record : 609840 - 65340 - 7333 - 43560 = 493607 ∧ 16 * 609840 = 7 * 1393920
    ∧ 64 * 65340 = 3 * 1393920 ∧ 32 * 43560 = 1393920 := by decide

/-- 0.386 leaves a shape loss of 7/16 − 1/32 − 386/1000 = 81/4000 = 0.02025. -/
theorem as_if_386 : 1750 - 125 - 1544 = 81 ∧ 16 * 1750 = 7 * 4000 ∧ 32 * 125 = 4000
    ∧ 1000 * 1544 = 386 * 4000 := by decide

/-- n²/32 pairs with k runs to a sum cost n²/(16k): 1/32, 1/48, 1/64, 1/112 for k = 2, 3, 4, 7.
    (k runs on a sum are k(k − 1)/2 pairs and k − 1 lost sums.) -/
theorem piled_cost (k : Nat) : 2 * (k - 1) * k = (k * (k - 1)) * 2 := by
  rw [Nat.mul_comm k (k - 1), Nat.mul_assoc, Nat.mul_comm 2 ((k - 1) * k)]
theorem piled_values : 16 * 2 = 32 ∧ 16 * 3 = 48 ∧ 16 * 4 = 64 ∧ 16 * 7 = 112 := by decide

/-! ### 4. The sequences of the collapse test -/

/-- The lift of b: a 0 = a0, a (2i + 1) = K − a (2i), a (2i + 2) = b i − a (2i + 1). -/
def lift (b : Nat → Int) (K a0 : Int) : Nat → Int
  | 0 => a0
  | n+1 => if n % 2 = 0 then K - lift b K a0 n else b (n / 2) - lift b K a0 n

/-- Its left pairs all have the sum K. -/
theorem lift_left (b : Nat → Int) (K a0 : Int) (i : Nat) :
    lift b K a0 (2 * i) + lift b K a0 (2 * i + 1) = K := by
  have e : lift b K a0 (2 * i + 1) = K - lift b K a0 (2 * i) := by
    show (if (2 * i) % 2 = 0 then K - lift b K a0 (2 * i) else b ((2 * i) / 2) - lift b K a0 (2 * i)) = _
    split
    · rfl
    · omega
  rw [e]; omega

/-- Its right pairs are the sequence b. -/
theorem lift_right (b : Nat → Int) (K a0 : Int) (i : Nat) :
    lift b K a0 (2 * i + 1) + lift b K a0 (2 * i + 2) = b i := by
  have h2 : (2 * i + 1) / 2 = i := by omega
  have e : lift b K a0 (2 * i + 2) = b i - lift b K a0 (2 * i + 1) := by
    show (if (2 * i + 1) % 2 = 0 then K - lift b K a0 (2 * i + 1)
      else b ((2 * i + 1) / 2) - lift b K a0 (2 * i + 1)) = _
    split
    · omega
    · rw [h2]
  rw [e]; omega

/-- The recursion's count of repeats for the lengths 2, 6, 14, …, 1022, and what was counted. -/
theorem collapse_counts :
    0 + 3 + 21 + 105 + 465 + 1953 + 8001 + 32385 + 130305 = 173238 ∧ 1022 * 1023 = 2 * 522753
    ∧ 522753 - 507880 = 14873 ∧ 522753 - 173238 = 349515 ∧ 511 + 6423 + 8194 = 15128 := by decide

/-! ### 5. Six sizes spaced by the period pass through every residue modulo 5 -/

theorem six_sizes_12 (m0 r : Nat) (hr : r < 5) : ∃ k, k < 5 ∧ (m0 + k * 12) % 5 = r :=
  ⟨((r + 5 - m0 % 5) * 3) % 5, by omega, by omega⟩

theorem six_sizes_36 (m0 r : Nat) (hr : r < 5) : ∃ k, k < 5 ∧ (m0 + k * 36) % 5 = r :=
  ⟨(r + 5 - m0 % 5) % 5, by omega, by omega⟩

/-! ### 6. Where 3 divides the right pair sums of the decomposition -/

/-- 523 and 6277: the right pair sums 2n + 10 and 2n − 2 (and 4n + 20 for two pairs) are all
    multiples of 3 when n ≡ 1 (mod 3). -/
theorem three_at_bad_sizes (n : Nat) (h : n % 3 = 1) :
    (2 * n + 10) % 3 = 0 ∧ (2 * n - 2) % 3 = 0 ∧ (4 * n + 20) % 3 = 0 := by omega

/-- and at no other size is 2n − 2 a multiple of 3. -/
theorem three_only_there (n : Nat) (hn : 1 ≤ n) (h : (2 * n - 2) % 3 = 0) : n % 3 = 1 := by omega

/-- 4717: its sum of two right pairs 4n − 12 is a multiple of 3 exactly when 3 divides n. -/
theorem three_4717 (n : Nat) (hn : 3 ≤ n) : (4 * n - 12) % 3 = 0 ↔ n % 3 = 0 := by omega

/-! ### 7. The tables, as closed arithmetic -/

/-- colour_cap.md §5.  The triangle with legs 1/2, 1/2 is 1/8; legs 1/2, 1/4 is 1/16; the two-step
    shape leaves a triangle (legs 3/8, 1/8) and a trapezoid (width 1/8, heights 1/8, 1/4), 3/128
    each, 3/64 together. -/
theorem area_flat : 2 * (2 * 2) = 8 ∧ 2 * (2 * 4) = 16 := by decide
theorem area_two_step : 3 * 128 = 2 * 8 * 8 * 3 ∧ (1 + 2) * 128 = 8 * 8 * 2 * 3 ∧ (3 + 3) * 64 = 3 * 128 := by decide

/-- 9/32 + 1/32 = 10/32 same-colour runs and 6/32 cross runs: five to three; cap 8/32 + 6/32 = 7/16;
    7/16 − 1/16 = 3/8 and 7/16 − 3/64 = 25/64. -/
theorem colours_five_three : 9 + 1 = 10 ∧ 10 * 3 = 6 * 5 ∧ (8 + 6) * 16 = 7 * 32 ∧ (7 - 1) * 8 = 3 * 16
    ∧ 28 - 3 = 25 := by decide

/-- CAND-29's sums over 1393920: the tail-reversed 3-phase O_4, the forced pairs alone, no odd loss, no loss at all. -/
theorem sum_record : 609840 - 65340 - 7333 - 45004 = 492163 ∧ 4 * 11251 = 45004 ∧ 4 * 348480 = 1393920 := by decide
theorem sum_no_odd_loss : 609840 - 65340 - 7333 = 537167 ∧ (609840 - 65340) * 64 = 25 * 1393920 := by decide

/-- FAM-95: the drops of the flat lane designs in the odd problem: 1/72, 7/576, 41/3072. -/
theorem odd_drop_523 : 9 * 47 - 407 = 16 ∧ 16 * 72 = 1152 := by decide
theorem odd_drop_6277 : 9 * 95 - 827 = 28 ∧ 28 * 576 = 7 * 2304 := by decide
theorem odd_drop_4717 : 2 * 1711 - 3299 = 123 ∧ 123 * 3072 = 41 * 9216 := by decide

/-- FAM-96: 1/2 less the left pairing, the right pairing, the shared sums and the odd grid's two
    losses is the count, design by design. -/
theorem odd_total_523 : 64 - 8 - 8 - 0 - 1 - 0 = 47 ∧ 576 - 72 - 88 - 0 - 9 - 0 = 407 := by decide
theorem odd_total_6277 : 128 - 16 - 16 - 0 - 1 - 0 = 95 ∧ 1152 - 144 - 172 - 0 - 9 - 0 = 827 := by decide
theorem odd_total_4717 : 2304 - 288 - 252 - 9 - 32 - 12 = 1711 ∧ 4608 - 576 - 568 - 18 - 125 - 22 = 3299 := by decide
theorem odd_total_two_snakes : (192 - 24 - 24 - 4 - 5 - 3) * 32 = 11 * 384 := by decide
/-- FAM-99: 523 with one odd half reversed keeps 1/2 − 1/16 − 1/16 = 3/8 in the odd problem with nothing lost on the
    odd grid, and 1/2 − 1/16 − 5/72 = 53/144 when 3 divides n/8; its right pairing there is 1/32 + 1/144 + 1/32. -/
theorem odd_total_523_moved : (8 - 1 - 1) * 8 = 3 * 16 ∧ 72 - 9 - 10 = 53 ∧ 9 + 2 + 9 = 2 * 10 := by decide

/-- FAM-97: the right pairing's three parts add up to what it loses. -/
theorem right_parts_523 : 4 + 0 + 4 = 8 ∧ 9 + 4 + 9 = 2 * 11 := by decide
theorem right_parts_6277 : 18 + 7 + 18 = 43 := by decide
theorem right_parts_4717 : 3 + 0 + 4 = 7 ∧ 27 + 8 + 36 = 71 := by decide

/-- FAM-97: 4717's margin in #34 over 523 and 6277: 10/13824 and 37/55296. -/
theorem margin_4717 : 4717 - 9 * 523 = 10 ∧ 4 * 4717 - 3 * 6277 = 37 := by decide

/-! ### 8. The factors of the denominators: the identities behind 1, 2, 3 and 6
    (synthesis/denominator_forms.md; METH-77, FAM-100, CAND-30) -/

/-- The colouring's identity, doubled: T(a + b) = T(a) + T(b) + a·b.  All the runs are the runs inside
    each of two sets of prefix sums plus the runs between them. -/
theorem tri_add (a b : Nat) : (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by grind

/-- 5 : 3, doubled and with t added to avoid a subtraction: T(4t) = C(3t + 1, 2) + C(t, 2) + (3t + 1)·t. -/
theorem five_three_split (t : Nat) :
    (4 * t) * (4 * t + 1) + t = (3 * t + 1) * (3 * t) + t * t + 2 * ((3 * t + 1) * t) := by grind

/-- The sum of the squares 1², …, t². -/
def sqs : Nat → Nat
  | 0 => 0
  | t+1 => sqs t + (t + 1) * (t + 1)

/-- One ramp twice: Σ d² = t(t + 1)(2t + 1)/6, the factor 3. -/
theorem sq_sum (t : Nat) : 6 * sqs t = t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show 6 * (sqs t + (t + 1) * (t + 1)) = (t + 1) * (t + 1 + 1) * (2 * (t + 1) + 1)
    grind

/-- The sum of d·(t − d) for d = 1, …, k. -/
def ramp (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ramp t k + (k + 1) * (t - (k + 1))

theorem ramp_partial (t : Nat) : ∀ k, k ≤ t → 6 * ramp t k + k * (k + 1) * (2 * k + 1) = 3 * t * (k * (k + 1)) := by
  intro k
  induction k with
  | zero => intro _; simp [ramp]
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    obtain ⟨r, rfl⟩ : ∃ r, t = k + 1 + r := ⟨t - (k + 1), by omega⟩
    show 6 * (ramp (k + 1 + r) k + (k + 1) * (k + 1 + r - (k + 1))) + (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
      = 3 * (k + 1 + r) * ((k + 1) * (k + 1 + 1))
    rw [Nat.add_sub_cancel_left]
    grind

/-- Opposite ramps: 6·Σ d(t − d) + t(t + 1)(2t + 1) = 3t·t(t + 1), that is Σ d(t − d) = (t + 1)t(t − 1)/6
    = C(t + 1, 3), the factor 6. -/
theorem ramp_sum (t : Nat) : 6 * ramp t t + t * (t + 1) * (2 * t + 1) = 3 * t * (t * (t + 1)) :=
  ramp_partial t t (Nat.le_refl t)

/-- The root denominators as a triangular number times a square: 13824 = T(3)·48², 1536 = T(3)·16²,
    216 = T(3)·6², 27648 = T(2)·96², 1440 = T(4)·12², 640 = T(4)·8², 2880 = T(9)·8², 1393920 = T(9)·176². -/
theorem denominators_triangular : 13824 = 6 * (48 * 48) ∧ 1536 = 6 * (16 * 16) ∧ 216 = 6 * (6 * 6)
    ∧ 27648 = 3 * (96 * 96) ∧ 1440 = 10 * (12 * 12) ∧ 640 = 10 * (8 * 8) ∧ 2880 = 45 * (8 * 8)
    ∧ 1393920 = 45 * (176 * 176) := by decide

/-- Independent families: (1/2)³/6 = 1/48 and (1/2)³/3 = 1/24 give 1/96 for A with C and 1/24 for C with C; the
    lane designs have 1/2, 1/3 and 5/12 of the first: 1/192, 1/288, 5/1152. -/
theorem independent_values : 8 * 6 = 48 ∧ 8 * 3 = 24 ∧ 2 * 48 = 96 ∧ 2 * 96 = 192 ∧ 3 * 96 = 288
    ∧ 5 * (12 * 96) = 5 * 1152 := by decide

/-- A bad size adds n²/72 pairs.  Over the classes C1–C1, C1–C2, C2–C2 they are 1/288 + 1/144 + 1/288 for 4717 and
    523 (a triangle, a square and a triangle of side n/12) and 1/384 + 5/576 + 1/384 for 6277; in 1152ths: 4 + 8 + 4
    and 3 + 10 + 3, each 16 = 1152/72. -/
theorem bad_size_split : 4 * 288 = 1152 ∧ 8 * 144 = 1152 ∧ 16 * 72 = 1152 ∧ 4 + 8 + 4 = 16
    ∧ 3 * 384 = 1152 ∧ 10 * 576 = 5 * 1152 ∧ 3 + 10 + 3 = 16 ∧ 2 * (12 * 12) = 288 ∧ 12 * 12 = 144 := by decide

/-- B with C and C with C together are the forced triangle 1/32 in each flat lane design: 4717 has 1/72 + 5/288,
    523 has 7/576 + 11/576, 6277 has 19/2304 + 53/2304, 523 with one odd half reversed has 1/288 + 1/36.  Independent
    families would have 1/96 + 1/24 = 5/96. -/
theorem forced_triangle : 4 * 72 = 288 ∧ 32 * (4 + 5) = 288 ∧ 32 * (7 + 11) = 576 ∧ 32 * (19 + 53) = 2304
    ∧ 8 * 36 = 288 ∧ 32 * (1 + 8) = 288 ∧ 4 * 24 = 96 ∧ 1 + 4 = 5 := by decide

/-- The class fractions as multiples of the independent values (A with C over 1/96; C with C over 1/24):
    1/192 = (1/2)(1/96), 1/288 = (1/3)(1/96), 5/1152 = (5/12)(1/96); 5/288 = (5/12)(1/24), 11/576 = (11/24)(1/24),
    53/2304 = (53/96)(1/24), 1/36 = (2/3)(1/24). -/
theorem class_multiples : 2 * 96 = 192 ∧ 3 * 96 = 288 ∧ 5 * (12 * 96) = 5 * 1152
    ∧ 5 * (12 * 24) = 5 * 288 ∧ 11 * (24 * 24) = 11 * 576 ∧ 53 * (96 * 24) = 53 * 2304 ∧ 2 * 36 = 3 * 24 := by decide

/-- The as-if count (METH-75) on the staircases with a flat odd block (CAND-30): ceiling − 1/32 for K = 1 to 6 is
    11/32, 23/64, 313/864, 95/256, 599/1600, 9719/25920.  For K = 6 to 20 the ceilings of the table lie between
    0.4055 and 0.4074 (the least is 1817/4480 at K = 8, the largest 610037/1497600 at K = 20).  0.386 would need a
    ceiling of 0.386 + 1/32 = 0.41725, which is above 0.4074. -/
theorem as_if_staircases :
    3 * 4 - 1 = 11 ∧ 4 * 8 = 32
    ∧ 25 - 2 = 23 ∧ 2 * 32 = 64
    ∧ 85 * 4 - 27 = 313 ∧ 216 * 4 = 864 ∧ 27 * 32 = 864
    ∧ 103 - 8 = 95 ∧ 8 * 32 = 256
    ∧ 649 - 50 = 599 ∧ 50 * 32 = 1600
    ∧ 10529 - 810 = 9719 ∧ 810 * 32 = 25920
    ∧ 4055 * 4480 < 1817 * 10000 ∧ 610037 * 10000 < 4074 * 1497600
    ∧ (386 * 32 + 1000) * 100000 = 41725 * 32000 ∧ 4074 * 100000 < 41725 * 10000 := by decide

/-- Any bottom gives 1/32 (METH-80).  One step of the as-if recursion, L' = 3/32 + L/4, quarters the distance to
    1/8: with L = a/D and L' = a'/D, 8a' − D is a quarter of 8a − D.  So an object k decompositions down that loses
    t of its own n² leaves the flat object above it at 1/8 + (t − 1/8)/4^k. -/
theorem as_if_contracts (D a a' : Int) (h : 32 * a' = 3 * D + 8 * a) : 4 * (8 * a' - D) = 8 * a - D := by omega

/-- Two steps: 16 (8a″ − D) = 8a − D. -/
theorem as_if_contracts_twice (D a a' a'' : Int) (h1 : 32 * a' = 3 * D + 8 * a) (h2 : 32 * a'' = 3 * D + 8 * a') :
    16 * (8 * a'' - D) = 8 * a - D := by omega

/-- The count with the exact small sizes at the bottom (nothing lost up to 20 values, FAM-30): a flat object of 40
    values loses 3·40²/32 = 150, which is 3/32 of 40²; one of 80 values loses 600 + 150 = 750, which is 15/128 of 80²;
    one of 160 values 2400 + 750 = 3150, which is 63/512 of 160².  At 21 values the charge would be 41, and the true
    least loss is 1. -/
theorem as_if_small_sizes : 32 * 150 = 3 * (40 * 40) ∧ 32 * 600 = 3 * (80 * 80) ∧ 128 * 750 = 15 * (80 * 80)
    ∧ 32 * 2400 = 3 * (160 * 160) ∧ 512 * 3150 = 63 * (160 * 160) ∧ 3 * (21 * 21) / 32 = 41 := by decide

/-- The nested count (the owner's correction, 2026-12-15): a level whose shape loses s and whose pair costs p has
    L = s + p + L/4, so 3L = 4(s + p), and the odd loss L/4 is (s + p)/3. -/
theorem as_if_nested_fixed (s p L : Int) (h : 4 * L = 4 * s + 4 * p + L) : 3 * L = 4 * (s + p) := by omega

/-- In 192nds (7/16 = 84, 1/16 = 12, 3/64 = 9, 1/32 = 6): the odd loss (s + 1/32)/3 is 6 (flat), 5 (two-step),
    2 (no shape loss); c = 7/16 − s − odd loss is 66 = 11/32, 70 = 35/96, 82 = 41/96; and 41/96 < 127/288. -/
theorem as_if_nested_values : 3 * 6 = 12 + 6 ∧ 3 * 5 = 9 + 6 ∧ 3 * 2 = 0 + 6 ∧ 84 - 12 - 6 = 66 ∧ 84 - 9 - 5 = 70
    ∧ 84 - 0 - 2 = 82 ∧ 66 * 32 = 11 * 192 ∧ 70 * 96 = 35 * 192 ∧ 82 * 96 = 41 * 192 ∧ 41 * 288 < 127 * 96 := by decide

/-- 4717's luck at every level (ruler_decomp.md §4d).  In 4608ths: the left pairing's 1/16 = 288 and 4717's other
    repeats 1/512 + 1/144 + 1/384 = 9 + 32 + 12 = 53 make a level's charge 341; 4717's own total is 288 + 252 + 53 = 593
    with its right pairing's 7/128 = 252.  L = charge + L/4 gives 3L = 4·341 over 4608, L = 341/3456, and the odd loss
    L/4 = 341/13824, below 4717's 467/13824 and the flat count's 432/13824 = 1/32. -/
theorem as_if_4717_levels : 9 * 512 = 4608 ∧ 32 * 144 = 4608 ∧ 12 * 384 = 4608 ∧ 288 * 16 = 4608 ∧ 252 * 128 = 7 * 4608
    ∧ 9 + 32 + 12 = 53 ∧ 288 + 53 = 341 ∧ 288 + 252 + 53 = 593 ∧ 4 * 341 * 3456 = 3 * (341 * 4608)
    ∧ 4 * 3456 = 13824 ∧ 341 < 432 ∧ 432 < 467 ∧ 32 * 432 = 13824 := by decide

/-! ### 9. The arithmetic of the owner's working theory (WORKING_THEORY.md, CAND-31) -/

/-- M1, the flats pay no tax: cap 3/8 = count + lost to one direction + reached from both, at the bad sizes of 4717
    (27648ths), 523 (4608ths) and 6277 (18432ths) and for 523 with one odd half reversed (144ths: 49 + 5).  The
    good sizes are `degree_4717`, `degree_523`, `degree_6277` in SizeRules.lean. -/
theorem flats_pay_no_tax : 3 * 27648 = 8 * (9161 + 1079 + 128) ∧ 128 * 216 = 27648
    ∧ 3 * 4608 = 8 * (1525 + 183 + 20) ∧ 183 * 1536 = 61 * 4608 ∧ 20 * 1152 = 5 * 4608
    ∧ 3 * 18432 = 8 * (6205 + 635 + 72) ∧ 72 * 256 = 18432
    ∧ 3 * 144 = 8 * (49 + 5) := by decide

/-- M2, the second step is taxed: best1 has 25/64 − 503/1440 − 11/320 = 1/144 (2880ths: 1125 − 1006 − 99 = 20); the
    tail-reversed 3-phase O_4 has 25/64 − 492163/1393920 − 45004/1393920 = 7333/1393920; the tail-reversed 3-phase O_4's tax is 7333/21780 of the 1/64 the
    step adds to the cap, and best1's is 4/9 of it. -/
theorem second_step_tax : 25 * 2880 = 64 * 1125 ∧ 503 * 2 = 1006 ∧ 11 * 9 = 99 ∧ 1125 - 1006 - 99 = 20 ∧ 20 * 144 = 2880
    ∧ 25 * 1393920 = 64 * 544500 ∧ 544500 - 492163 - 45004 = 7333 ∧ 7333 * 64 * 21780 = 7333 * 1393920
    ∧ 64 * 9 = 4 * 144 := by decide

/-- WT5 with the measured values, ρ = 45004/1393920 and s = 7333/1393920, and the exact caps 3/8, 25/64, 85/216,
    103/256, 649/1600, 10529/25920.  The value cap(K) − ρ − s(K − 1) rises from K = 1 to 2 (the step adds 1/64 > s),
    falls at 3 (5/1728 < s), is largest at 4 (61/6912 > s, and two steps add 3/256 > 2s), and falls at 5 (21/6400 < s)
    and 6 (76/129600 < s).  At K = 2 it is the tail-reversed 3-phase O_4; at K = 4 it is 493832/1393920, which is 1669/1393920 more. -/
theorem working_theory_table :
    25 * 8 - 3 * 64 = 8 ∧ 7333 * 64 < 1393920
    ∧ 85 * 64 - 25 * 216 = 40 ∧ 40 * 1728 = 5 * (216 * 64) ∧ 5 * 1393920 < 7333 * 1728
    ∧ 103 * 216 - 85 * 256 = 488 ∧ 488 * 6912 = 61 * (256 * 216) ∧ 7333 * 6912 < 61 * 1393920
    ∧ 103 * 64 - 25 * 256 = 192 ∧ 192 * 256 = 3 * (256 * 64) ∧ 2 * 7333 * 256 < 3 * 1393920
    ∧ 649 * 256 - 103 * 1600 = 1344 ∧ 1344 * 6400 = 21 * (1600 * 256) ∧ 21 * 1393920 < 7333 * 6400
    ∧ 10529 * 1600 - 649 * 25920 = 24320 ∧ 24320 * 129600 = 76 * (25920 * 1600) ∧ 76 * 1393920 < 7333 * 129600
    ∧ 3 * 1393920 = 256 * 16335 ∧ 16335 - 2 * 7333 = 1669 ∧ 492163 + 1669 = 493832
    ∧ 493832 * 5 < 2 * 1393920 := by decide

/-! ### 10. The two forms of c set equal (WORKING_THEORY.md §4a) -/

/-- From the left: c = cap − ρ − tax.  From the right: c = cap − tax − (σ + p)/3, with σ the shape loss of a level
    of the right side and p the pair (1/32).  With the same cap and the same tax the two forms are equal exactly
    when 3ρ = σ + p. -/
theorem two_forms_equal (cap tax rho sigma p cL cR : Int) (hL : cL = cap - rho - tax)
    (hR : 3 * cR = 3 * cap - 3 * tax - (sigma + p)) : cL = cR ↔ 3 * rho = sigma + p := by omega

/-- The values of σ = 3ρ − 1/32.  In 1393920ths (1/32 = 43560, 1/16 = 87120): ρ = 1/32 gives σ = 1/16; the tail-reversed 3-phase O_4's
    ρ = 45004 gives σ = 91452 = 7621/116160, which is 4332 = 361/116160 above 1/16, three times its 1444 over 1/32.
    In 13824ths (1/32 = 432, 1/16 = 864): 4717's ρ = 467 gives σ = 969 = 323/4608, 105 = 3·35 above 1/16. -/
theorem two_forms_values : 32 * 43560 = 1393920 ∧ 16 * 87120 = 1393920 ∧ 3 * 43560 - 43560 = 87120
    ∧ 3 * 45004 - 43560 = 91452 ∧ 91452 * 116160 = 7621 * 1393920 ∧ 91452 - 87120 = 4332
    ∧ 4332 * 116160 = 361 * 1393920 ∧ 45004 - 43560 = 1444 ∧ 3 * 1444 = 4332
    ∧ 3 * 467 - 432 = 969 ∧ 969 * 4608 = 323 * 13824 ∧ 969 - 864 = 105 ∧ 105 = 3 * 35 := by decide

/-- The right side inside a #34 design keeps 1/2 − 4ρ of its own n² (its loss L is four times the odd loss ρ).  In
    1393920ths (1/2 = 696960): ρ = 1/32 gives 522720 = 3/8; the tail-reversed 3-phase O_4's ρ = 45004 gives 516944.  Both are below
    127/288 = 614680, the proved lower bound for c_odd: the right side of a #34 design is not a free odd arrangement. -/
theorem right_side_keeps : 2 * 696960 = 1393920 ∧ 696960 - 4 * 43560 = 522720 ∧ 8 * 522720 = 3 * 1393920
    ∧ 696960 - 4 * 45004 = 516944 ∧ 288 * 614680 = 127 * 1393920 ∧ 522720 < 614680 ∧ 516944 < 614680 := by decide

/-! ### 11. The count by colour side (synthesis/two_sides.log, FAM-102) -/

/-- best1, in 1152ths of n² (1/4 = 288): the left reaches A = 224 (7/36) even sums, so it leaves 64 holes; the shape
    accounts for 54 of them (3/64), which leaves 10 that only the right can fill; the right fills B = 2 (1/576); the
    8 it misses are the tax, 1/144.  The right has 36 runs (1/32) but only 9 distinct sums (1/128), and 7 of those
    fall on sums the left already has. -/
theorem tax_two_sides : 4 * 288 = 1152 ∧ 224 * 36 = 7 * 1152 ∧ 288 - 224 = 64 ∧ 54 * 64 = 3 * 1152 ∧ 64 - 54 = 10
    ∧ 2 * 576 = 1152 ∧ 10 - 2 = 8 ∧ 8 * 144 = 1152 ∧ 36 * 32 = 1152 ∧ 9 * 128 = 1152 ∧ 9 - 2 = 7
    ∧ 288 - 224 - 2 = 62 ∧ 62 * 576 = 31 * 1152 := by decide

/-- The three parts add up.  best1 in 5760ths: 7/36 + 1/576 + 49/320 = 1120 + 10 + 882 = 2012 = 503/1440, and the
    odd sums are 3/16 − 11/320 (1080 − 198 = 882): the whole odd loss is on the odd grid and the whole tax on the
    even grid.  The flats: 4717 in 13824ths, 2592 + 0 + 2125 = 4717 with 2125 = 2592 − 467; 523 in 1536ths,
    288 + 0 + 235 = 523 with 235 = 288 − 53.  Their right side adds nothing (B = 0) and their even holes are 1/16. -/
theorem sides_add_up : 1120 * 36 = 7 * 5760 ∧ 10 * 576 = 5760 ∧ 882 * 320 = 49 * 5760 ∧ 1120 + 10 + 882 = 2012
    ∧ 2012 * 1440 = 503 * 5760 ∧ 1080 * 16 = 3 * 5760 ∧ 198 * 320 = 11 * 5760 ∧ 1080 - 198 = 882
    ∧ 2592 * 16 = 3 * 13824 ∧ 2592 + 0 + 2125 = 4717 ∧ 2592 - 467 = 2125
    ∧ 288 * 16 = 3 * 1536 ∧ 288 + 0 + 235 = 523 ∧ 288 - 53 = 235 := by decide

/-- The tail-reversed 3-phase O_4 by colour side, in 1393920ths (1/4 = 348480, 3/64 = 65340, 7/36 = 271040): with the left at 7/36 the
    holes it leaves beyond the shape are 12100 = 5/576, the same as best1; the tax 7333 leaves 4767 for the right to
    have filled; best1's right fills 2420 = 1/576 of the same 12100 and misses 9680 = 1/144. -/
theorem record_two_sides : 4 * 348480 = 1393920 ∧ 64 * 65340 = 3 * 1393920 ∧ 36 * 271040 = 7 * 1393920
    ∧ 348480 - 271040 - 65340 = 12100 ∧ 576 * 12100 = 5 * 1393920 ∧ 12100 - 7333 = 4767
    ∧ 576 * 2420 = 1393920 ∧ 12100 - 2420 = 9680 ∧ 144 * 9680 = 1393920 := by decide

/-! ### 12. The pair alone bounds c_odd (WORKING_THEORY.md §4d) -/

/-- With the pair p forced at every level and a level shape loss s ≥ 0, the fixed point 3L = 4(s + p) is at least
    4p/3: whatever the shape, and however many steps it has, the loss is at least the pair's. -/
theorem pair_alone_bound (s p L : Int) (hs : 0 ≤ s) (h : 3 * L = 4 * (s + p)) : 4 * p ≤ 3 * L := by omega

/-- In 1152ths (1/2 = 576, 1/32 = 36): the pair alone gives L = 48 = 1/24, so c_odd ≤ 528 = 11/24; the proved lower
    bound is 127/288 = 508; the window is 20 wide; at 127/288 the loss is 68 and the level shape loss is 15 = 5/384;
    and the odd loss of a #34 design is at least 48/4 = 12 = 1/96. -/
theorem c_odd_window : 2 * 576 = 1152 ∧ 32 * 36 = 1152 ∧ 3 * 48 = 4 * 36 ∧ 24 * 48 = 1152 ∧ 576 - 48 = 528
    ∧ 24 * 528 = 11 * 1152 ∧ 288 * 508 = 127 * 1152 ∧ 508 ≤ 528 ∧ 528 - 508 = 20 ∧ 576 - 508 = 68
    ∧ 3 * 68 = 4 * (15 + 36) ∧ 384 * 15 = 5 * 1152 ∧ 48 = 4 * 12 ∧ 96 * 12 = 1152 := by decide

/-! ### 13. The closed forms of the working theory (WORKING_THEORY.md §4e) -/

/-- c = C − (σ + 1/32)/3 with σ = 7/16 − C is c = (4/3)C − 5/32.  With every quantity an integer number of 96ths of
    a unit U (so 7/16 = 42u, 1/32 = 3u, 5/32 = 15u for U = 96u): 3c = 3C − (42u − C + 3u) gives 3c = 4C − 45u. -/
theorem closed_form_c (c C u : Int) (h : 3 * c = 3 * C - (42 * u - C + 3 * u)) : 3 * c = 4 * C - 45 * u := by omega

/-- The candidate values.  c_odd = 11/24 and c_odd − c = 1/14 give c = 65/168 (168ths: 77 − 12 = 65).  Then
    C∞ = 365/896: (4/3)(365/896) − 5/32 = 365/672 − 105/672 = 260/672 = 65/168.  Half the difference is 1/28.  The
    twenty-step cap 610037/1497600 is below 365/896. -/
theorem candidate_values : 7 * 24 = 168 ∧ 11 * 7 = 77 ∧ 12 * 14 = 168 ∧ 77 - 12 = 65
    ∧ 4 * 365 * 672 = 3 * 896 * 365 ∧ 5 * 672 = 105 * 32 ∧ 365 - 105 = 260 ∧ 260 * 168 = 65 * 672 ∧ 2 * 14 = 28
    ∧ 610037 * 896 < 365 * 1497600 := by decide

/-- The cancellation (WORKING_THEORY.md §4f).  With A = 7/16, the pair p = 1/32 (so the odd problem's cap is
    A + 2p = 1/2) and the shape loss σ: c = A − (4/3)σ − p/3 and c_odd = (A + 2p) − (4/3)p give
    c_odd = c + (4/3)σ + p.  The shape term of c is exactly what c_odd restores. -/
theorem cancellation (A p sigma c cod : Int) (hc : 3 * c = 3 * A - 4 * sigma - p) (ho : 3 * cod = 3 * (A + 2 * p) - 4 * p) :
    3 * cod = 3 * c + 4 * sigma + 3 * p := by omega

/-- The rational candidate is refuted: a layout with sixteen steps has the cap 146843/360448 (synthesis/cap_limit.log),
    which is above 365/896.  So C∞ > 365/896 and the working theory's c is above 65/168. -/
theorem candidate_refuted : 365 * 360448 < 146843 * 896 := by decide

/-! ### 14. The two routes to C∞ agree (WORKING_THEORY.md §4g) -/

/-- In units of 10⁻⁹.  The exact caps of the limiting pattern at 64, 128, 256, 512 steps are 407557084, 407572782,
    407575963, 407577394 (synthesis/cap_limit.log, rounded there).  A 1/K² tail extrapolates a pair (a, b) at K and
    2K to b + (b − a)/3; tripled to stay in whole numbers, the three extrapolations are 1222734044, 1222731070,
    1222733613.  The derived closed form is 407577659, tripled 1222732977.  Each extrapolation is within 2·10⁻⁶·…
    precisely: within 1907·10⁻⁹/3 < 6.4·10⁻⁷ of it, and their mean (sum 3668198727 against 3·1222732977 = 3668198931)
    is within 204/9 < 2.3·10⁻⁸.  Both routes give 0.407577 or 0.407578 to six places.  This is arithmetic on the
    logged values: it shows the two computations agree, not that either is the true supremum. -/
theorem two_routes_agree :
    3 * 407572782 + (407572782 - 407557084) = 1222734044
    ∧ 3 * 407575963 + (407575963 - 407572782) = 1222731070
    ∧ 3 * 407577394 + (407577394 - 407575963) = 1222733613
    ∧ 3 * 407577659 = 1222732977
    ∧ 1222734044 - 1222732977 = 1067 ∧ 1222732977 - 1222731070 = 1907 ∧ 1222733613 - 1222732977 = 636
    ∧ 1907 < 3 * 640
    ∧ 1222734044 + 1222731070 + 1222733613 = 3668198727 ∧ 3 * 1222732977 - 3668198727 = 204
    ∧ 3 * 407577000 ≤ 1222731070 ∧ 1222734044 ≤ 3 * 407578100 := by decide

/-- The value of c from the derived limit, in units of 10⁻⁹: 3c = 4·C∞ − 15/32·… that is 3·387186879 against
    4·407577659 − 468750000 (5/32 = 156250000, tripled), equal up to the rounding of the ninth place. -/
theorem c_from_limit : 3 * 156250000 = 468750000 ∧ 32 * 156250000 = 5 * 1000000000
    ∧ 4 * 407577659 - 468750000 = 1161560636 ∧ 3 * 387186879 = 1161560637 := by decide

/-! ### 15. The hole count: both sides share one even grid (WORKING_THEORY.md §4h) -/

/-- H holes the left leaves beyond its shape, R right runs, f of them filling holes (f ≤ H).  The tax is at least
    H − f, and each right run that fills no hole is a link and costs an odd sum, so the odd loss is at least R − f.
    Together at least H + R − 2f, which is at least R − H. -/
theorem hole_count (H R f tax odd : Int) (hf : f ≤ H) (ht : H - f ≤ tax) (ho : R - f ≤ odd) :
    H + R - 2 * f ≤ tax + odd ∧ R - H ≤ tax + odd := by omega

/-- Two steps: R = 1/32 = 18/576, H = 5/576, least loss 13/576, so c ≤ 25/64 − 13/576 = 212/576 = 53/144.  In
    1393920ths (H = 12100, R = 43560): the floor H + R − 2f is 50820 for best1 (f = 2420) and 46126 for the tail-reversed 3-phase O_4
    (f = 4767), below their actual tax + odd loss, 9680 + 47916 and 7333 + 45004; with every hole filled it is 31460. -/
theorem hole_count_values : 18 * 32 = 576 ∧ 18 - 5 = 13 ∧ 25 * 9 = 225 ∧ 64 * 9 = 576 ∧ 225 - 13 = 212
    ∧ 212 * 144 = 53 * 576 ∧ 12100 + 43560 - 2 * 2420 = 50820 ∧ 320 * 47916 = 11 * 1393920
    ∧ 50820 ≤ 9680 + 47916 ∧ 12100 + 43560 - 2 * 4767 = 46126 ∧ 46126 ≤ 7333 + 45004
    ∧ 43560 - 12100 = 31460 ∧ 576 * 31460 = 13 * 1393920 := by decide

/-! ### 16. The room on the right side (WORKING_THEORY.md §4l) -/

/-- In 1393920ths (the right's runs 1/32 = 43560, the holes 5/576 = 12100).  best1's right has 1/128 = 10890
    distinct sums and fills 2420, exactly 2/9 of them; the tail-reversed 3-phase O_4's has about 21624 and fills 4767, between 0.220 and
    0.221 of them.  At 2/9, a right with all 43560 runs distinct would fill 9680 = 1/144, leaving a tax of
    2420 = 1/576; with the tail-reversed 3-phase O_4's odd loss 45004 that is 544500 − 2420 − 45004 = 497076, which is 4913 above the
    tail-reversed 3-phase O_4's 492163. -/
theorem right_side_room : 128 * 10890 = 1393920 ∧ 9 * 2420 = 2 * 10890
    ∧ 220 * 21624 < 4767 * 1000 ∧ 4767 * 1000 < 221 * 21624
    ∧ 9 * 9680 = 2 * 43560 ∧ 144 * 9680 = 1393920 ∧ 12100 - 9680 = 2420 ∧ 576 * 2420 = 1393920
    ∧ 544500 - 2420 - 45004 = 497076 ∧ 497076 - 492163 = 4913 := by decide

/-- What a right side keeps of its runs, by how its pair sums are arranged, for blocks of t pairs (doubled counts).
    One block: t distinct sums of t(t + 1)/2 runs.  Two blocks (the flat form): the t·t runs across the junction are
    all different, half of the 2t² + t runs in the limit.  Three blocks: 3t² runs join different blocks, two thirds of
    (9t² + 3t)/2. -/
theorem right_side_kept (t : Nat) : 2 * (t * t) + t = (2 * t) * (2 * t + 1) / 2 ∧ 2 * (3 * (t * t)) + 3 * (t * t) + 3 * t = 3 * t * (3 * t + 1) := by
  constructor
  · have h : (2 * t) * (2 * t + 1) = 2 * (2 * (t * t) + t) := by grind
    rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · grind

/-! ### 17. t4g8, the two-step design cells_t4_g8 (synthesis/two_step_exact.log, FAM-104) -/

/-- Its exact constant and parts.  Over 36864000 = 2¹⁵·3²·5³: the left reaches 7/36, the right fills 577/122880, the
    odd sums are 637031/4096000, and together 13074379/36864000, above the tail-reversed 3-phase O_4's 492163/1393920.  Its tax is
    5/576 − 577/122880 = 1469/368640, below the tail-reversed 3-phase O_4's 7333/1393920; its odd loss 3/16 − 637031/4096000 =
    130969/4096000, below the tail-reversed 3-phase O_4's 45004/1393920 and above the pair 1/32; the right fills 1731/3200 of the holes;
    and the floor of the hole count, H + R − 2f = 1125800, is below its actual tax plus odd loss, 1325621. -/
theorem new_two_step :
    36 * 1024000 = 36864000 ∧ 122880 * 300 = 36864000 ∧ 4096000 * 9 = 36864000
    ∧ 7 * 1024000 + 577 * 300 + 637031 * 9 = 13074379
    ∧ 36864000 = 32768 * 9 * 125
    ∧ 492163 * 36864000 < 13074379 * 1393920
    ∧ 576 * 640 = 368640 ∧ 122880 * 3 = 368640 ∧ 5 * 640 - 577 * 3 = 1469
    ∧ 3 * 4096000 = 16 * 768000 ∧ 768000 - 637031 = 130969
    ∧ 577 * 3 * 3200 = 1731 * (5 * 640)
    ∧ 1469 * 1393920 < 7333 * 368640
    ∧ 130969 * 1393920 < 45004 * 4096000
    ∧ 4096000 < 130969 * 32
    ∧ 576 * 64000 = 36864000 ∧ 32 * 1152000 = 36864000
    ∧ 5 * 64000 + 1152000 - 2 * (577 * 300) = 1125800
    ∧ 1469 * 100 + 130969 * 9 = 1325621 ∧ 1125800 ≤ 1325621 := by decide

/-! ### 18. The odd problem's value as a series over the steps (WORKING_THEORY.md §4n) -/

/-- In 144ths (1/4 = 36, 1/6 = 24, 1/36 = 4, 4/9 = 64, 7/16 = 63, 3/16 = 27, 7/36 = 28) and 288ths.
    1/4 + 1/6 + 1/36 = 4/9 = 36/81; its last two terms are the two-step left reach 7/36; so 4/9 = 1/4 + 7/36 as
    7/16 = 1/4 + 3/16 (the flat left reach); 4/9 − 7/16 = 1/144 = 7/36 − 3/16, what the second step adds to the left
    reach; 127/288 is one part in 288 below 4/9, and 4/9 is below 11/24. -/
theorem four_ninths :
    36 + 24 + 4 = 64 ∧ 64 * 9 = 4 * 144 ∧ 4 * 81 = 36 * 9
    ∧ 24 + 4 = 28 ∧ 28 * 36 = 7 * 144
    ∧ 36 + 28 = 64 ∧ 36 + 27 = 63 ∧ 63 * 16 = 7 * 144 ∧ 27 * 16 = 3 * 144
    ∧ 64 - 63 = 1 ∧ 28 - 27 = 1
    ∧ 2 * 64 = 128 ∧ 128 - 127 = 1 ∧ 128 < 132 ∧ 132 * 24 = 11 * 288 := by decide

/-- The even half is conserved: targets = left reach + shape loss + holes.  In 576ths: 144 = 108 + 36 + 0 (flat)
    = 112 + 27 + 5 (two-step).  The second step removes 9 of shape loss: 4 become reach, 5 become holes. -/
theorem even_half_conserved : 108 + 36 + 0 = 144 ∧ 112 + 27 + 5 = 144 ∧ 36 - 27 = 9 ∧ 112 - 108 = 4 ∧ 4 + 5 = 9
    ∧ 108 * 16 = 3 * 576 ∧ 112 * 36 = 7 * 576 ∧ 27 * 64 = 3 * 576 := by decide

/-- The count from the series value.  With V = q + A (a quarter plus the left reach), c = A + f + X (left reach,
    holes filled, odd sums), X = x − odd (x the odd-sum runs) and odd = R − f + e:  c = V − q + x − R + 2f − e.
    With q = 1/4, x = 3/16, R = 1/32 this is c = V − 3/32 + 2f − e. -/
theorem count_from_series (A f X odd e V c q R x : Int) (hV : V = q + A) (hc : c = A + f + X) (hX : X = x - odd)
    (ho : odd = R - f + e) : c = V - q + x - R + 2 * f - e := by omega

/-- The series with the measured rate 4/9: V(K) = 7/16 + (4/9)(cap(K) − 3/8) and holes H(K) = (5/9)(cap(K) − 3/8),
    so H = (5/4)(V − 7/16).  The values for K = 2 to 6 are 4/9, 1733/3888, 259/576, 203/450, 6581/14580: each is 7/16
    plus 1/144, 2/243, 7/576, 49/3600, 809/58320; they increase and stay below 11/24. -/
theorem series_steps :
    63 + 1 = 64 ∧ 64 * 9 = 4 * 144 ∧ 4 * 576 = 9 * 256 ∧ 259 * 16 = 7 * 576 + 7 * 16
    ∧ 1733 * 16 * 243 = (7 * 243 + 2 * 16) * 3888 ∧ 203 * 16 * 3600 = (7 * 3600 + 49 * 16) * 450
    ∧ 6581 * 16 * 58320 = (7 * 58320 + 809 * 16) * 14580
    ∧ 4 * 3888 < 1733 * 9 ∧ 1733 * 576 < 259 * 3888 ∧ 259 * 450 < 203 * 576 ∧ 203 * 14580 < 6581 * 450
    ∧ 6581 * 24 < 11 * 14580 := by decide

/-! ### 19. The identity solved for each case (synthesis/tax_table.log, WORKING_THEORY.md §4o) -/

/-- With c = V − k + 2f − e, tax = H − f and odd = R − f + e (k the price of 5:3 plus the pair):
    full tax (f = 0): c = V − k − e, tax = H, odd = R + e;
    zero tax (f = H): c = V − k + 2H − e, tax = 0, odd = R − H + e;
    and in general c = V − k + 2H − 2·tax − e, so each unit of tax costs two units of count. -/
theorem solved_cases (V k H R f e c tax odd : Int) (hc : c = V - k + 2 * f - e) (ht : tax = H - f) (ho : odd = R - f + e) :
    (f = 0 → c = V - k - e ∧ tax = H ∧ odd = R + e)
    ∧ (f = H → c = V - k + 2 * H - e ∧ tax = 0 ∧ odd = R - H + e)
    ∧ c = V - k + 2 * H - 2 * tax - e
    ∧ odd = tax + (R - H) + e := by omega

/-- Two and four steps with no excess.  Two steps, in 1152ths (11/32 = 396, the cap gain 1/64 = 18): full tax
    396 + (4/9)·18 = 404 = 101/288, zero tax 396 + (14/9)·18 = 424 = 53/144.  Four steps, in 2304ths (11/32 = 792, the
    cap gain 7/256 = 63): full tax 820 = 205/576, zero tax 890 = 445/1152.  Solved for 2f − e: best1 has −1/720
    (503/1440 + 1/720 = 4/9 − 3/32 = 101/288), and the tail-reversed 3-phase O_4's 3323/1393920 is below t4g8's
    48793/12288000. -/
theorem solved_values : 9 * (404 - 396) = 4 * 18 ∧ 9 * (424 - 396) = 14 * 18 ∧ 404 * 288 = 101 * 1152 ∧ 424 * 144 = 53 * 1152
    ∧ 9 * (820 - 792) = 4 * 63 ∧ 9 * (890 - 792) = 14 * 63 ∧ 820 * 576 = 205 * 2304 ∧ 890 * 1152 = 445 * 2304
    ∧ 503 * 720 * 288 + 1 * 1440 * 288 = (4 * 32 - 3 * 9) * 1440 * 720
    ∧ 3323 * 12288000 < 48793 * 1393920 := by decide

/-! ### 20. The full-tax construction (synthesis/full_tax_test.log, FAM-105) -/

/-- best1's even part with 523's odd block: the right side is dead, so it fills no hole.  In 18432ths (4/9 = 8192,
    3/32 = 1728, 7/36 = 3584, 5/576 = 160, 1/32 = 576): the left reach is 3584 as in best1; the odd sums are
    255/2048 = 2295; the count is 3584 + 0 + 2295 = 5879; the odd loss 3456 − 2295 = 1161 = 129/2048 is two pairs and
    1/2048 more; the excess is e = 1161 − 576 = 585 = 65/2048; and the identity c = V − 3/32 + 2f − e reads
    8192 − 1728 + 0 − 585 = 5879.  It is 559 below best1 (503/1440 = 6438.4/18432), all of it on the odd side. -/
theorem full_tax_design : 9 * 8192 = 4 * 18432 ∧ 32 * 1728 = 3 * 18432 ∧ 36 * 3584 = 7 * 18432 ∧ 576 * 160 = 5 * 18432
    ∧ 2048 * 2295 = 255 * 18432 ∧ 3584 + 0 + 2295 = 5879 ∧ 16 * 3456 = 3 * 18432 ∧ 3456 - 2295 = 1161
    ∧ 2048 * 1161 = 129 * 18432 ∧ 1161 = 2 * 576 + 9 ∧ 2048 * 9 = 18432 ∧ 1161 - 576 = 585 ∧ 2048 * 585 = 65 * 18432
    ∧ 8192 - 1728 + 2 * 0 - 585 = 5879 ∧ 5879 * 1440 < 503 * 18432 := by decide

/-! ### 21. The holes and the fill (synthesis/right_fill.log, FAM-106) -/

/-- best1 at n = 1200 has 12500 holes, which is 5/576 of n²; 10000 of them, four fifths, have offset 2 modulo 4; its
    right fills 2500, which is 1/576 of n² and a fifth of the holes; the flat right fills 530.  t4g8 at
    n = 1152 has 11520 holes, again 5/576, and fills 6226.  The window bound is 25000, twice the holes. -/
theorem right_fill_counts : 12500 * 576 = 5 * (1200 * 1200) ∧ 5 * 10000 = 4 * 12500 ∧ 2500 * 576 = 1200 * 1200
    ∧ 5 * 2500 = 12500 ∧ 530 < 2500 ∧ 11520 * 576 = 5 * (1152 * 1152) ∧ 6226 * 100 < 55 * 11520
    ∧ 53 * 11520 < 6226 * 100 ∧ 25000 = 2 * 12500 := by decide

/-- best1's class of odd loss that stands out at 5 is 2n+1 modulo 5 at the five sizes counted
    (synthesis/base_colours_sizes.log): classes 1, 2, 3, 0, 1 at n = 1200, 1208, 1216, 1232, 1680. -/
theorem best1_heavy_class : (2 * 1200 + 1) % 5 = 1 ∧ (2 * 1208 + 1) % 5 = 2 ∧ (2 * 1216 + 1) % 5 = 3
    ∧ (2 * 1232 + 1) % 5 = 0 ∧ (2 * 1680 + 1) % 5 = 1 := by decide

/-- The constants' denominators by prime: 4717's is 2⁹·3³, 523's 2⁹·3, best1's 2⁵·3²·5, t4g8's 2¹⁵·3²·5³. -/
theorem denominators_by_prime : 13824 = 2 ^ 9 * 3 ^ 3 ∧ 1536 = 2 ^ 9 * 3 ∧ 1440 = 2 ^ 5 * 3 ^ 2 * 5
    ∧ 36864000 = 2 ^ 15 * 3 ^ 2 * 5 ^ 3 := by decide

/-- The exact odd loss by class averages to the odd loss (synthesis/colours_exact.log), over common denominators:
    523 at n = 2 (mod 3): 5/128, 1/128, 29/512 average 53/1536; best1 modulo 3: 49/1280, 83/2560, 83/2560 and
    37/1280, 37/1280, 29/640 average 11/320; best1 modulo 5: 13/320 with four of 21/640, and 19/320 with four of
    9/320, average 11/320; two snakes at n = 2 (mod 3): 1/128, 1/128, 13/128 average 5/128; and 19/320 - 9/320 = 1/32. -/
theorem class_means : 60 + 12 + 87 = 3 * 53 ∧ 98 + 83 + 83 = 3 * 88 ∧ 88 * 320 = 11 * 2560
    ∧ 37 + 37 + 58 = 3 * 44 ∧ 44 * 320 = 11 * 1280 ∧ 26 + 4 * 21 = 5 * 22 ∧ 22 * 320 = 11 * 640
    ∧ 19 + 4 * 9 = 5 * 11 ∧ 1 + 1 + 13 = 3 * 5 ∧ (19 - 9) * 32 = 320 := by decide

/-- The class of best1's odd loss that stands apart at 5 is 2n+1: for n = 0, 1, 2, 3, 4 (mod 5) it is 1, 3, 0, 2, 4. -/
theorem best1_class_apart : (2 * 0 + 1) % 5 = 1 ∧ (2 * 1 + 1) % 5 = 3 ∧ (2 * 2 + 1) % 5 = 0 ∧ (2 * 3 + 1) % 5 = 2
    ∧ (2 * 4 + 1) % 5 = 4 := by decide

/-! ### 22. The theorised ideal construction (WORKING_THEORY.md §4t, CAND-36): arithmetic only -/

/-- With V = 4/9, no excess, and a share φ = k/10 of the 5/576 holes filled: c = 101/288 + 10φ/576 and the odd loss is
    1/32 − 5φ/576.  Over 5760: c = (2020 + 10k)/5760 and odd loss = (180 − 5k)/5760.
    k = 10: c = 53/144, odd loss 13/576.  k = 7: c = 209/576, odd loss 29/1152.  k = 0: c = 101/288, odd loss 1/32.
    4/9 − 3/32 = 101/288.  Five equal colours at k = 7: 29/5760 each. -/
theorem ideal_form : 128 - 27 = 101 ∧ 101 * 5760 = 2020 * 288 ∧ (2020 + 100) * 144 = 53 * 5760
    ∧ (180 - 50) * 576 = 13 * 5760 ∧ (2020 + 70) * 576 = 209 * 5760 ∧ (180 - 35) * 1152 = 29 * 5760
    ∧ 180 * 32 = 5760 ∧ 5 * 29 * 1152 = 29 * 5760 := by decide

/-! ### 23. Where the count stands (WORKING_THEORY.md §4ac, CAND-39): arithmetic only -/

/-- Two steps: c = 101/288 + 2f − e.  t4g8: f = 577/122880, e = 199821/36864000, c = 13074379/36864000.
    With the same fill and no excess: 101/288 + 2·577/122880 = 13274200/36864000.  With all 5/576 holes filled and no
    excess: 53/144.  The window for c_odd: 127/288 < 4/9 < 11/24. -/
theorem where_it_stands : 101 * 128000 + 2 * 577 * 300 - 199821 = 13074379 ∧ 288 * 128000 = 36864000
    ∧ 122880 * 300 = 36864000 ∧ 101 * 128000 + 2 * 577 * 300 = 13274200
    ∧ 101 * 2 + 2 * 5 = 53 * 4 ∧ 288 * 2 = 576 ∧ 144 * 4 = 576
    ∧ 127 * 9 < 4 * 288 ∧ 4 * 24 < 11 * 9 := by decide

end ColourCap

#print axioms ColourCap.same_sum_same_grid
#print axioms ColourCap.link_gives_cross
#print axioms ColourCap.cross_gives_link_EO
#print axioms ColourCap.three_run_large
#print axioms ColourCap.as_if_fixed
#print axioms ColourCap.lift_left
#print axioms ColourCap.lift_right
#print axioms ColourCap.six_sizes_12
#print axioms ColourCap.three_only_there
#print axioms ColourCap.collapse_counts
#print axioms ColourCap.sq_sum
#print axioms ColourCap.ramp_sum

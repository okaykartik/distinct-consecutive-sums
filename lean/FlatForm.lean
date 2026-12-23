/-
FlatForm.lean — the flat lane form is preserved by the split and by pairing, its left pairing is
counted exactly for every n, and the 5:3 cap read by colour (METH-73, METH-74).

Core Lean 4 only (no Mathlib).  Compile with:  lean FlatForm.lean

`pre v j` is the sum of the first j values.  The left pairs of v are v 0 + v 1, v 2 + v 3, ...;
the right pairs are v 1 + v 2, v 3 + v 4, ....  In the odd problem the left pairing is the family
of runs between even positions and the right pairing the family between odd positions (METH-51).

Proved here, for every n:
  1. Recomposition (any sequence):
     * `left_is_pairsum`    pre v (2j) = pre (pairL v) j: the left pairing of v is the whole run-sum
                            problem of its left pair sums
     * `right_is_pairsum`   pre v (2j+1) = v 0 + pre (pairR v) j: the same for the right pairing
  2. Decomposition keeps the form:
     * `lv_pair`            at level r of the split a pair with sum s has sum 2^r s + 2(2^r - 1), so
                            pairs of one sum stay pairs of one sum at every level
     * `lv_gap`, `level_condition`   two pair sums a, a + c become a', a' + 2^r c, and c t < a is kept
  3. A stretch of pairs of one sum C (the flat form's blocks):
     * `stretch`, `dead_run`  the run between pair boundaries i <= j of the stretch has sum (j - i) C:
                            the h(h+1)/2 runs of a stretch of h pairs take only h values
     * `band`               if the pair sums of a stretch lie between m and M, a run of k of its
                            pairs has sum between k m and k M
  4. Two stretches with pair sums a and a + c, the first of t pairs, c t < a (the flat lane form):
     * `live_run`           the run from i blocks before the junction to j blocks after it has sum
                            i a + j b, so the runs between block boundaries are exactly these
     * `live_distinct`      i a + j (a + c) determines i <= t and j: the runs from the first stretch
                            into the second all have different sums, and none equals a run inside a
                            stretch
     So the left pairing of the flat lane form has exactly (t + 1)(t' + 1) - 1 distinct sums.
     * `two_block_count`, `two_block_cap`   with t = t' = n/4 that is t^2 + 2t of 2t^2 + t runs, and
                            the odd problem's count is at most 7t^2 + 3t = 7n^2/16 + 3n/4
  5. The 5:3 cap by colour (positive values, the colour of a prefix sum is its parity):
     * `no_link_of_cross_distinct`  if the cross runs all have different sums, no EE run and OO run
                            share a sum; so the cap needs the OO runs to fill holes the EE runs leave
     * `left_live_is_targets`  with the odd block in pairs of one sum, the EE runs that are not dead
                            number exactly the even targets T/2
     * `left_surplus`       the EE runs exceed the even targets by C(n/4 + 1, 2)
     * `balanced_left_short` at a balanced split the EE runs are fewer than the even targets
     * `minority_inv`, `minority_at_least`   with 2t odd values there are at least t odd prefix sums,
                            for any sequence: no arrangement is more uneven than 5:3

  6. `chain_*`: the certified constants of the chain c, sup_flat Φ0, sup Φ0, c_odd, 1/2 are in order
     (comparisons of rationals; the two unproved links are not statements here).

Not in Lean: the number of distinct sums as a function (the counts follow from the statements above
by counting the pairs (i, j)); 4717's odd block, whose left pairs alternate between two sums; every
statement about the right pairing and the cross runs of a particular design.
-/

namespace FlatForm

def pre (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pre v j + v j

/-! ### 1. Recomposition: a pairing is the run-sum problem of the pair sums -/

def pairL (v : Nat → Nat) (k : Nat) : Nat := v (2 * k) + v (2 * k + 1)
def pairR (v : Nat → Nat) (k : Nat) : Nat := v (2 * k + 1) + v (2 * k + 2)

theorem left_is_pairsum (v : Nat → Nat) (j : Nat) : pre v (2 * j) = pre (pairL v) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [e]
    show pre v (2 * j) + v (2 * j) + v (2 * j + 1) = pre (pairL v) j + pairL v j
    rw [ih]; simp only [pairL]; omega

theorem right_is_pairsum (v : Nat → Nat) (j : Nat) : pre v (2 * j + 1) = v 0 + pre (pairR v) j := by
  induction j with
  | zero => show pre v 0 + v 0 = v 0 + pre (pairR v) 0; show 0 + v 0 = v 0 + 0; omega
  | succ j ih =>
    have e : 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 := by omega
    rw [e]
    show pre v (2 * j + 1) + v (2 * j + 1) + v (2 * j + 2) = v 0 + (pre (pairR v) j + pairR v j)
    rw [ih]; simp only [pairR]; omega

/-! ### 2. Decomposition keeps pairs of one sum -/

/-- The value v after r splits v ↦ 2v + 1. -/
def lv (r v : Nat) : Nat := 2 ^ r * v + (2 ^ r - 1)

theorem lv_pair (r x y : Nat) : lv r x + lv r y = 2 ^ r * (x + y) + 2 * (2 ^ r - 1) := by
  unfold lv; rw [Nat.mul_add]; omega

/-- Two pair sums a and a + c are 2^r·c apart at level r. -/
theorem lv_gap (r a c : Nat) :
    2 ^ r * (a + c) + 2 * (2 ^ r - 1) = (2 ^ r * a + 2 * (2 ^ r - 1)) + 2 ^ r * c := by
  rw [Nat.mul_add]; omega

/-- The condition c·t < a of `live_distinct` holds at every level if it holds at level 0. -/
theorem level_condition (r a c t : Nat) (h : c * t < a) :
    (2 ^ r * c) * t < 2 ^ r * a + 2 * (2 ^ r - 1) := by
  have hp : 0 < 2 ^ r := Nat.two_pow_pos r
  have h1 : 2 ^ r * (c * t) < 2 ^ r * a := (Nat.mul_lt_mul_left hp).mpr h
  rw [Nat.mul_assoc]
  omega

/-! ### 3. A stretch of pairs of one sum, and a band -/

/-- h blocks of one sum C from block a on: the prefix sums at their boundaries. -/
theorem stretch (s : Nat → Nat) (C a h : Nat) (hc : ∀ k, k < h → s (a + k) = C) :
    ∀ i, i ≤ h → pre s (a + i) = pre s a + i * C := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    show pre s (a + i) + s (a + i) = pre s a + (i + 1) * C
    rw [ih (by omega), hc i (by omega), Nat.add_mul, Nat.one_mul]; omega

/-- The run between boundaries i ≤ j of the stretch has sum (j − i)·C. -/
theorem dead_run (s : Nat → Nat) (C a h : Nat) (hc : ∀ k, k < h → s (a + k) = C)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) : pre s (a + j) - pre s (a + i) = (j - i) * C := by
  rw [stretch s C a h hc j hj, stretch s C a h hc i (by omega)]
  have e : j * C = i * C + (j - i) * C := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- The same for the left pairing of v: between the positions 2(a + i) and 2(a + j). -/
theorem left_dead (v : Nat → Nat) (C a h : Nat) (hc : ∀ k, k < h → pairL v (a + k) = C)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) :
    pre v (2 * (a + j)) - pre v (2 * (a + i)) = (j - i) * C := by
  rw [left_is_pairsum, left_is_pairsum]
  exact dead_run (pairL v) C a h hc i j hij hj

/-- If k consecutive block sums from block b on lie between m and M, so does their run, k-fold. -/
theorem band (s : Nat → Nat) (m M b : Nat) :
    ∀ k, (∀ q, q < k → m ≤ s (b + q) ∧ s (b + q) ≤ M) →
      pre s b + k * m ≤ pre s (b + k) ∧ pre s (b + k) ≤ pre s b + k * M := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hq
    have h1 := ih (fun q hq' => hq q (by omega))
    have h2 := hq k (by omega)
    show pre s b + (k + 1) * m ≤ pre s (b + k) + s (b + k) ∧ pre s (b + k) + s (b + k) ≤ pre s b + (k + 1) * M
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    omega

/-- Two stretches: t blocks of sum a, then t' blocks of sum b.  The run from i blocks before the
    junction to j blocks after it has sum i·a + j·b.  With i = 0 or j = 0 this is a run inside one
    stretch, so every run between block boundaries has this form, and every (i, j) occurs. -/
theorem live_run (s : Nat → Nat) (a b t t' : Nat) (h1 : ∀ k, k < t → s k = a)
    (h2 : ∀ k, k < t' → s (t + k) = b) (i j : Nat) (hi : i ≤ t) (hj : j ≤ t') :
    pre s (t + j) - pre s (t - i) = i * a + j * b := by
  have h1' : ∀ k, k < t → s (0 + k) = a := by
    intro k hk; rw [Nat.zero_add]; exact h1 k hk
  have e1 := stretch s a 0 t h1' (t - i) (by omega)
  have e2 := stretch s a 0 t h1' t (Nat.le_refl t)
  have e3 := stretch s b t t' h2 j hj
  rw [Nat.zero_add] at e1 e2
  have e0 : pre s 0 = 0 := rfl
  rw [e3, e2, e1, e0]
  have e4 : t * a = (t - i) * a + i * a := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-! ### 4. Two stretches: the live half is a perfect tiling -/

theorem live_aux (a c t i i' e : Nat) (hc0 : 0 < c) (hc : c * t < a) (hi : i ≤ t) (he : 0 < e)
    (h : i * a = i' * a + e * a + e * c) : False := by
  rcases Nat.lt_or_ge (i' + e) i with hlt | hge
  · have h1 := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul, Nat.add_mul] at h1
    have h2 : e ≤ t := by omega
    have h3 := Nat.mul_le_mul_right c h2
    rw [Nat.mul_comm t c] at h3
    generalize i * a = A at *
    generalize i' * a = B at *
    generalize e * a = D at *
    generalize e * c = E at *
    generalize c * t = G at *
    omega
  · have h1 := Nat.mul_le_mul_right a hge
    rw [Nat.add_mul] at h1
    have h2 := Nat.mul_pos he hc0
    generalize i * a = A at *
    generalize i' * a = B at *
    generalize e * a = D at *
    generalize e * c = E at *
    omega

/-- With pair sums a and a + c (c > 0) and at most t pairs taken from the first stretch, c·t < a:
    i·a + j·(a + c) determines i and j.  So the runs from the first stretch into the second are
    all different, and (taking i = 0 or j = 0) none equals a run inside either stretch. -/
theorem live_distinct (a c t i j i' j' : Nat) (hc0 : 0 < c) (hc : c * t < a)
    (hi : i ≤ t) (hi' : i' ≤ t) (h : i * a + j * (a + c) = i' * a + j' * (a + c)) :
    i = i' ∧ j = j' := by
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · exfalso
    obtain ⟨e, rfl, he⟩ : ∃ e, j' = j + e ∧ 0 < e := ⟨j' - j, by omega, by omega⟩
    rw [Nat.add_mul j e (a + c), Nat.mul_add e a c] at h
    apply live_aux a c t i i' e hc0 hc hi he
    generalize i * a = A at *
    generalize i' * a = B at *
    generalize j * (a + c) = J at *
    generalize e * a = D at *
    generalize e * c = E at *
    omega
  · subst hj
    have ha : 0 < a := by
      generalize c * t = G at *
      omega
    have h' : i * a = i' * a := by
      generalize i * a = A at *
      generalize i' * a = B at *
      generalize j * (a + c) = J at *
      omega
    exact ⟨Nat.eq_of_mul_eq_mul_right ha h', rfl⟩
  · exfalso
    obtain ⟨e, rfl, he⟩ : ∃ e, j = j' + e ∧ 0 < e := ⟨j - j', by omega, by omega⟩
    rw [Nat.add_mul j' e (a + c), Nat.mul_add e a c] at h
    apply live_aux a c t i' i e hc0 hc hi' he
    generalize i * a = A at *
    generalize i' * a = B at *
    generalize j' * (a + c) = J at *
    generalize e * a = D at *
    generalize e * c = E at *
    omega

/-- The left pairing of the flat lane form with t pairs in each block: (t + 1)² − 1 sums. -/
theorem two_block_count (t : Nat) : (t + 1) * (t + 1) = (t * t + 2 * t) + 1 := by grind

/-- Its runs are 2t² + t, so t² − t of them repeat; with T = 4t(4t + 1)/2 runs in all, at most
    7t² + 3t sums are left: 7n²/16 + 3n/4 for n = 4t. -/
theorem two_block_cap (t : Nat) :
    2 * (7 * (t * t) + 3 * t) + 2 * (t * t) = 4 * t * (4 * t + 1) + 2 * t := by grind

/-! ### 5. The 5:3 cap by colour -/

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

/-- If the cross runs (one end of each colour) all have different sums, no EE run and OO run share
    a sum.  So when the cap's odd part is attained, every OO run lands where no EE run does: the
    even grid is covered only if the OO runs fill exactly the holes the EE runs leave. -/
theorem no_link_of_cross_distinct (v : Nat → Nat) (hpos : ∀ t, 0 < v t)
    (hinj : ∀ a b c d, a < b → c < d → pre v a % 2 ≠ pre v b % 2 → pre v c % 2 ≠ pre v d % 2 →
      pre v b - pre v a = pre v d - pre v c → a = c ∧ b = d)
    (k i l j : Nat) (hki : k < i) (hlj : l < j)
    (hk : pre v k % 2 = 0) (hi : pre v i % 2 = 0) (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1) :
    pre v i - pre v k ≠ pre v j - pre v l := by
  intro heq
  have h1 := pre_lt v hpos hki
  have h2 := pre_lt v hpos hlj
  rcases Nat.lt_or_ge k l with hkl | hkl
  · have h3 := pre_lt v hpos hkl
    have h4 : pre v i < pre v j := by omega
    have hij := lt_of_pre_lt v hpos h4
    have := hinj k l i j hkl hij (by omega) (by omega) (by omega)
    omega
  · have hne : l ≠ k := by
      intro e; rw [e] at hl; omega
    have hlk : l < k := by omega
    have h3 := pre_lt v hpos hlk
    have h4 : pre v j < pre v i := by omega
    have hji := lt_of_pre_lt v hpos h4
    have := hinj l k j i hlk hji (by omega) (by omega) (by omega)
    omega

/-- n = 4t, the odd block first in t pairs of one sum.  The E points are the t + 1 pair boundaries
    of the odd block and the 2t points of the even part.  The runs between two boundaries of the
    odd block are dead; the others, (t + 1)·2t + C(2t, 2), number exactly the even targets
    T/2 = t(4t + 1).  (Doubled, to avoid a subtraction.) -/
theorem left_live_is_targets (t : Nat) :
    2 * ((t + 1) * (2 * t)) + 2 * t * (2 * t) = 2 * (t * (4 * t + 1)) + 2 * t := by grind

/-- All EE runs, C(3t + 1, 2), exceed the even targets by C(t + 1, 2), the dead family. -/
theorem left_surplus (t : Nat) : (3 * t + 1) * (3 * t) = 2 * (t * (4 * t + 1)) + (t + 1) * t := by grind

/-- At a balanced split, 2t + 1 points of each colour, the EE runs C(2t + 1, 2) are fewer than the
    even targets for t ≥ 1: the left family cannot cover the even grid alone. -/
theorem balanced_left_short (t : Nat) (ht : 0 < t) : (2 * t + 1) * (2 * t) < 2 * (t * (4 * t + 1)) := by
  have e1 : (2 * t + 1) * (2 * t) = 4 * (t * t) + 2 * t := by grind
  have e2 : 2 * (t * (4 * t + 1)) = 8 * (t * t) + 2 * t := by grind
  have h := Nat.mul_pos ht ht
  rw [e1, e2]
  generalize t * t = q at *
  omega

/-! ### 5b. No arrangement is more uneven than 5:3 -/

/-- The number of odd values among the first n, and of odd prefix sums among P₁, …, Pₙ. -/
def oddVals (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => oddVals v n + v n % 2
def oddPre (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => oddPre v n + pre v (n + 1) % 2

/-- Every second odd value starts a stretch of odd prefix sums: twice the odd prefix sums is at least
    the odd values, plus one if the current prefix sum is odd. -/
theorem minority_inv (v : Nat → Nat) (n : Nat) : oddVals v n + pre v n % 2 ≤ 2 * oddPre v n := by
  induction n with
  | zero => show 0 + 0 % 2 ≤ 2 * 0; decide
  | succ n ih =>
    show oddVals v n + v n % 2 + (pre v n + v n) % 2 ≤ 2 * (oddPre v n + (pre v n + v n) % 2)
    omega

/-- So with 2t odd values there are at least t odd prefix sums: for n = 4t the colours are never
    more uneven than 3t + 1 to t, which is 5:3 in the runs (METH-63). -/
theorem minority_at_least (v : Nat → Nat) (n t : Nat) (h : oddVals v n = 2 * t) : t ≤ oddPre v n := by
  have := minority_inv v n
  omega

/-! ### 6. The chain c, sup_flat Φ0, sup Φ0, c_odd, 1/2: the certified constants in order -/

/-- 492163/1393920 (the proved lower bound for c, BND-1) is below 3/8, the flat profile's Φ0. -/
theorem chain_lower_lt_flat : 492163 * 8 < 3 * 1393920 := by decide
/-- 3/8 is below 0.4372547, the certified lower bound for sup Φ0 (REL-2). -/
theorem chain_flat_lt_barrier : 3 * 10000000 < 8 * 4372547 := by decide
/-- 0.437908584, the proved upper bound for limsup f(n)/n² and for sup Φ0 (BND-12), is below 127/288. -/
theorem chain_barrier_lt_odd : 437908584 * 288 < 127 * 1000000000 := by decide
/-- 127/288, the open chain's limit (BND-21), is below 1/2. -/
theorem chain_odd_lt_half : 127 * 2 < 288 := by decide
/-- Under CAND-28 a shape is worth its ceiling less 1/32; that reaches 3/8 exactly at the ceiling 13/32. -/
theorem chain_ceiling_needed : 13 * 8 * 32 = (3 * 32 + 8) * 32 := by decide

/-! ### The left and the right are not mirror images (WORKING_THEORY.md, WT7) -/

/-- You cannot start with an odd: place 0 and, for an even number 2t of values, the last place 2t are both even
    places, so both ends are left points. -/
theorem ends_are_left (t : Nat) : 0 % 2 = 0 ∧ (2 * t) % 2 = 0 := by omega

/-- Mirroring an arrangement of even length keeps every place on its side: 2t − i has the parity of i. -/
theorem mirror_keeps_sides (t i : Nat) (h : i ≤ 2 * t) : (2 * t - i) % 2 = i % 2 := by omega

/-- At odd length the mirror swaps the sides (this is n = 21). -/
theorem mirror_swaps_sides_odd (t i : Nat) (h : i ≤ 2 * t + 1) : (2 * t + 1 - i) % 2 ≠ i % 2 := by omega

/-- The left has t + 1 points and the right t: twice the left runs is twice the right runs plus 2t.  The surplus of
    the left is t runs: linear in the size, at every level. -/
theorem left_surplus_linear (t : Nat) : (t + 1) * t + (t + 1) * t = (t + 1) * t + t * t + t := by grind

/-- The chain's counting step: the runs are the left runs a, the right runs b and the runs between colours c.  If
    the left keeps at most a − d sums, the arrangement keeps at most a + b + c − d. -/
theorem chain_step (a b c d kl kr kc S : Nat) (hl : kl + d ≤ a) (hr : kr ≤ b) (hc : kc ≤ c) (hS : S ≤ kl + kr + kc) :
    S + d ≤ a + b + c := by omega

/-- With a flat left, t pairs of one sum then t of another (n = 4t): a = 2t² + t, kept t² + 2t, so d = t² − t and
    the count is at most 8t² + 2t − (t² − t) = 7t² + 3t  (`two_block_cap`).  Doubled, without subtraction. -/
theorem chain_flat (t : Nat) : (2 * t * t + t) + t = (t * t + 2 * t) + t * t ∧ 8 * t * t + 2 * t + t = 7 * t * t + 3 * t + t * t := by
  constructor <;> grind

/-- Where the chain stops.  It needs a loss d of the left that is a fixed share of t².  The asymmetry of the sides
    supplies t (`left_surplus_linear`), and for any fixed e ≥ 1 the linear surplus falls below t²/e once t > e:
    e·t < t·t. -/
theorem surplus_is_not_quadratic (e t : Nat) (h : e < t) : e * t < t * t := Nat.mul_lt_mul_of_pos_right h (by omega)

/-! ### The colour spacing of a lane: the right points are the left lattice shifted by the lane -/

/-- The right gap: with the left pair sum C at pair k, the right pair sum there is C + x(k+1) − x(k), where
    x(k) = v(2k) is the lane. -/
theorem right_gap (v : Nat → Nat) (C k : Nat) (h : pairL v k = C) : pairR v k + v (2 * k) = C + v (2 * k + 2) := by
  unfold pairL at h; unfold pairR; omega

/-- The right points sit at j·C + x(j): the left lattice shifted by the lane. -/
theorem right_point (v : Nat → Nat) (C h : Nat) (hc : ∀ k, k < h → pairL v k = C) :
    ∀ j, j ≤ h → pre (pairR v) j + v 0 = j * C + v (2 * j) := by
  intro j
  induction j with
  | zero => intro _; show 0 + v 0 = 0 * C + v 0; omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := right_gap v C j (hc j (by omega))
    have h3 : (j + 1) * C = j * C + C := Nat.succ_mul j C
    show pre (pairR v) j + pairR v j + v 0 = (j + 1) * C + v (2 * j + 2)
    omega

/-- A right run of d pairs from pair i has sum d·C + x(i + d) − x(i). -/
theorem right_run (v : Nat → Nat) (C h : Nat) (hc : ∀ k, k < h → pairL v k = C) (i d : Nat) (hid : i + d ≤ h) :
    pre (pairR v) (i + d) + v (2 * i) = pre (pairR v) i + d * C + v (2 * (i + d)) := by
  have h1 := right_point v C h hc (i + d) hid
  have h2 := right_point v C h hc i (by omega)
  have h3 : (i + d) * C = i * C + d * C := Nat.add_mul i d C
  omega

/-- Two right runs of one length d have one sum exactly when the lane repeats a difference at lag d. -/
theorem equal_length_collision (v : Nat → Nat) (C h : Nat) (hc : ∀ k, k < h → pairL v k = C) (i i' d : Nat)
    (h1 : i + d ≤ h) (h2 : i' + d ≤ h) :
    (pre (pairR v) (i + d) + pre (pairR v) i' = pre (pairR v) (i' + d) + pre (pairR v) i)
      ↔ (v (2 * (i + d)) + v (2 * i') = v (2 * (i' + d)) + v (2 * i)) := by
  have e1 := right_run v C h hc i d h1
  have e2 := right_run v C h hc i' d h2
  omega

/-- A left run (e·C) and a right run (d·C + x(j) − x(i)) never have one sum when the two lane values differ and
    are below C. -/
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

/-- Right runs of different lengths can share a sum only one length apart: with offsets a, b below 2C (each a sum
    of two lane values), d·C + a = e·C + b forces e ≤ d + 1 and d ≤ e + 1. -/
theorem lengths_one_apart (C d e a b : Nat) (ha : a < 2 * C) (hb : b < 2 * C) (heq : d * C + a = e * C + b) :
    e ≤ d + 1 ∧ d ≤ e + 1 := by
  constructor
  · apply Nat.le_of_not_lt; intro hlt
    obtain ⟨k, rfl⟩ : ∃ k, e = d + 2 + k := ⟨e - d - 2, by omega⟩
    have h : (d + 2 + k) * C = d * C + 2 * C + k * C := by rw [Nat.add_mul, Nat.add_mul]
    omega
  · apply Nat.le_of_not_lt; intro hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = e + 2 + k := ⟨d - e - 2, by omega⟩
    have h : (e + 2 + k) * C = e * C + 2 * C + k * C := by rw [Nat.add_mul, Nat.add_mul]
    omega

/-- A right run of d pairs lies strictly within C of d·C: its sum is d·C plus a difference of two lane values,
    and the lane values are positive and below C.  So every right sum has a well-defined offset from a multiple of
    the pair sum (synthesis/right_fill.md). -/
theorem right_run_window (v : Nat → Nat) (C h : Nat) (hc : ∀ k, k < h → pairL v k = C) (i d : Nat) (hid : i + d ≤ h)
    (h1 : 0 < v (2 * i)) (h2 : v (2 * i) < C) (h3 : 0 < v (2 * (i + d))) (h4 : v (2 * (i + d)) < C) :
    pre (pairR v) i + d * C < pre (pairR v) (i + d) + C ∧ pre (pairR v) (i + d) < pre (pairR v) i + d * C + C := by
  have e := right_run v C h hc i d hid
  omega

/-! ### Common factors and colours (synthesis/colours_context.md) -/

/-- If q divides every gap, q divides every point. -/
theorem gaps_dvd_points (s : Nat → Nat) (q : Nat) (h : ∀ k, q ∣ s k) : ∀ j, q ∣ pre s j := by
  intro j
  induction j with
  | zero => exact Nat.dvd_zero q
  | succ j ih => exact Nat.dvd_add ih (h j)

/-- If q divides every gap, q divides every run sum: the family reaches only multiples of q. -/
theorem gaps_dvd_runs (s : Nat → Nat) (q : Nat) (h : ∀ k, q ∣ s k) (i j : Nat) : q ∣ pre s j - pre s i :=
  Nat.dvd_sub (gaps_dvd_points s q h j) (gaps_dvd_points s q h i)

/-- The sliding hole (WORKING_THEORY.md §4w): if every gap of a level of the chain is the same number G and the prime
    q divides G, every point of that level has the colour of the first one. -/
theorem constant_gap_one_colour (s : Nat → Nat) (G q : Nat) (h : ∀ k, s k = G) (hq : q ∣ G) : ∀ j, pre s j % q = 0 :=
  fun j => Nat.mod_eq_zero_of_dvd (gaps_dvd_points s q (fun k => (h k) ▸ hq) j)

/-- The gaps and their forms: 523's right gap 8m + 4 = 4(2m + 1); two snakes' 8m − 2 = 2(4m − 1); best1's second-level
    gap 16m − 4 = 4(4m − 1).  An odd prime divides the gap exactly when it divides the form. -/
theorem gap_forms (m : Nat) (hm : 1 ≤ m) : 8 * m + 4 = 4 * (2 * m + 1) ∧ 8 * m - 2 = 2 * (4 * m - 1)
    ∧ 16 * m - 4 = 4 * (4 * m - 1) := by omega

/-- A gap G between alternate points becomes a·G + 2b when the values are read as a·v + b.  For 523's gap 8m + 4:
    2(8m + 4) + 2 = 2(8m + 5) as 2v + 1, and 4(8m + 4) + 6 = 2(16m + 11) as 4v + 3 (WORKING_THEORY.md §4x). -/
theorem mapped_gap (m : Nat) : 2 * (8 * m + 4) + 2 = 2 * (8 * m + 5) ∧ 4 * (8 * m + 4) + 6 = 2 * (16 * m + 11) := by omega

/-- Two values x, y read as a·v + b have sum a·(x + y) + 2b. -/
theorem mapped_pair (a b x y : Nat) : (a * x + b) + (a * y + b) = a * (x + y) + 2 * b := by
  rw [Nat.mul_add]; omega

/-- The preferred shift of 523's repeats at the primes of its mapped gap (synthesis/polar_colour.log) is the lane step 4
    read as a value: 4 as v, 2·4 + 1 = 9 as 2v + 1, 4·4 + 3 = 19 as 4v + 3.  Modulo 7 these are 4, 2, 5 and modulo 13
    they are 4, 9, 6, the shifts found. -/
theorem shift_is_lane_step : 4 % 7 = 4 ∧ (2 * 4 + 1) % 7 = 2 ∧ (4 * 4 + 3) % 7 = 5 ∧ 4 % 13 = 4 ∧ (2 * 4 + 1) % 13 = 9
    ∧ (4 * 4 + 3) % 13 = 6 := by decide

/-- 4717's preferred shift at the sizes k = 51, 54, 57, 60 of its bad class (synthesis/polar_scan_4717.log), read as
    2v + 1: 0, 1, 3, 6 modulo 13 (second difference 1) and 8, 5, 0, 4 modulo 11 (second difference −2); read as 4v + 3:
    8, 5, 4, 5 modulo 13 (second difference 2) and 0, 2, 0, 5 modulo 11 (second difference −4).  The second
    differences are constant, and those of 4v + 3 are twice those of 2v + 1. -/
theorem shift_quadratic_4717 : (3 - 2 * 1 + 0) % 13 = 1 ∧ (6 - 2 * 3 + 1) % 13 = 1
    ∧ (0 + 2 * 11 - 2 * 5 + 8) % 11 = 9 ∧ (4 + 2 * 11 - 2 * 0 + 5) % 11 = 9 ∧ (9 + 2) % 11 = 0
    ∧ (4 + 13 - 2 * 5 + 8) % 13 = 2 ∧ (5 + 13 - 2 * 4 + 5) % 13 = 2
    ∧ (0 + 11 - 2 * 2 + 0) % 11 = 7 ∧ (5 + 11 - 2 * 0 + 2) % 11 = 7 ∧ (7 + 4) % 11 = 0 ∧ 51 % 3 = 0 ∧ 54 % 3 = 0
    ∧ 57 % 3 = 0 ∧ 60 % 3 = 0 := by decide

/-- 4717's band offsets (synthesis/band_offset.log, band_predict.log) at n = 816, 864, 912, 960, 1008: as #34 values
    (n − 2)(n − 12)/12 and (n + 2)(n + 12)/12; as 2v + 1, (n + 3)(n + 12)/6; as 4v + 3, (2n + 7)(n + 12)/6.  With the stretch
    L = (n + 12)/6 the odd readings are 2·s + L and 4·s + 3·L of the value sum s = (n + 2)(n + 12)/12. -/
theorem band_forms_4717 : (816 - 2) * (816 - 12) = 12 * 54538 ∧ (816 + 2) * (816 + 12) = 12 * 56442
    ∧ (816 + 3) * (816 + 12) = 6 * 113022 ∧ (2 * 816 + 7) * (816 + 12) = 6 * 226182
    ∧ (864 + 3) * (864 + 12) = 6 * 126582 ∧ (912 + 3) * (912 + 12) = 6 * 140910 ∧ (960 + 3) * (960 + 12) = 6 * 156006
    ∧ (1008 + 3) * (1008 + 12) = 6 * 171870 ∧ (2 * 1008 + 7) * (1008 + 12) = 6 * 343910
    ∧ (1008 - 2) * (1008 - 12) = 12 * 83498 ∧ (1008 + 2) * (1008 + 12) = 12 * 85850
    ∧ 2 * 56442 + (816 + 12) / 6 = 113022 ∧ 4 * 56442 + 3 * ((816 + 12) / 6) = 226182 := by decide

/-- The out-of-sample test at n = 1056: D = (n + 3)(n + 12)/6 = 188502 is 6, 3, 17 modulo 17, 19, 23, and
    (2n + 7)(n + 12)/6 = 377182 is 3, 13, 5: the shifts found.  And the band's windows: 2·(5n/24)²/2 = 25n²/576. -/
theorem band_predictions : (1056 + 3) * (1056 + 12) = 6 * 188502 ∧ 188502 % 17 = 6 ∧ 188502 % 19 = 3 ∧ 188502 % 23 = 17
    ∧ (2 * 1056 + 7) * (1056 + 12) = 6 * 377182 ∧ 377182 % 17 = 3 ∧ 377182 % 19 = 13 ∧ 377182 % 23 = 5
    ∧ 24 * 170 = 5 * 816 ∧ 24 * 180 = 5 * 864 ∧ 24 * 190 = 5 * 912 := by decide

/-- The band offset in the reading 2^j (v + 1) − 1 is D_j = 2^j (n + 4)(n + 12)/12 − (n + 12)/6.  At n = 816 this gives
    56442, 113022, 226182 for j = 0, 1, 2 (measured before) and 452502, 905142 for j = 3, 4 (predicted, then found:
    synthesis/band_limit.log).  The total of the reading is T_j = 2^j n(n + 3)/2 − n, and 6·D_j exceeds T_j by less than
    T_j/50 at this size: the offset is a sixth of the total, with a correction that vanishes as n grows. -/
theorem band_series : (816 + 4) * (816 + 12) / 12 - (816 + 12) / 6 = 56442
    ∧ 2 * ((816 + 4) * (816 + 12) / 12) - (816 + 12) / 6 = 113022 ∧ 4 * ((816 + 4) * (816 + 12) / 12) - (816 + 12) / 6 = 226182
    ∧ 8 * ((816 + 4) * (816 + 12) / 12) - (816 + 12) / 6 = 452502 ∧ 16 * ((816 + 4) * (816 + 12) / 12) - (816 + 12) / 6 = 905142
    ∧ 12 ∣ (816 + 4) * (816 + 12) ∧ 16 * (816 * (816 + 3) / 2) - 816 = 5345616
    ∧ 5345616 < 6 * 905142 ∧ 50 * (6 * 905142 - 5345616) < 5345616 := by decide

/-! ### The band is a sixth of the side (WORKING_THEORY.md §4ab) -/

/-- A stretch of r gaps that are all equal to C has sum r·C, wherever it starts. -/
theorem constant_stretch (s : Nat → Nat) (C : Nat) (h : ∀ k, s k = C) (i : Nat) : ∀ r, pre s (i + r) = pre s i + r * C := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have e : pre s (i + (r + 1)) = pre s (i + r) + s (i + r) := rfl
    rw [e, ih, h, Nat.succ_mul]; omega

/-- 4717's even lanes (n = 16m): the two pairs of a period, (16m − 2 − 8i, 4 + 8i) and (16m − 6 − 8i, 8 + 8i), and in the
    other even block (8m − 2 − 8i, 8m + 4 + 8i) and (8m − 6 − 8i, 8m + 8 + 8i), all have sum 16m + 2 = n + 2. -/
theorem even_pairs_4717 (m i : Nat) (hi : i < m) : (16 * m - 2 - 8 * i) + (4 + 8 * i) = 16 * m + 2
    ∧ (16 * m - 6 - 8 * i) + (8 + 8 * i) = 16 * m + 2 ∧ (8 * m - 2 - 8 * i) + (8 * m + 4 + 8 * i) = 16 * m + 2
    ∧ (8 * m - 6 - 8 * i) + (8 * m + 8 + 8 * i) = 16 * m + 2 := by omega

/-- The sixth.  Let n = 12s + 12 (a size divisible by 12), and take r = s + 2 pairs of sum n + 2.  The stretch has
    L = 2r values and sum D = r(n + 2).  Then 6L = n + 12; 12D = (n + 2)(n + 12), the measured offset; and
    12D = n(n + 1) + 13n + 24, so with T = n(n + 1)/2 the total, 6D = T + (13n + 24)/2: the offset is a sixth of the
    total up to a term of order n. -/
theorem band_is_a_sixth (s : Nat) :
    6 * (2 * (s + 2)) = (12 * s + 12) + 12
    ∧ 12 * ((s + 2) * ((12 * s + 12) + 2)) = ((12 * s + 12) + 2) * ((12 * s + 12) + 12)
    ∧ 12 * ((s + 2) * ((12 * s + 12) + 2)) = (12 * s + 12) * ((12 * s + 12) + 1) + 13 * (12 * s + 12) + 24 := by
  refine ⟨by omega, ?_, ?_⟩ <;>
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] <;> omega

/-! ### Steps and levels (WORKING_THEORY.md §4ag): a K-step even part and its chain -/

/-- Slice j of a K-step even part holds the even values between a = j·W and a + W, paired as
    (a + W − 2 − 4i, a + 4 + 4i).  Every pair has the sum 2a + W + 2, that is (2j + 1)·W + 2. -/
theorem slice_pair (a W i : Nat) (h : 4 * i + 2 ≤ W) : (a + W - 2 - 4 * i) + (a + 4 + 4 * i) = 2 * a + W + 2 := by omega

/-- Adjacent slices halve the steps.  Slices 2j and 2j + 1 (starting at a and a + W) have pair sums 2a + W + 2 and
    2(a + W) + W + 2; laid alternately, the next level is constant on them and equals twice the pair sum of slice j of
    the shape with slices of width 2W (2a + 2W + 2).  So a K-step part laid in adjacent pairs is, one level down, the
    (K/2)-step part with every value doubled. -/
theorem adjacent_slices_halve (a W : Nat) : (2 * a + W + 2) + (2 * (a + W) + W + 2) = 2 * (2 * a + 2 * W + 2) := by omega

/-- Mirror slices flatten.  Slices starting at a and b with a + b + W = n (slice j and slice K − 1 − j) have pair sums
    adding to 2(n + 2): laid alternately, the next level is the flat shape with every value doubled. -/
theorem mirror_slices_flatten (a b W n : Nat) (h : a + b + W = n) : (2 * a + W + 2) + (2 * b + W + 2) = 2 * (n + 2) := by omega

/-- Stacked slices keep their steps: inside slice j the next level is 2·(2a + W + 2), so the K values stay K values at
    every level. -/
theorem stacked_slices_keep (a W : Nat) : (2 * a + W + 2) + (2 * a + W + 2) = 2 * (2 * a + W + 2) := by omega

/-- Three steps cannot give the standard two-step one level down.  With n = 3W the doubled two-step has the sums
    n + 4 and 3n + 4, that is 3W + 4 and 9W + 4; the sums of two of the three pair sums W + 2, 3W + 2, 5W + 2 are
    2W + 4, 4W + 4, 6W + 4, 8W + 4, 10W + 4, and none is 3W + 4 or 9W + 4 when W > 0. -/
theorem three_steps_no_two_step (W : Nat) (h : 0 < W) :
    3 * W + 4 ≠ 2 * W + 4 ∧ 3 * W + 4 ≠ 4 * W + 4 ∧ 3 * W + 4 ≠ 6 * W + 4 ∧ 3 * W + 4 ≠ 8 * W + 4 ∧ 3 * W + 4 ≠ 10 * W + 4
    ∧ 9 * W + 4 ≠ 2 * W + 4 ∧ 9 * W + 4 ≠ 4 * W + 4 ∧ 9 * W + 4 ≠ 6 * W + 4 ∧ 9 * W + 4 ≠ 8 * W + 4 ∧ 9 * W + 4 ≠ 10 * W + 4 := by
  omega

/-- With q colours (the residue of a prefix sum modulo q), the colours of a run's two ends fix the class of its sum. -/
theorem colour_fixes_class (a b a' b' q : Int) (h1 : a % q = a' % q) (h2 : b % q = b' % q) :
    (b - a) % q = (b' - a') % q := by
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

/-- The odd problem as 2v+1 and as 4v+3: runs of one length L with value sums s, s' collide in one form exactly when
    they collide in the other. -/
theorem forms_equal_length (s s' L : Nat) : 2 * s + L = 2 * s' + L ↔ 4 * s + 3 * L = 4 * s' + 3 * L := by omega

/-- In the form 2v+1 two colliding runs have lengths equal modulo 2. -/
theorem form1_lengths (s s' L L' : Nat) (h : 2 * s + L = 2 * s' + L') : L % 2 = L' % 2 := by omega

/-- In the form 4v+3 two colliding runs have lengths equal modulo 4. -/
theorem form2_lengths (s s' L L' : Nat) (h : 4 * s + 3 * L = 4 * s' + 3 * L') : L % 4 = L' % 4 := by omega

/-- Of the 10270 arrangements perfect as 2v+1, 10247 are perfect as 4v+3 and 23 are not. -/
theorem perfect_two_forms : 10247 + 23 = 10270 := by decide

/-! ### The colour of a level modulo 3 (synthesis/level_colour.log, FAM-103) -/

/-- The left pair sums' prefix sums are the arrangement's prefix sums at the even places, so they have the same
    residues modulo 3 (or any modulus): a level's colour is the colour of a sub-family of the original's points. -/
theorem level_colour_left (v : Nat → Nat) (j q : Nat) : pre (pairL v) j % q = pre v (2 * j) % q := by
  rw [left_is_pairsum]

/-- The right pair sums' prefix sums are those at the odd places, shifted by the first value. -/
theorem level_colour_right (v : Nat → Nat) (j q : Nat) : (v 0 + pre (pairR v) j) % q = pre v (2 * j + 1) % q := by
  rw [right_is_pairsum]

/-- Halving doubles the residue modulo 3: if s = 2h then h ≡ 2s.  So halving a level's pair sums keeps class 0 and
    swaps classes 1 and 2, and it can never make a new class: the colour stays a colour modulo 3. -/
theorem halving_mod3 (h s : Nat) (e : s = 2 * h) :
    h % 3 = (2 * s) % 3 ∧ (s % 3 = 0 → h % 3 = 0) ∧ (s % 3 = 1 → h % 3 = 2) ∧ (s % 3 = 2 → h % 3 = 1) := by omega

/-- And the parity of a halved sum is not fixed by the sum's residue modulo 4 being even: s = 2h is 0 or 2 modulo 4
    as h is even or odd.  Below the top, the two-colouring is a colouring modulo 4 of the level above. -/
theorem halving_parity (h s : Nat) (e : s = 2 * h) : (h % 2 = 0 ↔ s % 4 = 0) ∧ (h % 2 = 1 ↔ s % 4 = 2) := by omega

end FlatForm

#print axioms FlatForm.left_is_pairsum
#print axioms FlatForm.right_is_pairsum
#print axioms FlatForm.lv_pair
#print axioms FlatForm.level_condition
#print axioms FlatForm.left_dead
#print axioms FlatForm.band
#print axioms FlatForm.live_run
#print axioms FlatForm.live_distinct
#print axioms FlatForm.minority_at_least
#print axioms FlatForm.two_block_cap
#print axioms FlatForm.no_link_of_cross_distinct
#print axioms FlatForm.left_live_is_targets
#print axioms FlatForm.balanced_left_short

/-
PairsLemma.lean — forced coincidences of odd-sum runs (ODD-1, ODD-3), from the two-colouring.

Core Lean 4 only (no Mathlib).  Compile with:  lean PairsLemma.lean

`pre v j` is the sum of the first j values.  A run is a pair of positions a < b; its sum is
pre v b - pre v a.  A position is an E point if its prefix sum is even, an O point if odd.
An EE run joins two E points, an OO run two O points (both have even sums); a run between the
colours has an odd sum (TwoGrids.lean).

Proved here, for any positive values:
  * `pairs`            if an EE run (k, i) and an OO run (l, j) have one sum, then the two runs
                       between k and l and between i and j are genuine runs, different, with one
                       odd sum
  * `coincidence`      the same as a statement of existence: two different odd-sum runs with one sum
  * `forced_of_cover`  if every even number up to M is the sum of an EE run (no holes), every OO
                       run with sum at most M gives such a coincidence, through its own end points
  * `single_value`     an OO run whose sum is one of the values, standing between two E points,
                       gives a coincidence
and for a 5 : 3 build with the odd values first (the first m values odd):
  * `odd_block_parity` pre v j has the parity of j for j <= m, so the O points of the odd block
                       are its odd positions
  * `five_three_forced` with no holes up to M, every two odd positions p < q <= m whose run has
                       sum at most M give a coincidence; these are C(ceil(m/2), 2) pairs of
                       equal odd-sum runs, C(n/4, 2) for m = n/2

So an arrangement in this class cannot have both an even grid without holes and all odd-sum
runs distinct.  Not in Lean: the number of distinct sums.  The step from one coincidence to
"distinct odd sums <= odd runs - 1" is immediate but uses the list machinery of OEUpper.lean
and is not formalised here; how many sums the pairs cost (ODD-7) is open.
-/

namespace PairsLemma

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

/-- The pairs lemma.  An EE run (k, i) and an OO run (l, j) with one sum give two different
    runs, between k and l and between i and j, with one odd sum. -/
theorem pairs (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (k i l j : Nat)
    (hki : k < i) (hlj : l < j)
    (hk : pre v k % 2 = 0) (hi : pre v i % 2 = 0) (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1)
    (heq : pre v i - pre v k = pre v j - pre v l) :
    (k < l ∧ i < j ∧ pre v l - pre v k = pre v j - pre v i ∧ (pre v l - pre v k) % 2 = 1) ∨
    (l < k ∧ j < i ∧ pre v k - pre v l = pre v i - pre v j ∧ (pre v k - pre v l) % 2 = 1) := by
  have h1 := pre_lt v hpos hki
  have h2 := pre_lt v hpos hlj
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

/-- Two different runs with one odd sum. -/
def Coincidence (v : Nat → Nat) : Prop :=
  ∃ a b c d, a < b ∧ c < d ∧ (a ≠ c ∨ b ≠ d) ∧
    pre v b - pre v a = pre v d - pre v c ∧ (pre v b - pre v a) % 2 = 1

theorem coincidence (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (k i l j : Nat)
    (hki : k < i) (hlj : l < j)
    (hk : pre v k % 2 = 0) (hi : pre v i % 2 = 0) (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1)
    (heq : pre v i - pre v k = pre v j - pre v l) : Coincidence v := by
  rcases pairs v hpos k i l j hki hlj hk hi hl hj heq with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨k, l, i, j, a, b, Or.inl (by omega), c, d⟩
  · exact ⟨l, k, j, i, a, b, Or.inl (by omega), c, d⟩

/-- No holes: every even number from 2 to M is the sum of an EE run. -/
def EvenCover (v : Nat → Nat) (M : Nat) : Prop :=
  ∀ s, 0 < s → s ≤ M → s % 2 = 0 →
    ∃ k i, k < i ∧ pre v k % 2 = 0 ∧ pre v i % 2 = 0 ∧ pre v i - pre v k = s

/-- With no holes up to M, every OO run with sum at most M gives two different odd-sum runs
    with one sum, one ending or starting at l and the other at j. -/
theorem forced_of_cover (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (M : Nat) (hc : EvenCover v M)
    (l j : Nat) (hlj : l < j) (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1)
    (hM : pre v j - pre v l ≤ M) :
    ∃ k i, (k < l ∧ i < j ∧ pre v l - pre v k = pre v j - pre v i ∧ (pre v l - pre v k) % 2 = 1) ∨
           (l < k ∧ j < i ∧ pre v k - pre v l = pre v i - pre v j ∧ (pre v k - pre v l) % 2 = 1) := by
  have h2 := pre_lt v hpos hlj
  obtain ⟨k, i, hki, hk, hi, hs⟩ := hc (pre v j - pre v l) (by omega) hM (by omega)
  exact ⟨k, i, pairs v hpos k i l j hki hlj hk hi hl hj hs⟩

/-- An OO run whose sum is one of the values, standing between two E points. -/
theorem single_value (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (l j q : Nat) (hlj : l < j)
    (hl : pre v l % 2 = 1) (hj : pre v j % 2 = 1) (hq : pre v q % 2 = 0)
    (hv : v q = pre v j - pre v l) : Coincidence v := by
  have h2 := pre_lt v hpos hlj
  have e : pre v (q + 1) = pre v q + v q := rfl
  exact coincidence v hpos q (q + 1) l j (by omega) hlj hq (by omega) hl hj (by omega)

/-! ### 5 : 3 builds with the odd values first -/

/-- In the odd block the prefix sum has the parity of the position. -/
theorem odd_block_parity (v : Nat → Nat) (m : Nat) (hodd : ∀ t, t < m → v t % 2 = 1) :
    ∀ j, j ≤ m → pre v j % 2 = j % 2 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have := ih (by omega)
    have := hodd j (by omega)
    simp only [pre]; omega

/-- With the first m values odd and no holes up to M: any two odd positions p < q ≤ m whose
    run has sum at most M are the ends of two different odd-sum runs with one sum. -/
theorem five_three_forced (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (m M : Nat)
    (hodd : ∀ t, t < m → v t % 2 = 1) (hc : EvenCover v M)
    (p q : Nat) (hpq : p < q) (hq : q ≤ m) (hp1 : p % 2 = 1) (hq1 : q % 2 = 1)
    (hM : pre v q - pre v p ≤ M) :
    ∃ k i, (k < p ∧ i < q ∧ pre v p - pre v k = pre v q - pre v i ∧ (pre v p - pre v k) % 2 = 1) ∨
           (p < k ∧ q < i ∧ pre v k - pre v p = pre v i - pre v q ∧ (pre v k - pre v p) % 2 = 1) := by
  have hp := odd_block_parity v m hodd p (by omega)
  have hq' := odd_block_parity v m hodd q hq
  exact forced_of_cover v hpos M hc p q hpq (by omega) (by omega) hM

/-- Hence such a build has a coincidence as soon as it has three odd values in front. -/
theorem five_three_coincidence (v : Nat → Nat) (hpos : ∀ t, 0 < v t) (m M : Nat)
    (hodd : ∀ t, t < m → v t % 2 = 1) (hc : EvenCover v M) (hm : 3 ≤ m)
    (hM : pre v 3 - pre v 1 ≤ M) : Coincidence v := by
  rcases five_three_forced v hpos m M hodd hc 1 3 (by omega) hm rfl rfl hM with
    ⟨k, i, ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩⟩
  · exact ⟨k, 1, i, 3, a, b, Or.inr (by omega), c, d⟩
  · exact ⟨1, k, 3, i, a, b, Or.inl (by omega), c, d⟩

end PairsLemma

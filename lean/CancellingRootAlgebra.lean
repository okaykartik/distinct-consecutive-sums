/-!
# The algebra of the cancelling root of a delay chain

Reviewer 1 of the graduate review of 2026-12-20; Theorem B of
`review/grad_review_2026-12-20/reviewer_1/BOOK_PROOF.md` (claims `CNT-69`, `FAM-183`, `FAM-188`).
Core Lean 4 only: no imports, no Mathlib, no `sorry`, no `native_decide`, no axiom of its own.
Checked with `lean -M 4000 CancellingRootAlgebra.lean` (Lean 4.37.0 and 4.37.1), zero warnings.

Setting.  `p` and `g` are integers (`p` need not be prime), `d` is the delay, and `w : ℕ → ℤ` is any sequence
with `w (k+1) ≡ g · w k (mod p)` (`PowSeq`).  Both `w k = g^k` and the residues `w k = g^k mod p` that the chain
is built from are such sequences (`powSeq_pow`, `powSeq_residue`).  `g` is a *cancelling root* when
`g^d + 2 (g^(d-1) + … + 1) ≡ 0 (mod p)` (`Cancelling`).

The delay-`d` chain has two strands of prefix sums (`CNT-67`, `delayChain_bulk_prefix_wide` and
`delayChain_bulk_prefix_narrow` in `lean_oe/DelayWelchAffineChains.lean`, there for the residues `g^(k+1) mod p`):

    PH t = t (2m+1) + (d+1) m + X t,   X t = w t + … + w (t+d)         (prefix index d+1+2t)
    PL t = (t+1)(2m+1) + d m + Y t,    Y t = w (t+1) + … + w (t+d)     (prefix index d+2+2t)

They are definitions here (`PH`, `PL`).  The last section proves that the prefix sums of any sequence with the
head and bulk of the chain are these two strands (`strands`), so the file is self-contained from the entries of the
arrangement to the pinned sum (`chain_odd_pinned_sum`).  No statement needs `π` to be a permutation.

What is proved (names in brackets):
* `w (k+d) ≡ −2 (w k + … + w (k+d−1))`  [`cancel_next`], `w (k+d+1) ≡ 2 w k − w (k+d)`  [`cancel_recurrence`],
  `X t ≡ −(w t + … + w (t+d−1))`, that is `X_t ≡ −Y_{t−1}`  [`X_add_window`];
* an `HL` run (from `PH t` to `PL (t+h)`) and an `LH` run (from `PL u` to `PH (u+h+1)`) have equal sums exactly
  when `Y (t+h) + Y u + 1 = X t + X (u+h+1)`  [`odd_condition`], and then
  `G · (w (t+h+1) + w (u+1) + w t + w (u+h+1)) ≡ −1`, `G = 1 + g + … + g^(d−1)`  [`odd_pinned_sum`];
* an `HH` run and an `LL` run have equal sums exactly when `X (t+h) − X t = Y (u+h) − Y u`: no constant
  [`even_condition`], and then `G · (w (t+h) − w t + w (u+h+1) − w (u+1)) ≡ 0`  [`even_no_shift`];
* `d = 1`: the four first powers add up to `−1`  [`pinned_sum_d1`];
  `d = 2`: `g` is cancelling iff `(g+1)² ≡ −1`  [`cancelling_two_iff`], and the four first powers add up to
  `i = g + 1`  [`pinned_sum_d2`];
* `d = 2`, no short vector: `k₀ + k₁ g ≡ 0` forces `p ∣ (k₀ − k₁)² + k₁²`  [`norm_d2`], so a non-zero `(k₀, k₁)`
  has `(k₀ − k₁)² + k₁² ≥ p`  [`no_short_vector_d2`], and none exists with `|k₀|, |k₁| ≤ H`, `5H² < p`
  [`no_small_frequency_d2`]; in particular `i² + 1 ≥ p` for the pinned residue  [`pinned_residue_not_small`].
* the prefix sums of the head and the bulk are `PH`, `PL`  [`psum_head`, `strands`], and for the residues
  `g^k mod p` equal `HL` and `LH` runs of the arrangement pin the sum  [`chain_odd_pinned_sum`].

Scope: `AFFINE-DESIGN` (`SCOPES.md` §1): one named construction, the delay-`d` chain at a cancelling root, at
every modulus and in every reading `A·v + B` (the statements are about run sums of one length).  Claim `CNT-69`.
Nothing here is a statement about a limit, and nothing bounds `c`, `c_odd` or the best count of any reading over
every permutation.
-/

set_option autoImplicit false

namespace E34CancellingRoot

/-- `win w t len = w t + w (t+1) + … + w (t+len−1)`. -/
def win (w : Nat → Int) (t : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => win w t len + w (t + len)

/-- `geom g d = 1 + g + … + g^(d−1)`. -/
def geom (g : Int) : Nat → Int
  | 0 => 0
  | d + 1 => geom g d + g ^ d

/-- `w (k+1) ≡ g · w k (mod p)` for every `k`. -/
def PowSeq (p g : Int) (w : Nat → Int) : Prop := ∀ k, p ∣ w (k + 1) - g * w k

/-- The cancelling-root rule `g^d + 2 (g^(d−1) + … + 1) ≡ 0 (mod p)`. -/
def Cancelling (p g : Int) (d : Nat) : Prop := p ∣ g ^ d + 2 * geom g d

/-- The high strand of prefix sums (prefix index `d + 1 + 2t`). -/
def PH (m : Int) (d : Nat) (w : Nat → Int) (t : Nat) : Int :=
  (t : Int) * (2 * m + 1) + ((d : Int) + 1) * m + win w t (d + 1)

/-- The low strand of prefix sums (prefix index `d + 2 + 2t`). -/
def PL (m : Int) (d : Nat) (w : Nat → Int) (t : Nat) : Int :=
  ((t : Int) + 1) * (2 * m + 1) + (d : Int) * m + win w (t + 1) d

/-! ## The two kinds of power sequence -/

theorem powSeq_pow (p g : Int) : PowSeq p g (fun k => g ^ k) := by
  intro k
  exact ⟨0, by grind⟩

theorem powSeq_residue (p g : Int) : PowSeq p g (fun k => g ^ k % p) := by
  intro k
  have h1 : p ∣ g ^ (k + 1) % p - g ^ (k + 1) := Int.dvd_emod_sub_self
  have h2 : p ∣ g ^ k % p - g ^ k := Int.dvd_emod_sub_self
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  exact ⟨c1 - g * c2, by grind⟩

/-! ## Windows of a power sequence -/

theorem win_succ_left (w : Nat → Int) (t : Nat) :
    ∀ len, win w (t + 1) len = win w t len - w t + w (t + len)
  | 0 => by simp [win]; omega
  | len + 1 => by
    have ih := win_succ_left w t len
    have e : t + 1 + len = t + (len + 1) := by omega
    simp only [win, ih, e]
    grind

theorem powSeq_shift (p g : Int) (w : Nat → Int) (hw : PowSeq p g w) (k : Nat) :
    ∀ j, p ∣ w (k + j) - g ^ j * w k
  | 0 => ⟨0, by simp⟩
  | j + 1 => by
    obtain ⟨c1, hc1⟩ := powSeq_shift p g w hw k j
    obtain ⟨c2, hc2⟩ := hw (k + j)
    have e : k + (j + 1) = k + j + 1 := by omega
    rw [e]
    exact ⟨c2 + g * c1, by grind⟩

/-- A window of `d` terms is `G · (its first term)` modulo `p`. -/
theorem win_geom (p g : Int) (w : Nat → Int) (hw : PowSeq p g w) (k : Nat) :
    ∀ d, p ∣ win w k d - geom g d * w k
  | 0 => ⟨0, by simp [win, geom]⟩
  | d + 1 => by
    obtain ⟨c1, hc1⟩ := win_geom p g w hw k d
    obtain ⟨c2, hc2⟩ := powSeq_shift p g w hw k d
    simp only [win, geom]
    exact ⟨c1 + c2, by grind⟩

/-! ## The cancelling root -/

/-- `w (k+d) ≡ −2 (w k + … + w (k+d−1))`: the term after a window is minus twice the window. -/
theorem cancel_next (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (k : Nat) : p ∣ w (k + d) + 2 * win w k d := by
  obtain ⟨c0, hc0⟩ := hc
  obtain ⟨c1, hc1⟩ := win_geom p g w hw k d
  obtain ⟨c2, hc2⟩ := powSeq_shift p g w hw k d
  exact ⟨c2 + 2 * c1 + c0 * w k, by grind⟩

/-- `w (k+d+1) ≡ 2 w k − w (k+d)`. -/
theorem cancel_recurrence (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (k : Nat) : p ∣ w (k + d + 1) - 2 * w k + w (k + d) := by
  obtain ⟨c1, hc1⟩ := cancel_next p g d w hw hc k
  obtain ⟨c2, hc2⟩ := cancel_next p g d w hw hc (k + 1)
  have hs := win_succ_left w k d
  have e : k + 1 + d = k + d + 1 := by omega
  rw [e] at hc2
  exact ⟨c2 - c1, by grind⟩

/-- `X t + (w t + … + w (t+d−1)) ≡ 0`, that is `X_t ≡ −Y_{t−1}`. -/
theorem X_add_window (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (t : Nat) : p ∣ win w t (d + 1) + win w t d := by
  obtain ⟨c1, hc1⟩ := cancel_next p g d w hw hc t
  simp only [win]
  exact ⟨c1, by grind⟩

/-- `X t ≡ −G · w t`. -/
theorem X_geom (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (t : Nat) : p ∣ win w t (d + 1) + geom g d * w t := by
  obtain ⟨c1, hc1⟩ := X_add_window p g d w hw hc t
  obtain ⟨c2, hc2⟩ := win_geom p g w hw t d
  exact ⟨c1 - c2, by grind⟩

/-! ## The exact conditions for two runs of one length -/

/-- **Odd lengths.**  The run from `PH t` to `PL (t+h)` and the run from `PL u` to `PH (u+h+1)` (both of length
    `2h+1`) have equal sums exactly when `Y (t+h) + Y u + 1 = X t + X (u+h+1)`. -/
theorem odd_condition (m : Int) (d : Nat) (w : Nat → Int) (t h u : Nat) :
    (PL m d w (t + h) - PH m d w t = PH m d w (u + h + 1) - PL m d w u) ↔
      (win w (t + h + 1) d + win w (u + 1) d + 1 = win w t (d + 1) + win w (u + h + 1) (d + 1)) := by
  unfold PL PH
  constructor <;> intro h0 <;> grind

/-- **Even lengths.**  The run from `PH t` to `PH (t+h)` and the run from `PL u` to `PL (u+h)` have equal sums
    exactly when `X (t+h) − X t = Y (u+h) − Y u`: there is no constant term. -/
theorem even_condition (m : Int) (d : Nat) (w : Nat → Int) (t h u : Nat) :
    (PH m d w (t + h) - PH m d w t = PL m d w (u + h) - PL m d w u) ↔
      (win w (t + h) (d + 1) - win w t (d + 1) = win w (u + h + 1) d - win w (u + 1) d) := by
  unfold PL PH
  constructor <;> intro h0 <;> grind

/-- **The pinned sum.**  If an `HL` run and an `LH` run of one length are equal, the first terms
    `a = w (t+h+1)`, `b = w (u+1)`, `c = w t`, `e = w (u+h+1)` of the four windows satisfy `G (a + b + c + e) ≡ −1`. -/
theorem odd_pinned_sum (p g m : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (t h u : Nat)
    (heq : PL m d w (t + h) - PH m d w t = PH m d w (u + h + 1) - PL m d w u) :
    p ∣ geom g d * (w (t + h + 1) + w (u + 1) + w t + w (u + h + 1)) + 1 := by
  have h0 := (odd_condition m d w t h u).mp heq
  obtain ⟨c1, hc1⟩ := win_geom p g w hw (t + h + 1) d
  obtain ⟨c2, hc2⟩ := win_geom p g w hw (u + 1) d
  obtain ⟨c3, hc3⟩ := X_geom p g d w hw hc t
  obtain ⟨c4, hc4⟩ := X_geom p g d w hw hc (u + h + 1)
  exact ⟨c3 + c4 - c1 - c2, by grind⟩

/-- **No shift at even lengths.**  If an `HH` run and an `LL` run of one length are equal then
    `G (w (t+h) − w t + w (u+h+1) − w (u+1)) ≡ 0`: the condition is homogeneous. -/
theorem even_no_shift (p g m : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (t h u : Nat)
    (heq : PH m d w (t + h) - PH m d w t = PL m d w (u + h) - PL m d w u) :
    p ∣ geom g d * (w (t + h) - w t + w (u + h + 1) - w (u + 1)) := by
  have h0 := (even_condition m d w t h u).mp heq
  obtain ⟨c1, hc1⟩ := X_geom p g d w hw hc (t + h)
  obtain ⟨c2, hc2⟩ := X_geom p g d w hw hc t
  obtain ⟨c3, hc3⟩ := win_geom p g w hw (u + h + 1) d
  obtain ⟨c4, hc4⟩ := win_geom p g w hw (u + 1) d
  exact ⟨c1 - c2 - c3 + c4, by grind⟩

/-! ## Delay 1 and delay 2 -/

theorem cancelling_one_iff (p g : Int) : Cancelling p g 1 ↔ p ∣ g + 2 := by
  unfold Cancelling
  have e : g ^ 1 + 2 * geom g 1 = g + 2 := by simp only [geom]; grind
  rw [e]

theorem cancelling_two_iff (p g : Int) : Cancelling p g 2 ↔ p ∣ (g + 1) * (g + 1) + 1 := by
  unfold Cancelling
  have e : g ^ 2 + 2 * geom g 2 = (g + 1) * (g + 1) + 1 := by simp only [geom]; grind
  rw [e]

/-- Delay 1 (the open chain): the four first terms add up to `−1`. -/
theorem pinned_sum_d1 (p g m : Int) (w : Nat → Int) (hw : PowSeq p g w) (hc : Cancelling p g 1)
    (t h u : Nat) (heq : PL m 1 w (t + h) - PH m 1 w t = PH m 1 w (u + h + 1) - PL m 1 w u) :
    p ∣ (w (t + h + 1) + w (u + 1) + w t + w (u + h + 1)) + 1 := by
  have h0 := odd_pinned_sum p g m 1 w hw hc t h u heq
  have e : geom g 1 = 1 := by simp only [geom]; grind
  rw [e] at h0
  simpa using h0

/-- Delay 2: the four first terms add up to `i = g + 1`, a square root of `−1`. -/
theorem pinned_sum_d2 (p g m : Int) (w : Nat → Int) (hw : PowSeq p g w) (hc : Cancelling p g 2)
    (t h u : Nat) (heq : PL m 2 w (t + h) - PH m 2 w t = PH m 2 w (u + h + 1) - PL m 2 w u) :
    p ∣ (w (t + h + 1) + w (u + 1) + w t + w (u + h + 1)) - (g + 1) := by
  obtain ⟨c0, hc0⟩ := odd_pinned_sum p g m 2 w hw hc t h u heq
  obtain ⟨c1, hc1⟩ := (cancelling_two_iff p g).mp hc
  have e : geom g 2 = g + 1 := by simp only [geom]; grind
  rw [e] at hc0
  exact ⟨c1 * (w (t + h + 1) + w (u + 1) + w t + w (u + h + 1)) - (g + 1) * c0, by grind⟩

/-! ## Delay 2: the lattice of windows has no short vector -/

/-- If `(g+1)² ≡ −1` and `k₀ + k₁ g ≡ 0 (mod p)` then `p` divides the norm `(k₀ − k₁)² + k₁²`. -/
theorem norm_d2 (p g k0 k1 : Int) (hi : p ∣ (g + 1) * (g + 1) + 1) (hk : p ∣ k0 + k1 * g) :
    p ∣ (k0 - k1) * (k0 - k1) + k1 * k1 := by
  obtain ⟨c1, hc1⟩ := hi
  obtain ⟨c2, hc2⟩ := hk
  exact ⟨c2 * (k0 - k1 - k1 * (g + 1)) + k1 * k1 * c1, by grind⟩

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem sq_pos_of_ne (x : Int) (h : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with h1 | h1 | h1
  · exact Int.mul_pos_of_neg_of_neg h1 h1
  · exact absurd h1 h
  · exact Int.mul_pos h1 h1

private theorem sq_le_sq (x B : Int) (h1 : -B ≤ x) (h2 : x ≤ B) : x * x ≤ B * B := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_le_mul h2 h2 h (by omega)
  · have h3 : (-x) * (-x) ≤ B * B := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- A non-zero frequency `(k₀, k₁)` with `k₀ + k₁ g ≡ 0 (mod p)` has norm at least `p`. -/
theorem no_short_vector_d2 (p g k0 k1 : Int) (hi : p ∣ (g + 1) * (g + 1) + 1)
    (hk : p ∣ k0 + k1 * g) (hne : k0 ≠ 0 ∨ k1 ≠ 0) :
    p ≤ (k0 - k1) * (k0 - k1) + k1 * k1 := by
  have hdvd := norm_d2 p g k0 k1 hi hk
  have hpos : 0 < (k0 - k1) * (k0 - k1) + k1 * k1 := by
    by_cases h1 : k1 = 0
    · have h0 : k0 ≠ 0 := by
        rcases hne with h | h
        · exact h
        · exact absurd h1 h
      have ha : 0 < (k0 - k1) * (k0 - k1) := sq_pos_of_ne (k0 - k1) (by omega)
      have hb := sq_nonneg k1
      omega
    · have ha := sq_nonneg (k0 - k1)
      have hb := sq_pos_of_ne k1 h1
      omega
  exact Int.le_of_dvd hpos hdvd

/-- No non-zero frequency with `|k₀|, |k₁| ≤ H` and `5H² < p` kills a window of the delay-2 chain. -/
theorem no_small_frequency_d2 (p g k0 k1 H : Int) (hi : p ∣ (g + 1) * (g + 1) + 1)
    (hk : p ∣ k0 + k1 * g) (h0 : -H ≤ k0 ∧ k0 ≤ H) (h1 : -H ≤ k1 ∧ k1 ≤ H) (hH : 5 * (H * H) < p) :
    k0 = 0 ∧ k1 = 0 := by
  by_cases hne : k0 ≠ 0 ∨ k1 ≠ 0
  · have hp := no_short_vector_d2 p g k0 k1 hi hk hne
    have ha : (k0 - k1) * (k0 - k1) ≤ (2 * H) * (2 * H) := sq_le_sq (k0 - k1) (2 * H) (by omega) (by omega)
    have hb : k1 * k1 ≤ H * H := sq_le_sq k1 H h1.1 h1.2
    have e : (2 * H) * (2 * H) = 4 * (H * H) := by grind
    omega
  · constructor <;> omega

/-- The pinned residue of delay 2 is never small: `i² ≡ −1 (mod p)` forces `i² + 1 ≥ p`. -/
theorem pinned_residue_not_small (p i : Int) (hi : p ∣ i * i + 1) : p ≤ i * i + 1 := by
  have hpos : 0 < i * i + 1 := by
    have := sq_nonneg i
    omega
  exact Int.le_of_dvd hpos hi

/-! ## The statements for the chain's own residues `g^k mod p` -/

/-- The residues the chain is built from: equal `HL` and `LH` runs pin the four first residues. -/
theorem residue_odd_pinned_sum (p g m : Int) (d : Nat) (hc : Cancelling p g d) (t h u : Nat)
    (heq : PL m d (fun k => g ^ k % p) (t + h) - PH m d (fun k => g ^ k % p) t =
      PH m d (fun k => g ^ k % p) (u + h + 1) - PL m d (fun k => g ^ k % p) u) :
    p ∣ geom g d * (g ^ (t + h + 1) % p + g ^ (u + 1) % p + g ^ t % p + g ^ (u + h + 1) % p) + 1 :=
  odd_pinned_sum p g m d (fun k => g ^ k % p) (powSeq_residue p g) hc t h u heq

/-- The residues satisfy the recurrence `w (k+d+1) ≡ 2 w k − w (k+d)`. -/
theorem residue_cancel_recurrence (p g : Int) (d : Nat) (hc : Cancelling p g d) (k : Nat) :
    p ∣ g ^ (k + d + 1) % p - 2 * (g ^ k % p) + g ^ (k + d) % p :=
  cancel_recurrence p g d (fun k => g ^ k % p) (powSeq_residue p g) hc k

/-! ## From the arrangement to the two strands

`π` is any integer sequence whose first `d + 1` entries are `m + w k` and whose next entries alternate
`m + 1 − w t` (position `d + 1 + 2t`) and `m + w (t + d + 1)` (position `d + 2 + 2t`) for `t < T`: the head and
the bulk of the delay-`d` antipodal chain.  Its prefix sums are the two strands. -/

/-- Prefix sums: `psum π k = π 0 + … + π (k−1)`. -/
def psum (π : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => psum π k + π k

theorem psum_succ (π : Nat → Int) (k : Nat) : psum π (k + 1) = psum π k + π k := rfl

theorem psum_head (m : Int) (d : Nat) (w π : Nat → Int)
    (hhead : ∀ k, k ≤ d → π k = m + w k) :
    ∀ j, j ≤ d + 1 → psum π j = (j : Int) * m + win w 0 j
  | 0, _ => by simp [psum, win]
  | j + 1, hj => by
    have ih := psum_head m d w π hhead j (by omega)
    have hv := hhead j (by omega)
    have e : 0 + j = j := by omega
    simp only [psum, win, ih, hv, e]
    grind

/-- **The two strands.**  `psum π (d+1+2t) = PH t` for `t ≤ T`, and `psum π (d+2+2t) = PL t` for `t < T`. -/
theorem strands (m : Int) (d T : Nat) (w π : Nat → Int)
    (hhead : ∀ k, k ≤ d → π k = m + w k)
    (hlow : ∀ t, t < T → π (d + 1 + 2 * t) = m + 1 - w t)
    (hhigh : ∀ t, t < T → π (d + 2 + 2 * t) = m + w (t + d + 1)) :
    ∀ t, t ≤ T → psum π (d + 1 + 2 * t) = PH m d w t ∧
      (t < T → psum π (d + 2 + 2 * t) = PL m d w t)
  | 0, _ => by
    have h0 := psum_head m d w π hhead (d + 1) (by omega)
    have hH : psum π (d + 1 + 2 * 0) = PH m d w 0 := by
      have e : d + 1 + 2 * 0 = d + 1 := by omega
      rw [e, h0]
      unfold PH
      grind
    refine ⟨hH, ?_⟩
    intro hT
    have hv := hlow 0 hT
    have hs := win_succ_left w 0 d
    have e1 : d + 2 + 2 * 0 = (d + 1 + 2 * 0) + 1 := by omega
    have e2 : 0 + d = d := by omega
    rw [e1, psum_succ, hH, hv]
    unfold PH PL
    simp only [win, e2] at hs ⊢
    grind
  | t + 1, ht => by
    obtain ⟨_, ihL⟩ := strands m d T w π hhead hlow hhigh t (by omega)
    have hL := ihL (by omega)
    have hv := hhigh t (by omega)
    have hH : psum π (d + 1 + 2 * (t + 1)) = PH m d w (t + 1) := by
      have e1 : d + 1 + 2 * (t + 1) = (d + 2 + 2 * t) + 1 := by omega
      have e2 : t + 1 + d = t + d + 1 := by omega
      rw [e1, psum_succ, hL, hv]
      unfold PH PL
      simp only [win, e2]
      grind
    refine ⟨hH, ?_⟩
    intro hT
    have hv2 := hlow (t + 1) hT
    have hs := win_succ_left w (t + 1) d
    have e1 : d + 2 + 2 * (t + 1) = (d + 1 + 2 * (t + 1)) + 1 := by omega
    rw [e1, psum_succ, hH, hv2]
    unfold PH PL
    simp only [win] at hs ⊢
    grind

/-- **From the arrangement to the pinned sum.**  For a sequence with the head and bulk of the delay-`d` chain built
    on the residues `w k = g^k mod p` of a cancelling root: if the run of length `2h+1` that starts after
    `d + 1 + 2t` entries and the run of the same length that starts after `d + 2 + 2u` entries have equal sums,
    then `G · (w (t+h+1) + w (u+1) + w t + w (u+h+1)) ≡ −1 (mod p)`. -/
theorem chain_odd_pinned_sum (p g m : Int) (d T : Nat) (π : Nat → Int)
    (hhead : ∀ k, k ≤ d → π k = m + g ^ k % p)
    (hlow : ∀ t, t < T → π (d + 1 + 2 * t) = m + 1 - g ^ t % p)
    (hhigh : ∀ t, t < T → π (d + 2 + 2 * t) = m + g ^ (t + d + 1) % p)
    (hc : Cancelling p g d) (t h u : Nat) (ht : t + h < T) (hu : u + h + 1 ≤ T)
    (heq : psum π (d + 2 + 2 * (t + h)) - psum π (d + 1 + 2 * t) =
      psum π (d + 1 + 2 * (u + h + 1)) - psum π (d + 2 + 2 * u)) :
    p ∣ geom g d * (g ^ (t + h + 1) % p + g ^ (u + 1) % p + g ^ t % p + g ^ (u + h + 1) % p) + 1 := by
  have hs := strands m d T (fun k => g ^ k % p) π hhead hlow hhigh
  have h1 := (hs (t + h) (by omega)).2 ht
  have h2 := (hs t (by omega)).1
  have h3 := (hs (u + h + 1) hu).1
  have h4 := (hs u (by omega)).2 (by omega)
  rw [h1, h2, h3, h4] at heq
  exact residue_odd_pinned_sum p g m d hc t h u heq

end E34CancellingRoot

open E34CancellingRoot in
#print axioms odd_pinned_sum
open E34CancellingRoot in
#print axioms even_no_shift
open E34CancellingRoot in
#print axioms cancel_recurrence
open E34CancellingRoot in
#print axioms pinned_sum_d2
open E34CancellingRoot in
#print axioms no_small_frequency_d2
open E34CancellingRoot in
#print axioms residue_odd_pinned_sum
open E34CancellingRoot in
#print axioms chain_odd_pinned_sum

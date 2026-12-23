import CyclicDelayChain
import RigidTerm
import CancellingRootAlgebra

/-!
# The exact even-length law of the cyclic delay chain at a cancelling root, at every cut

Core Lean 4 only (`v4.37.0`): no Mathlib, no `sorry`, no `native_decide`, no axiom of its own.
`IsPerm`, `rangeSum` (`OEUpper.lean`), `PrimeNat`, `IsPrimRoot` (`BundleA.lean`), `cyclicDelayChainPerm`,
`cutPerm`, `cycIdx`, `cyclicWindow`, `welchPowIdx` (`CyclicDelayChain.lean`), `win`, `geom`, `PowSeq`,
`Cancelling` (`CancellingRootAlgebra.lean`) and `distinctCount`, `equalPairs` (`RigidTerm.lean`) are reused
unchanged.  `RigidTerm.lean` holds the same law for the open delay chain.

Scope: `AFFINE-DESIGN` (`SCOPES.md` §1).  Every statement in this file is about ONE named construction, the cyclic
delay chain (ledger row `FAM-190`) on the residues `w(t) = g^t mod p` of a cancelling primitive root, and the
linear arrangements obtained by cutting it; the general theorems hold at every odd prime `p`, the instances at
the primes listed below.  Nothing here is a statement about the best count of a reading over all permutations,
about a limit, or about the constant `c` of Erdős problem 34.

Setting.  `p` is an odd prime, `m = p - 1`, `h = m / 2`, `g` a primitive root modulo `p`, `d < m` the delay, and
`g^(d+1) + g^d ≡ 2 (mod p)` (`CancellingPrimRoot p g d`).  `w(u) = g^u mod p` (indices mod `m`),
`W(u) = w(u-1) + … + w(u-d)` (`cyclicWindow (p-1) (welchPowIdx p g) d u`), `W'(u) = W(u) + w(u)`.
The necklace is `cyclicDelayChainPerm (p-1) (welchPowIdx p g) d` (position `2t` holds `m + w(t)`, position `2t + 1`
holds `m + 1 - w(t - d)`); `neck` is its periodic extension; the cut at `q` reads it from position `q`.
The staircase level is `c(u) = (2 W(u) + w(u)) / p` (`stairLevel p g d u`).
Even-length arcs: `EE(t, k)` starts at position `2t`, `OO(t, k)` at position `2t + 1`, both of length `2k`.

What is proved (the names are the theorems below):
* R1, the staircase, for every odd prime: `stairLevel_spec` (`p ∣ 2W(u) + w(u)`, in the form
  `2W(u) + w(u) = p · c(u)`), `stairLevel_wide` (`W'(u) = W(u + h) + p (c(u) - d)`), `stairLevel_half`
  (`c(u + h) = 2d + 1 - c(u)`), `stairLevel_bounds` (`1 ≤ c(u) ≤ 2d`), `stairLevel_period`.  Their abstract forms
  for any power sequence with the half-cycle relation `w (k + h) = p - w k`: `stair_dvd`, `stairZ_spec`,
  `stair_wide`, `stair_complement`, `stair_bounds`.
* The two strands for any `idx` with values in `1 .. m`: `neck_arc_EE` (`EE(t,k) = k(2m+1) + W(t+k) - W(t)`),
  `neck_arc_OO` (`OO(t,k) = k(2m+1) + W'(t+k) - W'(t)`), and `cut_run_eq_arc` (every run of a cut is an arc).
* R2, statement (i), for every odd prime: `cyclicChain_strand_shift`
  (`OO(t,k) - EE(t+h,k) = p (c(t+k) - c(t))`) and `cyclicChain_rigid_pair_iff` (equal exactly when
  `c(t+k) = c(t)`); abstract form `strand_shift`.
* R4, statement (ii), for every odd prime and `0 < k < m`: `cyclicChain_EE_inj`, `cyclicChain_OO_inj` (two arcs
  of one strand and one length with equal sums start at the same place) and `cyclicChain_EO_partner` (an
  even-start arc equal to the odd-start arc at `t` starts at `t + h`); abstract form `strand_diff_dvd`.
* R4, the period of the formula, for every odd prime: `rigidCountCut_period` (`N_E` at the cut `q + 2h` is `N_E`
  at the cut `q`); and the closed form at the even cuts, for every odd prime: `closedForm_general`
  (`N_E(2s) = Σ_i a_i² - h - a_{c(s+h)}`).  Both are statements about the formula `rigidCountCut`.
* R3, statement (iii) checked by the kernel at EVERY cut (`cyclicChain_evenLaw_instances`): for each of the 23
  cancelling primitive roots `(p, g, d)` with `p ≤ 61` and `d ≤ 3` (the list comes from an exhaustive search
  outside Lean; that it is complete is not a theorem here), and each of the `2(p-1)` cuts `q`, the number
  of distinct (length, sum) among the even-length runs of the cut, counted directly from the arrangement
  (`evenDistinct (cutList p g d q)`), plus `N_E = Σ_i [C(a_i, 2) + C(b_i, 2)]` computed from the staircase levels
  (`rigidCountCut p g d q`), is the number `(p-1)²` of even-length runs.  For the six roots with `p ≤ 13` the
  pair form is checked as well (`cyclicChain_evenPairs_instances`): the number of pairs of even-length runs of
  one length with equal sums is `N_E`.
  The direct count is defined on the list of the cut's entries (`runSums`, `evenDistinct`, `evenRepeats`);
  `runSums_cutList` shows that these run sums are the `rangeSum`s of the cut.  It is evaluated by sliding
  windows and bit masks; `evenGo_eq_evenDistinct` and `evenSlide_eq_evenRepeats` prove, for every list, that
  this evaluation is the direct definition.

What is NOT proved here: statement (iii) as a theorem for every prime (statements (i) and (ii) are proved for
every odd prime; the count that follows from them is a paper proof, checked here at the 1320 cuts of the 23
instances); anything about odd lengths, about a reading `A·v + B` other than through runs of one length, or
about limits.  The Lean statement of (iii) at a cut, `EvenLawAt`, is the equation
`evenDistinct + rigidCountCut = (p-1)²`; that a cut, a list of `2(p-1)` entries, has `(p-1)²` runs of even length
is `evenRunCount_cutList` (last section), so the equation says "even-length runs minus distinct (length, sum)
is `N_E`".

`Elab.async` is switched off so that the kernel checks of the instances run one after the other and the memory
of one check is released before the next starts (peak below 1.5 GB).
-/

set_option autoImplicit false
set_option Elab.async false

namespace E34CyclicRigid

open E34OE
open E34BundleA
open E34CyclicChain
open E34CancellingRoot

/-! ## 1. The staircase of a power sequence (abstract, integers) -/

/-- `AFFINE-DESIGN` (tool). Half a cycle later every window is complemented:
    if `w (k + h) = p - w k` for every `k`, then `win w (k + h) d = d p - win w k d`. -/
theorem win_half (p : Int) (h : Nat) (w : Nat → Int) (hhalf : ∀ k, w (k + h) = p - w k) (k : Nat) :
    ∀ d : Nat, win w (k + h) d = (d : Int) * p - win w k d
  | 0 => by simp [win]
  | d + 1 => by
    have ih := win_half p h w hhalf k d
    have e : k + h + d = k + d + h := by omega
    simp only [win, ih, e, hhalf (k + d)]
    grind

/-- `AFFINE-DESIGN` (tool). A window of `d` terms in `1 .. p - 1` has sum in `[d, d(p - 1)]`. -/
theorem win_bounds (p : Int) (w : Nat → Int) (hw : ∀ j, 0 < w j ∧ w j < p) (k : Nat) :
    ∀ d : Nat, (d : Int) ≤ win w k d ∧ win w k d + (d : Int) ≤ (d : Int) * p
  | 0 => by simp [win]
  | d + 1 => by
    have ih := win_bounds p w hw k d
    have hb := hw (k + d)
    have e : ((d + 1 : Nat) : Int) * p = (d : Int) * p + p := by grind
    simp only [win]
    rw [e]
    omega

/-- The staircase level of a power sequence at base index `k`: `c = (2 σ_k + w (k + d)) / p`,
    `σ_k = w k + … + w (k + d - 1)`. -/
def stairZ (p : Int) (d : Nat) (w : Nat → Int) (k : Nat) : Int := (2 * win w k d + w (k + d)) / p

/-- `AFFINE-DESIGN` — **R1 (divisibility).** For every modulus `p`, every sequence `w` with
    `w (k+1) ≡ g · w k (mod p)` and every cancelling root `g` of delay `d`:
    `p` divides `2 σ_k + w (k + d)`. -/
theorem stair_dvd (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (k : Nat) : p ∣ 2 * win w k d + w (k + d) := by
  obtain ⟨c, hc1⟩ := cancel_next p g d w hw hc k
  exact ⟨c, by omega⟩

/-- `AFFINE-DESIGN` — **R1 (the staircase is exact).** Under the hypotheses of `stair_dvd`,
    `2 σ_k + w (k + d) = p · stairZ p d w k`. -/
theorem stairZ_spec (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (k : Nat) : 2 * win w k d + w (k + d) = p * stairZ p d w k := by
  unfold stairZ
  exact (Int.mul_ediv_cancel' (stair_dvd p g d w hw hc k)).symm

/-- `AFFINE-DESIGN` — **R1 (wide window = narrow window half a cycle later + staircase).**
    If `w (k + h) = p - w k` for every `k` and `2 σ_k + w (k + d) = p c`, then
    `σ_k + w (k + d) = σ_(k+h) + p (c - d)`. -/
theorem stair_wide (p : Int) (d h : Nat) (w : Nat → Int) (hhalf : ∀ k, w (k + h) = p - w k)
    (k : Nat) (c : Int) (hc : 2 * win w k d + w (k + d) = p * c) :
    win w k (d + 1) = win w (k + h) d + p * (c - (d : Int)) := by
  have h1 := win_half p h w hhalf k d
  simp only [win]
  rw [h1]
  grind

/-- `AFFINE-DESIGN` — **R1 (the staircase is complemented half a cycle later).**
    If `w (k + h) = p - w k` for every `k`, `p ≠ 0`, `2 σ_k + w (k + d) = p c` and
    `2 σ_(k+h) + w (k + h + d) = p c'`, then `c' = 2d + 1 - c`. -/
theorem stair_complement (p : Int) (hp : p ≠ 0) (d h : Nat) (w : Nat → Int)
    (hhalf : ∀ k, w (k + h) = p - w k) (k : Nat) (c c' : Int)
    (hc : 2 * win w k d + w (k + d) = p * c)
    (hc' : 2 * win w (k + h) d + w (k + h + d) = p * c') :
    c' = 2 * (d : Int) + 1 - c := by
  have h1 := win_half p h w hhalf k d
  have e : k + h + d = k + d + h := by omega
  rw [h1, e, hhalf (k + d)] at hc'
  have h2 : p * c' = p * (2 * (d : Int) + 1 - c) := by grind
  exact Int.eq_of_mul_eq_mul_left hp h2

/-- `AFFINE-DESIGN` — **R1 (range of the staircase).** If every `w j` lies in `1 .. p - 1` and
    `2 σ_k + w (k + d) = p c`, then `1 ≤ c ≤ 2d`. -/
theorem stair_bounds (p : Int) (d : Nat) (w : Nat → Int) (hw : ∀ j, 0 < w j ∧ w j < p)
    (k : Nat) (c : Int) (hc : 2 * win w k d + w (k + d) = p * c) :
    1 ≤ c ∧ c ≤ 2 * (d : Int) := by
  have hb := win_bounds p w hw k d
  have hk := hw (k + d)
  have hp : 0 < p := by omega
  constructor
  · by_cases h0 : 0 < c
    · omega
    · have h1 : p * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  · by_cases h0 : 2 * (d : Int) < c
    · have h1 : p * (2 * (d : Int) + 1) ≤ p * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e : p * (2 * (d : Int) + 1) = 2 * ((d : Int) * p) + p := by grind
      omega
    · omega

/-- `AFFINE-DESIGN` — **R2 (abstract).** The odd strand against the even strand half a cycle later.
    With `EE(t, k) = k C + σ_(t+k) - σ_t` and `OO(t, k) = k C + σ'_(t+k) - σ'_t`
    (`σ' = σ` with the next term), if `w (j + h) = p - w j` for every `j` and the staircase equations hold at
    `t` and at `t + k`, then `OO(t, k) - EE(t + h, k) = p (c_(t+k) - c_t)`. -/
theorem strand_shift (p C : Int) (d h : Nat) (w : Nat → Int) (hhalf : ∀ k, w (k + h) = p - w k)
    (t k : Nat) (c1 c2 : Int)
    (h1 : 2 * win w t d + w (t + d) = p * c1)
    (h2 : 2 * win w (t + k) d + w (t + k + d) = p * c2) :
    ((k : Int) * C + win w (t + k) (d + 1) - win w t (d + 1)) -
      ((k : Int) * C + win w (t + k + h) d - win w (t + h) d) = p * (c2 - c1) := by
  have e1 := stair_wide p d h w hhalf t c1 h1
  have e2 := stair_wide p d h w hhalf (t + k) c2 h2
  rw [e1, e2]
  grind

/-! ## 2. The necklace as a periodic sequence, and its even-length arcs (any `idx`) -/

/-- The necklace as a periodic sequence: `neck m idx d k` is the entry at position `k mod 2m` of the cyclic
    delay chain `cyclicDelayChainPerm m idx d`.  Position `2t` holds the high `X_t`, position `2t + 1` the low
    `Y_{t-d}`, for every `t` (indices mod `m`). -/
def neck (m : Nat) (idx : Nat → Nat) (d k : Nat) : Nat := cyclicDelayChainPerm m idx d (k % (2 * m))

/-- `AFFINE-DESIGN` (tool). Two windows with equal entries have equal sums. -/
theorem rangeSum_congr_win (f g : Nat → Nat) (u v : Nat) :
    ∀ len, (∀ i < len, f (u + i) = g (v + i)) → rangeSum f u len = rangeSum g v len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [rangeSum]
    rw [rangeSum_congr_win f g u v len (fun i hi => h i (by omega)), h len (by omega)]

/-- `AFFINE-DESIGN` (tool). `S(a, L + 1) = f a + S(a + 1, L)`. -/
theorem rangeSum_head (f : Nat → Nat) (a L : Nat) :
    rangeSum f a (L + 1) = f a + rangeSum f (a + 1) L := by
  have h := rangeSum_add f a 1 L
  have h1 : rangeSum f a 1 = f a := by simp [rangeSum]
  rw [Nat.add_comm 1 L, h1] at h
  exact h

/-- `AFFINE-DESIGN`. Entry `j < 2m` of the cut at `q` is entry `q + j` of the periodic necklace. -/
theorem cutPerm_eq_neck (m d q : Nat) (idx : Nat → Nat) (j : Nat) (hj : j < 2 * m) :
    cutPerm (2 * m) q (cyclicDelayChainPerm m idx d) j = neck m idx d (q + j) := by
  unfold cutPerm neck
  simp only [hj, ↓reduceIte]

/-- `AFFINE-DESIGN`. Every run of the cut at `q` is an arc of the necklace: the run of length `L` that starts at
    position `u` of the cut (`u + L ≤ 2m`) has the sum of the arc of length `L` that starts at `q + u`. -/
theorem cut_run_eq_arc (m d q : Nat) (idx : Nat → Nat) (u L : Nat) (h : u + L ≤ 2 * m) :
    rangeSum (cutPerm (2 * m) q (cyclicDelayChainPerm m idx d)) u L =
      rangeSum (neck m idx d) (q + u) L := by
  apply rangeSum_congr_win
  intro i hi
  rw [cutPerm_eq_neck m d q idx (u + i) (by omega)]
  have e : q + (u + i) = q + u + i := by omega
  rw [e]

/-- `AFFINE-DESIGN` (tool). `(2x + 1) mod 2m = 2 (x mod m) + 1`. -/
theorem two_mul_add_one_mod_two_mul (x m : Nat) (hm : 0 < m) :
    (2 * x + 1) % (2 * m) = 2 * (x % m) + 1 := by
  have h := Nat.div_add_mod x m
  have hlt := Nat.mod_lt x hm
  have hassoc : 2 * m * (x / m) = 2 * (m * (x / m)) := Nat.mul_assoc 2 m _
  have e : 2 * x + 1 = 2 * m * (x / m) + (2 * (x % m) + 1) := by omega
  rw [e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- `AFFINE-DESIGN`. Position `2t` of the periodic necklace holds the high `m + idx (t mod m)`. -/
theorem neck_even (m d : Nat) (hm : 0 < m) (idx : Nat → Nat) (t : Nat) :
    neck m idx d (2 * t) = m + cycIdx m idx t := by
  unfold neck cycIdx
  rw [Nat.mul_mod_mul_left, cyclicDelayChainPerm_even m d idx (t % m) (Nat.mod_lt _ hm)]

/-- `AFFINE-DESIGN`. Position `2t + 1` of the periodic necklace holds the low `m + 1 - idx ((t - d) mod m)`. -/
theorem neck_odd (m d : Nat) (hm : 0 < m) (hd : d ≤ m) (idx : Nat → Nat) (t : Nat) :
    neck m idx d (2 * t + 1) = m + 1 - cycIdx m idx (t + m - d) := by
  unfold neck cycIdx
  rw [two_mul_add_one_mod_two_mul t m hm, cyclicDelayChainPerm_odd m d idx (t % m) (Nat.mod_lt _ hm)]
  have e1 : t % m + m - d = t % m + (m - d) := by omega
  have e2 : t + m - d = t + (m - d) := by omega
  rw [e1, e2, Nat.mod_add_mod]

/-- `AFFINE-DESIGN` (tool). `cycIdx` has period `m`. -/
theorem cycIdx_add_period (m : Nat) (idx : Nat → Nat) (j : Nat) :
    cycIdx m idx (j + m) = cycIdx m idx j := by
  unfold cycIdx
  rw [Nat.add_mod_right]

/-- `AFFINE-DESIGN` (tool). The window `W` has period `m`. -/
theorem cyclicWindow_add_period (m d : Nat) (hd : d ≤ m) (idx : Nat → Nat) (u : Nat) :
    cyclicWindow m idx d (u + m) = cyclicWindow m idx d u := by
  unfold cyclicWindow
  apply rangeSum_congr_win
  intro i _
  have e : u + m + m - d + i = (u + m - d + i) + m := by omega
  rw [e, cycIdx_add_period]

/-- `AFFINE-DESIGN` (tool). The window moves by one step, for every `t`:
    `W(t + 1) + idx (t - d) = W(t) + idx t` (indices mod `m`). -/
theorem cyclicWindow_step_all (m d : Nat) (hd : d ≤ m) (idx : Nat → Nat) (t : Nat) :
    cyclicWindow m idx d (t + 1) + cycIdx m idx (t + m - d) =
      cyclicWindow m idx d t + cycIdx m idx t := by
  unfold cyclicWindow
  have e1 : t + 1 + m - d = (t + m - d) + 1 := by omega
  rw [e1]
  have h := rangeSum_add (cycIdx m idx) (t + m - d) 1 d
  have h1 : rangeSum (cycIdx m idx) (t + m - d) 1 = cycIdx m idx (t + m - d) := by simp [rangeSum]
  have h2 : rangeSum (cycIdx m idx) (t + m - d) (d + 1) =
      rangeSum (cycIdx m idx) (t + m - d) d + cycIdx m idx (t + m - d + d) := rfl
  have e2 : t + m - d + d = t + m := by omega
  rw [Nat.add_comm 1 d, h2, h1, e2, cycIdx_add_period] at h
  omega

/-- `AFFINE-DESIGN`. Even prefixes of the periodic necklace, for every `t` (any number of turns):
    `P(2t) + W(0) = t (2m + 1) + W(t)`. -/
theorem neck_prefix_even (m d : Nat) (hm : 0 < m) (hd : d ≤ m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ t, rangeSum (neck m idx d) 0 (2 * t) + cyclicWindow m idx d 0 =
      t * (2 * m + 1) + cyclicWindow m idx d t
  | 0 => by simp [rangeSum]
  | t + 1 => by
    have ih := neck_prefix_even m d hm hd idx hb t
    have hstep : rangeSum (neck m idx d) 0 (2 * (t + 1)) =
        rangeSum (neck m idx d) 0 (2 * t) + neck m idx d (2 * t) + neck m idx d (2 * t + 1) := by
      have e : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      rw [e]
      simp [rangeSum]
    rw [hstep, neck_even m d hm idx t, neck_odd m d hm hd idx t]
    have hw := cyclicWindow_step_all m d hd idx t
    have hbl : 1 ≤ cycIdx m idx (t + m - d) ∧ cycIdx m idx (t + m - d) ≤ m :=
      hb _ (Nat.mod_lt _ hm)
    have hm1 : (t + 1) * (2 * m + 1) = t * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul t _
    omega

/-- `AFFINE-DESIGN` — **the even strand.** For every `m`, `d ≤ m`, every `idx` with values in `1 .. m` and all
    `t`, `k`: the arc of length `2k` that starts at position `2t` of the necklace has sum
    `EE(t, k) = k (2m + 1) + W(t + k) - W(t)` (stated without subtraction). -/
theorem neck_arc_EE (m d : Nat) (hm : 0 < m) (hd : d ≤ m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t k : Nat) :
    rangeSum (neck m idx d) (2 * t) (2 * k) + cyclicWindow m idx d t =
      k * (2 * m + 1) + cyclicWindow m idx d (t + k) := by
  have h1 := neck_prefix_even m d hm hd idx hb t
  have h2 := neck_prefix_even m d hm hd idx hb (t + k)
  have h3 := rangeSum_add (neck m idx d) 0 (2 * t) (2 * k)
  have e : 2 * (t + k) = 2 * t + 2 * k := by omega
  rw [Nat.zero_add] at h3
  rw [e, h3] at h2
  have hm1 : (t + k) * (2 * m + 1) = t * (2 * m + 1) + k * (2 * m + 1) := Nat.add_mul t k _
  omega

/-- `AFFINE-DESIGN` — **the odd strand.** Under the hypotheses of `neck_arc_EE`: the arc of length `2k` that
    starts at position `2t + 1` of the necklace has sum `OO(t, k) = k (2m + 1) + W'(t + k) - W'(t)`,
    `W'(u) = W(u) + idx u` (stated without subtraction). -/
theorem neck_arc_OO (m d : Nat) (hm : 0 < m) (hd : d ≤ m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t k : Nat) :
    rangeSum (neck m idx d) (2 * t + 1) (2 * k) + (cyclicWindow m idx d t + cycIdx m idx t) =
      k * (2 * m + 1) + (cyclicWindow m idx d (t + k) + cycIdx m idx (t + k)) := by
  have hE := neck_arc_EE m d hm hd idx hb t k
  have h1 := rangeSum_head (neck m idx d) (2 * t) (2 * k)
  have h2 : rangeSum (neck m idx d) (2 * t) (2 * k + 1) =
      rangeSum (neck m idx d) (2 * t) (2 * k) + neck m idx d (2 * t + 2 * k) := rfl
  have e : 2 * t + 2 * k = 2 * (t + k) := by omega
  rw [e, neck_even m d hm idx (t + k)] at h2
  rw [neck_even m d hm idx t] at h1
  omega

/-! ## 3. The Welch residues `g^j mod p`: period, half-cycle, cancelling root -/

/-- `AFFINE-DESIGN` (tool). If `g^m ≡ 1 (mod p)` the residue of `g^j` depends only on `j mod m`. -/
theorem pow_mod_cycle (p g m : Nat) (hp : 1 < p) (hm : g ^ m % p = 1) (j : Nat) :
    g ^ (j % m) % p = g ^ j % p := by
  have e : g ^ j = (g ^ m) ^ (j / m) * g ^ (j % m) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [e, Nat.mul_mod, Nat.pow_mod (g ^ m) (j / m) p, hm, Nat.one_pow, Nat.mod_eq_of_lt hp, Nat.one_mul,
    Nat.mod_mod]

/-- `AFFINE-DESIGN` (tool). `p ∣ a - b` over the integers iff `a ≡ b (mod p)` over the naturals. -/
theorem natCast_sub_dvd_iff (p a b : Nat) : (p : Int) ∣ (a : Int) - (b : Int) ↔ a % p = b % p := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_emod,
    ← Int.natCast_emod]
  exact Int.natCast_inj

/-- `AFFINE-DESIGN` (tool). Euclid's lemma for `PrimeNat`, naturals. -/
theorem prime_dvd_mul_nat {p a b : Nat} (hp : PrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hp2 := hp.1
    have hgcd1 : Nat.gcd p a = 1 := by
      have hgp : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega)
      have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by omega) hgp
      by_cases hge : Nat.gcd p a = p
      · rw [hge] at hga
        exact absurd hga ha
      · by_cases hg2 : 2 ≤ Nat.gcd p a
        · exact absurd (Nat.mod_eq_zero_of_dvd hgp) (hp.2 _ hg2 (by omega))
        · omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hgcd1 h

/-- `AFFINE-DESIGN` (tool). Euclid's lemma for `PrimeNat`, integers. -/
theorem int_prime_dvd_mul (p : Nat) (hp : PrimeNat p) (a b : Int) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have h1 : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul_nat hp h1 with h2 | h2
  · exact Or.inl (Int.ofNat_dvd_left.mpr h2)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h2)

/-- `AFFINE-DESIGN` (tool). For an odd prime `p` and a primitive root `g`, every power of `g` has a residue in
    `1 .. p - 1`. -/
theorem welchPow_range (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (j : Nat) :
    1 ≤ g ^ j % p ∧ g ^ j % p < p := by
  have hperm := welchPowIdx_isPerm p g hp hp3 hpr
  have hb := hperm.1 (j % (p - 1)) (Nat.mod_lt _ (by omega))
  unfold welchPowIdx at hb
  rw [pow_mod_cycle p g (p - 1) (by omega) hpr.2.2.1 j] at hb
  omega

/-- `AFFINE-DESIGN` (tool). For an odd prime `p` and a primitive root `g`: `g^((p-1)/2) ≡ -1 (mod p)`. -/
theorem welchPow_half_dvd (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) :
    (p : Int) ∣ (g : Int) ^ ((p - 1) / 2) + 1 := by
  have hodd : p % 2 = 1 := by
    have h2 := hp.2 2 (by omega) (by omega)
    omega
  have h1 : (p : Int) ∣ ((g ^ (p - 1) : Nat) : Int) - ((1 : Nat) : Int) :=
    (natCast_sub_dvd_iff p (g ^ (p - 1)) 1).mpr (by rw [hpr.2.2.1, Nat.mod_eq_of_lt (by omega)])
  rw [Int.natCast_pow, Int.natCast_one] at h1
  have e : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
  have e1 : (g : Int) ^ (p - 1) = (g : Int) ^ ((p - 1) / 2) * (g : Int) ^ ((p - 1) / 2) := by
    rw [← Int.pow_add, e]
  have h2 : (p : Int) ∣ ((g : Int) ^ ((p - 1) / 2) - 1) * ((g : Int) ^ ((p - 1) / 2) + 1) := by
    have e2 : ((g : Int) ^ ((p - 1) / 2) - 1) * ((g : Int) ^ ((p - 1) / 2) + 1) =
        (g : Int) ^ (p - 1) - 1 := by
      rw [e1]
      grind
    rw [e2]
    exact h1
  rcases int_prime_dvd_mul p hp _ _ h2 with h3 | h3
  · exfalso
    have h4 : (p : Int) ∣ ((g ^ ((p - 1) / 2) : Nat) : Int) - ((1 : Nat) : Int) := by
      rw [Int.natCast_pow, Int.natCast_one]
      exact h3
    have h5 := (natCast_sub_dvd_iff p _ 1).mp h4
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h5
    exact hpr.2.2.2 ((p - 1) / 2) (by omega) (by omega) h5
  · exact h3

/-- `AFFINE-DESIGN` — **the half-cycle relation.** For an odd prime `p`, a primitive root `g` and every `j`:
    `(g^(j + (p-1)/2) mod p) + (g^j mod p) = p`. -/
theorem welchPow_half (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (j : Nat) :
    g ^ (j + (p - 1) / 2) % p + g ^ j % p = p := by
  obtain ⟨c, hc⟩ := welchPow_half_dvd p g hp hp3 hpr
  have h1 : (p : Int) ∣ ((g ^ (j + (p - 1) / 2) + g ^ j : Nat) : Int) - ((0 : Nat) : Int) := by
    refine ⟨(g : Int) ^ j * c, ?_⟩
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.pow_add]
    grind
  have h2 := (natCast_sub_dvd_iff p _ 0).mp h1
  rw [Nat.zero_mod, Nat.add_mod] at h2
  have r1 := welchPow_range p g hp hp3 hpr (j + (p - 1) / 2)
  have r2 := welchPow_range p g hp hp3 hpr j
  generalize g ^ (j + (p - 1) / 2) % p = a at h2 r1 ⊢
  generalize g ^ j % p = b at h2 r2 ⊢
  by_cases hlt : a + b < p
  · rw [Nat.mod_eq_of_lt hlt] at h2
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

/-- `AFFINE-DESIGN` (tool). `(g - 1)(1 + g + … + g^(d-1)) = g^d - 1`. -/
theorem geom_mul (g : Int) : ∀ d : Nat, (g - 1) * geom g d = g ^ d - 1
  | 0 => by simp [geom]
  | d + 1 => by
    have ih := geom_mul g d
    simp only [geom]
    rw [Int.mul_add, ih, Int.pow_succ]
    grind

/-- `AFFINE-DESIGN`. For an odd prime `p` and a primitive root `g`, the cancelling relation in the form
    `g^(d+1) + g^d ≡ 2 (mod p)` gives the form `g^d + 2 (g^(d-1) + … + 1) ≡ 0 (mod p)` of
    `CancellingRootAlgebra.lean`. -/
theorem cancelling_of_root (p g d : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hcan : (g ^ (d + 1) + g ^ d) % p = 2 % p) : Cancelling (p : Int) (g : Int) d := by
  have h1 : (p : Int) ∣ ((g ^ (d + 1) + g ^ d : Nat) : Int) - ((2 : Nat) : Int) :=
    (natCast_sub_dvd_iff p _ 2).mpr hcan
  rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow] at h1
  have e : ((g : Int) - 1) * ((g : Int) ^ d + 2 * geom (g : Int) d) =
      (g : Int) ^ (d + 1) + (g : Int) ^ d - ((2 : Nat) : Int) := by
    have hg := geom_mul (g : Int) d
    rw [Int.pow_succ]
    grind
  rw [← e] at h1
  rcases int_prime_dvd_mul p hp _ _ h1 with h2 | h2
  · exfalso
    have h3 : (p : Int) ∣ ((g : Nat) : Int) - ((1 : Nat) : Int) := by
      rw [Int.natCast_one]
      exact h2
    have h4 := (natCast_sub_dvd_iff p g 1).mp h3
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h4
    have h5 : g ^ 1 % p = 1 := by
      rw [Nat.pow_one]
      exact h4
    exact hpr.2.2.2 1 (by omega) (by omega) h5
  · exact h2

/-! ## 4. The staircase of the cyclic delay chain at a cancelling root (R1) and statement (i) (R2) -/

/-- **A cancelling primitive root.** `p` is an odd prime, `g` a primitive root modulo `p`, the delay `d` is below
    `p - 1`, and `g^(d+1) + g^d ≡ 2 (mod p)`. -/
def CancellingPrimRoot (p g d : Nat) : Prop :=
  PrimeNat p ∧ 3 ≤ p ∧ IsPrimRoot p g ∧ d < p - 1 ∧ (g ^ (d + 1) + g ^ d) % p = 2 % p

/-- The residues `w(j) = g^j mod p` as an integer sequence (the exponent is not reduced). -/
def welchZ (p g : Nat) (j : Nat) : Int := ((g ^ j % p : Nat) : Int)

/-- **The staircase level** of the cyclic delay chain on `w(t) = g^t mod p` at `u` (any `u`, read mod `p - 1`):
    `c(u) = (2 W(u) + w(u)) / p`, where `W(u) = cyclicWindow (p - 1) (welchPowIdx p g) d u` is the sum of the `d`
    residues before `u`. -/
def stairLevel (p g d u : Nat) : Nat :=
  (2 * cyclicWindow (p - 1) (welchPowIdx p g) d u + cycIdx (p - 1) (welchPowIdx p g) u) / p

/-- `AFFINE-DESIGN` (tool). `welchZ` is a power sequence modulo `p`. -/
theorem welchZ_powSeq (p g : Nat) : PowSeq (p : Int) (g : Int) (welchZ p g) := by
  intro k
  have hk := powSeq_residue (p : Int) (g : Int) k
  unfold welchZ
  rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_pow, Int.natCast_pow]
  exact hk

/-- `AFFINE-DESIGN` (tool). `welchZ` takes values in `1 .. p - 1`. -/
theorem welchZ_range (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (j : Nat) :
    0 < welchZ p g j ∧ welchZ p g j < (p : Int) := by
  have h := welchPow_range p g hp hp3 hpr j
  unfold welchZ
  generalize g ^ j % p = a at h ⊢
  omega

/-- `AFFINE-DESIGN` (tool). `welchZ (k + (p-1)/2) = p - welchZ k`. -/
theorem welchZ_half (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (k : Nat) :
    welchZ p g (k + (p - 1) / 2) = (p : Int) - welchZ p g k := by
  have h := welchPow_half p g hp hp3 hpr k
  unfold welchZ
  generalize g ^ (k + (p - 1) / 2) % p = a at h ⊢
  generalize g ^ k % p = b at h ⊢
  omega

/-- `AFFINE-DESIGN` (tool). The cyclic extension of `welchPowIdx` is `j ↦ g^j mod p`. -/
theorem cycIdx_welchPow (p g : Nat) (hp1 : 1 < p) (hm : g ^ (p - 1) % p = 1) (j : Nat) :
    cycIdx (p - 1) (welchPowIdx p g) j = g ^ j % p := by
  unfold cycIdx welchPowIdx
  exact pow_mod_cycle p g (p - 1) hp1 hm j

/-- `AFFINE-DESIGN` (tool). A window of the cyclic extension of `welchPowIdx` is a window of `welchZ`. -/
theorem rangeSum_cyc_eq_win (p g : Nat) (hp1 : 1 < p) (hm : g ^ (p - 1) % p = 1) (a : Nat) :
    ∀ d : Nat, ((rangeSum (cycIdx (p - 1) (welchPowIdx p g)) a d : Nat) : Int) = win (welchZ p g) a d
  | 0 => by simp [rangeSum, win]
  | d + 1 => by
    have ih := rangeSum_cyc_eq_win p g hp1 hm a d
    simp only [rangeSum, win]
    rw [Int.natCast_add, ih, cycIdx_welchPow p g hp1 hm]
    rfl

/-- `AFFINE-DESIGN` (tool). `W(u)` is the window of `welchZ` that starts at `u + (p-1) - d`. -/
theorem cyclicWindow_welch_cast (p g d : Nat) (hp1 : 1 < p) (hm : g ^ (p - 1) % p = 1) (u : Nat) :
    ((cyclicWindow (p - 1) (welchPowIdx p g) d u : Nat) : Int) =
      win (welchZ p g) (u + (p - 1) - d) d := by
  unfold cyclicWindow
  exact rangeSum_cyc_eq_win p g hp1 hm (u + (p - 1) - d) d

/-- `AFFINE-DESIGN` (tool). `w(u)` is the term of `welchZ` after that window. -/
theorem cycIdx_welch_cast (p g d : Nat) (hp1 : 1 < p) (hm : g ^ (p - 1) % p = 1) (hd : d ≤ p - 1)
    (u : Nat) :
    ((cycIdx (p - 1) (welchPowIdx p g) u : Nat) : Int) = welchZ p g (u + (p - 1) - d + d) := by
  have e : u + (p - 1) - d + d = u + (p - 1) := by omega
  rw [e, ← cycIdx_add_period (p - 1) (welchPowIdx p g) u, cycIdx_welchPow p g hp1 hm]
  rfl

/-- `AFFINE-DESIGN` — **R1 (divisibility; the staircase is exact).** For every odd prime `p`, every primitive
    root `g` with `g^(d+1) + g^d ≡ 2 (mod p)` and every `u`:  `2 W(u) + w(u) = p · c(u)`. -/
theorem stairLevel_spec (p g d : Nat) (H : CancellingPrimRoot p g d) (u : Nat) :
    2 * cyclicWindow (p - 1) (welchPowIdx p g) d u + cycIdx (p - 1) (welchPowIdx p g) u =
      p * stairLevel p g d u := by
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hdvd := stair_dvd (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g)
    (cancelling_of_root p g d hp hp3 hpr hcan) (u + (p - 1) - d)
  rw [← cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 u,
    ← cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) u] at hdvd
  have hdvd2 : (p : Int) ∣ ((2 * cyclicWindow (p - 1) (welchPowIdx p g) d u +
      cycIdx (p - 1) (welchPowIdx p g) u : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul]
    exact hdvd
  have hdvd3 := Int.natCast_dvd_natCast.mp hdvd2
  unfold stairLevel
  exact (Nat.mul_div_cancel' hdvd3).symm

/-- `AFFINE-DESIGN` (tool). The staircase equation of `stairLevel` over the integers, in the form used by the
    abstract lemmas (base index `u + (p-1) - d`). -/
theorem stairLevel_eqZ (p g d : Nat) (H : CancellingPrimRoot p g d) (u : Nat) :
    2 * win (welchZ p g) (u + (p - 1) - d) d + welchZ p g (u + (p - 1) - d + d) =
      (p : Int) * ((stairLevel p g d u : Nat) : Int) := by
  have hs := stairLevel_spec p g d H u
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  rw [← cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 u,
    ← cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) u, ← Int.natCast_mul, ← hs,
    Int.natCast_add, Int.natCast_mul]
  rfl

/-- `AFFINE-DESIGN` — **R1 (range of the staircase).** Under `CancellingPrimRoot p g d`: `1 ≤ c(u) ≤ 2d`. -/
theorem stairLevel_bounds (p g d : Nat) (H : CancellingPrimRoot p g d) (u : Nat) :
    1 ≤ stairLevel p g d u ∧ stairLevel p g d u ≤ 2 * d := by
  have hz := stairLevel_eqZ p g d H u
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hb := stair_bounds (p : Int) d (welchZ p g) (welchZ_range p g hp hp3 hpr) _ _ hz
  omega

/-- `AFFINE-DESIGN` — **R1 (wide window).** Under `CancellingPrimRoot p g d`, with `h = (p-1)/2`:
    `W'(u) = W(u + h) + p (c(u) - d)`, `W'(u) = W(u) + w(u)`; stated without subtraction as
    `W(u) + w(u) + p d = W(u + h) + p c(u)`. -/
theorem stairLevel_wide (p g d : Nat) (H : CancellingPrimRoot p g d) (u : Nat) :
    cyclicWindow (p - 1) (welchPowIdx p g) d u + cycIdx (p - 1) (welchPowIdx p g) u + p * d =
      cyclicWindow (p - 1) (welchPowIdx p g) d (u + (p - 1) / 2) + p * stairLevel p g d u := by
  have hz := stairLevel_eqZ p g d H u
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hw := stair_wide (p : Int) d ((p - 1) / 2) (welchZ p g) (welchZ_half p g hp hp3 hpr) _ _ hz
  have e : u + (p - 1) - d + (p - 1) / 2 = u + (p - 1) / 2 + (p - 1) - d := by omega
  have hw2 : win (welchZ p g) (u + (p - 1) - d) (d + 1) =
      win (welchZ p g) (u + (p - 1) - d) d + welchZ p g (u + (p - 1) - d + d) := rfl
  rw [hw2, e, ← cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 u,
    ← cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) u,
    ← cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (u + (p - 1) / 2), Int.mul_sub] at hw
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

/-- `AFFINE-DESIGN` — **R1 (complement half a cycle later).** Under `CancellingPrimRoot p g d`, with
    `h = (p-1)/2`:  `c(u + h) = 2d + 1 - c(u)`, stated as `c(u + h) + c(u) = 2d + 1`. -/
theorem stairLevel_half (p g d : Nat) (H : CancellingPrimRoot p g d) (u : Nat) :
    stairLevel p g d (u + (p - 1) / 2) + stairLevel p g d u = 2 * d + 1 := by
  have hz := stairLevel_eqZ p g d H u
  have hz' := stairLevel_eqZ p g d H (u + (p - 1) / 2)
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have e : u + (p - 1) / 2 + (p - 1) - d = u + (p - 1) - d + (p - 1) / 2 := by omega
  rw [e] at hz'
  have hc := stair_complement (p : Int) (by omega) d ((p - 1) / 2) (welchZ p g)
    (welchZ_half p g hp hp3 hpr) _ _ _ hz hz'
  omega

/-- `AFFINE-DESIGN` — **R1 (period).** The staircase has period `p - 1`: `c(u + (p-1)) = c(u)` (`d ≤ p - 1`). -/
theorem stairLevel_period (p g d : Nat) (hd : d ≤ p - 1) (u : Nat) :
    stairLevel p g d (u + (p - 1)) = stairLevel p g d u := by
  unfold stairLevel
  rw [cyclicWindow_add_period (p - 1) d hd, cycIdx_add_period]

/-- `AFFINE-DESIGN` — **R2: statement (i).** For every odd prime `p`, every primitive root `g` with
    `g^(d+1) + g^d ≡ 2 (mod p)` and all `t`, `k` (indices of the necklace read mod `p - 1`), with `m = p - 1`
    and `h = m/2`: the arc of length `2k` that starts at the odd position `2t + 1` and the arc of length `2k`
    that starts at the even position `2(t + h)` satisfy
    `OO(t, k) - EE(t + h, k) = p · (c(t + k) - c(t))`. -/
theorem cyclicChain_strand_shift (p g d : Nat) (H : CancellingPrimRoot p g d) (t k : Nat) :
    ((rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t + 1) (2 * k) : Nat) : Int) -
      ((rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * (t + (p - 1) / 2)) (2 * k) : Nat) : Int) =
      (p : Int) * (((stairLevel p g d (t + k) : Nat) : Int) - ((stairLevel p g d t : Nat) : Int)) := by
  have w1 := stairLevel_wide p g d H t
  have w2 := stairLevel_wide p g d H (t + k)
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hb : ∀ u < p - 1, 1 ≤ welchPowIdx p g u ∧ welchPowIdx p g u ≤ p - 1 :=
    (welchPowIdx_isPerm p g hp hp3 hpr).1
  have hOO := neck_arc_OO (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t k
  have hEE := neck_arc_EE (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb (t + (p - 1) / 2) k
  have e : t + (p - 1) / 2 + k = t + k + (p - 1) / 2 := by omega
  rw [e] at hEE
  rw [Int.mul_sub]
  have c1 : (p : Int) * ((stairLevel p g d (t + k) : Nat) : Int) = ((p * stairLevel p g d (t + k) : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  have c2 : (p : Int) * ((stairLevel p g d t : Nat) : Int) = ((p * stairLevel p g d t : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  rw [c1, c2]
  generalize p * stairLevel p g d (t + k) = A at w2 ⊢
  generalize p * stairLevel p g d t = B at w1 ⊢
  generalize p * d = D at w1 w2
  omega

/-- `AFFINE-DESIGN` — **R2: statement (i), the equality case.** Under the hypotheses of
    `cyclicChain_strand_shift`: `OO(t, k) = EE(t + h, k)` exactly when `c(t + k) = c(t)`. -/
theorem cyclicChain_rigid_pair_iff (p g d : Nat) (H : CancellingPrimRoot p g d) (t k : Nat) :
    rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t + 1) (2 * k) =
        rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * (t + (p - 1) / 2)) (2 * k) ↔
      stairLevel p g d (t + k) = stairLevel p g d t := by
  have h := cyclicChain_strand_shift p g d H t k
  have hp0 : (p : Int) ≠ 0 := by
    have := H.2.1
    omega
  constructor
  · intro e
    rw [e, Int.sub_self] at h
    have h2 := (Int.mul_eq_zero.mp h.symm).resolve_left hp0
    omega
  · intro e
    rw [e, Int.sub_self, Int.mul_zero] at h
    omega

/-! ## 4b. Statement (ii): no other two even-length arcs of one length are equal (R4) -/

/-- `AFFINE-DESIGN` (tool). A window `k` steps later is `g^k` times the window, modulo `p`. -/
theorem win_shift (p g : Int) (w : Nat → Int) (hw : PowSeq p g w) (a k d : Nat) :
    p ∣ win w (a + k) d - g ^ k * win w a d := by
  obtain ⟨c1, hc1⟩ := win_geom p g w hw (a + k) d
  obtain ⟨c2, hc2⟩ := powSeq_shift p g w hw a k
  obtain ⟨c3, hc3⟩ := win_geom p g w hw a d
  exact ⟨c1 + geom g d * c2 - g ^ k * c3, by grind⟩

/-- `AFFINE-DESIGN` — **the congruence behind (ii)** (abstract).  For every modulus `p`, every power sequence
    `w` and every cancelling root `g` of delay `d`: if `p` divides
    `(σ_(a+k) - σ_a) - e (σ_(b+k) - σ_b)` (`σ_x` the window of `d` terms from `x`, `e` any integer), then `p`
    divides `(g^k - 1) (w (a + d) - e w (b + d))`. -/
theorem strand_diff_dvd (p g : Int) (d : Nat) (w : Nat → Int) (hw : PowSeq p g w)
    (hc : Cancelling p g d) (a b k : Nat) (e : Int)
    (hD : p ∣ (win w (a + k) d - win w a d) - e * (win w (b + k) d - win w b d)) :
    p ∣ (g ^ k - 1) * (w (a + d) - e * w (b + d)) := by
  obtain ⟨c0, hc0⟩ := hD
  obtain ⟨c1, hc1⟩ := win_shift p g w hw a k d
  obtain ⟨c2, hc2⟩ := win_shift p g w hw b k d
  obtain ⟨c3, hc3⟩ := cancel_next p g d w hw hc a
  obtain ⟨c4, hc4⟩ := cancel_next p g d w hw hc b
  exact ⟨(g ^ k - 1) * (c3 - e * c4) - 2 * c0 + 2 * (c1 - e * c2), by grind⟩

/-- `AFFINE-DESIGN` (tool). A multiple of `p` strictly between `-p` and `p` is `0`. -/
theorem int_eq_zero_of_dvd_of_lt (p x : Int) (h1 : p ∣ x) (h2 : -p < x) (h3 : x < p) : x = 0 := by
  obtain ⟨c, rfl⟩ := h1
  have hp : 0 < p := by omega
  by_cases hc1 : 1 ≤ c
  · have h4 : p * 1 ≤ p * c := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
    rw [Int.mul_one] at h4
    omega
  · by_cases hc2 : c ≤ -1
    · have h4 : p * c ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left hc2 (by omega)
      rw [Int.mul_neg, Int.mul_one] at h4
      omega
    · have hc0 : c = 0 := by omega
      rw [hc0, Int.mul_zero]

/-- `AFFINE-DESIGN` (tool). For an odd prime `p`, a primitive root `g` and `1 ≤ k < p - 1`: `p ∤ g^k - 1`. -/
theorem pow_sub_one_not_dvd (p g k : Nat) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (hk1 : 1 ≤ k)
    (hk2 : k < p - 1) : ¬ ((p : Int) ∣ (g : Int) ^ k - 1) := by
  intro h
  have h4 : (p : Int) ∣ ((g ^ k : Nat) : Int) - ((1 : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_one]
    exact h
  have h5 := (natCast_sub_dvd_iff p _ 1).mp h4
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h5
  exact hpr.2.2.2 k hk1 hk2 h5

/-- `AFFINE-DESIGN` (tool). The congruence behind (ii) for the Welch residues: under
    `CancellingPrimRoot p g d` and `1 ≤ k < p - 1`, if `p` divides
    `(σ_(a+k) - σ_a) - e (σ_(b+k) - σ_b)` then `p` divides `w (a + d) - e w (b + d)`. -/
theorem welch_strand_core (p g d : Nat) (H : CancellingPrimRoot p g d) (k : Nat) (hk1 : 1 ≤ k)
    (hk2 : k < p - 1) (a b : Nat) (e : Int)
    (hD : (p : Int) ∣ (win (welchZ p g) (a + k) d - win (welchZ p g) a d) -
      e * (win (welchZ p g) (b + k) d - win (welchZ p g) b d)) :
    (p : Int) ∣ welchZ p g (a + d) - e * welchZ p g (b + d) := by
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have h1 := strand_diff_dvd (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g)
    (cancelling_of_root p g d hp hp3 hpr hcan) a b k e hD
  rcases int_prime_dvd_mul p hp _ _ h1 with h2 | h2
  · exact absurd h2 (pow_sub_one_not_dvd p g k hp3 hpr hk1 hk2)
  · exact h2

/-- `AFFINE-DESIGN` (tool). Equal residues at `t + (p-1)` and `t' + (p-1)` with `t, t' < p - 1` force
    `t = t'`. -/
theorem welchZ_inj (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (t t' : Nat)
    (ht : t < p - 1) (ht' : t' < p - 1)
    (h : welchZ p g (t + (p - 1)) = welchZ p g (t' + (p - 1))) : t = t' := by
  have h1 : g ^ (t + (p - 1)) % p = g ^ (t' + (p - 1)) % p := Int.natCast_inj.mp h
  rw [← cycIdx_welchPow p g (by omega) hpr.2.2.1, ← cycIdx_welchPow p g (by omega) hpr.2.2.1,
    cycIdx_add_period, cycIdx_add_period] at h1
  unfold cycIdx at h1
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h1
  exact (welchPowIdx_isPerm p g hp hp3 hpr).2.1 t t' ht ht' h1

/-- `AFFINE-DESIGN` — **R4: statement (ii), even strand.** For every odd prime `p`, every primitive root `g`
    with `g^(d+1) + g^d ≡ 2 (mod p)`, every `0 < k < p - 1` and all `t, t' < p - 1`: if the arcs of length `2k`
    that start at the even positions `2t` and `2t'` of the necklace have equal sums, then `t = t'`. -/
theorem cyclicChain_EE_inj (p g d : Nat) (H : CancellingPrimRoot p g d) (k : Nat) (hk1 : 1 ≤ k)
    (hk2 : k < p - 1) (t t' : Nat) (ht : t < p - 1) (ht' : t' < p - 1)
    (heq : rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t) (2 * k) =
      rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t') (2 * k)) : t = t' := by
  have hcore := welch_strand_core p g d H k hk1 hk2 (t + (p - 1) - d) (t' + (p - 1) - d) 1
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hb : ∀ u < p - 1, 1 ≤ welchPowIdx p g u ∧ welchPowIdx p g u ≤ p - 1 :=
    (welchPowIdx_isPerm p g hp hp3 hpr).1
  have h1 := neck_arc_EE (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t k
  have h2 := neck_arc_EE (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t' k
  have c1 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t
  have c2 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t + k)
  have c3 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t'
  have c4 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t' + k)
  have e1 : t + k + (p - 1) - d = t + (p - 1) - d + k := by omega
  have e2 : t' + k + (p - 1) - d = t' + (p - 1) - d + k := by omega
  rw [e1] at c2
  rw [e2] at c4
  have hD : (win (welchZ p g) (t + (p - 1) - d + k) d - win (welchZ p g) (t + (p - 1) - d) d) -
      1 * (win (welchZ p g) (t' + (p - 1) - d + k) d - win (welchZ p g) (t' + (p - 1) - d) d) = 0 := by
    rw [← c1, ← c2, ← c3, ← c4]
    omega
  have hdv := hcore (by rw [hD]; exact Int.dvd_zero _)
  have e3 : t + (p - 1) - d + d = t + (p - 1) := by omega
  have e4 : t' + (p - 1) - d + d = t' + (p - 1) := by omega
  rw [e3, e4] at hdv
  have r1 := welchZ_range p g hp hp3 hpr (t + (p - 1))
  have r2 := welchZ_range p g hp hp3 hpr (t' + (p - 1))
  have hz := int_eq_zero_of_dvd_of_lt (p : Int) _ hdv (by omega) (by omega)
  exact welchZ_inj p g hp hp3 hpr t t' ht ht' (by omega)

/-- `AFFINE-DESIGN` — **R4: statement (ii), odd strand.** Under the hypotheses of `cyclicChain_EE_inj`: if the
    arcs of length `2k` that start at the odd positions `2t + 1` and `2t' + 1` have equal sums, then `t = t'`. -/
theorem cyclicChain_OO_inj (p g d : Nat) (H : CancellingPrimRoot p g d) (k : Nat) (hk1 : 1 ≤ k)
    (hk2 : k < p - 1) (t t' : Nat) (ht : t < p - 1) (ht' : t' < p - 1)
    (heq : rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t + 1) (2 * k) =
      rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t' + 1) (2 * k)) : t = t' := by
  have hcore := welch_strand_core p g d H k hk1 hk2 (t + (p - 1) - d) (t' + (p - 1) - d) 1
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hCan := cancelling_of_root p g d hp hp3 hpr hcan
  have hb : ∀ u < p - 1, 1 ≤ welchPowIdx p g u ∧ welchPowIdx p g u ≤ p - 1 :=
    (welchPowIdx_isPerm p g hp hp3 hpr).1
  have h1 := neck_arc_OO (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t k
  have h2 := neck_arc_OO (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t' k
  have c1 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t
  have c2 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t + k)
  have c3 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t'
  have c4 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t' + k)
  have w1 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) t
  have w2 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) (t + k)
  have w3 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) t'
  have w4 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) (t' + k)
  have e1 : t + k + (p - 1) - d = t + (p - 1) - d + k := by omega
  have e2 : t' + k + (p - 1) - d = t' + (p - 1) - d + k := by omega
  rw [e1] at c2 w2
  rw [e2] at c4 w4
  obtain ⟨x1, hx1⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t + (p - 1) - d)
  obtain ⟨x2, hx2⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t + (p - 1) - d + k)
  obtain ⟨x3, hx3⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t' + (p - 1) - d)
  obtain ⟨x4, hx4⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t' + (p - 1) - d + k)
  have hD : (p : Int) ∣ (win (welchZ p g) (t + (p - 1) - d + k) d - win (welchZ p g) (t + (p - 1) - d) d) -
      1 * (win (welchZ p g) (t' + (p - 1) - d + k) d - win (welchZ p g) (t' + (p - 1) - d) d) := by
    have hI : ((cyclicWindow (p - 1) (welchPowIdx p g) d (t + k) : Nat) : Int) +
        ((cycIdx (p - 1) (welchPowIdx p g) (t + k) : Nat) : Int) +
        (((cyclicWindow (p - 1) (welchPowIdx p g) d t' : Nat) : Int) +
          ((cycIdx (p - 1) (welchPowIdx p g) t' : Nat) : Int)) =
        ((cyclicWindow (p - 1) (welchPowIdx p g) d (t' + k) : Nat) : Int) +
        ((cycIdx (p - 1) (welchPowIdx p g) (t' + k) : Nat) : Int) +
        (((cyclicWindow (p - 1) (welchPowIdx p g) d t : Nat) : Int) +
          ((cycIdx (p - 1) (welchPowIdx p g) t : Nat) : Int)) := by
      omega
    rw [c1, c2, c3, c4, w1, w2, w3, w4] at hI
    refine ⟨x2 - x1 - x4 + x3, ?_⟩
    have hdist : (p : Int) * (x2 - x1 - x4 + x3) =
        (p : Int) * x2 - (p : Int) * x1 - (p : Int) * x4 + (p : Int) * x3 := by grind
    rw [hdist, ← hx1, ← hx2, ← hx3, ← hx4]
    omega
  have hdv := hcore hD
  have e3 : t + (p - 1) - d + d = t + (p - 1) := by omega
  have e4 : t' + (p - 1) - d + d = t' + (p - 1) := by omega
  rw [e3, e4] at hdv
  have r1 := welchZ_range p g hp hp3 hpr (t + (p - 1))
  have r2 := welchZ_range p g hp hp3 hpr (t' + (p - 1))
  have hz := int_eq_zero_of_dvd_of_lt (p : Int) _ hdv (by omega) (by omega)
  exact welchZ_inj p g hp hp3 hpr t t' ht ht' (by omega)

/-- `AFFINE-DESIGN` — **R4: statement (ii), across the strands.** Under the hypotheses of
    `cyclicChain_EE_inj`: if the arc of length `2k` that starts at the even position `2t'` and the arc of length
    `2k` that starts at the odd position `2t + 1` have equal sums, then `t' = (t + (p-1)/2) mod (p - 1)`: the
    only even-start arc that can match an odd-start arc is its partner half a cycle later. -/
theorem cyclicChain_EO_partner (p g d : Nat) (H : CancellingPrimRoot p g d) (k : Nat) (hk1 : 1 ≤ k)
    (hk2 : k < p - 1) (t t' : Nat) (ht' : t' < p - 1)
    (heq : rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t') (2 * k) =
      rangeSum (neck (p - 1) (welchPowIdx p g) d) (2 * t + 1) (2 * k)) :
    t' = (t + (p - 1) / 2) % (p - 1) := by
  have hcore := welch_strand_core p g d H k hk1 hk2 (t + (p - 1) - d) (t' + (p - 1) - d) (-1)
  obtain ⟨hp, hp3, hpr, hd, hcan⟩ := H
  have hCan := cancelling_of_root p g d hp hp3 hpr hcan
  have hb : ∀ u < p - 1, 1 ≤ welchPowIdx p g u ∧ welchPowIdx p g u ≤ p - 1 :=
    (welchPowIdx_isPerm p g hp hp3 hpr).1
  have h1 := neck_arc_OO (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t k
  have h2 := neck_arc_EE (p - 1) d (by omega) (by omega) (welchPowIdx p g) hb t' k
  have c1 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t
  have c2 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t + k)
  have c3 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 t'
  have c4 := cyclicWindow_welch_cast p g d (by omega) hpr.2.2.1 (t' + k)
  have w1 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) t
  have w2 := cycIdx_welch_cast p g d (by omega) hpr.2.2.1 (by omega) (t + k)
  have e1 : t + k + (p - 1) - d = t + (p - 1) - d + k := by omega
  have e2 : t' + k + (p - 1) - d = t' + (p - 1) - d + k := by omega
  rw [e1] at c2 w2
  rw [e2] at c4
  obtain ⟨x1, hx1⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t + (p - 1) - d)
  obtain ⟨x2, hx2⟩ := cancel_next (p : Int) (g : Int) d (welchZ p g) (welchZ_powSeq p g) hCan
    (t + (p - 1) - d + k)
  have hD : (p : Int) ∣ (win (welchZ p g) (t + (p - 1) - d + k) d - win (welchZ p g) (t + (p - 1) - d) d) -
      (-1) * (win (welchZ p g) (t' + (p - 1) - d + k) d - win (welchZ p g) (t' + (p - 1) - d) d) := by
    have hI : ((cyclicWindow (p - 1) (welchPowIdx p g) d (t' + k) : Nat) : Int) +
        (((cyclicWindow (p - 1) (welchPowIdx p g) d t : Nat) : Int) +
          ((cycIdx (p - 1) (welchPowIdx p g) t : Nat) : Int)) =
        ((cyclicWindow (p - 1) (welchPowIdx p g) d (t + k) : Nat) : Int) +
        ((cycIdx (p - 1) (welchPowIdx p g) (t + k) : Nat) : Int) +
        ((cyclicWindow (p - 1) (welchPowIdx p g) d t' : Nat) : Int) := by
      omega
    rw [c1, c2, c3, c4, w1, w2] at hI
    refine ⟨x2 - x1, ?_⟩
    have hdist : (p : Int) * (x2 - x1) = (p : Int) * x2 - (p : Int) * x1 := Int.mul_sub _ _ _
    rw [hdist, ← hx1, ← hx2]
    omega
  have hdv := hcore hD
  have e3 : t + (p - 1) - d + d = t + (p - 1) := by omega
  have e4 : t' + (p - 1) - d + d = t' + (p - 1) := by omega
  rw [e3, e4] at hdv
  have r1 := welchZ_range p g hp hp3 hpr (t + (p - 1))
  have r2 := welchZ_range p g hp hp3 hpr (t' + (p - 1))
  have hdv2 : (p : Int) ∣ welchZ p g (t + (p - 1)) + welchZ p g (t' + (p - 1)) - (p : Int) := by
    obtain ⟨c, hc⟩ := hdv
    exact ⟨c - 1, by rw [Int.mul_sub, ← hc]; omega⟩
  have hz := int_eq_zero_of_dvd_of_lt (p : Int) _ hdv2 (by omega) (by omega)
  have hhalf := welchZ_half p g hp hp3 hpr (t + (p - 1))
  have e5 : t + (p - 1) + (p - 1) / 2 = (t + (p - 1) / 2) % (p - 1) + (p - 1) * ((t + (p - 1) / 2) / (p - 1) + 1) := by
    have hdm := Nat.div_add_mod (t + (p - 1) / 2) (p - 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hper : welchZ p g (t + (p - 1) + (p - 1) / 2) =
      welchZ p g ((t + (p - 1) / 2) % (p - 1) + (p - 1)) := by
    unfold welchZ
    rw [← cycIdx_welchPow p g (by omega) hpr.2.2.1, ← cycIdx_welchPow p g (by omega) hpr.2.2.1,
      cycIdx_add_period]
    unfold cycIdx
    have e6 : t + (p - 1) + (p - 1) / 2 = t + (p - 1) / 2 + (p - 1) := by omega
    rw [e6, Nat.add_mod_right, Nat.mod_mod]
  exact welchZ_inj p g hp hp3 hpr t' ((t + (p - 1) / 2) % (p - 1)) ht' (Nat.mod_lt _ (by omega))
    (by rw [← hper]; omega)

/-! ## 5. The repeated even-length run sums of a cut, counted directly from the arrangement -/

/-- The cut at `q` of the cyclic delay chain on `w(t) = g^t mod p`, as the list of its `2(p-1)` entries:
    entry `j` is `cutPerm (2(p-1)) q (cyclicDelayChainPerm (p-1) (welchPowIdx p g) d) j`. -/
def cutList (p g d q : Nat) : List Nat :=
  (List.range (2 * (p - 1))).map
    (cutPerm (2 * (p - 1)) q (cyclicDelayChainPerm (p - 1) (welchPowIdx p g) d))

/-- The sums of all runs of length `L` of a list, by starting position: the run that starts at an entry is
    the sum of the first `L` entries from there, as long as `L` entries are left. -/
def runSums (L : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if L ≤ xs.length + 1 then ((x :: xs).take L).sum :: runSums L xs else []

/-- `AFFINE-DESIGN` (tool, any function). The first `L` entries of the table `f a, f (a+1), …` sum to
    `rangeSum f a L`. -/
theorem take_table_sum (f : Nat → Nat) : ∀ (L a K : Nat), L ≤ K →
    (((List.range' a K).map f).take L).sum = rangeSum f a L
  | 0, _, _, _ => rfl
  | L + 1, a, 0, h => by omega
  | L + 1, a, K + 1, h => by
    rw [List.range'_succ, List.map_cons, List.take_succ_cons, List.sum_cons,
      take_table_sum f L (a + 1) K (by omega), rangeSum_head]

/-- `AFFINE-DESIGN` (tool, any function). The run sums of a table of values are the `rangeSum`s of the function:
    for `1 ≤ L`, `runSums L [f a, …, f (a + k - 1)] = [rangeSum f a L, …, rangeSum f (a + k - L) L]`. -/
theorem runSums_table (f : Nat → Nat) (L : Nat) (hL : 1 ≤ L) : ∀ (k a : Nat),
    runSums L ((List.range' a k).map f) = (List.range' a (k + 1 - L)).map (fun u => rangeSum f u L)
  | 0, a => by
    have e : 0 + 1 - L = 0 := by omega
    rw [e]
    rfl
  | k + 1, a => by
    have ih := runSums_table f L hL k (a + 1)
    have hlen : ((List.range' (a + 1) k).map f).length = k := by
      rw [List.length_map, List.length_range']
    have hrs : runSums L ((List.range' a (k + 1)).map f) =
        if L ≤ k + 1 then (((List.range' a (k + 1)).map f).take L).sum ::
          runSums L ((List.range' (a + 1) k).map f) else [] := by
      rw [List.range'_succ, List.map_cons]
      simp only [runSums, hlen]
    rw [hrs]
    by_cases hc : L ≤ k + 1
    · have e : k + 1 + 1 - L = (k + 1 - L) + 1 := by omega
      have hR : (List.range' a (k + 1 + 1 - L)).map (fun u => rangeSum f u L) =
          rangeSum f a L :: (List.range' (a + 1) (k + 1 - L)).map (fun u => rangeSum f u L) := by
        rw [e, List.range'_succ, List.map_cons]
      simp only [hc, ↓reduceIte]
      rw [hR, take_table_sum f L a (k + 1) hc, ih]
    · have e : k + 1 + 1 - L = 0 := by omega
      simp only [hc, ↓reduceIte]
      rw [e]
      rfl

/-- `AFFINE-DESIGN`. **The run sums of a cut are its `rangeSum`s.** For `1 ≤ L`, the list
    `runSums L (cutList p g d q)` is the list of `rangeSum π u L`, `u = 0 .. 2(p-1) - L`, where `π` is the cut at
    `q` of the cyclic delay chain: the sums of all runs of length `L` of the arrangement, as everywhere else in
    the repository. -/
theorem runSums_cutList (p g d q L : Nat) (hL : 1 ≤ L) :
    runSums L (cutList p g d q) =
      (List.range (2 * (p - 1) + 1 - L)).map
        (fun u => rangeSum (cutPerm (2 * (p - 1)) q (cyclicDelayChainPerm (p - 1) (welchPowIdx p g) d)) u L) := by
  unfold cutList
  rw [List.range_eq_range', List.range_eq_range']
  exact runSums_table _ L hL (2 * (p - 1)) 0

/-- `F(L + 2) + F(L + 4) + … + F(L + 2r)`. -/
def sumEvenLens (F : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | L, r + 1 => F (L + 2) + sumEvenLens F (L + 2) r

/-- The number of distinct (length, sum) among the runs of even length `2, 4, …, 2⌊|l|/2⌋` of a list. -/
def evenDistinct (l : List Nat) : Nat :=
  sumEvenLens (fun L => E34RigidTerm.distinctCount (runSums L l)) 0 (l.length / 2)

/-- The number of pairs of runs of one even length with equal sums, over the even lengths of a list. -/
def evenRepeats (l : List Nat) : Nat :=
  sumEvenLens (fun L => E34RigidTerm.equalPairs (runSums L l)) 0 (l.length / 2)

/-- `C(a, 2) = a (a - 1) / 2`. -/
def choose2 (a : Nat) : Nat := a * (a - 1) / 2

/-- The number of entries of a list equal to `i`. -/
def levelCount (i : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if c = i then 1 else 0) + levelCount i cs

/-- `F(1) + F(2) + … + F(n)`. -/
def sumLevels (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumLevels F n + F (n + 1)

/-- `Σ_{i=1}^{2d} C(a_i, 2)`, `a_i` the number of entries equal to `i`: the number of pairs of equal entries of
    a list with entries in `1 .. 2d`. -/
def pairsByLevel (d : Nat) (cs : List Nat) : Nat :=
  sumLevels (fun i => choose2 (levelCount i cs)) (2 * d)

/-- The staircase levels `c(s), c(s + 1), …, c(s + k - 1)`. -/
def stairSeg (p g d s k : Nat) : List Nat :=
  (List.range k).map (fun i => stairLevel p g d (s + i))

/-- **The formula of (iii)** at the cut `q` (`s = ⌊q/2⌋`, `h = (p-1)/2`):
    `N_E = Σ_i [C(a_i, 2) + C(b_i, 2)]`, where `a_i` is the number of `u ∈ [s, s + h]` with `c(u) = i`, and `b_i`
    the number of `u ∈ [s + h, s + 2h - 1]` (even `q`) or `u ∈ [s + h + 1, s + 2h]` (odd `q`) with `c(u) = i`. -/
def rigidCountCut (p g d q : Nat) : Nat :=
  pairsByLevel d (stairSeg p g d (q / 2) ((p - 1) / 2 + 1)) +
  pairsByLevel d (stairSeg p g d (q / 2 + (p - 1) / 2 + q % 2) ((p - 1) / 2))

/-- `Σ_{i=1}^{2d} a_i²`. -/
def squaresByLevel (d : Nat) (cs : List Nat) : Nat :=
  sumLevels (fun i => levelCount i cs * levelCount i cs) (2 * d)

/-! ### The formula has period `h` in the cut: `N_E(s + h) = N_E(s)` (R4) -/

/-- `AFFINE-DESIGN` (tool). `sumLevels` depends only on the values at `1 .. n`. -/
theorem sumLevels_congr (F G : Nat → Nat) :
    ∀ n, (∀ i, 1 ≤ i → i ≤ n → F i = G i) → sumLevels F n = sumLevels G n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumLevels]
    rw [sumLevels_congr F G n (fun i h1 h2 => h i h1 (by omega)), h (n + 1) (by omega) (by omega)]

/-- `AFFINE-DESIGN` (tool). `F(2) + … + F(n + 1) + F(1) = F(1) + … + F(n + 1)`. -/
theorem sumLevels_shift (F : Nat → Nat) :
    ∀ n, sumLevels (fun j => F (j + 1)) n + F 1 = sumLevels F (n + 1)
  | 0 => by simp [sumLevels]
  | n + 1 => by
    have ih := sumLevels_shift F n
    simp only [sumLevels] at ih ⊢
    omega

/-- `AFFINE-DESIGN` (tool). A sum over the levels `1 .. n` read backwards. -/
theorem sumLevels_reverse : ∀ (n : Nat) (F : Nat → Nat),
    sumLevels (fun i => F (n + 1 - i)) n = sumLevels F n
  | 0, _ => rfl
  | n + 1, F => by
    have ih := sumLevels_reverse n (fun j => F (j + 1))
    have hc : sumLevels (fun i => F (n + 1 + 1 - i)) n = sumLevels (fun i => F (n + 1 - i + 1)) n :=
      sumLevels_congr _ _ n (fun i h1 h2 => by
        have e : n + 1 + 1 - i = n + 1 - i + 1 := by omega
        rw [e])
    have hs := sumLevels_shift F n
    have e1 : sumLevels (fun i => F (n + 1 + 1 - i)) (n + 1) =
        sumLevels (fun i => F (n + 1 + 1 - i)) n + F (n + 1 + 1 - (n + 1)) := rfl
    have e2 : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [e1, e2, hc, ih, hs]

/-- `AFFINE-DESIGN` (tool, any list with entries in `1 .. 2d`). Complementing the entries `c ↦ 2d + 1 - c`
    moves the count of level `i` to level `2d + 1 - i`. -/
theorem levelCount_compl (d i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * d) :
    ∀ cs : List Nat, (∀ c ∈ cs, 1 ≤ c ∧ c ≤ 2 * d) →
      levelCount i (cs.map (fun c => 2 * d + 1 - c)) = levelCount (2 * d + 1 - i) cs
  | [], _ => rfl
  | c :: cs, h => by
    have hc := h c (List.mem_cons_self ..)
    have ih := levelCount_compl d i hi1 hi2 cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, levelCount]
    rw [ih]
    by_cases hci : c = 2 * d + 1 - i
    · have h2 : 2 * d + 1 - c = i := by omega
      have e1 : (if 2 * d + 1 - c = i then 1 else 0 : Nat) = 1 := by simp only [h2, ↓reduceIte]
      have e2 : (if c = 2 * d + 1 - i then 1 else 0 : Nat) = 1 := by simp only [← hci, ↓reduceIte]
      rw [e1, e2]
    · have h2 : ¬ (2 * d + 1 - c = i) := by omega
      have e1 : (if 2 * d + 1 - c = i then 1 else 0 : Nat) = 0 := by simp only [h2, ↓reduceIte]
      have e2 : (if c = 2 * d + 1 - i then 1 else 0 : Nat) = 0 := by simp only [hci, ↓reduceIte]
      rw [e1, e2]

/-- `AFFINE-DESIGN` (tool, any list with entries in `1 .. 2d`). The number of pairs of equal entries does not
    change when every entry `c` is replaced by `2d + 1 - c`. -/
theorem pairsByLevel_compl (d : Nat) (cs : List Nat) (h : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ 2 * d) :
    pairsByLevel d (cs.map (fun c => 2 * d + 1 - c)) = pairsByLevel d cs := by
  unfold pairsByLevel
  rw [sumLevels_congr _ (fun i => choose2 (levelCount (2 * d + 1 - i) cs)) (2 * d)
    (fun i h1 h2 => by rw [levelCount_compl d i h1 h2 cs h])]
  exact sumLevels_reverse (2 * d) (fun i => choose2 (levelCount i cs))

/-- `AFFINE-DESIGN` (tool). Under `CancellingPrimRoot p g d` the staircase levels of a segment lie in
    `1 .. 2d`. -/
theorem stairSeg_bounds (p g d : Nat) (H : CancellingPrimRoot p g d) (s k : Nat) :
    ∀ c ∈ stairSeg p g d s k, 1 ≤ c ∧ c ≤ 2 * d := by
  intro c hc
  unfold stairSeg at hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact stairLevel_bounds p g d H (s + i)

/-- `AFFINE-DESIGN` (tool). Under `CancellingPrimRoot p g d` the staircase levels half a cycle later are the
    complements `2d + 1 - c`. -/
theorem stairSeg_half (p g d : Nat) (H : CancellingPrimRoot p g d) (s k : Nat) :
    stairSeg p g d (s + (p - 1) / 2) k = (stairSeg p g d s k).map (fun c => 2 * d + 1 - c) := by
  unfold stairSeg
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have hh := stairLevel_half p g d H (s + i)
  have e : s + (p - 1) / 2 + i = s + i + (p - 1) / 2 := by omega
  simp only [Function.comp_apply]
  rw [e]
  omega

/-- `AFFINE-DESIGN` — **R4: the formula has period `h` in the cut.** For every odd prime `p`, every primitive
    root `g` with `g^(d+1) + g^d ≡ 2 (mod p)` and every `q`: moving the cut by `p - 1 = 2h` positions (`h`
    blocks) does not change `N_E`:  `rigidCountCut p g d (q + (p - 1)) = rigidCountCut p g d q`. -/
theorem rigidCountCut_period (p g d : Nat) (H : CancellingPrimRoot p g d) (q : Nat) :
    rigidCountCut p g d (q + (p - 1)) = rigidCountCut p g d q := by
  have hodd : p % 2 = 1 := by
    have h2 := H.1.2 2 (by omega) (by have := H.2.1; omega)
    omega
  have e1 : (q + (p - 1)) / 2 = q / 2 + (p - 1) / 2 := by omega
  have e2 : (q + (p - 1)) % 2 = q % 2 := by omega
  have e3 : q / 2 + (p - 1) / 2 + (p - 1) / 2 + q % 2 = q / 2 + (p - 1) / 2 + q % 2 + (p - 1) / 2 := by
    omega
  unfold rigidCountCut
  rw [e1, e2, e3, stairSeg_half p g d H (q / 2), stairSeg_half p g d H (q / 2 + (p - 1) / 2 + q % 2),
    pairsByLevel_compl d _ (stairSeg_bounds p g d H _ _),
    pairsByLevel_compl d _ (stairSeg_bounds p g d H _ _)]

/-! ### The closed form at the even cuts: `N_E = Σ_i a_i² - h - a_{c(s+h)}` (R4) -/

/-- **The closed form at the even cut `2s`:** `N_E = Σ_i a_i² - h - a_{c(s+h)}` (stated without
    subtraction), `a_i` the number of `u ∈ [s, s + h]` with `c(u) = i`, `h = (p-1)/2`. -/
def ClosedFormAt (p g d s : Nat) : Prop :=
  rigidCountCut p g d (2 * s) + (p - 1) / 2 +
      levelCount (stairLevel p g d (s + (p - 1) / 2)) (stairSeg p g d s ((p - 1) / 2 + 1)) =
    squaresByLevel d (stairSeg p g d s ((p - 1) / 2 + 1))

/-- `AFFINE-DESIGN` (tool). `C(a + 1, 2) = C(a, 2) + a`. -/
theorem choose2_succ (a : Nat) : choose2 (a + 1) = choose2 a + a := by
  unfold choose2
  cases a with
  | zero => rfl
  | succ b =>
    have e : (b + 1 + 1) * (b + 1 + 1 - 1) = (b + 1) * (b + 1 - 1) + 2 * (b + 1) := by
      have e1 : b + 1 + 1 - 1 = b + 1 := by omega
      have e2 : b + 1 - 1 = b := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add (b + 1) b 1, Nat.mul_one]
      omega
    rw [e, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- `AFFINE-DESIGN` (tool). `a² = 2 C(a, 2) + a`. -/
theorem sq_eq_choose2 : ∀ a : Nat, a * a = 2 * choose2 a + a
  | 0 => rfl
  | a + 1 => by
    have ih := sq_eq_choose2 a
    rw [choose2_succ, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- `AFFINE-DESIGN` (tool). `sumLevels` is additive. -/
theorem sumLevels_add (F G : Nat → Nat) :
    ∀ n, sumLevels (fun i => F i + G i) n = sumLevels F n + sumLevels G n
  | 0 => rfl
  | n + 1 => by
    have ih := sumLevels_add F G n
    simp only [sumLevels]
    omega

/-- `AFFINE-DESIGN` (tool). A function supported at one level `c > n` sums to `0` over the levels `1 .. n`. -/
theorem sumLevels_single_zero (c : Nat) (G : Nat → Nat) :
    ∀ n, n < c → sumLevels (fun i => if c = i then G i else 0) n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumLevels_single_zero c G n (by omega)
    have hc : ¬ c = n + 1 := by omega
    simp only [sumLevels, ih, hc, ↓reduceIte]

/-- `AFFINE-DESIGN` (tool). A sum over the levels `1 .. n` of a function supported at one level `c` in
    `1 .. n`. -/
theorem sumLevels_single (c : Nat) (G : Nat → Nat) :
    ∀ n, 1 ≤ c → c ≤ n → sumLevels (fun i => if c = i then G i else 0) n = G c
  | 0, h1, h2 => by omega
  | n + 1, h1, h2 => by
    by_cases hc : c = n + 1
    · have hz := sumLevels_single_zero c G n (by omega)
      have e : sumLevels (fun i => if c = i then G i else 0) (n + 1) =
          sumLevels (fun i => if c = i then G i else 0) n + (if c = n + 1 then G (n + 1) else 0) := rfl
      rw [e, hz]
      simp only [hc, ↓reduceIte, Nat.zero_add]
    · have ih := sumLevels_single c G n h1 (by omega)
      have e : sumLevels (fun i => if c = i then G i else 0) (n + 1) =
          sumLevels (fun i => if c = i then G i else 0) n + (if c = n + 1 then G (n + 1) else 0) := rfl
      rw [e, ih]
      simp only [hc, ↓reduceIte, Nat.add_zero]

/-- `AFFINE-DESIGN` (tool, any list). Appending one entry `c` raises the count of level `c` by one. -/
theorem levelCount_append_single (i c : Nat) : ∀ cs : List Nat,
    levelCount i (cs ++ [c]) = levelCount i cs + (if c = i then 1 else 0)
  | [] => by simp [levelCount]
  | x :: cs => by
    have ih := levelCount_append_single i c cs
    simp only [List.cons_append, levelCount]
    rw [ih]
    omega

/-- `AFFINE-DESIGN` (tool, any list with entries in `1 .. n`). The level counts add up to the length. -/
theorem sumLevels_levelCount (n : Nat) : ∀ cs : List Nat, (∀ c ∈ cs, 1 ≤ c ∧ c ≤ n) →
    sumLevels (fun i => levelCount i cs) n = cs.length
  | [], _ => by
    have h0 : sumLevels (fun i => levelCount i ([] : List Nat)) n = sumLevels (fun _ => 0) n := rfl
    have hz : ∀ k, sumLevels (fun _ => 0) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [sumLevels, ih]
    rw [h0, hz]
    rfl
  | x :: cs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := sumLevels_levelCount n cs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have e : sumLevels (fun i => levelCount i (x :: cs)) n =
        sumLevels (fun i => (if x = i then 1 else 0) + levelCount i cs) n := rfl
    have hs := sumLevels_single x (fun _ => 1) n hx.1 hx.2
    rw [e, sumLevels_add, hs, ih, List.length_cons]
    omega

/-- `AFFINE-DESIGN` (tool, any list with entries in `1 .. 2d`). The closed form on lists: if `cs` has entries in
    `1 .. 2d` and `1 ≤ c ≤ 2d`, then with `A = cs ++ [c]` and `a_i` the number of entries of `A` equal to `i`:
    `Σ C(a_i, 2) + Σ C(a'_i, 2) + |cs| + a_c = Σ a_i²`, where `a'` are the counts of `cs`. -/
theorem closedForm_list (d c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 * d) (cs : List Nat)
    (h : ∀ x ∈ cs, 1 ≤ x ∧ x ≤ 2 * d) :
    pairsByLevel d (cs ++ [c]) + pairsByLevel d cs + cs.length + levelCount c (cs ++ [c]) =
      squaresByLevel d (cs ++ [c]) := by
  -- pairs of the longer list
  have hP : pairsByLevel d (cs ++ [c]) = pairsByLevel d cs + levelCount c cs := by
    unfold pairsByLevel
    rw [sumLevels_congr _ (fun i => choose2 (levelCount i cs) +
        (if c = i then levelCount i cs else 0)) (2 * d) (fun i _ _ => by
      rw [levelCount_append_single]
      by_cases hci : c = i
      · simp only [hci, ↓reduceIte]
        exact choose2_succ _
      · simp only [hci, ↓reduceIte, Nat.add_zero]),
      sumLevels_add, sumLevels_single c (fun i => levelCount i cs) (2 * d) hc1 hc2]
  -- squares of the longer list
  have hS : squaresByLevel d (cs ++ [c]) =
      squaresByLevel d cs + (2 * levelCount c cs + 1) := by
    unfold squaresByLevel
    rw [sumLevels_congr _ (fun i => levelCount i cs * levelCount i cs +
        (if c = i then 2 * levelCount i cs + 1 else 0)) (2 * d) (fun i _ _ => by
      rw [levelCount_append_single]
      by_cases hci : c = i
      · simp only [hci, ↓reduceIte]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      · simp only [hci, ↓reduceIte, Nat.add_zero]),
      sumLevels_add, sumLevels_single c (fun i => 2 * levelCount i cs + 1) (2 * d) hc1 hc2]
  -- squares of the shorter list
  have hQ : squaresByLevel d cs = 2 * pairsByLevel d cs + cs.length := by
    unfold squaresByLevel pairsByLevel
    rw [sumLevels_congr _ (fun i => choose2 (levelCount i cs) +
        (choose2 (levelCount i cs) + levelCount i cs)) (2 * d) (fun i _ _ => by
      rw [sq_eq_choose2]
      omega),
      sumLevels_add, sumLevels_add, sumLevels_levelCount (2 * d) cs h]
    omega
  have hL : levelCount c (cs ++ [c]) = levelCount c cs + 1 := by
    rw [levelCount_append_single]
    simp only [↓reduceIte]
  rw [hP, hS, hQ, hL]
  omega

/-- `AFFINE-DESIGN` (tool). A segment of `k + 1` levels is the segment of `k` levels and the next level. -/
theorem stairSeg_succ (p g d s k : Nat) :
    stairSeg p g d s (k + 1) = stairSeg p g d s k ++ [stairLevel p g d (s + k)] := by
  unfold stairSeg
  rw [List.range_succ, List.map_append]
  rfl

/-- `AFFINE-DESIGN` (tool). A segment of `k` levels has `k` entries. -/
theorem stairSeg_length (p g d s k : Nat) : (stairSeg p g d s k).length = k := by
  unfold stairSeg
  rw [List.length_map, List.length_range]

/-- `AFFINE-DESIGN` — **R4: the closed form at the even cuts.** For every odd prime `p`, every primitive root `g`
    with `g^(d+1) + g^d ≡ 2 (mod p)` and every `s`, with `h = (p-1)/2` and `a_i` the number of `u ∈ [s, s + h]`
    with `c(u) = i`:  `N_E(2s) = Σ_i a_i² - h - a_{c(s+h)}`, stated without subtraction as
    `N_E(2s) + h + a_{c(s+h)} = Σ_i a_i²`.  (A statement about the formula `rigidCountCut`, not about the direct
    count of the arrangement.) -/
theorem closedForm_general (p g d : Nat) (H : CancellingPrimRoot p g d) (s : Nat) :
    ClosedFormAt p g d s := by
  unfold ClosedFormAt rigidCountCut
  have e1 : 2 * s / 2 = s := by omega
  have e2 : 2 * s % 2 = 0 := by omega
  have e3 : s + (p - 1) / 2 + 0 = s + (p - 1) / 2 := rfl
  rw [e1, e2, e3, stairSeg_half p g d H s ((p - 1) / 2),
    pairsByLevel_compl d _ (stairSeg_bounds p g d H s _), stairSeg_succ]
  have hc := stairLevel_bounds p g d H (s + (p - 1) / 2)
  have hl := closedForm_list d (stairLevel p g d (s + (p - 1) / 2)) hc.1 hc.2
    (stairSeg p g d s ((p - 1) / 2)) (stairSeg_bounds p g d H s _)
  rw [stairSeg_length] at hl
  exact hl

/-! ### A fast, verified way to evaluate `evenDistinct` -/

/-- The run sums by a sliding window: `lead` is the list without its first `L` entries, `lag` the list, `S`
    the sum of the first `L` entries of `lag`. -/
def slideSums : List Nat → List Nat → Nat → List Nat
  | [], _, S => [S]
  | _ :: _, [], _ => []
  | a :: lead, b :: lag, S => S :: slideSums lead lag (S + a - b)

/-- One step of the mask scan; the state is (bit mask of the values seen, number of distinct values). -/
def maskStep (x : Nat) (s : Nat × Nat) : Nat × Nat :=
  (Nat.lor s.1 (Nat.shiftLeft 1 x), s.2 + (1 - Nat.land (Nat.shiftRight s.1 x) 1))

/-- Bit mask of the values of a list and the number of distinct values. -/
def maskScan (xs : List Nat) : Nat × Nat := xs.foldr maskStep (0, 0)

/-- `maskScan` of the sliding-window run sums, without building the list. -/
def scanR : List Nat → List Nat → Nat → Nat × Nat
  | [], _, S => maskStep S (0, 0)
  | _ :: _, [], _ => (0, 0)
  | a :: lead, b :: lag, S => maskStep S (scanR lead lag (S + a - b))

/-- `F` of the sliding-window run sums of every even length: `lead` is the list without its first `L` entries,
    `S` the sum of those entries. -/
def evenSlide (F : List Nat → Nat) (l : List Nat) : List Nat → Nat → Nat
  | a :: b :: rest, S => F (slideSums rest l (S + a + b)) + evenSlide F l rest (S + a + b)
  | _, _ => 0

/-- `evenDistinct` by sliding windows and bit masks. -/
def evenGo (l : List Nat) : List Nat → Nat → Nat
  | a :: b :: rest, S => (scanR rest l (S + a + b)).2 + evenGo l rest (S + a + b)
  | _, _ => 0

/-- `AFFINE-DESIGN` (tool, any list). If the list continues with `a` after its first `k` entries, the first
    `k + 1` entries sum to the first `k` plus `a`, and `rest` is what follows. -/
theorem take_drop_succ : ∀ (k : Nat) (l : List Nat) (a : Nat) (rest : List Nat), l.drop k = a :: rest →
    (l.take (k + 1)).sum = (l.take k).sum + a ∧ l.drop (k + 1) = rest
  | 0, l, a, rest, h => by
    rw [List.drop_zero] at h
    subst h
    simp
  | k + 1, [], a, rest, h => by simp at h
  | k + 1, x :: l', a, rest, h => by
    rw [List.drop_succ_cons] at h
    obtain ⟨h1, h2⟩ := take_drop_succ k l' a rest h
    refine ⟨?_, ?_⟩
    · simp only [List.take_succ_cons, List.sum_cons]
      rw [h1]
      omega
    · rw [List.drop_succ_cons]
      exact h2

/-- `AFFINE-DESIGN` (tool, any list). A list shorter than `L` has no run of length `L`. -/
theorem runSums_of_short (L : Nat) : ∀ l : List Nat, l.length < L → runSums L l = []
  | [], _ => rfl
  | x :: xs, h => by
    have hc : ¬ (L ≤ xs.length + 1) := by
      simp only [List.length_cons] at h
      omega
    simp only [runSums, hc, ↓reduceIte]

/-- `AFFINE-DESIGN` (tool, any list). The sliding window gives the run sums: for `1 ≤ L ≤ |l|`,
    `slideSums (l.drop L) l (l.take L).sum = runSums L l`. -/
theorem slideSums_eq_runSums (L : Nat) (hL : 1 ≤ L) : ∀ lag : List Nat, L ≤ lag.length →
    slideSums (lag.drop L) lag (lag.take L).sum = runSums L lag
  | [], h => by
    simp only [List.length_nil] at h
    omega
  | b :: lag', h => by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    have hc : k + 1 ≤ lag'.length + 1 := by
      simp only [List.length_cons] at h
      exact h
    have hrun : runSums (k + 1) (b :: lag') =
        ((b :: lag').take (k + 1)).sum :: runSums (k + 1) lag' := by
      simp only [runSums, hc, ↓reduceIte]
    rw [hrun, List.drop_succ_cons]
    by_cases hlen : k + 1 ≤ lag'.length
    · cases hd : lag'.drop k with
      | nil =>
        have hl := congrArg List.length hd
        rw [List.length_drop, List.length_nil] at hl
        omega
      | cons a lead' =>
        obtain ⟨hs, hdr⟩ := take_drop_succ k lag' a lead' hd
        have ih := slideSums_eq_runSums (k + 1) hL lag' hlen
        rw [hdr, hs] at ih
        have e : ((b :: lag').take (k + 1)).sum + a - b = (lag'.take k).sum + a := by
          simp only [List.take_succ_cons, List.sum_cons]
          omega
        simp only [slideSums]
        rw [e, ih]
    · have hd : lag'.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, runSums_of_short (k + 1) lag' (by omega)]
      simp only [slideSums]

/-- `AFFINE-DESIGN` (tool). The bit read by `maskStep` is the `testBit` of the mask. -/
theorem maskBit_eq (m x : Nat) : Nat.land (Nat.shiftRight m x) 1 = (m.testBit x).toNat := by
  have h1 : Nat.land (Nat.shiftRight m x) 1 = (m >>> x) &&& 1 := rfl
  rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

/-- `AFFINE-DESIGN` (tool, any list). After `maskScan`, bit `y` of the mask is set exactly when `y` is in the
    list, and the count is the number of distinct values. -/
theorem maskScan_spec : ∀ xs : List Nat,
    (∀ y, (maskScan xs).1.testBit y = xs.contains y) ∧
      (maskScan xs).2 = E34RigidTerm.distinctCount xs
  | [] => by
    refine ⟨fun y => ?_, rfl⟩
    simp [maskScan]
  | x :: xs => by
    obtain ⟨ih1, ih2⟩ := maskScan_spec xs
    have e : maskScan (x :: xs) = maskStep x (maskScan xs) := rfl
    have e1 : (maskStep x (maskScan xs)).1 = (maskScan xs).1 ||| (1 <<< x) := rfl
    have e2 : (maskStep x (maskScan xs)).2 =
        (maskScan xs).2 + (1 - Nat.land (Nat.shiftRight (maskScan xs).1 x) 1) := rfl
    refine ⟨fun y => ?_, ?_⟩
    · rw [e, e1, Nat.testBit_or, ih1 y, Nat.one_shiftLeft, Nat.testBit_two_pow, List.contains_cons,
        Bool.or_comm]
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hxy : ¬ x = y := fun e3 => hyx e3.symm
        simp [hyx, hxy]
    · rw [e, e2, maskBit_eq, ih1 x, ih2]
      by_cases hc : xs.contains x = true
      · simp only [E34RigidTerm.distinctCount, hc, ↓reduceIte, Bool.toNat_true]
        omega
      · have hf : xs.contains x = false := by simpa using hc
        simp only [E34RigidTerm.distinctCount, hf, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]

/-- `AFFINE-DESIGN` (tool, any lists). `scanR` is `maskScan` of the sliding-window run sums. -/
theorem scanR_eq : ∀ (lead lag : List Nat) (S : Nat),
    scanR lead lag S = maskScan (slideSums lead lag S)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: lead, b :: lag, S => by
    have e1 : scanR (a :: lead) (b :: lag) S = maskStep S (scanR lead lag (S + a - b)) := rfl
    have e2 : maskScan (slideSums (a :: lead) (b :: lag) S) =
        maskStep S (maskScan (slideSums lead lag (S + a - b))) := rfl
    rw [e1, e2, scanR_eq lead lag (S + a - b)]

/-- `AFFINE-DESIGN` (tool, any list). `evenSlide F` is the sum of `F (runSums L l)` over the even lengths that
    are left: if `lead` is `l` without its first `L0` entries and `S` their sum, then
    `evenSlide F l lead S = F (runSums (L0+2) l) + F (runSums (L0+4) l) + …` (`⌊|lead|/2⌋` terms). -/
theorem evenSlide_eq (F : List Nat → Nat) (l : List Nat) :
    ∀ (r L0 : Nat) (lead : List Nat) (S : Nat), lead.length / 2 = r → l.drop L0 = lead →
      (l.take L0).sum = S →
      evenSlide F l lead S = sumEvenLens (fun L => F (runSums L l)) L0 r
  | 0, _, [], _, _, _, _ => rfl
  | 0, _, [_], _, _, _, _ => rfl
  | 0, _, _ :: _ :: rest, _, hr, _, _ => by
    simp only [List.length_cons] at hr
    omega
  | r + 1, _, [], _, hr, _, _ => by simp at hr
  | r + 1, _, [_], _, hr, _, _ => by simp at hr
  | r + 1, L0, a :: b :: rest, S, hr, hd, hs => by
    obtain ⟨h1, d1⟩ := take_drop_succ L0 l a (b :: rest) hd
    obtain ⟨h2, d2⟩ := take_drop_succ (L0 + 1) l b rest d1
    have hlen : L0 + 2 ≤ l.length := by
      have hl := congrArg List.length hd
      rw [List.length_drop] at hl
      simp only [List.length_cons] at hl
      omega
    have hr' : rest.length / 2 = r := by
      simp only [List.length_cons] at hr
      omega
    have hS : (l.take (L0 + 2)).sum = S + a + b := by rw [h2, h1, hs]
    have ih := evenSlide_eq F l r (L0 + 2) rest (S + a + b) hr' d2 hS
    have hsl := slideSums_eq_runSums (L0 + 2) (by omega) l hlen
    rw [d2, hS] at hsl
    have e1 : evenSlide F l (a :: b :: rest) S =
        F (slideSums rest l (S + a + b)) + evenSlide F l rest (S + a + b) := rfl
    have e2 : sumEvenLens (fun L => F (runSums L l)) L0 (r + 1) =
        F (runSums (L0 + 2) l) + sumEvenLens (fun L => F (runSums L l)) (L0 + 2) r := rfl
    rw [e1, e2, ih, hsl]

/-- `AFFINE-DESIGN` (tool, any list). `evenGo` is `evenSlide` with the bit-mask count. -/
theorem evenGo_eq_evenSlide (l : List Nat) : ∀ (r : Nat) (lead : List Nat) (S : Nat),
    lead.length / 2 = r →
    evenGo l lead S = evenSlide (fun xs => E34RigidTerm.distinctCount xs) l lead S
  | 0, [], _, _ => rfl
  | 0, [_], _, _ => rfl
  | 0, _ :: _ :: rest, _, hr => by
    simp only [List.length_cons] at hr
    omega
  | r + 1, [], _, hr => by simp at hr
  | r + 1, [_], _, hr => by simp at hr
  | r + 1, a :: b :: rest, S, hr => by
    have hr' : rest.length / 2 = r := by
      simp only [List.length_cons] at hr
      omega
    have e1 : evenGo l (a :: b :: rest) S =
        (scanR rest l (S + a + b)).2 + evenGo l rest (S + a + b) := rfl
    have e2 : evenSlide (fun xs => E34RigidTerm.distinctCount xs) l (a :: b :: rest) S =
        E34RigidTerm.distinctCount (slideSums rest l (S + a + b)) +
          evenSlide (fun xs => E34RigidTerm.distinctCount xs) l rest (S + a + b) := rfl
    rw [e1, e2, evenGo_eq_evenSlide l r rest (S + a + b) hr', scanR_eq, (maskScan_spec _).2]

/-- `AFFINE-DESIGN` (tool, any list). The fast evaluation is `evenDistinct`. -/
theorem evenGo_eq_evenDistinct (l : List Nat) : evenGo l l 0 = evenDistinct l := by
  rw [evenGo_eq_evenSlide l (l.length / 2) l 0 rfl]
  exact evenSlide_eq (fun xs => E34RigidTerm.distinctCount xs) l (l.length / 2) 0 l 0 rfl rfl rfl

/-- `AFFINE-DESIGN` (tool, any list). The sliding-window evaluation of `evenRepeats`. -/
theorem evenSlide_eq_evenRepeats (l : List Nat) :
    evenSlide (fun xs => E34RigidTerm.equalPairs xs) l l 0 = evenRepeats l :=
  evenSlide_eq (fun xs => E34RigidTerm.equalPairs xs) l (l.length / 2) 0 l 0 rfl rfl rfl

/-! ## 6. Kernel-checked instances of (iii) at every cut (R3) -/

/-- **The even-length law at the cut `q`** (statement (iii) for one cut): the number of distinct
    (length, sum) among the even-length runs of the cut, plus `N_E = Σ_i [C(a_i, 2) + C(b_i, 2)]` computed from the
    staircase levels, is the number `(p-1)²` of even-length runs.  So `N_E` is the number of even-length runs
    whose (length, sum) is a repeat.  (The definition is the equation with `(p-1)²`; that a cut has `(p-1)²` runs of
    even length is `evenRunCount_cutList` below.) -/
def EvenLawAt (p g d q : Nat) : Prop :=
  evenDistinct (cutList p g d q) + rigidCountCut p g d q = (p - 1) * (p - 1)

/-- **The pair form of the law at the cut `q`:** the number of pairs of even-length runs of one length with
    equal sums is `N_E`. -/
def EvenPairsAt (p g d q : Nat) : Prop :=
  evenRepeats (cutList p g d q) = rigidCountCut p g d q

/-- Two turns of the necklace as a list (entries `0 .. 4(p-1) - 1` of the periodic necklace). -/
def neckTable (p g d : Nat) : List Nat :=
  (List.range (4 * (p - 1))).map (neck (p - 1) (welchPowIdx p g) d)

/-- The staircase levels `c(0), …, c(2(p-1) - 1)` as a list. -/
def levelTable (p g d : Nat) : List Nat :=
  (List.range (2 * (p - 1))).map (stairLevel p g d)

/-- `AFFINE-DESIGN` (tool, any function). A segment of a table of values. -/
theorem map_range_drop_take (f : Nat → Nat) (N s k : Nat) (h : s + k ≤ N) :
    (((List.range N).map f).drop s).take k = (List.range k).map (fun i => f (s + i)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

/-- `AFFINE-DESIGN` (tool). The cut at `q < 2(p-1)` is a segment of the necklace table. -/
theorem neckTable_cut (p g d q : Nat) (hq : q < 2 * (p - 1)) :
    ((neckTable p g d).drop q).take (2 * (p - 1)) = cutList p g d q := by
  unfold neckTable cutList
  rw [map_range_drop_take _ _ q (2 * (p - 1)) (by omega)]
  apply List.map_congr_left
  intro j hj
  exact (cutPerm_eq_neck (p - 1) d q (welchPowIdx p g) j (List.mem_range.mp hj)).symm

/-- `AFFINE-DESIGN` (tool). A segment of the level table is `stairSeg`. -/
theorem levelTable_seg (p g d s k : Nat) (h : s + k ≤ 2 * (p - 1)) :
    ((levelTable p g d).drop s).take k = stairSeg p g d s k := by
  unfold levelTable stairSeg
  exact map_range_drop_take _ _ s k h

/-- `N_E` from the level table. -/
def rigidCountTab (p d : Nat) (LT : List Nat) (q : Nat) : Nat :=
  pairsByLevel d ((LT.drop (q / 2)).take ((p - 1) / 2 + 1)) +
  pairsByLevel d ((LT.drop (q / 2 + (p - 1) / 2 + q % 2)).take ((p - 1) / 2))

/-- `AFFINE-DESIGN` (tool). `rigidCountTab` on the level table is `rigidCountCut`. -/
theorem rigidCountTab_eq (p g d q : Nat) (hq : q < 2 * (p - 1)) :
    rigidCountTab p d (levelTable p g d) q = rigidCountCut p g d q := by
  unfold rigidCountTab rigidCountCut
  rw [levelTable_seg p g d (q / 2) ((p - 1) / 2 + 1) (by omega),
    levelTable_seg p g d (q / 2 + (p - 1) / 2 + q % 2) ((p - 1) / 2) (by omega)]

/-- Boolean form of `EvenLawAt` on the two tables (sliding windows and bit masks). -/
def evenLawCheck (p d : Nat) (NT LT : List Nat) (q : Nat) : Bool :=
  Nat.beq
    (evenGo ((NT.drop q).take (2 * (p - 1))) ((NT.drop q).take (2 * (p - 1))) 0 + rigidCountTab p d LT q)
    ((p - 1) * (p - 1))

/-- `evenLawCheck` on the cuts `a, a + 1, …, a + len - 1`. -/
def evenLawCheckRange (p g d a len : Nat) : Bool :=
  (List.range' a len).all (evenLawCheck p d (neckTable p g d) (levelTable p g d))

/-- `AFFINE-DESIGN` (tool). Soundness of the Boolean check of the even-length law. -/
theorem evenLawCheckRange_sound (p g d a len : Nat) (h : evenLawCheckRange p g d a len = true) :
    ∀ q, a ≤ q → q < a + len → q < 2 * (p - 1) → EvenLawAt p g d q := by
  intro q hq1 hq2 hq3
  unfold evenLawCheckRange at h
  have h1 := List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨hq1, hq2⟩)
  unfold evenLawCheck at h1
  rw [neckTable_cut p g d q hq3, rigidCountTab_eq p g d q hq3, evenGo_eq_evenDistinct] at h1
  exact Nat.eq_of_beq_eq_true h1


/-- Boolean form of `EvenPairsAt` on the two tables (sliding windows, pairs counted directly). -/
def evenPairsCheck (p d : Nat) (NT LT : List Nat) (q : Nat) : Bool :=
  Nat.beq
    (evenSlide (fun xs => E34RigidTerm.equalPairs xs) ((NT.drop q).take (2 * (p - 1)))
      ((NT.drop q).take (2 * (p - 1))) 0)
    (rigidCountTab p d LT q)

/-- `evenPairsCheck` on every cut. -/
def evenPairsCheckAll (p g d : Nat) : Bool :=
  (List.range (2 * (p - 1))).all (evenPairsCheck p d (neckTable p g d) (levelTable p g d))

/-- `AFFINE-DESIGN` (tool). Soundness of the Boolean check of the pair form. -/
theorem evenPairsCheckAll_sound (p g d : Nat) (h : evenPairsCheckAll p g d = true) :
    ∀ q, q < 2 * (p - 1) → EvenPairsAt p g d q := by
  intro q hq
  unfold evenPairsCheckAll at h
  have h1 := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  unfold evenPairsCheck at h1
  rw [neckTable_cut p g d q hq, rigidCountTab_eq p g d q hq, evenSlide_eq_evenRepeats] at h1
  exact Nat.eq_of_beq_eq_true h1

/-- Boolean form of `CancellingPrimRoot`. -/
def checkCancellingPrimRoot (p g d : Nat) : Bool :=
  checkPrimeNat p && decide (3 ≤ p) && checkPrimRoot p g && decide (d < p - 1) &&
    decide ((g ^ (d + 1) + g ^ d) % p = 2 % p)

/-- `AFFINE-DESIGN` (tool). Soundness of `checkCancellingPrimRoot`. -/
theorem checkCancellingPrimRoot_sound (p g d : Nat) (h : checkCancellingPrimRoot p g d = true) :
    CancellingPrimRoot p g d := by
  unfold checkCancellingPrimRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨checkPrimeNat_sound p h.1.1.1.1, h.1.1.1.2, checkPrimRoot_sound p g h.1.1.2, h.1.2, h.2⟩

/-- **The even-length law at every cut** of the cyclic delay chain on `w(t) = g^t mod p` with delay `d`:
    `g` is a cancelling primitive root, and statement (iii) holds at each of the `2(p-1)` cuts (`EvenLawAt`). -/
def EvenLawAllCuts (p g d : Nat) : Prop :=
  CancellingPrimRoot p g d ∧ ∀ q, q < 2 * (p - 1) → EvenLawAt p g d q

/-- The pair form of the law at every cut. -/
def EvenPairsAllCuts (p g d : Nat) : Prop := ∀ q, q < 2 * (p - 1) → EvenPairsAt p g d q


/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 3, 1)`: the even-length law at the cuts
    `0 .. 7`. -/
private theorem evenLaw_p5_g3_d1_cuts_0_7 : evenLawCheckRange 5 3 1 0 8 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 3, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p5_g3_d1 : checkCancellingPrimRoot 5 3 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (5, 3, 1)`, `n = 8`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `8` cuts.  One finite instance of one construction. -/
theorem evenLaw_p5_g3_d1 : EvenLawAllCuts 5 3 1 := by
  refine ⟨checkCancellingPrimRoot_sound 5 3 1 root_p5_g3_d1, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 5 3 1 0 8 evenLaw_p5_g3_d1_cuts_0_7 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 2, 2)`: the even-length law at the cuts
    `0 .. 7`. -/
private theorem evenLaw_p5_g2_d2_cuts_0_7 : evenLawCheckRange 5 2 2 0 8 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 2, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p5_g2_d2 : checkCancellingPrimRoot 5 2 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (5, 2, 2)`, `n = 8`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `8` cuts.  One finite instance of one construction. -/
theorem evenLaw_p5_g2_d2 : EvenLawAllCuts 5 2 2 := by
  refine ⟨checkCancellingPrimRoot_sound 5 2 2 root_p5_g2_d2, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 5 2 2 0 8 evenLaw_p5_g2_d2_cuts_0_7 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (7, 5, 1)`: the even-length law at the cuts
    `0 .. 11`. -/
private theorem evenLaw_p7_g5_d1_cuts_0_11 : evenLawCheckRange 7 5 1 0 12 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (7, 5, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p7_g5_d1 : checkCancellingPrimRoot 7 5 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (7, 5, 1)`, `n = 12`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `12` cuts.  One finite instance of one construction. -/
theorem evenLaw_p7_g5_d1 : EvenLawAllCuts 7 5 1 := by
  refine ⟨checkCancellingPrimRoot_sound 7 5 1 root_p7_g5_d1, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 7 5 1 0 12 evenLaw_p7_g5_d1_cuts_0_11 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (11, 2, 3)`: the even-length law at the cuts
    `0 .. 19`. -/
private theorem evenLaw_p11_g2_d3_cuts_0_19 : evenLawCheckRange 11 2 3 0 20 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (11, 2, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p11_g2_d3 : checkCancellingPrimRoot 11 2 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (11, 2, 3)`, `n = 20`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `20` cuts.  One finite instance of one construction. -/
theorem evenLaw_p11_g2_d3 : EvenLawAllCuts 11 2 3 := by
  refine ⟨checkCancellingPrimRoot_sound 11 2 3 root_p11_g2_d3, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 11 2 3 0 20 evenLaw_p11_g2_d3_cuts_0_19 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 11, 1)`: the even-length law at the cuts
    `0 .. 23`. -/
private theorem evenLaw_p13_g11_d1_cuts_0_23 : evenLawCheckRange 13 11 1 0 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 11, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p13_g11_d1 : checkCancellingPrimRoot 13 11 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (13, 11, 1)`, `n = 24`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `24` cuts.  One finite instance of one construction. -/
theorem evenLaw_p13_g11_d1 : EvenLawAllCuts 13 11 1 := by
  refine ⟨checkCancellingPrimRoot_sound 13 11 1 root_p13_g11_d1, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 13 11 1 0 24 evenLaw_p13_g11_d1_cuts_0_23 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 7, 2)`: the even-length law at the cuts
    `0 .. 23`. -/
private theorem evenLaw_p13_g7_d2_cuts_0_23 : evenLawCheckRange 13 7 2 0 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 7, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p13_g7_d2 : checkCancellingPrimRoot 13 7 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (13, 7, 2)`, `n = 24`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `24` cuts.  One finite instance of one construction. -/
theorem evenLaw_p13_g7_d2 : EvenLawAllCuts 13 7 2 := by
  refine ⟨checkCancellingPrimRoot_sound 13 7 2 root_p13_g7_d2, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 13 7 2 0 24 evenLaw_p13_g7_d2_cuts_0_23 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 3, 2)`: the even-length law at the cuts
    `0 .. 31`. -/
private theorem evenLaw_p17_g3_d2_cuts_0_31 : evenLawCheckRange 17 3 2 0 32 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 3, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p17_g3_d2 : checkCancellingPrimRoot 17 3 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (17, 3, 2)`, `n = 32`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `32` cuts.  One finite instance of one construction. -/
theorem evenLaw_p17_g3_d2 : EvenLawAllCuts 17 3 2 := by
  refine ⟨checkCancellingPrimRoot_sound 17 3 2 root_p17_g3_d2, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 17 3 2 0 32 evenLaw_p17_g3_d2_cuts_0_31 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 12, 2)`: the even-length law at the cuts
    `0 .. 31`. -/
private theorem evenLaw_p17_g12_d2_cuts_0_31 : evenLawCheckRange 17 12 2 0 32 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 12, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p17_g12_d2 : checkCancellingPrimRoot 17 12 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (17, 12, 2)`, `n = 32`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `32` cuts.  One finite instance of one construction. -/
theorem evenLaw_p17_g12_d2 : EvenLawAllCuts 17 12 2 := by
  refine ⟨checkCancellingPrimRoot_sound 17 12 2 root_p17_g12_d2, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 17 12 2 0 32 evenLaw_p17_g12_d2_cuts_0_31 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 5, 3)`: the even-length law at the cuts
    `0 .. 31`. -/
private theorem evenLaw_p17_g5_d3_cuts_0_31 : evenLawCheckRange 17 5 3 0 32 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (17, 5, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p17_g5_d3 : checkCancellingPrimRoot 17 5 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (17, 5, 3)`, `n = 32`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `32` cuts.  One finite instance of one construction. -/
theorem evenLaw_p17_g5_d3 : EvenLawAllCuts 17 5 3 := by
  refine ⟨checkCancellingPrimRoot_sound 17 5 3 root_p17_g5_d3, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 17 5 3 0 32 evenLaw_p17_g5_d3_cuts_0_31 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (19, 15, 3)`: the even-length law at the cuts
    `0 .. 35`. -/
private theorem evenLaw_p19_g15_d3_cuts_0_35 : evenLawCheckRange 19 15 3 0 36 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (19, 15, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p19_g15_d3 : checkCancellingPrimRoot 19 15 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (19, 15, 3)`, `n = 36`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `36` cuts.  One finite instance of one construction. -/
theorem evenLaw_p19_g15_d3 : EvenLawAllCuts 19 15 3 := by
  refine ⟨checkCancellingPrimRoot_sound 19 15 3 root_p19_g15_d3, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 19 15 3 0 36 evenLaw_p19_g15_d3_cuts_0_35 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (23, 21, 1)`: the even-length law at the cuts
    `0 .. 43`. -/
private theorem evenLaw_p23_g21_d1_cuts_0_43 : evenLawCheckRange 23 21 1 0 44 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (23, 21, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p23_g21_d1 : checkCancellingPrimRoot 23 21 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (23, 21, 1)`, `n = 44`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `44` cuts.  One finite instance of one construction. -/
theorem evenLaw_p23_g21_d1 : EvenLawAllCuts 23 21 1 := by
  refine ⟨checkCancellingPrimRoot_sound 23 21 1 root_p23_g21_d1, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 23 21 1 0 44 evenLaw_p23_g21_d1_cuts_0_43 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 27, 1)`: the even-length law at the cuts
    `0 .. 55`. -/
private theorem evenLaw_p29_g27_d1_cuts_0_55 : evenLawCheckRange 29 27 1 0 56 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 27, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p29_g27_d1 : checkCancellingPrimRoot 29 27 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (29, 27, 1)`, `n = 56`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `56` cuts.  One finite instance of one construction. -/
theorem evenLaw_p29_g27_d1 : EvenLawAllCuts 29 27 1 := by
  refine ⟨checkCancellingPrimRoot_sound 29 27 1 root_p29_g27_d1, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 29 27 1 0 56 evenLaw_p29_g27_d1_cuts_0_55 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 11, 2)`: the even-length law at the cuts
    `0 .. 55`. -/
private theorem evenLaw_p29_g11_d2_cuts_0_55 : evenLawCheckRange 29 11 2 0 56 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 11, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p29_g11_d2 : checkCancellingPrimRoot 29 11 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (29, 11, 2)`, `n = 56`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `56` cuts.  One finite instance of one construction. -/
theorem evenLaw_p29_g11_d2 : EvenLawAllCuts 29 11 2 := by
  refine ⟨checkCancellingPrimRoot_sound 29 11 2 root_p29_g11_d2, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 29 11 2 0 56 evenLaw_p29_g11_d2_cuts_0_55 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 15, 3)`: the even-length law at the cuts
    `0 .. 55`. -/
private theorem evenLaw_p29_g15_d3_cuts_0_55 : evenLawCheckRange 29 15 3 0 56 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (29, 15, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p29_g15_d3 : checkCancellingPrimRoot 29 15 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (29, 15, 3)`, `n = 56`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `56` cuts.  One finite instance of one construction. -/
theorem evenLaw_p29_g15_d3 : EvenLawAllCuts 29 15 3 := by
  refine ⟨checkCancellingPrimRoot_sound 29 15 3 root_p29_g15_d3, fun q hq => ?_⟩
  exact evenLawCheckRange_sound 29 15 3 0 56 evenLaw_p29_g15_d3_cuts_0_55 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 35, 1)`: the even-length law at the cuts
    `0 .. 39`. -/
private theorem evenLaw_p37_g35_d1_cuts_0_39 : evenLawCheckRange 37 35 1 0 40 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 35, 1)`: the even-length law at the cuts
    `40 .. 71`. -/
private theorem evenLaw_p37_g35_d1_cuts_40_71 : evenLawCheckRange 37 35 1 40 32 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 35, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p37_g35_d1 : checkCancellingPrimRoot 37 35 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (37, 35, 1)`, `n = 72`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `72` cuts.  One finite instance of one construction. -/
theorem evenLaw_p37_g35_d1 : EvenLawAllCuts 37 35 1 := by
  refine ⟨checkCancellingPrimRoot_sound 37 35 1 root_p37_g35_d1, fun q hq => ?_⟩
  by_cases h0 : q < 40
  · exact evenLawCheckRange_sound 37 35 1 0 40 evenLaw_p37_g35_d1_cuts_0_39 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 37 35 1 40 32 evenLaw_p37_g35_d1_cuts_40_71 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 5, 2)`: the even-length law at the cuts
    `0 .. 39`. -/
private theorem evenLaw_p37_g5_d2_cuts_0_39 : evenLawCheckRange 37 5 2 0 40 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 5, 2)`: the even-length law at the cuts
    `40 .. 71`. -/
private theorem evenLaw_p37_g5_d2_cuts_40_71 : evenLawCheckRange 37 5 2 40 32 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (37, 5, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p37_g5_d2 : checkCancellingPrimRoot 37 5 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (37, 5, 2)`, `n = 72`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `72` cuts.  One finite instance of one construction. -/
theorem evenLaw_p37_g5_d2 : EvenLawAllCuts 37 5 2 := by
  refine ⟨checkCancellingPrimRoot_sound 37 5 2 root_p37_g5_d2, fun q hq => ?_⟩
  by_cases h0 : q < 40
  · exact evenLawCheckRange_sound 37 5 2 0 40 evenLaw_p37_g5_d2_cuts_0_39 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 37 5 2 40 32 evenLaw_p37_g5_d2_cuts_40_71 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 45, 1)`: the even-length law at the cuts
    `0 .. 23`. -/
private theorem evenLaw_p47_g45_d1_cuts_0_23 : evenLawCheckRange 47 45 1 0 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 45, 1)`: the even-length law at the cuts
    `24 .. 47`. -/
private theorem evenLaw_p47_g45_d1_cuts_24_47 : evenLawCheckRange 47 45 1 24 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 45, 1)`: the even-length law at the cuts
    `48 .. 71`. -/
private theorem evenLaw_p47_g45_d1_cuts_48_71 : evenLawCheckRange 47 45 1 48 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 45, 1)`: the even-length law at the cuts
    `72 .. 91`. -/
private theorem evenLaw_p47_g45_d1_cuts_72_91 : evenLawCheckRange 47 45 1 72 20 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 45, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p47_g45_d1 : checkCancellingPrimRoot 47 45 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (47, 45, 1)`, `n = 92`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `92` cuts.  One finite instance of one construction. -/
theorem evenLaw_p47_g45_d1 : EvenLawAllCuts 47 45 1 := by
  refine ⟨checkCancellingPrimRoot_sound 47 45 1 root_p47_g45_d1, fun q hq => ?_⟩
  by_cases h0 : q < 24
  · exact evenLawCheckRange_sound 47 45 1 0 24 evenLaw_p47_g45_d1_cuts_0_23 q (by omega) (by omega) hq
  by_cases h1 : q < 48
  · exact evenLawCheckRange_sound 47 45 1 24 24 evenLaw_p47_g45_d1_cuts_24_47 q (by omega) (by omega) hq
  by_cases h2 : q < 72
  · exact evenLawCheckRange_sound 47 45 1 48 24 evenLaw_p47_g45_d1_cuts_48_71 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 47 45 1 72 20 evenLaw_p47_g45_d1_cuts_72_91 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 10, 3)`: the even-length law at the cuts
    `0 .. 23`. -/
private theorem evenLaw_p47_g10_d3_cuts_0_23 : evenLawCheckRange 47 10 3 0 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 10, 3)`: the even-length law at the cuts
    `24 .. 47`. -/
private theorem evenLaw_p47_g10_d3_cuts_24_47 : evenLawCheckRange 47 10 3 24 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 10, 3)`: the even-length law at the cuts
    `48 .. 71`. -/
private theorem evenLaw_p47_g10_d3_cuts_48_71 : evenLawCheckRange 47 10 3 48 24 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 10, 3)`: the even-length law at the cuts
    `72 .. 91`. -/
private theorem evenLaw_p47_g10_d3_cuts_72_91 : evenLawCheckRange 47 10 3 72 20 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (47, 10, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p47_g10_d3 : checkCancellingPrimRoot 47 10 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (47, 10, 3)`, `n = 92`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `92` cuts.  One finite instance of one construction. -/
theorem evenLaw_p47_g10_d3 : EvenLawAllCuts 47 10 3 := by
  refine ⟨checkCancellingPrimRoot_sound 47 10 3 root_p47_g10_d3, fun q hq => ?_⟩
  by_cases h0 : q < 24
  · exact evenLawCheckRange_sound 47 10 3 0 24 evenLaw_p47_g10_d3_cuts_0_23 q (by omega) (by omega) hq
  by_cases h1 : q < 48
  · exact evenLawCheckRange_sound 47 10 3 24 24 evenLaw_p47_g10_d3_cuts_24_47 q (by omega) (by omega) hq
  by_cases h2 : q < 72
  · exact evenLawCheckRange_sound 47 10 3 48 24 evenLaw_p47_g10_d3_cuts_48_71 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 47 10 3 72 20 evenLaw_p47_g10_d3_cuts_72_91 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `0 .. 18`. -/
private theorem evenLaw_p53_g51_d1_cuts_0_18 : evenLawCheckRange 53 51 1 0 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `19 .. 37`. -/
private theorem evenLaw_p53_g51_d1_cuts_19_37 : evenLawCheckRange 53 51 1 19 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `38 .. 56`. -/
private theorem evenLaw_p53_g51_d1_cuts_38_56 : evenLawCheckRange 53 51 1 38 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `57 .. 75`. -/
private theorem evenLaw_p53_g51_d1_cuts_57_75 : evenLawCheckRange 53 51 1 57 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `76 .. 94`. -/
private theorem evenLaw_p53_g51_d1_cuts_76_94 : evenLawCheckRange 53 51 1 76 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: the even-length law at the cuts
    `95 .. 103`. -/
private theorem evenLaw_p53_g51_d1_cuts_95_103 : evenLawCheckRange 53 51 1 95 9 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 51, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p53_g51_d1 : checkCancellingPrimRoot 53 51 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (53, 51, 1)`, `n = 104`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `104` cuts.  One finite instance of one construction. -/
theorem evenLaw_p53_g51_d1 : EvenLawAllCuts 53 51 1 := by
  refine ⟨checkCancellingPrimRoot_sound 53 51 1 root_p53_g51_d1, fun q hq => ?_⟩
  by_cases h0 : q < 19
  · exact evenLawCheckRange_sound 53 51 1 0 19 evenLaw_p53_g51_d1_cuts_0_18 q (by omega) (by omega) hq
  by_cases h1 : q < 38
  · exact evenLawCheckRange_sound 53 51 1 19 19 evenLaw_p53_g51_d1_cuts_19_37 q (by omega) (by omega) hq
  by_cases h2 : q < 57
  · exact evenLawCheckRange_sound 53 51 1 38 19 evenLaw_p53_g51_d1_cuts_38_56 q (by omega) (by omega) hq
  by_cases h3 : q < 76
  · exact evenLawCheckRange_sound 53 51 1 57 19 evenLaw_p53_g51_d1_cuts_57_75 q (by omega) (by omega) hq
  by_cases h4 : q < 95
  · exact evenLawCheckRange_sound 53 51 1 76 19 evenLaw_p53_g51_d1_cuts_76_94 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 53 51 1 95 9 evenLaw_p53_g51_d1_cuts_95_103 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `0 .. 18`. -/
private theorem evenLaw_p53_g22_d2_cuts_0_18 : evenLawCheckRange 53 22 2 0 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `19 .. 37`. -/
private theorem evenLaw_p53_g22_d2_cuts_19_37 : evenLawCheckRange 53 22 2 19 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `38 .. 56`. -/
private theorem evenLaw_p53_g22_d2_cuts_38_56 : evenLawCheckRange 53 22 2 38 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `57 .. 75`. -/
private theorem evenLaw_p53_g22_d2_cuts_57_75 : evenLawCheckRange 53 22 2 57 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `76 .. 94`. -/
private theorem evenLaw_p53_g22_d2_cuts_76_94 : evenLawCheckRange 53 22 2 76 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: the even-length law at the cuts
    `95 .. 103`. -/
private theorem evenLaw_p53_g22_d2_cuts_95_103 : evenLawCheckRange 53 22 2 95 9 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 22, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p53_g22_d2 : checkCancellingPrimRoot 53 22 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (53, 22, 2)`, `n = 104`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `104` cuts.  One finite instance of one construction. -/
theorem evenLaw_p53_g22_d2 : EvenLawAllCuts 53 22 2 := by
  refine ⟨checkCancellingPrimRoot_sound 53 22 2 root_p53_g22_d2, fun q hq => ?_⟩
  by_cases h0 : q < 19
  · exact evenLawCheckRange_sound 53 22 2 0 19 evenLaw_p53_g22_d2_cuts_0_18 q (by omega) (by omega) hq
  by_cases h1 : q < 38
  · exact evenLawCheckRange_sound 53 22 2 19 19 evenLaw_p53_g22_d2_cuts_19_37 q (by omega) (by omega) hq
  by_cases h2 : q < 57
  · exact evenLawCheckRange_sound 53 22 2 38 19 evenLaw_p53_g22_d2_cuts_38_56 q (by omega) (by omega) hq
  by_cases h3 : q < 76
  · exact evenLawCheckRange_sound 53 22 2 57 19 evenLaw_p53_g22_d2_cuts_57_75 q (by omega) (by omega) hq
  by_cases h4 : q < 95
  · exact evenLawCheckRange_sound 53 22 2 76 19 evenLaw_p53_g22_d2_cuts_76_94 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 53 22 2 95 9 evenLaw_p53_g22_d2_cuts_95_103 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `0 .. 18`. -/
private theorem evenLaw_p53_g3_d3_cuts_0_18 : evenLawCheckRange 53 3 3 0 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `19 .. 37`. -/
private theorem evenLaw_p53_g3_d3_cuts_19_37 : evenLawCheckRange 53 3 3 19 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `38 .. 56`. -/
private theorem evenLaw_p53_g3_d3_cuts_38_56 : evenLawCheckRange 53 3 3 38 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `57 .. 75`. -/
private theorem evenLaw_p53_g3_d3_cuts_57_75 : evenLawCheckRange 53 3 3 57 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `76 .. 94`. -/
private theorem evenLaw_p53_g3_d3_cuts_76_94 : evenLawCheckRange 53 3 3 76 19 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: the even-length law at the cuts
    `95 .. 103`. -/
private theorem evenLaw_p53_g3_d3_cuts_95_103 : evenLawCheckRange 53 3 3 95 9 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (53, 3, 3)`: `g` is a cancelling primitive root. -/
private theorem root_p53_g3_d3 : checkCancellingPrimRoot 53 3 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (53, 3, 3)`, `n = 104`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `104` cuts.  One finite instance of one construction. -/
theorem evenLaw_p53_g3_d3 : EvenLawAllCuts 53 3 3 := by
  refine ⟨checkCancellingPrimRoot_sound 53 3 3 root_p53_g3_d3, fun q hq => ?_⟩
  by_cases h0 : q < 19
  · exact evenLawCheckRange_sound 53 3 3 0 19 evenLaw_p53_g3_d3_cuts_0_18 q (by omega) (by omega) hq
  by_cases h1 : q < 38
  · exact evenLawCheckRange_sound 53 3 3 19 19 evenLaw_p53_g3_d3_cuts_19_37 q (by omega) (by omega) hq
  by_cases h2 : q < 57
  · exact evenLawCheckRange_sound 53 3 3 38 19 evenLaw_p53_g3_d3_cuts_38_56 q (by omega) (by omega) hq
  by_cases h3 : q < 76
  · exact evenLawCheckRange_sound 53 3 3 57 19 evenLaw_p53_g3_d3_cuts_57_75 q (by omega) (by omega) hq
  by_cases h4 : q < 95
  · exact evenLawCheckRange_sound 53 3 3 76 19 evenLaw_p53_g3_d3_cuts_76_94 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 53 3 3 95 9 evenLaw_p53_g3_d3_cuts_95_103 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `0 .. 13`. -/
private theorem evenLaw_p61_g59_d1_cuts_0_13 : evenLawCheckRange 61 59 1 0 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `14 .. 27`. -/
private theorem evenLaw_p61_g59_d1_cuts_14_27 : evenLawCheckRange 61 59 1 14 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `28 .. 41`. -/
private theorem evenLaw_p61_g59_d1_cuts_28_41 : evenLawCheckRange 61 59 1 28 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `42 .. 55`. -/
private theorem evenLaw_p61_g59_d1_cuts_42_55 : evenLawCheckRange 61 59 1 42 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `56 .. 69`. -/
private theorem evenLaw_p61_g59_d1_cuts_56_69 : evenLawCheckRange 61 59 1 56 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `70 .. 83`. -/
private theorem evenLaw_p61_g59_d1_cuts_70_83 : evenLawCheckRange 61 59 1 70 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `84 .. 97`. -/
private theorem evenLaw_p61_g59_d1_cuts_84_97 : evenLawCheckRange 61 59 1 84 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `98 .. 111`. -/
private theorem evenLaw_p61_g59_d1_cuts_98_111 : evenLawCheckRange 61 59 1 98 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: the even-length law at the cuts
    `112 .. 119`. -/
private theorem evenLaw_p61_g59_d1_cuts_112_119 : evenLawCheckRange 61 59 1 112 8 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 59, 1)`: `g` is a cancelling primitive root. -/
private theorem root_p61_g59_d1 : checkCancellingPrimRoot 61 59 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (61, 59, 1)`, `n = 120`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `120` cuts.  One finite instance of one construction. -/
theorem evenLaw_p61_g59_d1 : EvenLawAllCuts 61 59 1 := by
  refine ⟨checkCancellingPrimRoot_sound 61 59 1 root_p61_g59_d1, fun q hq => ?_⟩
  by_cases h0 : q < 14
  · exact evenLawCheckRange_sound 61 59 1 0 14 evenLaw_p61_g59_d1_cuts_0_13 q (by omega) (by omega) hq
  by_cases h1 : q < 28
  · exact evenLawCheckRange_sound 61 59 1 14 14 evenLaw_p61_g59_d1_cuts_14_27 q (by omega) (by omega) hq
  by_cases h2 : q < 42
  · exact evenLawCheckRange_sound 61 59 1 28 14 evenLaw_p61_g59_d1_cuts_28_41 q (by omega) (by omega) hq
  by_cases h3 : q < 56
  · exact evenLawCheckRange_sound 61 59 1 42 14 evenLaw_p61_g59_d1_cuts_42_55 q (by omega) (by omega) hq
  by_cases h4 : q < 70
  · exact evenLawCheckRange_sound 61 59 1 56 14 evenLaw_p61_g59_d1_cuts_56_69 q (by omega) (by omega) hq
  by_cases h5 : q < 84
  · exact evenLawCheckRange_sound 61 59 1 70 14 evenLaw_p61_g59_d1_cuts_70_83 q (by omega) (by omega) hq
  by_cases h6 : q < 98
  · exact evenLawCheckRange_sound 61 59 1 84 14 evenLaw_p61_g59_d1_cuts_84_97 q (by omega) (by omega) hq
  by_cases h7 : q < 112
  · exact evenLawCheckRange_sound 61 59 1 98 14 evenLaw_p61_g59_d1_cuts_98_111 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 61 59 1 112 8 evenLaw_p61_g59_d1_cuts_112_119 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `0 .. 13`. -/
private theorem evenLaw_p61_g10_d2_cuts_0_13 : evenLawCheckRange 61 10 2 0 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `14 .. 27`. -/
private theorem evenLaw_p61_g10_d2_cuts_14_27 : evenLawCheckRange 61 10 2 14 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `28 .. 41`. -/
private theorem evenLaw_p61_g10_d2_cuts_28_41 : evenLawCheckRange 61 10 2 28 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `42 .. 55`. -/
private theorem evenLaw_p61_g10_d2_cuts_42_55 : evenLawCheckRange 61 10 2 42 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `56 .. 69`. -/
private theorem evenLaw_p61_g10_d2_cuts_56_69 : evenLawCheckRange 61 10 2 56 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `70 .. 83`. -/
private theorem evenLaw_p61_g10_d2_cuts_70_83 : evenLawCheckRange 61 10 2 70 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `84 .. 97`. -/
private theorem evenLaw_p61_g10_d2_cuts_84_97 : evenLawCheckRange 61 10 2 84 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `98 .. 111`. -/
private theorem evenLaw_p61_g10_d2_cuts_98_111 : evenLawCheckRange 61 10 2 98 14 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: the even-length law at the cuts
    `112 .. 119`. -/
private theorem evenLaw_p61_g10_d2_cuts_112_119 : evenLawCheckRange 61 10 2 112 8 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (61, 10, 2)`: `g` is a cancelling primitive root. -/
private theorem root_p61_g10_d2 : checkCancellingPrimRoot 61 10 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (instance, kernel `decide`). `(p, g, d) = (61, 10, 2)`, `n = 120`: `g` is a cancelling
    primitive root, and statement (iii) holds at each of the `120` cuts.  One finite instance of one construction. -/
theorem evenLaw_p61_g10_d2 : EvenLawAllCuts 61 10 2 := by
  refine ⟨checkCancellingPrimRoot_sound 61 10 2 root_p61_g10_d2, fun q hq => ?_⟩
  by_cases h0 : q < 14
  · exact evenLawCheckRange_sound 61 10 2 0 14 evenLaw_p61_g10_d2_cuts_0_13 q (by omega) (by omega) hq
  by_cases h1 : q < 28
  · exact evenLawCheckRange_sound 61 10 2 14 14 evenLaw_p61_g10_d2_cuts_14_27 q (by omega) (by omega) hq
  by_cases h2 : q < 42
  · exact evenLawCheckRange_sound 61 10 2 28 14 evenLaw_p61_g10_d2_cuts_28_41 q (by omega) (by omega) hq
  by_cases h3 : q < 56
  · exact evenLawCheckRange_sound 61 10 2 42 14 evenLaw_p61_g10_d2_cuts_42_55 q (by omega) (by omega) hq
  by_cases h4 : q < 70
  · exact evenLawCheckRange_sound 61 10 2 56 14 evenLaw_p61_g10_d2_cuts_56_69 q (by omega) (by omega) hq
  by_cases h5 : q < 84
  · exact evenLawCheckRange_sound 61 10 2 70 14 evenLaw_p61_g10_d2_cuts_70_83 q (by omega) (by omega) hq
  by_cases h6 : q < 98
  · exact evenLawCheckRange_sound 61 10 2 84 14 evenLaw_p61_g10_d2_cuts_84_97 q (by omega) (by omega) hq
  by_cases h7 : q < 112
  · exact evenLawCheckRange_sound 61 10 2 98 14 evenLaw_p61_g10_d2_cuts_98_111 q (by omega) (by omega) hq
  exact evenLawCheckRange_sound 61 10 2 112 8 evenLaw_p61_g10_d2_cuts_112_119 q (by omega) (by omega) hq

/-- `AFFINE-DESIGN` — **R3: statement (iii) at every cut, kernel-checked.** For each of the 23 cancelling
    primitive roots `(p, g, d)` with `p ≤ 61` and delay `d ≤ 3` (`g^(d+1) + g^d ≡ 2 (mod p)`, `g` primitive), and
    each of the `2(p-1)` cuts `q` (even and odd; 1320 cuts in all): the number of distinct (length, sum) among
    the even-length runs of the cut, counted directly from the arrangement, plus
    `N_E = Σ_i [C(a_i, 2) + C(b_i, 2)]` (`a_i` the number of `u ∈ [s, s + h]` with `c(u) = i`; `b_i` the number
    of `u ∈ [s + h, s + 2h - 1]` for the even cut `2s`, of `u ∈ [s + h + 1, s + 2h]` for the odd cut `2s + 1`),
    is the number `(p-1)²` of even-length runs.
    Finite instances of one construction: no statement about any other `p`, about a limit, about the best
    count over all permutations, or about the constant `c` of problem 34. -/
theorem cyclicChain_evenLaw_instances :
    EvenLawAllCuts 5 3 1 ∧ EvenLawAllCuts 5 2 2 ∧ EvenLawAllCuts 7 5 1 ∧ EvenLawAllCuts 11 2 3 ∧
    EvenLawAllCuts 13 11 1 ∧ EvenLawAllCuts 13 7 2 ∧ EvenLawAllCuts 17 3 2 ∧ EvenLawAllCuts 17 12 2 ∧
    EvenLawAllCuts 17 5 3 ∧ EvenLawAllCuts 19 15 3 ∧ EvenLawAllCuts 23 21 1 ∧ EvenLawAllCuts 29 27 1 ∧
    EvenLawAllCuts 29 11 2 ∧ EvenLawAllCuts 29 15 3 ∧ EvenLawAllCuts 37 35 1 ∧ EvenLawAllCuts 37 5 2 ∧
    EvenLawAllCuts 47 45 1 ∧ EvenLawAllCuts 47 10 3 ∧ EvenLawAllCuts 53 51 1 ∧ EvenLawAllCuts 53 22 2 ∧
    EvenLawAllCuts 53 3 3 ∧ EvenLawAllCuts 61 59 1 ∧ EvenLawAllCuts 61 10 2 :=
  ⟨evenLaw_p5_g3_d1, evenLaw_p5_g2_d2, evenLaw_p7_g5_d1, evenLaw_p11_g2_d3, evenLaw_p13_g11_d1,
    evenLaw_p13_g7_d2, evenLaw_p17_g3_d2, evenLaw_p17_g12_d2, evenLaw_p17_g5_d3, evenLaw_p19_g15_d3,
    evenLaw_p23_g21_d1, evenLaw_p29_g27_d1, evenLaw_p29_g11_d2, evenLaw_p29_g15_d3, evenLaw_p37_g35_d1,
    evenLaw_p37_g5_d2, evenLaw_p47_g45_d1, evenLaw_p47_g10_d3, evenLaw_p53_g51_d1, evenLaw_p53_g22_d2,
    evenLaw_p53_g3_d3, evenLaw_p61_g59_d1, evenLaw_p61_g10_d2⟩

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 3, 1)`: the pair form at every cut. -/
private theorem evenPairs_p5_g3_d1 : evenPairsCheckAll 5 3 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (5, 2, 2)`: the pair form at every cut. -/
private theorem evenPairs_p5_g2_d2 : evenPairsCheckAll 5 2 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (7, 5, 1)`: the pair form at every cut. -/
private theorem evenPairs_p7_g5_d1 : evenPairsCheckAll 7 5 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (11, 2, 3)`: the pair form at every cut. -/
private theorem evenPairs_p11_g2_d3 : evenPairsCheckAll 11 2 3 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 11, 1)`: the pair form at every cut. -/
private theorem evenPairs_p13_g11_d1 : evenPairsCheckAll 13 11 1 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` (kernel check). `(p, g, d) = (13, 7, 2)`: the pair form at every cut. -/
private theorem evenPairs_p13_g7_d2 : evenPairsCheckAll 13 7 2 = true := by
  decide +kernel

/-- `AFFINE-DESIGN` — **R3, pair form, kernel-checked.** For the six cancelling primitive roots with
    `p ≤ 13` and every cut: the number of pairs of even-length runs of one length with equal sums, counted
    directly from the arrangement, is `N_E`.  (With `cyclicChain_evenLaw_instances` this says that no sum of an
    even length is taken three times at these cuts.)  Finite instances of one construction. -/
theorem cyclicChain_evenPairs_instances :
    EvenPairsAllCuts 5 3 1 ∧
    EvenPairsAllCuts 5 2 2 ∧
    EvenPairsAllCuts 7 5 1 ∧
    EvenPairsAllCuts 11 2 3 ∧
    EvenPairsAllCuts 13 11 1 ∧
    EvenPairsAllCuts 13 7 2 :=
  ⟨evenPairsCheckAll_sound 5 3 1 evenPairs_p5_g3_d1,
    evenPairsCheckAll_sound 5 2 2 evenPairs_p5_g2_d2,
    evenPairsCheckAll_sound 7 5 1 evenPairs_p7_g5_d1,
    evenPairsCheckAll_sound 11 2 3 evenPairs_p11_g2_d3,
    evenPairsCheckAll_sound 13 11 1 evenPairs_p13_g11_d1,
    evenPairsCheckAll_sound 13 7 2 evenPairs_p13_g7_d2⟩

/-! ## The number of even-length runs of a cut -/

/-- `AFFINE-DESIGN` (tool). `sumEvenLens` depends only on the values at `L0 + 2, …, L0 + 2r`. -/
theorem sumEvenLens_congr (F G : Nat → Nat) : ∀ (r L0 : Nat),
    (∀ L, L0 < L → L ≤ L0 + 2 * r → F L = G L) → sumEvenLens F L0 r = sumEvenLens G L0 r
  | 0, _, _ => rfl
  | r + 1, L0, h => by
    simp only [sumEvenLens]
    rw [h (L0 + 2) (by omega) (by omega),
      sumEvenLens_congr F G r (L0 + 2) (fun L h1 h2 => h L (by omega) (by omega))]

/-- `AFFINE-DESIGN` (tool). `(N - 1) + (N - 3) + … + 1 = r²` for `N = 2r`, in the form used below. -/
theorem sumEvenLens_odd (N : Nat) : ∀ (r L0 : Nat), L0 + 2 * r = N →
    sumEvenLens (fun L => N + 1 - L) L0 r = r * r
  | 0, _, _ => rfl
  | r + 1, L0, h => by
    simp only [sumEvenLens]
    rw [sumEvenLens_odd N r (L0 + 2) (by omega)]
    have e1 : N + 1 - (L0 + 2) = 2 * r + 1 := by omega
    have e2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by grind
    rw [e1, e2]
    omega

/-- `AFFINE-DESIGN`. The cut list has `2(p-1)` entries. -/
theorem cutList_length (p g d q : Nat) : (cutList p g d q).length = 2 * (p - 1) := by
  unfold cutList
  rw [List.length_map, List.length_range]

/-- `AFFINE-DESIGN`. **The number of even-length runs of a cut is `(p-1)²`:** the lengths of the lists
    `runSums L (cutList p g d q)` over the even lengths `L = 2, 4, …, 2(p-1)` (the same lengths as in
    `evenDistinct`) add up to `(p-1)²`. -/
theorem evenRunCount_cutList (p g d q : Nat) :
    sumEvenLens (fun L => (runSums L (cutList p g d q)).length) 0 ((cutList p g d q).length / 2) =
      (p - 1) * (p - 1) := by
  have hl : (cutList p g d q).length / 2 = p - 1 := by
    rw [cutList_length]
    omega
  rw [hl, sumEvenLens_congr _ (fun L => 2 * (p - 1) + 1 - L) (p - 1) 0 (fun L h1 _ => by
    rw [runSums_cutList p g d q L (by omega), List.length_map, List.length_range])]
  exact sumEvenLens_odd (2 * (p - 1)) (p - 1) 0 (by omega)

end E34CyclicRigid

#print axioms E34CyclicRigid.win_half
#print axioms E34CyclicRigid.win_bounds
#print axioms E34CyclicRigid.stair_dvd
#print axioms E34CyclicRigid.stairZ_spec
#print axioms E34CyclicRigid.stair_wide
#print axioms E34CyclicRigid.stair_complement
#print axioms E34CyclicRigid.stair_bounds
#print axioms E34CyclicRigid.strand_shift
#print axioms E34CyclicRigid.cutPerm_eq_neck
#print axioms E34CyclicRigid.cut_run_eq_arc
#print axioms E34CyclicRigid.neck_even
#print axioms E34CyclicRigid.neck_odd
#print axioms E34CyclicRigid.neck_prefix_even
#print axioms E34CyclicRigid.neck_arc_EE
#print axioms E34CyclicRigid.neck_arc_OO
#print axioms E34CyclicRigid.welchPow_half
#print axioms E34CyclicRigid.cancelling_of_root
#print axioms E34CyclicRigid.stairLevel_spec
#print axioms E34CyclicRigid.stairLevel_bounds
#print axioms E34CyclicRigid.stairLevel_wide
#print axioms E34CyclicRigid.stairLevel_half
#print axioms E34CyclicRigid.stairLevel_period
#print axioms E34CyclicRigid.cyclicChain_strand_shift
#print axioms E34CyclicRigid.cyclicChain_rigid_pair_iff
#print axioms E34CyclicRigid.strand_diff_dvd
#print axioms E34CyclicRigid.cyclicChain_EE_inj
#print axioms E34CyclicRigid.cyclicChain_OO_inj
#print axioms E34CyclicRigid.cyclicChain_EO_partner
#print axioms E34CyclicRigid.rigidCountCut_period
#print axioms E34CyclicRigid.closedForm_general
#print axioms E34CyclicRigid.slideSums_eq_runSums
#print axioms E34CyclicRigid.maskScan_spec
#print axioms E34CyclicRigid.runSums_cutList
#print axioms E34CyclicRigid.evenGo_eq_evenDistinct
#print axioms E34CyclicRigid.evenSlide_eq_evenRepeats
#print axioms E34CyclicRigid.evenLawCheckRange_sound
#print axioms E34CyclicRigid.evenPairsCheckAll_sound
#print axioms E34CyclicRigid.checkCancellingPrimRoot_sound
#print axioms E34CyclicRigid.cyclicChain_evenLaw_instances
#print axioms E34CyclicRigid.cyclicChain_evenPairs_instances
#print axioms E34CyclicRigid.evenRunCount_cutList

import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews
import BundleA
import DelayWelchAffineChains

/-!
# The cyclic delay chain: the necklace, all of its cuts, and the freeze at `A ≥ 2d + 2`

Core Lean 4 only (`v4.37.0`): no Mathlib, no `sorry`, no `native_decide`, no axiom of its own.
The definitions `IsPerm`, `rangeSum` (`OEUpper.lean`), `affineDistinctCount`, `sameLenCount`
(`TwoAxisAndAffineViews.lean`), `PrefixSpread`, `prefixSpread_affine_eq_sameLen` (`OpenChainAllViews.lean`),
`delayChainPerm`, `welchOrbitIdx`, `trieAffineDistinctCountOpt_sound` (`DelayWelchAffineChains.lean`) are reused
unchanged, so every statement is about the same counts as the rest of the repository.

Scope: `AFFINE-DESIGN` (`SCOPES.md` §1).  Every statement in this file is about ONE named construction, the cyclic
delay chain (ledger row `FAM-190`) and the linear arrangements obtained by cutting it, at every half-length `m`,
every delay `d < m` and every permutation `idx` of `1 .. m` (the witnesses of the last section: three named primes).
Nothing here is a statement about the best count of a reading over all permutations, about a limit, or about the
constant `c` of Erdős problem 34.

Setting.  `idx` is a permutation of `1 .. m` on positions `0 .. m - 1` (`IsPerm m idx`), `d < m` is the delay.
Highs `X_t = m + idx t` (values `m + 1 .. 2m`), lows `Y_t = m + 1 - idx t` (values `1 .. m`), `X_t + Y_t = 2m + 1`.

* The NECKLACE `cyclicDelayChainPerm m idx d` is the cyclic arrangement
  `X_0, Y_{-d}, X_1, Y_{1-d}, …, X_{m-1}, Y_{m-1-d}` (indices mod `m`): position `2t` holds `X_t`, position
  `2t + 1` holds `Y_{t-d}`.  Read from position `0` it is "the cyclic delay chain".
* THE CUT AT `s` is `cutPerm (2m) s π`: the necklace read from position `s`.
* `cyclicWindow m idx d t` is `W(t)`: the sum of `idx` over the `d` cyclic indices `t - d, …, t - 1`.

What is proved (the names are the theorems below):
* G1 `cyclicDelayChainPerm_isPerm`: the necklace read from `0` is a permutation of `1 .. 2m`.
* G2 `cyclicDelayChain_prefix_even`, `cyclicDelayChain_prefix_odd`, `cyclicDelayChain_prefix_full`:
  `P(2t) + W(0) = t(2m + 1) + W(t)` for `t ≤ m`, `P(2t + 1) = P(2t) + m + idx t` for `t < m`, `P(2m) = m(2m + 1)`.
* G3 `cyclicDelayChain_spread_bound`, `cyclicSpread_width`: `2 P(k) - k(2m + 1)` stays in
  `[d(d+1) - 2W(0), 2(d+1)m - d(d+1) - 1 - 2W(0)]`, an interval of width `2(d+1)m - 2d(d+1) - 1`.
* G4 `cyclicDelayChain_affine_eq_sameLen` (and `cyclicDelayChain_colour_eq_sameLen`): in every reading
  `A·v + B` with `gcd(A, B) = 1` and `A ≥ 2d + 2` only runs of the same length share a value.
* G5 `cutPerm_isPerm`, `cutPerm_prefixSpread`, `cyclicDelayChain_cut_isPerm`, `cyclicDelayChain_cut_spread_bound`,
  `cyclicDelayChain_cut_affine_eq_sameLen`: every cut is a permutation with a prefix spread of the same width,
  hence the same freeze.
* G6 `cyclicDelayChain_shared_block`: positions `2d + 1 .. 2m - 1` of the necklace read from `0` are positions
  `d + 1 .. 2m - d - 1` of the open delay chain `delayChainPerm m idx d`.
* G7 `cyclicDelayWelch_3v1_witnesses`: kernel-checked counts in the reading `3v + 1` at the cancelling roots
  `(p, g) = (13, 7), (17, 3), (29, 11)` of delay `2`, beside the open delay chain.
* Beyond the seven targets: `cyclicDelayChain_cut_idx` (reading `idx` from its last entry reads the necklace from
  position `2m - 2`), and for the Welch orbit `welchPowIdx_isPerm`, `cyclicDelayWelchPerm_isPerm`,
  `cyclicDelayWelch_pow_eq_cut`, `cyclicDelayWelch_pow_count_eq_cut`: the necklace on `w(t) = g^t mod p` (the orbit
  from `g^0`, the convention of `synthesis/necklace_cuts.cpp`) read from `0` is the necklace on `welchOrbitIdx`
  (the orbit from `g^1`) read from `2(p-1) - 2`, with the same count in every reading.

Two conventions, kept apart in every statement.  `welchOrbitIdx p g t = g^(t+1) mod p` is the orbit of the rest of
the repository (`delayWelchPerm`); `welchPowIdx p g t = g^t mod p` is the orbit of the research tools.  The two
necklaces are the same cyclic arrangement (position `k` of the first is position `k + 2` of the second), but the
two OPEN delay chains are different arrangements with different counts (`266` and `264` at `p = 13`).
-/

set_option autoImplicit false

namespace E34CyclicChain

open E34OE
open E34TwoAxis
open E34OpenChain
open E34BundleA
open E34DelayWelch

/-! ## Section 0: Definitions -/

/-- **The cyclic delay chain (the necklace read from position `0`).**
    Position `2t` holds the high `X_t = m + idx t`, position `2t + 1` holds the low
    `Y_{t-d} = m + 1 - idx ((t + m - d) % m)` (`t < m`); the value is `0` from position `2m` on. -/
def cyclicDelayChainPerm (m : Nat) (idx : Nat → Nat) (d : Nat) (k : Nat) : Nat :=
  if k < 2 * m then
    if k % 2 = 0 then m + idx (k / 2)
    else m + 1 - idx ((k / 2 + m - d) % m)
  else 0

/-- **The cut at `s` of a cyclic arrangement `π` of length `n`:** `π s, π (s+1), …, π (s+n-1)`, indices mod `n`. -/
def cutPerm (n s : Nat) (π : Nat → Nat) (k : Nat) : Nat :=
  if k < n then π ((s + k) % n) else 0

/-- The cyclic extension of `idx`: `cycIdx m idx j = idx (j mod m)`. -/
def cycIdx (m : Nat) (idx : Nat → Nat) (j : Nat) : Nat := idx (j % m)

/-- `W(t)`: the sum of `idx` over the `d` cyclic indices `t - d, …, t - 1` (written from `t + m - d`, which is an
    exact subtraction when `d ≤ m`). -/
def cyclicWindow (m : Nat) (idx : Nat → Nat) (d t : Nat) : Nat :=
  rangeSum (cycIdx m idx) (t + m - d) d

/-- Lower end of the centred prefix sums `2 P(k) - k (2m + 1)` of the cyclic delay chain: `d(d+1) - 2 W(0)`. -/
def cyclicSpreadMin (m : Nat) (idx : Nat → Nat) (d : Nat) : Int :=
  ((d * (d + 1) : Nat) : Int) - 2 * ((cyclicWindow m idx d 0 : Nat) : Int)

/-- Upper end of the centred prefix sums of the cyclic delay chain: `2(d+1)m - d(d+1) - 1 - 2 W(0)`. -/
def cyclicSpreadMax (m : Nat) (idx : Nat → Nat) (d : Nat) : Int :=
  ((2 * (d + 1) * m : Nat) : Int) - ((d * (d + 1) : Nat) : Int) - 1 -
    2 * ((cyclicWindow m idx d 0 : Nat) : Int)

/-- The centred prefix sum of the cyclic delay chain at the cut point: `2 P(s) - s (2m + 1)`. -/
def cyclicCutOffset (m : Nat) (idx : Nat → Nat) (d s : Nat) : Int :=
  2 * ((rangeSum (cyclicDelayChainPerm m idx d) 0 s : Nat) : Int) - (s : Int) * ((2 * m + 1 : Nat) : Int)

/-! ## Section 1: Small arithmetic and `rangeSum` tools -/

/-- `AFFINE-DESIGN` (tool: arithmetic used only for this construction). `i ↦ (a + i) mod m` is injective
    on `0 .. m - 1`. -/
private theorem add_mod_inj (m a i j : Nat) (hi : i < m) (hj : j < m)
    (h : (a + i) % m = (a + j) % m) : i = j := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · have h0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have e : a + j - (a + i) = j - i := by omega
    rw [e, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · have h0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have e : a + i - (a + j) = i - j := by omega
    rw [e, Nat.mod_eq_of_lt (by omega)] at h0
    omega

/-- `AFFINE-DESIGN` (tool). Two windows with equal entries have equal sums. -/
private theorem rangeSum_congr_shift (f g : Nat → Nat) (u v : Nat) :
    ∀ len, (∀ i < len, f (u + i) = g (v + i)) → rangeSum f u len = rangeSum g v len
  | 0, _ => rfl
  | len + 1, h => by
    simp only [rangeSum]
    rw [rangeSum_congr_shift f g u v len (fun i hi => h i (by omega)), h len (by omega)]

/-- `AFFINE-DESIGN` (tool). Moving a window of length `d` one step: `S(a+1) + f a = S(a) + f (a + d)`. -/
private theorem rangeSum_shift_one (f : Nat → Nat) (a d : Nat) :
    rangeSum f (a + 1) d + f a = rangeSum f a d + f (a + d) := by
  have h := rangeSum_add f a 1 d
  have h1 : rangeSum f a 1 = f a := by simp [rangeSum]
  have h2 : rangeSum f a (d + 1) = rangeSum f a d + f (a + d) := rfl
  rw [Nat.add_comm 1 d, h2, h1] at h
  omega

/-- `AFFINE-DESIGN` (tool). A window of `w ≤ m` consecutive cyclic indices of a permutation `idx` of `1 .. m`
    holds `w` distinct values of `1 .. m`, so its sum `S` has `w(w+1) ≤ 2S` and `2S + w² ≤ 2wm + w`. -/
theorem cycWindow_sum_bounds (m : Nat) (idx : Nat → Nat) (hp : IsPerm m idx) (a w : Nat) (hw : w ≤ m) :
    w * (w + 1) ≤ 2 * rangeSum (cycIdx m idx) a w ∧
    2 * rangeSum (cycIdx m idx) a w + w * w ≤ 2 * w * m + w := by
  by_cases hm0 : m = 0
  · have hw0 : w = 0 := by omega
    subst hw0
    simp [rangeSum]
  have hm : 0 < m := by omega
  let comp : Nat → Nat := fun j => m + 1 - cycIdx m idx j
  have hfb : ∀ j, 1 ≤ cycIdx m idx j ∧ cycIdx m idx j ≤ m := fun j => hp.1 (j % m) (Nat.mod_lt _ hm)
  have hinj : ∀ i j, i < w → j < w → cycIdx m idx (a + i) = cycIdx m idx (a + j) → i = j := by
    intro i j hi hj h
    have hmod := hp.2.1 _ _ (Nat.mod_lt (a + i) hm) (Nat.mod_lt (a + j) hm) h
    exact add_mod_inj m a i j (by omega) (by omega) hmod
  have hnd : (rangeList (cycIdx m idx) a w).Nodup :=
    nodup_range_map (fun i => cycIdx m idx (a + i)) w hinj
  have hndc : (rangeList comp a w).Nodup :=
    nodup_range_map (fun i => comp (a + i)) w (by
      intro i j hi hj h
      have h1 := hfb (a + i)
      have h2 := hfb (a + j)
      have hc1 : comp (a + i) = m + 1 - cycIdx m idx (a + i) := rfl
      have hc2 : comp (a + j) = m + 1 - cycIdx m idx (a + j) := rfl
      exact hinj i j hi hj (by omega))
  have hpos : ∀ x ∈ rangeList (cycIdx m idx) a w, 1 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := (mem_rangeList (cycIdx m idx) a w x).mp hx
    exact (hfb _).1
  have hposc : ∀ x ∈ rangeList comp a w, 1 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := (mem_rangeList comp a w x).mp hx
    have h1 := hfb (a + i)
    have hc1 : comp (a + i) = m + 1 - cycIdx m idx (a + i) := rfl
    omega
  have h1 := sum_distinct_pos_ge (rangeList (cycIdx m idx) a w) hnd hpos
  have h2 := sum_distinct_pos_ge (rangeList comp a w) hndc hposc
  rw [rangeList_length, listSum_rangeList] at h1 h2
  have hcomp_sum : ∀ k, rangeSum comp a k + rangeSum (cycIdx m idx) a k = k * (m + 1) := by
    intro k
    induction k with
    | zero => simp [rangeSum]
    | succ k ih =>
      simp only [rangeSum]
      have hb := hfb (a + k)
      have hc : comp (a + k) = m + 1 - cycIdx m idx (a + k) := rfl
      have hm1 : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := Nat.succ_mul k (m + 1)
      omega
  have hcs := hcomp_sum w
  have e1 : w * (w + 1) = w * w + w := by rw [Nat.mul_add, Nat.mul_one]
  have e2 : 2 * (w * (m + 1)) = 2 * w * m + 2 * w := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
  exact ⟨h1, by omega⟩

/-! ## Section 2: G1 — the necklace read from `0` is a permutation -/

/-- `AFFINE-DESIGN`. Position `2t` (`t < m`) of the cyclic delay chain holds the high `X_t = m + idx t`. -/
theorem cyclicDelayChainPerm_even (m d : Nat) (idx : Nat → Nat) (t : Nat) (ht : t < m) :
    cyclicDelayChainPerm m idx d (2 * t) = m + idx t := by
  unfold cyclicDelayChainPerm
  have c1 : 2 * t < 2 * m := by omega
  have c2 : 2 * t % 2 = 0 := by omega
  have c3 : 2 * t / 2 = t := by omega
  simp only [c1, c2, c3, ↓reduceIte]

/-- `AFFINE-DESIGN`. Position `2t + 1` (`t < m`) of the cyclic delay chain holds the low
    `Y_{t-d} = m + 1 - idx ((t + m - d) mod m)`. -/
theorem cyclicDelayChainPerm_odd (m d : Nat) (idx : Nat → Nat) (t : Nat) (ht : t < m) :
    cyclicDelayChainPerm m idx d (2 * t + 1) = m + 1 - idx ((t + m - d) % m) := by
  unfold cyclicDelayChainPerm
  have c1 : 2 * t + 1 < 2 * m := by omega
  have c2 : ¬ ((2 * t + 1) % 2 = 0) := by omega
  have c3 : (2 * t + 1) / 2 = t := by omega
  simp only [c1, c2, c3, ↓reduceIte]

/-- `AFFINE-DESIGN` — **G1.** For every `m`, every delay `d < m` and every permutation `idx` of `1 .. m`, the
    cyclic delay chain `cyclicDelayChainPerm m idx d` is a permutation of `1 .. 2m` on positions `0 .. 2m - 1`.
    (A statement about this one construction; it says nothing about the best count over all permutations or
    about the constant `c` of problem 34.) -/
theorem cyclicDelayChainPerm_isPerm (m d : Nat) (hd : d < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    IsPerm (2 * m) (cyclicDelayChainPerm m idx d) := by
  have hm : 0 < m := by omega
  have hdecode : ∀ k < 2 * m,
      (k % 2 = 0 ∧ cyclicDelayChainPerm m idx d k = m + idx (k / 2)) ∨
      (k % 2 = 1 ∧ cyclicDelayChainPerm m idx d k = m + 1 - idx ((k / 2 + m - d) % m)) := by
    intro k hk
    by_cases hev : k % 2 = 0
    · left
      refine ⟨hev, ?_⟩
      unfold cyclicDelayChainPerm
      simp only [hk, hev, ↓reduceIte]
    · right
      refine ⟨by omega, ?_⟩
      unfold cyclicDelayChainPerm
      simp only [hk, hev, ↓reduceIte]
  have hlow : ∀ t, (t + m - d) % m < m := fun t => Nat.mod_lt _ hm
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases hdecode k hk with ⟨_, hval⟩ | ⟨_, hval⟩
    · have hb := hp.1 (k / 2) (by omega)
      omega
    · have hb := hp.1 _ (hlow (k / 2))
      omega
  · intro i j hi hj heq
    rcases hdecode i hi with ⟨hi2, hival⟩ | ⟨hi2, hival⟩ <;>
    rcases hdecode j hj with ⟨hj2, hjval⟩ | ⟨hj2, hjval⟩
    · rw [hival, hjval] at heq
      have hij := hp.2.1 (i / 2) (j / 2) (by omega) (by omega) (by omega)
      omega
    · rw [hival, hjval] at heq
      have hbu := hp.1 (i / 2) (by omega)
      have hbv := hp.1 _ (hlow (j / 2))
      omega
    · rw [hival, hjval] at heq
      have hbu := hp.1 _ (hlow (i / 2))
      have hbv := hp.1 (j / 2) (by omega)
      omega
    · rw [hival, hjval] at heq
      have hbu := hp.1 _ (hlow (i / 2))
      have hbv := hp.1 _ (hlow (j / 2))
      have hidx := hp.2.1 _ _ (hlow (i / 2)) (hlow (j / 2)) (by omega)
      have e1 : i / 2 + m - d = (m - d) + i / 2 := by omega
      have e2 : j / 2 + m - d = (m - d) + j / 2 := by omega
      rw [e1, e2] at hidx
      have hij := add_mod_inj m (m - d) (i / 2) (j / 2) (by omega) (by omega) hidx
      omega
  · intro y hy1 hy2
    by_cases hyle : y ≤ m
    · obtain ⟨j, hj, hidx⟩ := hp.2.2 (m + 1 - y) (by omega) (by omega)
      by_cases hjd : j + d < m
      · refine ⟨2 * (j + d) + 1, by omega, ?_⟩
        rw [cyclicDelayChainPerm_odd m d idx (j + d) hjd]
        have e : j + d + m - d = j + m := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hj, hidx]
        omega
      · refine ⟨2 * (j + d - m) + 1, by omega, ?_⟩
        rw [cyclicDelayChainPerm_odd m d idx (j + d - m) (by omega)]
        have e : j + d - m + m - d = j := by omega
        rw [e, Nat.mod_eq_of_lt hj, hidx]
        omega
    · obtain ⟨j, hj, hidx⟩ := hp.2.2 (y - m) (by omega) (by omega)
      refine ⟨2 * j, by omega, ?_⟩
      rw [cyclicDelayChainPerm_even m d idx j hj, hidx]
      omega

/-! ## Section 3: G2 — the prefix sums -/

/-- `AFFINE-DESIGN` (tool). The window moves by one step: `W(t+1) + idx (t - d) = W(t) + idx t` for `t < m`,
    the index `t - d` taken mod `m`. -/
theorem cyclicWindow_step (m d : Nat) (hd : d < m) (idx : Nat → Nat) (t : Nat) (ht : t < m) :
    cyclicWindow m idx d (t + 1) + idx ((t + m - d) % m) = cyclicWindow m idx d t + idx t := by
  unfold cyclicWindow
  have e1 : t + 1 + m - d = (t + m - d) + 1 := by omega
  rw [e1]
  have h := rangeSum_shift_one (cycIdx m idx) (t + m - d) d
  have e2 : t + m - d + d = t + m := by omega
  have e3 : cycIdx m idx (t + m) = idx t := by
    unfold cycIdx
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [e2, e3] at h
  exact h

/-- `AFFINE-DESIGN` (tool). The window is periodic: `W(m) = W(0)`. -/
theorem cyclicWindow_period (m d : Nat) (hd : d ≤ m) (idx : Nat → Nat) :
    cyclicWindow m idx d m = cyclicWindow m idx d 0 := by
  unfold cyclicWindow
  apply rangeSum_congr_shift
  intro i _
  unfold cycIdx
  have e : m + m - d + i = (0 + m - d + i) + m := by omega
  rw [e, Nat.add_mod_right]

/-- `AFFINE-DESIGN` (tool). The window with the next entry: `W(t) + idx t` is the sum of `idx` over the `d + 1`
    cyclic indices `t - d, …, t` (`t < m`). -/
theorem cyclicWindow_wide (m d : Nat) (hd : d < m) (idx : Nat → Nat) (t : Nat) (ht : t < m) :
    rangeSum (cycIdx m idx) (t + m - d) (d + 1) = cyclicWindow m idx d t + idx t := by
  unfold cyclicWindow
  have h2 : rangeSum (cycIdx m idx) (t + m - d) (d + 1) =
      rangeSum (cycIdx m idx) (t + m - d) d + cycIdx m idx (t + m - d + d) := rfl
  have e2 : t + m - d + d = t + m := by omega
  have e3 : cycIdx m idx (t + m) = idx t := by
    unfold cycIdx
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [h2, e2, e3]

/-- `AFFINE-DESIGN` — **G2 (even prefixes).** For every `m`, `d < m`, every `idx` with values in `1 .. m` and every
    `t ≤ m`:  `P(2t) + W(0) = t (2m + 1) + W(t)`, where `P` is the prefix sum of the cyclic delay chain and
    `W(t) = cyclicWindow m idx d t` is the sum of `idx` over the `d` cyclic indices `t - d .. t - 1`.
    Stated without subtraction of sums. -/
theorem cyclicDelayChain_prefix_even (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ t, t ≤ m →
      rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t) + cyclicWindow m idx d 0 =
        t * (2 * m + 1) + cyclicWindow m idx d t
  | 0, _ => by simp [rangeSum]
  | t + 1, ht => by
    have ih := cyclicDelayChain_prefix_even m d hd idx hb t (by omega)
    have hstep : rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * (t + 1)) =
        rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t) + cyclicDelayChainPerm m idx d (2 * t) +
          cyclicDelayChainPerm m idx d (2 * t + 1) := by
      have e : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      rw [e]
      simp [rangeSum]
    rw [hstep, cyclicDelayChainPerm_even m d idx t (by omega),
      cyclicDelayChainPerm_odd m d idx t (by omega)]
    have hw := cyclicWindow_step m d hd idx t (by omega)
    have hbl := hb ((t + m - d) % m) (Nat.mod_lt _ (by omega))
    have hm1 : (t + 1) * (2 * m + 1) = t * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul t _
    omega

/-- `AFFINE-DESIGN` — **G2 (odd prefixes).** For every `m`, `d`, `idx` and `t < m`:
    `P(2t + 1) = P(2t) + m + idx t`. -/
theorem cyclicDelayChain_prefix_odd (m d : Nat) (idx : Nat → Nat) (t : Nat) (ht : t < m) :
    rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t + 1) =
      rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t) + m + idx t := by
  have h : rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t + 1) =
      rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * t) + cyclicDelayChainPerm m idx d (2 * t) := by
    simp [rangeSum]
  rw [h, cyclicDelayChainPerm_even m d idx t ht]
  omega

/-- `AFFINE-DESIGN` — **G2 (total).** The whole necklace sums to `m (2m + 1)`. -/
theorem cyclicDelayChain_prefix_full (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * m) = m * (2 * m + 1) := by
  have h := cyclicDelayChain_prefix_even m d hd idx hb m (Nat.le_refl m)
  rw [cyclicWindow_period m d (by omega) idx] at h
  omega

/-! ## Section 4: G3 and G4 — the prefix spread and the freeze at `A ≥ 2d + 2` -/

/-- `AFFINE-DESIGN` — **G3 (width).** The interval of G3 has width `2(d+1)m - 2d(d+1) - 1`. -/
theorem cyclicSpread_width (m : Nat) (idx : Nat → Nat) (d : Nat) :
    cyclicSpreadMax m idx d - cyclicSpreadMin m idx d =
      ((2 * (d + 1) * m : Nat) : Int) - 2 * ((d * (d + 1) : Nat) : Int) - 1 := by
  unfold cyclicSpreadMax cyclicSpreadMin
  omega

/-- `AFFINE-DESIGN` — **G3.** For every `m`, `d < m` and every permutation `idx` of `1 .. m`, the centred prefix
    sums `2 P(k) - k (2m + 1)` (`k ≤ 2m`) of the cyclic delay chain lie in
    `[d(d+1) - 2W(0), 2(d+1)m - d(d+1) - 1 - 2W(0)]`: an even prefix gives twice a sum of `d` distinct values of
    `1 .. m`, an odd prefix twice a sum of `d + 1` distinct values minus `1`, both minus `2W(0)`. -/
theorem cyclicDelayChain_spread_bound (m d : Nat) (hd : d < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    PrefixSpread (2 * m) (2 * m + 1) (cyclicSpreadMin m idx d) (cyclicSpreadMax m idx d)
      (cyclicDelayChainPerm m idx d) := by
  intro k hk
  unfold cyclicSpreadMin cyclicSpreadMax
  have eZ : 2 * (d + 1) * m = 2 * d * m + 2 * m := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  have eV : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have hpe := cyclicDelayChain_prefix_even m d hd idx hp.1 t (by omega)
    have hwb := cycWindow_sum_bounds m idx hp (t + m - d) d (by omega)
    have hW : rangeSum (cycIdx m idx) (t + m - d) d = cyclicWindow m idx d t := rfl
    rw [hW] at hwb
    have eK : 2 * t * (2 * m + 1) = 2 * (t * (2 * m + 1)) := Nat.mul_assoc 2 t _
    have hKi : ((2 * t : Nat) : Int) * ((2 * m + 1 : Nat) : Int) =
        2 * ((t * (2 * m + 1) : Nat) : Int) := by
      rw [← Int.natCast_mul, eK]
      omega
    rw [hKi]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have ht : t < m := by omega
    have hpe := cyclicDelayChain_prefix_even m d hd idx hp.1 t (by omega)
    have hpo := cyclicDelayChain_prefix_odd m d idx t ht
    have hwb := cycWindow_sum_bounds m idx hp (t + m - d) (d + 1) (by omega)
    rw [cyclicWindow_wide m d hd idx t ht] at hwb
    have eK : (2 * t + 1) * (2 * m + 1) = 2 * (t * (2 * m + 1)) + (2 * m + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hKi : ((2 * t + 1 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) =
        2 * ((t * (2 * m + 1) : Nat) : Int) + (2 * (m : Int) + 1) := by
      rw [← Int.natCast_mul, eK]
      omega
    have e3 : (d + 1) * (d + 1 + 1) = d * d + 3 * d + 2 := by grind
    have e4 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by grind
    rw [hKi]
    omega

/-- `AFFINE-DESIGN` (tool). Twice the width of G3 is below `(2d + 2)(2m + 1)`: the hypothesis of the freeze. -/
private theorem cyclicSpread_gap (m : Nat) (idx : Nat → Nat) (d : Nat) :
    2 * (cyclicSpreadMax m idx d - cyclicSpreadMin m idx d) <
      ((2 * d + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
  rw [cyclicSpread_width]
  have eG : (2 * d + 2) * (2 * m + 1) = 2 * (2 * (d + 1) * m) + (2 * d + 2) := by grind
  have hV : (0 : Int) ≤ ((d * (d + 1) : Nat) : Int) := Int.natCast_nonneg _
  rw [← Int.natCast_mul, eG]
  omega

/-- `AFFINE-DESIGN` — **G4.** For every `m`, `d < m`, every permutation `idx` of `1 .. m` and every reading
    `A·v + B` with `gcd(A, B) = 1` and `A ≥ 2d + 2`, the cyclic delay chain is frozen: only runs of the same
    length share a value, `affineDistinctCount A B (2m) π = sameLenCount (2m) π`.
    (One named construction; nothing about the best count over all permutations or about `c`.) -/
theorem cyclicDelayChain_affine_eq_sameLen (m d A B : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCount A B (2 * m) (cyclicDelayChainPerm m idx d) =
      sameLenCount (2 * m) (cyclicDelayChainPerm m idx d) :=
  prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B
    (cyclicSpreadMin m idx d) (cyclicSpreadMax m idx d) (cyclicDelayChainPerm m idx d)
    (cyclicDelayChain_spread_bound m d hd idx hp) (cyclicSpread_gap m idx d) hcop hA (by omega)

/-- `AFFINE-DESIGN` — **G4 (per colour).** Under the hypotheses of G4 every colour class `(q, r)` of the reading
    is frozen as well. -/
theorem cyclicDelayChain_colour_eq_sameLen (m d A B q r : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (cyclicDelayChainPerm m idx d) =
      sameLenCountMod A B q r (2 * m) (cyclicDelayChainPerm m idx d) :=
  prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B q r
    (cyclicSpreadMin m idx d) (cyclicSpreadMax m idx d) (cyclicDelayChainPerm m idx d)
    (cyclicDelayChain_spread_bound m d hd idx hp) (cyclicSpread_gap m idx d) hcop hA (by omega)

/-! ## Section 5: G5 — every cut -/

/-- `AFFINE-DESIGN` (tool). The cut at `0` is the arrangement itself on positions `0 .. n - 1`. -/
theorem cutPerm_zero (n : Nat) (π : Nat → Nat) (k : Nat) (hk : k < n) : cutPerm n 0 π k = π k := by
  unfold cutPerm
  simp only [hk, ↓reduceIte]
  rw [Nat.zero_add, Nat.mod_eq_of_lt hk]

/-- `AFFINE-DESIGN` — **G5 (permutation).** Every cut `s < n` of a permutation of `1 .. n` is a permutation of
    `1 .. n`. -/
theorem cutPerm_isPerm (n s : Nat) (π : Nat → Nat) (hs : s < n) (hp : IsPerm n π) :
    IsPerm n (cutPerm n s π) := by
  have hn : 0 < n := by omega
  have hval : ∀ k < n, cutPerm n s π k = π ((s + k) % n) := fun k hk => by
    unfold cutPerm
    simp only [hk, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hval k hk]
    exact hp.1 _ (Nat.mod_lt _ hn)
  · intro i j hi hj heq
    rw [hval i hi, hval j hj] at heq
    have hmod := hp.2.1 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) heq
    exact add_mod_inj n s i j hi hj hmod
  · intro y hy1 hy2
    obtain ⟨i, hi, hidx⟩ := hp.2.2 y hy1 hy2
    by_cases hsi : s ≤ i
    · refine ⟨i - s, by omega, ?_⟩
      rw [hval _ (by omega)]
      have e : s + (i - s) = i := by omega
      rw [e, Nat.mod_eq_of_lt hi, hidx]
    · refine ⟨i + n - s, by omega, ?_⟩
      rw [hval _ (by omega)]
      have e : s + (i + n - s) = i + n := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hi, hidx]

/-- `AFFINE-DESIGN` (tool). Prefix sums of a cut before the wrap (`s + k ≤ n`): `Q(k) + P(s) = P(s + k)`. -/
theorem cutPerm_prefix_low (n s : Nat) (π : Nat → Nat) (k : Nat) (hk : s + k ≤ n) :
    rangeSum (cutPerm n s π) 0 k + rangeSum π 0 s = rangeSum π 0 (s + k) := by
  have h1 : rangeSum (cutPerm n s π) 0 k = rangeSum π s k := by
    apply rangeSum_congr_shift
    intro i hi
    have hin : 0 + i < n := by omega
    unfold cutPerm
    simp only [hin, ↓reduceIte]
    have e : s + (0 + i) = s + i := by omega
    rw [e, Nat.mod_eq_of_lt (by omega)]
  have h2 := rangeSum_add π 0 s k
  rw [Nat.zero_add] at h2
  omega

/-- `AFFINE-DESIGN` (tool). Prefix sums of a cut after the wrap (`n ≤ s + k`, `k ≤ n`, `s ≤ n`):
    `Q(k) + P(s) = P(n) + P(s + k - n)`. -/
theorem cutPerm_prefix_high (n s : Nat) (π : Nat → Nat) (hs : s ≤ n) (k : Nat) (hk : k ≤ n)
    (hsk : n ≤ s + k) :
    rangeSum (cutPerm n s π) 0 k + rangeSum π 0 s = rangeSum π 0 n + rangeSum π 0 (s + k - n) := by
  have hsplit : k = (n - s) + (s + k - n) := by omega
  have h0 := rangeSum_add (cutPerm n s π) 0 (n - s) (s + k - n)
  rw [← hsplit] at h0
  have h1 := cutPerm_prefix_low n s π (n - s) (by omega)
  have e1 : s + (n - s) = n := by omega
  rw [e1] at h1
  have h2 : rangeSum (cutPerm n s π) (0 + (n - s)) (s + k - n) = rangeSum π 0 (s + k - n) := by
    apply rangeSum_congr_shift
    intro i hi
    have hin : 0 + (n - s) + i < n := by omega
    unfold cutPerm
    simp only [hin, ↓reduceIte]
    have e : s + (0 + (n - s) + i) = (0 + i) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `AFFINE-DESIGN` — **G5 (spread of a cut).** If the whole arrangement sums to `nC/2` and its centred prefix sums
    `2P(k) - kC` lie in `[Dmin, Dmax]`, then the centred prefix sums of the cut at `s < n` lie in
    `[Dmin - D(s), Dmax - D(s)]`, `D(s) = 2P(s) - sC`: the same width (the centred prefix sum is periodic along
    the necklace). -/
theorem cutPerm_prefixSpread (n C s : Nat) (Dmin Dmax : Int) (π : Nat → Nat) (hs : s < n)
    (htot : 2 * rangeSum π 0 n = n * C) (hsp : PrefixSpread n C Dmin Dmax π) :
    PrefixSpread n C
      (Dmin - (2 * ((rangeSum π 0 s : Nat) : Int) - (s : Int) * (C : Int)))
      (Dmax - (2 * ((rangeSum π 0 s : Nat) : Int) - (s : Int) * (C : Int)))
      (cutPerm n s π) := by
  intro k hk
  by_cases hsk : s + k ≤ n
  · have h1 := cutPerm_prefix_low n s π k hsk
    have h2 := hsp (s + k) hsk
    have hmul : ((s + k : Nat) : Int) * (C : Int) = (s : Int) * (C : Int) + (k : Int) * (C : Int) := by
      rw [Int.natCast_add, Int.add_mul]
    rw [hmul] at h2
    omega
  · have h1 := cutPerm_prefix_high n s π (by omega) k hk (by omega)
    have h2 := hsp (s + k - n) (by omega)
    have hmul : ((s + k - n : Nat) : Int) * (C : Int) =
        (s : Int) * (C : Int) + (k : Int) * (C : Int) - (n : Int) * (C : Int) := by
      have e : ((s + k - n : Nat) : Int) = (s : Int) + (k : Int) - (n : Int) := by omega
      rw [e, Int.sub_mul, Int.add_mul]
    have htotI : 2 * ((rangeSum π 0 n : Nat) : Int) = (n : Int) * (C : Int) := by
      rw [← Int.natCast_mul, ← htot]
      omega
    rw [hmul] at h2
    omega

/-- `AFFINE-DESIGN` — **G5 (every cut is a permutation).** For every `m`, `d < m`, every permutation `idx` of
    `1 .. m` and every cut `s < 2m`, the cut of the cyclic delay chain is a permutation of `1 .. 2m`. -/
theorem cyclicDelayChain_cut_isPerm (m d s : Nat) (hd : d < m) (hs : s < 2 * m)
    (idx : Nat → Nat) (hp : IsPerm m idx) :
    IsPerm (2 * m) (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) :=
  cutPerm_isPerm (2 * m) s _ hs (cyclicDelayChainPerm_isPerm m d hd idx hp)

/-- `AFFINE-DESIGN` — **G5 (spread of every cut).** For every `m`, `d < m`, every permutation `idx` of `1 .. m` and
    every cut `s < 2m`, the centred prefix sums of the cut lie in the interval of G3 moved by
    `cyclicCutOffset m idx d s = 2P(s) - s(2m+1)`: the width is again `2(d+1)m - 2d(d+1) - 1`. -/
theorem cyclicDelayChain_cut_spread_bound (m d s : Nat) (hd : d < m) (hs : s < 2 * m)
    (idx : Nat → Nat) (hp : IsPerm m idx) :
    PrefixSpread (2 * m) (2 * m + 1)
      (cyclicSpreadMin m idx d - cyclicCutOffset m idx d s)
      (cyclicSpreadMax m idx d - cyclicCutOffset m idx d s)
      (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) := by
  have htot : 2 * rangeSum (cyclicDelayChainPerm m idx d) 0 (2 * m) = 2 * m * (2 * m + 1) := by
    rw [cyclicDelayChain_prefix_full m d hd idx hp.1, Nat.mul_assoc]
  exact cutPerm_prefixSpread (2 * m) (2 * m + 1) s _ _ _ hs htot
    (cyclicDelayChain_spread_bound m d hd idx hp)

/-- `AFFINE-DESIGN` — **G5 (freeze of every cut).** For every `m`, `d < m`, every permutation `idx` of `1 .. m`,
    every cut `s < 2m` and every reading `A·v + B` with `gcd(A, B) = 1` and `A ≥ 2d + 2`, the cut of the cyclic
    delay chain is frozen: `affineDistinctCount A B (2m) (cut) = sameLenCount (2m) (cut)`.
    (One named construction and its cuts; nothing about the best count over all permutations or about `c`.) -/
theorem cyclicDelayChain_cut_affine_eq_sameLen (m d s A B : Nat) (hd : d < m) (hs : s < 2 * m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCount A B (2 * m) (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) =
      sameLenCount (2 * m) (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) := by
  refine prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B
    (cyclicSpreadMin m idx d - cyclicCutOffset m idx d s)
    (cyclicSpreadMax m idx d - cyclicCutOffset m idx d s) _
    (cyclicDelayChain_cut_spread_bound m d s hd hs idx hp) ?_ hcop hA (by omega)
  have hgap := cyclicSpread_gap m idx d
  omega

/-- `AFFINE-DESIGN` — **G5 (freeze of every cut, per colour).** Under the hypotheses of the freeze of every cut,
    every colour class `(q, r)` of the reading is frozen as well. -/
theorem cyclicDelayChain_cut_colour_eq_sameLen (m d s A B q r : Nat) (hd : d < m) (hs : s < 2 * m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) =
      sameLenCountMod A B q r (2 * m) (cutPerm (2 * m) s (cyclicDelayChainPerm m idx d)) := by
  refine prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B q r
    (cyclicSpreadMin m idx d - cyclicCutOffset m idx d s)
    (cyclicSpreadMax m idx d - cyclicCutOffset m idx d s) _
    (cyclicDelayChain_cut_spread_bound m d s hd hs idx hp) ?_ hcop hA (by omega)
  have hgap := cyclicSpread_gap m idx d
  omega

/-! ## Section 6: G6 — the block shared with the open delay chain -/

/-- `AFFINE-DESIGN` — **G6.** For every `m`, `d < m`, every `idx` and every `j < 2m - 2d - 1`:
    `cyclicDelayChainPerm m idx d (2d + 1 + j) = delayChainPerm m idx d (d + 1 + j)`.
    The last `2m - 2d - 1` positions of the cyclic delay chain are the open delay chain without its first
    `d + 1` highs and its last `d` lows. -/
theorem cyclicDelayChain_shared_block (m d : Nat) (hd : d < m) (idx : Nat → Nat) (j : Nat)
    (hj : j < 2 * m - 2 * d - 1) :
    cyclicDelayChainPerm m idx d (2 * d + 1 + j) = delayChainPerm m idx d (d + 1 + j) := by
  unfold cyclicDelayChainPerm delayChainPerm
  have c0 : 2 * d + 1 + j < 2 * m := by omega
  have c1 : ¬ (d + 1 + j < d + 1) := by omega
  have c5 : d + 1 + j - (d + 1) = j := by omega
  by_cases hev : j % 2 = 0
  · have c2 : ¬ ((2 * d + 1 + j) % 2 = 0) := by omega
    have c3 : ((2 * d + 1 + j) / 2 + m - d) % m = j / 2 := by
      have e : (2 * d + 1 + j) / 2 + m - d = j / 2 + m := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hlast : d + 1 + j < 2 * m - d - 1
    · simp only [c0, c1, c2, c3, c5, hev, hlast, ↓reduceIte]
    · have c6 : d + 1 + j < 2 * m := by omega
      have c7 : d + 1 + j - m = j / 2 := by omega
      simp only [c0, c1, c2, c3, c6, c7, hlast, ↓reduceIte]
  · have c2 : (2 * d + 1 + j) % 2 = 0 := by omega
    have c3 : (2 * d + 1 + j) / 2 = j / 2 + d + 1 := by omega
    have hlast : d + 1 + j < 2 * m - d - 1 := by omega
    simp only [c0, c1, c2, c3, c5, hev, hlast, ↓reduceIte]

/-! ## Section 7: the orbit read from another point — cutting `idx` cuts the necklace -/

/-- `AFFINE-DESIGN` (tool). `(2x + 1) mod 2m = 2 (x mod m) + 1`. -/
private theorem two_mul_add_one_mod (x m : Nat) (hm : 0 < m) :
    (2 * x + 1) % (2 * m) = 2 * (x % m) + 1 := by
  have h := Nat.div_add_mod x m
  have hlt := Nat.mod_lt x hm
  have hassoc : 2 * m * (x / m) = 2 * (m * (x / m)) := Nat.mul_assoc 2 m _
  have e : 2 * x + 1 = 2 * m * (x / m) + (2 * (x % m) + 1) := by omega
  rw [e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- `AFFINE-DESIGN` (tool). Being a permutation of `1 .. n` depends only on the values at positions
    `0 .. n - 1`. -/
private theorem isPerm_congr_on (n : Nat) (f g : Nat → Nat) (h : ∀ k < n, f k = g k)
    (hf : IsPerm n f) : IsPerm n g := by
  refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
  · rw [← h i hi]
    exact hf.1 i hi
  · exact hf.2.1 i j hi hj (by rw [h i hi, h j hj]; exact heq)
  · obtain ⟨i, hi, hv⟩ := hf.2.2 y hy1 hy2
    exact ⟨i, hi, by rw [← h i hi]; exact hv⟩

/-- `AFFINE-DESIGN` (tool). The list of (length, sum) pairs of the runs depends only on the values at
    positions `0 .. n - 1`. -/
private theorem allLenSums_congr_pos (n : Nat) (f g : Nat → Nat) (hfg : ∀ k < n, f k = g k) :
    allLenSums n f = allLenSums n g := by
  unfold allLenSums
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hu' := List.mem_range.mp hu
  apply List.map_congr_left
  intro d hd
  have hd' := List.mem_range.mp hd
  simp only [segSum]
  rw [rangeSum_congr_shift f g u u (u + d + 1 - u) (fun i hi => hfg (u + i) (by omega))]

/-- `AFFINE-DESIGN` (tool). The count of a reading `A·v + B` depends only on the values at positions
    `0 .. n - 1`. -/
theorem affineDistinctCount_congr_pos (A B n : Nat) (f g : Nat → Nat) (hfg : ∀ k < n, f k = g k) :
    affineDistinctCount A B n f = affineDistinctCount A B n g := by
  unfold affineDistinctCount distinctSumCount
  rw [allConsecSums_affine_eq_map, allConsecSums_affine_eq_map, allLenSums_congr_pos n f g hfg]

/-- `AFFINE-DESIGN` (tool). The cyclic delay chain depends only on the values of `idx` at `0 .. m - 1`. -/
theorem cyclicDelayChainPerm_congr (m d : Nat) (hm : 0 < m) (idx idx' : Nat → Nat)
    (h : ∀ j < m, idx j = idx' j) (k : Nat) :
    cyclicDelayChainPerm m idx d k = cyclicDelayChainPerm m idx' d k := by
  unfold cyclicDelayChainPerm
  by_cases hk : k < 2 * m
  · by_cases hev : k % 2 = 0
    · simp only [hk, hev, ↓reduceIte]
      rw [h (k / 2) (by omega)]
    · simp only [hk, hev, ↓reduceIte]
      rw [h _ (Nat.mod_lt _ hm)]
  · simp only [hk, ↓reduceIte]

/-- `AFFINE-DESIGN`. Reading `idx` from its last entry reads the necklace from its last two positions: for
    every `m`, `d < m`, every `idx` and every `k < 2m`,
    `cyclicDelayChainPerm m (cutPerm m (m - 1) idx) d k = cutPerm (2m) (2m - 2) (cyclicDelayChainPerm m idx d) k`.
    So the necklace, as a cyclic arrangement, does not depend on where the cyclic order `idx` is started. -/
theorem cyclicDelayChain_cut_idx (m d : Nat) (hd : d < m) (idx : Nat → Nat) (k : Nat)
    (hk : k < 2 * m) :
    cyclicDelayChainPerm m (cutPerm m (m - 1) idx) d k =
      cutPerm (2 * m) (2 * m - 2) (cyclicDelayChainPerm m idx d) k := by
  have hm : 0 < m := by omega
  have hcut : ∀ j < m, cutPerm m (m - 1) idx j = idx ((m - 1 + j) % m) := fun j hj => by
    unfold cutPerm
    simp only [hj, ↓reduceIte]
  have hR : cutPerm (2 * m) (2 * m - 2) (cyclicDelayChainPerm m idx d) k =
      cyclicDelayChainPerm m idx d ((2 * m - 2 + k) % (2 * m)) := by
    unfold cutPerm
    simp only [hk, ↓reduceIte]
  rw [hR]
  rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have ht : t < m := by omega
    have hpos : (2 * m - 2 + 2 * t) % (2 * m) = 2 * ((m - 1 + t) % m) := by
      have e : 2 * m - 2 + 2 * t = 2 * (m - 1 + t) := by omega
      rw [e, Nat.mul_mod_mul_left]
    rw [hpos, cyclicDelayChainPerm_even m d (cutPerm m (m - 1) idx) t ht,
      cyclicDelayChainPerm_even m d idx ((m - 1 + t) % m) (Nat.mod_lt _ hm), hcut t ht]
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have ht : t < m := by omega
    have hpos : (2 * m - 2 + (2 * t + 1)) % (2 * m) = 2 * ((m - 1 + t) % m) + 1 := by
      have e : 2 * m - 2 + (2 * t + 1) = 2 * (m - 1 + t) + 1 := by omega
      rw [e, two_mul_add_one_mod _ m hm]
    rw [hpos, cyclicDelayChainPerm_odd m d (cutPerm m (m - 1) idx) t ht,
      cyclicDelayChainPerm_odd m d idx ((m - 1 + t) % m) (Nat.mod_lt _ hm),
      hcut _ (Nat.mod_lt _ hm)]
    have hidx : (m - 1 + (t + m - d) % m) % m = ((m - 1 + t) % m + m - d) % m := by
      have e2 : (m - 1 + t) % m + m - d = (m - 1 + t) % m + (m - d) := by omega
      rw [e2, Nat.add_mod_mod, Nat.mod_add_mod]
      have e3 : m - 1 + (t + m - d) = m - 1 + t + (m - d) := by omega
      rw [e3]
    rw [hidx]

/-! ## Section 8: G7 — the Welch orbit and kernel-checked counts at cancelling roots of delay 2 -/

/-- The cyclic delay chain on the Welch orbit `idx t = g^(t+1) mod p` (`welchOrbitIdx`: the orbit from `g^1`),
    `m = p - 1`. -/
def cyclicDelayWelchPerm (p g d : Nat) : Nat → Nat :=
  cyclicDelayChainPerm (p - 1) (welchOrbitIdx p g) d

/-- Fast modular-power form of `cyclicDelayWelchPerm` for kernel evaluation. -/
def fastCyclicDelayWelchPerm (p g d : Nat) : Nat → Nat :=
  cyclicDelayChainPerm (p - 1) (fun k => modPow p g (k + 1)) d

/-- The Welch orbit from `g^0`: `w(t) = g^t mod p`, the convention of `synthesis/necklace_cuts.cpp` and
    `synthesis/a3_crack.c` in the research archive. -/
def welchPowIdx (p g k : Nat) : Nat := g ^ k % p

/-- `AFFINE-DESIGN` (tool). `cyclicDelayWelchPerm` equals its fast form. -/
theorem cyclicDelayWelchPerm_eq_fast (p g d : Nat) :
    cyclicDelayWelchPerm p g d = fastCyclicDelayWelchPerm p g d := by
  unfold cyclicDelayWelchPerm fastCyclicDelayWelchPerm
  have hidx : welchOrbitIdx p g = fun j => modPow p g (j + 1) := by
    funext j
    simp only [welchOrbitIdx, modPow_eq]
  rw [hidx]

/-- `AFFINE-DESIGN` (tool). `welchPowIdx p g` equals the recursive modular power `modPow p g`. -/
theorem welchPowIdx_eq_modPow (p g : Nat) : welchPowIdx p g = modPow p g := by
  funext k
  simp only [welchPowIdx, modPow_eq]

/-- `AFFINE-DESIGN`. For `p ≥ 3` and `g` with `IsPrimRoot p g` (only `g^(p-1) ≡ 1 (mod p)` is used, not the
    primality of `p`), the orbit from `g^0` is the orbit from `g^1` read from its last entry:
    `g^j mod p = cutPerm (p-1) (p-2) (welchOrbitIdx p g) j` for `j < p - 1`. -/
theorem welchPowIdx_eq_cut (p g : Nat) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) (j : Nat)
    (hj : j < p - 1) :
    welchPowIdx p g j = cutPerm (p - 1) (p - 1 - 1) (welchOrbitIdx p g) j := by
  unfold cutPerm welchOrbitIdx welchPowIdx
  simp only [hj, ↓reduceIte]
  by_cases hj0 : j = 0
  · subst hj0
    have e : (p - 1 - 1 + 0) % (p - 1) + 1 = p - 1 := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e, hpr.2.2.1, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
  · have e : (p - 1 - 1 + j) % (p - 1) + 1 = j := by
      have e' : p - 1 - 1 + j = (j - 1) + (p - 1) := by omega
      rw [e', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]

/-- `AFFINE-DESIGN`. For an odd prime `p` and a primitive root `g`, the orbit from `g^0` is a permutation of
    `1 .. p - 1` on positions `0 .. p - 2`. -/
theorem welchPowIdx_isPerm (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) :
    IsPerm (p - 1) (welchPowIdx p g) :=
  isPerm_congr_on (p - 1) _ _ (fun j hj => (welchPowIdx_eq_cut p g hp3 hpr j hj).symm)
    (cutPerm_isPerm (p - 1) (p - 1 - 1) _ (by omega) (welchOrbitIdx_isPerm p g hp hp3 hpr))

/-- `AFFINE-DESIGN`. For an odd prime `p`, a primitive root `g` and a delay `d < p - 1`, the cyclic delay chain
    on the Welch orbit is a permutation of `1 .. 2(p - 1)`, and so is every cut `s < 2(p - 1)` of it. -/
theorem cyclicDelayWelchPerm_isPerm (p g d : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : IsPrimRoot p g) (hd : d < p - 1) :
    IsPerm (2 * (p - 1)) (cyclicDelayWelchPerm p g d) ∧
    ∀ s, s < 2 * (p - 1) → IsPerm (2 * (p - 1)) (cutPerm (2 * (p - 1)) s (cyclicDelayWelchPerm p g d)) :=
  ⟨cyclicDelayChainPerm_isPerm (p - 1) d hd _ (welchOrbitIdx_isPerm p g hp hp3 hpr),
   fun s hs => cyclicDelayChain_cut_isPerm (p - 1) d s hd hs _ (welchOrbitIdx_isPerm p g hp hp3 hpr)⟩

/-- `AFFINE-DESIGN` — **conversion of conventions.** For `p ≥ 3`, `g` with `IsPrimRoot p g` and `d < p - 1`,
    the necklace built on `w(t) = g^t mod p` (the orbit from `g^0`; cut `0` of `synthesis/necklace_cuts.cpp`) is
    the necklace built on `welchOrbitIdx` (the orbit from `g^1`) read from position `2(p-1) - 2`; equivalently
    position `k` of `cyclicDelayWelchPerm p g d` is position `k + 2` of the necklace on `g^t`.  (Only the cut
    at `0` of the necklace on `g^t` is stated; the same shift by `2` for its other cuts is not a theorem here.) -/
theorem cyclicDelayWelch_pow_eq_cut (p g d : Nat) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd : d < p - 1) (k : Nat) (hk : k < 2 * (p - 1)) :
    cyclicDelayChainPerm (p - 1) (welchPowIdx p g) d k =
      cutPerm (2 * (p - 1)) (2 * (p - 1) - 2) (cyclicDelayWelchPerm p g d) k := by
  rw [cyclicDelayChainPerm_congr (p - 1) d (by omega) (welchPowIdx p g)
    (cutPerm (p - 1) (p - 1 - 1) (welchOrbitIdx p g)) (welchPowIdx_eq_cut p g hp3 hpr) k]
  exact cyclicDelayChain_cut_idx (p - 1) d hd (welchOrbitIdx p g) k hk

/-- `AFFINE-DESIGN` — **conversion of conventions (counts).** Under the hypotheses of
    `cyclicDelayWelch_pow_eq_cut`, in every reading `A·v + B` the necklace on `g^t` read from `0` and the cut at
    `2(p-1) - 2` of `cyclicDelayWelchPerm p g d` have the same count. -/
theorem cyclicDelayWelch_pow_count_eq_cut (p g d A B : Nat) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd : d < p - 1) :
    affineDistinctCount A B (2 * (p - 1)) (cyclicDelayChainPerm (p - 1) (welchPowIdx p g) d) =
      affineDistinctCount A B (2 * (p - 1))
        (cutPerm (2 * (p - 1)) (2 * (p - 1) - 2) (cyclicDelayWelchPerm p g d)) :=
  affineDistinctCount_congr_pos A B (2 * (p - 1)) _ _ (cyclicDelayWelch_pow_eq_cut p g d hp3 hpr hd)

/-! ### Kernel-checked counts (reading `3v + 1`, delay `2`, cancelling roots) -/

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 13`, `g = 7`: the cyclic delay chain on the orbit from `g^1`, read from `0`. -/
private theorem witness_cyc_p13_g7_d2_cut0_3v1 :
    affineDistinctCount 3 1 24 (cyclicDelayWelchPerm 13 7 2) = 278 :=
  trieAffineDistinctCountOpt_sound 12 3 1 24 278 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 13`, `g = 7`: the cut at `22` of the cyclic delay chain on the orbit from `g^1`. -/
private theorem witness_cyc_p13_g7_d2_cut22_3v1 :
    affineDistinctCount 3 1 24 (cutPerm 24 22 (cyclicDelayWelchPerm 13 7 2)) = 278 :=
  trieAffineDistinctCountOpt_sound 12 3 1 24 278 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 13`, `g = 7`: the open delay chain on the orbit from `g^0`. -/
private theorem witness_open_pow_p13_g7_d2_3v1 :
    affineDistinctCount 3 1 24 (delayChainPerm 12 (welchPowIdx 13 7) 2) = 264 :=
  trieAffineDistinctCountOpt_sound 12 3 1 24 264 _ (by rw [welchPowIdx_eq_modPow]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 17`, `g = 3`: the cyclic delay chain on the orbit from `g^1`, read from `0`. -/
private theorem witness_cyc_p17_g3_d2_cut0_3v1 :
    affineDistinctCount 3 1 32 (cyclicDelayWelchPerm 17 3 2) = 483 :=
  trieAffineDistinctCountOpt_sound 12 3 1 32 483 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 17`, `g = 3`: the cut at `30` of the cyclic delay chain on the orbit from `g^1`. -/
private theorem witness_cyc_p17_g3_d2_cut30_3v1 :
    affineDistinctCount 3 1 32 (cutPerm 32 30 (cyclicDelayWelchPerm 17 3 2)) = 481 :=
  trieAffineDistinctCountOpt_sound 12 3 1 32 481 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 17`, `g = 3`: the open delay chain on the orbit from `g^0`. -/
private theorem witness_open_pow_p17_g3_d2_3v1 :
    affineDistinctCount 3 1 32 (delayChainPerm 16 (welchPowIdx 17 3) 2) = 467 :=
  trieAffineDistinctCountOpt_sound 12 3 1 32 467 _ (by rw [welchPowIdx_eq_modPow]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 29`, `g = 11`: the cyclic delay chain on the orbit from `g^1`, read from `0`. -/
private theorem witness_cyc_p29_g11_d2_cut0_3v1 :
    affineDistinctCount 3 1 56 (cyclicDelayWelchPerm 29 11 2) = 1463 :=
  trieAffineDistinctCountOpt_sound 14 3 1 56 1463 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 29`, `g = 11`: the cut at `54` of the cyclic delay chain on the orbit from `g^1`. -/
private theorem witness_cyc_p29_g11_d2_cut54_3v1 :
    affineDistinctCount 3 1 56 (cutPerm 56 54 (cyclicDelayWelchPerm 29 11 2)) = 1458 :=
  trieAffineDistinctCountOpt_sound 14 3 1 56 1458 _ (by rw [cyclicDelayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
/-- `AFFINE-DESIGN` (witness, kernel `decide`). `p = 29`, `g = 11`: the open delay chain on the orbit from `g^0`. -/
private theorem witness_open_pow_p29_g11_d2_3v1 :
    affineDistinctCount 3 1 56 (delayChainPerm 28 (welchPowIdx 29 11) 2) = 1432 :=
  trieAffineDistinctCountOpt_sound 14 3 1 56 1432 _ (by rw [welchPowIdx_eq_modPow]; decide)

/-- `AFFINE-DESIGN` — **G7.** Kernel-checked counts in the reading `3v + 1` at three cancelling roots of delay
    `2` (`g^3 + g^2 ≡ 2 (mod p)`, `g` a primitive root): `(p, g) = (13, 7), (17, 3), (29, 11)`, `n = 24, 32, 56`.
    For each: the cancelling-root congruence; the cyclic delay chain on the orbit from `g^1` is a permutation;
    its count read from `0` (this is cut `2` of the necklace on `w(t) = g^t` of `synthesis/necklace_cuts.cpp`):
    `278, 483, 1463`; the count of its cut at `n - 2` (cut `0` of that necklace, "the cyclic delay chain" as first
    defined): `278, 481, 1458`; the same count stated on the orbit from `g^0`; the open delay chain on the orbit
    from `g^1` (`delayWelchPerm`): `266, 475, 1435`; the open delay chain on the orbit from `g^0` (the `--open`
    line of `necklace_cuts`): `264, 467, 1432`.  The cyclic counts and the `g^0` open counts were first computed
    by `synthesis/necklace_cuts.exe` in the research archive; the proof does not depend on that program: each is
    checked here by the kernel (`decide` on the verified trie counter), and `266, 475, 1435` are taken from
    `delayWelch_concrete_3v1_breakthrough_witnesses`.
    Three finite instances of one construction: no statement about any other `p`, about a limit, about the best
    count of the reading `3v + 1` over all permutations, or about the constant `c` of problem 34. -/
theorem cyclicDelayWelch_3v1_witnesses :
    ((7 ^ 3 + 7 ^ 2) % 13 = 2 ∧
      IsPerm 24 (cyclicDelayWelchPerm 13 7 2) ∧
      affineDistinctCount 3 1 24 (cyclicDelayWelchPerm 13 7 2) = 278 ∧
      affineDistinctCount 3 1 24 (cutPerm 24 22 (cyclicDelayWelchPerm 13 7 2)) = 278 ∧
      affineDistinctCount 3 1 24 (cyclicDelayChainPerm 12 (welchPowIdx 13 7) 2) = 278 ∧
      affineDistinctCount 3 1 24 (delayWelchPerm 13 7 2) = 266 ∧
      affineDistinctCount 3 1 24 (delayChainPerm 12 (welchPowIdx 13 7) 2) = 264) ∧
    ((3 ^ 3 + 3 ^ 2) % 17 = 2 ∧
      IsPerm 32 (cyclicDelayWelchPerm 17 3 2) ∧
      affineDistinctCount 3 1 32 (cyclicDelayWelchPerm 17 3 2) = 483 ∧
      affineDistinctCount 3 1 32 (cutPerm 32 30 (cyclicDelayWelchPerm 17 3 2)) = 481 ∧
      affineDistinctCount 3 1 32 (cyclicDelayChainPerm 16 (welchPowIdx 17 3) 2) = 481 ∧
      affineDistinctCount 3 1 32 (delayWelchPerm 17 3 2) = 475 ∧
      affineDistinctCount 3 1 32 (delayChainPerm 16 (welchPowIdx 17 3) 2) = 467) ∧
    ((11 ^ 3 + 11 ^ 2) % 29 = 2 ∧
      IsPerm 56 (cyclicDelayWelchPerm 29 11 2) ∧
      affineDistinctCount 3 1 56 (cyclicDelayWelchPerm 29 11 2) = 1463 ∧
      affineDistinctCount 3 1 56 (cutPerm 56 54 (cyclicDelayWelchPerm 29 11 2)) = 1458 ∧
      affineDistinctCount 3 1 56 (cyclicDelayChainPerm 28 (welchPowIdx 29 11) 2) = 1458 ∧
      affineDistinctCount 3 1 56 (delayWelchPerm 29 11 2) = 1435 ∧
      affineDistinctCount 3 1 56 (delayChainPerm 28 (welchPowIdx 29 11) 2) = 1432) := by
  have hpr13 : IsPrimRoot 13 7 := checkPrimRoot_sound 13 7 (by decide)
  have hp13 : PrimeNat 13 := checkPrimeNat_sound 13 (by decide)
  have hpr17 : IsPrimRoot 17 3 := checkPrimRoot_sound 17 3 (by decide)
  have hp17 : PrimeNat 17 := checkPrimeNat_sound 17 (by decide)
  have hpr29 : IsPrimRoot 29 11 := checkPrimRoot_sound 29 11 (by decide)
  have hp29 : PrimeNat 29 := checkPrimeNat_sound 29 (by decide)
  have hopen := delayWelch_concrete_3v1_breakthrough_witnesses
  exact ⟨⟨by decide,
      (cyclicDelayWelchPerm_isPerm 13 7 2 hp13 (by decide) hpr13 (by decide)).1,
      witness_cyc_p13_g7_d2_cut0_3v1,
      witness_cyc_p13_g7_d2_cut22_3v1,
      (cyclicDelayWelch_pow_count_eq_cut 13 7 2 3 1 (by decide) hpr13 (by decide)).trans
        witness_cyc_p13_g7_d2_cut22_3v1,
      hopen.1.2.1,
      witness_open_pow_p13_g7_d2_3v1⟩,
    ⟨by decide,
      (cyclicDelayWelchPerm_isPerm 17 3 2 hp17 (by decide) hpr17 (by decide)).1,
      witness_cyc_p17_g3_d2_cut0_3v1,
      witness_cyc_p17_g3_d2_cut30_3v1,
      (cyclicDelayWelch_pow_count_eq_cut 17 3 2 3 1 (by decide) hpr17 (by decide)).trans
        witness_cyc_p17_g3_d2_cut30_3v1,
      hopen.2.1.2.1,
      witness_open_pow_p17_g3_d2_3v1⟩,
    ⟨by decide,
      (cyclicDelayWelchPerm_isPerm 29 11 2 hp29 (by decide) hpr29 (by decide)).1,
      witness_cyc_p29_g11_d2_cut0_3v1,
      witness_cyc_p29_g11_d2_cut54_3v1,
      (cyclicDelayWelch_pow_count_eq_cut 29 11 2 3 1 (by decide) hpr29 (by decide)).trans
        witness_cyc_p29_g11_d2_cut54_3v1,
      hopen.2.2.1.2.1,
      witness_open_pow_p29_g11_d2_3v1⟩⟩

end E34CyclicChain

#print axioms E34CyclicChain.cycWindow_sum_bounds
#print axioms E34CyclicChain.cyclicDelayChainPerm_even
#print axioms E34CyclicChain.cyclicDelayChainPerm_odd
#print axioms E34CyclicChain.cyclicDelayChainPerm_isPerm
#print axioms E34CyclicChain.cyclicWindow_step
#print axioms E34CyclicChain.cyclicWindow_period
#print axioms E34CyclicChain.cyclicWindow_wide
#print axioms E34CyclicChain.cyclicDelayChain_prefix_even
#print axioms E34CyclicChain.cyclicDelayChain_prefix_odd
#print axioms E34CyclicChain.cyclicDelayChain_prefix_full
#print axioms E34CyclicChain.cyclicSpread_width
#print axioms E34CyclicChain.cyclicDelayChain_spread_bound
#print axioms E34CyclicChain.cyclicDelayChain_affine_eq_sameLen
#print axioms E34CyclicChain.cyclicDelayChain_colour_eq_sameLen
#print axioms E34CyclicChain.cutPerm_zero
#print axioms E34CyclicChain.cutPerm_isPerm
#print axioms E34CyclicChain.cutPerm_prefix_low
#print axioms E34CyclicChain.cutPerm_prefix_high
#print axioms E34CyclicChain.cutPerm_prefixSpread
#print axioms E34CyclicChain.cyclicDelayChain_cut_isPerm
#print axioms E34CyclicChain.cyclicDelayChain_cut_spread_bound
#print axioms E34CyclicChain.cyclicDelayChain_cut_affine_eq_sameLen
#print axioms E34CyclicChain.cyclicDelayChain_cut_colour_eq_sameLen
#print axioms E34CyclicChain.cyclicDelayChain_shared_block
#print axioms E34CyclicChain.affineDistinctCount_congr_pos
#print axioms E34CyclicChain.cyclicDelayChainPerm_congr
#print axioms E34CyclicChain.cyclicDelayChain_cut_idx
#print axioms E34CyclicChain.cyclicDelayWelchPerm_eq_fast
#print axioms E34CyclicChain.welchPowIdx_eq_modPow
#print axioms E34CyclicChain.welchPowIdx_eq_cut
#print axioms E34CyclicChain.welchPowIdx_isPerm
#print axioms E34CyclicChain.cyclicDelayWelchPerm_isPerm
#print axioms E34CyclicChain.cyclicDelayWelch_pow_eq_cut
#print axioms E34CyclicChain.cyclicDelayWelch_pow_count_eq_cut
#print axioms E34CyclicChain.cyclicDelayWelch_3v1_witnesses

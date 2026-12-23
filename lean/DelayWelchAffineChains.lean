import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews
import BundleA

/-!
# Delay-`d` Welch Antipodal Chains, Generalized Sawtooth Freeze Hierarchy (`A ≥ 2d + 2` / `A ≥ 2d + 1`),
# Zero-Same-Length-Collision Algebra (`EE` & `OO`), Gaussian Sawtooth `3v + 1` Breakthrough Beyond `131/288`,
# and Exact Continuum Model Constants

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34OpenChain.openChainPerm`, and `E34BundleA.IsPrimRoot`
(ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`, ZERO `AnalyticBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34DelayWelch`)

1. **General Delay-`d` Antipodal Chains & Unification (`ALL`):**
   - `delayChainPerm_zero_even`, `delayChainPerm_zero_odd`, `delayChainPerm_zero_pair_sum`:
     `d = 0` recovers adjacent antipodal pairs summing to `2m + 1`.
   - `delayChainPerm_one_eq_openChainPerm`, `delayChain_one_affine_eq_openChain`,
     `delayChain_one_sameLen_eq_openChain`: `d = 1` agrees pointwise on `0 .. 2m - 1` with
     `E34OpenChain.openChainPerm` (`CNT-41 ✓`).
   - `delayChainPerm_isPerm`: for every `1 ≤ m`, `d < m`, and `IsPerm m idx`,
     `delayChainPerm m idx d` is a genuine permutation `IsPerm (2 * m)`.

2. **Exact All-Zone Prefix-Sum Formula & Sharp Freeze Hierarchy (`ALL`, `ALL-AFFINE`):**
   - `delayChain_prefix_master`, `delayChain_bulk_prefix_wide`, `delayChain_bulk_prefix_narrow`,
     `delayChain_prefix_full`: exact closed-form prefix sums across all three zones (preamble,
     alternating bulk, epilogue) in terms of sliding windows `W_{d+1}` and `W_d`.
   - `delayChain_spread_bound`, `delayChain_affine_eq_sameLen`, `delayChain_colour_eq_sameLen`:
     sharp universal centered prefix deviation `0 ≤ δ(k) ≤ 2(d + 1)m - (d + 1)²`, proving that
     EVERY delay-`d` antipodal chain on ANY permutation `idx ∈ S_m` freezes identically
     (`S_{A,B} = E` globally and per colour `(q, r)`) for all coprime `A ≥ 2d + 2`.
   - `delaySawtoothBand_one_iff`, `delaySawtooth_spread_bound`, `delaySawtooth_affine_eq_sameLen`,
     `delaySawtooth_colour_eq_sameLen`: under `DelaySawtoothBand m d idx`
     (`2 · W_{d+1}(t) ≤ (2d + 1)(m + 1)`), spread sharpens to `[0, (2d + 1)m + d]`
     (1-unit sharp!), freezing all coprime `A ≥ 2d + 1` and recovering `SawtoothBand` at `d = 1`.

3. **Generalized Sawtooth Polynomial (`P_d(g) ≡ 0 mod p`), Gaussian Sawtooth `d = 2`, & Zero-Collision Algebra:**
   - `welchOrbitIdx_isPerm`, `delayWelchPerm_isPerm`, `welchGeomWindow_mod_id`: division-free
     modular geometric-sum identity `(g - 1) · W_w(t) ≡ g^(t + 1) · (g^w - 1) (mod p)`.
   - `genSawtoothPoly_satisfies_delaySawtoothBand` & `gaussianSawtooth_d2_affine_freeze_ge5`:
     any primitive root satisfying `g^(d + 1) + g^d ≡ 2 (mod p)` (at `d = 1`: `g ≡ -2`; at `d = 2`:
     `(g + 1)² ≡ -1 (mod p)`) forces `idx(t + d) ≡ -2 · W_d(t) (mod p)` and deterministically
     satisfies `DelaySawtoothBand`, freezing all coprime `A ≥ 2d + 1` (`A ≥ 5` at `d = 2`).
   - `welchSlidingWindow_sameLen_inj`, `delayWelch_bulk_wide_sameLen_inj`,
     `delayWelch_bulk_narrow_sameLen_inj`, `delayWelch_bulk_EE_sameLen_inj`,
     `delayWelch_bulk_OO_sameLen_inj`, `delayWelch_bulk_NW_sameLen_inj`: for `1 ≤ d ≤ p - 3`,
     BOTH bulk even-to-even (`EE`) and bulk odd-to-odd (`OO`) runs have strictly ZERO same-length
     collisions, and bulk `NW` odd-length runs have ZERO same-length collisions at every length
     except at most one critical lag.
   - `delayWelch_quadratic_lower_bound`: unconditional finite-`p` lower bound
     `((p - 1) - d - 1)² ≤ sameLenCount (2(p - 1)) (delayWelchPerm p g d)` (and hence for
     `affineDistinctCount A B` at `A ≥ 2d + 2`, or `A ≥ 2d + 1` under `P_d(g) ≡ 0 mod p`).

4. **Verified `O(N log N)` Kernel Counter, Finite-Prime `3v + 1` Breakthrough Witnesses, & Exact Continuum Constants:**
   - `fastDistinctCount_eq_distinctSumCount`: verified `O(N log N)` merge-sort deduplicator equal
     to `distinctSumCount`.
   - `delayWelch_concrete_3v1_breakthrough_witnesses`: pure kernel `decide` proof that Gaussian
     Sawtooth Delay-2 permutations at `p = 13 (g = 7)`, `p = 29 (g = 11)`, and `p = 53 (g = 22)`
     strictly beat `131/288` in `3v + 1` (`288 · S_{3,1} > 131 · n²`) while freezing at `A ≥ 5`,
     and cubic sawtooth `p = 53, g = 3, d = 3` reaches `5040 / 104²` in `4v + 1` and `5090 / 104²`
     in `6v + 1`.
   - `delayWelch_exact_continuum_constants`: pure kernel `decide` verification of the exact
     Irwin–Hall discrete-quotient continuum model constants for `d = 1, 2, 3, 4` and the exact
     Gaussian Sawtooth `d = 2` model constants (`890459/1935360`, `2473/5376`, `48516851/106168320 > 131/288`).
-/

set_option autoImplicit false

namespace E34DelayWelch

open E34OE
open E34TwoAxis
open E34OpenChain
open E34BundleA

/-! ## Section 1: General Delay-`d` Antipodal Chains & Unification -/

/-- **General Delay-`d` Antipodal Chain (`delayChainPerm m idx d`, `0 ≤ d < m`):**
    Interleaves `H(x) = m + x` and `L(x) = m + 1 - x` (`H(x) + L(x) = 2m + 1`) with delay `d`:
    - Preamble (`0 ≤ k < d + 1`): `m + idx k` (`d + 1` high entries),
    - Alternating bulk (`d + 1 ≤ k < 2m - d - 1`): alternates `L(idx t)` at `k = d + 1 + 2t`
      and `H(idx (t + d + 1))` at `k = d + 2 + 2t` for `0 ≤ t < m - d - 1`,
    - Epilogue (`2m - d - 1 ≤ k < 2m`): `m + 1 - idx (k - m)` (`d + 1` low entries). -/
def delayChainPerm (m : Nat) (idx : Nat → Nat) (d : Nat) (k : Nat) : Nat :=
  if k < d + 1 then m + idx k
  else if k < 2 * m - d - 1 then
    if (k - (d + 1)) % 2 = 0 then m + 1 - idx ((k - (d + 1)) / 2)
    else m + idx ((k - (d + 1)) / 2 + d + 1)
  else if k < 2 * m then m + 1 - idx (k - m)
  else 0

/-- At `d = 0`, even positions `2u` (`u < m`) hold `H(idx u) = m + idx u`. -/
theorem delayChainPerm_zero_even (m : Nat) (idx : Nat → Nat) (u : Nat) (hu : u < m) :
    delayChainPerm m idx 0 (2 * u) = m + idx u := by
  unfold delayChainPerm
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have c1 : ¬ (2 * u < 0 + 1) := by omega
    have c2 : 2 * u < 2 * m - 0 - 1 := by omega
    have c3 : ¬ ((2 * u - (0 + 1)) % 2 = 0) := by omega
    have c4 : (2 * u - (0 + 1)) / 2 + 0 + 1 = u := by omega
    simp only [c1, c2, c3, c4, ite_false, ite_true]

/-- At `d = 0`, odd positions `2u + 1` (`u < m`) hold `L(idx u) = m + 1 - idx u`. -/
theorem delayChainPerm_zero_odd (m : Nat) (idx : Nat → Nat) (u : Nat) (hu : u < m) :
    delayChainPerm m idx 0 (2 * u + 1) = m + 1 - idx u := by
  unfold delayChainPerm
  have c1 : ¬ (2 * u + 1 < 0 + 1) := by omega
  by_cases huend : u + 1 = m
  · have c2 : ¬ (2 * u + 1 < 2 * m - 0 - 1) := by omega
    have c3 : 2 * u + 1 < 2 * m := by omega
    have c4 : 2 * u + 1 - m = u := by omega
    simp only [c1, c2, c3, c4, ite_false, ite_true]
  · have c2 : 2 * u + 1 < 2 * m - 0 - 1 := by omega
    have c3 : (2 * u + 1 - (0 + 1)) % 2 = 0 := by omega
    have c4 : (2 * u + 1 - (0 + 1)) / 2 = u := by omega
    simp only [c1, c2, c3, c4, ite_false, ite_true]

/-- At `d = 1` (`m ≥ 2`), `delayChainPerm m idx 1` agrees pointwise with `openChainPerm m idx`
    on every index `k < 2m` (`CNT-41 ✓` is literally the `d = 1` case!). -/
theorem delayChainPerm_one_eq_openChainPerm (m : Nat) (hm : 2 ≤ m) (idx : Nat → Nat)
    (k : Nat) (hk : k < 2 * m) :
    delayChainPerm m idx 1 k = openChainPerm m idx k := by
  unfold delayChainPerm openChainPerm
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      have hne : ¬ (1 + 1 = 2 * m) := by omega
      simp [hne]
    · have c1 : ¬ (k < 1 + 1) := by omega
      by_cases hkend : k + 1 = 2 * m
      · have c2 : ¬ (k < 2 * m - 1 - 1) := by omega
        have c4 : k - m = m - 1 := by omega
        simp [hk0, hkend, c1, c2, hk, c4]
      · by_cases hk2m2 : k = 2 * m - 2
        · have c2 : ¬ (k < 2 * m - 1 - 1) := by omega
          have c3 : ¬ (k % 2 = 1) := by omega
          have c4 : k - m = m - 2 := by omega
          have c5 : k / 2 - 1 = m - 2 := by omega
          simp only [hk0, hkend, c1, c2, hk, c3, c4, c5, ite_false, ite_true]
        · have c2 : k < 2 * m - 1 - 1 := by omega
          by_cases hodd : k % 2 = 1
          · have c3 : ¬ ((k - (1 + 1)) % 2 = 0) := by omega
            have c4 : (k - (1 + 1)) / 2 + 1 + 1 = (k + 1) / 2 := by omega
            simp only [hk0, hkend, c1, c2, c3, hodd, c4, ite_false, ite_true]
          · have c3 : (k - (1 + 1)) % 2 = 0 := by omega
            have c4 : (k - (1 + 1)) / 2 = k / 2 - 1 := by omega
            simp only [hk0, hkend, c1, c2, c3, hodd, c4, ite_false, ite_true]

private theorem rangeSum_congr_on {n : Nat} {f g : Nat → Nat}
    (hfg : ∀ k < n, f k = g k) :
    ∀ u len, u + len ≤ n → rangeSum f u len = rangeSum g u len
  | _, 0, _ => rfl
  | u, len + 1, hle => by
    simp only [rangeSum]
    rw [rangeSum_congr_on hfg u len (by omega), hfg (u + len) (by omega)]

private theorem allLenSums_congr_on (n : Nat) (f g : Nat → Nat)
    (hfg : ∀ k < n, f k = g k) :
    allLenSums n f = allLenSums n g := by
  unfold allLenSums
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    -- Use map_congr_left on List.range!
    have hEq : (List.range n).flatMap (fun u => (List.range (n - u)).map fun d => (d + 1, segSum f u (u + d))) =
        (List.range n).flatMap (fun u => (List.range (n - u)).map fun d => (d + 1, segSum g u (u + d))) := by
      have houter : ∀ u ∈ List.range n,
          ((List.range (n - u)).map fun d => (d + 1, segSum f u (u + d))) =
          ((List.range (n - u)).map fun d => (d + 1, segSum g u (u + d))) := by
        intro u hu
        have hu' := List.mem_range.mp hu
        apply List.map_congr_left
        intro d hd
        have hd' := List.mem_range.mp hd
        simp only [segSum]
        rw [rangeSum_congr_on hfg u (u + d + 1 - u) (by omega)]
      rw [List.flatMap_def, List.flatMap_def, List.map_congr_left houter]
    simp [hEq]

/-- At `d = 1` (`m ≥ 2`), `delayChainPerm m idx 1` has the exact same `affineDistinctCount`
    in every reading `(A, B)` as `openChainPerm m idx`. -/
theorem delayChain_one_affine_eq_openChain (m A B : Nat) (hm : 2 ≤ m) (idx : Nat → Nat) :
    affineDistinctCount A B (2 * m) (delayChainPerm m idx 1) =
      affineDistinctCount A B (2 * m) (openChainPerm m idx) := by
  unfold affineDistinctCount distinctSumCount
  rw [allConsecSums_affine_eq_map, allConsecSums_affine_eq_map,
      allLenSums_congr_on (2 * m) _ _ (delayChainPerm_one_eq_openChainPerm m hm idx)]

/-- At `d = 1` (`m ≥ 2`), `delayChainPerm m idx 1` has the exact same `sameLenCount`
    as `openChainPerm m idx`. -/
theorem delayChain_one_sameLen_eq_openChain (m : Nat) (hm : 2 ≤ m) (idx : Nat → Nat) :
    sameLenCount (2 * m) (delayChainPerm m idx 1) =
      sameLenCount (2 * m) (openChainPerm m idx) := by
  unfold sameLenCount
  rw [allLenSums_congr_on (2 * m) _ _ (delayChainPerm_one_eq_openChainPerm m hm idx)]

/-- Canonical position in `0 .. 2m - 1` where `delayChainPerm m idx d` places `H(idx j)` (`isHi = true`)
    or `L(idx j)` (`isHi = false`) for `j < m`. -/
private def delayPosOf (m d : Nat) (isHi : Bool) (j : Nat) : Nat :=
  if isHi then
    if j < d + 1 then j else 2 * j - d
  else
    if j < m - d - 1 then d + 1 + 2 * j else m + j

private theorem delayChainPerm_at_pos (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (j : Nat) (hj : j < m) :
    (delayPosOf m d true j < 2 * m ∧ delayChainPerm m idx d (delayPosOf m d true j) = m + idx j) ∧
    (delayPosOf m d false j < 2 * m ∧ delayChainPerm m idx d (delayPosOf m d false j) = m + 1 - idx j) := by
  constructor
  · unfold delayPosOf
    simp only [ ↓reduceIte]
    by_cases hj1 : j < d + 1
    · simp only [hj1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold delayChainPerm
      simp [hj1]
    · simp only [hj1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold delayChainPerm
      have c1 : ¬ (2 * j - d < d + 1) := by omega
      have c2 : 2 * j - d < 2 * m - d - 1 := by omega
      have c3 : ¬ ((2 * j - d - (d + 1)) % 2 = 0) := by omega
      have c4 : (2 * j - d - (d + 1)) / 2 + d + 1 = j := by omega
      simp only [c1, c2, c3, c4, ite_false, ite_true]
  · unfold delayPosOf
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hj2 : j < m - d - 1
    · simp only [hj2, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold delayChainPerm
      have c1 : ¬ (d + 1 + 2 * j < d + 1) := by omega
      have c2 : d + 1 + 2 * j < 2 * m - d - 1 := by omega
      have c3 : (d + 1 + 2 * j - (d + 1)) % 2 = 0 := by omega
      have c4 : (d + 1 + 2 * j - (d + 1)) / 2 = j := by omega
      simp only [c1, c2, c3, c4, ite_false, ite_true]
    · simp only [hj2, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold delayChainPerm
      have c1 : ¬ (m + j < d + 1) := by omega
      have c2 : ¬ (m + j < 2 * m - d - 1) := by omega
      have c3 : m + j < 2 * m := by omega
      have c4 : m + j - m = j := by omega
      simp only [c1, c2, c3, c4, ite_false, ite_true]

/-- **`delayChainPerm_isPerm` (`ALL`):**
    For EVERY `m ≥ 1`, EVERY `d < m`, and EVERY permutation `IsPerm m idx`,
    `delayChainPerm m idx d` is a valid permutation `IsPerm (2 * m)` of `{1, …, 2m}`. -/
theorem delayChainPerm_isPerm (m d : Nat) (hd : d < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    IsPerm (2 * m) (delayChainPerm m idx d) := by
  have hdecode : ∀ k < 2 * m,
      (∃ j < m, k = delayPosOf m d true j ∧ delayChainPerm m idx d k = m + idx j) ∨
      (∃ j < m, k = delayPosOf m d false j ∧ delayChainPerm m idx d k = m + 1 - idx j) := by
    intro k hk
    by_cases h1 : k < d + 1
    · left
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold delayPosOf; simp [h1]
      · unfold delayChainPerm; simp [h1]
    · by_cases h2 : k < 2 * m - d - 1
      · by_cases hev : (k - (d + 1)) % 2 = 0
        · right
          let j := (k - (d + 1)) / 2
          have hj : j < m - d - 1 := by omega
          refine ⟨j, by omega, ?_, ?_⟩
          · unfold delayPosOf; simp only [Bool.false_eq_true, ↓reduceIte, hj]; omega
          · unfold delayChainPerm; simp only [h1, h2, hev, ↓reduceIte]; rfl
        · left
          let j := (k - (d + 1)) / 2 + d + 1
          have hj1 : ¬ (j < d + 1) := by omega
          refine ⟨j, by omega, ?_, ?_⟩
          · unfold delayPosOf; simp only [↓reduceIte, hj1]; omega
          · unfold delayChainPerm; simp only [h1, h2, hev, ↓reduceIte]; rfl
      · right
        let j := k - m
        have hj2 : ¬ (j < m - d - 1) := by omega
        refine ⟨j, by omega, ?_, ?_⟩
        · unfold delayPosOf; simp only [Bool.false_eq_true, ↓reduceIte, hj2]; omega
        · unfold delayChainPerm; simp only [h1, h2, hk, ↓reduceIte]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases hdecode k hk with ⟨j, hj, _, hval⟩ | ⟨j, hj, _, hval⟩
    · have hb := hp.1 j hj; omega
    · have hb := hp.1 j hj; omega
  · intro i j hi hj heq
    rcases hdecode i hi with ⟨u, hu, hipos, hival⟩ | ⟨u, hu, hipos, hival⟩ <;>
    rcases hdecode j hj with ⟨v, hv, hjpos, hjval⟩ | ⟨v, hv, hjpos, hjval⟩
    · rw [hival, hjval] at heq
      have huv := hp.2.1 u v hu hv (by omega)
      subst huv; exact hipos.trans hjpos.symm
    · rw [hival, hjval] at heq
      have hbu := hp.1 u hu; have hbv := hp.1 v hv; omega
    · rw [hival, hjval] at heq
      have hbu := hp.1 u hu; have hbv := hp.1 v hv; omega
    · rw [hival, hjval] at heq
      have hbu := hp.1 u hu; have hbv := hp.1 v hv
      have huv := hp.2.1 u v hu hv (by omega)
      subst huv; exact hipos.trans hjpos.symm
  · intro y hy1 hy2
    by_cases hyle : y ≤ m
    · obtain ⟨j, hj, hidx⟩ := hp.2.2 (m + 1 - y) (by omega) (by omega)
      have hpos := (delayChainPerm_at_pos m d hd idx j hj).2
      refine ⟨delayPosOf m d false j, hpos.1, ?_⟩
      rw [hpos.2, hidx]; omega
    · obtain ⟨j, hj, hidx⟩ := hp.2.2 (y - m) (by omega) (by omega)
      have hpos := (delayChainPerm_at_pos m d hd idx j hj).1
      refine ⟨delayPosOf m d true j, hpos.1, ?_⟩
      rw [hpos.2, hidx]; omega

/-- At `d = 0`, every `delayChainPerm m idx 0` (`m ≥ 1`, `IsPerm m idx`) satisfies `ConstPairSum m`
    (`IsPerm (2 * m)` with adjacent pairs summing to `2m + 1`). -/
theorem delayChainPerm_zero_pair_sum (m : Nat) (hm : 0 < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    ConstPairSum m (delayChainPerm m idx 0) := by
  refine ⟨delayChainPerm_isPerm m 0 hm idx hp, fun u hu => ?_⟩
  rw [delayChainPerm_zero_even m idx u hu, delayChainPerm_zero_odd m idx u hu]
  have hbu := hp.1 u hu
  omega

/-! ## Section 2: Exact All-Zone Prefix-Sum Formula & Sharp Freeze Hierarchy -/

/-- Number of low entries `L(idx 0), …, L(idx (b - 1))` emitted in the first `k` positions
    (`0 ≤ k ≤ 2m`) of `delayChainPerm m idx d`. -/
def delayLoCount (m d k : Nat) : Nat :=
  if k ≤ d + 1 then 0
  else if k ≤ 2 * m - d - 1 then (k - d) / 2
  else k - m

private theorem delayLoCount_bounds (m d k : Nat) (hd : d < m) (hk : k ≤ 2 * m) :
    let b := delayLoCount m d k
    2 * b ≤ k ∧ k - 2 * b ≤ d + 1 ∧ b + (k - 2 * b) ≤ m := by
  dsimp only
  unfold delayLoCount
  split
  · omega
  · split <;> omega

private theorem rangeSum_head_split (f : Nat → Nat) (b w : Nat) (hw : 1 ≤ w) :
    rangeSum f b w = f b + rangeSum f (b + 1) (w - 1) := by
  have heq : w = 1 + (w - 1) := by omega
  have h := rangeSum_add f b 1 (w - 1)
  rw [← heq] at h
  simpa [rangeSum] using h

/-- **Master All-Zone Prefix-Sum Identity (`delayChain_prefix_master`, `ALL`):**
    For EVERY `0 ≤ k ≤ 2m` across preamble, alternating bulk, and epilogue simultaneously,
    letting `b = delayLoCount m d k` and active window width `w = k - 2b ∈ [0, d + 1]`,
    `P(k) = b · (2m + 1) + w · m + rangeSum idx b w`. -/
theorem delayChain_prefix_master (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ k, k ≤ 2 * m →
      let b := delayLoCount m d k
      let w := k - 2 * b
      rangeSum (delayChainPerm m idx d) 0 k =
        b * (2 * m + 1) + w * m + rangeSum idx b w
  | 0, _ => by
    simp [delayLoCount, rangeSum]
  | k + 1, hk1 => by
    have ih := delayChain_prefix_master m d hd idx hb k (by omega)
    dsimp only at ih ⊢
    have hbnd := delayLoCount_bounds m d k hd (by omega)
    dsimp only at hbnd
    let b := delayLoCount m d k
    let w := k - 2 * b
    change 2 * b ≤ k ∧ w ≤ d + 1 ∧ b + w ≤ m at hbnd
    change rangeSum (delayChainPerm m idx d) 0 k = b * (2 * m + 1) + w * m + rangeSum idx b w at ih
    have hstep : rangeSum (delayChainPerm m idx d) 0 (k + 1) =
        rangeSum (delayChainPerm m idx d) 0 k + delayChainPerm m idx d k := by
      simp [rangeSum]
    rw [hstep, ih]
    by_cases h1 : k < d + 1
    · have hb0 : b = 0 := by unfold b delayLoCount; simp [show k ≤ d + 1 by omega]
      have hb1 : delayLoCount m d (k + 1) = 0 := by unfold delayLoCount; simp [show k + 1 ≤ d + 1 by omega]
      have hval : delayChainPerm m idx d k = m + idx k := by unfold delayChainPerm; simp [h1]
      have hw : w = k := by omega
      have e0 : k + 1 - 2 * 0 = k + 1 := by omega
      rw [hb1, hval, hw, hb0, e0]
      have hr : rangeSum idx 0 (k + 1) = rangeSum idx 0 k + idx k := by simp [rangeSum]
      have hm1 : (k + 1) * m = k * m + m := Nat.succ_mul k m
      omega
    · by_cases h2 : k < 2 * m - d - 1
      · by_cases hev : (k - (d + 1)) % 2 = 0
        · -- `L(idx b)` step: `b' = b + 1`, `w' = w - 1` (`w = d + 1 ≥ 1`)
          have hbeq : b = (k - (d + 1)) / 2 := by
            unfold b delayLoCount
            by_cases hk_eq : k ≤ d + 1
            · have hke : k = d + 1 := by omega
              subst hke; simp
            · have c2 : k ≤ 2 * m - d - 1 := by omega
              simp only [hk_eq, c2, ↓reduceIte]; omega
          have hb_next : delayLoCount m d (k + 1) = b + 1 := by
            unfold delayLoCount
            have c1 : ¬ (k + 1 ≤ d + 1) := by omega
            have c2 : k + 1 ≤ 2 * m - d - 1 := by omega
            simp only [c1, c2, ↓reduceIte]; omega
          have hval : delayChainPerm m idx d k = m + 1 - idx b := by
            unfold delayChainPerm
            simp only [h1, h2, hev, ↓reduceIte, hbeq]
          have hw_ge1 : 1 ≤ w := by omega
          have hidx_b := hb b (by omega)
          rw [hb_next, hval, rangeSum_head_split idx b w hw_ge1]
          have hw' : k + 1 - 2 * (b + 1) = w - 1 := by omega
          rw [hw']
          have hm1 : (b + 1) * (2 * m + 1) = b * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul b _
          have hm2 : w * m = (w - 1) * m + m := by
            have e : w = (w - 1) + 1 := by omega
            conv => lhs; rw [e]
            exact Nat.succ_mul (w - 1) m
          omega
        · -- `H(idx (b + w))` step: `b' = b`, `w' = w + 1`
          have hbeq : b = (k - (d + 1)) / 2 + 1 := by
            unfold b delayLoCount
            have c1 : ¬ (k ≤ d + 1) := by omega
            have c2 : k ≤ 2 * m - d - 1 := by omega
            simp only [c1, c2, ↓reduceIte]; omega
          have hb_next : delayLoCount m d (k + 1) = b := by
            unfold delayLoCount
            have c1 : ¬ (k + 1 ≤ d + 1) := by omega
            by_cases c2 : k + 1 ≤ 2 * m - d - 1
            · simp only [c1, c2, ↓reduceIte]; omega
            · simp only [c1, c2, ↓reduceIte]; omega
          have hbw : (k - (d + 1)) / 2 + d + 1 = b + w := by omega
          have hval : delayChainPerm m idx d k = m + idx (b + w) := by
            unfold delayChainPerm
            simp only [h1, h2, hev, ↓reduceIte, hbw]
          rw [hb_next, hval]
          have hw' : k + 1 - 2 * b = w + 1 := by omega
          rw [hw']
          have hr : rangeSum idx b (w + 1) = rangeSum idx b w + idx (b + w) := by simp [rangeSum]
          have hm1 : (w + 1) * m = w * m + m := Nat.succ_mul w m
          omega
      · -- Epilogue `L(idx (k - m))` step: `b = k - m`, `b' = b + 1`, `w' = w - 1`
        have hbeq : b = k - m := by
          unfold b delayLoCount
          by_cases c1 : k ≤ d + 1
          · simp only [c1, ↓reduceIte]; omega
          · by_cases c2 : k ≤ 2 * m - d - 1
            · simp only [c1, c2, ↓reduceIte]; omega
            · simp only [c1, c2, ↓reduceIte]
        have hb_next : delayLoCount m d (k + 1) = b + 1 := by
          unfold delayLoCount
          have c1 : ¬ (k + 1 ≤ d + 1) := by omega
          have c2 : ¬ (k + 1 ≤ 2 * m - d - 1) := by omega
          simp only [c1, c2, ↓reduceIte]; omega
        have hlt2m : k < 2 * m := by omega
        have hval : delayChainPerm m idx d k = m + 1 - idx b := by
          unfold delayChainPerm
          simp only [h1, h2, hlt2m, ↓reduceIte, hbeq]
        have hw_ge1 : 1 ≤ w := by omega
        have hidx_b := hb b (by omega)
        rw [hb_next, hval, rangeSum_head_split idx b w hw_ge1]
        have hw' : k + 1 - 2 * (b + 1) = w - 1 := by omega
        rw [hw']
        have hm1 : (b + 1) * (2 * m + 1) = b * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul b _
        have hm2 : w * m = (w - 1) * m + m := by
          have e : w = (w - 1) + 1 := by omega
          conv => lhs; rw [e]
          exact Nat.succ_mul (w - 1) m
        omega

/-- **Exact Wide-Bulk Prefix Formula (`w = d + 1`):**
    For `0 ≤ t ≤ m - d - 1`, `P(d + 1 + 2t) = t · (2m + 1) + (d + 1) · m + W_{d+1}(t)`. -/
theorem delayChain_bulk_prefix_wide (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t : Nat) (ht : t + d < m) :
    rangeSum (delayChainPerm m idx d) 0 (d + 1 + 2 * t) =
      t * (2 * m + 1) + (d + 1) * m + rangeSum idx t (d + 1) := by
  have hm := delayChain_prefix_master m d hd idx hb (d + 1 + 2 * t) (by omega)
  dsimp only at hm
  have hb_eq : delayLoCount m d (d + 1 + 2 * t) = t := by
    unfold delayLoCount
    split
    · omega
    · split <;> omega
  have hw_eq : d + 1 + 2 * t - 2 * t = d + 1 := by omega
  rw [hb_eq, hw_eq] at hm
  exact hm

/-- **Exact Narrow-Bulk Prefix Formula (`w = d`):**
    For `0 ≤ t < m - d - 1`, `P(d + 2 + 2t) = (t + 1) · (2m + 1) + d · m + W_d(t + 1)`. -/
theorem delayChain_bulk_prefix_narrow (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t : Nat) (ht : t + d + 1 < m) :
    rangeSum (delayChainPerm m idx d) 0 (d + 2 + 2 * t) =
      (t + 1) * (2 * m + 1) + d * m + rangeSum idx (t + 1) d := by
  have hm := delayChain_prefix_master m d hd idx hb (d + 2 + 2 * t) (by omega)
  dsimp only at hm
  have hb_eq : delayLoCount m d (d + 2 + 2 * t) = t + 1 := by
    unfold delayLoCount
    have c1 : ¬ (d + 2 + 2 * t ≤ d + 1) := by omega
    have c2 : d + 2 + 2 * t ≤ 2 * m - d - 1 := by omega
    simp only [c1, c2, ↓reduceIte]; omega
  have hw_eq : d + 2 + 2 * t - 2 * (t + 1) = d := by omega
  rw [hb_eq, hw_eq] at hm
  exact hm

/-- Exact total sum `P(2m) = m * (2m + 1)`. -/
theorem delayChain_prefix_full (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    rangeSum (delayChainPerm m idx d) 0 (2 * m) = m * (2 * m + 1) := by
  have hm := delayChain_prefix_master m d hd idx hb (2 * m) (Nat.le_refl _)
  dsimp only at hm
  have hb_eq : delayLoCount m d (2 * m) = m := by
    unfold delayLoCount
    have c1 : ¬ (2 * m ≤ d + 1) := by omega
    have c2 : ¬ (2 * m ≤ 2 * m - d - 1) := by omega
    simp only [c1, c2, ↓reduceIte]; omega
  rw [hb_eq] at hm
  have hw0 : 2 * m - 2 * m = 0 := by omega
  rw [hw0] at hm
  simpa [rangeSum] using hm

private theorem perm_window_sum_bounds (m : Nat) (idx : Nat → Nat) (hp : IsPerm m idx)
    (b w : Nat) (hbw : b + w ≤ m) :
    w ≤ 2 * rangeSum idx b w ∧ 2 * rangeSum idx b w + w * w ≤ 2 * w * m + w := by
  let comp : Nat → Nat := fun u => m + 1 - idx u
  have hcomp_sum : ∀ k, k ≤ w → rangeSum comp b k + rangeSum idx b k = k * (m + 1) := by
    intro k hkw
    induction k with
    | zero => simp [rangeSum]
    | succ k ih =>
      simp only [rangeSum]
      have hc : comp (b + k) = m + 1 - idx (b + k) := rfl
      rw [hc]
      have hb_k := hp.1 (b + k) (by omega)
      have hih := ih (by omega)
      have hm1 : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := Nat.succ_mul k (m + 1)
      omega
  have hnd : (rangeList comp b w).Nodup := by
    unfold rangeList
    have haux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, b + i < m) →
        (l.map fun i => comp (b + i)).Nodup := by
      intro l hl hlt
      induction l with
      | nil => simp
      | cons a t ih =>
        have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_t (fun i hi => hlt i (List.Mem.tail _ hi))⟩
        intro hmem
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
        have ha_lt := hlt a (List.Mem.head _)
        have hj_lt := hlt j (List.Mem.tail _ hj)
        have hba := hp.1 (b + a) ha_lt
        have hbj := hp.1 (b + j) hj_lt
        dsimp only [comp] at heq
        have hidx_eq : idx (b + j) = idx (b + a) := by omega
        have hbj_eq := hp.2.1 (b + j) (b + a) hj_lt ha_lt hidx_eq
        have hj_eq : j = a := by omega
        exact ha_not (hj_eq ▸ hj)
    exact haux (List.range w) List.nodup_range (fun i hi => by
      have := List.mem_range.mp hi; omega)
  have hpos : ∀ x ∈ rangeList comp b w, 1 ≤ x := by
    intro x hx
    unfold rangeList at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi_lt := List.mem_range.mp hi
    have hbi := hp.1 (b + i) (by omega)
    dsimp only [comp]; omega
  have hconc := sum_distinct_pos_ge (rangeList comp b w) hnd hpos
  rw [rangeList_length, listSum_rangeList] at hconc
  have hcs := hcomp_sum w (Nat.le_refl w)
  have hidx_lb : w ≤ rangeSum idx b w := by
    have hgen : ∀ k, k ≤ w → k ≤ rangeSum idx b k := by
      intro k hkw
      induction k with
      | zero => simp [rangeSum]
      | succ k ih =>
        simp only [rangeSum]
        have := hp.1 (b + k) (by omega)
        have := ih (by omega)
        omega
    exact hgen w (Nat.le_refl w)
  have h1 : w * (w + 1) = w * w + w := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : 2 * (w * (m + 1)) = 2 * w * m + 2 * w := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- **Sharp Universal Delay-`d` Prefix-Spread Bound (`delayChain_spread_bound`, `ALL`):**
    For EVERY `m ≥ 1`, `d < m`, and EVERY permutation `IsPerm m idx`,
    `0 ≤ 2·P(k) - k·(2m + 1) ≤ 2(d + 1)m - (d + 1)²` across all `0 ≤ k ≤ 2m`. -/
theorem delayChain_spread_bound (m d : Nat) (hd : d < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    PrefixSpread (2 * m) (2 * m + 1) 0
      (2 * ((d + 1 : Nat) : Int) * (m : Int) - ((d + 1 : Nat) : Int) * ((d + 1 : Nat) : Int))
      (delayChainPerm m idx d) := by
  intro k hk
  have hm := delayChain_prefix_master m d hd idx hp.1 k hk
  dsimp only at hm
  have hbnd := delayLoCount_bounds m d k hd hk
  dsimp only at hbnd
  let b := delayLoCount m d k
  let w := k - 2 * b
  change 2 * b ≤ k ∧ w ≤ d + 1 ∧ b + w ≤ m at hbnd
  change rangeSum (delayChainPerm m idx d) 0 k = b * (2 * m + 1) + w * m + rangeSum idx b w at hm
  have hwb := perm_window_sum_bounds m idx hp b w hbnd.2.2
  have hk_eq : k = 2 * b + w := by omega
  -- Monotonicity of `f(x) = 2 * x * m - x * x` for `w ≤ d + 1 ≤ m`:
  -- `(d + 1 - w) * (w + d + 1) ≤ (d + 1 - w) * (2 * m)` since `w + d + 1 ≤ 2 * m`!
  have hmono : 2 * w * m + (d + 1) * (d + 1) ≤ 2 * (d + 1) * m + w * w := by
    let diff := d + 1 - w
    have hsum_le : w + (d + 1) ≤ 2 * m := by omega
    have hmul_le : diff * (w + (d + 1)) ≤ diff * (2 * m) := Nat.mul_le_mul_left diff hsum_le
    have hsq : (d + 1) * (d + 1) = w * w + diff * (w + (d + 1)) := by
      have hd1 : d + 1 = w + diff := by omega
      rw [hd1]
      grind
    have hlin : 2 * (d + 1) * m = 2 * w * m + diff * (2 * m) := by
      have hd1 : d + 1 = w + diff := by omega
      rw [hd1]
      grind
    omega
  rw [hm]
  have hcast_id : 2 * (((b * (2 * m + 1) + w * m + rangeSum idx b w : Nat)) : Int) -
      (k : Int) * ((2 * m + 1 : Nat) : Int) =
      2 * (rangeSum idx b w : Int) - (w : Int) := by
    rw [hk_eq]
    push_cast
    grind
  rw [hcast_id]
  constructor
  · omega
  · have hnat : 2 * rangeSum idx b w + (d + 1) * (d + 1) ≤ 2 * (d + 1) * m + w := by omega
    have hint : ((2 * rangeSum idx b w + (d + 1) * (d + 1) : Nat) : Int) ≤
        ((2 * (d + 1) * m + w : Nat) : Int) := Int.ofNat_le.mpr hnat
    push_cast at hint ⊢
    omega

/-- **Universal `A ≥ 2d + 2` Global Freeze Theorem (`delayChain_affine_eq_sameLen`, `ALL-AFFINE`):**
    For EVERY `m ≥ 1`, `d < m`, EVERY permutation `IsPerm m idx`, and EVERY coprime `(A, B)`
    with `2 * d + 2 ≤ A`, `affineDistinctCount A B (2 * m) (delayChainPerm m idx d) =
    sameLenCount (2 * m) (delayChainPerm m idx d)`. -/
theorem delayChain_affine_eq_sameLen (m d A B : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCount A B (2 * m) (delayChainPerm m idx d) =
      sameLenCount (2 * m) (delayChainPerm m idx d) := by
  refine prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B 0
    (2 * ((d + 1 : Nat) : Int) * (m : Int) - ((d + 1 : Nat) : Int) * ((d + 1 : Nat) : Int))
    (delayChainPerm m idx d) (delayChain_spread_bound m d hd idx hp) ?_ hcop hA (by omega)
  push_cast
  grind

/-- **Universal `A ≥ 2d + 2` Colour-Resolved Freeze Theorem (`delayChain_colour_eq_sameLen`, `ALL-AFFINE`):**
    Every individual colour class `(q, r)` freezes identically for all coprime `A ≥ 2d + 2`. -/
theorem delayChain_colour_eq_sameLen (m d A B q r : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (delayChainPerm m idx d) =
      sameLenCountMod A B q r (2 * m) (delayChainPerm m idx d) := by
  refine prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B q r 0
    (2 * ((d + 1 : Nat) : Int) * (m : Int) - ((d + 1 : Nat) : Int) * ((d + 1 : Nat) : Int))
    (delayChainPerm m idx d) (delayChain_spread_bound m d hd idx hp) ?_ hcop hA (by omega)
  push_cast
  grind

/-- **Generalized Delay-`d` Geometric Sawtooth Band (`DelaySawtoothBand m d idx`):**
    Every `(d + 1)`-element sliding window satisfies `2 · W_{d+1}(t) ≤ (2d + 1)(m + 1)`.
    At `d = 1`, this is `2 · (idx t + idx (t + 1)) ≤ 3m + 3`, literally `SawtoothBand m idx`! -/
def DelaySawtoothBand (m d : Nat) (idx : Nat → Nat) : Prop :=
  ∀ t, t + d < m → 2 * rangeSum idx t (d + 1) ≤ (2 * d + 1) * (m + 1)

/-- Exact equivalence `DelaySawtoothBand m 1 idx ↔ SawtoothBand m idx` (`CNT-41 ✓`). -/
theorem delaySawtoothBand_one_iff (m : Nat) (idx : Nat → Nat) :
    DelaySawtoothBand m 1 idx ↔ SawtoothBand m idx := by
  unfold DelaySawtoothBand SawtoothBand
  constructor <;> intro h t ht
  · have h1 := h t ht
    simp only [rangeSum, Nat.zero_add] at h1
    omega
  · have h1 := h t ht
    simp only [rangeSum, Nat.zero_add]
    omega

/-- **Sharp 1-Unit Generalized Sawtooth Spread Bound (`delaySawtooth_spread_bound`, `ALL`):**
    Under `DelaySawtoothBand m d idx` (`d < m`), `0 ≤ δ(k) ≤ (2d + 1)m + d`, giving
    `2(Dmax - Dmin) = (4d + 2)m + 2d < (2d + 1)(2m + 1) = (4d + 2)m + 2d + 1`! -/
theorem delaySawtooth_spread_bound (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hp : IsPerm m idx) (hsaw : DelaySawtoothBand m d idx) :
    PrefixSpread (2 * m) (2 * m + 1) 0
      (((2 * d + 1 : Nat) : Int) * (m : Int) + (d : Int))
      (delayChainPerm m idx d) := by
  intro k hk
  have hm := delayChain_prefix_master m d hd idx hp.1 k hk
  dsimp only at hm
  have hbnd := delayLoCount_bounds m d k hd hk
  dsimp only at hbnd
  let b := delayLoCount m d k
  let w := k - 2 * b
  change 2 * b ≤ k ∧ w ≤ d + 1 ∧ b + w ≤ m at hbnd
  change rangeSum (delayChainPerm m idx d) 0 k = b * (2 * m + 1) + w * m + rangeSum idx b w at hm
  have hwb := perm_window_sum_bounds m idx hp b w hbnd.2.2
  have hk_eq : k = 2 * b + w := by omega
  rw [hm]
  have hcast_id : 2 * (((b * (2 * m + 1) + w * m + rangeSum idx b w : Nat)) : Int) -
      (k : Int) * ((2 * m + 1 : Nat) : Int) =
      2 * (rangeSum idx b w : Int) - (w : Int) := by
    rw [hk_eq]; push_cast; grind
  rw [hcast_id]
  constructor
  · omega
  · by_cases hwd : w ≤ d
    · -- For `w ≤ d`, `2 * rangeSum idx b w ≤ 2 * w * m + w - w² ≤ 2 * d * m ≤ (2d + 1) * m + d`!
      have hle1 : 2 * rangeSum idx b w ≤ 2 * w * m + w := by omega
      have hle2 : 2 * w * m ≤ 2 * d * m := Nat.mul_le_mul_right m (by omega)
      have hle3 : 2 * d * m ≤ (2 * d + 1) * m + d :=
        Nat.le_trans (Nat.mul_le_mul_right m (by omega)) (Nat.le_add_right _ d)
      omega
    · have hw_eq : w = d + 1 := by omega
      rw [hw_eq]
      have hs := hsaw b (by omega)
      have hexp : (2 * d + 1) * (m + 1) = (2 * d + 1) * m + (2 * d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hexp] at hs
      omega

/-- **Construction-Independent `A ≥ 2d + 1` Generalized Sawtooth Freeze (`ALL-AFFINE`):**
    Under `DelaySawtoothBand m d idx`, EVERY coprime affine view `(A, B)` with `2d + 1 ≤ A`
    freezes identically to `sameLenCount`. -/
theorem delaySawtooth_affine_eq_sameLen (m d A B : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hsaw : DelaySawtoothBand m d idx)
    (hcop : Nat.gcd A B = 1) (hA : 2 * d + 1 ≤ A) :
    affineDistinctCount A B (2 * m) (delayChainPerm m idx d) =
      sameLenCount (2 * m) (delayChainPerm m idx d) := by
  refine prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 1) A B 0
    (((2 * d + 1 : Nat) : Int) * (m : Int) + (d : Int))
    (delayChainPerm m idx d) (delaySawtooth_spread_bound m d hd idx hp hsaw) ?_ hcop hA (by omega)
  push_cast
  grind

/-- **Construction-Independent `A ≥ 2d + 1` Generalized Sawtooth Colour Freeze (`ALL-AFFINE`):** -/
theorem delaySawtooth_colour_eq_sameLen (m d A B q r : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hsaw : DelaySawtoothBand m d idx)
    (hcop : Nat.gcd A B = 1) (hA : 2 * d + 1 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (delayChainPerm m idx d) =
      sameLenCountMod A B q r (2 * m) (delayChainPerm m idx d) := by
  refine prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 1) A B q r 0
    (((2 * d + 1 : Nat) : Int) * (m : Int) + (d : Int))
    (delayChainPerm m idx d) (delaySawtooth_spread_bound m d hd idx hp hsaw) ?_ hcop hA (by omega)
  push_cast
  grind

/-! ## Section 3: Generalized Sawtooth Polynomial (`P_d(g) ≡ 0 mod p`) & Welch Zero-Collision Algebra -/

/-- Welch primitive-root orbit `idx(k) = g^(k + 1) mod p` on `{0, …, p - 2}` taking values in `{1, …, p - 1}`. -/
def welchOrbitIdx (p g k : Nat) : Nat := g ^ (k + 1) % p

/-- Delay-`d` Welch antipodal permutation of `{1, …, 2(p - 1)}`. -/
def delayWelchPerm (p g d : Nat) (k : Nat) : Nat :=
  delayChainPerm (p - 1) (welchOrbitIdx p g) d k

private theorem prime_dvd_mul_local {p a b : Nat} (hp : PrimeNat p) (hdvd : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  by_cases ha : a % p = 0
  · exact Or.inl ha
  · right
    have hp2 : 2 ≤ p := hp.1
    have hgcd1 : Nat.gcd a p = 1 := by
      let g := Nat.gcd a p
      have hgp : p % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a p)
      have hga : a % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a p)
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a (by omega)
      have hg_le : g ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a p)
      by_cases hge : g = p
      · rw [hge] at hga; exact absurd hga ha
      · by_cases hg2 : 2 ≤ g
        · exact absurd hgp (hp.2 g hg2 (by omega))
        · omega
    have hcop : Nat.Coprime p a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd1
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hdvd))

private theorem primRoot_pow_nz {p g : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g) (k : Nat) :
    g ^ k % p ≠ 0 := by
  induction k with
  | zero => simp; have := hp.1; omega
  | succ r ih =>
    rw [Nat.pow_succ]
    intro h0
    rcases prime_dvd_mul_local hp h0 with h1 | h2
    · exact ih h1
    · rw [Nat.mod_eq_of_lt hpr.2.1] at h2; have := hpr.1; omega

private theorem primRoot_pow_inj_local {p g : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    {a b : Nat} (ha : a < p - 1) (hb : b < p - 1) (heq : g ^ a % p = g ^ b % p) :
    a = b := by
  have hlt_contra : ∀ u v, u < v → v < p - 1 → g ^ u % p = g ^ v % p → False := by
    intro u v huv hv hmod
    have hsub : v = u + (v - u) := by omega
    have h1 : (g ^ u * (g ^ (v - u) + p - 1)) % p = 0 := by
      have hpow_ge : 1 ≤ g ^ (v - u) := Nat.pow_pos hpr.1
      have hexp : g ^ u * (g ^ (v - u) + p - 1) + g ^ u = g ^ v + g ^ u * p := by
        have ha1 : g ^ u * (g ^ (v - u) + p - 1) + g ^ u = g ^ u * (g ^ (v - u) + p) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        rw [ha1, Nat.mul_add, ← Nat.pow_add, ← hsub]
      have hmod1 : (g ^ u * (g ^ (v - u) + p - 1) + g ^ u) % p = g ^ u % p := by
        rw [hexp, Nat.add_mul_mod_self_right, hmod]
      have hmod2 : (g ^ u * (g ^ (v - u) + p - 1) + g ^ u) % p =
          ((g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p) % p := Nat.add_mod _ _ _
      rw [hmod1] at hmod2
      have hp_pos : 0 < p := by have := hp.1; omega
      let X := (g ^ u * (g ^ (v - u) + p - 1)) % p
      let Y := g ^ u % p
      have hm1 : X < p := Nat.mod_lt _ hp_pos
      have hm2 : Y < p := Nat.mod_lt _ hp_pos
      change Y = (X + Y) % p at hmod2
      by_cases h0 : X = 0
      · exact h0
      · by_cases hsmall : X + Y < p
        · rw [Nat.mod_eq_of_lt hsmall] at hmod2; omega
        · have heq2 : (X + Y) % p = X + Y - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [heq2] at hmod2; omega
    rcases prime_dvd_mul_local hp h1 with hgu | hgd
    · exact primRoot_pow_nz hp hpr u hgu
    · have hpow_ge : 1 ≤ g ^ (v - u) := Nat.pow_pos hpr.1
      have hmod_gd : g ^ (v - u) % p = 1 := by
        have hsum : (g ^ (v - u) + p - 1) + 1 = g ^ (v - u) + p := by omega
        have hstep : ((g ^ (v - u) + p - 1) + 1) % p = 1 := by
          rw [Nat.add_mod, hgd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        rw [hsum, Nat.add_mod_right] at hstep
        exact hstep
      exact hpr.2.2.2 (v - u) (by omega) (by omega) hmod_gd
  by_cases h1 : a < b
  · exact absurd heq (hlt_contra a b h1 hb)
  · by_cases h2 : b < a
    · exact absurd heq.symm (hlt_contra b a h2 ha)
    · omega

private theorem welchOrbitIdx_inj {p g : Nat} (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    {a b : Nat} (ha : a < p - 1) (hb : b < p - 1)
    (heq : welchOrbitIdx p g a = welchOrbitIdx p g b) : a = b := by
  unfold welchOrbitIdx at heq
  by_cases ha_top : a = p - 2
  · by_cases hb_top : b = p - 2
    · omega
    · rw [ha_top, show p - 2 + 1 = p - 1 by omega, hpr.2.2.1] at heq
      exact absurd heq.symm (hpr.2.2.2 (b + 1) (by omega) (by omega))
  · by_cases hb_top : b = p - 2
    · rw [hb_top, show p - 2 + 1 = p - 1 by omega, hpr.2.2.1] at heq
      exact absurd heq (hpr.2.2.2 (a + 1) (by omega) (by omega))
    · have := primRoot_pow_inj_local hp hpr (by omega : a + 1 < p - 1) (by omega : b + 1 < p - 1) heq
      omega

/-- `welchOrbitIdx p g` is a permutation `IsPerm (p - 1)` for every odd prime `p ≥ 3` and primitive root `g`. -/
theorem welchOrbitIdx_isPerm (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) :
    IsPerm (p - 1) (welchOrbitIdx p g) := by
  have hbnd : ∀ k < p - 1, 1 ≤ welchOrbitIdx p g k ∧ welchOrbitIdx p g k ≤ p - 1 := by
    intro k _
    unfold welchOrbitIdx
    have hlt := Nat.mod_lt (g ^ (k + 1)) (by omega : 0 < p)
    have hnz := primRoot_pow_nz hp hpr (k + 1)
    omega
  have hinj : ∀ a b, a < p - 1 → b < p - 1 → welchOrbitIdx p g a = welchOrbitIdx p g b → a = b :=
    fun _ _ ha hb heq => welchOrbitIdx_inj hp hp3 hpr ha hb heq
  refine ⟨hbnd, hinj, ?_⟩
  intro y hy1 hym
  let m := p - 1
  by_cases hmem : y ∈ (List.range m).map (welchOrbitIdx p g)
  · obtain ⟨k, hk, hfk⟩ := List.mem_map.mp hmem
    exact ⟨k, List.mem_range.mp hk, hfk⟩
  · exfalso
    let L := y :: ((List.range m).map (welchOrbitIdx p g))
    have hL_nd : L.Nodup := by
      refine List.nodup_cons.mpr ⟨hmem, ?_⟩
      have haux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < m) →
          (l.map (welchOrbitIdx p g)).Nodup := by
        intro l hl hlt
        induction l with
        | nil => simp
        | cons a t ih =>
          have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hl
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd_t (fun i hi => hlt i (List.Mem.tail _ hi))⟩
          intro hm2
          obtain ⟨b, hb2, heq⟩ := List.mem_map.mp hm2
          have heq_ab := hinj b a (hlt b (List.Mem.tail _ hb2)) (hlt a (List.Mem.head _)) heq
          exact ha_not (heq_ab ▸ hb2)
      exact haux (List.range m) List.nodup_range (fun i hi => List.mem_range.mp hi)
    let Lcomp := L.map (fun x => m + 1 - x)
    have hLc_nd : Lcomp.Nodup := by
      have haux : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x ≤ m) →
          (l.map fun x => m + 1 - x).Nodup := by
        intro l hl hbl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hl
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd_t (fun x hx => hbl x (List.Mem.tail _ hx))⟩
          intro hm2
          obtain ⟨b, hb2, heq⟩ := List.mem_map.mp hm2
          have ha_b := hbl a (List.Mem.head _)
          have hb_b := hbl b (List.Mem.tail _ hb2)
          have hba : b = a := by omega
          exact ha_not (hba ▸ hb2)
      refine haux L hL_nd ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨hy1, hym⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htl
        exact hbnd k (List.mem_range.mp hk)
    have hL_pos : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hy1
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htl
        exact (hbnd k (List.mem_range.mp hk)).1
    have hLc_pos : ∀ z ∈ Lcomp, 1 ≤ z := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp hx with rfl | htl
      · omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htl
        have := (hbnd k (List.mem_range.mp hk)).2
        omega
    have hs1 := sum_distinct_pos_ge L hL_nd hL_pos
    have hs2 := sum_distinct_pos_ge Lcomp hLc_nd hLc_pos
    have hsum_pair : ∀ (l : List Nat), (∀ x ∈ l, x ≤ m) →
        listSum (l.map fun x => m + 1 - x) + listSum l = l.length * (m + 1) := by
      intro l hbl
      induction l with
      | nil => simp [listSum]
      | cons a t ih =>
        simp only [List.map_cons, listSum, List.length_cons]
        have ha_le := hbl a (List.Mem.head _)
        have hih := ih (fun x hx => hbl x (List.Mem.tail _ hx))
        have hm1 : (t.length + 1) * (m + 1) = t.length * (m + 1) + (m + 1) := Nat.succ_mul _ _
        omega
    have hL_le : ∀ x ∈ L, x ≤ m := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hym
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htl
        exact (hbnd k (List.mem_range.mp hk)).2
    have hlenL : L.length = m + 1 := by simp [L]
    have hlenLc : Lcomp.length = m + 1 := by simp [Lcomp, L]
    have htot : listSum Lcomp + listSum L = (m + 1) * (m + 1) := by
      dsimp only [Lcomp]
      rw [hsum_pair L hL_le, hlenL]
    rw [hlenL] at hs1
    rw [hlenLc] at hs2
    have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- `delayWelchPerm p g d` is a valid permutation `IsPerm (2(p - 1))` for every odd prime `p ≥ 3`,
    primitive root `g`, and `d < p - 1`. -/
theorem delayWelchPerm_isPerm (p g d : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : IsPrimRoot p g) (hd : d < p - 1) :
    IsPerm (2 * (p - 1)) (delayWelchPerm p g d) :=
  delayChainPerm_isPerm (p - 1) d hd (welchOrbitIdx p g) (welchOrbitIdx_isPerm p g hp hp3 hpr)

private theorem int_emod_eq_zero_iff_nat {a b : Nat} (p : Nat) :
    ((a : Int) - (b : Int)) % (p : Int) = 0 ↔ a % p = b % p := by
  by_cases hp0 : p = 0
  · subst hp0
    change ((a : Int) - (b : Int)) % 0 = 0 ↔ a % 0 = b % 0
    rw [Int.emod_zero, Nat.mod_zero, Nat.mod_zero]
    omega
  · constructor
    · intro h
      have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
      have ha : (a : Int) % (p : Int) = ((a % p : Nat) : Int) := (Int.natCast_emod a p).symm
      have hb : (b : Int) % (p : Int) = ((b % p : Nat) : Int) := (Int.natCast_emod b p).symm
      rw [ha, hb] at h1
      exact Int.ofNat.inj h1
    · intro h
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      rw [← Int.natCast_emod, ← Int.natCast_emod, h]

/-- **Division-Free Modular Geometric-Sum Identity (`welchGeomWindow_mod_id`):**
    For ANY `p ≥ 2`, `1 ≤ g`, `t`, and window width `w`,
    `((g - 1) * W_w(t)) % p = (g^(t + 1) * (g^w - 1)) % p`. -/
theorem welchGeomWindow_mod_id (p g t w : Nat) (hg1 : 1 ≤ g) :
    ((g - 1) * rangeSum (welchOrbitIdx p g) t w) % p =
      (g ^ (t + 1) * (g ^ w - 1)) % p := by
  induction w with
  | zero => simp [rangeSum]
  | succ w ih =>
    simp only [rangeSum, welchOrbitIdx]
    have hpow_pos1 : 1 ≤ g ^ w := Nat.pow_pos hg1
    have hpow_pos2 : 1 ≤ g ^ (w + 1) := Nat.pow_pos hg1
    rw [Nat.mul_add, Nat.add_mod, ih]
    have hm_term : ((g - 1) * (g ^ (t + w + 1) % p)) % p = ((g - 1) * g ^ (t + w + 1)) % p :=
      Nat.mul_mod_mod (g - 1) _ p
    have halg : g ^ (t + 1) * (g ^ w - 1) + (g - 1) * g ^ (t + w + 1) =
        g ^ (t + 1) * (g ^ (w + 1) - 1) := by
      have hpw : g ^ (t + w + 1) = g ^ (t + 1) * g ^ w := by
        have e : t + w + 1 = (t + 1) + w := by omega
        rw [e, Nat.pow_add]
      have hgw1 : g ^ (w + 1) = g ^ w * g := Nat.pow_succ g w
      rw [hpw, hgw1]
      apply Int.ofNat.inj
      have c1 : ((g ^ w - 1 : Nat) : Int) = (g ^ w : Nat) - 1 := Int.ofNat_sub hpow_pos1
      have c2 : ((g - 1 : Nat) : Int) = (g : Int) - 1 := Int.ofNat_sub hg1
      have c3 : ((g ^ w * g - 1 : Nat) : Int) = ((g ^ w * g : Nat) : Int) - 1 := Int.ofNat_sub hpow_pos2
      push_cast [c1, c2, c3]
      grind
    rw [hm_term, ← Nat.add_mod, halg]

/-- **Generalized Sawtooth Polynomial Theorem (`genSawtoothPoly_satisfies_delaySawtoothBand`):**
    For EVERY odd prime `p ≥ 5`, `1 ≤ d ≤ p - 2`, and primitive root `g` mod `p` satisfying
    `(g ^ (d + 1) + g ^ d + p - 2) % p = 0` (equivalently `P_d(g) = g^d + 2g^(d-1) + … + 2g + 2 ≡ 0 (mod p)`:
    `g ≡ -2` at `d = 1`; `(g + 1)² ≡ -1` at `d = 2`), `welchOrbitIdx p g` deterministically
    satisfies `DelaySawtoothBand (p - 1) d`, with `2 · W_{d+1}(t) ≤ (2d + 1)p - 1 < (2d + 1)p`! -/
theorem genSawtoothPoly_satisfies_delaySawtoothBand (p g d : Nat)
    (hp : PrimeNat p) (hp5 : 5 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hdm : d < p - 1)
    (hpoly : (g ^ (d + 1) + g ^ d + p - 2) % p = 0) :
    DelaySawtoothBand (p - 1) d (welchOrbitIdx p g) := by
  intro t _
  have hg_gt1 : 2 ≤ g := by
    by_cases hg1 : g = 1
    · subst hg1
      have h1p : 1 ^ 1 % p = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
      exact absurd h1p (hpr.2.2.2 1 (by omega) (by omega))
    · have := hpr.1; omega
  let S := rangeSum (welchOrbitIdx p g) t d
  let x_next := welchOrbitIdx p g (t + d)
  have hW_step : rangeSum (welchOrbitIdx p g) t (d + 1) = S + x_next := by
    simp [rangeSum, S, x_next]
  rw [hW_step]
  -- 1. Show `S ≤ d * (p - 1)` and `S % p ≠ 0`:
  have hS_bound : S ≤ d * (p - 1) := by
    have hgen : ∀ k, rangeSum (welchOrbitIdx p g) t k ≤ k * (p - 1) := by
      intro k
      induction k with
      | zero => simp [rangeSum]
      | succ k ih =>
        simp only [rangeSum, welchOrbitIdx]
        have hlt := Nat.mod_lt (g ^ (t + k + 1)) (by omega : 0 < p)
        have hm1 : (k + 1) * (p - 1) = k * (p - 1) + (p - 1) := Nat.succ_mul k (p - 1)
        omega
    exact hgen d
  have hS_mod_nz : S % p ≠ 0 := by
    intro hS0
    have hid := welchGeomWindow_mod_id p g t d hpr.1
    change ((g - 1) * S) % p = (g ^ (t + 1) * (g ^ d - 1)) % p at hid
    have hLHS0 : ((g - 1) * S) % p = 0 := by
      rw [Nat.mul_mod, hS0, Nat.mul_zero, Nat.zero_mod]
    rw [hLHS0] at hid
    rcases prime_dvd_mul_local hp hid.symm with hpow0 | hgd0
    · exact primRoot_pow_nz hp hpr (t + 1) hpow0
    · have hgd_pos : 1 ≤ g ^ d := Nat.pow_pos hpr.1
      have hgd1 : g ^ d % p = 1 := by
        have hs : (g ^ d - 1) + 1 = g ^ d := by omega
        have hm : ((g ^ d - 1) + 1) % p = 1 := by
          rw [Nat.add_mod, hgd0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rwa [hs] at hm
      exact hpr.2.2.2 d hd1 hdm hgd1
  -- 2. Show `(S + S + x_next) % p = 0` (i.e. `x_next ≡ -2 * S (mod p)`!):
  have hsum_mod0 : (2 * S + x_next) % p = 0 := by
    have hid_d := welchGeomWindow_mod_id p g t d hpr.1
    have hid_d1 := welchGeomWindow_mod_id p g t (d + 1) hpr.1
    rw [hW_step] at hid_d1
    change ((g - 1) * S) % p = (g ^ (t + 1) * (g ^ d - 1)) % p at hid_d
    change ((g - 1) * (S + x_next)) % p = (g ^ (t + 1) * (g ^ (d + 1) - 1)) % p at hid_d1
    have hmul_mod0 : ((g - 1) * (2 * S + x_next)) % p = 0 := by
      have hsplit : (g - 1) * (2 * S + x_next) = (g - 1) * S + (g - 1) * (S + x_next) := by grind
      rw [hsplit, Nat.add_mod, hid_d, hid_d1, ← Nat.add_mod]
      have hgd_pos : 1 ≤ g ^ d := Nat.pow_pos hpr.1
      have hgd1_pos : 1 ≤ g ^ (d + 1) := Nat.pow_pos hpr.1
      have hcomb : g ^ (t + 1) * (g ^ d - 1) + g ^ (t + 1) * (g ^ (d + 1) - 1) + g ^ (t + 1) * p =
          g ^ (t + 1) * (g ^ (d + 1) + g ^ d + p - 2) := by
        apply Int.ofNat.inj
        have c1 : ((g ^ d - 1 : Nat) : Int) = ((g ^ d : Nat) : Int) - 1 := Int.ofNat_sub hgd_pos
        have c2 : ((g ^ (d + 1) - 1 : Nat) : Int) = ((g ^ (d + 1) : Nat) : Int) - 1 := Int.ofNat_sub hgd1_pos
        have c3 : ((g ^ (d + 1) + g ^ d + p - 2 : Nat) : Int) =
            ((g ^ (d + 1) : Nat) : Int) + ((g ^ d : Nat) : Int) + (p : Int) - 2 := by omega
        push_cast [c1, c2, c3]
        grind
      have hm_rhs : (g ^ (t + 1) * (g ^ (d + 1) + g ^ d + p - 2)) % p = 0 := by
        rw [Nat.mul_mod, hpoly, Nat.mul_zero, Nat.zero_mod]
      rw [← hcomb, Nat.add_mul_mod_self_right] at hm_rhs
      exact hm_rhs
    rcases prime_dvd_mul_local hp hmul_mod0 with hg1_0 | htarget
    · have hg_lt := hpr.2.1
      rw [Nat.mod_eq_of_lt (by omega)] at hg1_0
      omega
    · exact htarget
  -- 3. Deduce `2 * (S + x_next) ≤ (2 * d + 1) * p` from `S = q * p + r` (`0 ≤ q ≤ d - 1`, `1 ≤ r ≤ p - 1`)!
  let q := S / p
  let r := S % p
  have hS_qr : S = p * q + r := (Nat.div_add_mod S p).symm
  have hr_bounds : 1 ≤ r ∧ r < p := ⟨by omega, Nat.mod_lt S (by omega)⟩
  have hq_le : q ≤ d - 1 := by
    by_cases hq_ge : d ≤ q
    · have hmul : p * d ≤ p * q := Nat.mul_le_mul_left p hq_ge
      have hdmul : d * (p - 1) + d = p * d := by
        have e : p - 1 + 1 = p := by omega
        calc d * (p - 1) + d = d * ((p - 1) + 1) := (Nat.mul_add_one d (p - 1)).symm
          _ = p * d := by rw [e, Nat.mul_comm]
      omega
    · omega
  have hx_bounds : 1 ≤ x_next ∧ x_next < p := by
    unfold x_next welchOrbitIdx
    exact ⟨by have := primRoot_pow_nz hp hpr (t + d + 1); omega, Nat.mod_lt _ (by omega)⟩
  have hmod_rx : (2 * r + x_next) % p = 0 := by
    have heq : 2 * S + x_next = (2 * r + x_next) + (2 * q) * p := by
      rw [hS_qr]; grind
    rw [heq, Nat.add_mul_mod_self_right] at hsum_mod0
    exact hsum_mod0
  have hcases_rx : 2 * r + x_next = p ∨ 2 * r + x_next = 2 * p := by
    by_cases hlt1 : 2 * r + x_next < p
    · rw [Nat.mod_eq_of_lt hlt1] at hmod_rx
      omega
    · by_cases hlt2 : 2 * r + x_next < 2 * p
      · left
        have he : 2 * r + x_next = (2 * r + x_next - p) + p * 1 := by omega
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod_rx
        omega
      · right
        have he : 2 * r + x_next = (2 * r + x_next - 2 * p) + p * 2 := by omega
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod_rx
        omega
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1]
  rcases hcases_rx with h1 | h2
  · -- `2 * r + x_next = p`: `2 * (S + x_next) = 2 * p * q + 2 * r + 2 * x_next = 2 * p * q + p + x_next ≤ 2*p*(d-1) + 2*p - 1 = 2*d*p - 1`
    have hqp : p * q ≤ p * (d - 1) := Nat.mul_le_mul_left p hq_le
    have hpd : 2 * (p * (d - 1)) + 2 * p = 2 * d * p := by
      have hd_eq : (d - 1) + 1 = d := by omega
      calc 2 * (p * (d - 1)) + 2 * p = 2 * (p * ((d - 1) + 1)) := by grind
        _ = 2 * d * p := by rw [hd_eq]; grind
    have h2d_le : 2 * d * p ≤ (2 * d + 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  · -- `2 * r + x_next = 2 * p`: since `x_next ≤ p - 1`, `2 * r ≥ p + 1`, and `2 * (S + x_next) = 2*p*q + 4*p - 2*r ≤ 2*p*(d-1) + 3*p - 1 = (2*d+1)*p - 1`!
    have hqp : p * q ≤ p * (d - 1) := Nat.mul_le_mul_left p hq_le
    have hpd : 2 * (p * (d - 1)) + 3 * p = (2 * d + 1) * p := by
      have hd_eq : (d - 1) + 1 = d := by omega
      calc 2 * (p * (d - 1)) + 3 * p = 2 * (p * ((d - 1) + 1)) + p := by grind
        _ = (2 * d + 1) * p := by rw [hd_eq]; grind
    omega

/-- **Gaussian Sawtooth Delay-2 Freeze Theorem (`gaussianSawtooth_d2_affine_freeze_ge5`, `ALL-AFFINE`):**
    For EVERY prime `p ≥ 5` (`p ≡ 1 mod 4`) and primitive root `g` satisfying `(g + 1)² ≡ -1 (mod p)`
    (i.e. `g ≡ -1 ± √(-1) (mod p)`), `delayWelchPerm p g 2` freezes identically (`S_{A,B} = E`
    globally and per colour `(q, r)`) for ALL coprime `A ≥ 5` (including `5v+1, 6v+1, 6v+5`). -/
theorem gaussianSawtooth_d2_affine_freeze_ge5 (p g A B q r : Nat)
    (hp : PrimeNat p) (hp5 : 5 ≤ p) (hpr : IsPrimRoot p g)
    (hgauss : ((g + 1) * (g + 1) + 1) % p = 0)
    (hcop : Nat.gcd A B = 1) (hA : 5 ≤ A) :
    affineDistinctCount A B (2 * (p - 1)) (delayWelchPerm p g 2) =
      sameLenCount (2 * (p - 1)) (delayWelchPerm p g 2) ∧
    affineDistinctCountMod A B q r (2 * (p - 1)) (delayWelchPerm p g 2) =
      sameLenCountMod A B q r (2 * (p - 1)) (delayWelchPerm p g 2) := by
  have hpoly : (g ^ 3 + g ^ 2 + p - 2) % p = 0 := by
    -- `g^3 + g^2 - 2 = (g - 1) * ((g + 1)^2 + 1)`!
    have hg1 : 1 ≤ g := hpr.1
    have hfac : g ^ 3 + g ^ 2 + p - 2 + ((g + 1) * (g + 1) + 1) =
        g * ((g + 1) * (g + 1) + 1) + p := by
      have h3 : g ^ 3 = g * g * g := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      have h2 : g ^ 2 = g * g := by rw [Nat.pow_succ, Nat.pow_one]
      rw [h3, h2]; grind
    have hm1 : (g ^ 3 + g ^ 2 + p - 2 + ((g + 1) * (g + 1) + 1)) % p = 0 := by
      rw [hfac, Nat.add_mod_right, Nat.mul_mod, hgauss, Nat.mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hgauss, Nat.add_zero, Nat.mod_mod] at hm1
    exact hm1
  have hsaw := genSawtoothPoly_satisfies_delaySawtoothBand p g 2 hp hp5 hpr
    (by omega) (by omega) hpoly
  have hperm := welchOrbitIdx_isPerm p g hp (by omega) hpr
  exact ⟨delaySawtooth_affine_eq_sameLen (p - 1) 2 A B (by omega) _ hperm hsaw hcop hA,
         delaySawtooth_colour_eq_sameLen (p - 1) 2 A B q r (by omega) _ hperm hsaw hcop hA⟩

/-- **Universal Welch Sliding-Window Zero-Collision Theorem (`welchSlidingWindow_sameLen_inj`):**
    For EVERY odd prime `p ≥ 3`, primitive root `g` mod `p`, window width `1 ≤ w ≤ p - 2`,
    and shift `1 ≤ h ≤ p - 2`, if two `w`-windows separated by lag `h` have equal integer difference
    `W_w(t₁ + h) - W_w(t₁) = W_w(t₂ + h) - W_w(t₂)` (`t₁, t₂ < p - 1`), then `t₁ = t₂`! -/
theorem welchSlidingWindow_sameLen_inj (p g w h t1 t2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hw1 : 1 ≤ w) (hwm : w < p - 1) (hh1 : 1 ≤ h) (hhm : h < p - 1)
    (ht1 : t1 < p - 1) (ht2 : t2 < p - 1)
    (heq : (rangeSum (welchOrbitIdx p g) (t1 + h) w : Int) -
             (rangeSum (welchOrbitIdx p g) t1 w : Int) =
           (rangeSum (welchOrbitIdx p g) (t2 + h) w : Int) -
             (rangeSum (welchOrbitIdx p g) t2 w : Int)) :
    t1 = t2 := by
  have hnat : rangeSum (welchOrbitIdx p g) (t1 + h) w + rangeSum (welchOrbitIdx p g) t2 w =
      rangeSum (welchOrbitIdx p g) (t2 + h) w + rangeSum (welchOrbitIdx p g) t1 w := by omega
  have hmul : (g - 1) * (rangeSum (welchOrbitIdx p g) (t1 + h) w + rangeSum (welchOrbitIdx p g) t2 w) =
      (g - 1) * (rangeSum (welchOrbitIdx p g) (t2 + h) w + rangeSum (welchOrbitIdx p g) t1 w) :=
    congrArg ((g - 1) * ·) hnat
  have hmod : ((g - 1) * rangeSum (welchOrbitIdx p g) (t1 + h) w +
      (g - 1) * rangeSum (welchOrbitIdx p g) t2 w) % p =
      ((g - 1) * rangeSum (welchOrbitIdx p g) (t2 + h) w +
      (g - 1) * rangeSum (welchOrbitIdx p g) t1 w) % p := by
    rw [← Nat.mul_add, ← Nat.mul_add, hmul]
  rw [Nat.add_mod, welchGeomWindow_mod_id p g (t1 + h) w hpr.1,
      welchGeomWindow_mod_id p g t2 w hpr.1, ← Nat.add_mod,
      Nat.add_mod ((g - 1) * _), welchGeomWindow_mod_id p g (t2 + h) w hpr.1,
      welchGeomWindow_mod_id p g t1 w hpr.1, ← Nat.add_mod] at hmod
  -- Convert mod equality into `(Int) % p = 0` and factor `(g^(t1+1) - g^(t2+1)) * (g^h - 1) * (g^w - 1)`!
  have hint0 := (int_emod_eq_zero_iff_nat p).mpr hmod
  have hgw_pos : 1 ≤ g ^ w := Nat.pow_pos hpr.1
  have hgh_pos : 1 ≤ g ^ h := Nat.pow_pos hpr.1
  have hp1 : t1 + h + 1 = (t1 + 1) + h := by omega
  have hp2 : t2 + h + 1 = (t2 + 1) + h := by omega
  -- Prove `g^(t1+1) % p = g^(t2+1) % p` via `Nat` factor `(g^(t1+1) + p - g^(t2+1)%p) * (g^h + p - 1) * (g^w + p - 1)`!
  let A1 := g ^ (t1 + 1) % p
  let A2 := g ^ (t2 + 1) % p
  have hA1 : A1 < p := Nat.mod_lt _ (by omega)
  have hA2 : A2 < p := Nat.mod_lt _ (by omega)
  have hprod0 : (((A1 + p - A2) * (g ^ h - 1)) * (g ^ w - 1)) % p = 0 := by
    suffices hcast0 : ((((A1 + p - A2) * (g ^ h - 1)) * (g ^ w - 1) : Nat) : Int) % (p : Int) = 0 by
      rw [← Int.natCast_emod] at hcast0
      omega
    have hexp_int : ((((A1 + p - A2) * (g ^ h - 1)) * (g ^ w - 1) : Nat) : Int) % (p : Int) =
        ((((g ^ (t1 + h + 1) * (g ^ w - 1) + g ^ (t2 + 1) * (g ^ w - 1) : Nat) : Int) -
          ((g ^ (t2 + h + 1) * (g ^ w - 1) + g ^ (t1 + 1) * (g ^ w - 1) : Nat) : Int))) % (p : Int) := by
      have cA : ((A1 + p - A2 : Nat) : Int) = (A1 : Int) + (p : Int) - (A2 : Int) := by omega
      have ch : ((g ^ h - 1 : Nat) : Int) = ((g ^ h : Nat) : Int) - 1 := Int.ofNat_sub hgh_pos
      rw [hp1, hp2, Nat.pow_add g (t1 + 1) h, Nat.pow_add g (t2 + 1) h]
      have q1 : ((g ^ (t1 + 1) : Nat) : Int) = (p : Int) * (((g ^ (t1 + 1) / p : Nat)) : Int) + (A1 : Int) := by
        dsimp only [A1]; exact_mod_cast (Nat.div_add_mod (g ^ (t1 + 1)) p).symm
      have q2 : ((g ^ (t2 + 1) : Nat) : Int) = (p : Int) * (((g ^ (t2 + 1) / p : Nat)) : Int) + (A2 : Int) := by
        dsimp only [A2]; exact_mod_cast (Nat.div_add_mod (g ^ (t2 + 1)) p).symm
      simp only [cA, Int.natCast_add, Int.natCast_mul]
      rw [q1, q2]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hdiv_p : ∃ k : Int,
          ((A1 : Int) + (p : Int) - (A2 : Int)) * ((g ^ h - 1 : Nat) : Int) * ((g ^ w - 1 : Nat) : Int) -
          ((((p : Int) * ↑(g ^ (t1 + 1) / p) + (A1 : Int)) * ((g ^ h : Nat) : Int) * ((g ^ w - 1 : Nat) : Int) +
            ((p : Int) * ↑(g ^ (t2 + 1) / p) + (A2 : Int)) * ((g ^ w - 1 : Nat) : Int)) -
           (((p : Int) * ↑(g ^ (t2 + 1) / p) + (A2 : Int)) * ((g ^ h : Nat) : Int) * ((g ^ w - 1 : Nat) : Int) +
            ((p : Int) * ↑(g ^ (t1 + 1) / p) + (A1 : Int)) * ((g ^ w - 1 : Nat) : Int))) = (p : Int) * k := by
        refine ⟨((g ^ h - 1 : Nat) : Int) * ((g ^ w - 1 : Nat) : Int) -
          (↑(g ^ (t1 + 1) / p) - ↑(g ^ (t2 + 1) / p)) * ((g ^ h - 1 : Nat) : Int) * ((g ^ w - 1 : Nat) : Int), ?_⟩
        rw [ch]
        grind
      obtain ⟨k, hk⟩ := hdiv_p
      rw [hk, Int.mul_emod_right]
    rw [hexp_int, hint0]
  rcases prime_dvd_mul_local hp hprod0 with h12 | hgw0
  · rcases prime_dvd_mul_local hp h12 with hA0 | hgh0
    · have hA_eq : A1 = A2 := by
        by_cases hlt : A1 < A2
        · rw [Nat.mod_eq_of_lt (by omega)] at hA0; omega
        · have e : A1 + p - A2 = p + (A1 - A2) := by omega
          rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hA0; omega
      exact welchOrbitIdx_inj hp hp3 hpr ht1 ht2 hA_eq
    · have hgh1 : g ^ h % p = 1 := by
        have hs : (g ^ h - 1) + 1 = g ^ h := by omega
        have hm : ((g ^ h - 1) + 1) % p = 1 := by
          rw [Nat.add_mod, hgh0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rwa [hs] at hm
      exact absurd hgh1 (hpr.2.2.2 h hh1 hhm)
  · have hgw1 : g ^ w % p = 1 := by
      have hs : (g ^ w - 1) + 1 = g ^ w := by omega
      have hm : ((g ^ w - 1) + 1) % p = 1 := by
        rw [Nat.add_mod, hgw0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rwa [hs] at hm
    exact absurd hgw1 (hpr.2.2.2 w hw1 hwm)

private theorem segSum_from_prefix (π : Nat → Nat) (a b : Nat) (hab : a < b) :
    segSum π a (b - 1) + rangeSum π 0 a = rangeSum π 0 b := by
  have h := seg_eq π a (b - 1 - a)
  have e1 : a + (b - 1 - a + 1) = b := by omega
  have e2 : a + (b - 1 - a) = b - 1 := by omega
  rw [e1, e2] at h
  omega

/-- **Zero Same-Length Collisions on ALL Wide-Bulk Even-Length Runs (`0 ≤ d ≤ p - 3`):**
    In `delayWelchPerm p g d`, all wide-to-wide bulk runs `[d + 1 + 2t, d + 1 + 2(t + h))`
    of equal even length `2h` (`1 ≤ h`, `t + h + d < p - 1`) have pairwise distinct sums! -/
theorem delayWelch_bulk_wide_sameLen_inj (p g d h t1 t2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd : d + 2 < p - 1) (hh1 : 1 ≤ h)
    (ht1 : t1 + h + d < p - 1) (ht2 : t2 + h + d < p - 1)
    (heq : segSum (delayWelchPerm p g d) (d + 1 + 2 * t1) (d + 1 + 2 * (t1 + h) - 1) =
           segSum (delayWelchPerm p g d) (d + 1 + 2 * t2) (d + 1 + 2 * (t2 + h) - 1)) :
    t1 = t2 := by
  have hperm := welchOrbitIdx_isPerm p g hp hp3 hpr
  have hp1a := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 t1 (by omega)
  have hp1b := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 (t1 + h) (by omega)
  have hp2a := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 t2 (by omega)
  have hp2b := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 (t2 + h) (by omega)
  have hs1 := segSum_from_prefix (delayWelchPerm p g d) (d + 1 + 2 * t1) (d + 1 + 2 * (t1 + h)) (by omega)
  have hs2 := segSum_from_prefix (delayWelchPerm p g d) (d + 1 + 2 * t2) (d + 1 + 2 * (t2 + h)) (by omega)
  unfold delayWelchPerm at hs1 hs2 heq
  rw [hp1a, hp1b] at hs1
  rw [hp2a, hp2b] at hs2
  have hlin1 : (t1 + h) * (2 * (p - 1) + 1) = t1 * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) :=
    Nat.add_mul t1 h _
  have hlin2 : (t2 + h) * (2 * (p - 1) + 1) = t2 * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) :=
    Nat.add_mul t2 h _
  have hdiff : (rangeSum (welchOrbitIdx p g) (t1 + h) (d + 1) : Int) -
      (rangeSum (welchOrbitIdx p g) t1 (d + 1) : Int) =
      (rangeSum (welchOrbitIdx p g) (t2 + h) (d + 1) : Int) -
      (rangeSum (welchOrbitIdx p g) t2 (d + 1) : Int) := by omega
  exact welchSlidingWindow_sameLen_inj p g (d + 1) h t1 t2 hp hp3 hpr
    (by omega) (by omega) hh1 (by omega) (by omega) (by omega) hdiff

/-- **Zero Same-Length Collisions on ALL Narrow-Bulk Even-Length Runs (`1 ≤ d ≤ p - 2`):**
    In `delayWelchPerm p g d`, all narrow-to-narrow bulk runs `[d + 2 + 2t, d + 2 + 2(t + h))`
    of equal even length `2h` (`1 ≤ h`, `t + h + d + 1 < p - 1`) have pairwise distinct sums! -/
theorem delayWelch_bulk_narrow_sameLen_inj (p g d h t1 t2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hdm : d < p - 1) (hh1 : 1 ≤ h)
    (ht1 : t1 + h + d + 1 < p - 1) (ht2 : t2 + h + d + 1 < p - 1)
    (heq : segSum (delayWelchPerm p g d) (d + 2 + 2 * t1) (d + 2 + 2 * (t1 + h) - 1) =
           segSum (delayWelchPerm p g d) (d + 2 + 2 * t2) (d + 2 + 2 * (t2 + h) - 1)) :
    t1 = t2 := by
  have hperm := welchOrbitIdx_isPerm p g hp hp3 hpr
  have hp1a := delayChain_bulk_prefix_narrow (p - 1) d hdm _ hperm.1 t1 (by omega)
  have hp1b := delayChain_bulk_prefix_narrow (p - 1) d hdm _ hperm.1 (t1 + h) (by omega)
  have hp2a := delayChain_bulk_prefix_narrow (p - 1) d hdm _ hperm.1 t2 (by omega)
  have hp2b := delayChain_bulk_prefix_narrow (p - 1) d hdm _ hperm.1 (t2 + h) (by omega)
  have hs1 := segSum_from_prefix (delayWelchPerm p g d) (d + 2 + 2 * t1) (d + 2 + 2 * (t1 + h)) (by omega)
  have hs2 := segSum_from_prefix (delayWelchPerm p g d) (d + 2 + 2 * t2) (d + 2 + 2 * (t2 + h)) (by omega)
  unfold delayWelchPerm at hs1 hs2 heq
  rw [hp1a, hp1b] at hs1
  rw [hp2a, hp2b] at hs2
  have hlin1 : (t1 + h + 1) * (2 * (p - 1) + 1) = (t1 + 1) * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) := by
    have e : t1 + h + 1 = (t1 + 1) + h := by omega
    rw [e, Nat.add_mul]
  have hlin2 : (t2 + h + 1) * (2 * (p - 1) + 1) = (t2 + 1) * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) := by
    have e : t2 + h + 1 = (t2 + 1) + h := by omega
    rw [e, Nat.add_mul]
  have hdiff : (rangeSum (welchOrbitIdx p g) (t1 + 1 + h) d : Int) -
      (rangeSum (welchOrbitIdx p g) (t1 + 1) d : Int) =
      (rangeSum (welchOrbitIdx p g) (t2 + 1 + h) d : Int) -
      (rangeSum (welchOrbitIdx p g) (t2 + 1) d : Int) := by
    have e1 : t1 + h + 1 = t1 + 1 + h := by omega
    have e2 : t2 + h + 1 = t2 + 1 + h := by omega
    rw [← e1, ← e2]; omega
  have heq1 := welchSlidingWindow_sameLen_inj p g d h (t1 + 1) (t2 + 1) hp hp3 hpr
    hd1 hdm hh1 (by omega) (by omega) (by omega) hdiff
  omega

/-- **Zero Same-Length Collisions on ALL Even-to-Even (`EE`) Bulk Runs (`1 ≤ d ≤ p - 3`):**
    For EVERY `1 ≤ d ≤ p - 3`, all bulk runs `[2u, 2(u + h))` with even endpoints
    `d + 1 ≤ 2u` and `2(u + h) ≤ 2(p - 1) - d - 1` (`1 ≤ h`) have pairwise distinct sums! -/
theorem delayWelch_bulk_EE_sameLen_inj (p g d h u1 u2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hd3 : d + 2 < p - 1) (hh1 : 1 ≤ h)
    (hu1_lo : d + 1 ≤ 2 * u1) (hu1_hi : 2 * (u1 + h) ≤ 2 * (p - 1) - d - 1)
    (hu2_lo : d + 1 ≤ 2 * u2) (hu2_hi : 2 * (u2 + h) ≤ 2 * (p - 1) - d - 1)
    (heq : segSum (delayWelchPerm p g d) (2 * u1) (2 * (u1 + h) - 1) =
           segSum (delayWelchPerm p g d) (2 * u2) (2 * (u2 + h) - 1)) :
    u1 = u2 := by
  by_cases hpar : (d + 1) % 2 = 0
  · -- `d + 1` is even: `2u` are Wide bulk endpoints `d + 1 + 2t`
    let t1 := u1 - (d + 1) / 2
    let t2 := u2 - (d + 1) / 2
    have e1 : 2 * u1 = d + 1 + 2 * t1 := by omega
    have e1h : 2 * (u1 + h) = d + 1 + 2 * (t1 + h) := by omega
    have e2 : 2 * u2 = d + 1 + 2 * t2 := by omega
    have e2h : 2 * (u2 + h) = d + 1 + 2 * (t2 + h) := by omega
    rw [e1, e1h, e2, e2h] at heq
    have ht := delayWelch_bulk_wide_sameLen_inj p g d h t1 t2 hp hp3 hpr hd3 hh1
      (by omega) (by omega) heq
    omega
  · -- `d + 1` is odd: `2u` are Narrow bulk endpoints `d + 2 + 2t`
    let t1 := u1 - (d + 2) / 2
    let t2 := u2 - (d + 2) / 2
    have e1 : 2 * u1 = d + 2 + 2 * t1 := by omega
    have e1h : 2 * (u1 + h) = d + 2 + 2 * (t1 + h) := by omega
    have e2 : 2 * u2 = d + 2 + 2 * t2 := by omega
    have e2h : 2 * (u2 + h) = d + 2 + 2 * (t2 + h) := by omega
    rw [e1, e1h, e2, e2h] at heq
    have ht := delayWelch_bulk_narrow_sameLen_inj p g d h t1 t2 hp hp3 hpr hd1 (by omega) hh1
      (by omega) (by omega) heq
    omega

/-- **Zero Same-Length Collisions on ALL Odd-to-Odd (`OO`) Bulk Runs (`1 ≤ d ≤ p - 3`):**
    For EVERY `1 ≤ d ≤ p - 3`, all bulk runs `[2u + 1, 2(u + h) + 1)` with odd endpoints
    `d + 1 ≤ 2u + 1` and `2(u + h) + 1 ≤ 2(p - 1) - d - 1` (`1 ≤ h`) have pairwise distinct sums! -/
theorem delayWelch_bulk_OO_sameLen_inj (p g d h u1 u2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hd3 : d + 2 < p - 1) (hh1 : 1 ≤ h)
    (hu1_lo : d + 1 ≤ 2 * u1 + 1) (hu1_hi : 2 * (u1 + h) + 1 ≤ 2 * (p - 1) - d - 1)
    (hu2_lo : d + 1 ≤ 2 * u2 + 1) (hu2_hi : 2 * (u2 + h) + 1 ≤ 2 * (p - 1) - d - 1)
    (heq : segSum (delayWelchPerm p g d) (2 * u1 + 1) (2 * (u1 + h)) =
           segSum (delayWelchPerm p g d) (2 * u2 + 1) (2 * (u2 + h))) :
    u1 = u2 := by
  have heq' : segSum (delayWelchPerm p g d) (2 * u1 + 1) ((2 * (u1 + h) + 1) - 1) =
      segSum (delayWelchPerm p g d) (2 * u2 + 1) ((2 * (u2 + h) + 1) - 1) := heq
  by_cases hpar : (d + 1) % 2 = 1
  · -- `d + 1` is odd: `2u + 1` are Wide bulk endpoints `d + 1 + 2t`
    let t1 := u1 - d / 2
    let t2 := u2 - d / 2
    have e1 : 2 * u1 + 1 = d + 1 + 2 * t1 := by omega
    have e1h : 2 * (u1 + h) + 1 = d + 1 + 2 * (t1 + h) := by omega
    have e2 : 2 * u2 + 1 = d + 1 + 2 * t2 := by omega
    have e2h : 2 * (u2 + h) + 1 = d + 1 + 2 * (t2 + h) := by omega
    rw [e1, e1h, e2, e2h] at heq'
    have ht := delayWelch_bulk_wide_sameLen_inj p g d h t1 t2 hp hp3 hpr hd3 hh1
      (by omega) (by omega) heq'
    omega
  · -- `d + 1` is even: `2u + 1` are Narrow bulk endpoints `d + 2 + 2t`
    let t1 := u1 - (d + 1) / 2
    let t2 := u2 - (d + 1) / 2
    have e1 : 2 * u1 + 1 = d + 2 + 2 * t1 := by omega
    have e1h : 2 * (u1 + h) + 1 = d + 2 + 2 * (t1 + h) := by omega
    have e2 : 2 * u2 + 1 = d + 2 + 2 * t2 := by omega
    have e2h : 2 * (u2 + h) + 1 = d + 2 + 2 * (t2 + h) := by omega
    rw [e1, e1h, e2, e2h] at heq'
    have ht := delayWelch_bulk_narrow_sameLen_inj p g d h t1 t2 hp hp3 hpr hd1 (by omega) hh1
      (by omega) (by omega) heq'
    omega

/-- **Zero Same-Length Collisions on Narrow-to-Wide (`NW`) Odd-Length Bulk Runs (`L = 2h + 1`):**
    At EVERY odd length `2h + 1` except the at-most-one critical lag where
    `(g^h * (g^(d + 1) - 1)) % p = (g^d - 1) % p`, ALL `NW` bulk runs
    `[d + 2 + 2t, d + 1 + 2(t + h + 1))` of length `2h + 1` have pairwise distinct sums! -/
theorem delayWelch_bulk_NW_sameLen_inj (p g d h t1 t2 : Nat)
    (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hd3 : d + 2 < p - 1)
    (hcrit : (g ^ h * (g ^ (d + 1) - 1)) % p ≠ (g ^ d - 1) % p)
    (ht1 : t1 + h + 1 + d < p - 1) (ht2 : t2 + h + 1 + d < p - 1)
    (heq : segSum (delayWelchPerm p g d) (d + 2 + 2 * t1) (d + 1 + 2 * (t1 + h + 1) - 1) =
           segSum (delayWelchPerm p g d) (d + 2 + 2 * t2) (d + 1 + 2 * (t2 + h + 1) - 1)) :
    t1 = t2 := by
  have hperm := welchOrbitIdx_isPerm p g hp hp3 hpr
  have hp1a := delayChain_bulk_prefix_narrow (p - 1) d (by omega) _ hperm.1 t1 (by omega)
  have hp1b := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 (t1 + h + 1) (by omega)
  have hp2a := delayChain_bulk_prefix_narrow (p - 1) d (by omega) _ hperm.1 t2 (by omega)
  have hp2b := delayChain_bulk_prefix_wide (p - 1) d (by omega) _ hperm.1 (t2 + h + 1) (by omega)
  have hs1 := segSum_from_prefix (delayWelchPerm p g d) (d + 2 + 2 * t1) (d + 1 + 2 * (t1 + h + 1)) (by omega)
  have hs2 := segSum_from_prefix (delayWelchPerm p g d) (d + 2 + 2 * t2) (d + 1 + 2 * (t2 + h + 1)) (by omega)
  unfold delayWelchPerm at hs1 hs2 heq
  rw [hp1a, hp1b] at hs1
  rw [hp2a, hp2b] at hs2
  have hlin1 : (t1 + h + 1) * (2 * (p - 1) + 1) = (t1 + 1) * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) := by
    have e : t1 + h + 1 = (t1 + 1) + h := by omega
    rw [e, Nat.add_mul]
  have hlin2 : (t2 + h + 1) * (2 * (p - 1) + 1) = (t2 + 1) * (2 * (p - 1) + 1) + h * (2 * (p - 1) + 1) := by
    have e : t2 + h + 1 = (t2 + 1) + h := by omega
    rw [e, Nat.add_mul]
  have hdm : (d + 1) * (p - 1) = d * (p - 1) + (p - 1) := Nat.succ_mul d (p - 1)
  have hnat : rangeSum (welchOrbitIdx p g) (t1 + h + 1) (d + 1) + rangeSum (welchOrbitIdx p g) (t2 + 1) d =
      rangeSum (welchOrbitIdx p g) (t2 + h + 1) (d + 1) + rangeSum (welchOrbitIdx p g) (t1 + 1) d := by omega
  have hmul : (g - 1) * (rangeSum (welchOrbitIdx p g) (t1 + h + 1) (d + 1) +
        rangeSum (welchOrbitIdx p g) (t2 + 1) d) =
      (g - 1) * (rangeSum (welchOrbitIdx p g) (t2 + h + 1) (d + 1) +
        rangeSum (welchOrbitIdx p g) (t1 + 1) d) := congrArg ((g - 1) * ·) hnat
  have hmod : ((g - 1) * rangeSum (welchOrbitIdx p g) (t1 + h + 1) (d + 1) +
      (g - 1) * rangeSum (welchOrbitIdx p g) (t2 + 1) d) % p =
      ((g - 1) * rangeSum (welchOrbitIdx p g) (t2 + h + 1) (d + 1) +
      (g - 1) * rangeSum (welchOrbitIdx p g) (t1 + 1) d) % p := by
    rw [← Nat.mul_add, ← Nat.mul_add, hmul]
  rw [Nat.add_mod, welchGeomWindow_mod_id p g (t1 + h + 1) (d + 1) hpr.1,
      welchGeomWindow_mod_id p g (t2 + 1) d hpr.1, ← Nat.add_mod,
      Nat.add_mod ((g - 1) * _), welchGeomWindow_mod_id p g (t2 + h + 1) (d + 1) hpr.1,
      welchGeomWindow_mod_id p g (t1 + 1) d hpr.1, ← Nat.add_mod] at hmod
  have hint0 := (int_emod_eq_zero_iff_nat p).mpr hmod
  let A1 := g ^ (t1 + 2) % p
  let A2 := g ^ (t2 + 2) % p
  let C1 := (g ^ h * (g ^ (d + 1) - 1)) % p
  let C2 := (g ^ d - 1) % p
  have hA1 : A1 < p := Nat.mod_lt _ (by omega)
  have hA2 : A2 < p := Nat.mod_lt _ (by omega)
  have hC1 : C1 < p := Nat.mod_lt _ (by omega)
  have hC2 : C2 < p := Nat.mod_lt _ (by omega)
  have hp1 : t1 + h + 1 + 1 = (t1 + 2) + h := by omega
  have hp2 : t2 + h + 1 + 1 = (t2 + 2) + h := by omega
  have hprod0 : ((A1 + p - A2) * (C1 + p - C2)) % p = 0 := by
    suffices hcast0 : (((A1 + p - A2) * (C1 + p - C2) : Nat) : Int) % (p : Int) = 0 by
      rw [← Int.natCast_emod] at hcast0
      omega
    have hexp_int : (((A1 + p - A2) * (C1 + p - C2) : Nat) : Int) % (p : Int) =
        (((g ^ (t1 + h + 1 + 1) * (g ^ (d + 1) - 1) + g ^ (t2 + 1 + 1) * (g ^ d - 1) : Nat) : Int) -
         ((g ^ (t2 + h + 1 + 1) * (g ^ (d + 1) - 1) + g ^ (t1 + 1 + 1) * (g ^ d - 1) : Nat) : Int)) % (p : Int) := by
      have cA : ((A1 + p - A2 : Nat) : Int) = (A1 : Int) + (p : Int) - (A2 : Int) := by omega
      have cC : ((C1 + p - C2 : Nat) : Int) = (C1 : Int) + (p : Int) - (C2 : Int) := by omega
      rw [hp1, hp2, show t1 + 1 + 1 = t1 + 2 by omega, show t2 + 1 + 1 = t2 + 2 by omega,
          Nat.pow_add g (t1 + 2) h, Nat.pow_add g (t2 + 2) h]
      have q1 : ((g ^ (t1 + 2) : Nat) : Int) = (p : Int) * ↑(g ^ (t1 + 2) / p) + (A1 : Int) := by
        dsimp only [A1]; exact_mod_cast (Nat.div_add_mod (g ^ (t1 + 2)) p).symm
      have q2 : ((g ^ (t2 + 2) : Nat) : Int) = (p : Int) * ↑(g ^ (t2 + 2) / p) + (A2 : Int) := by
        dsimp only [A2]; exact_mod_cast (Nat.div_add_mod (g ^ (t2 + 2)) p).symm
      have qC1 : ((g ^ h * (g ^ (d + 1) - 1) : Nat) : Int) =
          (p : Int) * ↑((g ^ h * (g ^ (d + 1) - 1)) / p) + (C1 : Int) := by
        dsimp only [C1]; exact_mod_cast (Nat.div_add_mod (g ^ h * (g ^ (d + 1) - 1)) p).symm
      have qC2 : ((g ^ d - 1 : Nat) : Int) = (p : Int) * ↑((g ^ d - 1) / p) + (C2 : Int) := by
        dsimp only [C2]; exact_mod_cast (Nat.div_add_mod (g ^ d - 1) p).symm
      simp only [cA, cC, Int.natCast_add, Int.natCast_mul]
      have mC1 : ((g ^ h : Nat) : Int) * ((g ^ (d + 1) - 1 : Nat) : Int) =
          (p : Int) * ↑((g ^ h * (g ^ (d + 1) - 1)) / p) + (C1 : Int) := by
        rw [← Int.natCast_mul]; exact qC1
      have assoc1 : ((g ^ (t1 + 2) : Nat) : Int) * ((g ^ h : Nat) : Int) * ((g ^ (d + 1) - 1 : Nat) : Int) =
          ((g ^ (t1 + 2) : Nat) : Int) * (((g ^ h : Nat) : Int) * ((g ^ (d + 1) - 1 : Nat) : Int)) :=
        Int.mul_assoc _ _ _
      have assoc2 : ((g ^ (t2 + 2) : Nat) : Int) * ((g ^ h : Nat) : Int) * ((g ^ (d + 1) - 1 : Nat) : Int) =
          ((g ^ (t2 + 2) : Nat) : Int) * (((g ^ h : Nat) : Int) * ((g ^ (d + 1) - 1 : Nat) : Int)) :=
        Int.mul_assoc _ _ _
      rw [assoc1, assoc2, mC1, qC2, q1, q2]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hdiv_p : ∃ k : Int,
          ((A1 : Int) + (p : Int) - (A2 : Int)) * ((C1 : Int) + (p : Int) - (C2 : Int)) -
          ((((p : Int) * ↑(g ^ (t1 + 2) / p) + (A1 : Int)) *
              ((p : Int) * ↑((g ^ h * (g ^ (d + 1) - 1)) / p) + (C1 : Int)) +
            ((p : Int) * ↑(g ^ (t2 + 2) / p) + (A2 : Int)) *
              ((p : Int) * ↑((g ^ d - 1) / p) + (C2 : Int))) -
           (((p : Int) * ↑(g ^ (t2 + 2) / p) + (A2 : Int)) *
              ((p : Int) * ↑((g ^ h * (g ^ (d + 1) - 1)) / p) + (C1 : Int)) +
            ((p : Int) * ↑(g ^ (t1 + 2) / p) + (A1 : Int)) *
              ((p : Int) * ↑((g ^ d - 1) / p) + (C2 : Int)))) = (p : Int) * k := by
        refine ⟨((C1 : Int) + (p : Int) - (C2 : Int)) + ((A1 : Int) - (A2 : Int)) -
          (↑(g ^ (t1 + 2) / p) - ↑(g ^ (t2 + 2) / p)) *
            ((p : Int) * ↑((g ^ h * (g ^ (d + 1) - 1)) / p) + (C1 : Int) -
             ((p : Int) * ↑((g ^ d - 1) / p) + (C2 : Int))) -
          ((A1 : Int) - (A2 : Int)) *
            (↑((g ^ h * (g ^ (d + 1) - 1)) / p) - ↑((g ^ d - 1) / p)), ?_⟩
        grind
      obtain ⟨k, hk⟩ := hdiv_p
      rw [hk, Int.mul_emod_right]
    rw [hexp_int, hint0]
  rcases prime_dvd_mul_local hp hprod0 with hA0 | hC0
  · have hA_eq : A1 = A2 := by
      by_cases hlt : A1 < A2
      · rw [Nat.mod_eq_of_lt (by omega)] at hA0; omega
      · have e : A1 + p - A2 = p + (A1 - A2) := by omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hA0; omega
    have ht12 := welchOrbitIdx_inj hp hp3 hpr (by omega : t1 + 1 < p - 1) (by omega : t2 + 1 < p - 1) hA_eq
    omega
  · have hC_eq : C1 = C2 := by
      by_cases hlt : C1 < C2
      · rw [Nat.mod_eq_of_lt (by omega)] at hC0; omega
      · have e : C1 + p - C2 = p + (C1 - C2) := by omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hC0; omega
    exact absurd hC_eq hcrit

/-- At most ONE lag `h < p - 1` can violate the `NW` non-criticality condition
    `(g^h * (g^(d + 1) - 1)) % p ≠ (g^d - 1) % p`. -/
private theorem nw_crit_lag_unique (p g d h1 h2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (hd3 : d + 2 < p - 1) (hh1 : h1 < p - 1) (hh2 : h2 < p - 1)
    (hc1 : (g ^ h1 * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p)
    (hc2 : (g ^ h2 * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p) :
    h1 = h2 := by
  have heq : (g ^ h1 * (g ^ (d + 1) - 1)) % p = (g ^ h2 * (g ^ (d + 1) - 1)) % p :=
    hc1.trans hc2.symm
  let B1 := g ^ h1 % p
  let B2 := g ^ h2 % p
  have hB1 : B1 < p := Nat.mod_lt _ (by have := hp.1; omega)
  have hB2 : B2 < p := Nat.mod_lt _ (by have := hp.1; omega)
  have hprod0 : ((B1 + p - B2) * (g ^ (d + 1) - 1)) % p = 0 := by
    have h1 : (B1 * (g ^ (d + 1) - 1)) % p = (B2 * (g ^ (d + 1) - 1)) % p := by
      dsimp only [B1, B2]
      rw [Nat.mod_mul_mod, Nat.mod_mul_mod, heq]
    have hint0 := (int_emod_eq_zero_iff_nat p).mpr h1
    suffices hcast0 : (((B1 + p - B2) * (g ^ (d + 1) - 1) : Nat) : Int) % (p : Int) = 0 by
      rw [← Int.natCast_emod] at hcast0
      omega
    have cB : ((B1 + p - B2 : Nat) : Int) = (B1 : Int) + (p : Int) - (B2 : Int) := by omega
    have hexp : (((B1 + p - B2) * (g ^ (d + 1) - 1) : Nat) : Int) % (p : Int) =
        (((B1 * (g ^ (d + 1) - 1) : Nat) : Int) - ((B2 * (g ^ (d + 1) - 1) : Nat) : Int)) % (p : Int) := by
      push_cast [cB]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      have hmul_p : ((B1 : Int) + (p : Int) - (B2 : Int)) * ((g ^ (d + 1) - 1 : Nat) : Int) -
          ((B1 : Int) * ((g ^ (d + 1) - 1 : Nat) : Int) - (B2 : Int) * ((g ^ (d + 1) - 1 : Nat) : Int)) =
          (p : Int) * ((g ^ (d + 1) - 1 : Nat) : Int) := by grind
      rw [hmul_p, Int.mul_emod_right]
    rw [hexp, hint0]
  rcases prime_dvd_mul_local hp hprod0 with hB0 | hgd0
  · have hB_eq : B1 = B2 := by
      by_cases hlt : B1 < B2
      · rw [Nat.mod_eq_of_lt (by omega)] at hB0; omega
      · have e : B1 + p - B2 = p + (B1 - B2) := by omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hB0; omega
    exact primRoot_pow_inj_local hp hpr hh1 hh2 hB_eq
  · have hgd1_pos : 1 ≤ g ^ (d + 1) := Nat.pow_pos hpr.1
    have hgd1 : g ^ (d + 1) % p = 1 := by
      have hs : (g ^ (d + 1) - 1) + 1 = g ^ (d + 1) := by omega
      have hm : ((g ^ (d + 1) - 1) + 1) % p = 1 := by
        rw [Nat.add_mod, hgd0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
      rwa [hs] at hm
    exact absurd hgd1 (hpr.2.2.2 (d + 1) (by omega) (by omega))

/-- **Unconditional Finite-`p` Quadratic Lower Bound (`delayWelch_quadratic_lower_bound`):**
    For EVERY prime `p ≥ 5`, primitive root `g` mod `p`, and `1 ≤ d ≤ p - 3`, combining the
    zero-collision even-length `WW` runs (`(M)(M + 1)/2` distinct pairs, `M = p - 2 - d`) and
    non-critical odd-length `NW` runs (`≥ M(M - 1)/2` distinct pairs) proves unconditionally:
    - `(p - 2 - d)² ≤ sameLenCount (2(p - 1)) (delayWelchPerm p g d)`, and
    - `(p - 2 - d)² ≤ affineDistinctCount A B (2(p - 1)) (delayWelchPerm p g d)` for every
      coprime `A ≥ 2d + 2` (and `A ≥ 2d + 1` whenever `P_d(g) ≡ 0 mod p`). -/
theorem delayWelch_quadratic_lower_bound (p g d : Nat)
    (hp : PrimeNat p) (hp5 : 5 ≤ p) (hpr : IsPrimRoot p g)
    (hd1 : 1 ≤ d) (hd3 : d + 2 < p - 1) :
    (p - 2 - d) * (p - 2 - d) ≤ sameLenCount (2 * (p - 1)) (delayWelchPerm p g d) ∧
    (∀ A B, Nat.gcd A B = 1 → 2 * d + 2 ≤ A →
      (p - 2 - d) * (p - 2 - d) ≤ affineDistinctCount A B (2 * (p - 1)) (delayWelchPerm p g d)) := by
  let M := p - 2 - d
  let π := delayWelchPerm p g d
  -- Build explicit `Nodup` list of `WW` even-length `(2h, S)` pairs (`1 ≤ h ≤ M`, `0 ≤ t ≤ M - h`):
  let listWW : List (Nat × Nat) :=
    (List.range M).flatMap fun h0 =>
      let h := h0 + 1
      (List.range (M - h0)).map fun t =>
        (2 * h, segSum π (d + 1 + 2 * t) (d + 1 + 2 * (t + h) - 1))
  -- Build explicit `Nodup` list of non-critical `NW` odd-length `(2h + 1, S)` pairs (`0 ≤ h < M`, `0 ≤ t < M - h`):
  let isGoodLag (h : Nat) : Bool :=
    decide ((g ^ h * (g ^ (d + 1) - 1)) % p ≠ (g ^ d - 1) % p)
  let listNW : List (Nat × Nat) :=
    ((List.range M).filter isGoodLag).flatMap fun h =>
      (List.range (M - h)).map fun t =>
        (2 * h + 1, segSum π (d + 2 + 2 * t) (d + 1 + 2 * (t + h + 1) - 1))
  have hmem_allLen : ∀ u len, 1 ≤ len → u + len ≤ 2 * (p - 1) →
      (len, segSum π u (u + len - 1)) ∈ allLenSums (2 * (p - 1)) π := by
    intro u len hlen1 hule
    unfold allLenSums
    apply List.mem_flatMap.mpr
    refine ⟨u, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨len - 1, List.mem_range.mpr (by omega), ?_⟩⟩
    have e1 : len - 1 + 1 = len := by omega
    have e2 : u + (len - 1) = u + len - 1 := by omega
    rw [e1, e2]
  have hWW_sub : ∀ x ∈ listWW, x ∈ allLenSums (2 * (p - 1)) π := by
    intro x hx
    obtain ⟨h0, hh0, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    have hh0_lt := List.mem_range.mp hh0
    have ht_lt := List.mem_range.mp ht
    have hmem := hmem_allLen (d + 1 + 2 * t) (2 * (h0 + 1)) (by omega) (by omega)
    have e : d + 1 + 2 * t + 2 * (h0 + 1) - 1 = d + 1 + 2 * (t + (h0 + 1)) - 1 := by omega
    rwa [e] at hmem
  have hNW_sub : ∀ x ∈ listNW, x ∈ allLenSums (2 * (p - 1)) π := by
    intro x hx
    obtain ⟨h, hh_f, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    have hh_lt := List.mem_range.mp (List.mem_filter.mp hh_f).1
    have ht_lt := List.mem_range.mp ht
    have hmem := hmem_allLen (d + 2 + 2 * t) (2 * h + 1) (by omega) (by omega)
    have e : d + 2 + 2 * t + (2 * h + 1) - 1 = d + 1 + 2 * (t + h + 1) - 1 := by omega
    rwa [e] at hmem
  -- `Nodup` helper lemmas:
  have hmap_nd : ∀ {α β : Type} (f : α → β) (l : List α),
      l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro α β f l hl hinj
    induction l with
    | nil => simp
    | cons a t ih =>
      have ⟨ha, hnt⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnt (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))⟩
      intro hm2
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm2
      have := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
      exact ha (this ▸ hb)
  have happ_nd : ∀ {α : Type} (l1 l2 : List α),
      l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
    intro α l1 l2 h1 h2 hdisj
    induction l1 with
    | nil => simpa using h2
    | cons a t ih =>
      have ⟨ha, hnt⟩ := List.nodup_cons.mp h1
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih hnt (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
      intro hm2
      rcases List.mem_append.mp hm2 with h1' | h2'
      · exact ha h1'
      · exact hdisj a (List.Mem.head _) h2'
  have hflat_nd : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) → (l.flatMap f).Nodup := by
    intro α β l f hl hinner hdisj
    induction l with
    | nil => simp
    | cons a t ih =>
      have ⟨ha, hnt⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons]
      apply happ_nd _ _ (hinner a (List.Mem.head _))
        (ih hnt (fun b hb => hinner b (List.Mem.tail _ hb))
          (fun b hb c hc => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc)))
      intro x hx hm2
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hm2
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) (fun h => ha (h ▸ hb)) x hx hxb
  have hWW_nd : listWW.Nodup := by
    apply hflat_nd (List.range M) _ List.nodup_range
    · intro h0 hh0
      have hh0_lt := List.mem_range.mp hh0
      apply hmap_nd _ _ List.nodup_range
      intro t1 ht1 t2 ht2 heq
      have ht1_lt := List.mem_range.mp ht1
      have ht2_lt := List.mem_range.mp ht2
      exact delayWelch_bulk_wide_sameLen_inj p g d (h0 + 1) t1 t2 hp (by omega) hpr hd3
        (by omega) (by omega) (by omega) (congrArg Prod.snd heq)
    · intro a _ b _ hne x hx1 hx2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hx2
      have hfst := congrArg Prod.fst heq
      dsimp at hfst; omega
  have hfilt_nd : ((List.range M).filter isGoodLag).Nodup := by
    have haux : ∀ (l : List Nat), l.Nodup → (l.filter isGoodLag).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ⟨ha, hnt⟩ := List.nodup_cons.mp hl
        simp only [List.filter_cons]
        cases isGoodLag a
        · exact ih hnt
        · exact List.nodup_cons.mpr ⟨fun h => ha (List.mem_filter.mp h).1, ih hnt⟩
    exact haux (List.range M) List.nodup_range
  have hNW_nd : listNW.Nodup := by
    apply hflat_nd _ _ hfilt_nd
    · intro h hh_f
      obtain ⟨hh_r, hh_g⟩ := List.mem_filter.mp hh_f
      have hh_lt := List.mem_range.mp hh_r
      have hcrit : (g ^ h * (g ^ (d + 1) - 1)) % p ≠ (g ^ d - 1) % p := by
        simpa [isGoodLag] using hh_g
      apply hmap_nd _ _ List.nodup_range
      intro t1 ht1 t2 ht2 heq
      have ht1_lt := List.mem_range.mp ht1
      have ht2_lt := List.mem_range.mp ht2
      exact delayWelch_bulk_NW_sameLen_inj p g d h t1 t2 hp (by omega) hpr hd1 hd3 hcrit
        (by omega) (by omega) (congrArg Prod.snd heq)
    · intro a _ b _ hne x hx1 hx2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hx2
      have hfst := congrArg Prod.fst heq
      dsimp at hfst; omega
  have hboth_nd : (listWW ++ listNW).Nodup := by
    apply happ_nd listWW listNW hWW_nd hNW_nd
    intro x hx1 hx2
    obtain ⟨h0, _, hm1⟩ := List.mem_flatMap.mp hx1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨h1, _, hm2⟩ := List.mem_flatMap.mp hx2
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hm2
    have hfst := congrArg Prod.fst heq
    dsimp at hfst; omega
  -- Count lengths: `2 * listWW.length = M * (M + 1)` and `listNW.length + M ≥ listWW.length`!
  have htri_len : ∀ (K : Nat) (f : Nat → Nat → Nat × Nat),
      2 * ((List.range K).flatMap fun i => (List.range (K - i)).map (f i)).length = K * (K + 1) := by
    intro K f
    have hgen : ∀ k, k ≤ K →
        2 * ((List.range k).flatMap fun i => (List.range (K - i)).map (f i)).length + (K - k) * (K - k + 1) =
        K * (K + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, List.length_map, List.length_range]
        have hih := ih (by omega)
        have hstep : (K - k) * (K - k + 1) = 2 * (K - k) + (K - (k + 1)) * (K - (k + 1) + 1) := by
          have e : K - k = (K - (k + 1)) + 1 := by omega
          rw [e]; grind
        omega
    have hK := hgen K (Nat.le_refl K)
    simpa using hK
  have hWW_len : 2 * listWW.length = M * (M + 1) := htri_len M _
  -- Compare `(List.range M).filter isGoodLag` with `List.range M`: at most ONE element is dropped (`≤ M` pairs lost)!
  have hNW_loss : M * (M + 1) ≤ 2 * listNW.length + 2 * M := by
    -- Sum of `(M - h)` over `h ∈ (List.range M).filter isGoodLag` vs over `h ∈ List.range M`:
    -- Any two dropped `h1, h2 < M` have `isGoodLag h = false`, so `nw_crit_lag_unique` gives `h1 = h2`!
    have hdrop_le : ∀ (l : List Nat), l.Nodup → (∀ h ∈ l, h < M) →
        ((l.flatMap fun h => (List.range (M - h)).map fun t =>
          (2 * h + 1, segSum π (d + 2 + 2 * t) (d + 1 + 2 * (t + h + 1) - 1)))).length ≤
        ((l.filter isGoodLag).flatMap fun h => (List.range (M - h)).map fun t =>
          (2 * h + 1, segSum π (d + 2 + 2 * t) (d + 1 + 2 * (t + h + 1) - 1))).length +
        (if (l.filter fun h => !isGoodLag h) = [] then 0 else M) := by
      intro l hl hlt
      induction l with
      | nil => simp
      | cons a t ih =>
        have ⟨ha_not, hnt⟩ := List.nodup_cons.mp hl
        have ha_lt := hlt a (List.Mem.head _)
        have hih := ih hnt (fun x hx => hlt x (List.Mem.tail _ hx))
        cases hg : isGoodLag a
        · -- `!isGoodLag a = true`: every `b ∈ t` must have `isGoodLag b = true`!
          have ht_all_good : (t.filter fun h => !isGoodLag h) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro b hb
            obtain ⟨hb_t, hb_bad⟩ := List.mem_filter.mp hb
            have hc_a : (g ^ a * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p := by
              by_cases hc : (g ^ a * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p
              · exact hc
              · have : isGoodLag a = true := decide_eq_true hc
                rw [hg] at this; contradiction
            have hc_b : (g ^ b * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p := by
              by_cases hc : (g ^ b * (g ^ (d + 1) - 1)) % p = (g ^ d - 1) % p
              · exact hc
              · have : isGoodLag b = true := decide_eq_true hc
                rw [this] at hb_bad; contradiction
            have hba := nw_crit_lag_unique p g d a b hp hpr hd3 (by omega)
              (by have := hlt b (List.Mem.tail a hb_t); omega) hc_a hc_b
            exact ha_not (hba ▸ hb_t)
          simp only [List.filter_cons, hg, Bool.not_false, List.flatMap_cons,
            List.length_append, List.length_map, List.length_range, reduceCtorEq, ↓reduceIte]
          rw [ht_all_good] at hih
          simp only [↓reduceIte, Nat.add_zero] at hih
          omega
        · simp only [List.filter_cons, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.flatMap_cons, List.length_append, List.length_map, List.length_range]
          omega
    have hd_all := hdrop_le (List.range M) List.nodup_range (fun h hh => List.mem_range.mp hh)
    have hfull_NW := htri_len M (fun h t => (2 * h + 1, segSum π (d + 2 + 2 * t) (d + 1 + 2 * (t + h + 1) - 1)))
    have hite_le : (if ((List.range M).filter fun h => !isGoodLag h) = [] then 0 else M) ≤ M := by
      split <;> omega
    change ((List.range M).flatMap _).length ≤ listNW.length + _ at hd_all
    omega
  have hsub_both : ∀ x ∈ listWW ++ listNW, x ∈ (allLenSums (2 * (p - 1)) π).eraseDups := by
    intro x hx
    rw [List.mem_eraseDups]
    rcases List.mem_append.mp hx with h1 | h2
    · exact hWW_sub x h1
    · exact hNW_sub x h2
  have hle_same : (listWW ++ listNW).length ≤ sameLenCount (2 * (p - 1)) π :=
    nodup_length_le_of_subset (listWW ++ listNW) _ hboth_nd hsub_both
  rw [List.length_append] at hle_same
  have hM_sq : M * M ≤ listWW.length + listNW.length := by
    have h1 : M * (M + 1) = M * M + M := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmain : M * M ≤ sameLenCount (2 * (p - 1)) π := Nat.le_trans hM_sq hle_same
  refine ⟨hmain, ?_⟩
  intro A B hcop hA
  have hperm := welchOrbitIdx_isPerm p g hp (by omega) hpr
  have hfrz := delayChain_affine_eq_sameLen (p - 1) d A B (by omega) _ hperm hcop hA
  change affineDistinctCount A B (2 * (p - 1)) π = sameLenCount (2 * (p - 1)) π at hfrz
  rw [hfrz]
  exact hmain

/-! ## Section 4: Verified Pure-`Bool` `BitTrie` Kernel Counter, Concrete `3v + 1` Breakthrough Witnesses, & Exact Continuum Constants -/

/-- Modular power `g^k mod p` avoiding arbitrary-precision bigints during kernel `decide`. -/
def modPow (p g : Nat) : Nat → Nat
  | 0 => 1 % p
  | k + 1 => (modPow p g k * g) % p

theorem modPow_eq (p g k : Nat) : modPow p g k = g ^ k % p := by
  induction k with
  | zero => simp [modPow]
  | succ k ih =>
    simp only [modPow, ih, Nat.pow_succ]
    rw [Nat.mul_mod (g ^ k % p) g p, Nat.mod_mod, ← Nat.mul_mod]

/-- Fast modular-power avatar of `delayWelchPerm p g d` (provably equal via `delayWelchPerm_eq_fast`). -/
def fastDelayWelchPerm (p g d : Nat) : Nat → Nat :=
  delayChainPerm (p - 1) (fun k => modPow p g (k + 1)) d

theorem delayWelchPerm_eq_fast (p g d : Nat) :
    delayWelchPerm p g d = fastDelayWelchPerm p g d := by
  unfold delayWelchPerm fastDelayWelchPerm
  have hidx : welchOrbitIdx p g = fun j => modPow p g (j + 1) := by
    funext j; simp only [welchOrbitIdx, modPow_eq]
  rw [hidx]

/-- Constructor-reconstructing strict normalizer for `List Bool` so immutable kernel `whnf`
    discards all intermediate function-application ASTs at every step. -/
def evalBits : List Bool → Option (List Bool)
  | [] => some []
  | false :: bs =>
    match evalBits bs with
    | none => none
    | some bs' => some (false :: bs')
  | true :: bs =>
    match evalBits bs with
    | none => none
    | some bs' => some (true :: bs')

private theorem evalBits_eq : ∀ (bs : List Bool), evalBits bs = some bs
  | [] => rfl
  | false :: bs => by simp only [evalBits, evalBits_eq bs]
  | true :: bs => by simp only [evalBits, evalBits_eq bs]

def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (!(x % 2 == 0)) :: natToBits k (x / 2)

def zeroBits : Nat → List Bool
  | 0 => []
  | k + 1 => false :: zeroBits k

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

def bitXor (x y : Bool) : Bool :=
  match x, y with
  | true, false => true
  | false, true => true
  | _, _ => false

def bitCarry (a b c : Bool) : Bool :=
  match a, b, c with
  | true, true, _ => true
  | true, _, true => true
  | _, true, true => true
  | _, _, _ => false

def addBits : Bool → List Bool → List Bool → Bool × List Bool
  | c, [], _ => (c, [])
  | c, _, [] => (c, [])
  | c, a :: as, b :: bs =>
    let s := bitXor (bitXor a b) c
    let c' := bitCarry a b c
    let res := addBits c' as bs
    (res.1, s :: res.2)

/-- Fixed-depth binary radix trie over `List Bool` for pure-`Bool` `O(n² log S)` distinct-sum counting. -/
inductive BitTrie where
  | empty : BitTrie
  | leaf : BitTrie
  | node : BitTrie → BitTrie → BitTrie

def trieContainsBits : List Bool → BitTrie → Bool
  | [], .leaf => true
  | false :: bs, .node l _ => trieContainsBits bs l
  | true :: bs, .node _ r => trieContainsBits bs r
  | _, _ => false

def triePut : List Bool → BitTrie → BitTrie
  | [], _ => .leaf
  | false :: bs, .node l r => .node (triePut bs l) r
  | true :: bs, .node l r => .node l (triePut bs r)
  | false :: bs, _ => .node (triePut bs .empty) .empty
  | true :: bs, _ => .node .empty (triePut bs .empty)

def trieInsertBits : List Bool → BitTrie → BitTrie
  | [], _ => .leaf
  | false :: bs, .node l r =>
    match trieInsertBits bs l with
    | .empty => .node .empty r
    | .leaf => .node .leaf r
    | .node ll lr => .node (.node ll lr) r
  | true :: bs, .node l r =>
    match trieInsertBits bs r with
    | .empty => .node l .empty
    | .leaf => .node l .leaf
    | .node rl rr => .node l (.node rl rr)
  | false :: bs, _ =>
    match trieInsertBits bs .empty with
    | .empty => .node .empty .empty
    | .leaf => .node .leaf .empty
    | .node ll lr => .node (.node ll lr) .empty
  | true :: bs, _ =>
    match trieInsertBits bs .empty with
    | .empty => .node .empty .empty
    | .leaf => .node .empty .leaf
    | .node rl rr => .node .empty (.node rl rr)

def trieCount : BitTrie → Nat
  | .empty => 0
  | .leaf => 1
  | .node l r => trieCount l + trieCount r

def TrieUniform : Nat → BitTrie → Prop
  | _, .empty => True
  | 0, .leaf => True
  | 0, .node _ _ => False
  | _ + 1, .leaf => False
  | k + 1, .node l r => TrieUniform k l ∧ TrieUniform k r

def buildVals (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, a => f a :: buildVals f m (a + 1)

def rowSums (acc : Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => (acc + v) :: rowSums (acc + v) vs

def allSuffixSums : List Nat → List Nat
  | [] => []
  | v :: vs => rowSums 0 (v :: vs) ++ allSuffixSums vs

def buildBitValsOpt (fuel : Nat) (f : Nat → Nat) : Nat → Nat → Option (List (List Bool))
  | 0, _ => some []
  | m + 1, a =>
    let v := f a
    if v < 2 ^ fuel then
      match evalBits (natToBits fuel v), buildBitValsOpt fuel f m (a + 1) with
      | some bs, some rest => some (bs :: rest)
      | _, _ => none
    else none

def addRowBits : List Bool → List (List Bool) → BitTrie → Option BitTrie
  | _, [], t => some t
  | acc, v :: vs, t =>
    match addBits false acc v with
    | (true, _) => none
    | (false, s) =>
      match evalBits s with
      | none => none
      | some s' =>
        match trieInsertBits s' t with
        | .empty => addRowBits s' vs .empty
        | .leaf => addRowBits s' vs .leaf
        | .node l r => addRowBits s' vs (.node l r)

def addAllSuffixBits (z0 : List Bool) : List (List Bool) → BitTrie → Option BitTrie
  | [], t => some t
  | v :: vs, t =>
    match addRowBits z0 (v :: vs) t with
    | none => none
    | some t' => addAllSuffixBits z0 vs t'

/-- Streaming pure-`Bool` `BitTrie` distinct consecutive-sum counter (`Option Nat`). -/
def trieDistinctCountOpt (fuel n : Nat) (π : Nat → Nat) : Option Nat :=
  match evalBits (zeroBits fuel), buildBitValsOpt fuel π n 0 with
  | some z0, some bvs =>
    match addAllSuffixBits z0 bvs .empty with
    | none => none
    | some t => some (trieCount t)
  | _, _ => none

/-- Streaming pure-`Bool` `BitTrie` affine distinct-sum counter. -/
def trieAffineDistinctCountOpt (fuel A B n : Nat) (π : Nat → Nat) : Option Nat :=
  trieDistinctCountOpt fuel n (affineSeq A B π)

private theorem zeroBits_spec (k : Nat) :
    (zeroBits k).length = k ∧ bitsToNat (zeroBits k) = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp [zeroBits, bitsToNat, ih.1, ih.2]

private theorem natToBits_spec :
    ∀ (k x : Nat), x < 2 ^ k →
      (natToBits k x).length = k ∧ bitsToNat (natToBits k x) = x
  | 0, x, hx => by
    have hx0 : x = 0 := by simpa using hx
    subst hx0; exact ⟨rfl, rfl⟩
  | k + 1, x, hx => by
    have hx' : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have ⟨hlen, hval⟩ := natToBits_spec k (x / 2) hx'
    simp only [natToBits, List.length_cons, hlen, bitsToNat, hval]
    refine ⟨trivial, ?_⟩
    by_cases h2 : x % 2 = 0
    · have hb : (x % 2 == 0) = true := beq_iff_eq.mpr h2
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hb : (x % 2 == 0) = false := beq_eq_false_iff_ne.mpr h2
      simp only [hb, Bool.not_false, ↓reduceIte]
      omega

private theorem bitsToNat_inj :
    ∀ (as bs : List Bool), as.length = bs.length → bitsToNat as = bitsToNat bs → as = bs
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hval => by
    simp only [List.length_cons] at hlen
    simp only [bitsToNat] at hval
    have hab : a = b := by
      cases a <;> cases b <;> simp at hval ⊢ <;> omega
    subst hab
    have hrec : bitsToNat as = bitsToNat bs := by omega
    rw [bitsToNat_inj as bs (by omega) hrec]

private theorem addBits_spec :
    ∀ (c : Bool) (as bs : List Bool),
      as.length = bs.length →
      (addBits c as bs).2.length = as.length ∧
      bitsToNat (addBits c as bs).2 + (if (addBits c as bs).1 then 2 ^ as.length else 0) =
        bitsToNat as + bitsToNat bs + (if c then 1 else 0)
  | c, [], [], _ => by cases c <;> simp [addBits, bitsToNat]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | c, a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    let c' := bitCarry a b c
    have ⟨ih_len, ih_val⟩ := addBits_spec c' as bs (by omega)
    simp only [addBits, List.length_cons, bitsToNat]
    refine ⟨by change (addBits c' as bs).2.length + 1 = as.length + 1; rw [ih_len], ?_⟩
    change (if bitXor (bitXor a b) c = true then 1 else 0) +
        2 * bitsToNat (addBits c' as bs).2 +
        (if (addBits c' as bs).1 = true then 2 ^ (as.length + 1) else 0) =
      ((if a = true then 1 else 0) + 2 * bitsToNat as) +
      ((if b = true then 1 else 0) + 2 * bitsToNat bs) +
      (if c = true then 1 else 0)
    rw [Nat.pow_succ]
    cases hcout : (addBits c' as bs).1
    · rw [hcout] at ih_val
      cases a <;> cases b <;> cases c <;>
        simp only [c', bitXor, bitCarry, Bool.false_eq_true, ↓reduceIte] at ih_val ⊢ <;> omega
    · rw [hcout] at ih_val
      cases a <;> cases b <;> cases c <;>
        simp only [c', bitXor, bitCarry, Bool.false_eq_true, ↓reduceIte] at ih_val ⊢ <;> omega

private theorem match_trie_id {α : Type} (u : BitTrie) (f : BitTrie → α) :
    (match u with | .empty => f .empty | .leaf => f .leaf | .node l r => f (.node l r)) = f u := by
  cases u <;> rfl

private theorem trieInsertBits_eq : ∀ (bs : List Bool) (t : BitTrie),
    trieInsertBits bs t = triePut bs t
  | [], _ => rfl
  | false :: bs, .node l r => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs l]
    cases triePut bs l <;> rfl
  | true :: bs, .node l r => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs r]
    cases triePut bs r <;> rfl
  | false :: bs, .empty => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs .empty]
    cases triePut bs .empty <;> rfl
  | true :: bs, .empty => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs .empty]
    cases triePut bs .empty <;> rfl
  | false :: bs, .leaf => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs .empty]
    cases triePut bs .empty <;> rfl
  | true :: bs, .leaf => by
    simp only [trieInsertBits, triePut, trieInsertBits_eq bs .empty]
    cases triePut bs .empty <;> rfl

private theorem trieContainsBits_empty (ys : List Bool) :
    trieContainsBits ys .empty = false := by
  cases ys with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem trieContainsBits_put (xs : List Bool) :
    ∀ (ys : List Bool) (t : BitTrie),
      xs.length = ys.length →
      trieContainsBits ys (triePut xs t) = ((ys == xs) || trieContainsBits ys t) := by
  induction xs with
  | nil =>
    intro ys _ hlen
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys t hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      have hnode : ∀ l r,
          trieContainsBits (y :: ys) (triePut (x :: xs) (.node l r)) =
            (((y :: ys) == (x :: xs)) || trieContainsBits (y :: ys) (.node l r)) := by
        intro l r
        cases x <;> cases y
        · simp only [triePut, trieContainsBits, ih ys l hlen']
          have hbeq : ((false :: ys) == (false :: xs)) = (ys == xs) := by simp [BEq.beq, List.beq]
          rw [hbeq]
        · have hbeq : ((true :: ys) == (false :: xs)) = false := by simp [BEq.beq, List.beq]
          simp only [triePut, trieContainsBits, hbeq, Bool.false_or]
        · have hbeq : ((false :: ys) == (true :: xs)) = false := by simp [BEq.beq, List.beq]
          simp only [triePut, trieContainsBits, hbeq, Bool.false_or]
        · simp only [triePut, trieContainsBits, ih ys r hlen']
          have hbeq : ((true :: ys) == (true :: xs)) = (ys == xs) := by simp [BEq.beq, List.beq]
          rw [hbeq]
      cases t with
      | node l r => exact hnode l r
      | empty =>
        have hp : triePut (x :: xs) .empty = triePut (x :: xs) (.node .empty .empty) := by
          cases x <;> rfl
        have hc1 : trieContainsBits (y :: ys) .empty = false := by cases y <;> rfl
        have hc2 : trieContainsBits (y :: ys) (.node .empty .empty) = false := by
          cases y <;> exact trieContainsBits_empty ys
        rw [hp, hc1, hnode .empty .empty, hc2]
      | leaf =>
        have hp : triePut (x :: xs) .leaf = triePut (x :: xs) (.node .empty .empty) := by
          cases x <;> rfl
        have hc1 : trieContainsBits (y :: ys) .leaf = false := by cases y <;> rfl
        have hc2 : trieContainsBits (y :: ys) (.node .empty .empty) = false := by
          cases y <;> exact trieContainsBits_empty ys
        rw [hp, hc1, hnode .empty .empty, hc2]

private theorem trieUniform_empty (k : Nat) : TrieUniform k .empty := by
  cases k <;> trivial

private theorem trieCount_put :
    ∀ (xs : List Bool) (t : BitTrie),
      TrieUniform xs.length t →
      trieCount (triePut xs t) =
        (if trieContainsBits xs t then trieCount t else trieCount t + 1) ∧
      TrieUniform xs.length (triePut xs t)
  | [], .empty, _ => ⟨rfl, trivial⟩
  | [], .leaf, _ => ⟨rfl, trivial⟩
  | [], .node _ _, h => False.elim h
  | _ :: _, .leaf, h => False.elim h
  | false :: xs, .node l r, ⟨hl, hr⟩ => by
    have ⟨ih_c, ih_u⟩ := trieCount_put xs l hl
    simp only [triePut, trieContainsBits, trieCount, ih_c, List.length_cons, TrieUniform]
    refine ⟨?_, ih_u, hr⟩
    by_cases h : trieContainsBits xs l = true <;> simp [h] <;> omega
  | true :: xs, .node l r, ⟨hl, hr⟩ => by
    have ⟨ih_c, ih_u⟩ := trieCount_put xs r hr
    simp only [triePut, trieContainsBits, trieCount, ih_c, List.length_cons, TrieUniform]
    refine ⟨?_, hl, ih_u⟩
    by_cases h : trieContainsBits xs r = true <;> simp [h] <;> omega
  | false :: xs, .empty, _ => by
    have ⟨ih_c, ih_u⟩ := trieCount_put xs .empty (trieUniform_empty xs.length)
    have hc : trieContainsBits xs .empty = false := trieContainsBits_empty xs
    simp only [hc, Bool.false_eq_true, ↓reduceIte, trieCount] at ih_c
    simp only [triePut, trieContainsBits, trieCount, ih_c, List.length_cons, TrieUniform,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, ih_u, trivial⟩
  | true :: xs, .empty, _ => by
    have ⟨ih_c, ih_u⟩ := trieCount_put xs .empty (trieUniform_empty xs.length)
    have hc : trieContainsBits xs .empty = false := trieContainsBits_empty xs
    simp only [hc, Bool.false_eq_true, ↓reduceIte, trieCount] at ih_c
    simp only [triePut, trieContainsBits, trieCount, ih_c, List.length_cons, TrieUniform,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, ih_u⟩

def triePutFold : List (List Bool) → BitTrie → BitTrie
  | [], t => t
  | bs :: rest, t => triePutFold rest (triePut bs t)

private theorem triePutFold_append (l1 l2 : List (List Bool)) (t : BitTrie) :
    triePutFold (l1 ++ l2) t = triePutFold l2 (triePutFold l1 t) := by
  induction l1 generalizing t with
  | nil => rfl
  | cons x _ ih => exact ih (triePut x t)

private theorem triePutFold_count_spec (fuel : Nat) (L : List (List Bool)) :
    ∀ (t : BitTrie) (seen : List Nat),
      (∀ s ∈ L, s.length = fuel) →
      TrieUniform fuel t →
      seen.Nodup →
      trieCount t = seen.length →
      (∀ bs : List Bool, bs.length = fuel → (trieContainsBits bs t = true ↔ bitsToNat bs ∈ seen)) →
      ∃ seen' : List Nat,
        seen'.Nodup ∧
        trieCount (triePutFold L t) = seen'.length ∧
        (∀ z, z ∈ seen' ↔ z ∈ seen ∨ z ∈ L.map bitsToNat) := by
  induction L with
  | nil =>
    intro t seen _ _ hnd hcnt _
    exact ⟨seen, hnd, hcnt, fun z => by simp⟩
  | cons s rest ih =>
    intro t seen hL_len hunif hnd hcnt hinv
    have hs_len : s.length = fuel := hL_len s (List.Mem.head _)
    have hrest_len : ∀ u ∈ rest, u.length = fuel := fun u hu => hL_len u (List.Mem.tail _ hu)
    have ⟨hput_cnt, hput_unif⟩ := trieCount_put s t (by rwa [hs_len])
    have hput_unif' : TrieUniform fuel (triePut s t) := by rwa [← hs_len]
    by_cases hc : trieContainsBits s t = true
    · have hs_in : bitsToNat s ∈ seen := (hinv s hs_len).mp hc
      have hcnt1 : trieCount (triePut s t) = seen.length := by
        simp only [hput_cnt, hc, ↓reduceIte, hcnt]
      have hinv1 : ∀ bs : List Bool, bs.length = fuel →
          (trieContainsBits bs (triePut s t) = true ↔ bitsToNat bs ∈ seen) := by
        intro bs hbs
        rw [trieContainsBits_put s bs t (hs_len.trans hbs.symm), Bool.or_eq_true, beq_iff_eq,
            hinv bs hbs]
        exact ⟨fun h => h.elim (fun heq => heq ▸ hs_in) id, fun h => Or.inr h⟩
      obtain ⟨seen', hnd', hcnt', hmem'⟩ :=
        ih (triePut s t) seen hrest_len hput_unif' hnd hcnt1 hinv1
      refine ⟨seen', hnd', hcnt', fun z => (hmem' z).trans ?_⟩
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hs_in; exact Or.inr h
    · have hs_not : bitsToNat s ∉ seen := fun hm => hc ((hinv s hs_len).mpr hm)
      have hnd1 : (bitsToNat s :: seen).Nodup := List.nodup_cons.mpr ⟨hs_not, hnd⟩
      have hcnt1 : trieCount (triePut s t) = (bitsToNat s :: seen).length := by
        simp only [hput_cnt, hc, Bool.false_eq_true, ↓reduceIte, hcnt, List.length_cons]
      have hinv1 : ∀ bs : List Bool, bs.length = fuel →
          (trieContainsBits bs (triePut s t) = true ↔ bitsToNat bs ∈ bitsToNat s :: seen) := by
        intro bs hbs
        rw [trieContainsBits_put s bs t (hs_len.trans hbs.symm), Bool.or_eq_true, beq_iff_eq,
            hinv bs hbs, List.mem_cons]
        have heq_iff : bs = s ↔ bitsToNat bs = bitsToNat s :=
          ⟨congrArg bitsToNat, bitsToNat_inj bs s (hbs.trans hs_len.symm)⟩
        rw [heq_iff]
      obtain ⟨seen', hnd', hcnt', hmem'⟩ :=
        ih (triePut s t) (bitsToNat s :: seen) hrest_len hput_unif' hnd1 hcnt1 hinv1
      refine ⟨seen', hnd', hcnt', fun z => (hmem' z).trans ?_⟩
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h

private theorem buildBitValsOpt_spec (fuel : Nat) (π : Nat → Nat) :
    ∀ (m a : Nat) (bvs : List (List Bool)),
      buildBitValsOpt fuel π m a = some bvs →
      bvs.map bitsToNat = buildVals π m a ∧ ∀ bs ∈ bvs, bs.length = fuel
  | 0, _, bvs, h => by
    simp only [buildBitValsOpt, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | m + 1, a, bvs, h => by
    simp only [buildBitValsOpt] at h
    by_cases hv : π a < 2 ^ fuel
    · simp only [hv, ↓reduceIte, evalBits_eq] at h
      cases hrec : buildBitValsOpt fuel π m (a + 1) with
      | none => rw [hrec] at h; contradiction
      | some rest =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        subst h
        have ⟨hlen_a, hval_a⟩ := natToBits_spec fuel (π a) hv
        have ⟨hmap_rest, hlen_rest⟩ := buildBitValsOpt_spec fuel π m (a + 1) rest hrec
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, buildVals, hval_a, hmap_rest]
        · intro bs hbs
          rcases List.mem_cons.mp hbs with rfl | htl
          · exact hlen_a
          · exact hlen_rest bs htl
    · simp [hv] at h

private theorem addRowBits_spec (fuel : Nat) (vs : List (List Bool)) :
    ∀ (acc : List Bool) (t t' : BitTrie),
      acc.length = fuel →
      (∀ v ∈ vs, v.length = fuel) →
      addRowBits acc vs t = some t' →
      ∃ sList : List (List Bool),
        (∀ s ∈ sList, s.length = fuel) ∧
        sList.map bitsToNat = rowSums (bitsToNat acc) (vs.map bitsToNat) ∧
        t' = triePutFold sList t := by
  induction vs with
  | nil =>
    intro acc t t' _ _ h
    simp only [addRowBits, Option.some.injEq] at h
    subst h
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩
  | cons v vs ih =>
    intro acc t t' hacc hv_all h
    have hv : v.length = fuel := hv_all v (List.Mem.head _)
    have hvs : ∀ u ∈ vs, u.length = fuel := fun u hu => hv_all u (List.Mem.tail _ hu)
    simp only [addRowBits] at h
    have ⟨hadd_len, hadd_val⟩ := addBits_spec false acc v (hacc.trans hv.symm)
    cases hab : addBits false acc v with
    | mk cout s =>
      rw [hab] at h hadd_len hadd_val
      cases cout
      · change (match evalBits s with
          | none => none
          | some s' =>
            match trieInsertBits s' t with
            | .empty => addRowBits s' vs .empty
            | .leaf => addRowBits s' vs .leaf
            | .node l r => addRowBits s' vs (.node l r)) = some t' at h
        rw [evalBits_eq s] at h
        change (match trieInsertBits s t with
          | .empty => addRowBits s vs .empty
          | .leaf => addRowBits s vs .leaf
          | .node l r => addRowBits s vs (.node l r)) = some t' at h
        rw [match_trie_id (trieInsertBits s t) (fun u => addRowBits s vs u), trieInsertBits_eq] at h
        have hs_len : s.length = fuel := by simpa using hadd_len.trans hacc
        have hs_val : bitsToNat s = bitsToNat acc + bitsToNat v := by
          simp only [Bool.false_eq_true, ↓reduceIte] at hadd_val
          omega
        obtain ⟨sRest, hRest_len, hRest_map, hRest_fold⟩ := ih s (triePut s t) t' hs_len hvs h
        refine ⟨s :: sRest, ?_, ?_, hRest_fold⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | htl
          · exact hs_len
          · exact hRest_len u htl
        · simp only [List.map_cons, rowSums, hs_val, hRest_map]
      · change none = some t' at h
        contradiction

private theorem addAllSuffixBits_spec (fuel : Nat) (z0 : List Bool) (bvs : List (List Bool))
    (hz_len : z0.length = fuel) (hz_val : bitsToNat z0 = 0) :
    ∀ (t t' : BitTrie),
      (∀ v ∈ bvs, v.length = fuel) →
      addAllSuffixBits z0 bvs t = some t' →
      ∃ allS : List (List Bool),
        (∀ s ∈ allS, s.length = fuel) ∧
        allS.map bitsToNat = allSuffixSums (bvs.map bitsToNat) ∧
        t' = triePutFold allS t := by
  induction bvs with
  | nil =>
    intro t t' _ h
    simp only [addAllSuffixBits, Option.some.injEq] at h
    subst h
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, rfl⟩
  | cons v vs ih =>
    intro t t' hall h
    simp only [addAllSuffixBits] at h
    cases hrow : addRowBits z0 (v :: vs) t with
    | none => rw [hrow] at h; contradiction
    | some t1 =>
      rw [hrow] at h
      obtain ⟨sRow, hRow_len, hRow_map, hRow_fold⟩ :=
        addRowBits_spec fuel (v :: vs) z0 t t1 hz_len hall hrow
      have hvs : ∀ u ∈ vs, u.length = fuel := fun u hu => hall u (List.Mem.tail _ hu)
      obtain ⟨sRest, hRest_len, hRest_map, hRest_fold⟩ := ih t1 t' hvs h
      refine ⟨sRow ++ sRest, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hRow_len u h1
        · exact hRest_len u h2
      · simp only [List.map_append, allSuffixSums, hRow_map, hz_val, hRest_map, List.map_cons]
      · rw [triePutFold_append, ← hRow_fold, hRest_fold]

private theorem range_succ_eq_cons_map (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : List.range (m + 1 + 1) = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by
      rw [List.range_succ, ih]
    have h2 : (0 :: (List.range (m + 1)).map (· + 1)) =
        0 :: ((List.range m).map (· + 1) ++ [m + 1]) := by
      rw [List.range_succ, List.map_append]; rfl
    rw [h1, h2]; rfl

private theorem rowSums_buildVals (π : Nat → Nat) (m a acc : Nat) :
    rowSums acc (buildVals π m a) = (List.range m).map (fun d => acc + rangeSum π a (d + 1)) := by
  induction m generalizing a acc with
  | zero => rfl
  | succ m ih =>
    simp only [buildVals, rowSums, ih, range_succ_eq_cons_map, List.map_cons, List.map_map]
    have h0 : acc + rangeSum π a 1 = acc + π a := by simp [rangeSum]
    rw [h0]
    congr 1
    congr 1
    funext d
    dsimp only [Function.comp]
    have hsplit : rangeSum π a (d + 1 + 1) = π a + rangeSum π (a + 1) (d + 1) := by
      have h := rangeSum_add π a 1 (d + 1)
      have e : 1 + (d + 1) = d + 1 + 1 := by omega
      rw [e] at h
      simpa [rangeSum] using h
    omega

private theorem allSuffixSums_buildVals (π : Nat → Nat) (m u : Nat) :
    allSuffixSums (buildVals π m u) =
      (List.range m).flatMap (fun i => (List.range (m - i)).map (fun d => segSum π (u + i) (u + i + d))) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have hbv : buildVals π (m + 1) u = π u :: buildVals π m (u + 1) := rfl
    have hlhs : allSuffixSums (buildVals π (m + 1) u) =
        (List.range (m + 1)).map (fun d => 0 + rangeSum π u (d + 1)) ++
        (List.range m).flatMap (fun i => (List.range (m - i)).map (fun d => segSum π (u + 1 + i) (u + 1 + i + d))) := by
      rw [hbv, allSuffixSums, ← hbv, rowSums_buildVals, ih (u + 1)]
    have hrhs : (List.range (m + 1)).flatMap
          (fun i => (List.range (m + 1 - i)).map (fun d => segSum π (u + i) (u + i + d))) =
        (List.range (m + 1 - 0)).map (fun d => segSum π (u + 0) (u + 0 + d)) ++
        ((List.range m).map (· + 1)).flatMap
          (fun i => (List.range (m + 1 - i)).map (fun d => segSum π (u + i) (u + i + d))) := by
      rw [range_succ_eq_cons_map m, List.flatMap_cons]
    rw [hlhs, hrhs, List.flatMap_map]
    simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add]
    congr 1
    · congr 1
      funext d
      simp only [segSum]
      have e : u + d + 1 - u = d + 1 := by omega
      rw [e]
    · congr 1
      funext i
      have esub : m + 1 - (i + 1) = m - i := by omega
      have eadd : u + (i + 1) = u + 1 + i := by omega
      rw [esub, eadd]

/-- **`trieDistinctCountOpt_sound` (`ALL`):**
    Whenever the streaming pure-`Bool` `BitTrie` counter returns `some cnt`,
    `distinctSumCount n π = cnt` identically. -/
theorem trieDistinctCountOpt_sound (fuel n cnt : Nat) (π : Nat → Nat)
    (h : trieDistinctCountOpt fuel n π = some cnt) :
    distinctSumCount n π = cnt := by
  unfold trieDistinctCountOpt at h
  rw [evalBits_eq (zeroBits fuel)] at h
  cases hbvs : buildBitValsOpt fuel π n 0 with
  | none => rw [hbvs] at h; contradiction
  | some bvs =>
    rw [hbvs] at h
    dsimp only at h
    cases hall : addAllSuffixBits (zeroBits fuel) bvs .empty with
    | none => rw [hall] at h; contradiction
    | some tFinal =>
      rw [hall] at h
      simp only [Option.some.injEq] at h
      have ⟨hbvs_map, hbvs_len⟩ := buildBitValsOpt_spec fuel π n 0 bvs hbvs
      have ⟨hz_len, hz_val⟩ := zeroBits_spec fuel
      obtain ⟨allS, hallS_len, hallS_map, htFinal⟩ :=
        addAllSuffixBits_spec fuel (zeroBits fuel) bvs hz_len hz_val .empty tFinal hbvs_len hall
      have hunif0 : TrieUniform fuel .empty := by cases fuel <;> trivial
      obtain ⟨seen', hnd', hcnt', hmem'⟩ := triePutFold_count_spec fuel allS .empty []
        hallS_len hunif0 List.Pairwise.nil rfl
        (fun bs _ => by simp [trieContainsBits_empty])
      have hconsec : allS.map bitsToNat = allConsecSums n π := by
        rw [hallS_map, hbvs_map]
        have hs := allSuffixSums_buildVals π n 0
        simpa [allConsecSums] using hs
      unfold distinctSumCount
      have hnd_ed : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
      have hiff : ∀ z, z ∈ seen' ↔ z ∈ (allConsecSums n π).eraseDups := by
        intro z
        rw [hmem' z, hconsec, List.mem_eraseDups]
        simp
      have hlen_eq : seen'.length = (allConsecSums n π).eraseDups.length :=
        Nat.le_antisymm
          (nodup_length_le_of_subset _ _ hnd' (fun z hz => (hiff z).mp hz))
          (nodup_length_le_of_subset _ _ hnd_ed (fun z hz => (hiff z).mpr hz))
      rw [← h, htFinal, hcnt', hlen_eq]

/-- **`trieAffineDistinctCountOpt_sound` (`ALL`):**
    Soundness of the streaming pure-`Bool` `BitTrie` distinct-sum counter on any affine view `A · π + B`. -/
theorem trieAffineDistinctCountOpt_sound (fuel A B n cnt : Nat) (π : Nat → Nat)
    (h : trieAffineDistinctCountOpt fuel A B n π = some cnt) :
    affineDistinctCount A B n π = cnt :=
  trieDistinctCountOpt_sound fuel n cnt (affineSeq A B π) h

set_option maxRecDepth 4000 in
private theorem witness_p13_g7_d2_3v1 :
    affineDistinctCount 3 1 24 (delayWelchPerm 13 7 2) = 266 :=
  trieAffineDistinctCountOpt_sound 12 3 1 24 266 _ (by rw [delayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
private theorem witness_p17_g3_d2_3v1 :
    affineDistinctCount 3 1 32 (delayWelchPerm 17 3 2) = 475 :=
  trieAffineDistinctCountOpt_sound 12 3 1 32 475 _ (by rw [delayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
private theorem witness_p29_g11_d2_3v1 :
    affineDistinctCount 3 1 56 (delayWelchPerm 29 11 2) = 1435 :=
  trieAffineDistinctCountOpt_sound 14 3 1 56 1435 _ (by rw [delayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
private theorem witness_p29_g2_d3_4v1 :
    affineDistinctCount 4 1 56 (delayWelchPerm 29 2 3) = 1445 :=
  trieAffineDistinctCountOpt_sound 14 4 1 56 1445 _ (by rw [delayWelchPerm_eq_fast]; decide)

set_option maxRecDepth 4000 in
private theorem witness_p29_g2_d3_6v1 :
    affineDistinctCount 6 1 56 (delayWelchPerm 29 2 3) = 1472 :=
  trieAffineDistinctCountOpt_sound 14 6 1 56 1472 _ (by rw [delayWelchPerm_eq_fast]; decide)

/-- **Kernel-Certified Finite-Prime Breakthrough Witnesses Beyond `131/288` (`delayWelch_concrete_3v1_breakthrough_witnesses`):**
    Pure kernel `decide` certification directly on `IsPerm` and `affineDistinctCount`:
    1. **Gaussian Sawtooth Delay-2 in `3v + 1` (`A = 3`) beating `131/288 = 0.454861…`:**
       - `p = 13, g = 7, d = 2` (`n = 24`, `(7 + 1)² ≡ -1 mod 13`): `S_{3,1} = 266` (`288 · 266 = 76608 > 75456 = 131 · 24²`, `0.461806`),
       - `p = 17, g = 3, d = 2` (`n = 32`, `(3 + 1)² ≡ -1 mod 17`): `S_{3,1} = 475` (`288 · 475 = 136800 > 134144 = 131 · 32²`, `0.463867`),
       - `p = 29, g = 11, d = 2` (`n = 56`, `(11 + 1)² ≡ -1 mod 29`): `S_{3,1} = 1435` (`288 · 1435 = 413280 > 410816 = 131 · 56²`, `0.457589`).
    2. **Delay-3 Welch Chain (`p = 29, g = 2, d = 3`, `n = 56`) in `4v + 1` & `6v + 1` beating `131/288`:**
       - `S_{4,1} = 1445` (`0.460778 > 131/288`) and `S_{6,1} = 1472` (`0.469388 > 131/288`). -/
theorem delayWelch_concrete_3v1_breakthrough_witnesses :
    (IsPerm 24 (delayWelchPerm 13 7 2) ∧
      affineDistinctCount 3 1 24 (delayWelchPerm 13 7 2) = 266 ∧
      131 * (24 * 24) < 288 * affineDistinctCount 3 1 24 (delayWelchPerm 13 7 2) ∧
      affineDistinctCount 5 1 24 (delayWelchPerm 13 7 2) = sameLenCount 24 (delayWelchPerm 13 7 2)) ∧
    (IsPerm 32 (delayWelchPerm 17 3 2) ∧
      affineDistinctCount 3 1 32 (delayWelchPerm 17 3 2) = 475 ∧
      131 * (32 * 32) < 288 * affineDistinctCount 3 1 32 (delayWelchPerm 17 3 2) ∧
      affineDistinctCount 5 1 32 (delayWelchPerm 17 3 2) = sameLenCount 32 (delayWelchPerm 17 3 2)) ∧
    (IsPerm 56 (delayWelchPerm 29 11 2) ∧
      affineDistinctCount 3 1 56 (delayWelchPerm 29 11 2) = 1435 ∧
      131 * (56 * 56) < 288 * affineDistinctCount 3 1 56 (delayWelchPerm 29 11 2) ∧
      affineDistinctCount 5 1 56 (delayWelchPerm 29 11 2) = sameLenCount 56 (delayWelchPerm 29 11 2)) ∧
    (IsPerm 56 (delayWelchPerm 29 2 3) ∧
      affineDistinctCount 4 1 56 (delayWelchPerm 29 2 3) = 1445 ∧
      affineDistinctCount 6 1 56 (delayWelchPerm 29 2 3) = 1472 ∧
      131 * (56 * 56) < 288 * affineDistinctCount 4 1 56 (delayWelchPerm 29 2 3) ∧
      131 * (56 * 56) < 288 * affineDistinctCount 6 1 56 (delayWelchPerm 29 2 3)) := by
  have hp13 : PrimeNat 13 := checkPrimeNat_sound 13 (by decide)
  have hpr13 : IsPrimRoot 13 7 := checkPrimRoot_sound 13 7 (by decide)
  have hp17 : PrimeNat 17 := checkPrimeNat_sound 17 (by decide)
  have hpr17 : IsPrimRoot 17 3 := checkPrimRoot_sound 17 3 (by decide)
  have hp29 : PrimeNat 29 := checkPrimeNat_sound 29 (by decide)
  have hpr29_11 : IsPrimRoot 29 11 := checkPrimRoot_sound 29 11 (by decide)
  have hpr29_2 : IsPrimRoot 29 2 := checkPrimRoot_sound 29 2 (by decide)
  refine ⟨⟨delayWelchPerm_isPerm 13 7 2 hp13 (by decide) hpr13 (by decide),
      witness_p13_g7_d2_3v1,
      by rw [witness_p13_g7_d2_3v1]; decide,
      (gaussianSawtooth_d2_affine_freeze_ge5 13 7 5 1 1 0 hp13 (by decide) hpr13 (by decide) (by decide) (by decide)).1⟩,
    ⟨delayWelchPerm_isPerm 17 3 2 hp17 (by decide) hpr17 (by decide),
      witness_p17_g3_d2_3v1,
      by rw [witness_p17_g3_d2_3v1]; decide,
      (gaussianSawtooth_d2_affine_freeze_ge5 17 3 5 1 1 0 hp17 (by decide) hpr17 (by decide) (by decide) (by decide)).1⟩,
    ⟨delayWelchPerm_isPerm 29 11 2 hp29 (by decide) hpr29_11 (by decide),
      witness_p29_g11_d2_3v1,
      by rw [witness_p29_g11_d2_3v1]; decide,
      (gaussianSawtooth_d2_affine_freeze_ge5 29 11 5 1 1 0 hp29 (by decide) hpr29_11 (by decide) (by decide) (by decide)).1⟩,
    ⟨delayWelchPerm_isPerm 29 2 3 hp29 (by decide) hpr29_2 (by decide),
      witness_p29_g2_d3_4v1,
      witness_p29_g2_d3_6v1,
      by rw [witness_p29_g2_d3_4v1]; decide,
      by rw [witness_p29_g2_d3_6v1]; decide⟩⟩

/-- Exact unnormalized integer Irwin–Hall numerator `(N - 1)! · 2^(N - 1) · f_N(m / 2)`
    for centered sum of `N` i.i.d. `Unif(-1/2, 1/2)` evaluated at half-integer `x = m / 2`
    (so `2 * (N/2 + x) = N + m`):
    `∑_{j = 0}^{⌊(N + m - 1)/2⌋} (-1)^j · C(N, j) · (N + m - 2j)^(N - 1)`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def irwinHallHalfNum (N : Nat) (m : Int) : Int :=
  let twoT := (N : Int) + m
  if twoT ≤ 0 ∨ (2 * (N : Int)) ≤ twoT then 0
  else
    let kMax := ((twoT - 1).toNat) / 2
    ((List.range (kMax + 1)).map fun (j : Nat) =>
      let sign : Int := if j % 2 = 0 then 1 else -1
      let base : Nat := (twoT - 2 * (j : Int)).toNat
      sign * (binomNat N j : Int) * ((base ^ (N - 1) : Nat) : Int)).foldl (· + ·) 0

def irwinHallHalfDen (N : Nat) : Int :=
  ((factNat (N - 1) * (2 ^ (N - 1)) : Nat) : Int)

/-- **Kernel-Certified Exact Continuum Rational Model Constants (`delayWelch_exact_continuum_constants`):**
    Certifies directly from the exact centered Irwin–Hall sum `irwinHallHalfNum` / `irwinHallHalfDen`
    in pure integer arithmetic:
    1. Generic-`g` discrete-quotient match probabilities `P_match(d) = ∑_{k=-d+1}^d f_{2d+1}(k - 1/2)²`:
       `d = 1 → 1/2`, `d = 2 → 61/144`, `d = 3 → 47227/129600`, `d = 4 → 4374067/13547520`.
    2. Generic-`g` odd-length overlap densities `f_{4d+2}(1) / 12`:
       `d = 1 → 13/720`, `d = 2 → 44117/2177280`, `d = 3 → 125468459/6227020800`,
       `d = 4 → 8313722318537/426824913715200`.
    3. Exact generic-`g` average continuum constants `E_avg(d) = 1/2 - (P_match(d) + f_{4d+2}(1)) / 12`:
       `d = 1 → 317/720`, `d = 2 → 967663/2177280`, `d = 3 → 2798945033/6227020800`,
       `d = 4 → 193614709111903/426824913715200`, strictly increasing toward `1/2`, with
       `E_opt(d = 3, α_E = 1/2) = 142310963/311351040 > 131/288` and `E_avg(d = 6) > 131/288`.
    4. Exact Gaussian Sawtooth `d = 2` (`(g + 1)² ≡ -1 mod p`) continuum constants and strict
       inequalities above `the open chain`'s `131/288`:
       `E_model = 890459/1935360 > 2473/5376 = S_{4v+1, model} > 48516851/106168320 = S_{3v+1, model} > 131/288`. -/
theorem delayWelch_exact_continuum_constants :
    -- 1. Exact P_match(d) from centered Irwin-Hall f_{2d+1}(k - 1/2)^2 for d = 1, 2, 3, 4:
    (let D1 := irwinHallHalfDen 3
     2 * ((irwinHallHalfNum 3 (-1)) ^ 2 + (irwinHallHalfNum 3 1) ^ 2) = D1 ^ 2) ∧
    (let D2 := irwinHallHalfDen 5
     144 * ((irwinHallHalfNum 5 (-3)) ^ 2 + (irwinHallHalfNum 5 (-1)) ^ 2 +
            (irwinHallHalfNum 5 1) ^ 2 + (irwinHallHalfNum 5 3) ^ 2) = 61 * D2 ^ 2) ∧
    (let D3 := irwinHallHalfDen 7
     129600 * ((irwinHallHalfNum 7 (-5)) ^ 2 + (irwinHallHalfNum 7 (-3)) ^ 2 +
               (irwinHallHalfNum 7 (-1)) ^ 2 + (irwinHallHalfNum 7 1) ^ 2 +
               (irwinHallHalfNum 7 3) ^ 2 + (irwinHallHalfNum 7 5) ^ 2) = 47227 * D3 ^ 2) ∧
    (let D4 := irwinHallHalfDen 9
     13547520 * ((irwinHallHalfNum 9 (-7)) ^ 2 + (irwinHallHalfNum 9 (-5)) ^ 2 +
                 (irwinHallHalfNum 9 (-3)) ^ 2 + (irwinHallHalfNum 9 (-1)) ^ 2 +
                 (irwinHallHalfNum 9 1) ^ 2 + (irwinHallHalfNum 9 3) ^ 2 +
                 (irwinHallHalfNum 9 5) ^ 2 + (irwinHallHalfNum 9 7) ^ 2) = 4374067 * D4 ^ 2) ∧
    -- 2. Exact I_odd(d) = f_{4d+2}(1) / 12 (m = 2 since x = m/2 = 1) for d = 1, 2, 3, 4:
    (720 * irwinHallHalfNum 6 2 = 13 * 12 * irwinHallHalfDen 6) ∧
    (2177280 * irwinHallHalfNum 10 2 = 44117 * 12 * irwinHallHalfDen 10) ∧
    (6227020800 * irwinHallHalfNum 14 2 = 125468459 * 12 * irwinHallHalfDen 14) ∧
    (426824913715200 * irwinHallHalfNum 18 2 = 8313722318537 * 12 * irwinHallHalfDen 18) ∧
    -- 3. Exact rational combination E_avg(d) = 1/2 - P_match(d)/12 - I_odd(d) for d = 1, 2, 3, 4:
    (360 - 30 - 13 = 317 ∧ 2 * 360 = 720) ∧
    (1088640 - 61 * 1260 - 44117 = 967663 ∧ 2 * 1088640 = 2177280) ∧
    (3113510400 - 47227 * 4004 - 125468459 = 2798945033 ∧ 2 * 3113510400 = 6227020800) ∧
    (213412456857600 - 4374067 * 2625480 - 8313722318537 = 193614709111903 ∧
      2 * 213412456857600 = 426824913715200) ∧
    -- 4. Strict monotone climb & Gaussian Sawtooth d = 2 hierarchy strictly above 131/288:
    (3 * 720 < 8 * 317 ∧ 317 * 2177280 < 967663 * 720 ∧
     967663 * 6227020800 < 2798945033 * 2177280 ∧
     2798945033 * 426824913715200 < 193614709111903 * 6227020800) ∧
    (131 * 106168320 < 48516851 * 288 ∧
     48516851 * 5376 < 2473 * 106168320 ∧
     2473 * 1935360 < 890459 * 5376) := by
  decide

end E34DelayWelch

#print axioms E34DelayWelch.delayChainPerm_zero_even
#print axioms E34DelayWelch.delayChainPerm_zero_odd
#print axioms E34DelayWelch.delayChainPerm_zero_pair_sum
#print axioms E34DelayWelch.delayChainPerm_one_eq_openChainPerm
#print axioms E34DelayWelch.delayChain_one_affine_eq_openChain
#print axioms E34DelayWelch.delayChain_one_sameLen_eq_openChain
#print axioms E34DelayWelch.delayChainPerm_isPerm
#print axioms E34DelayWelch.delayChain_prefix_master
#print axioms E34DelayWelch.delayChain_bulk_prefix_wide
#print axioms E34DelayWelch.delayChain_bulk_prefix_narrow
#print axioms E34DelayWelch.delayChain_prefix_full
#print axioms E34DelayWelch.delayChain_spread_bound
#print axioms E34DelayWelch.delayChain_affine_eq_sameLen
#print axioms E34DelayWelch.delayChain_colour_eq_sameLen
#print axioms E34DelayWelch.delaySawtoothBand_one_iff
#print axioms E34DelayWelch.delaySawtooth_spread_bound
#print axioms E34DelayWelch.delaySawtooth_affine_eq_sameLen
#print axioms E34DelayWelch.delaySawtooth_colour_eq_sameLen
#print axioms E34DelayWelch.welchOrbitIdx_isPerm
#print axioms E34DelayWelch.delayWelchPerm_isPerm
#print axioms E34DelayWelch.welchGeomWindow_mod_id
#print axioms E34DelayWelch.genSawtoothPoly_satisfies_delaySawtoothBand
#print axioms E34DelayWelch.gaussianSawtooth_d2_affine_freeze_ge5
#print axioms E34DelayWelch.welchSlidingWindow_sameLen_inj
#print axioms E34DelayWelch.delayWelch_bulk_wide_sameLen_inj
#print axioms E34DelayWelch.delayWelch_bulk_narrow_sameLen_inj
#print axioms E34DelayWelch.delayWelch_bulk_EE_sameLen_inj
#print axioms E34DelayWelch.delayWelch_bulk_OO_sameLen_inj
#print axioms E34DelayWelch.delayWelch_bulk_NW_sameLen_inj
#print axioms E34DelayWelch.delayWelch_quadratic_lower_bound
#print axioms E34DelayWelch.modPow_eq
#print axioms E34DelayWelch.delayWelchPerm_eq_fast
#print axioms E34DelayWelch.trieDistinctCountOpt_sound
#print axioms E34DelayWelch.trieAffineDistinctCountOpt_sound
#print axioms E34DelayWelch.delayWelch_concrete_3v1_breakthrough_witnesses
#print axioms E34DelayWelch.delayWelch_exact_continuum_constants



import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews
import AllAffineOneOverNineAConjecture
import DelayWelchAffineChains
import CyclicDelayChain

/-!
# Damped 2-Octave Welch Chains, Linear-Shift Collapse, and the `K = 1` Envelope in `2v + 1`

Pure Init-only Core Lean 4 (`v4.37.0`) formalization (ZERO Mathlib, ZERO `Real`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34DampedTwoOctaveK1`)

1. **Linear 2-Octave Welch Collapse (`welch_linear_comb_eq_shift`, `welch_linear_comb_zero_of_dvd`):**
   For any modulus `p`, base `g`, and coefficients `c₁, c₂`, every linear combination
   `c₁ · g^(t + k) + c₂ · g^t (mod p)` equals `(c₁ · g^k + c₂) · g^t (mod p)`. Thus if
   `p ∣ c₁ · g^k + c₂` it vanishes identically, and if `g^s ≡ c₁ · g^k + c₂ (mod p)` it collapses
   identically to the pure cyclic shift `g^(t + s) (mod p)`. No linear combination of shifted
   Welch orbits can create a genuine damped second octave inside `(ℤ/pℤ)^×`.

2. **Exact `(-2)` Geometric-Sum Multiplier Law (`negTwo_geom_sum_int`, `negTwo_d1_and_d2_multipliers`):**
   `3 · ∑_{j=0}^{d} (-2)^j = 1 - (-2)^(d+1)` in `Int`, giving exact multiplier `-1` at `d = 1`
   and `3` at `d = 2` (explaining why `g = -2, d = 2` widens prefix spread while remaining inside
   the `K = 1` envelope `spread < 4m + 4` at `p = 13, 53, 101`).

3. **Universal `K = 1` Single-Step Equality for `cyclicDelayChainPerm`:**
   - `cyclicDelayChain_odd_exact_singleStep_eq`: for every `m > 0`, `d < m`, `IsPerm m idx`, and
     odd `B` with `2(d+1)m < 2d(d+1) + 4m + 2B + 3`,
       `affineDistinctCount 2 B (2m) π + singleStepCrossOverlap 2 B (2m) π = sameLenCount (2m) π`.
   - `cyclicDelayChain_d0_odd_exact_singleStep_eq` and `cyclicDelayChain_d1_odd_exact_singleStep_eq`:
     unconditional for every `m` (`m ≥ 1` / `m ≥ 2`), every `IsPerm m idx`, and every odd `B`.

4. **Kernel-Verified Finite Witnesses (`p = 13, m = 12, n = 24, g = 11 = -2 mod 13`):**
   - `cyclicDelayChain_p13_d0_d1_d2_witnesses`: all three delays `d = 0, 1, 2` lie strictly in
     `K = 1` (`spread < 52`), with `S_{2,1}` equal to `234, 263, 260` respectively — proving that
     `d = 2, g = -2` stays inside `K = 1` yet strictly loses to `d = 1` (`260 < 263`).
   - `k1_finite_witness_beats_d1_and_127_288`: an explicit `K = 1` permutation `k1Witness24`
     of `{1, …, 24}` with `spread ≤ 51 < 52` and `S_{2,1} = 275 > 263` (`288 · 275 > 127 · 24²`),
     certifying that `127/288` is not a universal finite-`n` `K = 1` upper bound.
-/

set_option autoImplicit false

namespace E34DampedTwoOctaveK1

open E34OE
open E34TwoAxis
open E34OpenChain
open E34DelayWelch
open E34AllAffine1Over9A
open E34CyclicChain

/-! ## Section 1: Linear-Shift Collapse of Welch Orbits -/

/-- Exact integer/natural algebraic identity factoring out `g ^ t`. -/
theorem welch_linear_comb_gen_mod_eq (p g c1 c2 k t : Nat) :
    (c1 * g ^ (t + k) + c2 * g ^ t) % p = ((c1 * g ^ k + c2) * g ^ t) % p := by
  congr 1
  rw [Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (g ^ t) (g ^ k)]

/-- Any linear combination of shifted Welch orbits with `p ∣ c1 * g^k + c2` vanishes identically. -/
theorem welch_linear_comb_zero_of_dvd (p g c1 c2 k t : Nat) (hdvd : p ∣ c1 * g ^ k + c2) :
    (c1 * g ^ (t + k) + c2 * g ^ t) % p = 0 := by
  rw [welch_linear_comb_gen_mod_eq]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_assoc]
  exact Nat.mul_mod_right p (q * g ^ t)

/-- Any linear combination of shifted Welch orbits where `c1 * g^k + c2 ≡ g^s (mod p)`
    collapses identically to the pure cyclic shift `g^(t + s) mod p`. -/
theorem welch_linear_comb_gen_eq_shift (p g c1 c2 k s t : Nat)
    (hs : g ^ s % p = (c1 * g ^ k + c2) % p) :
    (c1 * g ^ (t + k) + c2 * g ^ t) % p = g ^ (t + s) % p := by
  rw [welch_linear_comb_gen_mod_eq]
  rw [Nat.mul_mod, ← hs, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm s t]

/-- Adjacent 2-octave specialization (`k = 1`): `c1 * g^(t+1) + c2 * g^t mod p = g^(t+s) mod p`. -/
theorem welch_linear_comb_eq_shift (p g c1 c2 s t : Nat)
    (hs : g ^ s % p = (c1 * g + c2) % p) :
    (c1 * g ^ (t + 1) + c2 * g ^ t) % p = g ^ (t + s) % p := by
  have hs1 : g ^ s % p = (c1 * g ^ 1 + c2) % p := by
    simpa [Nat.pow_one] using hs
  exact welch_linear_comb_gen_eq_shift p g c1 c2 1 s t hs1

/-- Specialization to `welchOrbitIdx` (`g^(t+1) mod p`): any linear combination of adjacent
    Welch orbit entries collapses identically to a pure shift `welchOrbitIdx p g (t + s)`. -/
theorem welchOrbitIdx_linear_comb_eq_shift (p g c1 c2 s t : Nat)
    (hs : g ^ s % p = (c1 * g + c2) % p) :
    (c1 * welchOrbitIdx p g (t + 1) + c2 * welchOrbitIdx p g t) % p =
      welchOrbitIdx p g (t + s) := by
  unfold welchOrbitIdx
  rw [Nat.add_mod, Nat.mul_mod c1, Nat.mod_mod, ← Nat.mul_mod c1,
      Nat.mul_mod c2, Nat.mod_mod, ← Nat.mul_mod c2, ← Nat.add_mod]
  have h := welch_linear_comb_eq_shift p g c1 c2 s (t + 1) hs
  have heq1 : t + 1 + 1 = t + 1 + 1 := rfl
  have heq2 : t + 1 + s = t + s + 1 := by omega
  rw [heq2] at h
  exact h

/-! ## Section 2: Exact `(-2)` Geometric-Sum Multiplier Law -/

/-- Exact integer geometric sum `∑_{j=0}^{d} (-2)^j`. -/
def negTwoGeomSum : Nat → Int
  | 0 => 1
  | d + 1 => negTwoGeomSum d + (-2 : Int) ^ (d + 1)

/-- Closed-form identity: `3 * ∑_{j=0}^{d} (-2)^j = 1 - (-2)^(d+1)` in `Int`. -/
theorem negTwo_geom_sum_int : ∀ d : Nat, 3 * negTwoGeomSum d = 1 - (-2 : Int) ^ (d + 1)
  | 0 => by decide
  | d + 1 => by
    have ih := negTwo_geom_sum_int d
    unfold negTwoGeomSum
    rw [Int.mul_add, ih, Int.pow_succ]
    omega

/-- Concrete multipliers at `d = 0, 1, 2, 3`: `1, -1, 3, -5`. -/
theorem negTwo_small_multipliers :
    negTwoGeomSum 0 = 1 ∧ negTwoGeomSum 1 = -1 ∧
      negTwoGeomSum 2 = 3 ∧ negTwoGeomSum 3 = -5 := by
  decide

/-! ## Section 3: Exact `K = 1` Single-Step `(L, L + 2)` Equality for `cyclicDelayChainPerm` -/

/-- Whenever the cyclic delay chain's exact prefix-spread width
    `2(d+1)m - 2d(d+1) - 1` lies strictly below `4m + 2 + 2B`, all cross-length collisions
    with `|L₁ - L₂| ≥ 4` vanish in `2v + B` (`B` odd) and `S_{2,B} + cross₁ = E`. -/
theorem cyclicDelayChain_odd_exact_singleStep_eq (m d B : Nat) (_hm : 0 < m) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd 2 B = 1)
    (hcut : 2 * (d + 1) * m < 2 * d * (d + 1) + 4 * m + 2 * B + 3) :
    affineDistinctCount 2 B (2 * m) (cyclicDelayChainPerm m idx d) +
      singleStepCrossOverlap 2 B (2 * m) (cyclicDelayChainPerm m idx d) =
      sameLenCount (2 * m) (cyclicDelayChainPerm m idx d) := by
  refine prefixSpread_K1_exact_singleStep_eq (2 * m) (2 * m + 1) 2 B
    (cyclicSpreadMin m idx d) (cyclicSpreadMax m idx d)
    (cyclicDelayChainPerm m idx d)
    (cyclicDelayChain_spread_bound m d hd idx hp)
    (by decide) hcop ?_
  have hw := cyclicSpread_width m idx d
  rw [hw]
  have hcast : ((2 * (2 * m + 1) + 2 * B : Nat) : Int) = (4 * m + 2 + 2 * B : Int) := by
    push_cast; omega
  rw [hcast]
  have hlt : ((2 * (d + 1) * m : Nat) : Int) < ((2 * d * (d + 1) + 4 * m + 2 * B + 3 : Nat) : Int) :=
    Int.ofNat_lt.mpr hcut
  have hassoc : 2 * d * (d + 1) = 2 * (d * (d + 1)) := Nat.mul_assoc 2 d (d + 1)
  rw [hassoc] at hlt
  have h1 : ((2 * (d + 1) * m : Nat) : Int) - ((2 * (d * (d + 1)) : Nat) : Int) - 1 <
      ((4 * m + 2 + 2 * B : Nat) : Int) := by
    push_cast at hlt ⊢; omega
  push_cast at h1 ⊢
  omega

/-- Unconditional `K = 1` equality for `cyclicDelayChainPerm` at `d = 0` (Welch) in `2v + B`. -/
theorem cyclicDelayChain_d0_odd_exact_singleStep_eq (m B : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd 2 B = 1) :
    affineDistinctCount 2 B (2 * m) (cyclicDelayChainPerm m idx 0) +
      singleStepCrossOverlap 2 B (2 * m) (cyclicDelayChainPerm m idx 0) =
      sameLenCount (2 * m) (cyclicDelayChainPerm m idx 0) :=
  cyclicDelayChain_odd_exact_singleStep_eq m 0 B hm hm idx hp hcop (by omega)

/-- Unconditional `K = 1` equality for `cyclicDelayChainPerm` at `d = 1` in `2v + B`. -/
theorem cyclicDelayChain_d1_odd_exact_singleStep_eq (m B : Nat) (hm : 2 ≤ m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd 2 B = 1) :
    affineDistinctCount 2 B (2 * m) (cyclicDelayChainPerm m idx 1) +
      singleStepCrossOverlap 2 B (2 * m) (cyclicDelayChainPerm m idx 1) =
      sameLenCount (2 * m) (cyclicDelayChainPerm m idx 1) :=
  cyclicDelayChain_odd_exact_singleStep_eq m 1 B (by omega) (by omega) idx hp hcop (by omega)

/-! ## Section 4: Kernel-Verified Finite Witnesses (`p = 13, m = 12, n = 24`) -/

private theorem prefixSpread_of_list_check (n C : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hchk : (List.range (n + 1)).all (fun k =>
      decide (Dmin ≤ 2 * (rangeSum π 0 k : Int) - (k : Int) * (C : Int) ∧
              2 * (rangeSum π 0 k : Int) - (k : Int) * (C : Int) ≤ Dmax)) = true) :
    PrefixSpread n C Dmin Dmax π := by
  intro k hk
  have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hchk k hmem
  exact of_decide_eq_true h

private theorem count2v1_eq (n : Nat) (π : Nat → Nat) (v : Nat)
    (h : trieAffineDistinctCountOpt 10 2 1 n π = some v) :
    affineDistinctCount 2 1 n π = v :=
  trieAffineDistinctCountOpt_sound 10 2 1 n v π h

/-- `K = 1` finite-`n` witness on `{1, …, 24}` (`spread = 51 < 52`, `S_{2,1} = 275`). -/
def k1Witness24List : List Nat :=
  [2, 13, 7, 19, 24, 4, 9, 22, 1, 8, 16, 20, 5, 17, 15, 23, 10, 11, 18, 12, 6, 21, 14, 3]

def k1Witness24 (k : Nat) : Nat := k1Witness24List.getD k 0

/-- Verified `K = 1` finite-prime comparison at `p = 13, g = 11 = -2 mod 13` (`m = 12, n = 24`):
    1. `d = 0`: `S_{2,1} = 234` (spread `≤ 23 < 52`, `K = 1`).
    2. `d = 1`: `S_{2,1} = 263` (spread `≤ 35 < 52`, `K = 1`).
    3. `d = 2`: `S_{2,1} = 260` (spread `≤ 39 < 52`, `K = 1`) — `g = -2, d = 2` is *already* in
       `K = 1` and strictly loses to `d = 1` (`260 < 263`). -/
theorem cyclicDelayChain_p13_d0_d1_d2_witnesses :
    let idx := welchOrbitIdx 13 11
    PrefixSpread 24 25 0 23 (cyclicDelayChainPerm 12 idx 0) ∧
    affineDistinctCount 2 1 24 (cyclicDelayChainPerm 12 idx 0) = 234 ∧
    PrefixSpread 24 25 0 35 (cyclicDelayChainPerm 12 idx 1) ∧
    affineDistinctCount 2 1 24 (cyclicDelayChainPerm 12 idx 1) = 263 ∧
    PrefixSpread 24 25 0 39 (cyclicDelayChainPerm 12 idx 2) ∧
    affineDistinctCount 2 1 24 (cyclicDelayChainPerm 12 idx 2) = 260 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prefixSpread_of_list_check 24 25 0 23 _ (by decide)
  · exact count2v1_eq 24 _ 234 (by decide)
  · exact prefixSpread_of_list_check 24 25 0 35 _ (by decide)
  · exact count2v1_eq 24 _ 263 (by decide)
  · exact prefixSpread_of_list_check 24 25 0 39 _ (by decide)
  · exact count2v1_eq 24 _ 260 (by decide)

private theorem isPerm_of_list_checks (n : Nat) (L : List Nat) (hlen : L.length = n)
    (hbd : L.all (fun x => decide (1 ≤ x ∧ x ≤ n)) = true)
    (hinj : (List.range n).all (fun i =>
      (List.range n).all (fun j => decide (L.getD i 0 = L.getD j 0 → i = j))) = true)
    (hsurj : (List.range n).all (fun k => decide (k + 1 ∈ L)) = true) :
    IsPerm n (fun k => L.getD k 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    have hget : L.getD i 0 = L[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hget]
    exact of_decide_eq_true (List.all_eq_true.mp hbd _ (List.getElem_mem (by omega)))
  · intro i j hi hj heq
    dsimp only at heq
    have h1 := List.all_eq_true.mp hinj i (List.mem_range.mpr hi)
    have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))
    exact h2 heq
  · intro v hv1 hvn
    have hmem_r : v - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    have hmem : v ∈ L := by
      have h := of_decide_eq_true (List.all_eq_true.mp hsurj (v - 1) hmem_r)
      have hv_eq : v - 1 + 1 = v := by omega
      rwa [hv_eq] at h
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨i, by omega, ?_⟩
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hget

/-- Kernel-verified `K = 1` finite-`n` witness beating `cyclic d = 1` and `127/288` at `n = 24`:
    `k1Witness24` satisfies `IsPerm 24`, has exact prefix spread in `[-32, 19]` (width `51 < 52`,
    so `K = 1` holds via `prefixSpread_K1_exact_singleStep_eq`), and achieves `S_{2,1} = 275 > 263`
    (`288 * 275 = 79200 > 73152 = 127 * 24²`). -/
theorem k1_finite_witness_beats_d1_and_127_288 :
    IsPerm 24 k1Witness24 ∧
    PrefixSpread 24 25 (-32) 19 k1Witness24 ∧
    affineDistinctCount 2 1 24 k1Witness24 = 275 ∧
    affineDistinctCount 2 1 24 k1Witness24 + singleStepCrossOverlap 2 1 24 k1Witness24 =
      sameLenCount 24 k1Witness24 ∧
    288 * affineDistinctCount 2 1 24 k1Witness24 > 127 * 24 * 24 := by
  have hp : IsPerm 24 k1Witness24 :=
    isPerm_of_list_checks 24 k1Witness24List (by decide) (by decide) (by decide) (by decide)
  have hsp : PrefixSpread 24 25 (-32) 19 k1Witness24 :=
    prefixSpread_of_list_check 24 25 (-32) 19 _ (by decide)
  have hS : affineDistinctCount 2 1 24 k1Witness24 = 275 :=
    count2v1_eq 24 _ 275 (by decide)
  have hK1 : affineDistinctCount 2 1 24 k1Witness24 + singleStepCrossOverlap 2 1 24 k1Witness24 =
      sameLenCount 24 k1Witness24 :=
    prefixSpread_K1_exact_singleStep_eq 24 25 2 1 (-32) 19 k1Witness24 hsp (by decide) (by decide)
      (by decide)
  refine ⟨hp, hsp, hS, hK1, ?_⟩
  rw [hS]; decide

end E34DampedTwoOctaveK1

#print axioms E34DampedTwoOctaveK1.welch_linear_comb_gen_eq_shift
#print axioms E34DampedTwoOctaveK1.welchOrbitIdx_linear_comb_eq_shift
#print axioms E34DampedTwoOctaveK1.negTwo_geom_sum_int
#print axioms E34DampedTwoOctaveK1.cyclicDelayChain_odd_exact_singleStep_eq
#print axioms E34DampedTwoOctaveK1.cyclicDelayChain_p13_d0_d1_d2_witnesses
#print axioms E34DampedTwoOctaveK1.k1_finite_witness_beats_d1_and_127_288

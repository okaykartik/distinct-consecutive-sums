/-
QColourAtomicDefect.lean — Core Lean 4 unification of q-colour atomic `(keep, pair)` factorization,
quantitative pairing stability, and the universal q-colour variance ceiling (2026-12-16).

Init-only (no Mathlib, no `sorry`, no `native_decide`). Imports `OEUpper`, `Layouts`,
`PairedSplitBounds`, `FiveThreeTuples`, and `QColourMoment` so every counting bound holds directly
on `E34OE.distinctSumCount` with scope `ALL` (arbitrary permutations `π ∈ S_n` and every `q ≥ 2`).

Build from `erdos34_research/lean_oe`:
  LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean && \
  LEAN_PATH=. lean -o Layouts.olean Layouts.lean && \
  LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean && \
  LEAN_PATH=. lean -o FiveThreeTuples.olean FiveThreeTuples.lean && \
  LEAN_PATH=. lean -o QColourMoment.olean QColourMoment.lean && \
  LEAN_PATH=. lean QColourAtomicDefect.lean

Unified results (`CNT-17`, scope `ALL`):
1. **Exact `q`-Colour Pairing Defect Identity (`defect_add_two_cls0`):**
   For EVERY `q ≥ 1`, `n`, and sequence `π`:
     `2 * z_0 + pairDefect q n π = n + keepTotal q n π + 2`,
   where `pairDefect q n π = 2 * keepOut q n π + (movTotal q n π - 2 * movArr q n π) ≥ 0`
   measures misplaced keeping steps (`x ≡ 0 mod q` outside colour `0`) plus non-pair moving excess.
2. **Zero-Defect Atomic `(Keep, Pair)` Factorization for EVERY `q ≥ 2` (`zero_defect_iff_atomic`):**
   `pairDefect q n π = 0` (hitting the `ColourBound` extreme `(q + 1)/(2q)`) holds **if and only if**
   `sliceList π 0 n` factorizes into `AtomQ.keep x` (`x % q = 0`) and adjacent neutral pairs
   `AtomQ.pair x y` (`x % q ≠ 0`, `y % q ≠ 0`, `(x + y) % q = 0`). At `q = 2` this recovers the
   `5:3` atomic `(E, (O, O))` factorization (`CNT-13`), now generalized to every modulus `q ≥ 2`.
3. **Quantitative Pairing Stability (`pure_pairs_lower_bound`, `mod2_pure_pairs_lower_bound`):**
   Every sequence satisfies `2 * purePairs + 3 * pairDefect ≥ movTotal` (and at `q = 2`,
   `purePairs + keepOut ≥ movArr`, so on `S_{4h}` every misplaced even breaks at most one adjacent
   odd pair: `purePairs + keepOut ≥ h`).
4. **Universal `q`-Colour Variance Ceiling (`all_colours_variance_bound`,
   `major_colour_variance_bound`, `mod3_missing_colour_5_12`):**
   For EVERY positive sequence `π` and EVERY `q ≥ 1`:
     `2q · S + q ∑_{c < q} z_c² ≤ 2T + q(n + 1)²`,
   and for any single colour `a < q` (`q ≥ 2`):
     `2q(q - 1) · S + (q z_a - (n + 1))² ≤ 2(q - 1) T + (q - 1)² (n + 1)²`.
   In particular, omitting any one colour mod 3 caps `24 · S ≤ 10 n² + 18n + 6` (`5/12 < 0.437241`).
   **Book Theorem 3.3 (`multi_colour_variance_bound`, `multi_colour_seven_sixteenths`,
   `multi_colour_lt_seven_sixteenths`, `mod3_sharp_threshold`, `mod3_near_missing_colour_23`):** keeping
   EVERY colour, with `V = ∑_{r < q} (q z_r - (n + 1))²`:
     `2q² · S + V ≤ 2q · T + q(q - 1)(n + 1)²`, so `8V > q² n² ⟹ 16 S < 7n² + 16n + 8`
   (`S < (7/16) n² + O(n)`), strictly beating the single-colour bound on spread profiles such as
   `Q₄ = (7,7,1,1)/16` and `Q₅ = (0,0,1,2,2)/5` (`q4_profile_ceiling`, `q5_profile_ceiling`). At `q = 3`
   the sharp threshold is `4(n + 1 - 3 z_c)² ≥ 3(n + 1)²` (`z_c ≤ (2 - √3)/6 · (n + 1)`), and the clean
   integer rule `23 z_c ≤ n` caps `6348 · S ≤ 2774 n² + 4370 n + 1587` (`0.436988 < 0.437241`).
   **Joint mod-2 × mod-3 (CRT) ceiling (§4d; `crt_collision_ceiling`, `crt_variance_perm`,
   `crt_lt_seven_sixteenths`, `crt_balanced_ceiling`, `crt_balanced_lt_seven_sixteenths`,
   `crt_witness_23`):** with `F_q = ∑_{c < q} z_c (z_c - 1)`, every positive sequence has
     `2 S + 2 F_6 ≤ T + 1 + F_2 + F_3`,
   so a permutation balanced mod 2 and mod 3 (`n + 1 = 6k`), where every single-modulus bound gives
   only `n²/2`, still satisfies `S ≤ N²/2 - K - N/4 + 1/2` with `K = ∑_{c < 6} (z^{(6)}_c - k)²`, and
   `16 K > N² ⟹ 16 S < 7 N²`. The extreme `K = N²/9` is attained by explicit balanced permutations.
   **Chirality (§4e; `residue_split_bound`, `chirality_collision_ceiling`, `chirality_variance_perm`,
   `chirality_lt_seven_sixteenths`, `chirality_k0_ceiling`, `chirality_witness_23`):** with
   `χ = #{i < j : P_j - P_i ≡ 1, 2} - #{≡ 4, 5 (mod 6)}`, every permutation has
     `36 S + V_3 + 18 χ⁺ + 12 N ≤ 18 N² + 36 + 18 χ⁻`  (`S ≤ N²/2 - χ/2 - V_3/36 - N/3 + 1`),
   in both orientations and also for the mod-3 chirality `ψ`. When `K = 0`, every earlier bound is trivial, but this
   one gives `S ≤ N²/2 - |χ|/2 + O(N)`: `chirWitness23` gets `S ≤ 266 < 276`. It is the full strength of mod-6
   residue counting at `K = 0`. An isoperimetric ARGUMENT caps `|χ|, |ψ| ≤ 0.082 N² < N²/8` there, so `7/16` is
   out of its reach.
5. **Unified Defect–Pairing–Ceiling Master Theorem (`unified_defect_ceiling`,
   `extreme_q_colour_cap_and_decomp`, `mod2_all_perms_unified`, `relaxation_dichotomy_q`,
   `relaxation_q3` .. `relaxation_q11`):**
   For EVERY permutation `π` of `{1, …, qL}` and EVERY `q ≥ 2`:
     `8q(q - 1) · S + ((q - 1)(qL + 2) - q · pairDefect)² ≤ 4(q - 1)(qL + 1)(q²L + q - 1)`.
   - At `pairDefect = 0`: proves full `(keep, pair)` factorization AND `8q · S ≤ (3q + 1)(qL)² + 4q(qL)`.
   - For `q ∈ {3, 4, 5, 7, 11}`: ANY permutation with `pairDefect ≤ c_q · n` (`0.088n, 0.136n,
     0.166n, 0.201n, 0.233n`) is BOTH capped strictly below the Lean relaxation floor `REL-3`
     (`0.437241`) AND forced to contain a macroscopic share of disjoint adjacent neutral mod-`q`
     pairs (`≥ 40.2%, 34.2%, 30.2%, 25.4%, 21.0%` of all entries).
-/

import OEUpper
import Layouts
import PairedSplitBounds
import FiveThreeTuples
import QColourMoment

open E34OE
open E34PairedSplit
open E34FiveThreeTuples
open E34QColourMoment

namespace E34QColourAtomicDefect

/-! ## 0. Elementary `Nat` Squared Distance and Multiples-Up-To Helpers -/

/-- Exact `Nat` squared distance `|x - y|²` without `Int` casts. -/
def natSqDiff (x y : Nat) : Nat :=
  (x - y) * (x - y) + (y - x) * (y - x)

theorem natSqDiff_of_ge (x y : Nat) (h : y ≤ x) :
    natSqDiff x y = (x - y) * (x - y) := by
  unfold natSqDiff
  have h0 : y - x = 0 := by omega
  rw [h0]
  simp

theorem natSqDiff_of_le (x y : Nat) (h : x ≤ y) :
    natSqDiff x y = (y - x) * (y - x) := by
  unfold natSqDiff
  have h0 : x - y = 0 := by omega
  rw [h0]
  simp

theorem natSqDiff_add_two_mul (x y : Nat) :
    natSqDiff x y + 2 * (x * y) = x * x + y * y := by
  by_cases h : y ≤ x
  · rw [natSqDiff_of_ge x y h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : y + d - y = d := by omega
    rw [hsub]
    have e1 : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d y]; omega
    have e2 : 2 * ((y + d) * y) = 2 * (y * y) + 2 * (d * y) := by
      rw [Nat.add_mul, Nat.mul_add]
    rw [e1, e2, Nat.mul_comm d y]
    omega
  · have h' : x ≤ y := by omega
    rw [natSqDiff_of_le x y h']
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have hsub : x + d - x = d := by omega
    rw [hsub]
    have e1 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d x]; omega
    have e2 : 2 * (x * (x + d)) = 2 * (x * x) + 2 * (x * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [e1, e2]
    omega

theorem natSqDiff_mul (k x y : Nat) :
    k * k * natSqDiff x y = natSqDiff (k * x) (k * y) := by
  by_cases h : y ≤ x
  · have hk : k * y ≤ k * x := Nat.mul_le_mul_left k h
    rw [natSqDiff_of_ge x y h, natSqDiff_of_ge (k * x) (k * y) hk, ← Nat.mul_sub_left_distrib]
    have e : k * k * ((x - y) * (x - y)) = (k * (x - y)) * (k * (x - y)) := by
      calc k * k * ((x - y) * (x - y))
          = k * (k * ((x - y) * (x - y))) := Nat.mul_assoc _ _ _
        _ = k * ((k * (x - y)) * (x - y)) := by rw [Nat.mul_assoc k (x - y) (x - y)]
        _ = k * ((x - y) * (k * (x - y))) := by rw [Nat.mul_comm (k * (x - y)) (x - y)]
        _ = (k * (x - y)) * (k * (x - y)) := by rw [Nat.mul_assoc]
    exact e
  · have h' : x ≤ y := by omega
    have hk : k * x ≤ k * y := Nat.mul_le_mul_left k h'
    rw [natSqDiff_of_le x y h', natSqDiff_of_le (k * x) (k * y) hk, ← Nat.mul_sub_left_distrib]
    have e : k * k * ((y - x) * (y - x)) = (k * (y - x)) * (k * (y - x)) := by
      calc k * k * ((y - x) * (y - x))
          = k * (k * ((y - x) * (y - x))) := Nat.mul_assoc _ _ _
        _ = k * ((k * (y - x)) * (y - x)) := by rw [Nat.mul_assoc k (y - x) (y - x)]
        _ = k * ((y - x) * (k * (y - x))) := by rw [Nat.mul_comm (k * (y - x)) (y - x)]
        _ = (k * (y - x)) * (k * (y - x)) := by rw [Nat.mul_assoc]
    exact e

theorem nat_sq_mono (a b : Nat) (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

theorem rangeSum_succ_zero (π : Nat → Nat) (i : Nat) :
    rangeSum π 0 (i + 1) = rangeSum π 0 i + π i := by
  simp [rangeSum]

/-! ## 1. Exact `q`-Colour Step Accounting and Pairing Defect Identity -/

/-- Total keeping steps (`π i % q = 0`) among `i < n`. -/
def keepTotal (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if π i % q = 0 then 1 else 0) n

/-- Keeping steps taken while at colour `0` (`rangeSum π 0 i % q = 0 ∧ π i % q = 0`). -/
def keepAt (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if rangeSum π 0 i % q = 0 ∧ π i % q = 0 then 1 else 0) n

/-- Misplaced keeping steps taken outside colour `0` (`rangeSum π 0 i % q ≠ 0 ∧ π i % q = 0`). -/
def keepOut (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if rangeSum π 0 i % q ≠ 0 ∧ π i % q = 0 then 1 else 0) n

/-- Total moving steps (`π i % q ≠ 0`) among `i < n`. -/
def movTotal (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if π i % q ≠ 0 then 1 else 0) n

/-- Moving arrivals into colour `0` (`rangeSum π 0 i % q ≠ 0 ∧ rangeSum π 0 (i + 1) % q = 0`). -/
def movArr (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if rangeSum π 0 i % q ≠ 0 ∧ rangeSum π 0 (i + 1) % q = 0 then 1 else 0) n

/-- Pure adjacent neutral mod-`q` pairs closing at step `j < n`:
    `1 ≤ j`, prefix at `j - 1` is `0 mod q`, both `π (j - 1)` and `π j` are non-zero mod `q`,
    and prefix at `j + 1` returns to `0 mod q` (zero keeping steps inside). -/
def purePairs (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun j =>
    if 1 ≤ j ∧ rangeSum π 0 (j - 1) % q = 0 ∧ π (j - 1) % q ≠ 0 ∧
       π j % q ≠ 0 ∧ rangeSum π 0 (j + 1) % q = 0
    then 1 else 0) n

theorem keepAt_add_keepOut (q n : Nat) (π : Nat → Nat) :
    keepAt q n π + keepOut q n π = keepTotal q n π := by
  unfold keepAt keepOut keepTotal
  rw [← sumTo_add]
  apply sumTo_ext
  intro i _
  by_cases h1 : rangeSum π 0 i % q = 0 <;> by_cases h2 : π i % q = 0 <;> simp [h1, h2]

theorem keepTotal_add_movTotal (q n : Nat) (π : Nat → Nat) :
    keepTotal q n π + movTotal q n π = n := by
  unfold keepTotal movTotal
  rw [← sumTo_add]
  have h1 : sumTo (fun i => (if π i % q = 0 then 1 else 0) + (if π i % q ≠ 0 then 1 else 0)) n =
      sumTo (fun _ => 1) n := by
    apply sumTo_ext
    intro i _
    by_cases h : π i % q = 0 <;> simp [h]
  rw [h1]
  clear h1
  induction n with
  | zero => simp [sumTo]
  | succ k ih => simp [sumTo, ih]

theorem mod_add_eq_zero_iff (q a b : Nat) (_hq : 1 ≤ q) (ha : a % q = 0) :
    (a + b) % q = 0 ↔ b % q = 0 := by
  have h1 : (a + b) % q = (a % q + b % q) % q := Nat.add_mod a b q
  rw [h1, ha, Nat.zero_add, Nat.mod_mod]

theorem mod_add_ne_zero_of_zero (q a b : Nat) (_hq : 1 ≤ q) (ha : a % q ≠ 0) (hb : b % q = 0) :
    (a + b) % q ≠ 0 := by
  have h1 : (a + b) % q = (a % q + b % q) % q := Nat.add_mod a b q
  rw [h1, hb, Nat.add_zero, Nat.mod_mod]
  exact ha

/-- Every visit to colour `0` after `i = 0` is either a keeping step at `0` or a moving arrival. -/
theorem clsQ0_eq (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    clsQ q π 0 (n + 1) = 1 + keepAt q n π + movArr q n π := by
  induction n with
  | zero =>
    unfold clsQ keepAt movArr
    simp [sumTo, rangeSum]
  | succ k ih =>
    have hcls : clsQ q π 0 (k + 2) = clsQ q π 0 (k + 1) +
        (if rangeSum π 0 (k + 1) % q = 0 then 1 else 0) := by
      unfold clsQ; simp [sumTo]
    have hka : keepAt q (k + 1) π = keepAt q k π +
        (if rangeSum π 0 k % q = 0 ∧ π k % q = 0 then 1 else 0) := by
      unfold keepAt; simp [sumTo]
    have hma : movArr q (k + 1) π = movArr q k π +
        (if rangeSum π 0 k % q ≠ 0 ∧ rangeSum π 0 (k + 1) % q = 0 then 1 else 0) := by
      unfold movArr; simp [sumTo]
    rw [hcls, hka, hma, ih]
    by_cases h0 : rangeSum π 0 k % q = 0
    · have hiff := mod_add_eq_zero_iff q (rangeSum π 0 k) (π k) hq h0
      rw [rangeSum_succ_zero]
      by_cases hx : π k % q = 0
      · have h1 : (rangeSum π 0 k + π k) % q = 0 := hiff.mpr hx
        simp [h0, hx, h1]; omega
      · have h1 : (rangeSum π 0 k + π k) % q ≠ 0 := fun hc => hx (hiff.mp hc)
        simp [h0, hx, h1]
    · by_cases h1 : rangeSum π 0 (k + 1) % q = 0
      · simp [h0, h1]; omega
      · simp [h0, h1]

/-- No-double-entry bound for moving arrivals into colour `0`, including trailing excursion parity. -/
theorem two_movArr_le_movTotal (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    2 * movArr q n π + (if rangeSum π 0 n % q ≠ 0 then 1 else 0) ≤ movTotal q n π := by
  induction n with
  | zero =>
    unfold movArr movTotal
    simp [sumTo, rangeSum]
  | succ k ih =>
    have hma : movArr q (k + 1) π = movArr q k π +
        (if rangeSum π 0 k % q ≠ 0 ∧ rangeSum π 0 (k + 1) % q = 0 then 1 else 0) := by
      unfold movArr; simp [sumTo]
    have hmt : movTotal q (k + 1) π = movTotal q k π + (if π k % q ≠ 0 then 1 else 0) := by
      unfold movTotal; simp [sumTo]
    rw [hma, hmt]
    by_cases h0 : rangeSum π 0 k % q = 0
    · by_cases hx : π k % q = 0
      · have h1 : rangeSum π 0 (k + 1) % q = 0 := by
          rw [rangeSum_succ_zero]; exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hx
        simp [h0, hx, h1] at ih ⊢; omega
      · have h1 : rangeSum π 0 (k + 1) % q ≠ 0 := by
          rw [rangeSum_succ_zero]; exact fun hc => hx ((mod_add_eq_zero_iff q _ _ hq h0).mp hc)
        simp [h0, hx, h1] at ih ⊢; omega
    · by_cases hx : π k % q = 0
      · have h1 : rangeSum π 0 (k + 1) % q ≠ 0 := by
          rw [rangeSum_succ_zero]; exact mod_add_ne_zero_of_zero q _ _ hq h0 hx
        simp [h0, hx, h1] at ih ⊢; omega
      · by_cases h1 : rangeSum π 0 (k + 1) % q = 0
        · simp [h0, hx, h1] at ih ⊢; omega
        · simp [h0, hx, h1] at ih ⊢; omega

/-- Moving pairing excess `M - 2 A_0 ≥ 0`: counts extra moving steps beyond neutral pairs. -/
def movExcess (q n : Nat) (π : Nat → Nat) : Nat :=
  movTotal q n π - 2 * movArr q n π

/-- Total `q`-colour pairing defect at colour `0`: `2 K_out + (M - 2 A_0)`. -/
def pairDefect (q n : Nat) (π : Nat → Nat) : Nat :=
  2 * keepOut q n π + movExcess q n π

/-- **Theorem 1 (Exact `q`-Colour Pairing Defect Identity).**
    For EVERY `q ≥ 1`, `n`, and sequence `π`:
    `2 * z_0 + pairDefect q n π = n + keepTotal q n π + 2`. -/
theorem defect_add_two_cls0 (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    2 * clsQ q π 0 (n + 1) + pairDefect q n π = n + keepTotal q n π + 2 := by
  have hz := clsQ0_eq q hq n π
  have hk := keepAt_add_keepOut q n π
  have hkm := keepTotal_add_movTotal q n π
  have hm := two_movArr_le_movTotal q hq n π
  unfold pairDefect movExcess
  omega

/-- Every `q`-colour permutation `IsPerm n π` has `keepTotal q n π = n / q` multiples of `q`. -/
theorem countP_range_mult_q (q : Nat) (hq : 1 ≤ q) : ∀ n : Nat,
    ((List.range n).map (· + 1)).countP (fun x => decide (x % q = 0)) = n / q
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.countP_append, List.countP_singleton, countP_range_mult_q q hq n]
    have hdiv : (n + 1) / q = n / q + (if (n + 1) % q = 0 then 1 else 0) := by
      have h1 := Nat.div_add_mod n q
      have h2 := Nat.div_add_mod (n + 1) q
      have hlt1 : n % q < q := Nat.mod_lt n (by omega)
      have hlt2 : (n + 1) % q < q := Nat.mod_lt (n + 1) (by omega)
      by_cases h0 : (n + 1) % q = 0
      · simp only [h0, ↓reduceIte]
        have hqmul : q * ((n + 1) / q) = q * (n / q) + n % q + 1 := by omega
        have hmod : n % q + 1 = q := by
          have : q * ((n + 1) / q - n / q) = n % q + 1 := by
            rw [Nat.mul_sub_left_distrib]; omega
          have hge : 1 ≤ (n + 1) / q - n / q := by
            by_cases hz : (n + 1) / q - n / q = 0
            · rw [hz, Nat.mul_zero] at this; omega
            · omega
          have hqle : q ≤ n % q + 1 := by
            calc q = q * 1 := (Nat.mul_one q).symm
              _ ≤ q * ((n + 1) / q - n / q) := Nat.mul_le_mul_left q hge
              _ = n % q + 1 := this
          omega
        have hqeq : q * ((n + 1) / q) = q * (n / q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hqeq
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        have hq2 : 1 < q := by
          by_cases hq1 : q = 1
          · subst hq1; omega
          · omega
        have hmod : (n + 1) % q = n % q + 1 := by
          have : (n + 1) % q = (n % q + 1) % q := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hq2]
          by_cases hlt : n % q + 1 < q
          · rw [this, Nat.mod_eq_of_lt hlt]
          · have heq : n % q + 1 = q := by omega
            rw [this, heq, Nat.mod_self] at h0
            exact absurd rfl h0
        have hqeq : q * ((n + 1) / q) = q * (n / q) := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hqeq
    by_cases h0 : (n + 1) % q = 0 <;> simp [h0, hdiv]

theorem keepTotal_eq_countP_slice (q n : Nat) (π : Nat → Nat) :
    keepTotal q n π = (sliceList π 0 n).countP (fun x => decide (x % q = 0)) := by
  induction n with
  | zero => simp [keepTotal, sumTo, sliceList]
  | succ k ih =>
    have h1 : keepTotal q (k + 1) π = keepTotal q k π + (if π k % q = 0 then 1 else 0) := by
      unfold keepTotal; simp [sumTo]
    have h2 : sliceList π 0 (k + 1) = sliceList π 0 k ++ [π k] := by
      unfold sliceList
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      simp
    rw [h1, h2, List.countP_append, List.countP_singleton, ih]
    by_cases h0 : π k % q = 0 <;> simp [h0]

theorem sliceList_perm_range (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    (sliceList π 0 n).Perm ((List.range n).map (· + 1)) := by
  have hnd1 : (sliceList π 0 n).Nodup := by
    unfold sliceList
    exact nodup_map_on _ _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb
      simp only [Nat.zero_add] at e
      exact hp.2.1 a b ha hb e)
  have hnd2 : ((List.range n).map (· + 1)).Nodup :=
    nodup_map_on _ _ List.nodup_range (fun a _ b _ e => by omega)
  rw [List.perm_iff_count]
  intro x
  have hiff : x ∈ sliceList π 0 n ↔ x ∈ (List.range n).map (· + 1) := by
    simp only [sliceList, List.mem_map, List.mem_range, Nat.zero_add]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hb := hp.1 i hi
      exact ⟨π i - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, hi, hpi⟩ := hp.2.2 (k + 1) (by omega) (by omega)
      exact ⟨i, hi, hpi⟩
  by_cases hm : x ∈ sliceList π 0 n
  · have hm2 := hiff.mp hm
    rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
    simp [hm, hm2]
  · have hm2 : x ∉ (List.range n).map (· + 1) := fun hc => hm (hiff.mpr hc)
    rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr hm2]

theorem keepTotal_perm (q n : Nat) (hq : 1 ≤ q) (π : Nat → Nat) (hp : IsPerm n π) :
    keepTotal q n π = n / q := by
  rw [keepTotal_eq_countP_slice, (sliceList_perm_range n π hp).countP_eq,
      countP_range_mult_q q hq n]

theorem keepTotal_perm_mul (q L : Nat) (hq : 1 ≤ q) (π : Nat → Nat) (hp : IsPerm (q * L) π) :
    keepTotal q (q * L) π = L := by
  rw [keepTotal_perm q (q * L) hq π hp, Nat.mul_div_right L (by omega : 0 < q)]

/-! ## 2. Quantitative Pairing Stability (`q ≥ 1` General & Sharp `q = 2`) -/

/-- Exact 3-state excursion invariant proving `purePairs + keepOut + movTotal ≥ 3 * movArr`. -/
def excursionPotential (q n : Nat) (π : Nat → Nat) : Nat :=
  if rangeSum π 0 n % q = 0 then 0
  else if 1 ≤ n ∧ rangeSum π 0 (n - 1) % q = 0 then 1
  else 2

theorem pure_pairs_potential_step (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    3 * movArr q n π + excursionPotential q n π ≤ purePairs q n π + keepOut q n π + movTotal q n π := by
  induction n with
  | zero =>
    unfold movArr excursionPotential purePairs keepOut movTotal
    simp [sumTo, rangeSum]
  | succ k ih =>
    have hma : movArr q (k + 1) π = movArr q k π +
        (if rangeSum π 0 k % q ≠ 0 ∧ rangeSum π 0 (k + 1) % q = 0 then 1 else 0) := by
      unfold movArr; simp [sumTo]
    have hpp : purePairs q (k + 1) π = purePairs q k π +
        (if 1 ≤ k ∧ rangeSum π 0 (k - 1) % q = 0 ∧ π (k - 1) % q ≠ 0 ∧
            π k % q ≠ 0 ∧ rangeSum π 0 (k + 1) % q = 0 then 1 else 0) := by
      unfold purePairs; simp [sumTo]
    have hko : keepOut q (k + 1) π = keepOut q k π +
        (if rangeSum π 0 k % q ≠ 0 ∧ π k % q = 0 then 1 else 0) := by
      unfold keepOut; simp [sumTo]
    have hmt : movTotal q (k + 1) π = movTotal q k π + (if π k % q ≠ 0 then 1 else 0) := by
      unfold movTotal; simp [sumTo]
    rw [hma, hpp, hko, hmt]
    by_cases h0 : rangeSum π 0 k % q = 0
    · have hpot0 : excursionPotential q k π = 0 := by unfold excursionPotential; simp [h0]
      by_cases hx : π k % q = 0
      · have h1 : rangeSum π 0 (k + 1) % q = 0 := by
          rw [rangeSum_succ_zero]; exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hx
        have hpot1 : excursionPotential q (k + 1) π = 0 := by unfold excursionPotential; simp [h1]
        rw [hpot0] at ih; rw [hpot1]
        simp [h0, hx, h1] at ih ⊢; omega
      · have h1 : rangeSum π 0 (k + 1) % q ≠ 0 := by
          rw [rangeSum_succ_zero]; exact fun hc => hx ((mod_add_eq_zero_iff q _ _ hq h0).mp hc)
        have hpot1 : excursionPotential q (k + 1) π = 1 := by
          unfold excursionPotential
          have hsub : k + 1 - 1 = k := by omega
          simp [h1, hsub, h0]
        rw [hpot0] at ih; rw [hpot1]
        simp [h0, hx, h1] at ih ⊢; omega
    · by_cases hstate1 : 1 ≤ k ∧ rangeSum π 0 (k - 1) % q = 0
      · have hpot0 : excursionPotential q k π = 1 := by
          unfold excursionPotential; simp [h0, hstate1]
        have hprev_mov : π (k - 1) % q ≠ 0 := by
          intro hprev0
          have hk : k = (k - 1) + 1 := by omega
          have hzero : rangeSum π 0 k % q = 0 := by
            rw [hk, rangeSum_succ_zero]
            exact (mod_add_eq_zero_iff q _ _ hq hstate1.2).mpr hprev0
          exact h0 hzero
        by_cases hx : π k % q = 0
        · have h1 : rangeSum π 0 (k + 1) % q ≠ 0 := by
            rw [rangeSum_succ_zero]; exact mod_add_ne_zero_of_zero q _ _ hq h0 hx
          have hpot1 : excursionPotential q (k + 1) π = 2 := by
            unfold excursionPotential
            have hsub : k + 1 - 1 = k := by omega
            simp [h1, hsub, h0]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hx, h1] at ih ⊢; omega
        · by_cases h1 : rangeSum π 0 (k + 1) % q = 0
          · have hpot1 : excursionPotential q (k + 1) π = 0 := by unfold excursionPotential; simp [h1]
            rw [hpot0] at ih; rw [hpot1]
            simp [h0, hstate1.1, hstate1.2, hprev_mov, hx, h1] at ih ⊢; omega
          · have hpot1 : excursionPotential q (k + 1) π = 2 := by
              unfold excursionPotential
              have hsub : k + 1 - 1 = k := by omega
              simp [h1, hsub, h0]
            rw [hpot0] at ih; rw [hpot1]
            simp [h0, hx, h1] at ih ⊢; omega
      · have hpot0 : excursionPotential q k π = 2 := by
          unfold excursionPotential; simp [h0, hstate1]
        by_cases hx : π k % q = 0
        · have h1 : rangeSum π 0 (k + 1) % q ≠ 0 := by
            rw [rangeSum_succ_zero]; exact mod_add_ne_zero_of_zero q _ _ hq h0 hx
          have hpot1 : excursionPotential q (k + 1) π = 2 := by
            unfold excursionPotential
            have hsub : k + 1 - 1 = k := by omega
            simp [h1, hsub, h0]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hx, h1] at ih ⊢; omega
        · by_cases h1 : rangeSum π 0 (k + 1) % q = 0
          · have hpot1 : excursionPotential q (k + 1) π = 0 := by unfold excursionPotential; simp [h1]
            rw [hpot0] at ih; rw [hpot1]
            simp [h0, hx, h1] at ih ⊢; omega
          · have hpot1 : excursionPotential q (k + 1) π = 2 := by
              unfold excursionPotential
              have hsub : k + 1 - 1 = k := by omega
              simp [h1, hsub, h0]
            rw [hpot0] at ih; rw [hpot1]
            simp [h0, hx, h1] at ih ⊢; omega

/-- **Theorem 2 (Quantitative `q`-Colour Pairing Stability).**
    For EVERY `q ≥ 1`, `n`, and sequence `π`:
    `2 * purePairs + 2 * keepOut + 3 * movExcess ≥ movTotal`, and hence
    `2 * purePairs + 3 * pairDefect ≥ movTotal`. -/
theorem pure_pairs_lower_bound (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    2 * purePairs q n π + 2 * keepOut q n π + 3 * movExcess q n π ≥ movTotal q n π ∧
    2 * purePairs q n π + 3 * pairDefect q n π ≥ movTotal q n π := by
  have hp := pure_pairs_potential_step q hq n π
  have hm := two_movArr_le_movTotal q hq n π
  unfold pairDefect movExcess
  omega

/-- Sharp mod-2 excursion invariant: at `q = 2`, every second odd step ALWAYS returns to `0`. -/
def mod2Potential (n : Nat) (π : Nat → Nat) : Nat :=
  if rangeSum π 0 n % 2 = 0 then 0
  else if 1 ≤ n ∧ rangeSum π 0 (n - 1) % 2 = 0 then 0
  else 1

theorem mod2_pure_pairs_potential (n : Nat) (π : Nat → Nat) :
    movArr 2 n π + mod2Potential n π ≤ purePairs 2 n π + keepOut 2 n π := by
  induction n with
  | zero =>
    unfold movArr mod2Potential purePairs keepOut
    simp [sumTo, rangeSum]
  | succ k ih =>
    have hma : movArr 2 (k + 1) π = movArr 2 k π +
        (if rangeSum π 0 k % 2 ≠ 0 ∧ rangeSum π 0 (k + 1) % 2 = 0 then 1 else 0) := by
      unfold movArr; simp [sumTo]
    have hpp : purePairs 2 (k + 1) π = purePairs 2 k π +
        (if 1 ≤ k ∧ rangeSum π 0 (k - 1) % 2 = 0 ∧ π (k - 1) % 2 ≠ 0 ∧
            π k % 2 ≠ 0 ∧ rangeSum π 0 (k + 1) % 2 = 0 then 1 else 0) := by
      unfold purePairs; simp [sumTo]
    have hko : keepOut 2 (k + 1) π = keepOut 2 k π +
        (if rangeSum π 0 k % 2 ≠ 0 ∧ π k % 2 = 0 then 1 else 0) := by
      unfold keepOut; simp [sumTo]
    rw [hma, hpp, hko]
    by_cases h0 : rangeSum π 0 k % 2 = 0
    · have hpot0 : mod2Potential k π = 0 := by unfold mod2Potential; simp [h0]
      by_cases hx : π k % 2 = 0
      · have h1 : rangeSum π 0 (k + 1) % 2 = 0 := by rw [rangeSum_succ_zero]; omega
        have hpot1 : mod2Potential (k + 1) π = 0 := by unfold mod2Potential; simp [h1]
        rw [hpot0] at ih; rw [hpot1]
        simp [h0, hx, h1] at ih ⊢; omega
      · have h1 : rangeSum π 0 (k + 1) % 2 ≠ 0 := by rw [rangeSum_succ_zero]; omega
        have hpot1 : mod2Potential (k + 1) π = 0 := by
          unfold mod2Potential
          have hsub : k + 1 - 1 = k := by omega
          simp [h1, hsub, h0]
        rw [hpot0] at ih; rw [hpot1]
        simp [h0, hx, h1] at ih ⊢; omega
    · by_cases hstate1 : 1 ≤ k ∧ rangeSum π 0 (k - 1) % 2 = 0
      · have hpot0 : mod2Potential k π = 0 := by unfold mod2Potential; simp [h0, hstate1]
        have hprev_mov : π (k - 1) % 2 ≠ 0 := by
          have hk : (k - 1) + 1 = k := by omega
          have hsum : rangeSum π 0 k = rangeSum π 0 (k - 1) + π (k - 1) := by
            calc rangeSum π 0 k = rangeSum π 0 ((k - 1) + 1) := by rw [hk]
              _ = rangeSum π 0 (k - 1) + π (k - 1) := rangeSum_succ_zero π (k - 1)
          omega
        by_cases hx : π k % 2 = 0
        · have h1 : rangeSum π 0 (k + 1) % 2 ≠ 0 := by rw [rangeSum_succ_zero]; omega
          have hpot1 : mod2Potential (k + 1) π = 1 := by
            unfold mod2Potential
            have hsub : k + 1 - 1 = k := by omega
            simp [h1, hsub, h0]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hx, h1] at ih ⊢; omega
        · have h1 : rangeSum π 0 (k + 1) % 2 = 0 := by rw [rangeSum_succ_zero]; omega
          have hpot1 : mod2Potential (k + 1) π = 0 := by unfold mod2Potential; simp [h1]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hstate1.1, hstate1.2, hprev_mov, hx, h1] at ih ⊢; omega
      · have hpot0 : mod2Potential k π = 1 := by unfold mod2Potential; simp [h0, hstate1]
        by_cases hx : π k % 2 = 0
        · have h1 : rangeSum π 0 (k + 1) % 2 ≠ 0 := by rw [rangeSum_succ_zero]; omega
          have hpot1 : mod2Potential (k + 1) π = 1 := by
            unfold mod2Potential
            have hsub : k + 1 - 1 = k := by omega
            simp [h1, hsub, h0]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hx, h1] at ih ⊢; omega
        · have h1 : rangeSum π 0 (k + 1) % 2 = 0 := by rw [rangeSum_succ_zero]; omega
          have hpot1 : mod2Potential (k + 1) π = 0 := by unfold mod2Potential; simp [h1]
          rw [hpot0] at ih; rw [hpot1]
          simp [h0, hx, h1] at ih ⊢; omega

/-- At `q = 2`, every second odd step returns to `0`, so `2 * movArr + (P(n) % 2) = movTotal` ALWAYS. -/
theorem mod2_movArr_exact (n : Nat) (π : Nat → Nat) :
    2 * movArr 2 n π + rangeSum π 0 n % 2 = movTotal 2 n π := by
  induction n with
  | zero => unfold movArr movTotal; simp [sumTo, rangeSum]
  | succ k ih =>
    have hma : movArr 2 (k + 1) π = movArr 2 k π +
        (if rangeSum π 0 k % 2 ≠ 0 ∧ rangeSum π 0 (k + 1) % 2 = 0 then 1 else 0) := by
      unfold movArr; simp [sumTo]
    have hmt : movTotal 2 (k + 1) π = movTotal 2 k π + (if π k % 2 ≠ 0 then 1 else 0) := by
      unfold movTotal; simp [sumTo]
    rw [hma, hmt]
    have hstep : rangeSum π 0 (k + 1) = rangeSum π 0 k + π k := rangeSum_succ_zero π k
    by_cases h0 : rangeSum π 0 k % 2 = 0
    · by_cases hx : π k % 2 = 0
      · have h1 : rangeSum π 0 (k + 1) % 2 = 0 := by rw [hstep]; omega
        simp [h0, hx, h1] at ih ⊢; omega
      · have h1 : rangeSum π 0 (k + 1) % 2 = 1 := by rw [hstep]; omega
        simp [h0, hx, h1] at ih ⊢; omega
    · have h01 : rangeSum π 0 k % 2 = 1 := by omega
      by_cases hx : π k % 2 = 0
      · have h1 : rangeSum π 0 (k + 1) % 2 = 1 := by rw [hstep]; omega
        simp [h01, hx, h1] at ih ⊢; omega
      · have h1 : rangeSum π 0 (k + 1) % 2 = 0 := by rw [hstep]; omega
        simp [h01, hx, h1] at ih ⊢; omega

theorem mod2_pure_pairs_lower_bound (n : Nat) (π : Nat → Nat) :
    purePairs 2 n π + keepOut 2 n π ≥ movArr 2 n π := by
  have h := mod2_pure_pairs_potential n π
  omega

/-! ## 3. Zero-Defect Atomic `(Keep, Pair)` Factorization for EVERY `q ≥ 2` -/

/-- General `q`-colour atomic building blocks: keeping singletons (`x ≡ 0 mod q`) and
    adjacent neutral moving pairs (`x ≢ 0, y ≢ 0, x + y ≡ 0 mod q`). -/
inductive AtomQ where
  | keep (x : Nat) : AtomQ
  | pair (x y : Nat) : AtomQ

def AtomQ.valid (q : Nat) : AtomQ → Prop
  | .keep x => x % q = 0
  | .pair x y => x % q ≠ 0 ∧ y % q ≠ 0 ∧ (x + y) % q = 0

def AtomQ.toList : AtomQ → List Nat
  | .keep x => [x]
  | .pair x y => [x, y]

def atomsQFlatten : List AtomQ → List Nat
  | [] => []
  | a :: as => a.toList ++ atomsQFlatten as

def countKeepAtoms : List AtomQ → Nat
  | [] => 0
  | .keep _ :: as => countKeepAtoms as + 1
  | .pair _ _ :: as => countKeepAtoms as

def countPairAtoms : List AtomQ → Nat
  | [] => 0
  | .keep _ :: as => countPairAtoms as
  | .pair _ _ :: as => countPairAtoms as + 1

theorem atomsQ_counts (q : Nat) (atoms : List AtomQ) (hval : ∀ a ∈ atoms, a.valid q) :
    (atomsQFlatten atoms).countP (fun x => decide (x % q = 0)) = countKeepAtoms atoms ∧
    (atomsQFlatten atoms).countP (fun x => decide (x % q ≠ 0)) = 2 * countPairAtoms atoms ∧
    (atomsQFlatten atoms).length = countKeepAtoms atoms + 2 * countPairAtoms atoms := by
  induction atoms with
  | nil => simp [atomsQFlatten, countKeepAtoms, countPairAtoms]
  | cons a as ih =>
    have ha := hval a List.mem_cons_self
    have ⟨hK, hP, hL⟩ := ih (fun b hb => hval b (List.mem_cons_of_mem a hb))
    cases a with
    | keep x =>
      have hx0 : x % q = 0 := ha
      simp only [atomsQFlatten, AtomQ.toList, List.singleton_append, List.countP_cons,
                 List.length_cons, countKeepAtoms, countPairAtoms]
      rw [hK, hP, hL]
      simp [hx0]
      omega
    | pair x y =>
      have hx1 : x % q ≠ 0 := ha.1
      have hy1 : y % q ≠ 0 := ha.2.1
      simp only [atomsQFlatten, AtomQ.toList, List.cons_append, List.nil_append, List.countP_cons,
                 List.length_cons, countKeepAtoms, countPairAtoms]
      rw [hK, hP, hL]
      simp [hx1, hy1]
      omega

/-- Prefix-index zero-defect characterization: `keepOut` is monotone in `n`. -/
theorem keepOut_mono (q : Nat) (π : Nat → Nat) (k : Nat) :
    keepOut q k π ≤ keepOut q (k + 1) π := by
  unfold keepOut; simp [sumTo]

/-- If `pairDefect q n π = 0`, then at EVERY intermediate step `k ≤ n`,
    `keepOut q k π = 0` AND `movTotal q k π = 2 * movArr q k π + (if P(k) % q ≠ 0 then 1 else 0)`. -/
theorem zero_defect_prefix_inv (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hdef : pairDefect q n π = 0) :
    ∀ k, k ≤ n →
      keepOut q k π = 0 ∧
      movTotal q k π = 2 * movArr q k π + (if rangeSum π 0 k % q ≠ 0 then 1 else 0) := by
  have hdef_k : ∀ d, d ≤ n →
      keepOut q (n - d) π = 0 ∧
      movTotal q (n - d) π = 2 * movArr q (n - d) π + (if rangeSum π 0 (n - d) % q ≠ 0 then 1 else 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hko : keepOut q n π = 0 := by unfold pairDefect at hdef; omega
      have hme : movExcess q n π = 0 := by unfold pairDefect at hdef; omega
      have hm := two_movArr_le_movTotal q hq n π
      have h0 : rangeSum π 0 n % q = 0 := by
        unfold movExcess at hme
        by_cases hc : rangeSum π 0 n % q = 0
        · exact hc
        · simp [hc] at hm; omega
      unfold movExcess at hme
      exact ⟨hko, by simp [h0]; omega⟩
    | succ d ih =>
      intro hle
      have ⟨hko1, hm1⟩ := ih (by omega)
      have heq : n - d = (n - (d + 1)) + 1 := by omega
      rw [heq] at hko1 hm1
      have hkm := keepOut_mono q π (n - (d + 1))
      have hko0 : keepOut q (n - (d + 1)) π = 0 := by omega
      have hm_le := two_movArr_le_movTotal q hq (n - (d + 1)) π
      have hma : movArr q (n - (d + 1) + 1) π = movArr q (n - (d + 1)) π +
          (if rangeSum π 0 (n - (d + 1)) % q ≠ 0 ∧ rangeSum π 0 (n - (d + 1) + 1) % q = 0 then 1 else 0) := by
        unfold movArr; simp [sumTo]
      have hmt : movTotal q (n - (d + 1) + 1) π = movTotal q (n - (d + 1)) π +
          (if π (n - (d + 1)) % q ≠ 0 then 1 else 0) := by
        unfold movTotal; simp [sumTo]
      rw [hma, hmt] at hm1
      constructor
      · exact hko0
      · by_cases h0 : rangeSum π 0 (n - (d + 1)) % q = 0
        · by_cases hx : π (n - (d + 1)) % q = 0
          · have h1 : rangeSum π 0 (n - (d + 1) + 1) % q = 0 := by
              rw [rangeSum_succ_zero]; exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hx
            simp [h0, hx, h1] at hm1 hm_le ⊢; omega
          · have h1 : rangeSum π 0 (n - (d + 1) + 1) % q ≠ 0 := by
              rw [rangeSum_succ_zero]; exact fun hc => hx ((mod_add_eq_zero_iff q _ _ hq h0).mp hc)
            simp [h0, hx, h1] at hm1 hm_le ⊢; omega
        · by_cases hx : π (n - (d + 1)) % q = 0
          · have h1 : rangeSum π 0 (n - (d + 1) + 1) % q ≠ 0 := by
              rw [rangeSum_succ_zero]; exact mod_add_ne_zero_of_zero q _ _ hq h0 hx
            simp [h0, hx, h1] at hm1 hm_le ⊢; omega
          · by_cases h1 : rangeSum π 0 (n - (d + 1) + 1) % q = 0
            · simp [h0, hx, h1] at hm1 hm_le ⊢; omega
            · simp [h0, hx, h1] at hm1 hm_le ⊢; omega
  intro k hk
  have ⟨hko, hme⟩ := hdef_k (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at hko hme
  exact ⟨hko, hme⟩

/-- **Theorem 3 (Zero-Defect Atomic `(Keep, Pair)` Factorization for EVERY `q ≥ 2`).**
    If `pairDefect q n π = 0` (equivalently colour `0` achieves the extreme `2 z_0 = n + K + 2`),
    then `sliceList π 0 n` factorizes into valid `AtomQ.keep` (`x ≡ 0 mod q`) and
    `AtomQ.pair` (`x ≢ 0, y ≢ 0, x + y ≡ 0 mod q`) atoms, with `countKeep = K` and `2 * countPair = M`. -/
theorem zero_defect_atomic_decomp (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hdef : pairDefect q n π = 0) :
    ∃ atoms : List AtomQ,
      (∀ a ∈ atoms, a.valid q) ∧
      atomsQFlatten atoms = sliceList π 0 n ∧
      countKeepAtoms atoms = keepTotal q n π ∧
      2 * countPairAtoms atoms = movTotal q n π := by
  have hinv := zero_defect_prefix_inv q hq n π hdef
  have hbuild : ∀ len start, start + len = n → rangeSum π 0 start % q = 0 →
      ∃ atoms : List AtomQ,
        (∀ a ∈ atoms, a.valid q) ∧ atomsQFlatten atoms = sliceList π start len := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      intro start hsum h0
      cases len with
      | zero =>
        exact ⟨[], by simp, by simp [atomsQFlatten, sliceList]⟩
      | succ k =>
        by_cases hx : π start % q = 0
        · have hnext0 : rangeSum π 0 (start + 1) % q = 0 := by
            rw [rangeSum_succ_zero]; exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hx
          obtain ⟨atoms, hval, hflat⟩ := ih k (by omega) (start + 1) (by omega) hnext0
          refine ⟨AtomQ.keep (π start) :: atoms, ?_, ?_⟩
          · intro a ha
            simp only [List.mem_cons] at ha
            rcases ha with rfl | hm
            · exact hx
            · exact hval a hm
          · rw [sliceList_succ_left]; simp [atomsQFlatten, AtomQ.toList, hflat]
        · -- `π start % q ≠ 0`, so `P(start + 1) % q ≠ 0`, hence `start + 1 < n` (since `P(n) % q = 0`)
          have h1_ne : rangeSum π 0 (start + 1) % q ≠ 0 := by
            rw [rangeSum_succ_zero]; exact fun hc => hx ((mod_add_eq_zero_iff q _ _ hq h0).mp hc)
          have hn0 : rangeSum π 0 n % q = 0 := by
            have ⟨_, hmn⟩ := hinv n (Nat.le_refl n)
            have hme : movExcess q n π = 0 := by unfold pairDefect at hdef; omega
            unfold movExcess at hme
            by_cases hc : rangeSum π 0 n % q = 0
            · exact hc
            · simp [hc] at hmn; omega
          cases k with
          | zero =>
            have heq : start + 1 = n := by omega
            rw [heq] at h1_ne
            exact absurd hn0 h1_ne
          | succ k' =>
            -- Must have `π (start + 1) % q ≠ 0` (else `keepOut` increases!)
            have hy : π (start + 1) % q ≠ 0 := by
              intro hy0
              have ⟨hko2, _⟩ := hinv (start + 2) (by omega)
              have hstep : keepOut q (start + 2) π = keepOut q (start + 1) π +
                  (if rangeSum π 0 (start + 1) % q ≠ 0 ∧ π (start + 1) % q = 0 then 1 else 0) := by
                unfold keepOut; simp [sumTo]
              rw [hstep] at hko2
              simp [h1_ne, hy0] at hko2
            -- Must have `P(start + 2) % q = 0` (else `movTotal` increases by 1 without `movArr` increasing!)
            have h2_eq : rangeSum π 0 (start + 2) % q = 0 := by
              have ⟨_, hm1⟩ := hinv (start + 1) (by omega)
              have ⟨_, hm2⟩ := hinv (start + 2) (by omega)
              have hma : movArr q (start + 2) π = movArr q (start + 1) π +
                  (if rangeSum π 0 (start + 1) % q ≠ 0 ∧ rangeSum π 0 (start + 2) % q = 0 then 1 else 0) := by
                unfold movArr; simp [sumTo]
              have hmt : movTotal q (start + 2) π = movTotal q (start + 1) π +
                  (if π (start + 1) % q ≠ 0 then 1 else 0) := by
                unfold movTotal; simp [sumTo]
              rw [hma, hmt] at hm2
              by_cases h2 : rangeSum π 0 (start + 2) % q = 0
              · exact h2
              · simp [h1_ne, hy, h2] at hm1 hm2; omega
            -- Therefore `(π start + π (start + 1)) % q = 0`!
            have hpair_sum : (π start + π (start + 1)) % q = 0 := by
              have he2 : rangeSum π 0 (start + 2) = rangeSum π 0 start + (π start + π (start + 1)) := by
                rw [rangeSum_succ_zero, rangeSum_succ_zero]; omega
              rw [he2] at h2_eq
              exact (mod_add_eq_zero_iff q _ _ hq h0).mp h2_eq
            obtain ⟨atoms, hval, hflat⟩ := ih k' (by omega) (start + 2) (by omega) h2_eq
            refine ⟨AtomQ.pair (π start) (π (start + 1)) :: atoms, ?_, ?_⟩
            · intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | hm
              · exact ⟨hx, hy, hpair_sum⟩
              · exact hval a hm
            · rw [sliceList_succ_left, sliceList_succ_left]
              simp only [atomsQFlatten, AtomQ.toList, List.cons_append, List.nil_append]
              have e2 : start + 1 + 1 = start + 2 := by omega
              rw [e2, hflat]
  obtain ⟨atoms, hval, hflat⟩ := hbuild n 0 (by omega) (by simp [rangeSum])
  have ⟨hK, hP, hL⟩ := atomsQ_counts q atoms hval
  have hkeep : keepTotal q n π = (sliceList π 0 n).countP (fun x => decide (x % q = 0)) :=
    keepTotal_eq_countP_slice q n π
  have hkm := keepTotal_add_movTotal q n π
  have hlen : (sliceList π 0 n).length = n := by unfold sliceList; simp
  rw [← hflat] at hkeep hlen
  exact ⟨atoms, hval, hflat, by omega, by omega⟩

/-- Converse: any sequence flattening valid `AtomQ` atoms has zero defect (`pairDefect = 0`). -/
theorem atomic_decomp_zero_defect (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (atoms : List AtomQ) (hval : ∀ a ∈ atoms, a.valid q) (hflat : atomsQFlatten atoms = sliceList π 0 n) :
    pairDefect q n π = 0 ∧ 2 * clsQ q π 0 (n + 1) = n + keepTotal q n π + 2 := by
  have hstep : ∀ (as : List AtomQ) (start len : Nat),
      (∀ a ∈ as, a.valid q) →
      atomsQFlatten as = sliceList π start len →
      rangeSum π 0 start % q = 0 →
      keepOut q (start + len) π = keepOut q start π ∧
      2 * (movArr q (start + len) π - movArr q start π) = movTotal q (start + len) π - movTotal q start π ∧
      movArr q start π ≤ movArr q (start + len) π ∧
      movTotal q start π ≤ movTotal q (start + len) π ∧
      rangeSum π 0 (start + len) % q = 0 := by
    intro as
    induction as with
    | nil =>
      intro start len _ hfl h0
      have hlen : len = 0 := by
        have := congrArg List.length hfl
        simp [atomsQFlatten, sliceList] at this
        omega
      subst hlen
      simp [h0]
    | cons a rest ih =>
      intro start len hvas hfl h0
      have ha := hvas a List.mem_cons_self
      have hvr : ∀ b ∈ rest, b.valid q := fun b hb => hvas b (List.mem_cons_of_mem a hb)
      cases a with
      | keep x =>
        have hlen_pos : 1 ≤ len := by
          have := congrArg List.length hfl
          simp [atomsQFlatten, AtomQ.toList, sliceList] at this
          omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hlen_pos
        rw [sliceList_succ_left] at hfl
        simp only [atomsQFlatten, AtomQ.toList, List.singleton_append, List.cons.injEq] at hfl
        rcases hfl with ⟨hx_eq, hrest⟩
        have hx0 : π start % q = 0 := by rw [← hx_eq]; exact ha
        have h1 : rangeSum π 0 (start + 1) % q = 0 := by
          rw [rangeSum_succ_zero]; exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hx0
        have ⟨hko, hma_eq, hma_le, hmt_le, hend0⟩ := ih (start + 1) k hvr hrest h1
        have he : start + (k + 1) = start + 1 + k := by omega
        have hko1 : keepOut q (start + 1) π = keepOut q start π := by
          unfold keepOut; simp [sumTo, h0]
        have hma1 : movArr q (start + 1) π = movArr q start π := by
          unfold movArr; simp [sumTo, h0]
        have hmt1 : movTotal q (start + 1) π = movTotal q start π := by
          unfold movTotal; simp [sumTo, hx0]
        rw [he]
        exact ⟨by omega, by omega, by omega, by omega, hend0⟩
      | pair x y =>
        have hlen_ge2 : 2 ≤ len := by
          have := congrArg List.length hfl
          simp [atomsQFlatten, AtomQ.toList, sliceList] at this
          omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hlen_ge2
        rw [show k + 2 = (k + 1) + 1 by omega, sliceList_succ_left, sliceList_succ_left] at hfl
        simp only [atomsQFlatten, AtomQ.toList, List.cons_append, List.nil_append, List.cons.injEq] at hfl
        rcases hfl with ⟨hx_eq, hy_eq, hrest⟩
        have hx1 : π start % q ≠ 0 := by rw [← hx_eq]; exact ha.1
        have hy1 : π (start + 1) % q ≠ 0 := by rw [← hy_eq]; exact ha.2.1
        have hxy0 : (π start + π (start + 1)) % q = 0 := by rw [← hx_eq, ← hy_eq]; exact ha.2.2
        have h1_ne : rangeSum π 0 (start + 1) % q ≠ 0 := by
          rw [rangeSum_succ_zero]; exact fun hc => hx1 ((mod_add_eq_zero_iff q _ _ hq h0).mp hc)
        have h2_eq : rangeSum π 0 (start + 2) % q = 0 := by
          have he2 : rangeSum π 0 (start + 2) = rangeSum π 0 start + (π start + π (start + 1)) := by
            rw [rangeSum_succ_zero, rangeSum_succ_zero]; omega
          rw [he2]
          exact (mod_add_eq_zero_iff q _ _ hq h0).mpr hxy0
        have he2 : start + 1 + 1 = start + 2 := by omega
        rw [he2] at hrest
        have ⟨hko, hma_eq, hma_le, hmt_le, hend0⟩ := ih (start + 2) k hvr hrest h2_eq
        have he : start + (k + 2) = start + 2 + k := by omega
        have hko2 : keepOut q (start + 2) π = keepOut q start π := by
          unfold keepOut; simp [sumTo, h0, hy1]
        have hma2 : movArr q (start + 2) π = movArr q start π + 1 := by
          unfold movArr; simp [sumTo, h0, h1_ne, h2_eq]
        have hmt2 : movTotal q (start + 2) π = movTotal q start π + 2 := by
          unfold movTotal; simp [sumTo, hx1, hy1]
        rw [he]
        exact ⟨by omega, by omega, by omega, by omega, hend0⟩
  have ⟨hko, hma_eq, _, _, _⟩ := hstep atoms 0 n hval hflat (by simp [rangeSum])
  simp only [Nat.zero_add] at hko hma_eq
  have hko0 : keepOut q 0 π = 0 := by unfold keepOut; simp [sumTo]
  have hma0 : movArr q 0 π = 0 := by unfold movArr; simp [sumTo]
  have hmt0 : movTotal q 0 π = 0 := by unfold movTotal; simp [sumTo]
  have hdef0 : pairDefect q n π = 0 := by
    unfold pairDefect movExcess; omega
  have htot := defect_add_two_cls0 q hq n π
  exact ⟨hdef0, by omega⟩

/-- **IFF Characterization (`zero_defect_iff_atomic`):**
    Colour `0` hits the exact `ColourBound` extreme `2 z_0 = n + K + 2` **iff** `π` factorizes
    into valid `AtomQ.keep` and `AtomQ.pair` atoms. -/
theorem zero_defect_iff_atomic (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    2 * clsQ q π 0 (n + 1) = n + keepTotal q n π + 2 ↔
      ∃ atoms : List AtomQ, (∀ a ∈ atoms, a.valid q) ∧ atomsQFlatten atoms = sliceList π 0 n := by
  have htot := defect_add_two_cls0 q hq n π
  constructor
  · intro heq
    have hdef : pairDefect q n π = 0 := by omega
    obtain ⟨atoms, hval, hflat, _, _⟩ := zero_defect_atomic_decomp q hq n π hdef
    exact ⟨atoms, hval, hflat⟩
  · rintro ⟨atoms, hval, hflat⟩
    exact (atomic_decomp_zero_defect q hq n π atoms hval hflat).2

/-! ## 4. Universal `q`-Colour Variance Ceiling on `E34OE.distinctSumCount` (Scope `ALL`) -/

/-- Multiples of `q` in `[1, T]`: `[q, 2q, …, (T / q) * q]`. -/
def multsQUpTo (q T : Nat) : List Nat :=
  (List.range (T / q)).map fun j => q * (j + 1)

theorem mem_multsQUpTo (q T x : Nat) (_hq : 1 ≤ q) (h1 : 1 ≤ x) (h2 : x ≤ T) (h0 : x % q = 0) :
    x ∈ multsQUpTo q T := by
  simp only [multsQUpTo, List.mem_map, List.mem_range]
  have hdiv : q * (x / q) = x := by
    have := Nat.div_add_mod x q; omega
  have hpos : 1 ≤ x / q := by
    by_cases hz : x / q = 0
    · rw [hz, Nat.mul_zero] at hdiv; omega
    · exact Nat.pos_of_ne_zero hz
  have hle : x / q ≤ T / q := Nat.div_le_div_right h2
  refine ⟨x / q - 1, by omega, ?_⟩
  have e : x / q - 1 + 1 = x / q := by omega
  rw [e, hdiv]

/-- General `q`-colour counting ceiling for ANY positive sequence `π` and ANY `q ≥ 1`. -/
theorem general_bound_q (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    distinctSumCount n π ≤
      rangeSum π 0 n / q + (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP (fun s => decide (s % q ≠ 0))
    (l := (allConsecSums n π).eraseDups)
  have hnon0 : (allConsecSums n π).eraseDups.countP (fun s => decide (s % q ≠ 0)) ≤
      (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
  have hzero : (allConsecSums n π).eraseDups.countP
      (fun a => decide ¬(decide (a % q ≠ 0) = true)) ≤ rangeSum π 0 n / q := by
    rw [List.countP_eq_length_filter]
    have hle := length_le_of_nodup_subset (l₂ := multsQUpTo q (rangeSum π 0 n))
      (l₁ := (allConsecSums n π).eraseDups.filter (fun a => decide ¬(decide (a % q ≠ 0) = true)))
      (List.Nodup.sublist (List.filter_sublist (p := fun a => decide ¬(decide (a % q ≠ 0) = true))) hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨b1, b2⟩ := sum_bounds n π hpos x (hmem x hx.1)
        apply mem_multsQUpTo q _ x hq b1 b2
        have h2 := hx.2
        by_cases h0 : x % q = 0
        · exact h0
        · simp [h0] at h2)
    have hlen : (multsQUpTo q (rangeSum π 0 n)).length = rangeSum π 0 n / q := by
      simp [multsQUpTo]
    omega
  unfold distinctSumCount
  omega

/-- Helper: `∑_{c < q} z_c (z_c - 1) + ∑_{c < q} z_c = ∑_{c < q} z_c²`. -/
theorem sumTo_sq_sub_eq (f : Nat → Nat) (m : Nat) :
    sumTo (fun c => f c * (f c - 1)) m + sumTo f m = sumTo (fun c => f c * f c) m := by
  rw [← sumTo_add]
  apply sumTo_ext
  intro c _
  cases h : f c with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have e : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
    exact e.symm

/-- **Theorem 4a (Universal `q`-Colour Variance Ceiling — Scope `ALL`).**
    For EVERY modulus `q ≥ 1`, length `n`, and positive sequence `π`:
    `2q · S(n, π) + q ∑_{c < q} z_c² ≤ 2T + q(n + 1)²`. -/
theorem all_colours_variance_bound (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    2 * q * distinctSumCount n π + q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q ≤
      2 * rangeSum π 0 n + q * ((n + 1) * (n + 1)) := by
  have hgen := general_bound_q q hq n π hpos
  have hdiff := diffRunsQ_master q hq n π
  have hsum := clsQ_sum q hq π (n + 1)
  have hsq := sumTo_sq_sub_eq (fun c => clsQ q π c (n + 1)) q
  have hdiv : q * (rangeSum π 0 n / q) ≤ rangeSum π 0 n := Nat.mul_div_le (rangeSum π 0 n) q
  have h1 : 2 * q * distinctSumCount n π ≤
      2 * (q * (rangeSum π 0 n / q)) +
      q * (2 * (allConsecSums n π).countP (fun s => decide (s % q ≠ 0))) := by
    have hm := Nat.mul_le_mul_left (2 * q) hgen
    rw [Nat.mul_add] at hm
    have e1 : 2 * q * (rangeSum π 0 n / q) = 2 * (q * (rangeSum π 0 n / q)) := Nat.mul_assoc _ _ _
    have e2 : 2 * q * (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) =
        q * (2 * (allConsecSums n π).countP (fun s => decide (s % q ≠ 0))) := by
      rw [Nat.mul_comm 2 q, Nat.mul_assoc]
    rw [e1, e2] at hm
    exact hm
  have h2 : q * (2 * (allConsecSums n π).countP (fun s => decide (s % q ≠ 0))) +
      q * sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q =
      q * (n * (n + 1)) := by
    rw [← Nat.mul_add, hdiff]
  have h3 : q * sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q + q * (n + 1) =
      q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q := by
    have hqsq := congrArg (q * ·) hsq
    rw [Nat.mul_add, hsum] at hqsq
    exact hqsq
  have h4 : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h5 : q * (n * (n + 1)) + q * (n + 1) = q * ((n + 1) * (n + 1)) := by
    rw [← Nat.mul_add, h4]
  omega

/-- Extract one distinguished colour `a < q` from `sumTo f q`. -/
theorem sumTo_extract (f : Nat → Nat) (q a : Nat) (ha : a < q) :
    sumTo f q = f a + sumTo (fun i => f (if i < a then i else i + 1)) (q - 1) := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases heq : a = m
    · subst heq
      simp only [sumTo, Nat.add_sub_cancel]
      rw [Nat.add_comm]
      congr 1
      apply sumTo_ext
      intro i hi
      simp [hi]
    · have hlt : a < m := by omega
      have hrec := ih hlt
      have hm1 : m ≥ 1 := by omega
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      simp only [sumTo]
      rw [hrec, hsub]
      simp only [sumTo]
      have hge : ¬(m - 1 < a) := by omega
      have hlast : m - 1 + 1 = m := by omega
      simp only [hge, ↓reduceIte, hlast]
      omega

/-- **Theorem 4b (Single Major-Colour Variance Ceiling — Scope `ALL`).**
    For EVERY `q ≥ 2`, `n`, positive sequence `π`, and ANY colour `a < q`:
    `2q(q - 1) · S(n, π) + |q z_a - (n + 1)|² ≤ 2(q - 1) T + (q - 1)² (n + 1)²`. -/
theorem major_colour_variance_bound (q : Nat) (hq : 2 ≤ q) (a : Nat) (ha : a < q)
    (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    2 * q * (q - 1) * distinctSumCount n π + natSqDiff (q * clsQ q π a (n + 1)) (n + 1) ≤
      2 * (q - 1) * rangeSum π 0 n + (q - 1) * (q - 1) * ((n + 1) * (n + 1)) := by
  have hall := all_colours_variance_bound q (by omega) n π hpos
  let f : Nat → Nat := fun c => clsQ q π c (n + 1)
  let g : Nat → Nat := fun i => f (if i < a then i else i + 1)
  have hsum_ext : sumTo f q = f a + sumTo g (q - 1) := sumTo_extract f q a ha
  have hsq_ext := sumTo_extract (fun c => f c * f c) q a ha
  have hsum : sumTo f q = n + 1 := clsQ_sum q (by omega) π (n + 1)
  have hcs := cauchy_schwarz_sumTo g (q - 1)
  have hza_le : f a ≤ n + 1 := by omega
  have hg_sum : sumTo g (q - 1) = n + 1 - f a := by omega
  have hall_mul := Nat.mul_le_mul_left (q - 1) hall
  rw [Nat.mul_add, Nat.mul_add] at hall_mul
  have hsq_lb : (q - 1) * (f a * f a) + (n + 1 - f a) * (n + 1 - f a) ≤
      (q - 1) * sumTo (fun c => f c * f c) q := by
    rw [hsq_ext, Nat.mul_add]
    have hg_sq : sumTo (fun i => g i * g i) (q - 1) =
        sumTo (fun i => f (if i < a then i else i + 1) * f (if i < a then i else i + 1)) (q - 1) := rfl
    rw [← hg_sq, ← hg_sum]
    exact Nat.add_le_add_left hcs _
  let z := f a
  let N := n + 1
  have halg : q * ((q - 1) * (z * z) + (N - z) * (N - z)) =
      natSqDiff (q * z) N + (q - 1) * (N * N) := by
    have h1 := natSqDiff_add_two_mul (q * z) N
    have h2 := natSqDiff_add_two_mul N z
    rw [natSqDiff_of_ge N z hza_le] at h2
    have e_lhs : q * ((q - 1) * (z * z) + (N - z) * (N - z)) + 2 * (q * z * N) =
        (q * z) * (q * z) + q * (N * N) := by
      have hq_sq : q * ((q - 1) * (z * z)) + q * (z * z) = (q * z) * (q * z) := by
        have hq1 : (q - 1) + 1 = q := by omega
        calc q * ((q - 1) * (z * z)) + q * (z * z)
            = q * ((q - 1) * (z * z) + 1 * (z * z)) := by rw [Nat.mul_add, Nat.one_mul]
          _ = q * (((q - 1) + 1) * (z * z)) := by rw [← Nat.add_mul]
          _ = q * (q * (z * z)) := by rw [hq1]
          _ = (q * q) * (z * z) := (Nat.mul_assoc _ _ _).symm
          _ = (q * z) * (q * z) := by
              calc (q * q) * (z * z) = q * (q * (z * z)) := Nat.mul_assoc _ _ _
                _ = q * ((q * z) * z) := by rw [Nat.mul_assoc q z z]
                _ = q * (z * (q * z)) := by rw [Nat.mul_comm (q * z) z]
                _ = (q * z) * (q * z) := by rw [Nat.mul_assoc]
      have hq_h2 := congrArg (q * ·) h2
      rw [Nat.mul_add, Nat.mul_add] at hq_h2
      have e_mid : q * (2 * (N * z)) = 2 * (q * z * N) := by
        calc q * (2 * (N * z)) = 2 * (q * (N * z)) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
          _ = 2 * (q * (z * N)) := by rw [Nat.mul_comm N z]
          _ = 2 * (q * z * N) := by rw [Nat.mul_assoc q z N]
      rw [e_mid] at hq_h2
      rw [Nat.mul_add]
      omega
    have e_rhs : natSqDiff (q * z) N + (q - 1) * (N * N) + 2 * (q * z * N) =
        (q * z) * (q * z) + q * (N * N) := by
      have hqN : (q - 1) * (N * N) + N * N = q * (N * N) := by
        have hq1 : (q - 1) + 1 = q := by omega
        calc (q - 1) * (N * N) + N * N = (q - 1) * (N * N) + 1 * (N * N) := by rw [Nat.one_mul]
          _ = ((q - 1) + 1) * (N * N) := (Nat.add_mul _ _ _).symm
          _ = q * (N * N) := by rw [hq1]
      omega
    omega
  have hcomb : (q - 1) * (2 * q * distinctSumCount n π) +
      (natSqDiff (q * z) N + (q - 1) * (N * N)) ≤
      (q - 1) * (2 * rangeSum π 0 n) + (q - 1) * (q * (N * N)) := by
    have hq_lb := Nat.mul_le_mul_left q hsq_lb
    rw [halg] at hq_lb
    have e_swap : q * ((q - 1) * sumTo (fun c => f c * f c) q) =
        (q - 1) * (q * sumTo (fun c => f c * f c) q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q (q - 1), Nat.mul_assoc]
    rw [e_swap] at hq_lb
    exact Nat.le_trans (Nat.add_le_add_left hq_lb _) hall_mul
  have e_s : (q - 1) * (2 * q * distinctSumCount n π) = 2 * q * (q - 1) * distinctSumCount n π := by
    calc (q - 1) * (2 * q * distinctSumCount n π)
        = ((q - 1) * (2 * q)) * distinctSumCount n π := (Nat.mul_assoc _ _ _).symm
      _ = (2 * q * (q - 1)) * distinctSumCount n π := by rw [Nat.mul_comm (q - 1) (2 * q)]
  have e_t : (q - 1) * (2 * rangeSum π 0 n) = 2 * (q - 1) * rangeSum π 0 n := by
    rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) 2, Nat.mul_assoc]
  have e_n : (q - 1) * (q * (N * N)) = (q - 1) * (q - 1) * (N * N) + (q - 1) * (N * N) := by
    have hq1 : (q - 1) + 1 = q := by omega
    calc (q - 1) * (q * (N * N))
        = (q - 1) * (((q - 1) + 1) * (N * N)) := by rw [hq1]
      _ = (q - 1) * ((q - 1) * (N * N) + N * N) := by rw [Nat.add_mul, Nat.one_mul]
      _ = (q - 1) * ((q - 1) * (N * N)) + (q - 1) * (N * N) := Nat.mul_add _ _ _
      _ = (q - 1) * (q - 1) * (N * N) + (q - 1) * (N * N) := by rw [Nat.mul_assoc]
  rw [e_s, e_t, e_n] at hcomb
  dsimp only [z, N, f] at hcomb
  omega

/-- **Corollary (`mod3_missing_colour_5_12`, Scope `ALL`):**
    Any permutation `IsPerm n π` that omits ANY one colour mod 3 (`clsQ 3 π c (n + 1) = 0`)
    automatically satisfies `24 · S ≤ 10 n² + 18n + 6` (`5/12 = 0.4167 < 0.437241`). -/
theorem mod3_missing_colour_5_12 (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (c : Nat) (hc : c < 3) (hzero : clsQ 3 π c (n + 1) = 0) :
    24 * distinctSumCount n π ≤ 10 * (n * n) + 18 * n + 6 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound 3 (by omega) c hc n π hpos
  have hT := total_le n π hp
  rw [hzero, Nat.mul_zero, natSqDiff_of_le 0 (n + 1) (Nat.zero_le _)] at hm
  simp only [Nat.sub_zero] at hm
  -- `12 * S + (n+1)^2 ≤ 4 * T + 4 * (n+1)^2`, so `12 * S ≤ 4 * T + 3 * (n+1)^2`
  -- Multiply by 2: `24 * S ≤ 8 * T + 6 * (n+1)^2 ≤ 4 * n * (n+1) + 6 * (n+1)^2 = 10n^2 + 16n + 6`
  have e_nn : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have e_n1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
  rw [e_nn] at hm
  rw [e_n1] at hT
  omega

/-! ## 4c. Book Theorem 3.3 — Multi-Colour Variance Ceiling `< 7/16` & Sharp Mod-3 Threshold

`major_colour_variance_bound` keeps ONE colour `a` exactly and replaces the other `q - 1` colours by
their Cauchy–Schwarz average. Book Theorem 3.3 keeps EVERY colour. Write `N = n + 1`,
`A_r = clsQ q π r N` (the number of prefix sums `P_0, …, P_n` that are `≡ r mod q`) and
  `V = ∑_{r < q} (q A_r - N)²`   (the colour-collision excess; `V = q² ∑ A_r² - q N²`).
Then `all_colours_variance_bound` is EQUIVALENT to the exact multi-colour ceiling
  `2q² · S + V ≤ 2q · T + q(q - 1) N²`               (`multi_colour_variance_bound`),
so on a permutation `S ≤ n²/2 - V/(2q²) + O(n)`, and
  `8V > q² n²  ⟹  16 S < 7 n² + 16 n + 8`, i.e. `S < (7/16) n² + O(n)`  (`multi_colour_lt_seven_sixteenths`).
Any margin `8V ≥ q² n² + E` is paid back exactly: `16 q² S + E ≤ q² (7n² + 16n + 8)`.

Because `∑_{r ≠ a} (q A_r - N) = -(q A_a - N)`, Cauchy–Schwarz gives `V ≥ q/(q - 1) · (q A_a - N)²`, and
substituting this recovers `major_colour_variance_bound` exactly; so the multi-colour form never loses.
It is strictly stronger on spread-out profiles (`book_3_3_certificates`, `q4_profile_ceiling`,
`q5_profile_ceiling`):
* `Q₄ = (7, 7, 1, 1)/16`: `V/N² = 9/4 > 2 = 4²/8`, so `S ≤ (55/128) N²`, whereas the best single colour
  only reaches `4/3 · 9/16 = 3/4 < 2` and cannot get below `7/16`;
* `Q₅ = (0, 0, 1, 2, 2)/5`: `V/N² = 4 > 25/8`, so `S ≤ (21/50) N²`, whereas a single colour gives `5/4 < 25/8`.

At `q = 3` the threshold is sharp and needs no `√3` (`mod3_sharp_threshold`):
  `4 (N - 3 A_r)² ≥ 3 N² + E  ⟹  48 S + E ≤ 21 n² + 34 n + 13`,
and `4 (N - 3A)² ≥ 3 N²` with `3A ≤ N` is exactly `A ≤ (2 - √3)/6 · N ≈ 0.044658 N`. The least integer
rule is `23 · A_r ≤ n` (`1/23 < (2 - √3)/6 < 1/22` is `3 · 23² < 4 · 20²` and `4 · 19² < 3 · 22²`), which
gives `6348 S ≤ 2774 n² + 4370 n + 1587` (`mod3_near_missing_colour_23`): `S ≤ (1387/3174) n² + O(n)
= 0.436988 n² + O(n)`, strictly below both `7/16 = 0.4375` and `REL-3 = 0.437241`, and
`16 S < 7 n²` outright once `n ≥ 1345`. `mod3_missing_colour_5_12` is the case `A_r = 0`. -/

/-- `q(q - 1) X + q X = q² X` for `q ≥ 1`. -/
theorem q_mul_pred_add (q X : Nat) (hq : 1 ≤ q) : q * (q - 1) * X + q * X = q * q * X := by
  have hq1 : q - 1 + 1 = q := by omega
  calc q * (q - 1) * X + q * X = (q * (q - 1) + q) * X := (Nat.add_mul _ _ _).symm
    _ = q * (q - 1 + 1) * X := by rw [Nat.mul_add, Nat.mul_one]
    _ = q * q * X := by rw [hq1]

/-- Exact expansion: `∑_{c < m} |q f_c - N|² + 2qN · ∑_{c < m} f_c = q² ∑_{c < m} f_c² + m N²`. -/
theorem sumTo_natSqDiff_expand (q N : Nat) (f : Nat → Nat) (m : Nat) :
    sumTo (fun c => natSqDiff (q * f c) N) m + 2 * (q * N) * sumTo f m =
      q * q * sumTo (fun c => f c * f c) m + m * (N * N) := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo]
    have h := natSqDiff_add_two_mul (q * f m) N
    have e1 : q * f m * (q * f m) = q * q * (f m * f m) := by ac_rfl
    have e2 : 2 * (q * f m * N) = 2 * (q * N) * f m := by ac_rfl
    rw [Nat.mul_add (2 * (q * N)), Nat.mul_add (q * q), Nat.add_mul m 1 (N * N), Nat.one_mul]
    omega

/-- **Theorem 4c (Book Theorem 3.3, Multi-Colour Variance Ceiling — Scope `ALL`).**
    For EVERY `q ≥ 1`, `n`, and positive sequence `π`, with `V = ∑_{r < q} |q A_r - (n + 1)|²`:
    `2q² · S(n, π) + V ≤ 2q · T + q(q - 1)(n + 1)²`. -/
theorem multi_colour_variance_bound (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    2 * q * q * distinctSumCount n π +
      sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q ≤
      2 * q * rangeSum π 0 n + q * (q - 1) * ((n + 1) * (n + 1)) := by
  have hall := all_colours_variance_bound q hq n π hpos
  have hid : sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q +
      2 * (q * (n + 1)) * sumTo (fun c => clsQ q π c (n + 1)) q =
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q +
        q * ((n + 1) * (n + 1)) :=
    sumTo_natSqDiff_expand q (n + 1) (fun c => clsQ q π c (n + 1)) q
  rw [clsQ_sum q hq π (n + 1)] at hid
  have hmul := Nat.mul_le_mul_left q hall
  rw [Nat.mul_add, Nat.mul_add] at hmul
  have a1 : q * (2 * q * distinctSumCount n π) = 2 * q * q * distinctSumCount n π := by ac_rfl
  have a2 : q * (q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q) =
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q := by ac_rfl
  have a3 : q * (2 * rangeSum π 0 n) = 2 * q * rangeSum π 0 n := by ac_rfl
  have a4 : q * (q * ((n + 1) * (n + 1))) = q * q * ((n + 1) * (n + 1)) := by ac_rfl
  have a5 : 2 * (q * (n + 1)) * (n + 1) = 2 * (q * ((n + 1) * (n + 1))) := by ac_rfl
  have a6 := q_mul_pred_add q ((n + 1) * (n + 1)) hq
  omega

/-- **Corollary (multi-colour ceiling on permutations):** `2q² · S + V ≤ q n(n + 1) + q(q - 1)(n + 1)²`. -/
theorem multi_colour_variance_perm (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) :
    2 * q * q * distinctSumCount n π +
      sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q ≤
      q * (n * (n + 1)) + q * (q - 1) * ((n + 1) * (n + 1)) := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := multi_colour_variance_bound q hq n π hpos
  have hT := Nat.mul_le_mul_left q (total_le n π hp)
  have e : q * (2 * rangeSum π 0 n) = 2 * q * rangeSum π 0 n := by ac_rfl
  rw [e] at hT
  omega

/-- **Book Theorem 3.3 (`7/16` form, Scope `ALL`):** if `8V ≥ q² n² + E` then
    `16 q² · S + E ≤ q² (7 n² + 16 n + 8)`. Every unit of collision excess beyond `q² n²/8`
    is paid back one-for-one below `(7/16) n²`. -/
theorem multi_colour_seven_sixteenths (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (E : Nat)
    (hV : q * q * (n * n) + E ≤
      8 * sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q) :
    16 * (q * q) * distinctSumCount n π + E ≤ q * q * (7 * (n * n) + 16 * n + 8) := by
  have h := multi_colour_variance_perm q hq n π hp
  have a6 := q_mul_pred_add q ((n + 1) * (n + 1)) hq
  have hnn : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
  have hqnn := Nat.mul_le_mul_left q hnn
  have en : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have eW : q * q * ((n + 1) * (n + 1)) = q * q * (n * n) + 2 * (q * q * n) + q * q := by
    rw [en, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (q * q) 2 n]
  have eU : q * q * (7 * (n * n) + 16 * n + 8) =
      7 * (q * q * (n * n)) + 16 * (q * q * n) + 8 * (q * q) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (q * q) 7 (n * n),
      Nat.mul_left_comm (q * q) 16 n, Nat.mul_comm (q * q) 8]
  have h16 : 16 * (q * q) * distinctSumCount n π = 16 * (q * q * distinctSumCount n π) :=
    Nat.mul_assoc 16 (q * q) (distinctSumCount n π)
  have h2 : 2 * q * q * distinctSumCount n π = 2 * (q * q * distinctSumCount n π) := by ac_rfl
  omega

/-- **Book Theorem 3.3 (strict form):** `∑_{r < q} (q A_r - (n + 1))² > (q²/8) n²` forces
    `16 S < 7 n² + 16 n + 8`, i.e. `S < (7/16) n² + O(n)`. -/
theorem multi_colour_lt_seven_sixteenths (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π)
    (hV : q * q * (n * n) <
      8 * sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q) :
    16 * distinctSumCount n π < 7 * (n * n) + 16 * n + 8 := by
  have h := multi_colour_seven_sixteenths q hq n π hp 1 (by omega)
  rcases Nat.lt_or_ge (16 * distinctSumCount n π) (7 * (n * n) + 16 * n + 8) with hlt | hge
  · exact hlt
  · have hm := Nat.mul_le_mul_left (q * q) hge
    have e : q * q * (16 * distinctSumCount n π) = 16 * (q * q) * distinctSumCount n π := by ac_rfl
    omega

theorem sumTo_four (f : Nat → Nat) : sumTo f 4 = f 0 + f 1 + f 2 + f 3 := by
  have h : sumTo f 4 = 0 + f 0 + f 1 + f 2 + f 3 := rfl
  rw [h, Nat.zero_add]

theorem sumTo_five (f : Nat → Nat) : sumTo f 5 = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : sumTo f 5 = 0 + f 0 + f 1 + f 2 + f 3 + f 4 := rfl
  rw [h, Nat.zero_add]

/-- **`Q₄` profile (mod 4, colour counts `(7, 7, 1, 1) · k`, `n + 1 = 16k`):** `V = (9/4) N² > 2 N²`, so
    `128 S + 16 N ≤ 55 N²` (`S ≤ 0.4297 N² < 7/16`). The single-colour bound cannot reach `7/16` here
    (`book_3_3_certificates`). -/
theorem q4_profile_ceiling (k n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hN : n + 1 = 16 * k)
    (h0 : clsQ 4 π 0 (n + 1) = 7 * k) (h1 : clsQ 4 π 1 (n + 1) = 7 * k)
    (h2 : clsQ 4 π 2 (n + 1) = k) (h3 : clsQ 4 π 3 (n + 1) = k) :
    128 * distinctSumCount n π + 16 * (n + 1) ≤ 55 * ((n + 1) * (n + 1)) := by
  have hb := multi_colour_variance_perm 4 (by omega) n π hp
  have hc : natSqDiff 28 16 = 144 ∧ natSqDiff 4 16 = 144 := by decide
  have e7 : natSqDiff (4 * (7 * k)) (16 * k) = k * k * 144 := by
    rw [show 4 * (7 * k) = k * 28 by omega, show 16 * k = k * 16 by omega, ← natSqDiff_mul, hc.1]
  have e1 : natSqDiff (4 * k) (16 * k) = k * k * 144 := by
    rw [show 4 * k = k * 4 by omega, show 16 * k = k * 16 by omega, ← natSqDiff_mul, hc.2]
  rw [sumTo_four, h0, h1, h2, h3, hN, e7, e1, show (4 : Nat) - 1 = 3 from rfl] at hb
  have r1 : 16 * k * (16 * k) = 16 * 16 * (k * k) := Nat.mul_mul_mul_comm 16 k 16 k
  have r2 : n * (16 * k) + 16 * k = 16 * k * (16 * k) := by
    rw [← hN, Nat.add_mul, Nat.one_mul]
  rw [hN]
  omega

/-- **`Q₅` profile (mod 5, colour counts `(0, 0, 1, 2, 2) · k`, `n + 1 = 5k`):** `V = 4 N² > (25/8) N²`, so
    `50 S + 5 N ≤ 21 N²` (`S ≤ 0.42 N² < 7/16`), while a single colour only gives `5/4 < 25/8`. -/
theorem q5_profile_ceiling (k n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hN : n + 1 = 5 * k)
    (h0 : clsQ 5 π 0 (n + 1) = 0) (h1 : clsQ 5 π 1 (n + 1) = 0) (h2 : clsQ 5 π 2 (n + 1) = k)
    (h3 : clsQ 5 π 3 (n + 1) = 2 * k) (h4 : clsQ 5 π 4 (n + 1) = 2 * k) :
    50 * distinctSumCount n π + 5 * (n + 1) ≤ 21 * ((n + 1) * (n + 1)) := by
  have hb := multi_colour_variance_perm 5 (by omega) n π hp
  have hc : natSqDiff 0 5 = 25 ∧ natSqDiff 5 5 = 0 ∧ natSqDiff 10 5 = 25 := by decide
  have ea : natSqDiff (5 * 0) (5 * k) = k * k * 25 := by
    rw [show 5 * 0 = k * 0 by omega, show 5 * k = k * 5 by omega, ← natSqDiff_mul, hc.1]
  have eb : natSqDiff (5 * k) (5 * k) = k * k * 0 := by
    rw [show 5 * k = k * 5 by omega, ← natSqDiff_mul, hc.2.1]
  have ec : natSqDiff (5 * (2 * k)) (5 * k) = k * k * 25 := by
    rw [show 5 * (2 * k) = k * 10 by omega, show 5 * k = k * 5 by omega, ← natSqDiff_mul, hc.2.2]
  rw [sumTo_five, h0, h1, h2, h3, h4, hN, ea, eb, ec, show (5 : Nat) - 1 = 4 from rfl] at hb
  have r1 : 5 * k * (5 * k) = 5 * 5 * (k * k) := Nat.mul_mul_mul_comm 5 k 5 k
  have r2 : n * (5 * k) + 5 * k = 5 * k * (5 * k) := by
    rw [← hN, Nat.add_mul, Nat.one_mul]
  rw [hN]
  omega

/-- **Sharp mod-3 threshold (Scope `ALL`, no `√3`):** for any colour `c < 3` of a permutation,
    `4 (N - 3 A_c)² ≥ 3 N² + E  ⟹  48 S + E ≤ 21 n² + 34 n + 13` (`N = n + 1`).
    With `3 A_c ≤ N` the hypothesis at `E = 0` reads `A_c ≤ (2 - √3)/6 · N`, the exact point where the
    colour-`c` excess alone reaches `7/16`. -/
theorem mod3_sharp_threshold (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (c : Nat) (hc : c < 3)
    (E : Nat)
    (hthr : 3 * ((n + 1) * (n + 1)) + E ≤ 4 * natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) :
    48 * distinctSumCount n π + E ≤ 21 * (n * n) + 34 * n + 13 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound 3 (by omega) c hc n π hpos
  have hT := total_le n π hp
  have e_nn : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have e_n1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
  rw [show (3 : Nat) - 1 = 2 from rfl, e_nn] at hm
  rw [e_nn] at hthr
  rw [e_n1] at hT
  omega

/-- **Near-missing colour mod 3 (`23 · A_c ≤ n`, Scope `ALL`):**
    `6348 · S ≤ 2774 n² + 4370 n + 1587`, i.e. `S ≤ (1387/3174) n² + O(n) = 0.436988 n² + O(n)`,
    strictly below `7/16` and `REL-3 = 0.437241`. -/
theorem mod3_near_missing_colour_23 (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (c : Nat) (hc : c < 3) (hsmall : 23 * clsQ 3 π c (n + 1) ≤ n) :
    6348 * distinctSumCount n π ≤ 2774 * (n * n) + 4370 * n + 1587 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound 3 (by omega) c hc n π hpos
  have hT := total_le n π hp
  have hle : 3 * clsQ 3 π c (n + 1) ≤ n + 1 := by omega
  rw [natSqDiff_of_le _ _ hle, show (3 : Nat) - 1 = 2 from rfl] at hm
  generalize hd : n + 1 - 3 * clsQ 3 π c (n + 1) = d at hm
  have hlow : 20 * n + 23 ≤ 23 * d := by omega
  have hsq := Nat.mul_le_mul hlow hlow
  have e1 : 23 * d * (23 * d) = 23 * 23 * (d * d) := Nat.mul_mul_mul_comm 23 d 23 d
  have e2 : 20 * n * (20 * n) = 20 * 20 * (n * n) := Nat.mul_mul_mul_comm 20 n 20 n
  have e3 : (20 * n + 23) * (20 * n + 23) = 20 * n * (20 * n) + 920 * n + 529 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have e_nn : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have e_n1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
  rw [e_nn] at hm
  rw [e_n1] at hT
  omega

/-- **Near-missing colour mod 3, strict `< 7/16`:** `23 · A_c ≤ n` and `n ≥ 1345` give `16 S < 7 n²`. -/
theorem mod3_near_missing_colour_lt_7_16 (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (c : Nat) (hc : c < 3) (hsmall : 23 * clsQ 3 π c (n + 1) ≤ n) (hn : 1345 ≤ n) :
    16 * distinctSumCount n π < 7 * (n * n) := by
  have h := mod3_near_missing_colour_23 n π hp c hc hsmall
  have hnn : 1345 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- **Exact arithmetic certificates for Book Theorem 3.3.**
    (1) `Q₄ = (7,7,1,1)/16`: multi-colour `8V = 4608 > 4096 = 4² · 16²` (`V/N² = 9/4 > 2`), while every single
        colour has `8 (4 w - 16)² ≤ 4 · 3 · 16²`, so `major_colour_variance_bound` never reaches `7/16`.
    (2) `Q₅ = (0,0,1,2,2)/5`: multi-colour `8V = 800 > 625 = 5² · 5²`, every single colour `8 (5w - 5)² ≤ 5 · 4 · 5²`.
    (3) Sharpness of `23`: `4 (d - 3)² ≤ 3 d²` for every `d < 23` (so `d · A ≤ n` with `d ≤ 22` does not meet the
        threshold asymptotically), but `3 · 23² < 4 · 20²` (`1/23 < (2 - √3)/6 < 1/22`).
    (4) `2774/6348 < 7/16` and `2774/6348 < 0.437241` (`REL-3`). -/
theorem book_3_3_certificates :
    (4 * 4 * (16 * 16) < 8 * (natSqDiff (4 * 7) 16 + natSqDiff (4 * 7) 16 +
        natSqDiff (4 * 1) 16 + natSqDiff (4 * 1) 16) ∧
      8 * natSqDiff (4 * 7) 16 ≤ 4 * 3 * (16 * 16) ∧ 8 * natSqDiff (4 * 1) 16 ≤ 4 * 3 * (16 * 16)) ∧
    (5 * 5 * (5 * 5) < 8 * (natSqDiff (5 * 0) 5 + natSqDiff (5 * 0) 5 + natSqDiff (5 * 1) 5 +
        natSqDiff (5 * 2) 5 + natSqDiff (5 * 2) 5) ∧
      8 * natSqDiff (5 * 0) 5 ≤ 5 * 4 * (5 * 5) ∧ 8 * natSqDiff (5 * 1) 5 ≤ 5 * 4 * (5 * 5) ∧
      8 * natSqDiff (5 * 2) 5 ≤ 5 * 4 * (5 * 5)) ∧
    ((∀ d, d < 23 → 4 * ((d - 3) * (d - 3)) ≤ 3 * (d * d)) ∧ 3 * (23 * 23) < 4 * (20 * 20)) ∧
    (2774 * 16 < 7 * 6348 ∧ 2774 * 1000000 < 437241 * 6348) := by
  decide

/-! ## 4d. Joint Mod-2 × Mod-3 (CRT) Collision Ceiling for Colour-Balanced Permutations

Every bound above uses ONE modulus at a time, so each of them is blind on a permutation that is
balanced mod 2 (`z^{(2)} = (N/2, N/2)`) and mod 3 (`z^{(3)} = (N/3, N/3, N/3)`): there `V_2 = V_3 = 0`
and both `multi_colour_variance_bound`s return `S ≤ n²/2 + O(n)`. Combining the two splits through the
Chinese remainder theorem `ℤ/6 = ℤ/2 × ℤ/3` sees one more quantity: how parity and mod-3 class are
correlated along the prefix walk, measured by the mod-6 counts `z^{(6)}`.

Write `F_q = ∑_{c < q} z_c (z_c - 1)` (ordered same-class prefix pairs mod `q`). Classify every
consecutive sum `s = P_j - P_i` by `s mod 6`:
* `s ≡ 0, 1, 5 (mod 6)`: these distinct values lie in `[1, T]`, which holds at most `(T + 1)/2` of them
  (`crtValList_length`, `crtValList_two_mul_le`);
* `s ≡ 2, 3, 4 (mod 6)`: these are the even sums with `3 ∤ s` and the odd sums with `3 ∣ s`. By the per-value
  identity `[s ≡ 2,3,4] + [2 ∤ s] + [3 ∤ s] = 2 [6 ∤ s]` (`crt_mid_indicator`) and `diffRunsQ_master` at
  `q = 2, 3, 6`, there are exactly `(F_2 + F_3 - 2 F_6)/2` of them, counted with multiplicity.
Hence (`crt_collision_ceiling`, Scope `ALL`, any positive sequence):
  `2 S + 2 F_6 ≤ T + 1 + F_2 + F_3`.
With `V_q = ∑_{c < q} (q z_c - N)²` and `N = n + 1`, on a permutation this is
  `72 S + 2 V_6 + 18 N ≤ 36 N² + 36 + 9 V_2 + 4 V_3`                    (`crt_variance_perm`),
  `9 N² + 18 V_2 + 8 V_3 < 4 V_6  ⟹  16 S < 7 N²`                       (`crt_lt_seven_sixteenths`).

**Colour-balanced permutations** (`n + 1 = 6k`, `z^{(2)} = (3k, 3k)`, `z^{(3)} = (2k, 2k, 2k)`). With the
mod-6 interaction `K = ∑_{c < 6} (z^{(6)}_c - k)²` (`V_6 = 36 K`):
  `72 S + 72 K + 18 N ≤ 36 N² + 36`, i.e. `S ≤ N²/2 - K - N/4 + 1/2`  (`crt_balanced_ceiling`),
  `16 K > N²  ⟹  16 S < 7 N²`                                          (`crt_balanced_lt_seven_sixteenths`).
Equivalently: a colour-balanced permutation with `S ≥ (7/16) N²` must have `K ≤ N²/16 + O(N)`, so parity and
mod-3 class must be nearly independent along its prefix sums.

What this adds over §4c. The mod-2 and mod-3 bounds give nothing here (`V_2 = V_3 = 0`). The `q = 6`
multi-colour bound gives only `S ≤ N²/2 - K/2`. On a balanced profile `K ≤ N²/9`, with equality at
`z^{(6)} ∝ (2, 2, 1, 0, 0, 1)`, so the `q = 6` bound never gets below `4/9 > 7/16` in the balanced box, while
the CRT bound gets down to `7/18 = 0.3889` (`crt_balanced_certificates`). The extreme is attained by actual
permutations: `crtWitness23 ∈ S_23` is exactly balanced mod 2 and mod 3 with `z^{(6)} = (8, 8, 4, 0, 0, 4)`,
and is certified `< 7/16` here but by none of §4c's bounds (`crt_witness_23`). The periodic family behind it
(`synthesis/crt_balanced_check.py`) gives balanced `π ∈ S_{12m - 1}` with ceiling `→ 7/18` for every `m`.

What it does NOT do: when `K ≤ N²/16` (in particular for permutations balanced mod 6, `K = 0`) this gives
nothing below `7/16`. That is a limit of counting by residue classes: the class counts fix how many sums fall in
each group `{0}, {3}, {±1}, {±2} (mod 6)`, and on balanced profiles the count-only bound
`∑_groups min(#sums in group, #values in group within [1, T])` equals `N²/2 - K + O(N)`, the same as here. -/

/-- The values `x ∈ [1, T]` with `x ≡ 0, 1, 5 (mod 6)`, largest first. -/
def crtValList : Nat → List Nat
  | 0 => []
  | T + 1 =>
    if (T + 1) % 6 = 0 ∨ (T + 1) % 6 = 1 ∨ (T + 1) % 6 = 5 then (T + 1) :: crtValList T
    else crtValList T

/-- `#{x ∈ [1, T] : x ≡ 0, 1, 5 (mod 6)} = ⌊(T + 5)/6⌋ + ⌊(T + 1)/6⌋ + ⌊T/6⌋`. -/
theorem crtValList_length (T : Nat) :
    (crtValList T).length = (T + 5) / 6 + (T + 1) / 6 + T / 6 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [crtValList]
    split
    · simp only [List.length_cons]; omega
    · omega

/-- At most half of `[1, T]` (rounded up) is `≡ 0, 1, 5 (mod 6)`. -/
theorem crtValList_two_mul_le (T : Nat) : 2 * (crtValList T).length ≤ T + 1 := by
  rw [crtValList_length]; omega

theorem mem_crtValList (T x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ T)
    (h : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 5) : x ∈ crtValList T := by
  induction T with
  | zero => omega
  | succ T ih =>
    simp only [crtValList]
    by_cases hx : x = T + 1
    · subst hx
      split
      · exact List.mem_cons.mpr (Or.inl rfl)
      · contradiction
    · have hmem := ih (by omega)
      split
      · exact List.mem_cons.mpr (Or.inr hmem)
      · exact hmem

/-- Per-value CRT bookkeeping: `[x ≡ 2,3,4 (6)] + [2 ∤ x] + [3 ∤ x] = 2 · [6 ∤ x]`. -/
theorem crt_mid_indicator (x : Nat) :
    (if decide (x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4) = true then 1 else 0) +
      (if decide (x % 2 ≠ 0) = true then 1 else 0) +
      (if decide (x % 3 ≠ 0) = true then 1 else 0) =
      2 * (if decide (x % 6 ≠ 0) = true then 1 else 0) := by
  rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)
    with h | h | h | h | h | h
  · have h2 : x % 2 = 0 := by omega
    have h3 : x % 3 = 0 := by omega
    rw [h, h2, h3]; decide
  · have h2 : x % 2 = 1 := by omega
    have h3 : x % 3 = 1 := by omega
    rw [h, h2, h3]; decide
  · have h2 : x % 2 = 0 := by omega
    have h3 : x % 3 = 2 := by omega
    rw [h, h2, h3]; decide
  · have h2 : x % 2 = 1 := by omega
    have h3 : x % 3 = 0 := by omega
    rw [h, h2, h3]; decide
  · have h2 : x % 2 = 0 := by omega
    have h3 : x % 3 = 1 := by omega
    rw [h, h2, h3]; decide
  · have h2 : x % 2 = 1 := by omega
    have h3 : x % 3 = 2 := by omega
    rw [h, h2, h3]; decide

/-- List form: `#(≡ 2,3,4 mod 6) + #(odd) + #(3 ∤ ·) = 2 · #(6 ∤ ·)` on any list. -/
theorem countP_crt_identity (l : List Nat) :
    l.countP (fun s => decide (s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4)) +
      l.countP (fun s => decide (s % 2 ≠ 0)) + l.countP (fun s => decide (s % 3 ≠ 0)) =
      2 * l.countP (fun s => decide (s % 6 ≠ 0)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have h := crt_mid_indicator a
    omega

/-- CRT counting ceiling for ANY positive sequence: distinct sums `≡ 0, 1, 5 (mod 6)` are bounded by the
    values available in `[1, T]`, distinct sums `≡ 2, 3, 4 (mod 6)` by the sums of those classes. -/
theorem crt_counting_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    distinctSumCount n π ≤ (crtValList (rangeSum π 0 n)).length +
      (allConsecSums n π).countP (fun s => decide (s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4)) := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP
    (fun s => decide (s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4)) (l := (allConsecSums n π).eraseDups)
  have hmid : (allConsecSums n π).eraseDups.countP
      (fun s => decide (s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4)) ≤
      (allConsecSums n π).countP (fun s => decide (s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
  have hout : (allConsecSums n π).eraseDups.countP
      (fun a => decide ¬(decide (a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4) = true)) ≤
      (crtValList (rangeSum π 0 n)).length := by
    rw [List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨b1, b2⟩ := sum_bounds n π hpos x (hmem x hx.1)
    apply mem_crtValList _ x b1 b2
    have h2 := hx.2
    simp only [decide_eq_true_eq] at h2
    omega
  unfold distinctSumCount
  omega

/-- **Theorem 4d (Joint Mod-2 × Mod-3 CRT Collision Ceiling — Scope `ALL`).**
    For EVERY `n` and positive sequence `π`, with `F_q = ∑_{c < q} z_c (z_c - 1)`:
    `2 S(n, π) + 2 F_6 ≤ T + 1 + F_2 + F_3`. -/
theorem crt_collision_ceiling (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    2 * distinctSumCount n π +
      2 * sumTo (fun c => clsQ 6 π c (n + 1) * (clsQ 6 π c (n + 1) - 1)) 6 ≤
      rangeSum π 0 n + 1 + sumTo (fun c => clsQ 2 π c (n + 1) * (clsQ 2 π c (n + 1) - 1)) 2 +
        sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 := by
  have hc := crt_counting_bound n π hpos
  have hw := crtValList_two_mul_le (rangeSum π 0 n)
  have hid := countP_crt_identity (allConsecSums n π)
  have d2 := diffRunsQ_master 2 (by decide) n π
  have d3 := diffRunsQ_master 3 (by decide) n π
  have d6 := diffRunsQ_master 6 (by decide) n π
  omega

/-- `V_q + q N² = q² (F_q + N)`: the collision count `F_q` in variance form. -/
theorem collision_variance_link (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q + q * ((n + 1) * (n + 1)) =
      q * q * (sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q + (n + 1)) := by
  have hid : sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q +
      2 * (q * (n + 1)) * sumTo (fun c => clsQ q π c (n + 1)) q =
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q +
        q * ((n + 1) * (n + 1)) :=
    sumTo_natSqDiff_expand q (n + 1) (fun c => clsQ q π c (n + 1)) q
  have hsq : sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q +
      sumTo (fun c => clsQ q π c (n + 1)) q =
      sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q :=
    sumTo_sq_sub_eq (fun c => clsQ q π c (n + 1)) q
  rw [clsQ_sum q hq π (n + 1)] at hid hsq
  rw [hsq]
  have a5 : 2 * (q * (n + 1)) * (n + 1) = 2 * (q * ((n + 1) * (n + 1))) := by ac_rfl
  omega

/-- **CRT ceiling, variance form (permutations):** with `V_q = ∑_{c < q} |q z_c - N|²`, `N = n + 1`:
    `72 S + 2 V_6 + 18 N ≤ 36 N² + 36 + 9 V_2 + 4 V_3`. -/
theorem crt_variance_perm (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    72 * distinctSumCount n π +
      2 * sumTo (fun c => natSqDiff (6 * clsQ 6 π c (n + 1)) (n + 1)) 6 + 18 * (n + 1) ≤
      36 * ((n + 1) * (n + 1)) + 36 +
        9 * sumTo (fun c => natSqDiff (2 * clsQ 2 π c (n + 1)) (n + 1)) 2 +
        4 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hc := crt_collision_ceiling n π hpos
  have hT := total_le n π hp
  have l2 := collision_variance_link 2 (by decide) n π
  have l3 := collision_variance_link 3 (by decide) n π
  have l6 := collision_variance_link 6 (by decide) n π
  have h4 : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **CRT `7/16` criterion (permutations):** `9 N² + 18 V_2 + 8 V_3 < 4 V_6 ⟹ 16 S < 7 N²`. -/
theorem crt_lt_seven_sixteenths (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hV : 9 * ((n + 1) * (n + 1)) +
        18 * sumTo (fun c => natSqDiff (2 * clsQ 2 π c (n + 1)) (n + 1)) 2 +
        8 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 <
      4 * sumTo (fun c => natSqDiff (6 * clsQ 6 π c (n + 1)) (n + 1)) 6) :
    16 * distinctSumCount n π < 7 * ((n + 1) * (n + 1)) := by
  have h := crt_variance_perm n π hp
  rcases Nat.lt_or_ge n 1 with h0 | h1
  · have hn : n = 0 := by omega
    subst hn
    have hS : distinctSumCount 0 π = 0 := rfl
    rw [hS]; decide
  · have hNN : 2 * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
    omega

theorem natSqDiff_self (x : Nat) : natSqDiff x x = 0 := by
  unfold natSqDiff; simp

theorem natSqDiff_six_mul (z k : Nat) : natSqDiff (6 * z) (6 * k) = 36 * natSqDiff z k := by
  unfold natSqDiff
  have e1 : 6 * z - 6 * k = 6 * (z - k) := by omega
  have e2 : 6 * k - 6 * z = 6 * (k - z) := by omega
  rw [e1, e2, Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 6 (k - z)]
  omega

/-- **Colour-balanced CRT ceiling.** If `n + 1 = 6k` and `π` is exactly balanced mod 2 (`3k, 3k`) and
    mod 3 (`2k, 2k, 2k`), then with `K = ∑_{c < 6} (z^{(6)}_c - k)²`:
    `72 S + 72 K + 18 N ≤ 36 N² + 36`, i.e. `S ≤ N²/2 - K - N/4 + 1/2`. -/
theorem crt_balanced_ceiling (k n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hN : n + 1 = 6 * k)
    (h20 : clsQ 2 π 0 (n + 1) = 3 * k) (h21 : clsQ 2 π 1 (n + 1) = 3 * k)
    (h30 : clsQ 3 π 0 (n + 1) = 2 * k) (h31 : clsQ 3 π 1 (n + 1) = 2 * k)
    (h32 : clsQ 3 π 2 (n + 1) = 2 * k) :
    72 * distinctSumCount n π + 72 * sumTo (fun c => natSqDiff (clsQ 6 π c (n + 1)) k) 6 +
      18 * (n + 1) ≤ 36 * ((n + 1) * (n + 1)) + 36 := by
  have h := crt_variance_perm n π hp
  have hV2 : sumTo (fun c => natSqDiff (2 * clsQ 2 π c (n + 1)) (n + 1)) 2 = 0 := by
    have e : sumTo (fun c => natSqDiff (2 * clsQ 2 π c (n + 1)) (n + 1)) 2 =
        0 + natSqDiff (2 * clsQ 2 π 0 (n + 1)) (n + 1) +
          natSqDiff (2 * clsQ 2 π 1 (n + 1)) (n + 1) := rfl
    have a0 : 2 * clsQ 2 π 0 (n + 1) = n + 1 := by omega
    have a1 : 2 * clsQ 2 π 1 (n + 1) = n + 1 := by omega
    rw [e, a0, a1, natSqDiff_self]
  have hV3 : sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 = 0 := by
    have e : sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 =
        0 + natSqDiff (3 * clsQ 3 π 0 (n + 1)) (n + 1) +
          natSqDiff (3 * clsQ 3 π 1 (n + 1)) (n + 1) +
          natSqDiff (3 * clsQ 3 π 2 (n + 1)) (n + 1) := rfl
    have a0 : 3 * clsQ 3 π 0 (n + 1) = n + 1 := by omega
    have a1 : 3 * clsQ 3 π 1 (n + 1) = n + 1 := by omega
    have a2 : 3 * clsQ 3 π 2 (n + 1) = n + 1 := by omega
    rw [e, a0, a1, a2, natSqDiff_self]
  have hV6 : sumTo (fun c => natSqDiff (6 * clsQ 6 π c (n + 1)) (n + 1)) 6 =
      36 * sumTo (fun c => natSqDiff (clsQ 6 π c (n + 1)) k) 6 := by
    rw [← sumTo_mul_left]
    apply sumTo_ext
    intro c _
    have h6 := natSqDiff_six_mul (clsQ 6 π c (n + 1)) k
    rw [← hN] at h6
    exact h6
  rw [hV2, hV3, hV6] at h
  omega

/-- **Colour-balanced `< 7/16` criterion:** balanced mod 2 and mod 3 with `16 K > N²` forces
    `16 S < 7 N²`. Neither split alone sees `K`. -/
theorem crt_balanced_lt_seven_sixteenths (k n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hN : n + 1 = 6 * k)
    (h20 : clsQ 2 π 0 (n + 1) = 3 * k) (h21 : clsQ 2 π 1 (n + 1) = 3 * k)
    (h30 : clsQ 3 π 0 (n + 1) = 2 * k) (h31 : clsQ 3 π 1 (n + 1) = 2 * k)
    (h32 : clsQ 3 π 2 (n + 1) = 2 * k)
    (hK : (n + 1) * (n + 1) < 16 * sumTo (fun c => natSqDiff (clsQ 6 π c (n + 1)) k) 6) :
    16 * distinctSumCount n π < 7 * ((n + 1) * (n + 1)) := by
  have h := crt_balanced_ceiling k n π hp hN h20 h21 h30 h31 h32
  omega

/-- **Exact certificates for §4d** on the extreme balanced profile `z^{(6)} = (4, 4, 2, 0, 0, 2)`,
    `N = 12` (`k = 2`; scaled, `(2, 2, 1, 0, 0, 1)/6`):
    (1) it is balanced: mod 2 `(6, 6)`, mod 3 `(4, 4, 4)`;
    (2) `K = 16 = N²/9`, and `16 K > N²`, so the CRT bound certifies `< 7/16`;
    (3) the `q = 6` multi-colour hypothesis `6² N² < 8 V_6` FAILS (`V_6 = 576 = 4 N²`, `8 V_6 = 32 N² < 36 N²`);
    (4) asymptotically the CRT ceiling is `1/2 - 1/9 = 7/18 < 7/16`, the `q = 6` ceiling `1/2 - 1/18 = 4/9 > 7/16`. -/
theorem crt_balanced_certificates :
    (4 + 2 + 0 = 6 ∧ 4 + 0 + 2 = 6 ∧ 4 + 0 = 4 ∧ 4 + 0 = 4 ∧ 2 + 2 = 4) ∧
    (natSqDiff 4 2 + natSqDiff 4 2 + natSqDiff 2 2 + natSqDiff 0 2 + natSqDiff 0 2 + natSqDiff 2 2 = 16 ∧
      12 * 12 = 9 * 16 ∧ 12 * 12 < 16 * 16) ∧
    (8 * (natSqDiff (6 * 4) 12 + natSqDiff (6 * 4) 12 + natSqDiff (6 * 2) 12 + natSqDiff (6 * 0) 12 +
        natSqDiff (6 * 0) 12 + natSqDiff (6 * 2) 12) < 6 * 6 * (12 * 12)) ∧
    (7 * 16 < 7 * 18 ∧ 7 * 9 < 4 * 16) := by
  decide

/-- An explicit colour-balanced permutation of `[1, 23]` (two blocks of the residue pattern
    `0 1 0 4 2 5 1 5 2 3 3 4`, the first without its leading `0`-step). -/
def crtWitness23 (i : Nat) : Nat :=
  [1, 6, 4, 2, 5, 7, 11, 8, 3, 9, 10, 12, 13, 18, 16, 14, 17, 19, 23, 20, 15, 21, 22].getD i 0

theorem crtWitness23_perm : IsPerm 23 crtWitness23 := by
  have h1 : ∀ i, i < 23 → 1 ≤ crtWitness23 i ∧ crtWitness23 i ≤ 23 := by decide
  have h2 : ∀ i, i < 23 → ∀ j, j < 23 → crtWitness23 i = crtWitness23 j → i = j := by decide
  have h3 : ∀ y, y < 24 → 1 ≤ y → ∃ i, i < 23 ∧ crtWitness23 i = y := by decide
  exact ⟨h1, fun i j hi hj => h2 i hi j hj, fun y hy1 hy2 => h3 y (by omega) hy1⟩

/-- **Witness (`n = 23`):** `crtWitness23` is exactly balanced mod 2 (`12, 12`) and mod 3 (`8, 8, 8`), so
    `V_2 = V_3 = 0` and the single-modulus bounds give nothing; its mod-6 profile is `(8, 8, 4, 0, 0, 4)`,
    for which the `q = 6` multi-colour hypothesis fails (`8 V_6 ≤ 6² · 23²`); yet the CRT ceiling certifies
    `16 S < 7 N²` (`N = 24`). (Brute force: `S = 165`; the CRT ceiling gives `S ≤ 218`.) -/
theorem crt_witness_23 :
    IsPerm 23 crtWitness23 ∧
    clsQ 2 crtWitness23 0 24 = 12 ∧ clsQ 2 crtWitness23 1 24 = 12 ∧
    clsQ 3 crtWitness23 0 24 = 8 ∧ clsQ 3 crtWitness23 1 24 = 8 ∧ clsQ 3 crtWitness23 2 24 = 8 ∧
    sumTo (fun c => natSqDiff (2 * clsQ 2 crtWitness23 c 24) 24) 2 = 0 ∧
    sumTo (fun c => natSqDiff (3 * clsQ 3 crtWitness23 c 24) 24) 3 = 0 ∧
    8 * sumTo (fun c => natSqDiff (6 * clsQ 6 crtWitness23 c 24) 24) 6 ≤ 6 * 6 * (23 * 23) ∧
    72 * distinctSumCount 23 crtWitness23 + 72 * 64 + 18 * 24 ≤ 36 * (24 * 24) + 36 ∧
    16 * distinctSumCount 23 crtWitness23 < 7 * (24 * 24) := by
  have h20 : clsQ 2 crtWitness23 0 (23 + 1) = 3 * 4 := by decide
  have h21 : clsQ 2 crtWitness23 1 (23 + 1) = 3 * 4 := by decide
  have h30 : clsQ 3 crtWitness23 0 (23 + 1) = 2 * 4 := by decide
  have h31 : clsQ 3 crtWitness23 1 (23 + 1) = 2 * 4 := by decide
  have h32 : clsQ 3 crtWitness23 2 (23 + 1) = 2 * 4 := by decide
  have hK : sumTo (fun c => natSqDiff (clsQ 6 crtWitness23 c (23 + 1)) 4) 6 = 64 := by decide
  have hc := crt_balanced_ceiling 4 23 crtWitness23 crtWitness23_perm rfl h20 h21 h30 h31 h32
  rw [hK] at hc
  refine ⟨crtWitness23_perm, h20, h21, h30, h31, h32, by decide, by decide, by decide, hc, ?_⟩
  exact crt_balanced_lt_seven_sixteenths 4 23 crtWitness23 crtWitness23_perm rfl h20 h21 h30 h31 h32
    (by rw [hK]; decide)

/-! ## 4e. Chirality: the Mod-6-Balanced Case `K = 0`

§4d needs `K > N²/16`. When `π` is balanced mod 6 (`n + 1 = 6k`, every `z^{(6)}_c = k`, so `K = 0`), every
bound in §4c and §4d gives at least `n(n + 1)/2`, which is the trivial count of segments. Their class counts are
symmetric, but their ORDER need not be. Along the prefix walk, a later prefix can sit one or two classes
"ahead" of an earlier one (`P_j - P_i ≡ 1, 2 (mod 6)`) more often than "behind" (`≡ 4, 5`). Write
  `χ⁺ = #{i < j : P_j - P_i ≡ 1, 2 (mod 6)}` (`chirPlus6`), `χ⁻ = #{i < j : P_j - P_i ≡ 4, 5 (mod 6)}`
  (`chirMinus6`), and similarly `ψ⁺, ψ⁻` for `≡ 1, 2 (mod 3)` (`chirPlus3`, `chirMinus3`).
The class counts fix `χ⁺ + χ⁻ = ψ⁺ + ψ⁻ = #{sums with 3 ∤ s}`, but not the chiralities `χ = χ⁺ - χ⁻` and
`ψ = ψ⁺ - ψ⁻`. Reversing the order of the walk flips their signs.

Split by residue. With `p = {0, 1, 2, 3 (mod 6)}`, at most `(2T + 3)/3` distinct values of `[1, T]` are in `p`
(`predValList_A6_bound`), and every other distinct sum is one of the `χ⁻` sums `≡ 4, 5`
(`residue_split_bound`). So `S ≤ (2T + 3)/3 + χ⁻`. With `diffRunsQ_master` at `q = 3`, this gives
(`chirality_collision_ceiling`, Scope `ALL`, any positive sequence):
  `12 S + 3 F_3 + 6 χ⁺ ≤ 8 T + 12 + 3 n (n + 1) + 6 χ⁻`,
with the same bound for `χ⁻ ↔ χ⁺` and for `ψ⁺, ψ⁻` (splitting off `{1, 2}`, `{2}` or `{1} (mod 3)`).
On a permutation, with `V_3 = ∑_{c < 3} (3 z_c - N)²` (`chirality_variance_perm`):
  `36 S + V_3 + 18 χ⁺ + 12 N ≤ 18 N² + 36 + 18 χ⁻`, i.e. `S ≤ N²/2 - χ/2 - V_3/36 - N/3 + 1`,
  `9 N² + 72 χ⁻ < 4 V_3 + 72 χ⁺  ⟹  16 S < 7 N²`                     (`chirality_lt_seven_sixteenths`),
and in each case the same holds with `χ` replaced by `-χ`, `ψ` or `-ψ`.

**The case `K = 0`** (`chirality_k0_ceiling`): `V_3 = 0`, so `S ≤ N²/2 - |χ|/2 - N/3 + 1` and the same with `|ψ|`.
This beats the trivial `n(n + 1)/2` as soon as `|χ| > N/3 + 2`. `chirWitness23 ∈ S_23` is exactly balanced mod 6
(`z^{(6)} = (4, 4, 4, 4, 4, 4)`) with `χ = 111 - 81 = 30`, so `S ≤ 266`. The trivial bound is `276`, and the §4d
ceiling at `K = 0` is `282` (`chirality_witness_23`). Brute force gives `S = 173`.
Asymptotically this ceiling stays above `0.459 N²` (below), so at `K = 0` it is weaker than the unconditional
`S ≤ 0.43785 n² + O(n)` of `AllUpperEndToEnd.all_upper_bound` (BND-33). There it improves only on the other residue
bounds, at finite `n`; its lasting content is the barrier below.

**What chirality cannot do: `7/16` at `K = 0`.** At `K = 0` the class counts fix the number of sums in
`{0}`, `{3}`, `{1, 5}` and `{2, 4} (mod 6)`. They leave free only `χ_1 = D_1 - D_5` and `χ_2 = D_2 - D_4`, and
`max(|χ|, |ψ|) = |χ_1| + |χ_2|`. So `∑_r min(D_r, #{x ∈ [1, T] : x ≡ r})`, the best bound that uses only the mod-6
class of each sum, equals `N²/2 - max(|χ|, |ψ|)/2 + O(N)`. This section reaches it. Getting `7/16` would need
`max(|χ|, |ψ|) > N²/8`. The ARGUMENT below, checked in `synthesis/chirality_k0_check.py`, shows that this fails:
* `(√3/4) χ` is the signed area of the closed polygon with unit edges `e^{iπ P_j/3}` (closed because `K = 0`).
* Cutting its corners at the edge midpoints changes the area by `O(1)`, because the turning angles are the fixed
  step residues `π_j mod 6`. The cut polygon has perimeter `∑_j |cos(π π_j/6)| = (2 + √3) n/6 + O(1)`.
* The isoperimetric inequality gives `|χ| ≤ (2 + √3)² N²/(36 √3 π) + O(N) ≈ 0.0711 N²`. The same argument with
  `e^{2iπ P_j/3}` gives `|ψ| ≤ 4 N²/(9 √3 π) + O(N) ≈ 0.0817 N²`.
So a large mod-6-balanced permutation never meets the `7/16` hypothesis, and mod-6 residue counting stops at
about `0.459 N²` there. The best design found, a cyclic six-phase walk, has `χ ≈ 0.06 N²`. Exact `K = 0`
permutations built from it reach `χ = 0.0515 N²` at `n = 293`, with ceiling `0.4731 N²`
(`chirality_k0_check.py`). Certifying `7/16` at `K = 0` needs information beyond the mod-6 class of a sum:
a larger modulus, or the sizes of the sums. -/

/-- The values `x ∈ [1, T]` with `p x = true`, largest first. -/
def predValList (p : Nat → Bool) : Nat → List Nat
  | 0 => []
  | T + 1 => if p (T + 1) = true then (T + 1) :: predValList p T else predValList p T

theorem mem_predValList (p : Nat → Bool) (T x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ T) (h : p x = true) :
    x ∈ predValList p T := by
  induction T with
  | zero => omega
  | succ T ih =>
    simp only [predValList]
    by_cases hx : x = T + 1
    · subst hx
      split
      · exact List.mem_cons.mpr (Or.inl rfl)
      · contradiction
    · have hmem := ih (by omega)
      split
      · exact List.mem_cons.mpr (Or.inr hmem)
      · exact hmem

/-- **Residue split (any positive sequence).** If every value satisfies `p` or `q`, the distinct sums are at most
    the `p`-values of `[1, T]` plus the consecutive sums satisfying `q`, counted with multiplicity. -/
theorem residue_split_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (p q : Nat → Bool) (hpq : ∀ x, p x = true ∨ q x = true) :
    distinctSumCount n π ≤ (predValList p (rangeSum π 0 n)).length + (allConsecSums n π).countP q := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP q (l := (allConsecSums n π).eraseDups)
  have hq : (allConsecSums n π).eraseDups.countP q ≤ (allConsecSums n π).countP q := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
  have hp : (allConsecSums n π).eraseDups.countP (fun a => decide ¬(q a = true)) ≤
      (predValList p (rangeSum π 0 n)).length := by
    rw [List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨b1, b2⟩ := sum_bounds n π hpos x (hmem x hx.1)
    apply mem_predValList p _ x b1 b2
    have h2 := hx.2
    simp only [decide_eq_true_eq] at h2
    rcases hpq x with h | h
    · exact h
    · exact absurd h h2
  unfold distinctSumCount
  omega

/-- `#{x ∈ [1, T] : x ≡ 0, 1, 2, 3 (mod 6)} = ⌊T/6⌋ + ⌊(T + 5)/6⌋ + ⌊(T + 4)/6⌋ + ⌊(T + 3)/6⌋`. -/
theorem predValList_len_A6 (T : Nat) :
    (predValList (fun x => decide (x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3)) T).length =
      T / 6 + (T + 5) / 6 + (T + 4) / 6 + (T + 3) / 6 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [predValList, decide_eq_true_eq]
    split
    · simp only [List.length_cons]; omega
    · omega

/-- `#{x ∈ [1, T] : x ≡ 0, 3, 4, 5 (mod 6)} = ⌊T/6⌋ + ⌊(T + 3)/6⌋ + ⌊(T + 2)/6⌋ + ⌊(T + 1)/6⌋`. -/
theorem predValList_len_B6 (T : Nat) :
    (predValList (fun x => decide (x % 6 = 0 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)) T).length =
      T / 6 + (T + 3) / 6 + (T + 2) / 6 + (T + 1) / 6 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [predValList, decide_eq_true_eq]
    split
    · simp only [List.length_cons]; omega
    · omega

/-- `#{x ∈ [1, T] : x ≡ 0, 1 (mod 3)} = ⌊T/3⌋ + ⌊(T + 2)/3⌋`. -/
theorem predValList_len_A3 (T : Nat) :
    (predValList (fun x => decide (x % 3 = 0 ∨ x % 3 = 1)) T).length = T / 3 + (T + 2) / 3 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [predValList, decide_eq_true_eq]
    split
    · simp only [List.length_cons]; omega
    · omega

/-- `#{x ∈ [1, T] : x ≡ 0, 2 (mod 3)} = ⌊T/3⌋ + ⌊(T + 1)/3⌋`. -/
theorem predValList_len_B3 (T : Nat) :
    (predValList (fun x => decide (x % 3 = 0 ∨ x % 3 = 2)) T).length = T / 3 + (T + 1) / 3 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [predValList, decide_eq_true_eq]
    split
    · simp only [List.length_cons]; omega
    · omega

/-- Two thirds of `[1, T]` (plus one) in each of the four residue sets. -/
theorem predValList_A6_bound (T : Nat) :
    3 * (predValList (fun x => decide (x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3)) T).length ≤
      2 * T + 3 := by
  rw [predValList_len_A6]; omega

theorem predValList_B6_bound (T : Nat) :
    3 * (predValList (fun x => decide (x % 6 = 0 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)) T).length ≤
      2 * T + 3 := by
  rw [predValList_len_B6]; omega

theorem predValList_A3_bound (T : Nat) :
    3 * (predValList (fun x => decide (x % 3 = 0 ∨ x % 3 = 1)) T).length ≤ 2 * T + 3 := by
  rw [predValList_len_A3]; omega

theorem predValList_B3_bound (T : Nat) :
    3 * (predValList (fun x => decide (x % 3 = 0 ∨ x % 3 = 2)) T).length ≤ 2 * T + 3 := by
  rw [predValList_len_B3]; omega

/-- Per value: `[x ≡ 4, 5 (6)] + [x ≡ 1, 2 (6)] = [3 ∤ x]`. -/
theorem chir6_indicator (x : Nat) :
    (if decide (x % 6 = 4 ∨ x % 6 = 5) = true then 1 else 0) +
      (if decide (x % 6 = 1 ∨ x % 6 = 2) = true then 1 else 0) =
      (if decide (x % 3 ≠ 0) = true then 1 else 0) := by
  rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)
    with h | h | h | h | h | h
  · have h3 : x % 3 = 0 := by omega
    rw [h, h3]; decide
  · have h3 : x % 3 = 1 := by omega
    rw [h, h3]; decide
  · have h3 : x % 3 = 2 := by omega
    rw [h, h3]; decide
  · have h3 : x % 3 = 0 := by omega
    rw [h, h3]; decide
  · have h3 : x % 3 = 1 := by omega
    rw [h, h3]; decide
  · have h3 : x % 3 = 2 := by omega
    rw [h, h3]; decide

/-- Per value: `[x ≡ 2 (3)] + [x ≡ 1 (3)] = [3 ∤ x]`. -/
theorem chir3_indicator (x : Nat) :
    (if decide (x % 3 = 2) = true then 1 else 0) + (if decide (x % 3 = 1) = true then 1 else 0) =
      (if decide (x % 3 ≠ 0) = true then 1 else 0) := by
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

theorem countP_chir6_identity (l : List Nat) :
    l.countP (fun s => decide (s % 6 = 4 ∨ s % 6 = 5)) +
      l.countP (fun s => decide (s % 6 = 1 ∨ s % 6 = 2)) = l.countP (fun s => decide (s % 3 ≠ 0)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have h := chir6_indicator a
    omega

theorem countP_chir3_identity (l : List Nat) :
    l.countP (fun s => decide (s % 3 = 2)) + l.countP (fun s => decide (s % 3 = 1)) =
      l.countP (fun s => decide (s % 3 ≠ 0)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have h := chir3_indicator a
    omega

/-- Generic chirality ceiling (any positive sequence): split off `q`, and let `r` count the other sums with
    `3 ∤ s`. Then `12 S + 3 F_3 + 6 #r ≤ 8 T + 12 + 3 n (n + 1) + 6 #q`. -/
theorem chirality_split_ceiling (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (p q r : Nat → Bool) (hpq : ∀ x, p x = true ∨ q x = true)
    (hlen : 3 * (predValList p (rangeSum π 0 n)).length ≤ 2 * rangeSum π 0 n + 3)
    (hqr : (allConsecSums n π).countP q + (allConsecSums n π).countP r =
      (allConsecSums n π).countP (fun s => decide (s % 3 ≠ 0))) :
    12 * distinctSumCount n π +
      3 * sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 +
      6 * (allConsecSums n π).countP r ≤
      8 * rangeSum π 0 n + 12 + 3 * (n * (n + 1)) + 6 * (allConsecSums n π).countP q := by
  have hs := residue_split_bound n π hpos p q hpq
  have d3 := diffRunsQ_master 3 (by decide) n π
  omega

/-- Generic chirality ceiling, variance form (permutations):
    `36 S + V_3 + 18 #r + 12 N ≤ 18 N² + 36 + 18 #q`. -/
theorem chirality_split_variance (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (p q r : Nat → Bool) (hpq : ∀ x, p x = true ∨ q x = true)
    (hlen : 3 * (predValList p (rangeSum π 0 n)).length ≤ 2 * rangeSum π 0 n + 3)
    (hqr : (allConsecSums n π).countP q + (allConsecSums n π).countP r =
      (allConsecSums n π).countP (fun s => decide (s % 3 ≠ 0))) :
    36 * distinctSumCount n π + sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 +
      18 * (allConsecSums n π).countP r + 12 * (n + 1) ≤
      18 * ((n + 1) * (n + 1)) + 36 + 18 * (allConsecSums n π).countP q := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hc := chirality_split_ceiling n π hpos p q r hpq hlen hqr
  have hT := total_le n π hp
  have l3 := collision_variance_link 3 (by decide) n π
  have h4 : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `χ⁺`: consecutive sums `≡ 1, 2 (mod 6)`, with multiplicity. -/
def chirPlus6 (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).countP (fun s => decide (s % 6 = 1 ∨ s % 6 = 2))

/-- `χ⁻`: consecutive sums `≡ 4, 5 (mod 6)`, with multiplicity. -/
def chirMinus6 (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).countP (fun s => decide (s % 6 = 4 ∨ s % 6 = 5))

/-- `ψ⁺`: consecutive sums `≡ 1 (mod 3)`, with multiplicity. -/
def chirPlus3 (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).countP (fun s => decide (s % 3 = 1))

/-- `ψ⁻`: consecutive sums `≡ 2 (mod 3)`, with multiplicity. -/
def chirMinus3 (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).countP (fun s => decide (s % 3 = 2))

/-- **Theorem 4e (Chirality Collision Ceiling — Scope `ALL`).** For EVERY `n` and positive sequence `π`, with
    `F_3 = ∑_{c < 3} z_c (z_c - 1)` and `T = π_1 + … + π_n`, each orientation of each chirality gives
    `12 S + 3 F_3 + 6 · (one side) ≤ 8 T + 12 + 3 n (n + 1) + 6 · (other side)`. -/
theorem chirality_collision_ceiling (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    (12 * distinctSumCount n π + 3 * sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 +
        6 * chirPlus6 n π ≤ 8 * rangeSum π 0 n + 12 + 3 * (n * (n + 1)) + 6 * chirMinus6 n π) ∧
    (12 * distinctSumCount n π + 3 * sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 +
        6 * chirMinus6 n π ≤ 8 * rangeSum π 0 n + 12 + 3 * (n * (n + 1)) + 6 * chirPlus6 n π) ∧
    (12 * distinctSumCount n π + 3 * sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 +
        6 * chirPlus3 n π ≤ 8 * rangeSum π 0 n + 12 + 3 * (n * (n + 1)) + 6 * chirMinus3 n π) ∧
    (12 * distinctSumCount n π + 3 * sumTo (fun c => clsQ 3 π c (n + 1) * (clsQ 3 π c (n + 1) - 1)) 3 +
        6 * chirMinus3 n π ≤ 8 * rangeSum π 0 n + 12 + 3 * (n * (n + 1)) + 6 * chirPlus3 n π) := by
  have i6 := countP_chir6_identity (allConsecSums n π)
  have i3 := countP_chir3_identity (allConsecSums n π)
  unfold chirPlus6 chirMinus6 chirPlus3 chirMinus3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact chirality_split_ceiling n π hpos _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_A6_bound _) i6
  · exact chirality_split_ceiling n π hpos _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_B6_bound _) (by omega)
  · exact chirality_split_ceiling n π hpos _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_A3_bound _) i3
  · exact chirality_split_ceiling n π hpos _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_B3_bound _) (by omega)

/-- **Chirality ceiling, variance form (permutations):** with `V_3 = ∑_{c < 3} (3 z_c - N)²`, `N = n + 1`,
    `36 S + V_3 + 18 χ⁺ + 12 N ≤ 18 N² + 36 + 18 χ⁻` (that is, `S ≤ N²/2 - χ/2 - V_3/36 - N/3 + 1`), and the same
    with `χ⁺ ↔ χ⁻`, and with `ψ⁺, ψ⁻` in place of `χ⁺, χ⁻`. -/
theorem chirality_variance_perm (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    (36 * distinctSumCount n π + sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 +
        18 * chirPlus6 n π + 12 * (n + 1) ≤ 18 * ((n + 1) * (n + 1)) + 36 + 18 * chirMinus6 n π) ∧
    (36 * distinctSumCount n π + sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 +
        18 * chirMinus6 n π + 12 * (n + 1) ≤ 18 * ((n + 1) * (n + 1)) + 36 + 18 * chirPlus6 n π) ∧
    (36 * distinctSumCount n π + sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 +
        18 * chirPlus3 n π + 12 * (n + 1) ≤ 18 * ((n + 1) * (n + 1)) + 36 + 18 * chirMinus3 n π) ∧
    (36 * distinctSumCount n π + sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 +
        18 * chirMinus3 n π + 12 * (n + 1) ≤ 18 * ((n + 1) * (n + 1)) + 36 + 18 * chirPlus3 n π) := by
  have i6 := countP_chir6_identity (allConsecSums n π)
  have i3 := countP_chir3_identity (allConsecSums n π)
  unfold chirPlus6 chirMinus6 chirPlus3 chirMinus3
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact chirality_split_variance n π hp _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_A6_bound _) i6
  · exact chirality_split_variance n π hp _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_B6_bound _) (by omega)
  · exact chirality_split_variance n π hp _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_A3_bound _) i3
  · exact chirality_split_variance n π hp _ _ _
      (fun x => by simp only [decide_eq_true_eq]; omega) (predValList_B3_bound _) (by omega)

/-- **Chirality `7/16` criterion (permutations, `n ≥ 2`):** if `9 N² + 72 χ⁻ < 4 V_3 + 72 χ⁺`, or the same with
    `χ⁺ ↔ χ⁻`, or with `ψ⁺, ψ⁻`, then `16 S < 7 N²`. -/
theorem chirality_lt_seven_sixteenths (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : 2 ≤ n)
    (hχ : 9 * ((n + 1) * (n + 1)) + 72 * chirMinus6 n π <
          4 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 + 72 * chirPlus6 n π ∨
        9 * ((n + 1) * (n + 1)) + 72 * chirPlus6 n π <
          4 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 + 72 * chirMinus6 n π ∨
        9 * ((n + 1) * (n + 1)) + 72 * chirMinus3 n π <
          4 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 + 72 * chirPlus3 n π ∨
        9 * ((n + 1) * (n + 1)) + 72 * chirPlus3 n π <
          4 * sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 + 72 * chirMinus3 n π) :
    16 * distinctSumCount n π < 7 * ((n + 1) * (n + 1)) := by
  obtain ⟨a, b, c, d⟩ := chirality_variance_perm n π hp
  omega

/-- Mod-3 classes are unions of mod-6 classes: `z^{(3)}_c = z^{(6)}_c + z^{(6)}_{c+3}`. -/
theorem clsQ_three_eq_six (π : Nat → Nat) (c N : Nat) (hc : c < 3) :
    clsQ 3 π c N = clsQ 6 π c N + clsQ 6 π (c + 3) N := by
  unfold clsQ
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumTo]
    rw [ih]
    have h : (if rangeSum π 0 N % 3 = c then 1 else 0) =
        (if rangeSum π 0 N % 6 = c then 1 else 0) + (if rangeSum π 0 N % 6 = c + 3 then 1 else 0) := by
      split <;> split <;> split <;> omega
    omega

/-- **Chirality ceiling at `K = 0`.** If `n + 1 = 6k` and `π` is exactly balanced mod 6 (every `z^{(6)}_c = k`,
    so `K = 0` and every bound of §4c–§4d is at least `n(n + 1)/2`), then
    `36 S + 18 χ⁺ + 12 N ≤ 18 N² + 36 + 18 χ⁻`, i.e. `S ≤ N²/2 - |χ|/2 - N/3 + 1`, and the same with `ψ`. -/
theorem chirality_k0_ceiling (k n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hN : n + 1 = 6 * k)
    (hz : ∀ c, c < 6 → clsQ 6 π c (n + 1) = k) :
    (36 * distinctSumCount n π + 18 * chirPlus6 n π + 12 * (n + 1) ≤
        18 * ((n + 1) * (n + 1)) + 36 + 18 * chirMinus6 n π) ∧
    (36 * distinctSumCount n π + 18 * chirMinus6 n π + 12 * (n + 1) ≤
        18 * ((n + 1) * (n + 1)) + 36 + 18 * chirPlus6 n π) ∧
    (36 * distinctSumCount n π + 18 * chirPlus3 n π + 12 * (n + 1) ≤
        18 * ((n + 1) * (n + 1)) + 36 + 18 * chirMinus3 n π) ∧
    (36 * distinctSumCount n π + 18 * chirMinus3 n π + 12 * (n + 1) ≤
        18 * ((n + 1) * (n + 1)) + 36 + 18 * chirPlus3 n π) := by
  have hV3 : sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 = 0 := by
    have e : sumTo (fun c => natSqDiff (3 * clsQ 3 π c (n + 1)) (n + 1)) 3 =
        0 + natSqDiff (3 * clsQ 3 π 0 (n + 1)) (n + 1) +
          natSqDiff (3 * clsQ 3 π 1 (n + 1)) (n + 1) +
          natSqDiff (3 * clsQ 3 π 2 (n + 1)) (n + 1) := rfl
    have s0 : clsQ 3 π 0 (n + 1) = clsQ 6 π 0 (n + 1) + clsQ 6 π 3 (n + 1) :=
      clsQ_three_eq_six π 0 (n + 1) (by decide)
    have s1 : clsQ 3 π 1 (n + 1) = clsQ 6 π 1 (n + 1) + clsQ 6 π 4 (n + 1) :=
      clsQ_three_eq_six π 1 (n + 1) (by decide)
    have s2 : clsQ 3 π 2 (n + 1) = clsQ 6 π 2 (n + 1) + clsQ 6 π 5 (n + 1) :=
      clsQ_three_eq_six π 2 (n + 1) (by decide)
    have z0 := hz 0 (by decide)
    have z1 := hz 1 (by decide)
    have z2 := hz 2 (by decide)
    have z3 := hz 3 (by decide)
    have z4 := hz 4 (by decide)
    have z5 := hz 5 (by decide)
    have a0 : 3 * clsQ 3 π 0 (n + 1) = n + 1 := by omega
    have a1 : 3 * clsQ 3 π 1 (n + 1) = n + 1 := by omega
    have a2 : 3 * clsQ 3 π 2 (n + 1) = n + 1 := by omega
    rw [e, a0, a1, a2, natSqDiff_self]
  obtain ⟨a, b, c, d⟩ := chirality_variance_perm n π hp
  rw [hV3] at a b c d
  omega

/-- An exactly mod-6-balanced permutation of `[1, 23]` with mod-6 chirality `χ = 30`. -/
def chirWitness23 (i : Nat) : Nat :=
  [6, 2, 5, 1, 12, 8, 3, 14, 11, 9, 4, 10, 15, 17, 20, 16, 7, 18, 21, 22, 13, 23, 19].getD i 0

theorem chirWitness23_perm : IsPerm 23 chirWitness23 := by
  have h1 : ∀ i, i < 23 → 1 ≤ chirWitness23 i ∧ chirWitness23 i ≤ 23 := by decide
  have h2 : ∀ i, i < 23 → ∀ j, j < 23 → chirWitness23 i = chirWitness23 j → i = j := by decide
  have h3 : ∀ y, y < 24 → 1 ≤ y → ∃ i, i < 23 ∧ chirWitness23 i = y := by decide
  exact ⟨h1, fun i j hi hj => h2 i hi j hj, fun y hy1 hy2 => h3 y (by omega) hy1⟩

set_option maxRecDepth 20000 in
/-- **Witness (`n = 23`, `K = 0`):** `chirWitness23` is exactly balanced mod 6 (`z^{(6)} = (4, 4, 4, 4, 4, 4)`,
    hence mod 2 and mod 3), so `V_2 = V_3 = V_6 = 0`. Every bound of §4c gives `S ≤ N²/2 + O(N)`, and the §4d
    ceiling gives `72 S + 18 N ≤ 36 N² + 36`, i.e. `S ≤ 282`. Both are above the trivial `276`. Its chirality is
    `χ⁺ - χ⁻ = 111 - 81 = 30`, so `chirality_k0_ceiling` gives `S ≤ 266 < 276`. (Brute force: `S = 173`.) -/
theorem chirality_witness_23 :
    IsPerm 23 chirWitness23 ∧ (∀ c, c < 6 → clsQ 6 chirWitness23 c 24 = 4) ∧
    chirPlus6 23 chirWitness23 = 111 ∧ chirMinus6 23 chirWitness23 = 81 ∧
    36 * distinctSumCount 23 chirWitness23 + 18 * 111 + 12 * 24 ≤ 18 * (24 * 24) + 36 + 18 * 81 ∧
    distinctSumCount 23 chirWitness23 ≤ 266 ∧ 266 < 23 * 24 / 2 ∧
    72 * 282 + 18 * 24 ≤ 36 * (24 * 24) + 36 := by
  have hz : ∀ c, c < 6 → clsQ 6 chirWitness23 c (23 + 1) = 4 := by decide
  have hplus : chirPlus6 23 chirWitness23 = 111 := by decide
  have hminus : chirMinus6 23 chirWitness23 = 81 := by decide
  have hc := (chirality_k0_ceiling 4 23 chirWitness23 chirWitness23_perm rfl hz).1
  rw [hplus, hminus] at hc
  exact ⟨chirWitness23_perm, hz, hplus, hminus, hc, by omega, by decide, by decide⟩

/-! ## 5. Unified Defect–Pairing–Variance Master Theorem & Relaxation Dichotomy (Scope `ALL`) -/

/-- **Theorem 5 (Unified `q`-Colour Defect–Variance Master Ceiling — Scope `ALL`).**
    For EVERY `q ≥ 2`, `L`, and permutation `IsPerm (q * L) π`:
    `8q(q - 1) · S(qL, π) + |(q - 1)(qL + 2) - q · pairDefect|² ≤ 4(q - 1)(qL + 1)(q²L + q - 1)`. -/
theorem unified_defect_ceiling (q L : Nat) (hq : 2 ≤ q) (π : Nat → Nat) (hp : IsPerm (q * L) π) :
    8 * q * (q - 1) * distinctSumCount (q * L) π +
      natSqDiff ((q - 1) * (q * L + 2)) (q * pairDefect q (q * L) π) ≤
      4 * (q - 1) * (q * L + 1) * (q * (q * L) + q - 1) := by
  let n := q * L
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound q hq 0 (by omega) n π hpos
  have hT := total_le n π hp
  have hdef := defect_add_two_cls0 q (by omega) n π
  have hkeep := keepTotal_perm_mul q L (by omega) π hp
  rw [hkeep] at hdef
  -- Multiply `hm` by `4`:
  have hm4 := Nat.mul_le_mul_left 4 hm
  rw [Nat.mul_add, Nat.mul_add] at hm4
  -- `4 * natSqDiff (q * z_0) (n + 1) = natSqDiff (2 * q * z_0) (2 * (n + 1))`
  have hsq4 : 4 * natSqDiff (q * clsQ q π 0 (n + 1)) (n + 1) =
      natSqDiff ((q - 1) * (n + 2)) (q * pairDefect q n π) := by
    have h2 := natSqDiff_mul 2 (q * clsQ q π 0 (n + 1)) (n + 1)
    have h4 : 2 * 2 = 4 := rfl
    rw [h4] at h2
    rw [h2]
    -- Show `2 * (q * z_0) + q * D = 2 * (n + 1) + (q - 1) * (n + 2)`!
    have hbal : 2 * (q * clsQ q π 0 (n + 1)) + q * pairDefect q n π =
        2 * (n + 1) + (q - 1) * (n + 2) := by
      have hqd := congrArg (q * ·) hdef
      rw [Nat.mul_add] at hqd
      have e1 : q * (2 * clsQ q π 0 (n + 1)) = 2 * (q * clsQ q π 0 (n + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      have e2 : q * (n + L + 2) = 2 * (n + 1) + (q - 1) * (n + 2) := by
        have hqL : q * L = n := rfl
        have hq1 : (q - 1) + 1 = q := by omega
        calc q * (n + L + 2)
            = q * (n + 2) + q * L := by rw [Nat.add_right_comm, Nat.mul_add]
          _ = q * (n + 2) + n := by rw [hqL]
          _ = ((q - 1) + 1) * (n + 2) + n := by rw [hq1]
          _ = (q - 1) * (n + 2) + (n + 2) + n := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 * (n + 1) + (q - 1) * (n + 2) := by omega
      rw [e1, e2] at hqd
      exact hqd
    -- Since `A + B = C + E` (with `A = 2qz_0, B = qD, C = 2(n+1), E = (q-1)(n+2)`),
    -- `natSqDiff A C = natSqDiff E B`!
    by_cases hle : 2 * (n + 1) ≤ 2 * (q * clsQ q π 0 (n + 1))
    · have hle2 : q * pairDefect q n π ≤ (q - 1) * (n + 2) := by omega
      rw [natSqDiff_of_ge _ _ hle, natSqDiff_of_ge _ _ hle2]
      have hd : 2 * (q * clsQ q π 0 (n + 1)) - 2 * (n + 1) =
          (q - 1) * (n + 2) - q * pairDefect q n π := by omega
      rw [hd]
    · have hle1 : 2 * (q * clsQ q π 0 (n + 1)) ≤ 2 * (n + 1) := by omega
      have hle2 : (q - 1) * (n + 2) ≤ q * pairDefect q n π := by omega
      rw [natSqDiff_of_le _ _ hle1, natSqDiff_of_le _ _ hle2]
      have hd : 2 * (n + 1) - 2 * (q * clsQ q π 0 (n + 1)) =
          q * pairDefect q n π - (q - 1) * (n + 2) := by omega
      rw [hd]
  rw [hsq4] at hm4
  -- Bound RHS using `2 * T ≤ n * (n + 1)`
  have hrhs_le : 4 * (2 * (q - 1) * rangeSum π 0 n) +
      4 * ((q - 1) * (q - 1) * ((n + 1) * (n + 1))) ≤
      4 * (q - 1) * (n + 1) * (q * n + q - 1) := by
    have h4T : 4 * (2 * (q - 1) * rangeSum π 0 n) ≤ 4 * (q - 1) * (n * (n + 1)) := by
      have e1 : 4 * (2 * (q - 1) * rangeSum π 0 n) = 4 * (q - 1) * (2 * rangeSum π 0 n) := by
        calc 4 * (2 * (q - 1) * rangeSum π 0 n)
            = 4 * ((q - 1) * (2 * rangeSum π 0 n)) := by
                rw [Nat.mul_comm 2 (q - 1), Nat.mul_assoc]
          _ = 4 * (q - 1) * (2 * rangeSum π 0 n) := (Nat.mul_assoc _ _ _).symm
      rw [e1]
      exact Nat.mul_le_mul_left (4 * (q - 1)) hT
    have e_tot : 4 * (q - 1) * (n * (n + 1)) +
        4 * ((q - 1) * (q - 1) * ((n + 1) * (n + 1))) =
        4 * (q - 1) * (n + 1) * (q * n + q - 1) := by
      have hq1 : (q - 1) + 1 = q := by omega
      have hfactor : n + (q - 1) * (n + 1) = q * n + q - 1 := by
        calc n + (q - 1) * (n + 1)
            = n + (q - 1) * n + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ = (1 + (q - 1)) * n + (q - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * n + (q - 1) := by rw [Nat.add_comm 1 (q - 1), hq1]
          _ = q * n + q - 1 := by omega
      calc 4 * (q - 1) * (n * (n + 1)) + 4 * ((q - 1) * (q - 1) * ((n + 1) * (n + 1)))
          = 4 * (q - 1) * ((n + 1) * n) + 4 * (q - 1) * ((n + 1) * ((q - 1) * (n + 1))) := by
              congr 1
              · rw [Nat.mul_comm n (n + 1)]
              · calc 4 * ((q - 1) * (q - 1) * ((n + 1) * (n + 1)))
                    = 4 * ((q - 1) * ((q - 1) * ((n + 1) * (n + 1)))) := by rw [Nat.mul_assoc (q - 1)]
                  _ = 4 * (q - 1) * ((q - 1) * ((n + 1) * (n + 1))) := (Nat.mul_assoc _ _ _).symm
                  _ = 4 * (q - 1) * ((n + 1) * ((q - 1) * (n + 1))) := by
                      apply congrArg (4 * (q - 1) * ·)
                      rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) (n + 1), Nat.mul_assoc,
                          Nat.mul_comm (n + 1) (q - 1)]
        _ = 4 * (q - 1) * ((n + 1) * (n + (q - 1) * (n + 1))) := by
              rw [← Nat.mul_add, ← Nat.mul_add]
        _ = 4 * (q - 1) * (n + 1) * (n + (q - 1) * (n + 1)) := (Nat.mul_assoc _ _ _).symm
        _ = 4 * (q - 1) * (n + 1) * (q * n + q - 1) := by rw [hfactor]
    omega
  have e_s : 4 * (2 * q * (q - 1) * distinctSumCount n π) =
      8 * q * (q - 1) * distinctSumCount n π := by
    calc 4 * (2 * q * (q - 1) * distinctSumCount n π)
        = (4 * (2 * q * (q - 1))) * distinctSumCount n π := (Nat.mul_assoc _ _ _).symm
      _ = (8 * q * (q - 1)) * distinctSumCount n π := by
          congr 1; rw [← Nat.mul_assoc 4 (2 * q) (q - 1), ← Nat.mul_assoc 4 2 q]
  rw [e_s] at hm4
  exact Nat.le_trans hm4 hrhs_le

/-- **Corollary 5a (Extreme `q`-Colour Unification: Atomic Pairing + `(3q + 1)/(8q)` Ceiling).**
    For EVERY `q ≥ 2`, `L`, and permutation `IsPerm (q * L) π` with `pairDefect q (q * L) π = 0`:
    (1) `π` factorizes into `L` keeping singletons and `(q - 1) * L / 2` adjacent neutral mod-`q` pairs;
    (2) `8q · distinctSumCount (q * L) π ≤ (3q + 1)(qL)² + 4q(qL)` (exact cap `(3q + 1)/(8q) + 1/(2n)`). -/
theorem extreme_q_colour_cap_and_decomp (q L : Nat) (hq : 2 ≤ q) (π : Nat → Nat)
    (hp : IsPerm (q * L) π) (hdef : pairDefect q (q * L) π = 0) :
    (∃ atoms : List AtomQ,
      (∀ a ∈ atoms, a.valid q) ∧
      atomsQFlatten atoms = sliceList π 0 (q * L) ∧
      countKeepAtoms atoms = L ∧
      2 * countPairAtoms atoms = (q - 1) * L) ∧
    8 * q * distinctSumCount (q * L) π ≤ (3 * q + 1) * (q * L) * (q * L) + 4 * q * (q * L) := by
  have hkeep := keepTotal_perm_mul q L (by omega) π hp
  have hkm := keepTotal_add_movTotal q (q * L) π
  have hmov : movTotal q (q * L) π = (q - 1) * L := by
    have h1 : (q - 1) * L + L = q * L := by
      have hq1 : (q - 1) + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = ((q - 1) + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [hq1]
    omega
  obtain ⟨atoms, hval, hflat, hK, hP⟩ := zero_defect_atomic_decomp q (by omega) (q * L) π hdef
  have hcap := unified_defect_ceiling q L hq π hp
  rw [hdef, Nat.mul_zero, natSqDiff_of_ge _ 0 (Nat.zero_le _), Nat.sub_zero] at hcap
  have hq1_pos : 0 < q - 1 := by omega
  have halg : (q - 1) * ((3 * q + 1) * (q * L) * (q * L) + 4 * q * (q * L)) +
      ((q - 1) * (q * L + 2)) * ((q - 1) * (q * L + 2)) =
      4 * (q - 1) * (q * L + 1) * (q * (q * L) + q - 1) := by
    let n := q * L
    change (q - 1) * ((3 * q + 1) * n * n + 4 * q * n) +
        ((q - 1) * (n + 2)) * ((q - 1) * (n + 2)) =
        4 * (q - 1) * (n + 1) * (q * n + q - 1)
    have hinner : (3 * q + 1) * n * n + 4 * q * n + (q - 1) * ((n + 2) * (n + 2)) =
        4 * (n + 1) * (q * n + q - 1) := by
      have e_n2 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      have e_rhs : 4 * (n + 1) * (q * n + q - 1) =
          4 * q * (n * n) + 4 * (2 * q - 1) * n + 4 * (q - 1) := by
        have e1 : q * n + q - 1 = q * n + (q - 1) := by omega
        rw [e1]
        have e2 : (n + 1) * (q * n + (q - 1)) = q * (n * n) + (2 * q - 1) * n + (q - 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          have ea : n * (q * n) = q * (n * n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm n q, Nat.mul_assoc]
          have eb : n * (q - 1) + q * n = (2 * q - 1) * n := by
            rw [Nat.mul_comm n (q - 1), ← Nat.add_mul]
            congr 1; omega
          rw [ea]; omega
        rw [Nat.mul_assoc 4 (n + 1), e2, Nat.mul_add, Nat.mul_add,
            ← Nat.mul_assoc 4 q (n * n), ← Nat.mul_assoc 4 (2 * q - 1) n]
      have e_lhs1 : (3 * q + 1) * n * n = (3 * q + 1) * (n * n) := Nat.mul_assoc _ _ _
      have e_lhs2 : (q - 1) * (n * n + 4 * n + 4) =
          (q - 1) * (n * n) + 4 * (q - 1) * n + 4 * (q - 1) := by
        rw [Nat.mul_add, Nat.mul_add]
        have eb : (q - 1) * (4 * n) = 4 * (q - 1) * n := by
          rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) 4, Nat.mul_assoc]
        have ec : (q - 1) * 4 = 4 * (q - 1) := Nat.mul_comm _ _
        rw [eb, ec]
      have e_nn : (3 * q + 1) * (n * n) + (q - 1) * (n * n) = 4 * q * (n * n) := by
        rw [← Nat.add_mul]; congr 1; omega
      have e_lin : 4 * q * n + 4 * (q - 1) * n = 4 * (2 * q - 1) * n := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [e_n2, e_rhs, e_lhs1, e_lhs2]
      omega
    have e_sq : ((q - 1) * (n + 2)) * ((q - 1) * (n + 2)) =
        (q - 1) * ((q - 1) * ((n + 2) * (n + 2))) := by
      calc ((q - 1) * (n + 2)) * ((q - 1) * (n + 2))
          = (q - 1) * ((n + 2) * ((q - 1) * (n + 2))) := Nat.mul_assoc _ _ _
        _ = (q - 1) * (((q - 1) * (n + 2)) * (n + 2)) := by rw [Nat.mul_comm (n + 2)]
        _ = (q - 1) * ((q - 1) * ((n + 2) * (n + 2))) := by rw [Nat.mul_assoc (q - 1)]
    have e_rhs : 4 * (q - 1) * (n + 1) * (q * n + q - 1) =
        (q - 1) * (4 * (n + 1) * (q * n + q - 1)) := by
      calc 4 * (q - 1) * (n + 1) * (q * n + q - 1)
          = (q - 1) * 4 * (n + 1) * (q * n + q - 1) := by rw [Nat.mul_comm 4 (q - 1)]
        _ = (q - 1) * (4 * (n + 1)) * (q * n + q - 1) := by rw [Nat.mul_assoc (q - 1) 4]
        _ = (q - 1) * (4 * (n + 1) * (q * n + q - 1)) := Nat.mul_assoc _ _ _
    rw [e_sq, e_rhs, ← Nat.mul_add, hinner]
  have hmul_le : (q - 1) * (8 * q * distinctSumCount (q * L) π) ≤
      (q - 1) * ((3 * q + 1) * (q * L) * (q * L) + 4 * q * (q * L)) := by
    have e_s : (q - 1) * (8 * q * distinctSumCount (q * L) π) =
        8 * q * (q - 1) * distinctSumCount (q * L) π := by
      calc (q - 1) * (8 * q * distinctSumCount (q * L) π)
          = ((q - 1) * (8 * q)) * distinctSumCount (q * L) π := (Nat.mul_assoc _ _ _).symm
        _ = (8 * q * (q - 1)) * distinctSumCount (q * L) π := by rw [Nat.mul_comm (q - 1) (8 * q)]
    rw [e_s]
    omega
  exact ⟨⟨atoms, hval, hflat, by omega, by omega⟩, Nat.le_of_mul_le_mul_left hmul_le hq1_pos⟩

/-- **Corollary 5b (Unified Mod-2 All-Permutations Theorem on `S_{4h}` — Scope `ALL`).**
    Unifies `CNT-3`, `CNT-6`, `CNT-13`, and quantitative pairing stability for EVERY `IsPerm (4 * h) π`:
    (1) `z_0 + K_out = 3h + 1` (since `movExcess = 0` identically on `S_{4h}`);
    (2) `purePairs + K_out ≥ h` (every misplaced even breaks at most one adjacent odd pair);
    (3) `4 · S + |2h + 1 - 2 K_out|² ≤ (4h + 1)(8h + 1)`;
    (4) if `K_out = 0` (`5:3`): full atomic `(E, (O, O))` factorization AND `16 · S ≤ 7(4h)² + 8(4h)`. -/
theorem mod2_all_perms_unified (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) :
    clsQ 2 π 0 (4 * h + 1) + keepOut 2 (4 * h) π = 3 * h + 1 ∧
    purePairs 2 (4 * h) π + keepOut 2 (4 * h) π ≥ h ∧
    4 * distinctSumCount (4 * h) π + natSqDiff (2 * h + 1) (2 * keepOut 2 (4 * h) π) ≤
      (4 * h + 1) * (8 * h + 1) ∧
    (keepOut 2 (4 * h) π = 0 →
      (∃ atoms : List AtomQ,
        (∀ a ∈ atoms, a.valid 2) ∧ atomsQFlatten atoms = sliceList π 0 (4 * h) ∧
        countKeepAtoms atoms = 2 * h ∧ countPairAtoms atoms = h) ∧
      16 * distinctSumCount (4 * h) π ≤ 7 * (4 * h) * (4 * h) + 8 * (4 * h)) := by
  have hkeep := keepTotal_perm 2 (4 * h) (by omega) π hp
  have hdiv : 4 * h / 2 = 2 * h := by omega
  rw [hdiv] at hkeep
  have hkm := keepTotal_add_movTotal 2 (4 * h) π
  have hmov : movTotal 2 (4 * h) π = 2 * h := by omega
  have ⟨_, _, hsum_even⟩ := perm_4h_parity_counts h π hp
  have hrsum_even : rangeSum π 0 (4 * h) % 2 = 0 := by
    rw [← sliceList_sum]; exact hsum_even
  have hma_ex := mod2_movArr_exact (4 * h) π
  rw [hrsum_even, Nat.add_zero, hmov] at hma_ex
  have hma : movArr 2 (4 * h) π = h := by omega
  have hme0 : movExcess 2 (4 * h) π = 0 := by unfold movExcess; omega
  have hdef_eq : pairDefect 2 (4 * h) π = 2 * keepOut 2 (4 * h) π := by
    unfold pairDefect; omega
  have htot := defect_add_two_cls0 2 (by omega) (4 * h) π
  have h1 : clsQ 2 π 0 (4 * h + 1) + keepOut 2 (4 * h) π = 3 * h + 1 := by omega
  have hpp := mod2_pure_pairs_lower_bound (4 * h) π
  have h2 : purePairs 2 (4 * h) π + keepOut 2 (4 * h) π ≥ h := by omega
  have hpos : ∀ i, i < 4 * h → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound 2 (by omega) 0 (by omega) (4 * h) π hpos
  have hT := total_le (4 * h) π hp
  have hsq_eq : natSqDiff (2 * clsQ 2 π 0 (4 * h + 1)) (4 * h + 1) =
      natSqDiff (2 * h + 1) (2 * keepOut 2 (4 * h) π) := by
    by_cases hc : 4 * h + 1 ≤ 2 * clsQ 2 π 0 (4 * h + 1)
    · have hc2 : 2 * keepOut 2 (4 * h) π ≤ 2 * h + 1 := by omega
      rw [natSqDiff_of_ge _ _ hc, natSqDiff_of_ge _ _ hc2]
      have hd : 2 * clsQ 2 π 0 (4 * h + 1) - (4 * h + 1) = 2 * h + 1 - 2 * keepOut 2 (4 * h) π := by omega
      rw [hd]
    · have hc1 : 2 * clsQ 2 π 0 (4 * h + 1) ≤ 4 * h + 1 := by omega
      have hc2 : 2 * h + 1 ≤ 2 * keepOut 2 (4 * h) π := by omega
      rw [natSqDiff_of_le _ _ hc1, natSqDiff_of_le _ _ hc2]
      have hd : (4 * h + 1) - 2 * clsQ 2 π 0 (4 * h + 1) = 2 * keepOut 2 (4 * h) π - (2 * h + 1) := by omega
      rw [hd]
  have h3 : 4 * distinctSumCount (4 * h) π + natSqDiff (2 * h + 1) (2 * keepOut 2 (4 * h) π) ≤
      (4 * h + 1) * (8 * h + 1) := by
    rw [hsq_eq] at hm
    have e_rhs : (4 * h) * (4 * h + 1) + (4 * h + 1) * (4 * h + 1) = (4 * h + 1) * (8 * h + 1) := by
      rw [Nat.mul_comm (4 * h) (4 * h + 1), ← Nat.mul_add]
      congr 1; omega
    simp only [show 2 - 1 = 1 by decide, Nat.mul_one, Nat.one_mul] at hm
    omega
  refine ⟨h1, h2, h3, ?_⟩
  intro hko0
  have hdef0 : pairDefect 2 (4 * h) π = 0 := by omega
  have he4 : 4 * h = 2 * (2 * h) := by omega
  have hp2 : IsPerm (2 * (2 * h)) π := by rwa [← he4]
  have hdef2 : pairDefect 2 (2 * (2 * h)) π = 0 := by rwa [← he4]
  obtain ⟨⟨atoms, hval, hflat, hK, hP⟩, hcap⟩ :=
    extreme_q_colour_cap_and_decomp 2 (2 * h) (by omega) π hp2 hdef2
  rw [← he4] at hflat hcap
  exact ⟨⟨atoms, hval, hflat, hK, by omega⟩, by omega⟩

/-- **Theorem 6 (General Defect-vs-Relaxation Dichotomy — Scope `ALL`, EVERY `q ≥ 2`).**
    For ANY rational defect cutoff `c / d` with `q * c ≤ (q - 1) * d` and ANY permutation
    `IsPerm (q * L) π` with `d * pairDefect q (q * L) π ≤ c * (q * L)`:
    (1) `8q(q - 1)d² · S ≤ (4q(q - 1)d² - ((q - 1)d - qc)²)(qL)² + 4(q - 1)(2q - 1)d²(qL) + 4(q - 1)²d²`;
    (2) `2d · purePairs + 3c(qL) ≥ (q - 1)dL` (macroscopic forced adjacent neutral mod-`q` pairs). -/
theorem relaxation_dichotomy_q (q L c d : Nat) (hq : 2 ≤ q) (_hd : 1 ≤ d)
    (hcd : q * c ≤ (q - 1) * d) (π : Nat → Nat) (hp : IsPerm (q * L) π)
    (hsmall : d * pairDefect q (q * L) π ≤ c * (q * L)) :
    8 * q * (q - 1) * (d * d) * distinctSumCount (q * L) π ≤
      (4 * q * (q - 1) * (d * d) - ((q - 1) * d - q * c) * ((q - 1) * d - q * c)) * ((q * L) * (q * L)) +
      4 * (q - 1) * (2 * q - 1) * (d * d) * (q * L) +
      4 * (q - 1) * (q - 1) * (d * d) ∧
    2 * d * purePairs q (q * L) π + 3 * c * (q * L) ≥ (q - 1) * d * L := by
  have hcap := unified_defect_ceiling q L hq π hp
  have hcap_d := Nat.mul_le_mul_left (d * d) hcap
  rw [Nat.mul_add] at hcap_d
  have hqd_le : d * (q * pairDefect q (q * L) π) ≤ q * c * (q * L) := by
    calc d * (q * pairDefect q (q * L) π) = q * (d * pairDefect q (q * L) π) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]
      _ ≤ q * (c * (q * L)) := Nat.mul_le_mul_left q hsmall
      _ = q * c * (q * L) := (Nat.mul_assoc _ _ _).symm
  have hqcn_le : q * c * (q * L) ≤ (q - 1) * d * (q * L) := Nat.mul_le_mul_right (q * L) hcd
  have hdn_le : (q - 1) * d * (q * L) ≤ d * ((q - 1) * (q * L + 2)) := by
    calc (q - 1) * d * (q * L) = d * ((q - 1) * (q * L)) := by
            rw [Nat.mul_comm (q - 1) d, Nat.mul_assoc]
      _ ≤ d * ((q - 1) * (q * L + 2)) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left (q - 1) (by omega))
  have hdiff_ge : ((q - 1) * d - q * c) * (q * L) ≤
      d * ((q - 1) * (q * L + 2)) - d * (q * pairDefect q (q * L) π) := by
    rw [Nat.sub_mul]
    omega
  have hsq_lb : ((q - 1) * d - q * c) * ((q - 1) * d - q * c) * ((q * L) * (q * L)) ≤
      d * d * natSqDiff ((q - 1) * (q * L + 2)) (q * pairDefect q (q * L) π) := by
    rw [natSqDiff_mul d ((q - 1) * (q * L + 2)) (q * pairDefect q (q * L) π)]
    rw [natSqDiff_of_ge _ _ (Nat.le_trans hqd_le (Nat.le_trans hqcn_le hdn_le))]
    have hsq := nat_sq_mono _ _ hdiff_ge
    have e_lhs : ((q - 1) * d - q * c) * (q * L) * (((q - 1) * d - q * c) * (q * L)) =
        ((q - 1) * d - q * c) * ((q - 1) * d - q * c) * ((q * L) * (q * L)) := by
      let u := (q - 1) * d - q * c
      let n := q * L
      calc u * n * (u * n) = u * (n * (u * n)) := Nat.mul_assoc _ _ _
        _ = u * ((u * n) * n) := by rw [Nat.mul_comm n (u * n)]
        _ = u * (u * (n * n)) := by rw [Nat.mul_assoc u n n]
        _ = (u * u) * (n * n) := (Nat.mul_assoc _ _ _).symm
    rw [← e_lhs]
    exact hsq
  have hrhs_exp : d * d * (4 * (q - 1) * (q * L + 1) * (q * (q * L) + q - 1)) =
      4 * q * (q - 1) * (d * d) * ((q * L) * (q * L)) +
      4 * (q - 1) * (2 * q - 1) * (d * d) * (q * L) +
      4 * (q - 1) * (q - 1) * (d * d) := by
    let n := q * L
    change d * d * (4 * (q - 1) * (n + 1) * (q * n + q - 1)) =
      4 * q * (q - 1) * (d * d) * (n * n) +
      4 * (q - 1) * (2 * q - 1) * (d * d) * n +
      4 * (q - 1) * (q - 1) * (d * d)
    have e_inner : (n + 1) * (q * n + q - 1) = q * (n * n) + (2 * q - 1) * n + (q - 1) := by
      have e1 : q * n + q - 1 = q * n + (q - 1) := by omega
      rw [e1]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have ea : n * (q * n) = q * (n * n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n q, Nat.mul_assoc]
      have eb : n * (q - 1) + q * n = (2 * q - 1) * n := by
        rw [Nat.mul_comm n (q - 1), ← Nat.add_mul]; congr 1; omega
      rw [ea]; omega
    rw [Nat.mul_assoc (4 * (q - 1)) (n + 1) (q * n + q - 1), e_inner]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have e1 : d * d * (4 * (q - 1) * (q * (n * n))) = 4 * q * (q - 1) * (d * d) * (n * n) := by
      calc d * d * (4 * (q - 1) * (q * (n * n)))
          = (d * d) * ((4 * (q - 1) * q) * (n * n)) := by rw [Nat.mul_assoc (4 * (q - 1)) q]
        _ = (4 * (q - 1) * q) * (d * d) * (n * n) := by rw [← Nat.mul_assoc, Nat.mul_comm (d * d)]
        _ = 4 * q * (q - 1) * (d * d) * (n * n) := by
            congr 2; rw [Nat.mul_assoc 4 (q - 1) q, Nat.mul_comm (q - 1) q, ← Nat.mul_assoc]
    have e2 : d * d * (4 * (q - 1) * ((2 * q - 1) * n)) = 4 * (q - 1) * (2 * q - 1) * (d * d) * n := by
      calc d * d * (4 * (q - 1) * ((2 * q - 1) * n))
          = (d * d) * ((4 * (q - 1) * (2 * q - 1)) * n) := by rw [Nat.mul_assoc (4 * (q - 1))]
        _ = (4 * (q - 1) * (2 * q - 1)) * (d * d) * n := by rw [← Nat.mul_assoc, Nat.mul_comm (d * d)]
    have e3 : d * d * (4 * (q - 1) * (q - 1)) = 4 * (q - 1) * (q - 1) * (d * d) := by
      rw [Nat.mul_comm]
    rw [e1, e2, e3]
  have hsub_ok : ((q - 1) * d - q * c) * ((q - 1) * d - q * c) ≤ 4 * q * (q - 1) * (d * d) := by
    have h1 : (q - 1) * d - q * c ≤ (q - 1) * d := Nat.sub_le _ _
    have h2 : ((q - 1) * d - q * c) * ((q - 1) * d - q * c) ≤ ((q - 1) * d) * ((q - 1) * d) :=
      nat_sq_mono _ _ h1
    have h3 : ((q - 1) * d) * ((q - 1) * d) = (q - 1) * (q - 1) * (d * d) := by
      calc ((q - 1) * d) * ((q - 1) * d) = (q - 1) * (d * ((q - 1) * d)) := Nat.mul_assoc _ _ _
        _ = (q - 1) * (((q - 1) * d) * d) := by rw [Nat.mul_comm d]
        _ = (q - 1) * ((q - 1) * (d * d)) := by rw [Nat.mul_assoc (q - 1)]
        _ = (q - 1) * (q - 1) * (d * d) := (Nat.mul_assoc _ _ _).symm
    have h4 : (q - 1) * (q - 1) ≤ 4 * q * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) (by omega)
    exact Nat.le_trans h2 (by rw [h3]; exact Nat.mul_le_mul_right (d * d) h4)
  have hpart1 : 8 * q * (q - 1) * (d * d) * distinctSumCount (q * L) π ≤
      (4 * q * (q - 1) * (d * d) - ((q - 1) * d - q * c) * ((q - 1) * d - q * c)) * ((q * L) * (q * L)) +
      4 * (q - 1) * (2 * q - 1) * (d * d) * (q * L) +
      4 * (q - 1) * (q - 1) * (d * d) := by
    have e_s : d * d * (8 * q * (q - 1) * distinctSumCount (q * L) π) =
        8 * q * (q - 1) * (d * d) * distinctSumCount (q * L) π := by
      calc d * d * (8 * q * (q - 1) * distinctSumCount (q * L) π)
          = (d * d * (8 * q * (q - 1))) * distinctSumCount (q * L) π := (Nat.mul_assoc _ _ _).symm
        _ = (8 * q * (q - 1) * (d * d)) * distinctSumCount (q * L) π := by rw [Nat.mul_comm (d * d)]
    rw [e_s, hrhs_exp] at hcap_d
    rw [Nat.sub_mul]
    have hle_nn : ((q - 1) * d - q * c) * ((q - 1) * d - q * c) * ((q * L) * (q * L)) ≤
        4 * q * (q - 1) * (d * d) * ((q * L) * (q * L)) := Nat.mul_le_mul_right ((q * L) * (q * L)) hsub_ok
    omega
  -- Part 2: forced adjacent neutral pairs
  have hkeep := keepTotal_perm_mul q L (by omega) π hp
  have hkm := keepTotal_add_movTotal q (q * L) π
  have hmov : movTotal q (q * L) π = (q - 1) * L := by
    have h1 : (q - 1) * L + L = q * L := by
      have hq1 : (q - 1) + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = ((q - 1) + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [hq1]
    omega
  have ⟨_, hpp⟩ := pure_pairs_lower_bound q (by omega) (q * L) π
  have hpp_d := Nat.mul_le_mul_left d hpp
  rw [Nat.mul_add, hmov] at hpp_d
  have h3d : d * (3 * pairDefect q (q * L) π) ≤ 3 * c * (q * L) := by
    calc d * (3 * pairDefect q (q * L) π) = 3 * (d * pairDefect q (q * L) π) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d 3, Nat.mul_assoc]
      _ ≤ 3 * (c * (q * L)) := Nat.mul_le_mul_left 3 hsmall
      _ = 3 * c * (q * L) := (Nat.mul_assoc _ _ _).symm
  have e_pp : d * (2 * purePairs q (q * L) π) = 2 * d * purePairs q (q * L) π := by
    rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  have e_m : d * ((q - 1) * L) = (q - 1) * d * L := by
    rw [← Nat.mul_assoc, Nat.mul_comm d (q - 1)]
  rw [e_pp, e_m] at hpp_d
  exact ⟨hpart1, by omega⟩

/-! ### Concrete Relaxation-Beating Corollaries (`q = 3, 4, 5, 7, 11`, beating Lean floor `REL-3 = 0.437241`) -/

/-- **Mod 3 (`q = 3`, `c/d = 88/1000`):**
    If `1000 * pairDefect 3 (3L) π ≤ 88 * (3L)`, then
    `S / n² ≤ 0.437215 < 0.437241` (`REL-3`) AND `2 * purePairs ≥ 0.402 * n` entries sit in pure mod-3 pairs! -/
theorem relaxation_q3 (L : Nat) (π : Nat → Nat) (hp : IsPerm (3 * L) π)
    (hsmall : 1000 * pairDefect 3 (3 * L) π ≤ 88 * (3 * L)) :
    48000000 * distinctSumCount (3 * L) π ≤
      20986304 * ((3 * L) * (3 * L)) + 40000000 * (3 * L) + 16000000 ∧
    2000 * purePairs 3 (3 * L) π + 264 * (3 * L) ≥ 2000 * L := by
  have ⟨h1, h2⟩ := relaxation_dichotomy_q 3 L 88 1000 (by omega) (by omega) (by decide) π hp hsmall
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Mod 4 (`q = 4`, `c/d = 136/1000`):**
    If `1000 * pairDefect 4 (4L) π ≤ 136 * (4L)`, then
    `S / n² ≤ 0.437168 < 0.437241` (`REL-3`) AND `2 * purePairs ≥ 0.342 * n` entries sit in pure mod-4 pairs! -/
theorem relaxation_q4 (L : Nat) (π : Nat → Nat) (hp : IsPerm (4 * L) π)
    (hsmall : 1000 * pairDefect 4 (4 * L) π ≤ 136 * (4 * L)) :
    96000000 * distinctSumCount (4 * L) π ≤
      41968064 * ((4 * L) * (4 * L)) + 84000000 * (4 * L) + 36000000 ∧
    2000 * purePairs 4 (4 * L) π + 408 * (4 * L) ≥ 3000 * L := by
  have ⟨h1, h2⟩ := relaxation_dichotomy_q 4 L 136 1000 (by omega) (by omega) (by decide) π hp hsmall
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Mod 5 (`q = 5`, `c/d = 166/1000`):**
    If `1000 * pairDefect 5 (5L) π ≤ 166 * (5L)`, then
    `S / n² ≤ 0.437195 < 0.437241` (`REL-3`) AND `2 * purePairs ≥ 0.302 * n` entries sit in pure mod-5 pairs! -/
theorem relaxation_q5 (L : Nat) (π : Nat → Nat) (hp : IsPerm (5 * L) π)
    (hsmall : 1000 * pairDefect 5 (5 * L) π ≤ 166 * (5 * L)) :
    160000000 * distinctSumCount (5 * L) π ≤
      69951100 * ((5 * L) * (5 * L)) + 144000000 * (5 * L) + 64000000 ∧
    2000 * purePairs 5 (5 * L) π + 498 * (5 * L) ≥ 4000 * L := by
  have ⟨h1, h2⟩ := relaxation_dichotomy_q 5 L 166 1000 (by omega) (by omega) (by decide) π hp hsmall
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Mod 7 (`q = 7`, `c/d = 201/1000`):**
    If `1000 * pairDefect 7 (7L) π ≤ 201 * (7L)`, then
    `S / n² ≤ 0.437216 < 0.437241` (`REL-3`) AND `2 * purePairs ≥ 0.254 * n` entries sit in pure mod-7 pairs! -/
theorem relaxation_q7 (L : Nat) (π : Nat → Nat) (hp : IsPerm (7 * L) π)
    (hsmall : 1000 * pairDefect 7 (7 * L) π ≤ 201 * (7 * L)) :
    336000000 * distinctSumCount (7 * L) π ≤
      146904351 * ((7 * L) * (7 * L)) + 312000000 * (7 * L) + 144000000 ∧
    2000 * purePairs 7 (7 * L) π + 603 * (7 * L) ≥ 6000 * L := by
  have ⟨h1, h2⟩ := relaxation_dichotomy_q 7 L 201 1000 (by omega) (by omega) (by decide) π hp hsmall
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Mod 11 (`q = 11`, `c/d = 233/1000`):**
    If `1000 * pairDefect 11 (11L) π ≤ 233 * (11L)`, then
    `S / n² ≤ 0.437149 < 0.437241` (`REL-3`) AND `2 * purePairs ≥ 0.210 * n` entries sit in pure mod-11 pairs! -/
theorem relaxation_q11 (L : Nat) (π : Nat → Nat) (hp : IsPerm (11 * L) π)
    (hsmall : 1000 * pairDefect 11 (11 * L) π ≤ 233 * (11 * L)) :
    880000000 * distinctSumCount (11 * L) π ≤
      384691031 * ((11 * L) * (11 * L)) + 840000000 * (11 * L) + 400000000 ∧
    2000 * purePairs 11 (11 * L) π + 699 * (11 * L) ≥ 10000 * L := by
  have ⟨h1, h2⟩ := relaxation_dichotomy_q 11 L 233 1000 (by omega) (by omega) (by decide) π hp hsmall
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Exact check that every concrete `q ∈ {3, 4, 5, 7, 11}` leading coefficient beats `REL-3 = 0.437241`. -/
theorem relaxation_coeffs_beat_rel3 :
    20986304 * 1000000 < 437241 * 48000000 ∧
    41968064 * 1000000 < 437241 * 96000000 ∧
    69951100 * 1000000 < 437241 * 160000000 ∧
    146904351 * 1000000 < 437241 * 336000000 ∧
    384691031 * 1000000 < 437241 * 880000000 := by
  decide

/-! ## Axiom Audit -/

#print axioms defect_add_two_cls0
#print axioms pure_pairs_lower_bound
#print axioms mod2_pure_pairs_lower_bound
#print axioms zero_defect_atomic_decomp
#print axioms zero_defect_iff_atomic
#print axioms all_colours_variance_bound
#print axioms major_colour_variance_bound
#print axioms mod3_missing_colour_5_12
#print axioms multi_colour_variance_bound
#print axioms multi_colour_variance_perm
#print axioms multi_colour_seven_sixteenths
#print axioms multi_colour_lt_seven_sixteenths
#print axioms q4_profile_ceiling
#print axioms q5_profile_ceiling
#print axioms mod3_sharp_threshold
#print axioms mod3_near_missing_colour_23
#print axioms mod3_near_missing_colour_lt_7_16
#print axioms book_3_3_certificates
#print axioms crt_counting_bound
#print axioms crt_collision_ceiling
#print axioms crt_variance_perm
#print axioms crt_lt_seven_sixteenths
#print axioms crt_balanced_ceiling
#print axioms crt_balanced_lt_seven_sixteenths
#print axioms crt_balanced_certificates
#print axioms crt_witness_23
#print axioms residue_split_bound
#print axioms chirality_collision_ceiling
#print axioms chirality_variance_perm
#print axioms chirality_lt_seven_sixteenths
#print axioms clsQ_three_eq_six
#print axioms chirality_k0_ceiling
#print axioms chirality_witness_23
#print axioms unified_defect_ceiling
#print axioms extreme_q_colour_cap_and_decomp
#print axioms mod2_all_perms_unified
#print axioms relaxation_dichotomy_q
#print axioms relaxation_q3
#print axioms relaxation_q4
#print axioms relaxation_q5
#print axioms relaxation_q7
#print axioms relaxation_q11
#print axioms relaxation_coeffs_beat_rel3

end E34QColourAtomicDefect

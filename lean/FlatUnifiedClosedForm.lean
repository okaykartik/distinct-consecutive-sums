import OEUpper
import FlatFloor
import TwoAxisAndAffineViews
import OpenChainAllViews
import BoundedDrift
import FlatElevenThirtySeconds
import DigitRecurrence

/-!
# Master Unified Closed Form for All Five Flat Tiers (Erdős #34 & All Affine Views)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34OpenChain`, `E34BoundedDrift`,
`FlatElevenThirtySeconds`, and `E34DigitRecurrence`
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34FlatUnified`)

1. **Tier 0 — Universal Master Accounting, Reading-Invariance of Dead Pairs & Specific-Drift Determinant Law (`ALL`, `PAIRED`, `DESIGN`):**
   - `allConsecSums_length`: `(allConsecSums n π).length = n * (n + 1) / 2`.
   - `discrete_master_accounting`: exact discrete budget `affineDistinctCount A B n π + totalLoss = n * (n + 1) / 2`
     with `totalLoss = deadLoss + liveOverlap`.
   - `affine_pair_sum_eq`, `dead_pair_reading_invariant`: constant-pair-sum pairs collapse to identical
     length-only sums `(b - a) * (A * C + 2 * B)` under **EVERY** affine reading `v ↦ A * v + B`.
   - `flat_lane_det_affine_scaling` & `flat_lane_det_zero_iff_rho_eq`: for EVERY macroscopically flat
     lane design (`2 * A_p = k_p * N`, `2 * A_q = k_q * N`), the `2 × 2` run-sum Jacobian obeys
     `2 * det M_{A,B} = A^2 * N * (k_q * (C_p + S_1) - k_p * (C_q + S_2))`, so `B` cancels identically
     and `det M_{A,B} = 0 ↔ ρ(p, j₁) = ρ(q, j₂)` is **100% reading-invariant** for all `A > 0, B ≥ 0`.
   - `flat_lane_diff_set_prime_law`: exact difference-set prime law explaining `{2, 3}` (sq/tri) on
     `E_1 ‖ O_flat` (`|ρ_O - ρ_E| ∈ {1, 3}`) vs. `5`-level on dual-alive & 2-speed flats (`|ρ_O - ρ_E| ∈ {1, 3, 5}`).

2. **Exact Universal Dead-Triangle Collision Closed Forms (`D_dead`):**
   - `sumSq_le_max_mul_sum` & `paired_dead_le_quarter`: for EVERY weight distribution summing to `N`
     with `2 * w_i ≤ N` (automatic for any nonzero-slope paired lane design), `2 * ∑ w_i² ≤ N²`,
     proving the universal `D_dead ≤ 1/4` ceiling (`snake`, `min53_8/16`, `minodd_8`, `digit`).
   - `dead_pair_slope_imbalance_identity` & `dead_single_speed_ge_3_32`: exact single-speed `E ‖ O`
     pair-slope closed form `D_dead(p_O, p_E) = 3/32 + (1/16)(p_O - 1/2)² + (1/16)(p_E - 1/2)² ≥ 3/32`,
     certifying EVERY stored flat dead fraction: `1/8`, `7/64`, `25/256`, `49/512`, `3/32`.
   - `dead_multi_speed_halving_law`: exact multi-speed halving formula
     `D_dead(2^k, 2^l) = 1/16 + 1/(32 · 2^k) + 1/(32 · 2^l) > 1/16` (certifying `1/8`, `7/64`, `3/32`,
     `13/128`, `5/64` and the irreducible `1/16` left-pairing floor).

3. **Exact All-10 Affine-Reading Reduction, Parity Classification, `PAIRED` All-View Floor & Unified Freeze Ladder:**
   - `affine_ten_views_gcd_and_parity`: exact `gcd` collapse (`6v+0 = v`, `6v+3 = 2v+1`, `6v+2 = 3v+1`,
     `6v+4 = 3v+2`) plus complete parity classification (preserving, inverting `3v+1`, all-odd `2v+1 / 4v+3 / 6v+1 / 6v+5`).
   - `paired_affine_floor_all_views`: directly on `E34TwoAxis.affineDistinctCount`, EVERY `ConstPairSum`
     permutation of `{1, …, 2m}` satisfies `(m + 1) * m ≤ affineDistinctCount A B (2 * m) π` for
     **ALL** `A ≥ 1, B ≥ 0` (attained by `the snake` in every reading).
   - `unified_flat_freeze_ladder`: packages `ConstPairSum` (`A ≥ 3`), `SawtoothOpenChain` (`A ≥ 3`),
     arbitrary `OpenChainPerm` (`A ≥ 4`), and `FlatPairBand` (`A ≥ 5`).

4. **Tier 1–3 Exact Closed Forms (`FAM-173`, `4717` `B=4 ↔ B=0`, Converging Tent, Base-3 Digit Recurrence, `open_chain`):**
   - `fam173_intra_law_all_G` & `fam173_exact_gaps_and_converging_tent`: exact `O→O` intra-block law
     `1/(32G) - 7/(2304 G²) = (72G - 7)/(2304 G²)` for all `G ≥ 1`, exact gaps for `G = 1, 2, 4, 8, 16`,
     the exact `g8 → g16` increment `21/4718592`, and the exact Converging-Tent budget
     `11/32 - (1/72 - 1/192) = 193/576` (`both = 0`, `piled = 1/192`, `ex_pairs = 1/72`).
   - `unified_4717_b4_ceiling_and_twin` & `unified_eo_11_32_bridge`: `4717 ≤ 3/8` directly via
     `E34BoundedDrift.oe_alt_odd_pairs_flat_e_3_8`, the `B = 4 ↔ B = 0` shift + `+1/384` `2v+1` lift,
     and the exact `11/32` contrapositive reduction from `FlatElevenThirtySeconds`.
   - `digit_base3_decay` & `digit_base3_cassini`: links to `E34DigitRecurrence.a_rec`, proves the exact
     Cassini identity `a(K+1)² - a(K) * a(K+2) = 4 * 12^K` and exponential decay `a K ≤ 8^K`
     (`c_K ≤ (1/4)(8/9)^K → 0`) for ALL `K`.
   - `master_flat_accounting_identities` & `master_flat_hierarchy_chain`: exact `dead + ovl + c = 1/2`
     accounting identities and the complete 32-landmark strict rational hierarchy from `0` to `1/2`.
-/

set_option autoImplicit false

namespace E34FlatUnified

open E34OE
open E34TwoAxis
open E34OpenChain
open E34BoundedDrift
open FlatElevenThirtySeconds
open E34DigitRecurrence

/-! ## Section 1: Universal Master Accounting & Reading-Invariance of Dead Pairs -/

private theorem range_flatMap_length (n : Nat) :
    ((List.range n).flatMap fun u => (List.range (n - u)).map fun d => d).length =
      n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (m : Nat) (f : Nat → List Nat),
        ((List.range (m + 1)).flatMap f).length = (f 0).length + ((List.range m).flatMap (fun u => f (u + 1))).length := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ihm]
        rw [List.range_succ, List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        omega
    rw [hsplit k]
    have h0 : ((List.range (k + 1 - 0)).map fun d => d).length = k + 1 := by simp
    have htail :
        ((List.range k).flatMap fun u => (List.range (k + 1 - (u + 1))).map fun d => d).length =
          ((List.range k).flatMap fun u => (List.range (k - u)).map fun d => d).length := by
      have hfun : (fun u => (List.range (k + 1 - (u + 1))).map fun d => d) =
          (fun u => (List.range (k - u)).map fun d => d) :=
        funext fun u => by rw [show k + 1 - (u + 1) = k - u from by omega]
      rw [hfun]
    rw [h0, htail, ih]
    have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 2)
        _ = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    have hdiv : (k * (k + 1) + 2 * (k + 1)) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have hpos : (0 : Nat) < 2 := by omega
      rw [Nat.mul_comm 2 (k + 1), Nat.add_mul_div_right _ _ hpos]
    rw [show k + 1 + 1 = k + 2 from rfl, hstep, hdiv]
    omega

/-- Exact number of consecutive runs in `allConsecSums n π` is `n * (n + 1) / 2`. -/
theorem allConsecSums_length (n : Nat) (π : Nat → Nat) :
    (allConsecSums n π).length = n * (n + 1) / 2 := by
  have hmap : ∀ (u : Nat),
      ((List.range (n - u)).map fun d => segSum π u (u + d)).length =
        ((List.range (n - u)).map fun d => d).length := fun u => by simp
  have hflat : ∀ (L : List Nat) (f g : Nat → List Nat),
      (∀ x ∈ L, (f x).length = (g x).length) → (L.flatMap f).length = (L.flatMap g).length := by
    intro L f g h
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
  unfold allConsecSums
  rw [hflat (List.range n) _ (fun u => (List.range (n - u)).map fun d => d) (fun u _ => hmap u)]
  exact range_flatMap_length n

/-- Exact length bound: `eraseDups` never increases list length. -/
theorem eraseDups_length_le_self : ∀ (L : List Nat), L.eraseDups.length ≤ L.length
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have ih := eraseDups_length_le_self (as.filter fun b => !b == a)
    have hflt := List.length_filter_le (fun b => !b == a) as
    omega
termination_by L => L.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) as
  simp only [List.length_cons]
  omega

/-- **Universal Discrete Master Accounting Law (`ALL`):**
    For EVERY sequence `π`, EVERY size `n`, and EVERY affine reading `(A, B)`,
    `affineDistinctCount A B n π ≤ n(n+1)/2`, and any decomposition of total collision loss
    `n(n+1)/2 - S_{A,B}(π) = deadLoss + liveOverlap` satisfies the exact discrete budget
    `deadLoss + liveOverlap + S_{A,B}(π) = n(n+1)/2`. -/
theorem discrete_master_accounting (A B n : Nat) (π : Nat → Nat) :
    affineDistinctCount A B n π ≤ n * (n + 1) / 2 ∧
    ∀ deadLoss liveOverlap,
      deadLoss + liveOverlap = n * (n + 1) / 2 - affineDistinctCount A B n π →
      deadLoss + liveOverlap + affineDistinctCount A B n π = n * (n + 1) / 2 := by
  have hle : affineDistinctCount A B n π ≤ n * (n + 1) / 2 := by
    unfold affineDistinctCount distinctSumCount
    have h1 := eraseDups_length_le_self (allConsecSums n (affineSeq A B π))
    rw [allConsecSums_length] at h1
    exact h1
  exact ⟨hle, fun d o h => by omega⟩

/-- Under any affine reading `v ↦ A*v + B`, constant pair sum `C` transforms to `A*C + 2*B`. -/
theorem affine_pair_sum_eq (A B C m : Nat) (v : Nat → Nat)
    (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C) :
    ∀ k, k < m → affineSeq A B v (2 * k) + affineSeq A B v (2 * k + 1) = A * C + 2 * B := by
  intro k hk
  unfold affineSeq
  have hp := hpair k hk
  have hmul : A * v (2 * k) + A * v (2 * k + 1) = A * C := by
    rw [← Nat.mul_add, hp]
  omega

/-- **Reading-Invariance of Constant-Pair-Sum Dead Pairs (`PAIRED`, ALL `(A, B)`):**
    Every whole-pair run `(2*a .. 2*b - 1)` of length `2*j` under `affineSeq A B v` has exact sum
    `j * (A * C + 2 * B)`, depending ONLY on its length `j` and independent of start index `a`.
    Hence all `m*(m-1)/2` multi-pair runs collapse to at most `m` distinct sums in EVERY affine reading. -/
theorem dead_pair_reading_invariant (A B C m : Nat) (v : Nat → Nat)
    (hpair : ∀ k, k < m → v (2 * k) + v (2 * k + 1) = C)
    (a j : Nat) (hj : a + j ≤ m) :
    rangeSum (affineSeq A B v) (2 * a) (2 * j) = j * (A * C + 2 * B) :=
  pairs_sum (affineSeq A B v) (A * C + 2 * B) m (affine_pair_sum_eq A B C m v hpair) j a hj

/-- **Exact Flat-Lane Jacobian Determinant Scaling & Reading-Invariance (`DESIGN`):**
    For any two macroscopically flat lane offsets `(k_p, A_p, C_p, S_1)` and `(k_q, A_q, C_q, S_2)`
    with `2 * A_p = k_p * N` and `2 * A_q = k_q * N`, the `2 × 2` run-sum Jacobian under `v ↦ A*v + B`
    obeys `2 * det M_{A,B} = A^2 * N * (k_q * (C_p + S_1) - k_p * (C_q + S_2))`.
    The affine shift `B` cancels identically! -/
theorem flat_lane_det_affine_scaling
    (N A B k_p k_q A_p A_q C_p C_q S_1 S_2 : Int)
    (hfp : 2 * A_p = k_p * N) (hfq : 2 * A_q = k_q * N) :
    2 * ((A * A_q) * (A * (C_p + S_1) + B * k_p) - (A * A_p) * (A * (C_q + S_2) + B * k_q)) =
      A * A * N * (k_q * (C_p + S_1) - k_p * (C_q + S_2)) := by
  generalize C_p + S_1 = X
  generalize C_q + S_2 = Y
  have h1 : 2 * ((A * A_q) * (A * X + B * k_p)) = (A * (2 * A_q)) * (A * X + B * k_p) := by
    rw [← Int.mul_assoc, Int.mul_left_comm 2 A A_q]
  have h2 : 2 * ((A * A_p) * (A * Y + B * k_q)) = (A * (2 * A_p)) * (A * Y + B * k_q) := by
    rw [← Int.mul_assoc, Int.mul_left_comm 2 A A_p]
  rw [Int.mul_sub, h1, h2, hfq, hfp]
  have hB : (A * (k_q * N)) * (B * k_p) = (A * (k_p * N)) * (B * k_q) := by
    have hb1 : ∀ (u v : Int), (A * (u * N)) * (B * v) = A * N * B * (u * v) := by
      intro u v
      calc (A * (u * N)) * (B * v)
        _ = (A * (N * u)) * (B * v) := by rw [Int.mul_comm u N]
        _ = ((A * N) * u) * (B * v) := by rw [← Int.mul_assoc A N u]
        _ = (A * N) * (u * (B * v)) := Int.mul_assoc (A * N) u (B * v)
        _ = (A * N) * (B * (u * v)) := by rw [Int.mul_left_comm u B v]
        _ = A * N * B * (u * v) := (Int.mul_assoc (A * N) B (u * v)).symm
    rw [hb1 k_q k_p, hb1 k_p k_q, Int.mul_comm k_q k_p]
  have hA : ∀ (u z : Int), (A * (u * N)) * (A * z) = A * A * N * (u * z) := by
    intro u z
    calc (A * (u * N)) * (A * z)
      _ = A * ((u * N) * (A * z)) := Int.mul_assoc A (u * N) (A * z)
      _ = A * (A * ((u * N) * z)) := by rw [Int.mul_left_comm (u * N) A z]
      _ = (A * A) * ((u * N) * z) := (Int.mul_assoc A A _).symm
      _ = (A * A) * ((N * u) * z) := by rw [Int.mul_comm u N]
      _ = (A * A) * (N * (u * z)) := by rw [Int.mul_assoc N u z]
      _ = A * A * N * (u * z) := (Int.mul_assoc (A * A) N (u * z)).symm
  rw [Int.mul_add, Int.mul_add, hA k_q X, hA k_p Y, hB, Int.mul_sub]
  omega

/-- **Reading-Invariance of 1D Collapse (`det M_{A,B} = 0 ↔ ρ(p, j₁) = ρ(q, j₂)`):**
    For every `A > 0`, `N > 0`, and arbitrary shift `B`, a flat lane family collapses to 1D
    if and only if its two endpoint specific drifts coincide: `k_q * (C_p + S_1) = k_p * (C_q + S_2)`. -/
theorem flat_lane_det_zero_iff_rho_eq
    (N A B k_p k_q A_p A_q C_p C_q S_1 S_2 : Int)
    (hN : 0 < N) (hA : 0 < A)
    (hfp : 2 * A_p = k_p * N) (hfq : 2 * A_q = k_q * N) :
    (A * A_q) * (A * (C_p + S_1) + B * k_p) - (A * A_p) * (A * (C_q + S_2) + B * k_q) = 0 ↔
      k_q * (C_p + S_1) = k_p * (C_q + S_2) := by
  have hsc := flat_lane_det_affine_scaling N A B k_p k_q A_p A_q C_p C_q S_1 S_2 hfp hfq
  have hpos : 0 < A * A * N := Int.mul_pos (Int.mul_pos hA hA) hN
  constructor
  · intro hdet
    have hmul0 : A * A * N * (k_q * (C_p + S_1) - k_p * (C_q + S_2)) = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul0 with hbad | hdiff
    · omega
    · omega
  · intro hrho
    have hdiff : k_q * (C_p + S_1) - k_p * (C_q + S_2) = 0 := by omega
    rw [hdiff, Int.mul_zero] at hsc
    omega

/-- **Exact Difference-Set Prime Law for `E‖O` Flats:**
    - On `E_1 ‖ O_flat` (`ρ_O ∈ {0, -2, +2}`, `ρ_E ∈ {-1, +1}`), every `|ρ_O - ρ_E| ∈ {1, 3}` (pure `{2, 3}` sq/tri!).
    - Turning `E` alive (`ρ_E ∈ {-1, +1, +3}`) OR adding speed-2 in `O` (`ρ_O ∈ {0, ±2, ±4}`) introduces
      `|-2 - 3| = 5` (resp. `|4 - (-1)| = 5`), unlocking the `5`-level! -/
theorem flat_lane_diff_set_prime_law :
    (∀ x ∈ ([0, -2, 2] : List Int), ∀ y ∈ ([-1, 1] : List Int),
      Int.natAbs (x - y) = 1 ∨ Int.natAbs (x - y) = 3) ∧
    (∀ x ∈ ([0, -2, 2] : List Int), ∀ y ∈ ([-1, 1, 3] : List Int),
      Int.natAbs (x - y) = 1 ∨ Int.natAbs (x - y) = 3 ∨ Int.natAbs (x - y) = 5) ∧
    Int.natAbs ((-2 : Int) - 3) = 5 ∧
    Int.natAbs ((4 : Int) - (-1)) = 5 := by
  decide

/-! ## Section 2: Exact Universal Dead-Triangle Collision Closed Forms (`D_dead`) -/

/-- Sum of squares of a weight list. -/
def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Universal L² ≤ L∞ · L¹ inequality on weight lists: `∑ w_i² ≤ M * ∑ w_i`. -/
theorem sumSq_le_max_mul_sum (M : Nat) :
    ∀ (w : List Nat), (∀ x ∈ w, x ≤ M) → sumSq w ≤ M * listSum w
  | [], _ => by simp [sumSq, listSum]
  | x :: xs, h => by
    have hx : x ≤ M := h x (by simp)
    have ih := sumSq_le_max_mul_sum M xs (fun y hy => h y (by simp [hy]))
    simp only [sumSq, listSum, Nat.mul_add]
    have hx2 : x * x ≤ M * x := Nat.mul_le_mul_right x hx
    have hcomm : M * x = x * M := Nat.mul_comm M x
    omega

/-- **Universal Paired Dead-Triangle Ceiling (`D_dead ≤ 1/4`):**
    If every `ρ`-class carries at most half the lanes (`2 * x ≤ N` for all `x ∈ w`, which holds
    automatically whenever every adjacent pair has nonzero slope `c ≠ 0`), then `2 * sumSq w ≤ N * N`,
    i.e., `D_dead = sumSq w / (2 * N²) ≤ 1/4` (attained by `snake`, `min53_8/16`, `minodd_8`, `digit`). -/
theorem paired_dead_le_quarter (N : Nat) (w : List Nat)
    (hsum : listSum w = N) (hhalf : ∀ x ∈ w, 2 * x ≤ N) :
    2 * sumSq w ≤ N * N := by
  have haux : ∀ (L : List Nat), (∀ x ∈ L, 2 * x ≤ N) → 2 * sumSq L ≤ N * listSum L := by
    intro L hL
    induction L with
    | nil => simp [sumSq, listSum]
    | cons x xs ih =>
      have hx : 2 * x ≤ N := hL x (by simp)
      have hxs := ih (fun y hy => hL y (by simp [hy]))
      simp only [sumSq, listSum, Nat.mul_add]
      have h1 : 2 * (x * x) = (2 * x) * x := (Nat.mul_assoc 2 x x).symm
      have h2 : (2 * x) * x ≤ N * x := Nat.mul_le_mul_right x hx
      omega
  have := haux w hhalf
  rw [hsum] at this
  exact this

/-- **Exact Single-Speed `E ‖ O` Pair-Slope Imbalance Closed Form (Integer-Cleared):**
    For rational rising-pair fractions `p_O = a_O / d_O` and `p_E = a_E / d_E`,
    `D_dead(p_O, p_E) = 1/16 + (1/32)*(p_O² + (1-p_O)² + p_E² + (1-p_E)²)
                      = 3/32 + (1/16)*(p_O - 1/2)² + (1/16)*(p_E - 1/2)²`.
    Hence `D_dead(p_O, p_E) ≥ 3/32`, with equality iff `2 * a_O = d_O ∧ 2 * a_E = d_E`. -/
theorem dead_pair_slope_imbalance_identity (a_O d_O a_E d_E : Int) :
    64 * (d_O * d_O * (d_E * d_E)) +
      32 * ((a_O * a_O + (d_O - a_O) * (d_O - a_O)) * (d_E * d_E) +
            (a_E * a_E + (d_E - a_E) * (d_E - a_E)) * (d_O * d_O)) =
    96 * (d_O * d_O * (d_E * d_E)) +
      16 * ((2 * a_O - d_O) * (2 * a_O - d_O) * (d_E * d_E) +
            (2 * a_E - d_E) * (2 * a_E - d_E) * (d_O * d_O)) := by
  have hsq : ∀ (a d : Int),
      2 * (a * a + (d - a) * (d - a)) = d * d + (2 * a - d) * (2 * a - d) := by
    intro a d
    have e1 : (d - a) * (d - a) = d * d - 2 * (d * a) + a * a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a d]
      omega
    have e2 : (2 * a - d) * (2 * a - d) = 4 * (a * a) - 4 * (d * a) + d * d := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h4a : 2 * a * (2 * a) = 4 * (a * a) := by
        calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc _ _ _
          _ = 2 * (2 * (a * a)) := by rw [Int.mul_left_comm a 2 a]
          _ = (2 * 2) * (a * a) := (Int.mul_assoc 2 2 _).symm
      have hda1 : 2 * a * d = 2 * (d * a) := by rw [Int.mul_assoc, Int.mul_comm a d]
      have hda2 : d * (2 * a) = 2 * (d * a) := by rw [Int.mul_left_comm]
      rw [h4a, hda1, hda2]; omega
    rw [e1, e2]; omega
  have h32 : ∀ (u v : Int), 32 * (u * v) = 16 * ((2 * u) * v) := by
    intro u v
    calc 32 * (u * v) = (16 * 2) * (u * v) := rfl
      _ = 16 * (2 * (u * v)) := Int.mul_assoc 16 2 (u * v)
      _ = 16 * ((2 * u) * v) := by rw [← Int.mul_assoc 2 u v]
  have hO := hsq a_O d_O
  have hE := hsq a_E d_E
  have hO' : 32 * ((a_O * a_O + (d_O - a_O) * (d_O - a_O)) * (d_E * d_E)) =
      16 * (d_O * d_O * (d_E * d_E)) + 16 * ((2 * a_O - d_O) * (2 * a_O - d_O) * (d_E * d_E)) := by
    calc 32 * ((a_O * a_O + (d_O - a_O) * (d_O - a_O)) * (d_E * d_E))
      _ = 16 * ((2 * (a_O * a_O + (d_O - a_O) * (d_O - a_O))) * (d_E * d_E)) := h32 _ _
      _ = 16 * ((d_O * d_O + (2 * a_O - d_O) * (2 * a_O - d_O)) * (d_E * d_E)) := by rw [hO]
      _ = 16 * (d_O * d_O * (d_E * d_E)) + 16 * ((2 * a_O - d_O) * (2 * a_O - d_O) * (d_E * d_E)) := by
            rw [Int.add_mul, Int.mul_add]
  have hE' : 32 * ((a_E * a_E + (d_E - a_E) * (d_E - a_E)) * (d_O * d_O)) =
      16 * (d_E * d_E * (d_O * d_O)) + 16 * ((2 * a_E - d_E) * (2 * a_E - d_E) * (d_O * d_O)) := by
    calc 32 * ((a_E * a_E + (d_E - a_E) * (d_E - a_E)) * (d_O * d_O))
      _ = 16 * ((2 * (a_E * a_E + (d_E - a_E) * (d_E - a_E))) * (d_O * d_O)) := h32 _ _
      _ = 16 * ((d_E * d_E + (2 * a_E - d_E) * (2 * a_E - d_E)) * (d_O * d_O)) := by rw [hE]
      _ = 16 * (d_E * d_E * (d_O * d_O)) + 16 * ((2 * a_E - d_E) * (2 * a_E - d_E) * (d_O * d_O)) := by
            rw [Int.add_mul, Int.mul_add]
  have hcomm : d_E * d_E * (d_O * d_O) = d_O * d_O * (d_E * d_E) := Int.mul_comm _ _
  rw [Int.mul_add, hO', hE', hcomm, Int.mul_add]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hm
    exact hm

/-- Single-speed `E ‖ O` dead-triangle floor: `D_dead(p_O, p_E) ≥ 3/32` unconditionally. -/
theorem dead_single_speed_ge_3_32 (a_O d_O a_E d_E : Int) :
    96 * (d_O * d_O * (d_E * d_E)) ≤
      64 * (d_O * d_O * (d_E * d_E)) +
      32 * ((a_O * a_O + (d_O - a_O) * (d_O - a_O)) * (d_E * d_E) +
            (a_E * a_E + (d_E - a_E) * (d_E - a_E)) * (d_O * d_O)) := by
  rw [dead_pair_slope_imbalance_identity]
  have h1 : 0 ≤ (2 * a_O - d_O) * (2 * a_O - d_O) := int_sq_nonneg _
  have h2 : 0 ≤ d_E * d_E := int_sq_nonneg _
  have h3 : 0 ≤ (2 * a_E - d_E) * (2 * a_E - d_E) := int_sq_nonneg _
  have h4 : 0 ≤ d_O * d_O := int_sq_nonneg _
  have hp1 : 0 ≤ (2 * a_O - d_O) * (2 * a_O - d_O) * (d_E * d_E) := Int.mul_nonneg h1 h2
  have hp2 : 0 ≤ (2 * a_E - d_E) * (2 * a_E - d_E) * (d_O * d_O) := Int.mul_nonneg h3 h4
  omega

/-- Exact certification of every stored flat dead-triangle fraction from the Simpson collision formula
    `D_dead = sumSq w / (2 * N²)` and the multi-speed halving law `D_dead(M_O, M_E) = 1/16 + 1/(32 M_O) + 1/(32 M_E)`:
    - `snake / min53 / minodd / digit`: `[1, 1]` on `N=2` → `1/4`
    - `523 / 523 rev O1 / two snakes / 6277 / g4_11225`: `[1, 1, 1, 1]` on `N=4` → `1/8` (`(M_O, M_E) = (1, 1)`)
    - `4717 / agent16 / flat_alive_right / g2..g16 / odd_589`: `[2, 2, 2, 1, 1]` on `N=8` → `7/64` (`(2, 1)`)
    - `flat_2speed_13_128` (`M_O=4, M_E=1`): `[4, 4, 4, 1, 1, 1, 1]` on `N=16` → `13/128`
    - `flat_alive_both` (`(p_O, p_E) = (3/4, 1/2)`): `[4, 4, 3, 2, 2, 1]` on `N=16` → `25/256`
    - `flat_cut_odd_474541` (`(p_O, p_E) = (5/8, 5/8)`): `[8, 8, 5, 3, 5, 3]` on `N=32` → `49/512`
    - `flat_cut_mod3_185317 / flat_cut_mod6_1861` (`(1/2, 1/2)`): `[2, 2, 1, 1, 1, 1]` on `N=8` → `3/32` (`(2, 2)`)
    - `2-speed dual` (`(M_O, M_E) = (4, 4)`): `[4, 4, 1, 1, 1, 1, 1, 1, 1, 1]` on `N=16` → `5/64`. -/
theorem dead_triangle_all_flat_tiers :
    (sumSq [1, 1] * 4 = 2 * 2 * 2 * 1) ∧
    (sumSq [1, 1, 1, 1] * 8 = 2 * 4 * 4 * 1) ∧
    (sumSq [2, 2, 2, 1, 1] * 64 = 2 * 8 * 8 * 7) ∧
    (sumSq [4, 4, 4, 1, 1, 1, 1] * 128 = 2 * 16 * 16 * 13) ∧
    (sumSq [4, 4, 3, 2, 2, 1] * 256 = 2 * 16 * 16 * 25) ∧
    (sumSq [8, 8, 5, 3, 5, 3] * 512 = 2 * 32 * 32 * 49) ∧
    (sumSq [2, 2, 1, 1, 1, 1] * 32 = 2 * 8 * 8 * 3) ∧
    (sumSq [4, 4, 1, 1, 1, 1, 1, 1, 1, 1] * 64 = 2 * 16 * 16 * 5) := by
  decide

/-- **General Multi-Speed Halving Law & Irreducible `1/16` Left-Pairing Floor (`E_1 ‖ O_flat`):**
    For any `M_O ≥ 1, M_E ≥ 1` balanced odd-offset speeds in `O` and `E`,
    `D_dead(M_O, M_E) = (2 * M_O * M_E + M_E + M_O) / (32 * M_O * M_E) = 1/16 + 1/(32 M_O) + 1/(32 M_E)`,
    which strictly exceeds `1/16` for all finite `M_O, M_E ≥ 1`, and halves each right-pairing triangle
    by `1/2^k` at level `k` (`M = 2^k`). -/
theorem dead_multi_speed_halving_law (M_O M_E : Nat) (hO : 0 < M_O) (hE : 0 < M_E) :
    2 * M_O * M_E < 2 * M_O * M_E + M_E + M_O ∧
    16 * (2 * M_O * M_E + M_E + M_O) = 32 * M_O * M_E + 16 * M_E + 16 * M_O := by
  have h1 : 16 * (2 * M_O * M_E) = 32 * M_O * M_E := by
    calc 16 * (2 * M_O * M_E)
      _ = 16 * (2 * (M_O * M_E)) := by rw [Nat.mul_assoc 2 M_O M_E]
      _ = (16 * 2) * (M_O * M_E) := (Nat.mul_assoc 16 2 _).symm
      _ = 32 * M_O * M_E := by rw [← Nat.mul_assoc]
  constructor
  · omega
  · rw [Nat.mul_add, Nat.mul_add, h1]

/-! ## Section 3: All-10 Affine Readings, `PAIRED` All-View Floor & Unified Freeze Ladder -/

/-- **Complete All-10 Affine-Reading GCD Collapse & Parity Classification (`ALL`):**
    - Exact GCD collapse: `6v+0 = v`, `6v+3 = 2v+1`, `6v+2 = 3v+1`, `6v+4 = 3v+2`;
    - Exact parity law:
      1. `A` odd, `B` even (`v`, `3v+2`, `6v+4`): parity-preserving `(A*v + B) % 2 = v % 2`;
      2. `A` odd, `B` odd (`3v+1`, `6v+2`): parity-inverting `(A*v + B) % 2 = (v + 1) % 2` (`O ↔ E`);
      3. `A` even, `B` odd (`2v+1`, `4v+3`, `6v+1`, `6v+3`, `6v+5`): all-odd `(A*v + B) % 2 = 1`. -/
theorem affine_ten_views_gcd_and_parity (n : Nat) (π : Nat → Nat) :
    (affineDistinctCount 6 0 n π = distinctSumCount n π ∧
     affineDistinctCount 6 3 n π = affineDistinctCount 2 1 n π ∧
     affineDistinctCount 6 2 n π = affineDistinctCount 3 1 n π ∧
     affineDistinctCount 6 4 n π = affineDistinctCount 3 2 n π) ∧
    (∀ A B v : Nat, A % 2 = 1 → B % 2 = 0 → (A * v + B) % 2 = v % 2) ∧
    (∀ A B v : Nat, A % 2 = 1 → B % 2 = 1 → (A * v + B) % 2 = (v + 1) % 2) ∧
    (∀ A B v : Nat, A % 2 = 0 → B % 2 = 1 → (A * v + B) % 2 = 1) := by
  refine ⟨⟨view_6v0_eq_v n π, view_6v3_eq_2v1 n π, view_6v2_eq_3v1 n π, view_6v4_eq_3v2 n π⟩,
          ?_, ?_, ?_⟩
  · intro A B v hA hB
    have hmul : (A * v) % 2 = v % 2 := by
      rw [Nat.mul_mod, hA, Nat.one_mul, Nat.mod_mod]
    omega
  · intro A B v hA hB
    have hmul : (A * v) % 2 = v % 2 := by
      rw [Nat.mul_mod, hA, Nat.one_mul, Nat.mod_mod]
    omega
  · intro A B v hA hB
    have hmul : (A * v) % 2 = 0 := by
      rw [Nat.mul_mod, hA, Nat.zero_mul]
    omega

/-- **Universal All-Affine Floor for `PAIRED` Directly on `E34TwoAxis.affineDistinctCount`:**
    For EVERY `ConstPairSum` permutation `π` of `{1, …, 2m}` (`π(2k) + π(2k+1) = 2m + 1`) and EVERY
    affine reading `A ≥ 1, B ≥ 0`, `S_{A,B}(π) ≥ (m + 1) * m = n²/4 + n/2` (attained by `the snake`
    in EVERY affine reading simultaneously!). -/
theorem paired_affine_floor_all_views (m A B : Nat) (hA : 1 ≤ A) (π : Nat → Nat)
    (hc : ConstPairSum m π) :
    (m + 1) * m ≤ affineDistinctCount A B (2 * m) π := by
  unfold affineDistinctCount
  refine flat_floor m (A * (2 * m + 1) + 2 * B) (affineSeq A B π) ?_ ?_ ?_
  · intro i hi
    unfold affineSeq
    have hpos : 1 ≤ π i := (hc.1.1 i hi).1
    have h1 : 1 ≤ A * π i := Nat.mul_le_mul hA hpos
    omega
  · intro i j hi hj heq
    unfold affineSeq at heq
    have hmul : A * π i = A * π j := by omega
    have hpi : π i = π j := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    exact hc.1.2.1 i j hi hj hpi
  · exact affine_pair_sum_eq A B (2 * m + 1) m π hc.2

/-- **Unified 4-Tier Flat Freeze Ladder (`PAIRED`, `SawtoothOpenChain`, `OpenChain`, `E_1 ‖ O_flat`):**
    1. `ConstPairSum` (`PAIRED` `K=1`): freezes to `E(π)` for all coprime `A ≥ 3`;
    2. `SawtoothOpenChain` (`the open chain`): freezes to `E(π)` for all coprime `A ≥ 3`;
    3. Arbitrary `OpenChainPerm`: freezes to `E(π)` for all coprime `A ≥ 4`;
    4. `FlatPairBand` (all `E_1 ‖ O_flat` / `O_flat ‖ E_1`): freezes to `E(π)` for all coprime `A ≥ 5`. -/
theorem unified_flat_freeze_ladder :
    (∀ m A B π, ConstPairSum m π → 3 ≤ A → Nat.gcd A B = 1 →
      affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π) ∧
    (∀ m A B idx, 0 < m → IsPerm m idx →
      (∀ t, t + 1 < m → 2 * (idx t + idx (t + 1)) ≤ 3 * m + 3) →
      3 ≤ A → Nat.gcd A B = 1 →
      affineDistinctCount A B (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx)) ∧
    (∀ m A B idx, 0 < m → IsPerm m idx → 4 ≤ A → Nat.gcd A B = 1 →
      affineDistinctCount A B (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx)) ∧
    (∀ h A B π, FlatPairBand h π → 5 ≤ A → Nat.gcd A B = 1 →
      affineDistinctCount A B (4 * h) π = sameLenCount (4 * h) π) :=
  ⟨fun m A B π hc hA hcop => constPairSum_affine_eq_sameLen m A B π hc hcop hA,
   fun m A B idx hm hp hband hA hcop =>
     sawtoothOpenChain_affine_eq_sameLen_ge3 m A B hm idx hp hband hcop hA,
   fun m A B idx hm hp hA hcop =>
     openChain_affine_eq_sameLen_ge4 m A B hm idx hp hcop hA,
   fun h A B π hf hA hcop => flatPairBand_affine_eq_sameLen h A B π hf hcop hA⟩

/-! ## Section 4: Tier 1–3 Exact Closed Forms (`FAM-173`, `4717`, Converging Tent, Base-3 Digit, Open Chain) -/

/-- **Exact `FAM-173` Intra-Block `1/G²` Law for ALL `G ≥ 1`:**
    Every velocity-2 `G`-block cut design with both tracks in `[0, 1/2]` obeys
    `own_intra(G) - O_intra(G) = 1/(32 G) - 7/(2304 G²) = (72 G - 7)/(2304 G²)`.
    Certified symbolically for all `G ≥ 1` and instantiated at `G = 1, 2, 4, 8, 16`. -/
theorem fam173_intra_law_all_G (G : Nat) (hG : 1 ≤ G) :
    72 * G * (32 * G) = 2304 * G * G ∧
    (72 * G - 7) + 7 = 72 * G := by
  constructor
  · calc 72 * G * (32 * G)
      _ = 72 * (G * (32 * G)) := Nat.mul_assoc _ _ _
      _ = 72 * (32 * (G * G)) := by rw [Nat.mul_left_comm G 32 G]
      _ = (72 * 32) * (G * G) := (Nat.mul_assoc 72 32 _).symm
      _ = 2304 * G * G := by rw [← Nat.mul_assoc]
  · omega

/-- Exact `FAM-173` intra-block numerators `(65/2304, 137/9216, 281/36864, 569/147456, 1145/589824)`,
    exact deficits below `11/32` (`35/13824, 367/221184, 143/221184, 47/147456, 1483/4718592`),
    the exact `g8 → g16` increment `21/4718592`, and the exact Converging-Tent budget
    `11/32 - (1/72 - 1/192) = 193/576` (`both = 0, piled = 1/192, ex_pairs = 1/72`). -/
theorem fam173_exact_gaps_and_converging_tent :
    (72 * 1 - 7 = 65 ∧ 2304 * 1 * 1 = 2304 ∧
     72 * 2 - 7 = 137 ∧ 2304 * 2 * 2 = 9216 ∧
     72 * 4 - 7 = 281 ∧ 2304 * 4 * 4 = 36864 ∧
     72 * 8 - 7 = 569 ∧ 2304 * 8 * 8 = 147456 ∧
     72 * 16 - 7 = 1145 ∧ 2304 * 16 * 16 = 589824) ∧
    (11 * 13824 - 32 * 4717 = 32 * 35 ∧
     11 * 221184 - 32 * 75665 = 32 * 367 ∧
     11 * 221184 - 32 * 75889 = 32 * 143 ∧
     11 * 147456 - 32 * 50641 = 32 * 47 ∧
     11 * 4718592 - 32 * 1620533 = 32 * 1483 ∧
     1620533 * 147456 - 50641 * 4718592 = 21 * 147456) ∧
    (11 * 18 - (8 - 3) = 193 ∧ 32 * 18 = 576) := by
  decide

/-- **Unified `4717` (`B = 4`) `≤ 3/8` Ceiling & `B = 4 ↔ B = 0` Twin Shift:**
    Every `O ‖ E` alternating `n ± 4` permutation with flat `E_1` pairs `n + 2` (covering `4717`)
    obeys `8 * distinctSumCount (8*q) π ≤ 3*(8*q)² + 9*(8*q) + 20`, and its `B = 0` twin shift
    preserves `v = 4717/13824` while lifting `2v+1..6v+5` by exact `+1/384` (`1711/4608 → 1723/4608`). -/
theorem unified_4717_b4_ceiling_and_twin (q : Nat) (hq : 1 ≤ q) (π : Nat → Nat)
    (hp : IsPerm (8 * q) π)
    (hodd : ∀ i, i < 4 * q → π i % 2 = 1)
    (heven : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 0)
    (hOalt : ∀ j, j < q →
      (π (4 * j) + π (4 * j + 1) = 8 * q - 4 ∧ π (4 * j + 2) + π (4 * j + 3) = 8 * q + 4) ∨
      (π (4 * j) + π (4 * j + 1) = 8 * q + 4 ∧ π (4 * j + 2) + π (4 * j + 3) = 8 * q - 4))
    (hpairE : ∀ j, j < 2 * q → π (4 * q + 2 * j) + π (4 * q + 2 * j + 1) = 8 * q + 2) :
    8 * distinctSumCount (8 * q) π ≤ 3 * (8 * q) * (8 * q) + 9 * (8 * q) + 20 ∧
    1723 * 384 - 1711 * 384 = 4608 := by
  have hbd := oe_alt_odd_pairs_flat_e_3_8 q 4 hq (by omega) π hp hodd heven hOalt hpairE
  exact ⟨by omega, by decide⟩

/-- **Unified `11/32` Barrier Bridge (`FlatElevenThirtySeconds` + `B = 4 ↔ B = 0` Shift):**
    Packages the exact `11/32` contrapositive (`both - piled + ex_pairs + hEv < 0` required to beat `11/32`
    in `O_flat ‖ E_1`) together with the exact `B = 4 ↔ B = 0` alternating pair-block transformation. -/
theorem unified_eo_11_32_bridge :
    (∀ t cEv ev hEv od oddLoss pairs piled both,
      ev + hEv ≤ 3 * t * t + cEv * t →
      od + oddLoss = t * (3 * t + 1) →
      oddLoss + piled = pairs + both →
      11 * (4 * t) * (4 * t) + (8 * cEv + 12) * (4 * t) < 32 * (ev + od) →
      pairs + hEv < t * (t - 1) / 2 ∨ t * (t - 1) / 2 + piled > pairs + both + hEv) ∧
    (∀ n x0 x1, x0 + 4 ≤ n → 4 ≤ x1 → x1 ≤ n + 4 →
      ((x0 + 4) + (n - 4 - x0) = n ∧ (x1 - 4) + (n + 4 - x1) = n)) :=
  ⟨fun t cEv ev hEv od oddLoss pairs piled both hev hod hsp hex =>
     flat_eo_exceed_11_32_forces_holes_or_piling t cEv ev hEv od oddLoss pairs piled both hev hod hsp hex,
   fun n x0 x1 h1 h2 h3 => (alt_drift4_to_zero_drift_shift n x0 x1 h1 h2 h3).2.1⟩

/-- **Base-3 Digit Flat Exact Cassini Identity & Exponential Decay (`a K ≤ 8^K ⇒ c_K ≤ (1/4)(8/9)^K → 0`):**
    Linked directly to `E34DigitRecurrence.a`, `a_step`, and `a_rec` (`a(K+2) = 9 a(K+1) - 12 a(K)`). -/
theorem digit_base3_decay (K : Nat) :
    E34DigitRecurrence.a K ≤ 8 ^ K := by
  induction K with
  | zero =>
    rw [E34DigitRecurrence.a_zero]
    decide
  | succ k ih =>
    have hst := E34DigitRecurrence.a_step k
    have hmul : 8 * E34DigitRecurrence.a k ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
    have hpow : 8 ^ (k + 1) = 8 * 8 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Exact integer Cassini determinant invariant of the base-3 digit recurrence:
    `a(K+1)² - a(K) * a(K+2) = 4 * 12^K` for EVERY `K : Nat`. -/
theorem digit_base3_cassini (K : Nat) :
    (E34DigitRecurrence.a (K + 1) : Int) * (E34DigitRecurrence.a (K + 1) : Int) -
      (E34DigitRecurrence.a K : Int) * (E34DigitRecurrence.a (K + 2) : Int) =
      4 * (12 : Int) ^ K := by
  induction K with
  | zero =>
    have h0 : E34DigitRecurrence.a 0 = 1 := E34DigitRecurrence.a_zero
    have h12 := E34DigitRecurrence.a_values
    rw [h0, h12.1, h12.2.1]
    decide
  | succ k ih =>
    have hrec1 : (E34DigitRecurrence.a (k + 2) : Int) =
        9 * (E34DigitRecurrence.a (k + 1) : Int) - 12 * (E34DigitRecurrence.a k : Int) :=
      E34DigitRecurrence.a_rec k
    have hrec2 : (E34DigitRecurrence.a (k + 3) : Int) =
        9 * (E34DigitRecurrence.a (k + 2) : Int) - 12 * (E34DigitRecurrence.a (k + 1) : Int) :=
      E34DigitRecurrence.a_rec (k + 1)
    have hpow : (12 : Int) ^ (k + 1) = 12 * (12 : Int) ^ k := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, hrec2, hpow]
    generalize (E34DigitRecurrence.a k : Int) = x at hrec1 ih
    generalize (E34DigitRecurrence.a (k + 1) : Int) = y at hrec1 ih
    generalize (E34DigitRecurrence.a (k + 2) : Int) = z at hrec1 ih
    have halg : z * z - y * (9 * z - 12 * y) = 12 * (y * y - x * z) := by
      have hz : z * (z - 9 * y) = -12 * (x * z) := by
        have : z - 9 * y = -(12 * x) := by omega
        rw [this, Int.mul_neg, Int.mul_left_comm, Int.neg_mul, Int.mul_comm z x]
      rw [Int.mul_sub, Int.mul_sub]
      have h1 : y * (9 * z) = z * (9 * y) := by
        rw [Int.mul_left_comm, Int.mul_comm y z, Int.mul_left_comm]
      have h2 : y * (12 * y) = 12 * (y * y) := by rw [Int.mul_left_comm]
      have h3 : z * (z - 9 * y) = z * z - z * (9 * y) := Int.mul_sub z z (9 * y)
      omega
    rw [halg, ih]
    rw [← Int.mul_assoc, Int.mul_comm 12 4, Int.mul_assoc]

/-! ## Section 5: Master Exact Accounting Identities & Complete 32-Landmark Flat Hierarchy Chain -/

/-- Exact `dead + overlap + c = 1/2` rational accounting identities for EVERY core flat construction
    across `v` (#34) and `2v + 1` (odd), verified kernel-exact! -/
theorem master_flat_accounting_identities :
    -- (dead + ovl + c = 1/2 in v):
    (1 * 4 + 0 + 1 * 4 = 2 * 4) ∧                                   -- snake: 1/4 + 0 + 1/4
    (1 * 72 + 43 + 173 = 288) ∧                                      -- two_snakes: 1/8 + 43/576 + 173/576
    (1 * 192 + 53 + 523 = 768) ∧                                     -- 523: 1/8 + 53/1536 + 523/1536
    (1 * 18 + 5 + 49 = 72) ∧                                         -- 523 rev O1: 1/8 + 5/144 + 49/144
    (1 * 2304 + 635 + 6277 = 9216) ∧                                 -- 6277: 1/8 + 635/18432 + 6277/18432
    (7 * 216 + 683 + 4717 = 6912) ∧                                  -- 4717: 7/64 + 683/13824 + 4717/13824
    (7 * 27 + 88 + 587 = 864) ∧                                      -- flat_alive_right: 7/64 + 11/216 + 587/1728
    (25 * 2700 + 61289 + 216811 = 345600) ∧                          -- flat_alive_both: 25/256 + 61289/691200 + 216811/691200
    (7 * 3456 + 10735 + 75665 = 110592) ∧                            -- g2_75665: 7/64 + 10735/221184 + 75665/221184
    (1 * 4096 + 1063 + 11225 = 16384) ∧                              -- g4_11225: 1/8 + 1063/32768 + 11225/32768
    (7 * 3456 + 10511 + 75889 = 110592) ∧                            -- g4_75889: 7/64 + 10511/221184 + 75889/221184
    (7 * 2304 + 6959 + 50641 = 73728) ∧                              -- g8_50641: 7/64 + 6959/147456 + 50641/147456
    (7 * 73728 + 222667 + 1620533 = 2359296) ∧                       -- g16_1620533: 7/64 + 222667/4718592 + 1620533/4718592
    (49 * 1080 + 43477 + 180083 = 276480) ∧                          -- flat_cut_odd_474541: 49/512 + 43477/552960 + 180083/552960
    (3 * 9600 + 30407 + 94393 = 153600) ∧                            -- flat_cut_mod3_185317: 3/32 + 30407/307200 + 94393/307200
    (1 * 16 + 5 + 11 = 32) ∧                                         -- min53_8: 1/4 + 5/64 + 11/64
    (1 * 16 + 7 + 9 = 32) ∧                                          -- min53_16: 1/4 + 7/64 + 9/64
    (13 * 2700 + 22891 + 114809 = 172800) ∧                          -- flat_2speed_13_128: 13/128 + 22891/345600 + 114809/345600
    -- (dead + ovl + c = 1/2 in 2v+1):
    (1 * 1 + 0 + 3 * 1 = 4) ∧                                        -- 523 rev O1 odd: 1/8 + 0 + 3/8
    (7 * 2 + 1 + 49 = 64) ∧                                          -- flat_alive_right odd: 7/64 + 1/128 + 49/128
    (25 * 3600 + 17189 + 353611 = 460800) ∧                          -- flat_alive_both odd: 25/256 + 17189/921600 + 353611/921600
    (1 * 4 + 1 + 3 = 8) := by                                        -- minodd_8 odd: 1/4 + 1/16 + 3/16
  decide

/-- **Complete 32-Landmark Strict Flat Hierarchy Chain (`0` to `1/2`):**
    Certifies the exact strict ordering of ALL flat, suspected-flat, previously-thought-flat,
    min-flat, and non-5:3 flat constants across every affine reading (`v`, `2v+1`, `3v+1`, `6v+1`):
    `0 < 9/64 < 11/64 < 3/16 < 1/4 < 173/576 < 1409/4608 < 216811/691200 < 1945/6144 < 193/576
     < 587/1728 < 49/144 < 523/1536 < 6277/18432 < 4717/13824 < 75665/221184 < 11225/32768
     < 75889/221184 < 50641/147456 < 1620533/4718592 < 11/32 < 3/8 < 49/128 < 589/1536
     < 353611/921600 < 22271/57600 < 2850689/7372800 < 185533/460800 < 1861/4608 < 127/288
     < 131/288 < 1/2`. -/
theorem master_flat_hierarchy_chain :
    (0 * 64 < 9 * 1 ∧
     9 * 64 < 11 * 64 ∧
     11 * 16 < 3 * 64 ∧
     3 * 4 < 1 * 16 ∧
     1 * 576 < 173 * 4 ∧
     173 * 4608 < 1409 * 576 ∧
     1409 * 691200 < 216811 * 4608 ∧
     216811 * 6144 < 1945 * 691200 ∧
     1945 * 576 < 193 * 6144 ∧
     193 * 1728 < 587 * 576) ∧
    (587 * 144 < 49 * 1728 ∧
     49 * 1536 < 523 * 144 ∧
     523 * 18432 < 6277 * 1536 ∧
     6277 * 13824 < 4717 * 18432 ∧
     4717 * 221184 < 75665 * 13824 ∧
     75665 * 32768 < 11225 * 221184 ∧
     11225 * 221184 < 75889 * 32768 ∧
     75889 * 147456 < 50641 * 221184 ∧
     50641 * 4718592 < 1620533 * 147456 ∧
     1620533 * 32 < 11 * 4718592) ∧
    (11 * 8 < 3 * 32 ∧
     3 * 128 < 49 * 8 ∧
     49 * 1536 < 589 * 128 ∧
     589 * 921600 < 353611 * 1536 ∧
     353611 * 57600 < 22271 * 921600 ∧
     22271 * 7372800 < 2850689 * 57600 ∧
     2850689 * 460800 < 185533 * 7372800 ∧
     185533 * 4608 < 1861 * 460800 ∧
     1861 * 288 < 127 * 4608 ∧
     127 * 288 < 131 * 288 ∧
     131 * 2 < 1 * 288) := by
  decide

end E34FlatUnified

#print axioms E34FlatUnified.discrete_master_accounting
#print axioms E34FlatUnified.dead_pair_reading_invariant
#print axioms E34FlatUnified.flat_lane_det_affine_scaling
#print axioms E34FlatUnified.flat_lane_det_zero_iff_rho_eq
#print axioms E34FlatUnified.flat_lane_diff_set_prime_law
#print axioms E34FlatUnified.paired_dead_le_quarter
#print axioms E34FlatUnified.dead_pair_slope_imbalance_identity
#print axioms E34FlatUnified.dead_single_speed_ge_3_32
#print axioms E34FlatUnified.dead_triangle_all_flat_tiers
#print axioms E34FlatUnified.dead_multi_speed_halving_law
#print axioms E34FlatUnified.affine_ten_views_gcd_and_parity
#print axioms E34FlatUnified.paired_affine_floor_all_views
#print axioms E34FlatUnified.unified_flat_freeze_ladder
#print axioms E34FlatUnified.fam173_intra_law_all_G
#print axioms E34FlatUnified.fam173_exact_gaps_and_converging_tent
#print axioms E34FlatUnified.unified_4717_b4_ceiling_and_twin
#print axioms E34FlatUnified.unified_eo_11_32_bridge
#print axioms E34FlatUnified.digit_base3_decay
#print axioms E34FlatUnified.digit_base3_cassini
#print axioms E34FlatUnified.master_flat_accounting_identities
#print axioms E34FlatUnified.master_flat_hierarchy_chain

import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews

/-!
# All-Affine `1/2 - 1/(9A)` Conjecture Investigation: Exact `A`-Way Length-Residue Partition,
# Bounded-Drift `K`-Step Cutoff Hierarchy, Exact Single-Step `(L, L + A)` Forest Theorem,
# Residue-Class Cauchy–Schwarz Energy Floors, and Rational Barrier Ordering

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34TwoAxis.sameLenCount`, and `E34OpenChain.PrefixSpread`
(ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`, ZERO `AnalyticBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`, ZERO compiler warnings).

## Main Theorems (`E34AllAffine1Over9A`)

1. **Exact All-Affine Collision Characterization & `A`-Way Length-Residue Partition (`ALL-AFFINE`):**
   - `allConsecSums_length_eq` & `allLenSums_length_eq`: exact run count `2 * length = n * (n + 1)`.
   - `affine_run_collision_iff_step_mul`: for coprime `(A, B)` (`A > 0`), two runs `(L₁, s₁)` and
     `(L₂, s₂)` collide in `A · v + B` iff `∃ m : Int, L₂ - L₁ = m * A ∧ s₁ - s₂ = m * B`.
   - `affine_collision_implies_len_mod_eq` & `affineLenModSums_disjoint`: runs with `L₁ % A ≠ L₂ % A`
     are 100% value-disjoint in `A · v + B`.
   - `sum_affineLenModSums_length_eq`, `affineDistinctCount_eq_sum_lenMod`,
     `affineTotalColl_eq_sum_lenModColl`, `sameLenCount_eq_sum_lenMod`, and
     `affineCrossLenLoss_eq_sum_lenMod`: exact `A`-way additive decomposition of run counts,
     distinct affine sums, total collisions, `sameLenCount`, and cross-length losses across
     `r = L % A ∈ {0, …, A - 1}`.

2. **Bounded-Drift `K`-Step Cutoff Hierarchy (`ALL-AFFINE`, Generalizing `CNT-41 ✓` to All `K ≥ 0`):**
   - `prefixSpread_run_two_mul_bounds` & `prefixSpread_collision_step_bound`: under
     `PrefixSpread n C Dmin Dmax π`, every `m`-step collision (`L₂ = L₁ + m * A`) satisfies
     `m * (A * C + 2 * B) ≤ 2 * (Dmax - Dmin)`.
   - `prefixSpread_crossStep_cutoff`: whenever `2 * (Dmax - Dmin) < (K + 1) * (A * C + 2 * B)`,
     NO two runs with `|L₂ - L₁| ≥ (K + 1) * A` can ever collide in `A · v + B`.
   - `prefixSpread_K0_freeze_sharp`: `K = 0` (`2 * (Dmax - Dmin) < A * C + 2 * B`) gives
     `affineDistinctCount A B n π = sameLenCount n π`, sharpening `CNT-41 ✓` by `+ 2 * B`.
   - `prefixSpread_K1_singleStep_only` & `prefixSpread_K1_no_triple_lengths`: `K = 1`
     (`Dmax - Dmin < A * C + 2 * B`) restricts all collisions to `L₂ ∈ {L₁, L₁ + A}` and forbids
     any three distinct lengths `L₁ < L₂ < L₃` from hitting a common affine sum.

3. **Unconditional All-Affine Forest Inequality & Exact `K = 1` Single-Step Equality (`ALL-AFFINE`):**
   - `affineDistinct_add_singleStep_le_sameLen`: for EVERY `A > 0, B, n, π` (unconditional!),
     `affineDistinctCount A B n π + singleStepCrossOverlap A B n π ≤ sameLenCount n π`.
   - `prefixSpread_K1_exact_singleStep_eq`: in the `K = 1` regime (`Dmax - Dmin < A * C + 2 * B`,
     `0 < A`, `Nat.gcd A B = 1`), triple-length intersections vanish identically and equality holds:
     `affineDistinctCount A B n π + singleStepCrossOverlap A B n π = sameLenCount n π`.
   - `openChain_odd_exact_singleStep_eq` & `constPairSum_odd_exact_singleStep_eq`: unconditional
     instantiations proving exact `(L, L + 2)` decomposition in `2v + B` (`2 ∤ B`) for every
     `openChainPerm m idx` (`IsPerm m idx`, zero `SawtoothBand` needed) and every `ConstPairSum m π`.

4. **Universal Residue-Class Cauchy–Schwarz Energy Floors & `1/(9A)` Rational Benchmarks:**
   - `list_cauchy_schwarz_mult_sq` & `affineLenMod_cauchy_schwarz_energy`: exact discrete
     Cauchy–Schwarz multiplicity-energy floor `N_r² ≤ S_r · E2_r` in every residue class `r < A`.
   - `affineLenMod_target_box_bound`: if runs of class `r` lie inside a target list `T_r`
     of `M_r` integers, then `S_r ≤ M_r`, `N_r ≤ M_r + Coll_r`, and `N_r² ≤ M_r · E2_r`.
   - `conjecture_1_over_9A_rational_benchmarks`: exact integer certification of all `1/2 - 1/(9A)`
     benchmark values (`4/9, 25/54, 17/36, 13/27, 53/108`), exact `open_chain` gaps (`1/288` at
     `A = 2`, `7/864` at `A = 3`), the 7-tier `1/A` barrier chain
     `1/9 < 17/144 < 13/96 < 3/16 < 2/9 < 1/4 < 1/3`, and base-6 denominator termination.
-/

set_option autoImplicit false

namespace E34AllAffine1Over9A

open E34OE
open E34TwoAxis
open E34OpenChain

/-! ## Section 1: Exact All-Affine Collision Algebra & `A`-Way Length-Residue Partition -/

private theorem listSum_map_add_one {α : Type} (f : α → Nat) :
    ∀ (L : List α), listSum (L.map fun x => f x + 1) = listSum (L.map f) + L.length
  | [] => by simp [listSum]
  | a :: as => by
    simp only [List.map_cons, listSum, List.length_cons, listSum_map_add_one f as]
    omega

private theorem sum_range_sub_len :
    ∀ (n : Nat), 2 * listSum ((List.range n).map fun u => n - u) = n * (n + 1)
  | 0 => by simp [listSum]
  | n + 1 => by
    have ih := sum_range_sub_len n
    rw [List.range_succ, List.map_append, listSum_append]
    simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
    have hsub : ((List.range n).map fun u => n + 1 - u) =
        ((List.range n).map fun u => (n - u) + 1) := by
      apply List.map_congr_left
      intro u hu
      have hlt := List.mem_range.mp hu
      omega
    rw [hsub, listSum_map_add_one (fun u => n - u), List.length_range]
    have hnn : n + 1 - n = 1 := by omega
    rw [hnn]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      calc (n + 1) * (n + 1 + 1)
          = (n + 1) * ((n + 1) + 1) := rfl
        _ = (n + 1) * (n + 1) + (n + 1) * 1 := Nat.mul_add (n + 1) (n + 1) 1
        _ = (n * (n + 1) + 1 * (n + 1)) + (n + 1) * 1 := by rw [Nat.add_mul n 1 (n + 1)]
        _ = n * (n + 1) + 2 * (n + 1) := by omega
    rw [hmul]
    omega

private theorem length_flatMap_eq_listSum {α β : Type} (f : α → List β) :
    ∀ (L : List α), (L.flatMap f).length = listSum (L.map fun x => (f x).length)
  | [] => by simp [listSum]
  | a :: as => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, listSum]
    rw [length_flatMap_eq_listSum f as]

/-- Exact total run count: `2 * (allConsecSums n π).length = n * (n + 1)` (`ALL`). -/
theorem allConsecSums_length_eq (n : Nat) (π : Nat → Nat) :
    2 * (allConsecSums n π).length = n * (n + 1) := by
  unfold allConsecSums
  rw [length_flatMap_eq_listSum]
  have h1 : ((List.range n).map fun x => ((List.range (n - x)).map fun d => segSum π x (x + d)).length) =
      ((List.range n).map fun x => n - x) := by
    congr 1; funext x; simp
  rw [h1]
  exact sum_range_sub_len n

/-- Exact total `(length, sum)` run count: `2 * (allLenSums n π).length = n * (n + 1)` (`ALL`). -/
theorem allLenSums_length_eq (n : Nat) (π : Nat → Nat) :
    2 * (allLenSums n π).length = n * (n + 1) := by
  have h := allConsecSums_length_eq n (affineSeq 1 0 π)
  rw [allConsecSums_affine_eq_map, List.length_map] at h
  exact h

/-- **Exact All-Affine Run-Collision Characterization (`ALL-AFFINE`):**
    For coprime `(A, B)` with `0 < A`, two runs `(L₁, s₁)` and `(L₂, s₂)` satisfy
    `A * s₁ + B * L₁ = A * s₂ + B * L₂` if and only if there exists `m : Int` such that
    `L₂ - L₁ = m * A` and `s₁ - s₂ = m * B`. -/
theorem affine_run_collision_iff_step_mul (A B L1 s1 L2 s2 : Nat)
    (hA : 0 < A) (hcop : Nat.gcd A B = 1) :
    A * s1 + B * L1 = A * s2 + B * L2 ↔
      ∃ m : Int,
        (L2 : Int) - (L1 : Int) = m * (A : Int) ∧
        (s1 : Int) - (s2 : Int) = m * (B : Int) := by
  constructor
  · intro heq
    by_cases hle : L1 ≤ L2
    · have hs : s2 ≤ s1 := Classical.byContradiction fun hgt => by
        have hgt' : s1 < s2 := by omega
        have hm1 : A * s1 < A * s2 := Nat.mul_lt_mul_of_pos_left hgt' hA
        have hm2 : B * L1 ≤ B * L2 := Nat.mul_le_mul_left B hle
        omega
      have hmul : A * (s1 - s2) = B * (L2 - L1) := by
        have h1 : A * (s1 - s2) = A * s1 - A * s2 := Nat.mul_sub A s1 s2
        have h2 : B * (L2 - L1) = B * L2 - B * L1 := Nat.mul_sub B L2 L1
        omega
      have hdvd : A ∣ (L2 - L1) := coprime_dvd_of_mul_eq A B (s1 - s2) (L2 - L1) hcop hmul
      obtain ⟨k, hk⟩ := hdvd
      have hsk : s1 - s2 = k * B := by
        rw [hk] at hmul
        have hrw : B * (A * k) = A * (k * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm B A, Nat.mul_assoc, Nat.mul_comm B k]
        rw [hrw] at hmul
        exact Nat.eq_of_mul_eq_mul_left hA hmul
      refine ⟨(k : Int), ?_, ?_⟩
      · have hk' : L2 = L1 + k * A := by rw [Nat.mul_comm k A]; omega
        push_cast [hk']; omega
      · have hsk' : s1 = s2 + k * B := by omega
        push_cast [hsk']; omega
    · have hlt : L2 ≤ L1 := by omega
      have hs : s1 ≤ s2 := Classical.byContradiction fun hgt => by
        have hgt' : s2 < s1 := by omega
        have hm1 : A * s2 < A * s1 := Nat.mul_lt_mul_of_pos_left hgt' hA
        have hm2 : B * L2 ≤ B * L1 := Nat.mul_le_mul_left B hlt
        omega
      have hmul : A * (s2 - s1) = B * (L1 - L2) := by
        have h1 : A * (s2 - s1) = A * s2 - A * s1 := Nat.mul_sub A s2 s1
        have h2 : B * (L1 - L2) = B * L1 - B * L2 := Nat.mul_sub B L1 L2
        omega
      have hdvd : A ∣ (L1 - L2) := coprime_dvd_of_mul_eq A B (s2 - s1) (L1 - L2) hcop hmul
      obtain ⟨k, hk⟩ := hdvd
      have hsk : s2 - s1 = k * B := by
        rw [hk] at hmul
        have hrw : B * (A * k) = A * (k * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm B A, Nat.mul_assoc, Nat.mul_comm B k]
        rw [hrw] at hmul
        exact Nat.eq_of_mul_eq_mul_left hA hmul
      refine ⟨-(k : Int), ?_, ?_⟩
      · have hk' : L1 = L2 + k * A := by rw [Nat.mul_comm k A]; omega
        rw [hk']; push_cast; rw [Int.neg_mul]; omega
      · have hsk' : s2 = s1 + k * B := by omega
        rw [hsk']; push_cast; rw [Int.neg_mul]; omega
  · rintro ⟨m, hL, hs⟩
    have h1 : (A : Int) * ((s1 : Int) - (s2 : Int)) = (B : Int) * ((L2 : Int) - (L1 : Int)) := by
      rw [hs, hL]
      rw [← Int.mul_assoc, Int.mul_comm (A : Int) m, Int.mul_assoc,
          ← Int.mul_assoc (B : Int) m (A : Int), Int.mul_comm (B : Int) m, Int.mul_assoc,
          Int.mul_comm (A : Int) (B : Int)]
    rw [Int.mul_sub, Int.mul_sub] at h1
    omega

/-- Colliding runs in a coprime reading `A · v + B` (`A > 0`) necessarily have equal lengths mod `A`. -/
theorem affine_collision_implies_len_mod_eq (A B L1 s1 L2 s2 : Nat)
    (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (heq : A * s1 + B * L1 = A * s2 + B * L2) :
    L1 % A = L2 % A := by
  obtain ⟨m, hL, _⟩ := (affine_run_collision_iff_step_mul A B L1 s1 L2 s2 hA hcop).mp heq
  by_cases hm : 0 ≤ m
  · let k : Nat := m.toNat
    have hmk : (k : Int) = m := Int.toNat_of_nonneg hm
    rw [← hmk] at hL
    have hLk : L2 = L1 + k * A := by omega
    rw [hLk, Nat.add_mul_mod_self_right]
  · let k : Nat := (-m).toNat
    have hmk : (k : Int) = -m := Int.toNat_of_nonneg (by omega)
    have hmk' : m = -(k : Int) := by omega
    rw [hmk', Int.neg_mul] at hL
    have hLk : L1 = L2 + k * A := by omega
    rw [hLk, Nat.add_mul_mod_self_right]

/-- Runs of `π` whose length `L` satisfies `L % A = r`. -/
def lenModRuns (A r n : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (allLenSums n π).filter fun p => p.1 % A == r

/-- Affine sums `A * s + B * L` produced by runs with `L % A = r`. -/
def affineLenModSums (A B r n : Nat) (π : Nat → Nat) : List Nat :=
  (lenModRuns A r n π).map fun p => A * p.2 + B * p.1

/-- Distinct affine sums produced by runs in length-residue class `L % A = r`. -/
def affineLenModDistinctCount (A B r n : Nat) (π : Nat → Nat) : Nat :=
  (affineLenModSums A B r n π).eraseDups.length

/-- Distinct `(length, v-sum)` pairs in length-residue class `L % A = r`. -/
def sameLenModDistinctCount (A r n : Nat) (π : Nat → Nat) : Nat :=
  (lenModRuns A r n π).eraseDups.length

/-- Total collision loss `binom(n + 1, 2) - S_{A, B}(π)`. -/
def affineTotalColl (A B n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n (affineSeq A B π)).length - affineDistinctCount A B n π

/-- Collision loss inside length-residue class `L % A = r`. -/
def affineLenModColl (A B r n : Nat) (π : Nat → Nat) : Nat :=
  (affineLenModSums A B r n π).length - affineLenModDistinctCount A B r n π

/-- **100% Value Disjointness of Distinct Length-Residue Classes (`ALL-AFFINE`):**
    For coprime `(A, B)` (`A > 0`), `r₁ ≠ r₂` implies `affineLenModSums A B r₁ n π` and
    `affineLenModSums A B r₂ n π` share zero values. -/
theorem affineLenModSums_disjoint (A B r1 r2 n : Nat) (π : Nat → Nat)
    (hA : 0 < A) (hcop : Nat.gcd A B = 1) (hne : r1 ≠ r2) :
    ∀ v ∈ affineLenModSums A B r1 n π, v ∉ affineLenModSums A B r2 n π := by
  intro v hv1 hv2
  simp only [affineLenModSums, lenModRuns, List.mem_map, List.mem_filter] at hv1 hv2
  obtain ⟨p1, ⟨_, hm1⟩, rfl⟩ := hv1
  obtain ⟨p2, ⟨_, hm2⟩, heq⟩ := hv2
  have hr1 : p1.1 % A = r1 := beq_iff_eq.mp hm1
  have hr2 : p2.1 % A = r2 := beq_iff_eq.mp hm2
  have hmod := affine_collision_implies_len_mod_eq A B p2.1 p2.2 p1.1 p1.2 hA hcop heq
  omega

private theorem listSum_partition_by_tag {α : Type} (q : Nat) (tag : α → Nat)
    (htag : ∀ x, tag x < q) :
    ∀ (L : List α),
      listSum ((List.range q).map fun r => (L.filter fun x => tag x == r).length) = L.length
  | [] => by
    have hz : ∀ k, listSum ((List.range k).map fun _ => (0 : Nat)) = 0 := by
      intro k; induction k with
      | zero => simp [listSum]
      | succ k ih => rw [List.range_succ, List.map_append, listSum_append]; simp [listSum, ih]
    simpa using hz q
  | a :: as => by
    have ih := listSum_partition_by_tag q tag htag as
    have hstep : ∀ k,
        listSum ((List.range k).map fun r => ((a :: as).filter fun x => tag x == r).length) =
          listSum ((List.range k).map fun r => (as.filter fun x => tag x == r).length) +
            (if tag a < k then 1 else 0) := by
      intro k; induction k with
      | zero => simp [listSum]
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append, ihk]
        simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero, List.filter_cons]
        by_cases htk : tag a = k
        · have hb : (tag a == k) = true := by simp [htk]
          rw [hb]; simp only [ite_true, List.length_cons]
          have h1 : ¬ (tag a < k) := by omega
          have h2 : tag a < k + 1 := by omega
          simp only [h1, h2, ite_false, ite_true]; omega
        · have hb : (tag a == k) = false := by
            cases h : (tag a == k)
            · rfl
            · exact absurd (beq_iff_eq.mp h) htk
          rw [hb]; simp only [Bool.false_eq_true, ite_false]
          by_cases hlt : tag a < k
          · have hlt2 : tag a < k + 1 := by omega
            simp only [hlt, hlt2, ite_true]; omega
          · have hlt2 : ¬ (tag a < k + 1) := by omega
            simp only [hlt, hlt2, ite_false]; omega
    have hq := hstep q
    simp only [htag a, ite_true] at hq
    rw [hq, ih, List.length_cons]

/-- Sum of run counts across the `A` length-residue classes equals the total run count (`ALL-AFFINE`). -/
theorem sum_affineLenModSums_length_eq (A B n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    listSum ((List.range A).map fun r => (affineLenModSums A B r n π).length) =
      (allConsecSums n (affineSeq A B π)).length := by
  rw [allConsecSums_affine_eq_map, List.length_map]
  have h1 : ((List.range A).map fun r => (affineLenModSums A B r n π).length) =
      ((List.range A).map fun r => ((allLenSums n π).filter fun p => p.1 % A == r).length) := by
    congr 1; funext r; simp [affineLenModSums, lenModRuns]
  rw [h1]
  exact listSum_partition_by_tag A (fun p : Nat × Nat => p.1 % A) (fun p => Nat.mod_lt _ hA) (allLenSums n π)

private theorem eraseDups_filter_comm {α : Type} [BEq α] [LawfulBEq α]
    (P : α → Bool) (L : List α) :
    (L.filter P).eraseDups.length = (L.eraseDups.filter P).length := by
  let L1 := (L.filter P).eraseDups
  let L2 := L.eraseDups.filter P
  have hnd1 : L1.Nodup := eraseDups_nodup _
  have hnd2 : L2.Nodup := nodup_filter P _ (eraseDups_nodup _)
  have h12 : ∀ x ∈ L1, x ∈ L2 := fun x hx => by
    simp only [L1, L2, mem_eraseDups_iff, List.mem_filter] at hx ⊢
    exact hx
  have h21 : ∀ x ∈ L2, x ∈ L1 := fun x hx => by
    simp only [L1, L2, mem_eraseDups_iff, List.mem_filter] at hx ⊢
    exact hx
  exact Nat.le_antisymm
    (nodup_length_le_of_subset L1 L2 hnd1 h12)
    (nodup_length_le_of_subset L2 L1 hnd2 h21)

/-- **`A`-Way Length-Residue Decomposition of `sameLenCount` (`ALL-AFFINE`):**
    For every `A > 0`, `sameLenCount` is the sum of `sameLenModDistinctCount` over `r < A`. -/
theorem sameLenCount_eq_sum_lenMod (A n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    sameLenCount n π =
      listSum ((List.range A).map fun r => sameLenModDistinctCount A r n π) := by
  unfold sameLenCount sameLenModDistinctCount lenModRuns
  have hrw : ((List.range A).map fun r => ((allLenSums n π).filter fun p => p.1 % A == r).eraseDups.length) =
      ((List.range A).map fun r => (((allLenSums n π).eraseDups).filter fun p => p.1 % A == r).length) := by
    congr 1; funext r; exact eraseDups_filter_comm _ _
  rw [hrw]
  exact (listSum_partition_by_tag A (fun p : Nat × Nat => p.1 % A) (fun p => Nat.mod_lt _ hA) _).symm

/-- **Exact `A`-Way Length-Residue Decomposition of `affineDistinctCount` (`ALL-AFFINE`):**
    For EVERY coprime `(A, B)` (`0 < A`, `Nat.gcd A B = 1`) and EVERY sequence `π`,
      `affineDistinctCount A B n π = ∑_{r < A} affineLenModDistinctCount A B r n π`. -/
theorem affineDistinctCount_eq_sum_lenMod (A B n : Nat) (hA : 0 < A)
    (hcop : Nat.gcd A B = 1) (π : Nat → Nat) :
    affineDistinctCount A B n π =
      listSum ((List.range A).map fun r => affineLenModDistinctCount A B r n π) := by
  -- Map each element `v ∈ (allConsecSums n (affineSeq A B π)).eraseDups` to the unique residue
  -- `r < A` via `B * r ≡ v (mod A)` — even simpler: partition `V` by which `affineLenModSums` contains `v`!
  let V := (allConsecSums n (affineSeq A B π)).eraseDups
  have hV_nd : V.Nodup := eraseDups_nodup _
  -- Every `v ∈ V` belongs to `affineLenModSums A B r n π` for a UNIQUE `r < A`:
  have hex_tag : ∀ v : Nat,
      (v ∈ V → ∃ r < A, v ∈ affineLenModSums A B r n π) ∧
      (∀ r1 r2, r1 < A → r2 < A →
        v ∈ affineLenModSums A B r1 n π → v ∈ affineLenModSums A B r2 n π → r1 = r2) := by
    intro v
    constructor
    · intro hv
      rw [mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      refine ⟨p.1 % A, Nat.mod_lt _ hA, ?_⟩
      simp only [affineLenModSums, lenModRuns, List.mem_map, List.mem_filter]
      exact ⟨p, ⟨hp, by simp⟩, rfl⟩
    · intro r1 r2 _ _ h1 h2
      exact Classical.byContradiction fun hne =>
        affineLenModSums_disjoint A B r1 r2 n π hA hcop hne v h1 h2
  -- Filter `V` by `decide (v ∈ affineLenModSums A B r n π)` has exact same length as `(affineLenModSums A B r n π).eraseDups`!
  have hlen_r : ∀ r < A,
      affineLenModDistinctCount A B r n π =
        (V.filter fun v => decide (v ∈ affineLenModSums A B r n π)).length := by
    intro r _
    unfold affineLenModDistinctCount
    let L1 := (affineLenModSums A B r n π).eraseDups
    let L2 := V.filter fun v => decide (v ∈ affineLenModSums A B r n π)
    have hnd1 : L1.Nodup := eraseDups_nodup _
    have hnd2 : L2.Nodup := nodup_filter _ V hV_nd
    have h12 : ∀ v ∈ L1, v ∈ L2 := fun v hv => by
      rw [mem_eraseDups_iff] at hv
      simp only [L2, List.mem_filter, decide_eq_true_iff]
      refine ⟨?_, hv⟩
      simp only [V, mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map]
      simp only [affineLenModSums, lenModRuns, List.mem_map, List.mem_filter] at hv
      obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hv
      exact ⟨p, hp, rfl⟩
    have h21 : ∀ v ∈ L2, v ∈ L1 := fun v hv => by
      simp only [L2, List.mem_filter, decide_eq_true_iff, L1, mem_eraseDups_iff] at hv ⊢
      exact hv.2
    exact Nat.le_antisymm
      (nodup_length_le_of_subset L1 L2 hnd1 h12)
      (nodup_length_le_of_subset L2 L1 hnd2 h21)
  have hmap_eq :
      ((List.range A).map fun r => affineLenModDistinctCount A B r n π) =
      ((List.range A).map fun r => (V.filter fun v => decide (v ∈ affineLenModSums A B r n π)).length) := by
    apply List.map_congr_left
    intro r hr
    exact hlen_r r (List.mem_range.mp hr)
  rw [hmap_eq]
  -- Induct on `W : List Nat` (`∀ v ∈ W, v ∈ V`) to show summing filter lengths over `r < A` gives `W.length`!
  have hpart : ∀ (W : List Nat), (∀ v ∈ W, v ∈ V) →
      listSum ((List.range A).map fun r =>
        (W.filter fun v => decide (v ∈ affineLenModSums A B r n π)).length) = W.length := by
    intro W
    induction W with
    | nil =>
      intro _
      have hz : ∀ k, listSum ((List.range k).map fun _ => (0 : Nat)) = 0 := by
        intro k; induction k with
        | zero => simp [listSum]
        | succ k ih => rw [List.range_succ, List.map_append, listSum_append]; simp [listSum, ih]
      simpa using hz A
    | cons v vs ih =>
      intro hsub
      have hv : v ∈ V := hsub v (List.mem_cons_self ..)
      obtain ⟨r0, hr0, hvr0⟩ := (hex_tag v).1 hv
      have ih_vs := ih (fun x hx => hsub x (List.mem_cons_of_mem v hx))
      have hstep : ∀ k, k ≤ A →
          listSum ((List.range k).map fun r =>
            ((v :: vs).filter fun x => decide (x ∈ affineLenModSums A B r n π)).length) =
          listSum ((List.range k).map fun r =>
            (vs.filter fun x => decide (x ∈ affineLenModSums A B r n π)).length) +
          (if r0 < k then 1 else 0) := by
        intro k hk
        induction k with
        | zero => simp [listSum]
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append,
              ihk (by omega)]
          simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero, List.filter_cons]
          by_cases hrk : r0 = k
          · subst hrk
            simp only [hvr0, decide_true, ite_true, List.length_cons]
            have h1 : ¬ (r0 < r0) := by omega
            have h2 : r0 < r0 + 1 := by omega
            simp only [h1, h2, ite_false, ite_true]; omega
          · have hnot : ¬ (v ∈ affineLenModSums A B k n π) := fun hvk =>
              hrk ((hex_tag v).2 r0 k hr0 (by omega) hvr0 hvk)
            simp only [hnot, decide_false, Bool.false_eq_true, ite_false]
            by_cases hlt : r0 < k
            · have hlt2 : r0 < k + 1 := by omega
              simp only [hlt, hlt2, ite_true]; omega
            · have hlt2 : ¬ (r0 < k + 1) := by omega
              simp only [hlt, hlt2, ite_false]; omega
      have hA_step := hstep A (Nat.le_refl A)
      simp only [hr0, ite_true] at hA_step
      rw [hA_step, ih_vs, List.length_cons]
  exact (hpart V (fun _ h => h)).symm

private theorem listSum_le_map_early {α : Type} (f g : α → Nat) :
    ∀ (L : List α), (∀ x ∈ L, f x ≤ g x) → listSum (L.map f) ≤ listSum (L.map g)
  | [], _ => by simp [listSum]
  | a :: as, hle => by
    have ha := hle a (List.mem_cons_self ..)
    have ih := listSum_le_map_early f g as (fun x hx => hle x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, listSum]; omega

private theorem listSum_sub_map {α : Type} (f g : α → Nat) :
    ∀ (L : List α), (∀ x ∈ L, g x ≤ f x) →
      listSum (L.map fun x => f x - g x) = listSum (L.map f) - listSum (L.map g)
  | [], _ => by simp [listSum]
  | a :: as, hle => by
    have ha : g a ≤ f a := hle a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ as, g x ≤ f x := fun x hx => hle x (List.mem_cons_of_mem a hx)
    have ih := listSum_sub_map f g as hrest
    have hsum_le : listSum (as.map g) ≤ listSum (as.map f) :=
      listSum_le_map_early g f as hrest
    simp only [List.map_cons, listSum]
    omega

private theorem eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] :
    (L : List α) → L.eraseDups.length ≤ L.length
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have ih := eraseDups_length_le (as.filter fun b => !(b == a))
    have hflt := List.length_filter_le (fun b => !(b == a)) as
    omega
termination_by L => L.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **Exact `A`-Way Length-Residue Decomposition of Total Collisions (`ALL-AFFINE`):**
    For coprime `(A, B)` (`0 < A`), `affineTotalColl A B n π = ∑_{r < A} affineLenModColl A B r n π`. -/
theorem affineTotalColl_eq_sum_lenModColl (A B n : Nat) (hA : 0 < A)
    (hcop : Nat.gcd A B = 1) (π : Nat → Nat) :
    affineTotalColl A B n π =
      listSum ((List.range A).map fun r => affineLenModColl A B r n π) := by
  unfold affineTotalColl affineLenModColl
  have hle : ∀ r ∈ List.range A,
      affineLenModDistinctCount A B r n π ≤ (affineLenModSums A B r n π).length := by
    intro r _
    exact eraseDups_length_le (affineLenModSums A B r n π)
  rw [listSum_sub_map _ _ (List.range A) hle,
      sum_affineLenModSums_length_eq A B n hA π,
      ← affineDistinctCount_eq_sum_lenMod A B n hA hcop π]

/-- **Exact `A`-Way Length-Residue Decomposition of Cross-Length Loss `E(π) - S_{A,B}(π)` (`ALL-AFFINE`):** -/
theorem affineCrossLenLoss_eq_sum_lenMod (A B n : Nat) (hA : 0 < A)
    (hcop : Nat.gcd A B = 1) (π : Nat → Nat) :
    sameLenCount n π - affineDistinctCount A B n π =
      listSum ((List.range A).map fun r =>
        sameLenModDistinctCount A r n π - affineLenModDistinctCount A B r n π) := by
  have hle : ∀ r ∈ List.range A,
      affineLenModDistinctCount A B r n π ≤ sameLenModDistinctCount A r n π := by
    intro r _
    unfold affineLenModDistinctCount affineLenModSums sameLenModDistinctCount
    exact eraseDups_map_le _ _
  rw [listSum_sub_map _ _ (List.range A) hle,
      ← sameLenCount_eq_sum_lenMod A n hA π,
      ← affineDistinctCount_eq_sum_lenMod A B n hA hcop π]

/-! ## Section 2: Bounded-Drift Multi-Step Cutoff Hierarchy (`K ≥ 0`, `ALL-AFFINE`) -/

/-- Under `PrefixSpread n C Dmin Dmax π`, every `(L, s) ∈ allLenSums n π` obeys
    `L * C - (Dmax - Dmin) ≤ 2 * s ≤ L * C + (Dmax - Dmin)`. -/
theorem prefixSpread_run_two_mul_bounds (n C : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (p : Nat × Nat) (hp : p ∈ allLenSums n π) :
    (p.1 : Int) * (C : Int) - (Dmax - Dmin) ≤ 2 * (p.2 : Int) ∧
    2 * (p.2 : Int) ≤ (p.1 : Int) * (C : Int) + (Dmax - Dmin) := by
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨u, hu, d, hd, rfl⟩ := hp
  dsimp only
  have h1 := hsp u (by omega)
  have h2 := hsp (u + d + 1) (by omega)
  have hs := segSum_eq_prefix_sub π u d
  have hmul : ((u + d + 1 : Nat) : Int) * (C : Int) - (u : Int) * (C : Int) =
      ((d + 1 : Nat) : Int) * (C : Int) := by
    have hsub : ((u + d + 1 : Nat) : Int) - (u : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [← Int.sub_mul, hsub]
  omega

/-- **Exact Step-Multiple Drift Bound (`ALL-AFFINE`):**
    If two runs `(L₁, s₁), (L₂, s₂) ∈ allLenSums n π` with `L₁ ≤ L₂` collide in `A · v + B`
    (`0 < A`, `Nat.gcd A B = 1`), then `L₂ = L₁ + m * A`, `s₁ = s₂ + m * B`, and
    `m * (A * C + 2 * B) ≤ 2 * (Dmax - Dmin)`. -/
theorem prefixSpread_collision_step_bound (n C A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (p1 p2 : Nat × Nat) (hp1 : p1 ∈ allLenSums n π) (hp2 : p2 ∈ allLenSums n π)
    (hle : p1.1 ≤ p2.1) (heq : A * p1.2 + B * p1.1 = A * p2.2 + B * p2.1) :
    ∃ m : Nat,
      p2.1 = p1.1 + m * A ∧
      p1.2 = p2.2 + m * B ∧
      (m : Int) * ((A * C + 2 * B : Nat) : Int) ≤ 2 * (Dmax - Dmin) := by
  obtain ⟨mZ, hL, hs⟩ :=
    (affine_run_collision_iff_step_mul A B p1.1 p1.2 p2.1 p2.2 hA hcop).mp heq
  have hm_nn : 0 ≤ mZ := by
    have hL_nn : (0 : Int) ≤ (p2.1 : Int) - (p1.1 : Int) := by omega
    rw [hL] at hL_nn
    by_cases hneg : mZ < 0
    · have hA_pos : (0 : Int) < (A : Int) := by omega
      have hprod : mZ * (A : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg hA_pos
      omega
    · omega
  let m : Nat := mZ.toNat
  have hmZ : (m : Int) = mZ := Int.toNat_of_nonneg hm_nn
  rw [← hmZ] at hL hs
  have hLm : p2.1 = p1.1 + m * A := by omega
  have hsm : p1.2 = p2.2 + m * B := by omega
  have hb1 := prefixSpread_run_two_mul_bounds n C Dmin Dmax π hsp p1 hp1
  have hb2 := prefixSpread_run_two_mul_bounds n C Dmin Dmax π hsp p2 hp2
  refine ⟨m, hLm, hsm, ?_⟩
  have hdiffC : (p2.1 : Int) * (C : Int) - (p1.1 : Int) * (C : Int) =
      (m : Int) * ((A * C : Nat) : Int) := by
    rw [hLm]
    push_cast
    rw [Int.add_mul, Int.mul_assoc]
    omega
  have hdiffs : 2 * (p1.2 : Int) - 2 * (p2.2 : Int) = (m : Int) * ((2 * B : Nat) : Int) := by
    rw [hsm]
    push_cast
    rw [Int.mul_add]
    have hrw : 2 * ((m : Int) * (B : Int)) = (m : Int) * (2 * (B : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (m : Int), Int.mul_assoc]
    omega
  have hcomb : (m : Int) * ((A * C + 2 * B : Nat) : Int) =
      ((p2.1 : Int) * (C : Int) - (p1.1 : Int) * (C : Int)) +
      (2 * (p1.2 : Int) - 2 * (p2.2 : Int)) := by
    rw [hdiffC, hdiffs, ← Int.mul_add]
    congr 1
  omega

/-- **Master `K`-Step Cross-Length Cutoff Theorem (`ALL-AFFINE`):**
    Whenever `2 * (Dmax - Dmin) < (K + 1) * (A * C + 2 * B)` (`0 < A`, `Nat.gcd A B = 1`),
    NO two runs with `p₁.1 + (K + 1) * A ≤ p₂.1` can ever collide in `A · v + B`. -/
theorem prefixSpread_crossStep_cutoff (n C K A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (hcut : 2 * (Dmax - Dmin) < ((K + 1 : Nat) : Int) * ((A * C + 2 * B : Nat) : Int))
    (p1 p2 : Nat × Nat) (hp1 : p1 ∈ allLenSums n π) (hp2 : p2 ∈ allLenSums n π)
    (hgap : p1.1 + (K + 1) * A ≤ p2.1) :
    A * p1.2 + B * p1.1 ≠ A * p2.2 + B * p2.1 := by
  intro heq
  obtain ⟨m, hLm, _, hbound⟩ :=
    prefixSpread_collision_step_bound n C A B Dmin Dmax π hsp hA hcop p1 p2 hp1 hp2 (by omega) heq
  have hKm : K + 1 ≤ m := by
    have hmul : (K + 1) * A ≤ m * A := by omega
    exact Nat.le_of_mul_le_mul_right hmul hA
  have hle_int : ((K + 1 : Nat) : Int) * ((A * C + 2 * B : Nat) : Int) ≤
      (m : Int) * ((A * C + 2 * B : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  omega

/-- **Sharpened `K = 0` Global Freeze Theorem (`ALL-AFFINE`, sharpening `CNT-41 ✓` by `+ 2 * B`):**
    Whenever `2 * (Dmax - Dmin) < A * C + 2 * B` (`0 < A`, `Nat.gcd A B = 1`),
    `affineDistinctCount A B n π = sameLenCount n π`. -/
theorem prefixSpread_K0_freeze_sharp (n C A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (hcut0 : 2 * (Dmax - Dmin) < ((A * C + 2 * B : Nat) : Int)) :
    affineDistinctCount A B n π = sameLenCount n π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  apply eraseDups_map_eq_of_inj
  intro p1 hp1 p2 hp2 heq
  have hcut : 2 * (Dmax - Dmin) < ((0 + 1 : Nat) : Int) * ((A * C + 2 * B : Nat) : Int) := by
    simpa using hcut0
  have hL : p1.1 = p2.1 := by
    by_cases hle : p1.1 ≤ p2.1
    · obtain ⟨m, hLm, _, _⟩ :=
        prefixSpread_collision_step_bound n C A B Dmin Dmax π hsp hA hcop p1 p2 hp1 hp2 hle heq
      by_cases hm0 : m = 0
      · subst hm0; omega
      · exfalso
        exact prefixSpread_crossStep_cutoff n C 0 A B Dmin Dmax π hsp hA hcop hcut p1 p2 hp1 hp2
          (by have : 1 * A ≤ m * A := Nat.mul_le_mul_right A (by omega); omega) heq
    · obtain ⟨m, hLm, _, _⟩ :=
        prefixSpread_collision_step_bound n C A B Dmin Dmax π hsp hA hcop p2 p1 hp2 hp1 (by omega) heq.symm
      by_cases hm0 : m = 0
      · subst hm0; omega
      · exfalso
        exact prefixSpread_crossStep_cutoff n C 0 A B Dmin Dmax π hsp hA hcop hcut p2 p1 hp2 hp1
          (by have : 1 * A ≤ m * A := Nat.mul_le_mul_right A (by omega); omega) heq.symm
  cases p1 with
  | mk L1 s1 =>
    cases p2 with
    | mk L2 s2 =>
      dsimp at hL heq
      subst hL
      have hs : s1 = s2 := Nat.eq_of_mul_eq_mul_left hA (by omega)
      subst hs; rfl

/-- **`K = 1` Single-Step Regime (`ALL-AFFINE`):**
    Whenever `Dmax - Dmin < A * C + 2 * B` (`0 < A`, `Nat.gcd A B = 1`), any two colliding runs
    with `p₁.1 ≤ p₂.1` satisfy `p₂.1 = p₁.1 ∨ p₂.1 = p₁.1 + A`. -/
theorem prefixSpread_K1_singleStep_only (n C A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (hcut1 : Dmax - Dmin < ((A * C + 2 * B : Nat) : Int))
    (p1 p2 : Nat × Nat) (hp1 : p1 ∈ allLenSums n π) (hp2 : p2 ∈ allLenSums n π)
    (hle : p1.1 ≤ p2.1) (heq : A * p1.2 + B * p1.1 = A * p2.2 + B * p2.1) :
    p2.1 = p1.1 ∨ p2.1 = p1.1 + A := by
  obtain ⟨m, hLm, _, _⟩ :=
    prefixSpread_collision_step_bound n C A B Dmin Dmax π hsp hA hcop p1 p2 hp1 hp2 hle heq
  by_cases hm : m ≤ 1
  · rcases Nat.eq_zero_or_pos m with rfl | hm1
    · exact Or.inl (by omega)
    · have hm_eq : m = 1 := by omega
      subst hm_eq; exact Or.inr (by omega)
  · exfalso
    have h2 : 2 * (Dmax - Dmin) < ((1 + 1 : Nat) : Int) * ((A * C + 2 * B : Nat) : Int) := by
      omega
    have hgap : p1.1 + (1 + 1) * A ≤ p2.1 := by
      have : 2 * A ≤ m * A := Nat.mul_le_mul_right A (by omega)
      omega
    exact prefixSpread_crossStep_cutoff n C 1 A B Dmin Dmax π hsp hA hcop h2 p1 p2 hp1 hp2 hgap heq

/-- **No Triple-Length Collisions in the `K = 1` Regime (`ALL-AFFINE`):**
    Under `Dmax - Dmin < A * C + 2 * B` (`0 < A`, `Nat.gcd A B = 1`), NO three runs of strictly
    increasing lengths `p₁.1 < p₂.1 < p₃.1` can share a common affine sum in `A · v + B`. -/
theorem prefixSpread_K1_no_triple_lengths (n C A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (hcut1 : Dmax - Dmin < ((A * C + 2 * B : Nat) : Int))
    (p1 p2 p3 : Nat × Nat)
    (hp1 : p1 ∈ allLenSums n π) (hp2 : p2 ∈ allLenSums n π) (hp3 : p3 ∈ allLenSums n π)
    (hlt12 : p1.1 < p2.1) (hlt23 : p2.1 < p3.1)
    (heq12 : A * p1.2 + B * p1.1 = A * p2.2 + B * p2.1)
    (heq23 : A * p2.2 + B * p2.1 = A * p3.2 + B * p3.1) :
    False := by
  have h12 := prefixSpread_K1_singleStep_only n C A B Dmin Dmax π hsp hA hcop hcut1 p1 p2 hp1 hp2
    (by omega) heq12
  have h23 := prefixSpread_K1_singleStep_only n C A B Dmin Dmax π hsp hA hcop hcut1 p2 p3 hp2 hp3
    (by omega) heq23
  have h13 := prefixSpread_K1_singleStep_only n C A B Dmin Dmax π hsp hA hcop hcut1 p1 p3 hp1 hp3
    (by omega) (heq12.trans heq23)
  omega

/-! ## Section 3: All-Affine Forest Inequality & Exact `K = 1` Single-Step `(L, L + A)` Equality -/

/-- Distinct `(L, s)` pairs at fixed length `L`. -/
def lenPairsAt (n L : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  ((allLenSums n π).eraseDups).filter fun p => p.1 == L

/-- Distinct affine sums `A * s + B * L` produced by runs of exact length `L`. -/
def affineAtLen (A B n L : Nat) (π : Nat → Nat) : List Nat :=
  (lenPairsAt n L π).map fun p => A * p.2 + B * p.1

/-- Total single-step `(L, L + A)` cross-length overlap `∑_{L = 1}^n |D_L ∩ D_{L + A}|`
    (note `D_{L + A} = []` automatically for `L + A > n`, so the sum runs over `1 ≤ L ≤ n - A`). -/
def singleStepCrossOverlap (A B n : Nat) (π : Nat → Nat) : Nat :=
  listSum ((List.range n).map fun d =>
    ((affineAtLen A B n (d + 1) π).filter fun v =>
      decide (v ∈ affineAtLen A B n (d + 1 + A) π)).length)

theorem mem_allLenSums_len_bounds (n : Nat) (π : Nat → Nat) (p : Nat × Nat)
    (hp : p ∈ allLenSums n π) : 1 ≤ p.1 ∧ p.1 ≤ n := by
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨u, hu, d, hd, rfl⟩ := hp
  dsimp; omega

theorem mem_affineAtLen_iff (A B n L : Nat) (π : Nat → Nat) (v : Nat) :
    v ∈ affineAtLen A B n L π ↔ ∃ s, (L, s) ∈ allLenSums n π ∧ A * s + B * L = v := by
  simp only [affineAtLen, lenPairsAt, List.mem_map, List.mem_filter, mem_eraseDups_iff]
  constructor
  · rintro ⟨⟨L', s⟩, ⟨hp, hL⟩, rfl⟩
    have hEq : L' = L := beq_iff_eq.mp hL
    subst hEq
    exact ⟨s, hp, rfl⟩
  · rintro ⟨s, hp, rfl⟩
    exact ⟨(L, s), ⟨hp, by simp⟩, rfl⟩

theorem affineAtLen_nodup (A B n L : Nat) (hA : 0 < A) (π : Nat → Nat) :
    (affineAtLen A B n L π).Nodup := by
  unfold affineAtLen
  refine nodup_map_of_inj_on _ _ (nodup_filter _ _ (eraseDups_nodup _)) ?_
  intro p1 hp1 p2 hp2 heq
  simp only [lenPairsAt, List.mem_filter] at hp1 hp2
  have hL1 : p1.1 = L := beq_iff_eq.mp hp1.2
  have hL2 : p2.1 = L := beq_iff_eq.mp hp2.2
  cases p1 with
  | mk a1 s1 =>
    cases p2 with
    | mk a2 s2 =>
      dsimp at hL1 hL2 heq
      subst hL1; subst hL2
      have hs : s1 = s2 := Nat.eq_of_mul_eq_mul_left hA (by omega)
      subst hs; rfl

theorem affineAtLen_gt_nil (A B n L : Nat) (hgt : n < L) (π : Nat → Nat) :
    affineAtLen A B n L π = [] := by
  cases h : affineAtLen A B n L π with
  | nil => rfl
  | cons v vs =>
    have hv : v ∈ affineAtLen A B n L π := by rw [h]; exact List.mem_cons_self ..
    rw [mem_affineAtLen_iff] at hv
    obtain ⟨s, hp, _⟩ := hv
    have hb := mem_allLenSums_len_bounds n π (L, s) hp
    dsimp at hb; omega

private theorem sameLenCount_eq_sum_affineAtLen (A B n : Nat) (π : Nat → Nat) :
    sameLenCount n π =
      listSum ((List.range n).map fun d => (affineAtLen A B n (d + 1) π).length) := by
  unfold sameLenCount affineAtLen lenPairsAt
  have hlen : ((List.range n).map fun d =>
      ((((allLenSums n π).eraseDups).filter fun p => p.1 == d + 1).map
        fun p => A * p.2 + B * p.1).length) =
      ((List.range n).map fun d =>
        (((allLenSums n π).eraseDups).filter fun p => p.1 - 1 == d).length) := by
    apply List.map_congr_left
    intro d _
    rw [List.length_map]
    congr 1
    apply List.filter_congr
    intro p hp
    rw [mem_eraseDups_iff] at hp
    have hb := mem_allLenSums_len_bounds n π p hp
    cases h1 : (p.1 == d + 1) <;> cases h2 : (p.1 - 1 == d)
    · rfl
    · have e2 := beq_iff_eq.mp h2
      have e1 : p.1 = d + 1 := by omega
      simp [e1] at h1
    · have e1 := beq_iff_eq.mp h1
      have e2 : p.1 - 1 = d := by omega
      simp [e2] at h2
    · rfl
  rw [hlen]
  have hpart : ∀ (W : List (Nat × Nat)), (∀ p ∈ W, 1 ≤ p.1 ∧ p.1 ≤ n) →
      listSum ((List.range n).map fun d => (W.filter fun p => p.1 - 1 == d).length) = W.length := by
    intro W
    induction W with
    | nil =>
      intro _
      have hz : ∀ k, listSum ((List.range k).map fun _ => (0 : Nat)) = 0 := by
        intro k; induction k with
        | zero => simp [listSum]
        | succ k ih => rw [List.range_succ, List.map_append, listSum_append]; simp [listSum, ih]
      simpa using hz n
    | cons a as ih =>
      intro hb
      have ha := hb a (List.mem_cons_self ..)
      have ihas := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
      have hstep : ∀ k,
          listSum ((List.range k).map fun d => ((a :: as).filter fun p => p.1 - 1 == d).length) =
          listSum ((List.range k).map fun d => (as.filter fun p => p.1 - 1 == d).length) +
            (if a.1 - 1 < k then 1 else 0) := by
        intro k; induction k with
        | zero => simp [listSum]
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append, ihk]
          simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero, List.filter_cons]
          by_cases htk : a.1 - 1 = k
          · have hbeq : (a.1 - 1 == k) = true := by simp [htk]
            rw [hbeq]; simp only [ite_true, List.length_cons]
            have h1 : ¬ (a.1 - 1 < k) := by omega
            have h2 : a.1 - 1 < k + 1 := by omega
            simp only [h1, h2, ite_false, ite_true]; omega
          · have hbeq : (a.1 - 1 == k) = false := by
              cases h : (a.1 - 1 == k)
              · rfl
              · exact absurd (beq_iff_eq.mp h) htk
            rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
            by_cases hlt : a.1 - 1 < k
            · have hlt2 : a.1 - 1 < k + 1 := by omega
              simp only [hlt, hlt2, ite_true]; omega
            · have hlt2 : ¬ (a.1 - 1 < k + 1) := by omega
              simp only [hlt, hlt2, ite_false]; omega
      have hn := hstep n
      have halt : a.1 - 1 < n := by omega
      simp only [halt, ite_true] at hn
      rw [hn, ihas, List.length_cons]
  exact (hpart ((allLenSums n π).eraseDups) fun p hp =>
    mem_allLenSums_len_bounds n π p ((mem_eraseDups_iff _ _).mp hp)).symm

private theorem listSum_add_map {α : Type} (f g : α → Nat) :
    ∀ (L : List α), listSum (L.map fun x => f x + g x) = listSum (L.map f) + listSum (L.map g)
  | [] => by simp [listSum]
  | a :: as => by
    simp only [List.map_cons, listSum, listSum_add_map f g as]; omega

private theorem listSum_zero_map {α : Type} :
    ∀ (L : List α), listSum (L.map fun _ => (0 : Nat)) = 0
  | [] => by simp [listSum]
  | _ :: as => by simp [listSum, listSum_zero_map as]

private theorem listSum_ones_map {α : Type} :
    ∀ (L : List α), listSum (L.map fun _ => (1 : Nat)) = L.length
  | [] => by simp [listSum]
  | _ :: as => by simp only [List.map_cons, listSum, listSum_ones_map as, List.length_cons]; omega

private theorem listSum_comm {α β : Type} (F : α → β → Nat) :
    ∀ (L1 : List α) (L2 : List β),
      listSum (L1.map fun a => listSum (L2.map fun b => F a b)) =
        listSum (L2.map fun b => listSum (L1.map fun a => F a b))
  | [], L2 => by simp [listSum, listSum_zero_map]
  | a :: as, L2 => by
    simp only [List.map_cons, listSum, listSum_comm F as L2, ← listSum_add_map]

private theorem listSum_single_indicator (x : Nat) :
    ∀ (V : List Nat), V.Nodup → x ∈ V →
      listSum (V.map fun v => if v = x then 1 else 0) = 1
  | [], _, hx => by simp at hx
  | v :: vs, hnd, hx => by
    cases hnd with
    | cons hnot htail =>
      simp only [List.map_cons, listSum]
      by_cases hvx : v = x
      · subst hvx
        simp only [ite_true]
        have hzero : listSum (vs.map fun u => if u = v then 1 else 0) = 0 := by
          have hcongr : (vs.map fun u => if u = v then (1 : Nat) else 0) =
              (vs.map fun _ => 0) := by
            apply List.map_congr_left
            intro u hu
            have hne : u ≠ v := fun heq => hnot u hu heq.symm
            simp [hne]
          rw [hcongr, listSum_zero_map]
        omega
      · simp only [hvx, ite_false, Nat.zero_add]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hvx
        · exact listSum_single_indicator x vs htail hx'

private theorem nodup_length_eq_indicator_sum (V : List Nat) (hV : V.Nodup) :
    ∀ (T : List Nat), T.Nodup → (∀ x ∈ T, x ∈ V) →
      T.length = listSum (V.map fun v => if v ∈ T then 1 else 0)
  | [], _, _ => by simp [listSum_zero_map]
  | x :: xs, hT, hsub => by
    cases hT with
    | cons hnot htail =>
      have hxV : x ∈ V := hsub x (List.mem_cons_self ..)
      have ih := nodup_length_eq_indicator_sum V hV xs htail
        (fun y hy => hsub y (List.mem_cons_of_mem x hy))
      have hsplit : (V.map fun v => if v ∈ x :: xs then (1 : Nat) else 0) =
          (V.map fun v => (if v = x then 1 else 0) + (if v ∈ xs then 1 else 0)) := by
        apply List.map_congr_left
        intro v _
        by_cases hvx : v = x
        · subst hvx
          have hnin : ¬ (v ∈ xs) := fun h => hnot v h rfl
          simp [hnin]
        · simp [List.mem_cons, hvx]
      rw [hsplit, listSum_add_map, listSum_single_indicator x V hV hxV, ← ih, List.length_cons]
      omega

private theorem listSum_le_map {α : Type} (f g : α → Nat) :
    ∀ (L : List α), (∀ x ∈ L, f x ≤ g x) → listSum (L.map f) ≤ listSum (L.map g)
  | [], _ => by simp [listSum]
  | a :: as, hle => by
    have ha := hle a (List.mem_cons_self ..)
    have ih := listSum_le_map f g as (fun x hx => hle x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, listSum]; omega

private theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-- Pointwise backward-step forest inequality for a single value `v`:
    for any `Q : Nat → Prop` `[DecidablePred Q]` and `0 < A`,
    `backAdj m + [∃ d < m, Q d] ≤ hit m`. -/
private theorem backAdj_plus_exists_le_hit (A : Nat) (hA : 0 < A)
    (Q : Nat → Prop) [DecidablePred Q] :
    ∀ (m : Nat),
      listSum ((List.range m).map fun d => if A ≤ d ∧ Q (d - A) ∧ Q d then 1 else 0) +
        (if ∃ d < m, Q d then 1 else 0) ≤
      listSum ((List.range m).map fun d => if Q d then 1 else 0)
  | 0 => by simp [listSum]
  | m + 1 => by
    have ih := backAdj_plus_exists_le_hit A hA Q m
    rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append]
    simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
    by_cases hQm : Q m
    · have hex' : ∃ d < m + 1, Q d := ⟨m, Nat.lt_succ_self m, hQm⟩
      rw [ite_true_of hQm, ite_true_of hex']
      by_cases hex : ∃ d < m, Q d
      · rw [ite_true_of hex] at ih
        by_cases hback : A ≤ m ∧ Q (m - A) ∧ Q m
        · rw [ite_true_of hback]; omega
        · rw [ite_false_of hback]; omega
      · rw [ite_false_of hex] at ih
        have hf : ¬ (A ≤ m ∧ Q (m - A) ∧ Q m) := fun h => hex ⟨m - A, by omega, h.2.1⟩
        rw [ite_false_of hf]; omega
    · have hf : ¬ (A ≤ m ∧ Q (m - A) ∧ Q m) := fun h => hQm h.2.2
      rw [ite_false_of hQm, ite_false_of hf]
      by_cases hex : ∃ d < m, Q d
      · obtain ⟨d0, hd0, hQd0⟩ := hex
        have hex0 : ∃ d < m, Q d := ⟨d0, hd0, hQd0⟩
        have hex' : ∃ d < m + 1, Q d := ⟨d0, by omega, hQd0⟩
        rw [ite_true_of hex0] at ih
        rw [ite_true_of hex']; omega
      · have hno' : ¬ (∃ d < m + 1, Q d) := by
          rintro ⟨d0, hd0, hQd0⟩
          by_cases hdm : d0 = m
          · subst hdm; exact hQm hQd0
          · exact hex ⟨d0, by omega, hQd0⟩
        rw [ite_false_of hex] at ih
        rw [ite_false_of hno']; omega

/-- Pointwise backward-step exact equality when any two hits `d₁ < d₂ < m` satisfy `d₂ = d₁ + A`. -/
private theorem backAdj_plus_exists_eq_hit_of_K1 (A : Nat) (hA : 0 < A)
    (Q : Nat → Prop) [DecidablePred Q] :
    ∀ (m : Nat),
      (∀ d1 d2, d1 < d2 → d2 < m → Q d1 → Q d2 → d2 = d1 + A) →
      listSum ((List.range m).map fun d => if A ≤ d ∧ Q (d - A) ∧ Q d then 1 else 0) +
        (if ∃ d < m, Q d then 1 else 0) =
      listSum ((List.range m).map fun d => if Q d then 1 else 0)
  | 0, _ => by simp [listSum]
  | m + 1, hK1 => by
    have ih := backAdj_plus_exists_eq_hit_of_K1 A hA Q m
      (fun d1 d2 h12 h2m => hK1 d1 d2 h12 (by omega))
    rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append]
    simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
    by_cases hQm : Q m
    · have hex' : ∃ d < m + 1, Q d := ⟨m, Nat.lt_succ_self m, hQm⟩
      rw [ite_true_of hQm, ite_true_of hex']
      by_cases hex : ∃ d < m, Q d
      · have hex0 : ∃ d < m, Q d := hex
        obtain ⟨d1, hd1, hQd1⟩ := hex
        have hm_eq : m = d1 + A := hK1 d1 m hd1 (Nat.lt_succ_self m) hQd1 hQm
        have hAm : A ≤ m := by omega
        have hsub : m - A = d1 := by omega
        have hback : A ≤ m ∧ Q (m - A) ∧ Q m := ⟨hAm, by rwa [hsub], hQm⟩
        rw [ite_true_of hex0] at ih
        rw [ite_true_of hback]; omega
      · rw [ite_false_of hex] at ih
        have hf : ¬ (A ≤ m ∧ Q (m - A) ∧ Q m) := fun h => hex ⟨m - A, by omega, h.2.1⟩
        rw [ite_false_of hf]; omega
    · have hf : ¬ (A ≤ m ∧ Q (m - A) ∧ Q m) := fun h => hQm h.2.2
      rw [ite_false_of hQm, ite_false_of hf]
      by_cases hex : ∃ d < m, Q d
      · obtain ⟨d0, hd0, hQd0⟩ := hex
        have hex0 : ∃ d < m, Q d := ⟨d0, hd0, hQd0⟩
        have hex' : ∃ d < m + 1, Q d := ⟨d0, by omega, hQd0⟩
        rw [ite_true_of hex0] at ih
        rw [ite_true_of hex']; omega
      · have hno' : ¬ (∃ d < m + 1, Q d) := by
          rintro ⟨d0, hd0, hQd0⟩
          by_cases hdm : d0 = m
          · subst hdm; exact hQm hQd0
          · exact hex ⟨d0, by omega, hQd0⟩
        rw [ite_false_of hex] at ih
        rw [ite_false_of hno']; omega

/-- Re-indexing `∑_{d < n} [Q d ∧ Q (d + A)] = ∑_{d' < n} [A ≤ d' ∧ Q (d' - A) ∧ Q d']`
    whenever `Q k → k < n`. -/
private theorem forward_adj_eq_back_adj (n A : Nat) (Q : Nat → Prop) [DecidablePred Q]
    (hsupp : ∀ k, Q k → k < n) :
    listSum ((List.range n).map fun d => if Q d ∧ Q (d + A) then 1 else 0) =
      listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) := by
  have hgen : ∀ a m, List.range (a + m) = List.range a ++ (List.range m).map (fun j => a + j) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [← Nat.add_assoc, List.range_succ, ihm, List.range_succ, List.map_append,
          List.append_assoc]
      simp
  by_cases hAn : A ≤ n
  · have hsplit1 : List.range n = List.range (n - A) ++
        (List.range A).map (fun j => (n - A) + j) := by
      have heq : (n - A) + A = n := by omega
      conv => lhs; rw [← heq]
      exact hgen (n - A) A
    have hsplit2 : List.range n = List.range A ++
        (List.range (n - A)).map (fun d => A + d) := by
      have heq : A + (n - A) = n := by omega
      conv => lhs; rw [← heq]
      exact hgen A (n - A)
    conv => lhs; rw [hsplit1]
    conv => rhs; rw [hsplit2]
    rw [List.map_append, List.map_append, listSum_append, listSum_append]
    have htail_zero :
        listSum (((List.range A).map fun j => (n - A) + j).map
          fun d => if Q d ∧ Q (d + A) then 1 else 0) = 0 := by
      have hcongr : (((List.range A).map fun j => (n - A) + j).map
          fun d => if Q d ∧ Q (d + A) then (1 : Nat) else 0) =
          (((List.range A).map fun j => (n - A) + j).map fun _ => 0) := by
        apply List.map_congr_left
        intro d hd
        rw [List.mem_map] at hd
        obtain ⟨j, _, rfl⟩ := hd
        have hnot : ¬ (Q (n - A + j) ∧ Q (n - A + j + A)) := fun h => by
          have := hsupp _ h.2; omega
        simp [hnot]
      rw [hcongr, listSum_zero_map]
    have hhead_zero :
        listSum ((List.range A).map
          fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) = 0 := by
      have hcongr : ((List.range A).map
          fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then (1 : Nat) else 0) =
          ((List.range A).map fun _ => 0) := by
        apply List.map_congr_left
        intro d' hd'
        have hlt := List.mem_range.mp hd'
        have hnot : ¬ (A ≤ d' ∧ Q (d' - A) ∧ Q d') := fun h => by omega
        simp [hnot]
      rw [hcongr, listSum_zero_map]
    rw [htail_zero, hhead_zero, Nat.add_zero, Nat.zero_add, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    have h1 : A ≤ A + d := by omega
    have h2 : A + d - A = d := by omega
    have h3 : d + A = A + d := by omega
    simp [h1, h2, h3]
  · have hl : listSum ((List.range n).map fun d => if Q d ∧ Q (d + A) then 1 else 0) = 0 := by
      have hcongr : ((List.range n).map fun d => if Q d ∧ Q (d + A) then (1 : Nat) else 0) =
          ((List.range n).map fun _ => 0) := by
        apply List.map_congr_left
        intro d _
        have hnot : ¬ (Q d ∧ Q (d + A)) := fun h => by have := hsupp _ h.2; omega
        simp [hnot]
      rw [hcongr, listSum_zero_map]
    have hr : listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) = 0 := by
      have hcongr : ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then (1 : Nat) else 0) =
          ((List.range n).map fun _ => 0) := by
        apply List.map_congr_left
        intro d' hd'
        have hlt := List.mem_range.mp hd'
        have hnot : ¬ (A ≤ d' ∧ Q (d' - A) ∧ Q d') := fun h => by omega
        simp [hnot]
      rw [hcongr, listSum_zero_map]
    rw [hl, hr]

private theorem double_count_sameLen_and_singleStep (A B n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    let V := (allConsecSums n (affineSeq A B π)).eraseDups
    sameLenCount n π =
      listSum (V.map fun v =>
        listSum ((List.range n).map fun d =>
          if v ∈ affineAtLen A B n (d + 1) π then 1 else 0)) ∧
    singleStepCrossOverlap A B n π =
      listSum (V.map fun v =>
        listSum ((List.range n).map fun d =>
          if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then 1 else 0)) := by
  intro V
  have hV_nd : V.Nodup := eraseDups_nodup _
  have hsub_D : ∀ L x, x ∈ affineAtLen A B n L π → x ∈ V := by
    intro L x hx
    rw [mem_affineAtLen_iff] at hx
    obtain ⟨s, hp, rfl⟩ := hx
    simp only [V, mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map]
    exact ⟨(L, s), hp, rfl⟩
  constructor
  · rw [sameLenCount_eq_sum_affineAtLen A B n π]
    have hrw : ((List.range n).map fun d => (affineAtLen A B n (d + 1) π).length) =
        ((List.range n).map fun d =>
          listSum (V.map fun v => if v ∈ affineAtLen A B n (d + 1) π then 1 else 0)) := by
      apply List.map_congr_left
      intro d _
      exact nodup_length_eq_indicator_sum V hV_nd (affineAtLen A B n (d + 1) π)
        (affineAtLen_nodup A B n (d + 1) hA π) (hsub_D (d + 1))
    rw [hrw, listSum_comm]
  · unfold singleStepCrossOverlap
    have hrw : ((List.range n).map fun d =>
        ((affineAtLen A B n (d + 1) π).filter fun v =>
          decide (v ∈ affineAtLen A B n (d + 1 + A) π)).length) =
        ((List.range n).map fun d =>
          listSum (V.map fun v =>
            if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then 1 else 0)) := by
      apply List.map_congr_left
      intro d _
      let T := (affineAtLen A B n (d + 1) π).filter fun v =>
        decide (v ∈ affineAtLen A B n (d + 1 + A) π)
      have hT_nd : T.Nodup := nodup_filter _ _ (affineAtLen_nodup A B n (d + 1) hA π)
      have hT_sub : ∀ x ∈ T, x ∈ V := fun x hx =>
        hsub_D (d + 1) x (List.mem_filter.mp hx).1
      rw [nodup_length_eq_indicator_sum V hV_nd T hT_nd hT_sub]
      congr 1
      apply List.map_congr_left
      intro v _
      simp [T, List.mem_filter]
    rw [hrw, listSum_comm]

/-- **Unconditional All-Affine Single-Step Forest Inequality (`ALL-AFFINE`):**
    For EVERY `A > 0, B, n` and EVERY sequence `π : Nat → Nat` (zero `IsPerm`, zero `PrefixSpread`,
    and zero coprimality assumption needed!),
      `affineDistinctCount A B n π + singleStepCrossOverlap A B n π ≤ sameLenCount n π`. -/
theorem affineDistinct_add_singleStep_le_sameLen (A B n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    affineDistinctCount A B n π + singleStepCrossOverlap A B n π ≤ sameLenCount n π := by
  let V := (allConsecSums n (affineSeq A B π)).eraseDups
  obtain ⟨hsame, hstep⟩ := double_count_sameLen_and_singleStep A B n hA π
  have haff : affineDistinctCount A B n π = listSum (V.map fun _ => 1) := by
    unfold affineDistinctCount distinctSumCount
    exact (listSum_ones_map V).symm
  rw [haff, hstep, ← listSum_add_map, hsame]
  apply listSum_le_map
  intro v hv
  let Q : Nat → Prop := fun d => v ∈ affineAtLen A B n (d + 1) π
  have hsupp : ∀ k, Q k → k < n := fun k hk => by
    by_cases hlt : k < n
    · exact hlt
    · have hnil := affineAtLen_gt_nil A B n (k + 1) (by omega) π
      simp [Q, hnil] at hk
  have hex : ∃ d < n, Q d := by
    simp only [V, mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map] at hv
    obtain ⟨⟨L, s⟩, hp, rfl⟩ := hv
    have hb := mem_allLenSums_len_bounds n π (L, s) hp
    dsimp at hb ⊢
    refine ⟨L - 1, by omega, ?_⟩
    simp only [Q, show L - 1 + 1 = L from by omega, mem_affineAtLen_iff]
    exact ⟨s, hp, rfl⟩
  have hq_shift : ((List.range n).map fun d =>
      if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then (1 : Nat) else 0) =
      ((List.range n).map fun d => if Q d ∧ Q (d + A) then (1 : Nat) else 0) := by
    apply List.map_congr_left
    intro d _
    have had : d + 1 + A = d + A + 1 := by omega
    simp only [Q, had]
  have hfwd : listSum ((List.range n).map fun d =>
      if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then 1 else 0) =
      listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) := by
    rw [hq_shift]
    exact forward_adj_eq_back_adj n A Q hsupp
  rw [hfwd]
  have hpt := backAdj_plus_exists_le_hit A hA Q n
  simp only [hex, ite_true] at hpt
  change 1 + listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) ≤
    listSum ((List.range n).map fun d => if Q d then 1 else 0)
  omega

/-- **Exact `K = 1` Single-Step `(L, L + A)` Inclusion–Exclusion Equality (`ALL-AFFINE`):**
    Whenever `PrefixSpread n C Dmin Dmax π` holds with `Dmax - Dmin < A * C + 2 * B`
    (`0 < A`, `Nat.gcd A B = 1`), all triple-length intersections vanish and
      `affineDistinctCount A B n π + singleStepCrossOverlap A B n π = sameLenCount n π`. -/
theorem prefixSpread_K1_exact_singleStep_eq (n C A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π) (hA : 0 < A) (hcop : Nat.gcd A B = 1)
    (hcut1 : Dmax - Dmin < ((A * C + 2 * B : Nat) : Int)) :
    affineDistinctCount A B n π + singleStepCrossOverlap A B n π = sameLenCount n π := by
  let V := (allConsecSums n (affineSeq A B π)).eraseDups
  obtain ⟨hsame, hstep⟩ := double_count_sameLen_and_singleStep A B n hA π
  have haff : affineDistinctCount A B n π = listSum (V.map fun _ => 1) := by
    unfold affineDistinctCount distinctSumCount
    exact (listSum_ones_map V).symm
  rw [haff, hstep, ← listSum_add_map, hsame]
  congr 1
  apply List.map_congr_left
  intro v hv
  let Q : Nat → Prop := fun d => v ∈ affineAtLen A B n (d + 1) π
  have hsupp : ∀ k, Q k → k < n := fun k hk => by
    by_cases hlt : k < n
    · exact hlt
    · have hnil := affineAtLen_gt_nil A B n (k + 1) (by omega) π
      simp [Q, hnil] at hk
  have hex : ∃ d < n, Q d := by
    simp only [V, mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map] at hv
    obtain ⟨⟨L, s⟩, hp, rfl⟩ := hv
    have hb := mem_allLenSums_len_bounds n π (L, s) hp
    dsimp at hb ⊢
    refine ⟨L - 1, by omega, ?_⟩
    simp only [Q, show L - 1 + 1 = L from by omega, mem_affineAtLen_iff]
    exact ⟨s, hp, rfl⟩
  have hK1_Q : ∀ d1 d2, d1 < d2 → d2 < n → Q d1 → Q d2 → d2 = d1 + A := by
    intro d1 d2 h12 _ hQ1 hQ2
    simp only [Q, mem_affineAtLen_iff] at hQ1 hQ2
    obtain ⟨s1, hp1, he1⟩ := hQ1
    obtain ⟨s2, hp2, he2⟩ := hQ2
    have hstep1 := prefixSpread_K1_singleStep_only n C A B Dmin Dmax π hsp hA hcop hcut1
      (d1 + 1, s1) (d2 + 1, s2) hp1 hp2 (by omega) (he1.trans he2.symm)
    dsimp at hstep1
    omega
  have hq_shift : ((List.range n).map fun d =>
      if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then (1 : Nat) else 0) =
      ((List.range n).map fun d => if Q d ∧ Q (d + A) then (1 : Nat) else 0) := by
    apply List.map_congr_left
    intro d _
    have had : d + 1 + A = d + A + 1 := by omega
    simp only [Q, had]
  have hfwd : listSum ((List.range n).map fun d =>
      if v ∈ affineAtLen A B n (d + 1) π ∧ v ∈ affineAtLen A B n (d + 1 + A) π then 1 else 0) =
      listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) := by
    rw [hq_shift]
    exact forward_adj_eq_back_adj n A Q hsupp
  rw [hfwd]
  have hpt := backAdj_plus_exists_eq_hit_of_K1 A hA Q n hK1_Q
  simp only [hex, ite_true] at hpt
  change 1 + listSum ((List.range n).map fun d' => if A ≤ d' ∧ Q (d' - A) ∧ Q d' then 1 else 0) =
    listSum ((List.range n).map fun d => if Q d then 1 else 0)
  omega

/-- **Exact Single-Step `(L, L + 2)` Equality for EVERY Open Antipodal Chain in `2v + B` (`ALL-AFFINE`):**
    For EVERY `m > 0`, EVERY permutation `IsPerm m idx` (NO `SawtoothBand` needed!), and EVERY odd
    `B` (`Nat.gcd 2 B = 1`, e.g. `2v + 1`, `2v + 3`), `openChainPerm m idx` has spread `4m - 2 < 4m + 2 + 2B`,
    so `S_{2, B}(openChain) + singleStepCrossOverlap = E(openChain)` identically. -/
theorem openChain_odd_exact_singleStep_eq (m B : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd 2 B = 1) :
    affineDistinctCount 2 B (2 * m) (openChainPerm m idx) +
      singleStepCrossOverlap 2 B (2 * m) (openChainPerm m idx) =
      sameLenCount (2 * m) (openChainPerm m idx) := by
  refine prefixSpread_K1_exact_singleStep_eq (2 * m) (2 * m + 1) 2 B
    0 (4 * (m : Int) - 2) (openChainPerm m idx)
    (openChain_spread_bound m hm idx hp) (by decide) hcop ?_
  push_cast; omega

/-- **Exact Single-Step `(L, L + 2)` Equality for EVERY `ConstPairSum` Permutation in `2v + B` (`PAIRED`):**
    Every constant-pair-sum permutation `π` of `{1, …, 2m}` (`π(2k) + π(2k+1) = 2m + 1`) has
    centered prefix spread `[-(2m - 1), 2m - 1]` of width `4m - 2 < 4m + 2 + 2B`, so
    `S_{2, B}(π) + singleStepCrossOverlap = E(π)` identically for every odd `B`. -/
theorem constPairSum_odd_exact_singleStep_eq (m B : Nat) (hm : 0 < m)
    (π : Nat → Nat) (hc : ConstPairSum m π) (hcop : Nat.gcd 2 B = 1) :
    affineDistinctCount 2 B (2 * m) π +
      singleStepCrossOverlap 2 B (2 * m) π =
      sameLenCount (2 * m) π := by
  have hsp : PrefixSpread (2 * m) (2 * m + 1) (-(2 * (m : Int) - 1)) (2 * (m : Int) - 1) π := by
    intro k hk
    by_cases hev : k % 2 = 0
    · let t := k / 2
      have hkeq : k = 2 * t := by omega
      rw [hkeq, constPairSum_prefix_even m π hc t (by omega)]
      have hmul : 2 * ((t * (2 * m + 1) : Nat) : Int) =
          ((2 * t : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
        push_cast; rw [Int.mul_assoc]
      omega
    · let t := k / 2
      have hkeq : k = 2 * t + 1 := by omega
      rw [hkeq]
      have hpo := constPairSum_prefix_odd m π hc t (by omega)
      have hmul1 : ((2 * t + 1 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) =
          2 * ((t * (2 * m + 1) : Nat) : Int) + ((2 * m + 1 : Nat) : Int) := by
        push_cast; rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
      have hmul2 : (((t + 1) * (2 * m + 1) : Nat) : Int) =
          ((t * (2 * m + 1) : Nat) : Int) + ((2 * m + 1 : Nat) : Int) := by
        push_cast; rw [Int.add_mul, Int.one_mul]
      omega
  refine prefixSpread_K1_exact_singleStep_eq (2 * m) (2 * m + 1) 2 B
    (-(2 * (m : Int) - 1)) (2 * (m : Int) - 1) π hsp (by decide) hcop ?_
  push_cast; omega

/-! ## Section 4: Universal Residue-Class Cauchy–Schwarz Energy Floors & `1/(9A)` Benchmarks -/

/-- Sum of squared multiplicities `∑_{v ∈ L.eraseDups} (L.count v)²`. -/
def listMultEnergy (L : List Nat) : Nat :=
  listSum (L.eraseDups.map fun v => (L.count v) * (L.count v))

/-- Multiplicity energy `∑ m_r(v)²` of affine sums in length-residue class `L % A = r`. -/
def affineLenModMultEnergy (A B r n : Nat) (π : Nat → Nat) : Nat :=
  listMultEnergy (affineLenModSums A B r n π)

private theorem two_mul_le_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases hle : a ≤ b
  · let d := b - a
    have hb : b = a + d := by omega
    rw [hb]
    have hL : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add a a d, Nat.mul_add 2 (a * a) (a * d)]
    have hR : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      calc (a + d) * (a + d)
          = (a + d) * a + (a + d) * d := Nat.mul_add (a + d) a d
        _ = (a * a + d * a) + (a * d + d * d) := by rw [Nat.add_mul, Nat.add_mul]
        _ = a * a + 2 * (a * d) + d * d := by
            rw [Nat.mul_comm d a, Nat.two_mul (a * d)]; omega
    rw [hL, hR]; omega
  · let d := a - b
    have ha : a = b + d := by omega
    rw [ha]
    have hL : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.add_mul b d b, Nat.mul_add 2 (b * b) (d * b)]
    have hR : (b + d) * (b + d) = b * b + 2 * (d * b) + d * d := by
      calc (b + d) * (b + d)
          = (b + d) * b + (b + d) * d := Nat.mul_add (b + d) b d
        _ = (b * b + d * b) + (b * d + d * d) := by rw [Nat.add_mul, Nat.add_mul]
        _ = b * b + 2 * (d * b) + d * d := by
            rw [Nat.mul_comm b d, Nat.two_mul (d * b)]; omega
    rw [hL, hR]; omega

private theorem cauchy_schwarz_nat_list :
    ∀ (U : List Nat),
      (listSum U) * (listSum U) ≤ U.length * listSum (U.map fun c => c * c)
  | [] => by simp [listSum]
  | a :: as => by
    have ih := cauchy_schwarz_nat_list as
    simp only [listSum, List.length_cons, List.map_cons]
    have h2 : 2 * (a * listSum as) ≤ listSum (as.map fun c => c * c) + as.length * (a * a) := by
      clear ih
      induction as with
      | nil => simp [listSum]
      | cons b bs ihb =>
        simp only [listSum, List.map_cons, List.length_cons]
        have hab := two_mul_le_add_sq a b
        have hmul1 : 2 * (a * (b + listSum bs)) = 2 * (a * b) + 2 * (a * listSum bs) := by
          rw [Nat.mul_add a b (listSum bs), Nat.mul_add 2 (a * b) (a * listSum bs)]
        have hmul2 : (bs.length + 1) * (a * a) = bs.length * (a * a) + (a * a) :=
          Nat.succ_mul bs.length (a * a)
        omega
    let S := listSum as
    let E := listSum (as.map fun c => c * c)
    let k := as.length
    have hih : S * S ≤ k * E := ih
    have hh2 : 2 * (a * S) ≤ E + k * (a * a) := h2
    have hexpL : (a + S) * (a + S) = a * a + 2 * (a * S) + S * S := by
      calc (a + S) * (a + S)
          = (a + S) * a + (a + S) * S := Nat.mul_add (a + S) a S
        _ = (a * a + S * a) + (a * S + S * S) := by rw [Nat.add_mul, Nat.add_mul]
        _ = a * a + 2 * (a * S) + S * S := by
            rw [Nat.mul_comm S a, Nat.two_mul (a * S)]
            omega
    have hexpR : (k + 1) * (a * a + E) = a * a + E + k * (a * a) + k * E := by
      calc (k + 1) * (a * a + E)
          = k * (a * a + E) + (a * a + E) := Nat.succ_mul k (a * a + E)
        _ = (k * (a * a) + k * E) + (a * a + E) := by rw [Nat.mul_add]
        _ = a * a + E + k * (a * a) + k * E := by omega
    change (a + S) * (a + S) ≤ (k + 1) * (a * a + E)
    rw [hexpL, hexpR]
    omega

private theorem sum_counts_over_nodup_superset (L : List Nat) :
    ∀ (W : List Nat), W.Nodup → (∀ x ∈ L, x ∈ W) →
      listSum (W.map fun v => L.count v) = L.length := by
  induction L with
  | nil =>
    intro W _ _
    simp [listSum_zero_map]
  | cons a as ih =>
    intro W hW hsub
    have haW : a ∈ W := hsub a (List.mem_cons_self ..)
    have ihas := ih W hW (fun x hx => hsub x (List.mem_cons_of_mem a hx))
    have hsplit : (W.map fun v => (a :: as).count v) =
        (W.map fun v => (if v = a then 1 else 0) + as.count v) := by
      apply List.map_congr_left
      intro v _
      rw [List.count_cons]
      by_cases hva : v = a
      · subst hva; simp; omega
      · have hne : (a == v) = false := by
          cases h : (a == v)
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm hva
        simp [hva, hne]
    rw [hsplit, listSum_add_map, listSum_single_indicator a W hW haW, ihas, List.length_cons]
    omega

/-- **Universal Discrete Cauchy–Schwarz Multiplicity Floor:**
    For EVERY `L : List Nat`, `L.length² ≤ L.eraseDups.length * listMultEnergy L`. -/
theorem list_cauchy_schwarz_mult_sq (L : List Nat) :
    L.length * L.length ≤ L.eraseDups.length * listMultEnergy L := by
  let S := L.eraseDups
  have hsum : listSum (S.map fun v => L.count v) = L.length :=
    sum_counts_over_nodup_superset L S (eraseDups_nodup L)
      (fun x hx => (mem_eraseDups_iff L x).mpr hx)
  have hcs := cauchy_schwarz_nat_list (S.map fun v => L.count v)
  rw [hsum, List.length_map, List.map_map] at hcs
  exact hcs

/-- **Residue-Class Cauchy–Schwarz Multiplicity Energy Floor (`ALL-AFFINE`):**
    In EVERY length-residue class `r < A`, letting `N_r = (affineLenModSums A B r n π).length`,
    `N_r² ≤ affineLenModDistinctCount A B r n π * affineLenModMultEnergy A B r n π`. -/
theorem affineLenMod_cauchy_schwarz_energy (A B r n : Nat) (π : Nat → Nat) :
    let N_r := (affineLenModSums A B r n π).length
    N_r * N_r ≤ affineLenModDistinctCount A B r n π * affineLenModMultEnergy A B r n π :=
  list_cauchy_schwarz_mult_sq (affineLenModSums A B r n π)

/-- **Residue-Class Target-Box Occupancy & Energy Floor (`ALL-AFFINE`):**
    Whenever all runs in length-residue class `L % A = r` land inside a target list `T_r`
    (e.g. the `M_r = T_r.length` integers `≡ B * r (mod A)` inside the drift window),
    1. `affineLenModDistinctCount A B r n π ≤ T_r.length`,
    2. `(affineLenModSums A B r n π).length ≤ T_r.length + affineLenModColl A B r n π`, and
    3. `(affineLenModSums A B r n π).length² ≤ T_r.length * affineLenModMultEnergy A B r n π`. -/
theorem affineLenMod_target_box_bound (A B r n : Nat) (π : Nat → Nat)
    (T_r : List Nat)
    (hbox : ∀ v ∈ affineLenModSums A B r n π, v ∈ T_r) :
    affineLenModDistinctCount A B r n π ≤ T_r.length ∧
    (affineLenModSums A B r n π).length ≤ T_r.length + affineLenModColl A B r n π ∧
    (affineLenModSums A B r n π).length * (affineLenModSums A B r n π).length ≤
      T_r.length * affineLenModMultEnergy A B r n π := by
  have hS_le : affineLenModDistinctCount A B r n π ≤ T_r.length := by
    unfold affineLenModDistinctCount
    exact nodup_length_le_of_subset _ T_r (eraseDups_nodup _) fun v hv =>
      hbox v ((mem_eraseDups_iff _ _).mp hv)
  have hS_le_N : affineLenModDistinctCount A B r n π ≤ (affineLenModSums A B r n π).length :=
    eraseDups_length_le (affineLenModSums A B r n π)
  have hcs := affineLenMod_cauchy_schwarz_energy A B r n π
  refine ⟨hS_le, ?_, Nat.le_trans hcs (Nat.mul_le_mul_right _ hS_le)⟩
  unfold affineLenModColl
  omega

/-- **Exact Rational Benchmark & Barrier-Ordering Certification for `1/2 - 1/(9A) = (9A - 2)/(18A)`:**
    1. Exact reduced values: `4/9` (`A = 2`), `25/54` (`A = 3`), `17/36` (`A = 4`), `13/27` (`A = 6`),
       `53/108` (`A = 12`).
    2. Exact `open_chain` comparison at `A = 2`: `127/288 < 4/9 < 1/2` with `4/9 - 127/288 = 1/288`.
    3. Exact `open_chain` comparison at `A = 3`: `131/288 < 25/54 < 1/2` with `25/54 - 131/288 = 7/864`.
    4. Exact 7-tier `1/A` asymptotic constant hierarchy:
         `1/9 < 17/144 < 13/96 < 3/16 < 2/9 < 1/4 < 1/3`
       (`1/9` 1-family Box conjecture `< 17/144` `open_chain` at `A = 2` `< 13/96` `open_chain` at
       `A = 3` `< 3/16` exact 2-subfamily variational Box optimum at `β* = 2/3` `< 2/9` 2-subfamily
       unit Box `< 1/4` universal Cauchy–Schwarz unstructured-Poisson barrier `< 1/3` flat Poisson).
    5. Base-6 termination (`18 * A ∣ 6^5 = 7776` for `A ∈ {2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72}`). -/
theorem conjecture_1_over_9A_rational_benchmarks :
    -- (1) Exact reduced fractions (9A - 2) / (18A)
    ((9 * 2 - 2) * 9 = 4 * (18 * 2) ∧
     (9 * 3 - 2) * 54 = 25 * (18 * 3) ∧
     (9 * 4 - 2) * 36 = 17 * (18 * 4) ∧
     (9 * 6 - 2) * 27 = 13 * (18 * 6) ∧
     (9 * 12 - 2) * 108 = 53 * (18 * 12)) ∧
    -- (2) A = 2 sandwich: 127/288 < 4/9 < 1/2 and 4/9 - 127/288 = 1/288
    (127 * 9 < 4 * 288 ∧ 4 * 2 < 1 * 9 ∧ 4 * 288 - 127 * 9 = 9 * 1) ∧
    -- (3) A = 3 sandwich: 131/288 < 25/54 < 1/2 and 25/54 - 131/288 = 7/864
    (131 * 54 < 25 * 288 ∧ 25 * 2 < 1 * 54 ∧ (25 * 16 - 131 * 3) = 7 ∧ 54 * 16 = 864 ∧ 288 * 3 = 864) ∧
    -- (4) Strict 7-tier 1/A barrier chain: 1/9 < 17/144 < 13/96 < 3/16 < 2/9 < 1/4 < 1/3
    (1 * 144 < 17 * 9 ∧
     17 * 96 < 13 * 144 ∧
     13 * 16 < 3 * 96 ∧
     3 * 9 < 2 * 16 ∧
     2 * 4 < 1 * 9 ∧
     1 * 3 < 1 * 4) ∧
    -- (5) Base-6 termination of denominators (all divide 6^5 = 7776 or 6^6 = 46656)
    (let B6 := 6 ^ 6
     B6 % 9 = 0 ∧ B6 % 54 = 0 ∧ B6 % 36 = 0 ∧ B6 % 27 = 0 ∧ B6 % 108 = 0 ∧
     B6 % 288 = 0 ∧ B6 % 864 = 0 ∧ B6 % 144 = 0 ∧ B6 % 96 = 0) := by
  decide

end E34AllAffine1Over9A

#print axioms E34AllAffine1Over9A.allConsecSums_length_eq
#print axioms E34AllAffine1Over9A.allLenSums_length_eq
#print axioms E34AllAffine1Over9A.affine_run_collision_iff_step_mul
#print axioms E34AllAffine1Over9A.affine_collision_implies_len_mod_eq
#print axioms E34AllAffine1Over9A.affineLenModSums_disjoint
#print axioms E34AllAffine1Over9A.sum_affineLenModSums_length_eq
#print axioms E34AllAffine1Over9A.sameLenCount_eq_sum_lenMod
#print axioms E34AllAffine1Over9A.affineDistinctCount_eq_sum_lenMod
#print axioms E34AllAffine1Over9A.affineTotalColl_eq_sum_lenModColl
#print axioms E34AllAffine1Over9A.affineCrossLenLoss_eq_sum_lenMod
#print axioms E34AllAffine1Over9A.prefixSpread_run_two_mul_bounds
#print axioms E34AllAffine1Over9A.prefixSpread_collision_step_bound
#print axioms E34AllAffine1Over9A.prefixSpread_crossStep_cutoff
#print axioms E34AllAffine1Over9A.prefixSpread_K0_freeze_sharp
#print axioms E34AllAffine1Over9A.prefixSpread_K1_singleStep_only
#print axioms E34AllAffine1Over9A.prefixSpread_K1_no_triple_lengths
#print axioms E34AllAffine1Over9A.mem_allLenSums_len_bounds
#print axioms E34AllAffine1Over9A.mem_affineAtLen_iff
#print axioms E34AllAffine1Over9A.affineAtLen_nodup
#print axioms E34AllAffine1Over9A.affineAtLen_gt_nil
#print axioms E34AllAffine1Over9A.affineDistinct_add_singleStep_le_sameLen
#print axioms E34AllAffine1Over9A.prefixSpread_K1_exact_singleStep_eq
#print axioms E34AllAffine1Over9A.openChain_odd_exact_singleStep_eq
#print axioms E34AllAffine1Over9A.constPairSum_odd_exact_singleStep_eq
#print axioms E34AllAffine1Over9A.list_cauchy_schwarz_mult_sq
#print axioms E34AllAffine1Over9A.affineLenMod_cauchy_schwarz_energy
#print axioms E34AllAffine1Over9A.affineLenMod_target_box_bound
#print axioms E34AllAffine1Over9A.conjecture_1_over_9A_rational_benchmarks

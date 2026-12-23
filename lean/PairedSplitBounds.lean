/-
  PairedSplitBounds.lean (2026-12-16):
  Core Lean 4 upper bounds comparing 5:3 paired geometries against non-5:3 / general paired geometries
  in Erdős Problem #34 (claim CNT-12, METH-90).

  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.
  Imports `OEUpper` and `Layouts` (same `distinctSumCount`, `IsPerm`, `rangeSum`, `segSum`).

  Build (with `LEAN_PATH=.` inside `erdos34_research/lean_oe/`):
    lean -o OEUpper.olean OEUpper.lean
    lean -o Layouts.olean Layouts.lean
    lean PairedSplitBounds.lean

  Main theorems proved here (all directly on `E34OE.distinctSumCount`):

  A. General / Non-5:3 Paired Geometries (ZERO parity-split hypothesis — holds for 1:1 balanced,
     middle splits, and 5:3 alike):
    1. `const_pair_one_third` (K = 1 single constant pair sum `π(2k) + π(2k+1) = 2m + 1`):
         12 * S(π) ≤ 4 n² + 15 n + 8          (S/n² ≤ 1/3 = 0.333333 + O(1/n))
       Sharpens `PairSumCeiling.const_pair_bound` (3/8) by 1/24 in #34, ruling out every K = 1
       single-pair-sum permutation strictly below both 4717/13824 (0.3412) and BND-29 (0.3547).
    2. `two_step_balanced_three_eighths` (K = 2 equal-slice constant pair sums `2h + 1` and `6h + 1`,
       n = 4h, any parity split including 1:1 balanced):
         8 * S(π) ≤ 3 n² + 13 n + 72          (S/n² ≤ 3/8 = 0.375000 + O(1/n))
       Sharpens `PairSumCeiling.two_pair_sums_bound` (7/16) by 1/16 in #34.

  B. 5:3 Paired Geometries (`E ‖ O_flat`: first 2h entries even in ARBITRARY order, last 2h entries
     odd grouped into h consecutive pairs summing to n = 4h):
    3. `eo_flat_res_dedup` (exact base-n upper-half residue-min bound):
         distinct even sums > T_E ≤ ∑_{j < 2h} (h - minDiv h π (2j))
       Every duplicate residue `P(u₁) ≡ P(u₂) (mod n)` eliminates the larger-quotient ray completely.
    4. `eo_flat_19_48` (ANY even permutation E, even K = ∞ / curved / drifted):
         48 * S(π) ≤ 19 n² + 48 n + 8         (S/n² ≤ 19/48 = 0.395833 + O(1/n))
       Unconditionally beats 7/16 (CNT-6) by 1/24, BND-27 (5/16 + π/32) by 0.0148, and BND-28 by 0.0418.
    5. `eo_flat_one_step_3_8` (K = 1 flat E, pair sum 4h + 2):
         8 * S(π) ≤ 3 n² + 20 n + 8           (S/n² ≤ 3/8 = 0.375000 + O(1/n))
    6. `eo_flat_two_step_25_64` (K = 2 equal-slice E, pair sums 4q + 2 and 12q + 2, n = 8q):
         64 * S(π) ≤ 25 n² + 72 n + 64        (S/n² ≤ 25/64 = 0.390625 + O(1/n))
       Proves the exact 2-step shape ceiling directly on `distinctSumCount`.
-/
import OEUpper
import Layouts

set_option autoImplicit false

namespace E34PairedSplit

open E34OE

/-! ## 1. Common list, threshold-split, and triangular-sum helpers -/

def posUpTo (C : Nat) : List Nat := (List.range C).map fun j => j + 1

theorem mem_posUpTo (C x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ C) : x ∈ posUpTo C := by
  simp only [posUpTo, List.mem_map, List.mem_range]
  exact ⟨x - 1, by omega, by omega⟩

theorem length_posUpTo (C : Nat) : (posUpTo C).length = C := by
  simp [posUpTo]

/-- Split `distinctSumCount n π` at threshold `C`: at most `C` distinct sums `≤ C`, plus any cover `L`
    of the runs with sum `> C`. -/
theorem split_at_thresh (n C : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (L : List Nat) (hcover : ∀ s, s ∈ allConsecSums n π → C < s → s ∈ L) :
    distinctSumCount n π ≤ C + L.length := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP (fun s => decide (s ≤ C))
    (l := (allConsecSums n π).eraseDups)
  have hlo : (allConsecSums n π).eraseDups.countP (fun s => decide (s ≤ C)) ≤ C := by
    rw [List.countP_eq_length_filter]
    have hle := length_le_of_nodup_subset (l₂ := posUpTo C)
      (l₁ := (allConsecSums n π).eraseDups.filter (fun s => decide (s ≤ C)))
      (List.Nodup.sublist (List.filter_sublist (p := fun s => decide (s ≤ C))) hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨b1, _⟩ := sum_bounds n π hpos x (hmem x hx.1)
        have hxc : x ≤ C := of_decide_eq_true hx.2
        exact mem_posUpTo C x b1 hxc)
    rw [length_posUpTo] at hle
    exact hle
  have hhi : (allConsecSums n π).eraseDups.countP (fun a => decide ¬(decide (a ≤ C) = true)) ≤ L.length := by
    rw [List.countP_eq_length_filter]
    exact length_le_of_nodup_subset (l₂ := L)
      (l₁ := (allConsecSums n π).eraseDups.filter (fun a => decide ¬(decide (a ≤ C) = true)))
      (List.Nodup.sublist (List.filter_sublist (p := fun a => decide ¬(decide (a ≤ C) = true))) hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hlt : C < x := by
          have hn : ¬(x ≤ C) := by
            intro hle
            have ht : decide (x ≤ C) = true := decide_eq_true hle
            have := hx.2
            simp [ht] at this
          omega
        exact hcover x (hmem x hx.1) hlt)
  unfold distinctSumCount
  omega

theorem length_flatMap_range (N : Nat) (f : Nat → List Nat) :
    ((List.range N).flatMap f).length = sumTo (fun a => (f a).length) N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sumTo]

def triSum (M : Nat) : Nat := sumTo (fun a => M - a) M

theorem triSum_succ (M : Nat) : triSum (M + 1) = triSum M + (M + 1) := by
  unfold triSum
  simp only [sumTo]
  have h1 : sumTo (fun a => M + 1 - a) M = sumTo (fun a => M - a) M + sumTo (fun _ => 1) M := by
    rw [← sumTo_add]
    exact sumTo_ext _ _ M (fun a ha => by omega)
  have h2 : sumTo (fun _ => 1) M = M := by
    clear h1
    induction M with
    | zero => rfl
    | succ k ih => simp only [sumTo]; omega
  rw [h1, h2]
  omega

theorem two_mul_triSum (M : Nat) : 2 * triSum M = M * (M + 1) := by
  induction M with
  | zero => simp [triSum, sumTo]
  | succ M ih =>
    rw [triSum_succ]
    have e : (M + 1) * (M + 1 + 1) = M * (M + 1) + 2 * (M + 1) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem sumTo_le_of_le (f g : Nat → Nat) (N : Nat) (h : ∀ u, u < N → f u ≤ g u) :
    sumTo f N ≤ sumTo g N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo]
    have h1 := ih (fun u hu => h u (by omega))
    have h2 := h N (by omega)
    omega

theorem sumTo_const (c N : Nat) : sumTo (fun _ => c) N = N * c := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo, ih]
    rw [Nat.add_mul, Nat.one_mul]

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (N : Nat) :
    sumTo (fun u => c * f u) N = c * sumTo f N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo, ih]
    rw [Nat.mul_add]

theorem sumTo_split (f : Nat → Nat) (A B : Nat) :
    sumTo f (A + B) = sumTo f A + sumTo (fun t => f (A + t)) B := by
  induction B with
  | zero => simp [sumTo]
  | succ B ih =>
    have e : A + (B + 1) = (A + B) + 1 := by omega
    rw [e, sumTo, ih, sumTo]
    omega

theorem two_mul_sumId (N : Nat) : 2 * sumTo (fun a => a) N + N = N * N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo]
    have e : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem segSum_eq_sub (π : Nat → Nat) (u v : Nat) (huv : u ≤ v) :
    rangeSum π 0 (v + 1) = rangeSum π 0 u + segSum π u v := by
  have h := seg_eq π u (v - u)
  have e1 : u + (v - u) = v := by omega
  have e2 : u + (v - u + 1) = v + 1 := by omega
  rw [e1, e2] at h
  exact h

theorem rangeSum_two_step (π : Nat → Nat) (start c m : Nat)
    (hpair : ∀ k, k < m → π (start + 2 * k) + π (start + 2 * k + 1) = c) :
    ∀ k, k ≤ m → rangeSum π start (2 * k) = k * c := by
  intro k
  induction k with
  | zero => intro _; simp [rangeSum]
  | succ k ih =>
    intro hk
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e, rangeSum, rangeSum, ih (by omega)]
    have hp := hpair k (by omega)
    have h1 : start + (2 * k + 1) = start + 2 * k + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul]
    omega

/-! ## 2. Theorem 1: Universal K = 1 Constant-Pair-Sum Ceiling (1/3) -/

/-- For ANY permutation `π` of `{1, …, 2m}` with a single constant pair sum `2m + 1`
    (regardless of parity split — 1:1 balanced, 5:3, or intermediate),
    `12 * S(π) ≤ 4 n² + 15 n + 8`, so `S(π)/n² ≤ 1/3 + O(1/n)`. -/
theorem const_pair_one_third (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair : ∀ k, k < m → π (2 * k) + π (2 * k + 1) = 2 * m + 1) :
    12 * distinctSumCount (2 * m) π ≤ 4 * ((2 * m) * (2 * m)) + 15 * (2 * m) + 8 := by
  have hpos : ∀ i, i < 2 * m → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hpre : ∀ k, k ≤ m → rangeSum π 0 (2 * k) = k * (2 * m + 1) := by
    intro k hk
    exact rangeSum_two_step π 0 (2 * m + 1) m (by intro j hj; simpa using hpair j hj) k hk
  let L := m / 3
  let C := L * (2 * m + 1)
  let eeList : List Nat := (List.range m).map fun d => (d + 1) * (2 * m + 1)
  let c1List : List Nat := (List.range (m - L)).flatMap fun a =>
    (List.range (m - L - a)).map fun t => segSum π (2 * a) (2 * (a + L + t))
  let c2List : List Nat := (List.range (m - L)).flatMap fun a =>
    (List.range (m - L - a)).map fun t => segSum π (2 * a + 1) (2 * (a + L + t) + 1)
  let c3List : List Nat := (List.range (m - L)).flatMap fun a =>
    (List.range (m - L - a)).map fun t => segSum π (2 * a + 1) (2 * (a + L + t))
  let tailL : List Nat := eeList ++ (c1List ++ (c2List ++ c3List))
  have hcov : ∀ s, s ∈ allConsecSums (2 * m) π → C < s → s ∈ tailL := by
    intro s hs hgt
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (2 * m) π s hs
    let v := u + d
    have huv : u ≤ v := by omega
    have hv : v < 2 * m := by omega
    have hseg : rangeSum π 0 (v + 1) = rangeSum π 0 u + segSum π u v := segSum_eq_sub π u v huv
    have hgt' : C < segSum π u v := hgt
    let a := u / 2
    let b := v / 2
    have ha : a < m := by omega
    have hb : b < m := by omega
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · -- u = 2a, v = 2b
      have eu : u = 2 * a := by omega
      have ev : v = 2 * b := by omega
      have hab : a ≤ b := by omega
      have hpu : rangeSum π 0 u = a * (2 * m + 1) := eu ▸ hpre a (by omega)
      have hpv : rangeSum π 0 (v + 1) = b * (2 * m + 1) + π (2 * b) := by
        rw [ev, rangeSum, hpre b (by omega)]; simp
      have hpb : π (2 * b) ≤ 2 * m := (hp.1 (2 * b) (by omega)).2
      have hba : L ≤ b - a := by
        have heq : (b - a) * (2 * m + 1) + a * (2 * m + 1) = b * (2 * m + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hab]
        have hlt : L * (2 * m + 1) < (b - a) * (2 * m + 1) + (2 * m + 1) := by
          change L * (2 * m + 1) < segSum π u v at hgt'; omega
        have hlt2 : L * (2 * m + 1) < (b - a + 1) * (2 * m + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; exact hlt
        have hlt3 : L < b - a + 1 := Nat.lt_of_mul_lt_mul_right hlt2
        omega
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      simp only [c1List, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨a, by omega, b - a - L, by omega, ?_⟩
      have e1 : a + L + (b - a - L) = b := by omega
      rw [e1, ← eu, ← ev]
    · -- u = 2a, v = 2b + 1 -> even-to-even multiple
      have eu : u = 2 * a := by omega
      have ev : v + 1 = 2 * (b + 1) := by omega
      have hab : a ≤ b := by omega
      have hpu : rangeSum π 0 u = a * (2 * m + 1) := eu ▸ hpre a (by omega)
      have hpv : rangeSum π 0 (v + 1) = (b + 1) * (2 * m + 1) := ev ▸ hpre (b + 1) (by omega)
      have hmult : segSum π u v = (b - a + 1) * (2 * m + 1) := by
        have heq : (b - a + 1) * (2 * m + 1) + a * (2 * m + 1) = (b + 1) * (2 * m + 1) := by
          rw [← Nat.add_mul]
          congr 1; omega
        omega
      refine List.mem_append_left _ ?_
      simp only [eeList, List.mem_map, List.mem_range]
      exact ⟨b - a, by omega, hmult.symm⟩
    · -- u = 2a + 1, v = 2b
      have eu : u = 2 * a + 1 := by omega
      have ev : v = 2 * b := by omega
      have hab : a < b := by omega
      have hpu : rangeSum π 0 u = a * (2 * m + 1) + π (2 * a) := by
        rw [eu, rangeSum, hpre a (by omega)]; simp
      have hpv : rangeSum π 0 (v + 1) = b * (2 * m + 1) + π (2 * b) := by
        rw [ev, rangeSum, hpre b (by omega)]; simp
      have hpa : 1 ≤ π (2 * a) := (hp.1 (2 * a) (by omega)).1
      have hpb : π (2 * b) ≤ 2 * m := (hp.1 (2 * b) (by omega)).2
      have hba : L ≤ b - a := by
        have heq : (b - a) * (2 * m + 1) + a * (2 * m + 1) = b * (2 * m + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hlt2 : L * (2 * m + 1) < (b - a + 1) * (2 * m + 1) := by
          change L * (2 * m + 1) < segSum π u v at hgt'
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hlt3 : L < b - a + 1 := Nat.lt_of_mul_lt_mul_right hlt2
        omega
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
      simp only [c3List, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨a, by omega, b - a - L, by omega, ?_⟩
      have e1 : a + L + (b - a - L) = b := by omega
      rw [e1, ← eu, ← ev]
    · -- u = 2a + 1, v = 2b + 1
      have eu : u = 2 * a + 1 := by omega
      have ev : v = 2 * b + 1 := by omega
      have ev1 : v + 1 = 2 * (b + 1) := by omega
      have hab : a ≤ b := by omega
      have hpu : rangeSum π 0 u = a * (2 * m + 1) + π (2 * a) := by
        rw [eu, rangeSum, hpre a (by omega)]; simp
      have hpv : rangeSum π 0 (v + 1) = (b + 1) * (2 * m + 1) := ev1 ▸ hpre (b + 1) (by omega)
      have hpa : 1 ≤ π (2 * a) := (hp.1 (2 * a) (by omega)).1
      have hba : L ≤ b - a := by
        have heq : (b - a + 1) * (2 * m + 1) + a * (2 * m + 1) = (b + 1) * (2 * m + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        have hlt2 : L * (2 * m + 1) < (b - a + 1) * (2 * m + 1) := by
          change L * (2 * m + 1) < segSum π u v at hgt'; omega
        have hlt3 : L < b - a + 1 := Nat.lt_of_mul_lt_mul_right hlt2
        omega
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
      simp only [c2List, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨a, by omega, b - a - L, by omega, ?_⟩
      have e1 : a + L + (b - a - L) = b := by omega
      rw [e1, ← eu, ← ev]
  have hS := split_at_thresh (2 * m) C π hpos tailL hcov
  have hlen_ee : eeList.length = m := by simp [eeList]
  have hlen_c1 : c1List.length = triSum (m - L) := by
    simp only [c1List, length_flatMap_range, List.length_map, List.length_range]; rfl
  have hlen_c2 : c2List.length = triSum (m - L) := by
    simp only [c2List, length_flatMap_range, List.length_map, List.length_range]; rfl
  have hlen_c3 : c3List.length = triSum (m - L) := by
    simp only [c3List, length_flatMap_range, List.length_map, List.length_range]; rfl
  have hlen_tail : tailL.length = m + 3 * triSum (m - L) := by
    simp only [tailL, List.length_append, hlen_ee, hlen_c1, hlen_c2, hlen_c3]; omega
  rw [hlen_tail] at hS
  have htri := two_mul_triSum (m - L)
  let r := m % 3
  have hm_eq : m = 3 * L + r := by omega
  have hr : r ≤ 2 := by omega
  have hml : m - L = 2 * L + r := by omega
  rw [hml] at hS htri
  have eC : C = 6 * (L * L) + 2 * (L * r) + L := by
    show L * (2 * m + 1) = _
    rw [hm_eq]
    simp only [Nat.mul_add, Nat.mul_one]
    have e1 : L * (2 * (3 * L)) = 6 * (L * L) := by
      have : 2 * (3 * L) = 6 * L := by omega
      rw [this, Nat.mul_left_comm]
    have e2 : L * (2 * r) = 2 * (L * r) := Nat.mul_left_comm L 2 r
    omega
  have eTri : (2 * L + r) * (2 * L + r + 1) = 4 * (L * L) + 4 * (L * r) + r * r + 2 * L + r := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have e1 : 2 * L * (2 * L) = 4 * (L * L) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L 2 L, ← Nat.mul_assoc]
    have e2 : 2 * L * r = 2 * (L * r) := by rw [Nat.mul_assoc]
    have e3 : r * (2 * L) = 2 * (L * r) := by rw [Nat.mul_comm r, Nat.mul_assoc]
    omega
  have eN2 : (2 * m) * (2 * m) = 36 * (L * L) + 24 * (L * r) + 4 * (r * r) := by
    rw [hm_eq]
    have h2m : 2 * (3 * L + r) = 6 * L + 2 * r := by omega
    rw [h2m]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : 6 * L * (6 * L) = 36 * (L * L) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L 6 L, ← Nat.mul_assoc]
    have e2 : 6 * L * (2 * r) = 12 * (L * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L 2 r, ← Nat.mul_assoc]
    have e3 : 2 * r * (6 * L) = 12 * (L * r) := by
      rw [Nat.mul_comm (2 * r), Nat.mul_assoc, Nat.mul_left_comm L 2 r, ← Nat.mul_assoc]
    have e4 : 2 * r * (2 * r) = 4 * (r * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
    omega
  have hr2 : r * r ≤ 4 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with h | h | h <;> simp [h]
  rw [eC] at hS
  rw [eTri] at htri
  rw [eN2]
  omega

/-! ## 3. Theorem 2: Universal K = 2 Equal-Slice Paired Ceiling (3/8) -/

/-- For ANY permutation `π` of `{1, …, 4h}` whose first `h` pairs sum to `2h + 1` and last `h` pairs
    sum to `6h + 1` (with ZERO parity-split hypothesis — holds for 1:1 balanced, middle splits, and 5:3),
    `8 * S(π) ≤ 3 n² + 13 n + 72`, so `S(π)/n² ≤ 3/8 + O(1/n)`. -/
theorem two_step_balanced_three_eighths (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (hpair1 : ∀ k, k < h → π (2 * k) + π (2 * k + 1) = 2 * h + 1)
    (hpair2 : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 6 * h + 1) :
    8 * distinctSumCount (4 * h) π ≤ 3 * ((4 * h) * (4 * h)) + 13 * (4 * h) + 72 := by
  have hpos : ∀ i, i < 4 * h → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hpre1 : ∀ k, k ≤ h → rangeSum π 0 (2 * k) = k * (2 * h + 1) := by
    intro k hk
    exact rangeSum_two_step π 0 (2 * h + 1) h (by intro j hj; simpa using hpair1 j hj) k hk
  let C := h * (2 * h + 1)
  have hpre2 : ∀ k, k ≤ h → rangeSum π 0 (2 * h + 2 * k) = C + k * (6 * h + 1) := by
    intro k hk
    rw [rangeSum_add, hpre1 h (Nat.le_refl h)]
    have := rangeSum_two_step π (2 * h) (6 * h + 1) h hpair2 k hk
    simp only [Nat.zero_add] at *
    rw [this]
  let L2 := h / 3
  let b2EE : List Nat := (List.range h).map fun d => (d + 1) * (6 * h + 1)
  let b2c1 : List Nat := (List.range (h - L2)).flatMap fun a =>
    (List.range (h - L2 - a)).map fun t => segSum π (2 * h + 2 * a) (2 * h + 2 * (a + L2 + t))
  let b2c2 : List Nat := (List.range (h - L2)).flatMap fun a =>
    (List.range (h - L2 - a)).map fun t => segSum π (2 * h + 2 * a + 1) (2 * h + 2 * (a + L2 + t) + 1)
  let b2c3 : List Nat := (List.range (h - L2)).flatMap fun a =>
    (List.range (h - L2 - a)).map fun t => segSum π (2 * h + 2 * a + 1) (2 * h + 2 * (a + L2 + t))
  let cross00 : List Nat := (List.range h).flatMap fun b =>
    (List.range (min h (3 * (b + 1)))).map fun a => segSum π (2 * a) (2 * h + 2 * b)
  let cross01 : List Nat := (List.range h).flatMap fun b =>
    (List.range (min h (3 * (b + 1)))).map fun a => segSum π (2 * a) (2 * h + 2 * b + 1)
  let cross10 : List Nat := (List.range h).flatMap fun b =>
    (List.range (min h (3 * (b + 1)))).map fun a => segSum π (2 * a + 1) (2 * h + 2 * b)
  let cross11 : List Nat := (List.range h).flatMap fun b =>
    (List.range (min h (3 * (b + 1)))).map fun a => segSum π (2 * a + 1) (2 * h + 2 * b + 1)
  let tailL : List Nat := b2EE ++ (b2c1 ++ (b2c2 ++ (b2c3 ++ (cross00 ++ (cross01 ++ (cross10 ++ cross11))))))
  have hcov : ∀ s, s ∈ allConsecSums (4 * h) π → C < s → s ∈ tailL := by
    intro s hs hgt
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (4 * h) π s hs
    let v := u + d
    have huv : u ≤ v := by omega
    have hv : v < 4 * h := by omega
    have hseg : rangeSum π 0 (v + 1) = rangeSum π 0 u + segSum π u v := segSum_eq_sub π u v huv
    have hgt' : C < segSum π u v := hgt
    -- v must be ≥ 2h (otherwise sum ≤ P(2h) = C)
    have hv2h : 2 * h ≤ v := by
      by_cases hlt : v < 2 * h
      · have hle := pre_mono π (v + 1) (2 * h - (v + 1))
        have e : v + 1 + (2 * h - (v + 1)) = 2 * h := by omega
        rw [e, hpre1 h (Nat.le_refl h)] at hle
        change h * (2 * h + 1) < segSum π u v at hgt'
        omega
      · omega
    by_cases hu2h : 2 * h ≤ u
    · -- Case A: both u, v in Block 2 (2h ≤ u ≤ v < 4h)
      let u' := u - 2 * h
      let v' := v - 2 * h
      let a := u' / 2
      let b := v' / 2
      have ha : a < h := by omega
      have hb : b < h := by omega
      have hba_le : ∀ w, w ≤ (b - a) * (6 * h + 1) + 4 * h → C < w → L2 ≤ b - a := by
        intro w hw hwc
        by_cases hlt : b - a < L2
        · have hstep : (b - a + 1) ≤ L2 := by omega
          have h1 : (b - a + 1) * (6 * h + 1) ≤ L2 * (6 * h + 1) := Nat.mul_le_mul_right _ hstep
          have h2 : L2 * (6 * h + 1) ≤ 2 * (h * h) + h := by
            have h3 : 3 * L2 ≤ h := by omega
            have e1 : 3 * (L2 * (6 * h + 1)) = (3 * L2) * (6 * h + 1) := by rw [Nat.mul_assoc]
            have h4 : (3 * L2) * (6 * h + 1) ≤ h * (6 * h + 1) := Nat.mul_le_mul_right _ h3
            have e2 : h * (6 * h + 1) = 6 * (h * h) + h := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
            omega
          have e3 : (b - a + 1) * (6 * h + 1) = (b - a) * (6 * h + 1) + (6 * h + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have eC : C = 2 * (h * h) + h := by
            show h * (2 * h + 1) = _
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
          omega
        · omega
      rcases Nat.mod_two_eq_zero_or_one u' with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v' with hv2 | hv2
      · -- (0, 0)
        have eu : u = 2 * h + 2 * a := by omega
        have ev : v = 2 * h + 2 * b := by omega
        have hab : a ≤ b := by omega
        have hpu : rangeSum π 0 u = C + a * (6 * h + 1) := eu ▸ hpre2 a (by omega)
        have hpv : rangeSum π 0 (v + 1) = C + b * (6 * h + 1) + π (2 * h + 2 * b) := by
          rw [ev, rangeSum, hpre2 b (by omega)]; simp
        have hpb : π (2 * h + 2 * b) ≤ 4 * h := (hp.1 (2 * h + 2 * b) (by omega)).2
        have hba : L2 ≤ b - a := by
          have heq : (b - a) * (6 * h + 1) + a * (6 * h + 1) = b * (6 * h + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hab]
          exact hba_le (segSum π u v) (by omega) hgt
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        simp only [b2c1, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨a, by omega, b - a - L2, by omega, ?_⟩
        have e1 : a + L2 + (b - a - L2) = b := by omega
        rw [e1, ← eu, ← ev]
      · -- (0, 1) -> EE multiple in Block 2
        have eu : u = 2 * h + 2 * a := by omega
        have ev1 : v + 1 = 2 * h + 2 * (b + 1) := by omega
        have hab : a ≤ b := by omega
        have hpu : rangeSum π 0 u = C + a * (6 * h + 1) := eu ▸ hpre2 a (by omega)
        have hpv : rangeSum π 0 (v + 1) = C + (b + 1) * (6 * h + 1) := ev1 ▸ hpre2 (b + 1) (by omega)
        have hmult : segSum π u v = (b - a + 1) * (6 * h + 1) := by
          have heq : (b - a + 1) * (6 * h + 1) + a * (6 * h + 1) = (b + 1) * (6 * h + 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        refine List.mem_append_left _ ?_
        simp only [b2EE, List.mem_map, List.mem_range]
        exact ⟨b - a, by omega, hmult.symm⟩
      · -- (1, 0)
        have eu : u = 2 * h + 2 * a + 1 := by omega
        have ev : v = 2 * h + 2 * b := by omega
        have hab : a < b := by omega
        have hpu : rangeSum π 0 u = C + a * (6 * h + 1) + π (2 * h + 2 * a) := by
          rw [eu, rangeSum, hpre2 a (by omega)]; simp
        have hpv : rangeSum π 0 (v + 1) = C + b * (6 * h + 1) + π (2 * h + 2 * b) := by
          rw [ev, rangeSum, hpre2 b (by omega)]; simp
        have hpb : π (2 * h + 2 * b) ≤ 4 * h := (hp.1 (2 * h + 2 * b) (by omega)).2
        have hba : L2 ≤ b - a := by
          have heq : (b - a) * (6 * h + 1) + a * (6 * h + 1) = b * (6 * h + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          exact hba_le (segSum π u v) (by omega) hgt
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_)))
        simp only [b2c3, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨a, by omega, b - a - L2, by omega, ?_⟩
        have e1 : a + L2 + (b - a - L2) = b := by omega
        rw [e1, ← eu, ← ev]
      · -- (1, 1)
        have eu : u = 2 * h + 2 * a + 1 := by omega
        have ev : v = 2 * h + 2 * b + 1 := by omega
        have ev1 : v + 1 = 2 * h + 2 * (b + 1) := by omega
        have hab : a ≤ b := by omega
        have hpu : rangeSum π 0 u = C + a * (6 * h + 1) + π (2 * h + 2 * a) := by
          rw [eu, rangeSum, hpre2 a (by omega)]; simp
        have hpv : rangeSum π 0 (v + 1) = C + (b + 1) * (6 * h + 1) := ev1 ▸ hpre2 (b + 1) (by omega)
        have hp2a := hpair2 a ha
        have hpa1 : π (2 * h + 2 * a + 1) ≤ 4 * h := (hp.1 (2 * h + 2 * a + 1) (by omega)).2
        have hba : L2 ≤ b - a := by
          have heq : (b - a + 1) * (6 * h + 1) + a * (6 * h + 1) = (b + 1) * (6 * h + 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          have e1 : (b - a + 1) * (6 * h + 1) = (b - a) * (6 * h + 1) + (6 * h + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          exact hba_le (segSum π u v) (by omega) hgt
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
        simp only [b2c2, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨a, by omega, b - a - L2, by omega, ?_⟩
        have e1 : a + L2 + (b - a - L2) = b := by omega
        rw [e1, ← eu, ← ev]
    · -- Case B: cross-block (u < 2h ≤ v < 4h)
      let a := u / 2
      let v' := v - 2 * h
      let b := v' / 2
      have ha : a < h := by omega
      have hb : b < h := by omega
      have hpu_ge : a * (2 * h + 1) ≤ rangeSum π 0 u := by
        have h1 := pre_mono π (2 * a) (u - 2 * a)
        have e : 2 * a + (u - 2 * a) = u := by omega
        rw [e, hpre1 a (by omega)] at h1; exact h1
      have hpv_le : rangeSum π 0 (v + 1) ≤ C + (b + 1) * (6 * h + 1) := by
        have h1 := pre_mono π (v + 1) (2 * h + 2 * (b + 1) - (v + 1))
        have e : v + 1 + (2 * h + 2 * (b + 1) - (v + 1)) = 2 * h + 2 * (b + 1) := by omega
        rw [e, hpre2 (b + 1) (by omega)] at h1; exact h1
      have ha_lt : a < 3 * (b + 1) := by
        by_cases hge : 3 * (b + 1) ≤ a
        · have h1 : (3 * (b + 1)) * (2 * h + 1) ≤ a * (2 * h + 1) := Nat.mul_le_mul_right _ hge
          have e1 : (3 * (b + 1)) * (2 * h + 1) = (b + 1) * (6 * h + 3) := by
            rw [Nat.mul_comm 3 (b + 1), Nat.mul_assoc]
            congr 1; omega
          have h2 : (b + 1) * (6 * h + 1) ≤ (b + 1) * (6 * h + 3) := Nat.mul_le_mul_left _ (by omega)
          omega
        · omega
      have ha_min : a < min h (3 * (b + 1)) := by omega
      rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v' with hv2 | hv2
      · have eu : u = 2 * a := by omega
        have ev : v = 2 * h + 2 * b := by omega
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ ?_))))
        simp only [cross00, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨b, hb, a, ha_min, by rw [← eu, ← ev]⟩
      · have eu : u = 2 * a := by omega
        have ev : v = 2 * h + 2 * b + 1 := by omega
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_)))))
        simp only [cross01, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨b, hb, a, ha_min, by rw [← eu, ← ev]⟩
      · have eu : u = 2 * a + 1 := by omega
        have ev : v = 2 * h + 2 * b := by omega
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))))))
        simp only [cross10, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨b, hb, a, ha_min, by rw [← eu, ← ev]⟩
      · have eu : u = 2 * a + 1 := by omega
        have ev : v = 2 * h + 2 * b + 1 := by omega
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))))))
        simp only [cross11, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨b, hb, a, ha_min, by rw [← eu, ← ev]⟩
  have hS := split_at_thresh (4 * h) C π hpos tailL hcov
  have hlen_ee : b2EE.length = h := by simp [b2EE]
  have hlen_c1 : b2c1.length = triSum (h - L2) := by
    simp only [b2c1, length_flatMap_range, List.length_map, List.length_range]; rfl
  have hlen_c2 : b2c2.length = triSum (h - L2) := by
    simp only [b2c2, length_flatMap_range, List.length_map, List.length_range]; rfl
  have hlen_c3 : b2c3.length = triSum (h - L2) := by
    simp only [b2c3, length_flatMap_range, List.length_map, List.length_range]; rfl
  let cp := sumTo (fun b => min h (3 * (b + 1))) h
  have hlen_cr : cross00.length = cp ∧ cross01.length = cp ∧ cross10.length = cp ∧ cross11.length = cp := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [cross00, cross01, cross10, cross11, cp, length_flatMap_range, List.length_map, List.length_range]
  have hlen_tail : tailL.length = h + 3 * triSum (h - L2) + 4 * cp := by
    simp only [tailL, List.length_append, hlen_ee, hlen_c1, hlen_c2, hlen_c3,
      hlen_cr.1, hlen_cr.2.1, hlen_cr.2.2.1, hlen_cr.2.2.2]
    omega
  rw [hlen_tail] at hS
  -- Bound cp by splitting at L2
  have hcp_le : 2 * cp ≤ 3 * (L2 * (L2 + 1)) + 2 * ((h - L2) * h) := by
    have eSplit : h = L2 + (h - L2) := by omega
    have hs1 : cp = sumTo (fun b => min h (3 * (b + 1))) L2 +
        sumTo (fun t => min h (3 * (L2 + t + 1))) (h - L2) := by
      unfold cp
      conv => lhs; arg 2; rw [eSplit]
      rw [sumTo_split]
    have hpart1 : sumTo (fun b => min h (3 * (b + 1))) L2 ≤ 3 * sumTo (fun b => b + 1) L2 := by
      rw [← sumTo_mul_left]
      exact sumTo_le_of_le _ _ L2 (fun b _ => Nat.min_le_right _ _)
    have hsum1 : 2 * sumTo (fun b => b + 1) L2 = L2 * (L2 + 1) := by
      have hadd : sumTo (fun b => b + 1) L2 = sumTo (fun b => b) L2 + sumTo (fun _ => 1) L2 :=
        sumTo_add (fun b => b) (fun _ => 1) L2
      have h1 := two_mul_sumId L2
      have h2 := sumTo_const 1 L2
      have e : L2 * (L2 + 1) = L2 * L2 + L2 := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hpart2 : sumTo (fun t => min h (3 * (L2 + t + 1))) (h - L2) ≤ (h - L2) * h := by
      rw [← sumTo_const h (h - L2)]
      exact sumTo_le_of_le _ _ (h - L2) (fun _ _ => Nat.min_le_left _ _)
    omega
  -- Eliminate division cleanly: h = 3 * L2 + r with r ≤ 2
  let r := h % 3
  have hh_eq : h = 3 * L2 + r := by omega
  have hr : r ≤ 2 := by omega
  have hhl : h - L2 = 2 * L2 + r := by omega
  have htri := two_mul_triSum (h - L2)
  rw [hhl] at hS htri hcp_le
  have eTri : (2 * L2 + r) * (2 * L2 + r + 1) = 4 * (L2 * L2) + 4 * (L2 * r) + r * r + 2 * L2 + r := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have e1 : 2 * L2 * (2 * L2) = 4 * (L2 * L2) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 2 L2, ← Nat.mul_assoc]
    have e2 : 2 * L2 * r = 2 * (L2 * r) := by rw [Nat.mul_assoc]
    have e3 : r * (2 * L2) = 2 * (L2 * r) := by rw [Nat.mul_comm r, Nat.mul_assoc]
    omega
  have eL21 : L2 * (L2 + 1) = L2 * L2 + L2 := by rw [Nat.mul_add, Nat.mul_one]
  have eProd : (2 * L2 + r) * h = 6 * (L2 * L2) + 5 * (L2 * r) + r * r := by
    rw [hh_eq]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : 2 * L2 * (3 * L2) = 6 * (L2 * L2) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 3 L2, ← Nat.mul_assoc]
    have e2 : 2 * L2 * r = 2 * (L2 * r) := by rw [Nat.mul_assoc]
    have e3 : r * (3 * L2) = 3 * (L2 * r) := by rw [Nat.mul_comm r, Nat.mul_assoc]
    omega
  have eC : C = 18 * (L2 * L2) + 12 * (L2 * r) + 2 * (r * r) + 3 * L2 + r := by
    show h * (2 * h + 1) = _
    rw [hh_eq]
    have h2 : 2 * (3 * L2 + r) + 1 = 6 * L2 + 2 * r + 1 := by omega
    rw [h2]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have e1 : 3 * L2 * (6 * L2) = 18 * (L2 * L2) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 6 L2, ← Nat.mul_assoc]
    have e2 : 3 * L2 * (2 * r) = 6 * (L2 * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 2 r, ← Nat.mul_assoc]
    have e3 : r * (6 * L2) = 6 * (L2 * r) := by rw [Nat.mul_comm r, Nat.mul_assoc]
    have e4 : r * (2 * r) = 2 * (r * r) := by rw [Nat.mul_left_comm]
    omega
  have eN2 : (4 * h) * (4 * h) = 144 * (L2 * L2) + 96 * (L2 * r) + 16 * (r * r) := by
    rw [hh_eq]
    have h4 : 4 * (3 * L2 + r) = 12 * L2 + 4 * r := by omega
    rw [h4]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : 12 * L2 * (12 * L2) = 144 * (L2 * L2) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 12 L2, ← Nat.mul_assoc]
    have e2 : 12 * L2 * (4 * r) = 48 * (L2 * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm L2 4 r, ← Nat.mul_assoc]
    have e3 : 4 * r * (12 * L2) = 48 * (L2 * r) := by
      rw [Nat.mul_comm (4 * r), Nat.mul_assoc, Nat.mul_left_comm L2 4 r, ← Nat.mul_assoc]
    have e4 : 4 * r * (4 * r) = 16 * (r * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm r 4 r, ← Nat.mul_assoc]
    omega
  have hr_cases : 4 * (L2 * r) ≤ 8 * L2 ∧ r * r ≤ 4 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with h0 | h1 | h2
    · simp [h0]
    · simp [h1]; omega
    · simp [h2]; omega
  rw [eC] at hS
  rw [eTri] at htri
  rw [eL21, eProd] at hcp_le
  rw [eN2]
  omega

/-! ## 4. 5:3 Paired Geometries (`E ‖ O_flat`): Exact Base-n Identity and 19/48, 3/8, 25/64 Ceilings -/

theorem sum_map_pred (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Any `Nodup` list of positive naturals of length `k` satisfies `k * (k + 1) ≤ 2 * l.sum`. -/
theorem sum_pos_nodup_ge (l : List Nat) (hnd : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x) :
    l.length * (l.length + 1) ≤ 2 * l.sum := by
  cases l with
  | nil => simp
  | cons a xs =>
    have hne : (a :: xs).length ≥ 1 := by simp
    have hsum_pos : (a :: xs).sum ≥ 1 := by
      have := hpos a List.mem_cons_self
      simp only [List.sum_cons]; omega
    by_cases h1 : 1 ∈ (a :: xs)
    · let l' := (a :: xs).erase 1
      have hp := List.perm_cons_erase h1
      have hnd' : l'.Nodup := List.Nodup.erase 1 hnd
      have hsum' : l'.sum + 1 = (a :: xs).sum := by
        have h1p : (a :: xs).sum = (1 :: l').sum := List.Perm.sum_nat hp
        have h1c : (1 :: l').sum = 1 + l'.sum := List.sum_cons
        omega
      have hlen' : l'.length + 1 = (a :: xs).length := length_erase_lt h1
      have hge2 : ∀ x ∈ l', 2 ≤ x := by
        intro x hx
        have hxm : x ∈ (a :: xs) := List.mem_of_mem_erase hx
        have hx1 : 1 ≤ x := hpos x hxm
        have hne1 : x ≠ 1 := by
          intro e; subst e
          have hc := (List.Perm.nodup_iff hp).mp hnd
          exact (List.nodup_cons.mp hc).1 hx
        omega
      let l'' := l'.map (· - 1)
      have hnd'' : l''.Nodup := nodup_map_on (· - 1) l' hnd' (fun x hx y hy e => by
        have := hge2 x hx; have := hge2 y hy; omega)
      have hpos'' : ∀ y ∈ l'', 1 ≤ y := by
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have := hge2 x hx; omega
      have hsum'' : l''.sum + l'.length = l'.sum :=
        sum_map_pred l' (fun x hx => by have := hge2 x hx; omega)
      have hlt : l''.sum < (a :: xs).sum := by omega
      have ih := sum_pos_nodup_ge l'' hnd'' hpos''
      have hlen'' : l''.length = l'.length := List.length_map _
      rw [hlen''] at ih
      have e : (l'.length + 1) * (l'.length + 1 + 1) = l'.length * (l'.length + 1) + 2 * (l'.length + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [← hlen', e]
      omega
    · have hge2 : ∀ x ∈ (a :: xs), 2 ≤ x := by
        intro x hx
        have hx1 := hpos x hx
        have hne1 : x ≠ 1 := fun e => h1 (e ▸ hx)
        omega
      let l'' := (a :: xs).map (· - 1)
      have hnd'' : l''.Nodup := nodup_map_on (· - 1) (a :: xs) hnd (fun x hx y hy e => by
        have := hge2 x hx; have := hge2 y hy; omega)
      have hpos'' : ∀ y ∈ l'', 1 ≤ y := by
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have := hge2 x hx; omega
      have hsum'' : l''.sum + (a :: xs).length = (a :: xs).sum := sum_map_pred (a :: xs) hpos
      have hlt : l''.sum < (a :: xs).sum := by omega
      have ih := sum_pos_nodup_ge l'' hnd'' hpos''
      have hlen'' : l''.length = (a :: xs).length := List.length_map _
      rw [hlen''] at ih
      omega
termination_by l.sum

theorem two_mul_sum_div2 (l : List Nat) (he : ∀ x ∈ l, x % 2 = 0) :
    2 * (l.map (· / 2)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha := he a List.mem_cons_self
    have hxs := ih (fun x hx => he x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Any `Nodup` list of positive even naturals of length `k` satisfies `k * (k + 1) ≤ l.sum`. -/
theorem sum_even_nodup_ge (l : List Nat) (hnd : l.Nodup)
    (heven : ∀ x ∈ l, 1 ≤ x ∧ x % 2 = 0) :
    l.length * (l.length + 1) ≤ l.sum := by
  let l2 := l.map (· / 2)
  have hnd2 : l2.Nodup := nodup_map_on (· / 2) l hnd (fun x hx y hy e => by
    have := heven x hx; have := heven y hy; omega)
  have hpos2 : ∀ y ∈ l2, 1 ≤ y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := heven x hx; omega
  have hsum2 : 2 * l2.sum = l.sum := two_mul_sum_div2 l (fun x hx => (heven x hx).2)
  have hge := sum_pos_nodup_ge l2 hnd2 hpos2
  have hlen2 : l2.length = l.length := List.length_map _
  rw [hlen2, hsum2] at hge
  exact hge

/-- For any `E ‖ O_flat` permutation, `rangeSum π 0 x ≥ x * (x + 1)` for all `x ≤ 2h`. -/
theorem eo_flat_pre_even_ge (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0) (x : Nat) (hx : x ≤ 2 * h) :
    x * (x + 1) ≤ rangeSum π 0 x := by
  rw [rangeSum_eq_sum]
  have hnd : ((List.range x).map π).Nodup :=
    nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb
      exact hp.2.1 a b (by omega) (by omega) e)
  have hge := sum_even_nodup_ge ((List.range x).map π) hnd (by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [List.mem_range] at hi
    exact ⟨(hp.1 i (by omega)).1, heven i (by omega)⟩)
  simp only [List.length_map, List.length_range] at hge
  exact hge

theorem sum_x_succ_closed (N : Nat) :
    3 * sumTo (fun x => x * (x + 1)) N + N = N * (N * N) := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo]
    have e1 : (N + 1) * ((N + 1) * (N + 1)) = N * (N * N) + 3 * (N * N) + 3 * N + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have h1 : N * (N + N) = 2 * (N * N) := by rw [Nat.mul_add]; omega
      omega
    have e2 : N * (N + 1) = N * N + N := by rw [Nat.mul_add, Nat.mul_one]
    rw [e1, e2] at *
    omega

/-- Minimum quotient `P(u) / (4h)` over `u < N` with `P(u) % (4h) = r`, capped at `h`. -/
def minDivAux (h : Nat) (π : Nat → Nat) (r : Nat) : Nat → Nat
  | 0 => h
  | u + 1 =>
    let prev := minDivAux h π r u
    if rangeSum π 0 u % (4 * h) = r then min prev (rangeSum π 0 u / (4 * h)) else prev

def minDiv (h : Nat) (π : Nat → Nat) (r : Nat) : Nat := minDivAux h π r (2 * h)

theorem minDivAux_le_h (h : Nat) (π : Nat → Nat) (r : Nat) : ∀ N, minDivAux h π r N ≤ h
  | 0 => Nat.le_refl h
  | u + 1 => by
    simp only [minDivAux]
    split
    · exact Nat.le_trans (Nat.min_le_left _ _) (minDivAux_le_h h π r u)
    · exact minDivAux_le_h h π r u

theorem minDivAux_le_of_eq (h : Nat) (π : Nat → Nat) (r : Nat) :
    ∀ N u, u < N → rangeSum π 0 u % (4 * h) = r → minDivAux h π r N ≤ rangeSum π 0 u / (4 * h)
  | 0, _, hu, _ => by omega
  | k + 1, u, hu, hmod => by
    simp only [minDivAux]
    by_cases huk : u = k
    · subst huk
      simp only [hmod, ↓reduceIte]
      exact Nat.min_le_right _ _
    · have ih := minDivAux_le_of_eq h π r k u (by omega) hmod
      split
      · exact Nat.le_trans (Nat.min_le_left _ _) ih
      · exact ih

theorem eo_flat_TE_eq (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    rangeSum π 0 (2 * h) = 4 * (h * h) + 2 * h := by
  have hge := eo_flat_pre_even_ge h π hp heven (2 * h) (Nat.le_refl _)
  have hO : rangeSum π (2 * h) (2 * h) = 4 * (h * h) := by
    have := rangeSum_two_step π (2 * h) (4 * h) h hpairO h (Nat.le_refl h)
    rw [this, Nat.mul_left_comm]
  have htot := total_le (4 * h) π hp
  have hadd := rangeSum_add π 0 (2 * h) (2 * h)
  have e4 : 2 * h + 2 * h = 4 * h := by omega
  simp only [Nat.zero_add] at hadd
  rw [e4, hO] at hadd
  have e1 : (2 * h) * (2 * h + 1) = 4 * (h * h) + 2 * h := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
  have e2 : (4 * h) * (4 * h + 1) = 16 * (h * h) + 4 * h := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
  rw [e1] at hge
  rw [e2] at htot
  omega

theorem eo_flat_pre_even_parity (h : Nat) (π : Nat → Nat)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0) :
    ∀ u, u ≤ 2 * h → rangeSum π 0 u % 2 = 0 := by
  intro u
  induction u with
  | zero => intro _; simp [rangeSum]
  | succ u ih =>
    intro hu
    simp only [rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := heven u (by omega)
    omega

theorem eo_flat_pre_O_parity (h : Nat) (π : Nat → Nat)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1) :
    ∀ t, t ≤ 2 * h → rangeSum π 0 (2 * h + t) % 2 = t % 2 := by
  intro t
  induction t with
  | zero => intro _; simpa using eo_flat_pre_even_parity h π heven (2 * h) (Nat.le_refl _)
  | succ t ih =>
    intro ht
    have e : 2 * h + (t + 1) = (2 * h + t) + 1 := by omega
    rw [e, rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := hodd (2 * h + t) (by omega) (by omega)
    omega

/-- Exact count of odd-sum runs in `E ‖ O_flat`: `(3h + 1) * h = 3h² + h`. -/
theorem eo_flat_odd_runs (h : Nat) (π : Nat → Nat)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1) :
    (allConsecSums (4 * h) π).countP (fun s => s % 2 == 1) = (3 * h + 1) * h := by
  rw [oddRuns_master]
  have hz1 : cls π 1 (4 * h + 1) = h := by
    unfold cls
    have eSplit : 4 * h + 1 = 2 * h + (2 * h + 1) := by omega
    rw [eSplit, sumTo_split]
    have hpart1 : sumTo (fun j => if rangeSum π 0 j % 2 = 1 then 1 else 0) (2 * h) = 0 := by
      have : sumTo (fun j => if rangeSum π 0 j % 2 = 1 then 1 else 0) (2 * h) =
          sumTo (fun _ => 0) (2 * h) :=
        sumTo_ext _ _ (2 * h) (fun j hj => by
          have := eo_flat_pre_even_parity h π heven j (by omega); simp [this])
      rw [this, sumTo_const]; omega
    have hpart2 : sumTo (fun t => if rangeSum π 0 (2 * h + t) % 2 = 1 then 1 else 0) (2 * h + 1) = h := by
      have : sumTo (fun t => if rangeSum π 0 (2 * h + t) % 2 = 1 then 1 else 0) (2 * h + 1) =
          sumTo (fun t => t % 2) (2 * h + 1) :=
        sumTo_ext _ _ (2 * h + 1) (fun t ht => by
          have := eo_flat_pre_O_parity h π heven hodd t (by omega)
          rw [this]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;> simp [h0])
      rw [this]
      clear this hpart1 eSplit heven hodd π
      induction h with
      | zero => simp [sumTo]
      | succ k ih =>
        have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [e, sumTo, sumTo, ih]
        omega
    omega
  have hz0 := cls_sum π (4 * h + 1)
  have hz0_eq : cls π 0 (4 * h + 1) = 3 * h + 1 := by omega
  rw [hz0_eq, hz1]

/-- Exact base-`n` decomposition for `E ‖ O_flat`: every even sum `s > T_E` is `T_E + k*(4h) - P(u)`
    with `u < 2h`, `1 ≤ k ≤ h`, and `P(u) / (4h) < k`. -/
theorem eo_flat_even_hi_form (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h)
    (s : Nat) (hs : s ∈ allConsecSums (4 * h) π) (hse : s % 2 = 0)
    (hgt : rangeSum π 0 (2 * h) < s) :
    ∃ u k, u < 2 * h ∧ 1 ≤ k ∧ k ≤ h ∧ rangeSum π 0 u / (4 * h) < k ∧
      s = rangeSum π 0 (2 * h) + k * (4 * h) - rangeSum π 0 u := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (4 * h) π s hs
  let v := u + d
  have huv : u ≤ v := by omega
  have hv : v < 4 * h := by omega
  have hseg := segSum_eq_sub π u v huv
  have hgt' : rangeSum π 0 (2 * h) < segSum π u v := hgt
  have hse' : segSum π u v % 2 = 0 := hse
  have hTE := eo_flat_TE_eq h π hp heven hpairO
  -- v must be ≥ 2h (otherwise sum ≤ P(2h) = T_E)
  have hv2h : 2 * h ≤ v := by
    by_cases hlt : v < 2 * h
    · have hle := pre_mono π (v + 1) (2 * h - (v + 1))
      have e : v + 1 + (2 * h - (v + 1)) = 2 * h := by omega
      rw [e] at hle; omega
    · omega
  -- u must be < 2h (otherwise sum ≤ sum of O_flat = 4h² < T_E)
  have hu2h : u < 2 * h := by
    by_cases hge : 2 * h ≤ u
    · have hO : rangeSum π (2 * h) (2 * h) = 4 * (h * h) := by
        have := rangeSum_two_step π (2 * h) (4 * h) h hpairO h (Nat.le_refl h)
        rw [this, Nat.mul_left_comm]
      have h1 := pre_mono π (2 * h) (u - 2 * h)
      have e1 : 2 * h + (u - 2 * h) = u := by omega
      rw [e1] at h1
      have h2 := pre_mono π (v + 1) (4 * h - (v + 1))
      have e2 : v + 1 + (4 * h - (v + 1)) = 4 * h := by omega
      rw [e2] at h2
      have hadd := rangeSum_add π 0 (2 * h) (2 * h)
      have e4 : 2 * h + 2 * h = 4 * h := by omega
      simp only [Nat.zero_add] at hadd
      rw [e4, hO] at hadd
      omega
    · omega
  -- Parity: P(u) is even, segSum is even => P(v + 1) is even => v + 1 = 2h + 2k!
  have hpu_even : rangeSum π 0 u % 2 = 0 := eo_flat_pre_even_parity h π heven u (by omega)
  let t := v + 1 - 2 * h
  have ht_pos : 1 ≤ t ∧ t ≤ 2 * h := by omega
  have hpv_par : rangeSum π 0 (2 * h + t) % 2 = t % 2 :=
    eo_flat_pre_O_parity h π heven hodd t ht_pos.2
  have ev1 : 2 * h + t = v + 1 := by omega
  rw [ev1] at hpv_par
  have ht_even : t % 2 = 0 := by omega
  let k := t / 2
  have hk : 1 ≤ k ∧ k ≤ h ∧ v + 1 = 2 * h + 2 * k := by omega
  have hpv_val : rangeSum π 0 (v + 1) = rangeSum π 0 (2 * h) + k * (4 * h) := by
    rw [hk.2.2, rangeSum_add, Nat.zero_add]
    have := rangeSum_two_step π (2 * h) (4 * h) h hpairO k hk.2.1
    rw [this]
  have hdiv_lt : rangeSum π 0 u / (4 * h) < k := by
    have hdm := Nat.div_add_mod (rangeSum π 0 u) (4 * h)
    have hgt_pu : rangeSum π 0 u < k * (4 * h) := by omega
    by_cases hle : k ≤ rangeSum π 0 u / (4 * h)
    · have hm : k * (4 * h) ≤ (rangeSum π 0 u / (4 * h)) * (4 * h) := Nat.mul_le_mul_right _ hle
      have ec : 4 * h * (rangeSum π 0 u / (4 * h)) = (rangeSum π 0 u / (4 * h)) * (4 * h) :=
        Nat.mul_comm _ _
      omega
    · omega
  refine ⟨u, k, hu2h, hk.1, hk.2.1, hdiv_lt, ?_⟩
  show segSum π u v = rangeSum π 0 (2 * h) + k * (4 * h) - rangeSum π 0 u
  omega

/-- Three-bucket decomposition for ANY `E ‖ O_flat`: if `hiList` covers all even sums `> T_E`,
    then `S(π) ≤ (3h + 1)*h + (2h² + h) + hiList.length`. -/
theorem eo_flat_three_bucket (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h)
    (hiList : List Nat)
    (hcover : ∀ s, s ∈ allConsecSums (4 * h) π → s % 2 = 0 → rangeSum π 0 (2 * h) < s → s ∈ hiList) :
    distinctSumCount (4 * h) π ≤ (3 * h + 1) * h + (2 * (h * h) + h) + hiList.length := by
  have hpos : ∀ i, i < 4 * h → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  let U := (allConsecSums (4 * h) π).eraseDups
  have hnd : U.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ U, x ∈ allConsecSums (4 * h) π := fun x hx => List.mem_eraseDups.mp hx
  have hTE := eo_flat_TE_eq h π hp heven hpairO
  -- Split U into odd vs even
  have hsplit1 := List.length_eq_countP_add_countP (fun s => s % 2 == 1) (l := U)
  have hodd_le : U.countP (fun s => s % 2 == 1) ≤ (3 * h + 1) * h := by
    rw [← eo_flat_odd_runs h π heven hodd, List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd) (fun x hx => by
      rw [List.mem_filter] at hx ⊢; exact ⟨hmem x hx.1, hx.2⟩)
  -- Split even elements of U at T_E
  let Ueven := U.filter (fun a => decide ¬(a % 2 == 1) = true)
  have hnd_e : Ueven.Nodup := List.Nodup.sublist List.filter_sublist hnd
  have hsplit2 := List.length_eq_countP_add_countP (fun s => decide (s ≤ rangeSum π 0 (2 * h))) (l := Ueven)
  have heven_lo : Ueven.countP (fun s => decide (s ≤ rangeSum π 0 (2 * h))) ≤ 2 * (h * h) + h := by
    rw [List.countP_eq_length_filter]
    have hle := length_le_of_nodup_subset (l₂ := evensUpTo (rangeSum π 0 (2 * h)))
      (l₁ := Ueven.filter (fun s => decide (s ≤ rangeSum π 0 (2 * h))))
      (List.Nodup.sublist List.filter_sublist hnd_e) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hxe : x ∈ Ueven := hx.1
        rw [List.mem_filter] at hxe
        obtain ⟨b1, _⟩ := sum_bounds (4 * h) π hpos x (hmem x hxe.1)
        have hle_TE : x ≤ rangeSum π 0 (2 * h) := of_decide_eq_true hx.2
        have hpar : x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact h0
          · have := hxe.2; simp [h1] at this
        exact mem_evensUpTo _ x b1 hle_TE hpar)
    have hlen : (evensUpTo (rangeSum π 0 (2 * h))).length = 2 * (h * h) + h := by
      simp only [evensUpTo, List.length_map, List.length_range, hTE]; omega
    omega
  have heven_hi : Ueven.countP (fun a => decide ¬(decide (a ≤ rangeSum π 0 (2 * h)) = true)) ≤ hiList.length := by
    rw [List.countP_eq_length_filter]
    exact length_le_of_nodup_subset (l₂ := hiList)
      (l₁ := Ueven.filter (fun a => decide ¬(decide (a ≤ rangeSum π 0 (2 * h)) = true)))
      (List.Nodup.sublist List.filter_sublist hnd_e) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hxe : x ∈ Ueven := hx.1
        rw [List.mem_filter] at hxe
        have hpar : x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact h0
          · have := hxe.2; simp [h1] at this
        have hgt : rangeSum π 0 (2 * h) < x := by
          have hn : ¬(x ≤ rangeSum π 0 (2 * h)) := by
            intro hle
            have ht : decide (x ≤ rangeSum π 0 (2 * h)) = true := decide_eq_true hle
            have := hx.2; simp [ht] at this
          omega
        exact hcover x (hmem x hxe.1) hpar hgt)
  have heven_len : U.countP (fun a => decide ¬(a % 2 == 1) = true) = Ueven.length :=
    List.countP_eq_length_filter
  unfold distinctSumCount
  show U.length ≤ _
  omega

/-- **Theorem 3 (Exact base-`n` residue-deduplicated upper-half bound for `E ‖ O_flat`).**
    Every duplicate residue `P(u₁) ≡ P(u₂) (mod 4h)` loses the larger-quotient ray completely:
    `S(π) ≤ (3h + 1)*h + (2h² + h) + ∑_{j < 2h} (h - minDiv h π (2j))`. -/
theorem eo_flat_res_dedup (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    distinctSumCount (4 * h) π ≤
      (3 * h + 1) * h + (2 * (h * h) + h) + sumTo (fun j => h - minDiv h π (2 * j)) (2 * h) := by
  let TE := rangeSum π 0 (2 * h)
  let resList : List Nat := (List.range (2 * h)).flatMap fun j =>
    (List.range (h - minDiv h π (2 * j))).map fun t => TE + (t + 1) * (4 * h) - 2 * j
  have hcov : ∀ s, s ∈ allConsecSums (4 * h) π → s % 2 = 0 → TE < s → s ∈ resList := by
    intro s hs hse hgt
    obtain ⟨u, k, hu, hk1, hkh, hdiv_lt, rfl⟩ := eo_flat_even_hi_form h hh π hp heven hodd hpairO s hs hse hgt
    have hpu_even : rangeSum π 0 u % 2 = 0 := eo_flat_pre_even_parity h π heven u (by omega)
    let r := rangeSum π 0 u % (4 * h)
    have hr_even : r % 2 = 0 := by
      have hdm : 2 * (2 * h * (rangeSum π 0 u / (4 * h))) + r = rangeSum π 0 u := by
        have h1 := Nat.div_add_mod (rangeSum π 0 u) (4 * h)
        have h2 : 4 * h * (rangeSum π 0 u / (4 * h)) = 2 * (2 * h * (rangeSum π 0 u / (4 * h))) := by
          rw [← Nat.mul_assoc 2 (2 * h), ← Nat.mul_assoc 2 2 h]
        change 4 * h * (rangeSum π 0 u / (4 * h)) + r = rangeSum π 0 u at h1
        omega
      omega
    have hr_lt : r < 4 * h := Nat.mod_lt _ (by omega)
    let j := r / 2
    have hj : j < 2 * h ∧ 2 * j = r := by omega
    have hmd : minDiv h π (2 * j) ≤ rangeSum π 0 u / (4 * h) :=
      minDivAux_le_of_eq h π (2 * j) (2 * h) u hu (by rw [hj.2])
    let q := rangeSum π 0 u / (4 * h)
    let t := k - q - 1
    have ht_lt : t < h - minDiv h π (2 * j) := by omega
    simp only [resList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨j, hj.1, t, ht_lt, ?_⟩
    have hdm : 4 * h * q + 2 * j = rangeSum π 0 u := by
      rw [hj.2]; exact Nat.div_add_mod (rangeSum π 0 u) (4 * h)
    have heq : (t + 1) * (4 * h) + 4 * h * q = k * (4 * h) := by
      have e1 : 4 * h * q = q * (4 * h) := Nat.mul_comm _ _
      rw [e1, ← Nat.add_mul]
      congr 1; omega
    have hle_t : 4 * h ≤ (t + 1) * (4 * h) := Nat.le_mul_of_pos_left _ (by omega)
    show rangeSum π 0 (2 * h) + (t + 1) * (4 * h) - 2 * j =
      rangeSum π 0 (2 * h) + k * (4 * h) - rangeSum π 0 u
    omega
  have hlen : resList.length = sumTo (fun j => h - minDiv h π (2 * j)) (2 * h) := by
    simp only [resList, length_flatMap_range, List.length_map, List.length_range]
  rw [← hlen]
  exact eo_flat_three_bucket h π hp heven hodd hpairO resList hcov

/-- Master prefix-sum bound for ANY `E ‖ O_flat`:
    `S(π) ≤ (3h + 1)*h + (2h² + h) + ∑_{u < 2h} (h - P(u) / (4h))`. -/
theorem eo_flat_master (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    distinctSumCount (4 * h) π ≤
      (3 * h + 1) * h + (2 * (h * h) + h) + sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h) := by
  let TE := rangeSum π 0 (2 * h)
  let uList : List Nat := (List.range (2 * h)).flatMap fun u =>
    (List.range (h - rangeSum π 0 u / (4 * h))).map fun t =>
      TE + (rangeSum π 0 u / (4 * h) + t + 1) * (4 * h) - rangeSum π 0 u
  have hcov : ∀ s, s ∈ allConsecSums (4 * h) π → s % 2 = 0 → TE < s → s ∈ uList := by
    intro s hs hse hgt
    obtain ⟨u, k, hu, hk1, hkh, hdiv_lt, rfl⟩ := eo_flat_even_hi_form h hh π hp heven hodd hpairO s hs hse hgt
    simp only [uList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨u, hu, k - rangeSum π 0 u / (4 * h) - 1, by omega, ?_⟩
    have ek : rangeSum π 0 u / (4 * h) + (k - rangeSum π 0 u / (4 * h) - 1) + 1 = k := by omega
    rw [ek]
  have hlen : uList.length = sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h) := by
    simp only [uList, length_flatMap_range, List.length_map, List.length_range]
  rw [← hlen]
  exact eo_flat_three_bucket h π hp heven hodd hpairO uList hcov

/-- Relating `∑ (h - P(u) / (4h))` to `∑ P(u)` via exact integer division when `P(u) ≤ 4h² + 2h`. -/
theorem eo_flat_div_sum_bound (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (hle_TE : ∀ u, u < 2 * h → rangeSum π 0 u ≤ 4 * (h * h) + 2 * h) :
    4 * h * sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h) + sumTo (rangeSum π 0) (2 * h) ≤
      8 * (h * (h * h)) + 8 * (h * h) := by
  rw [← sumTo_mul_left, ← sumTo_add]
  have hpt : ∀ u, u < 2 * h →
      4 * h * (h - rangeSum π 0 u / (4 * h)) + rangeSum π 0 u ≤ 4 * (h * h) + 4 * h := by
    intro u hu
    have hdm := Nat.div_add_mod (rangeSum π 0 u) (4 * h)
    have hmlt : rangeSum π 0 u % (4 * h) < 4 * h := Nat.mod_lt _ (by omega)
    by_cases hle : rangeSum π 0 u / (4 * h) ≤ h
    · have e1 : 4 * h * (h - rangeSum π 0 u / (4 * h)) + 4 * h * (rangeSum π 0 u / (4 * h)) =
          4 * h * h := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have e2 : 4 * h * h = 4 * (h * h) := Nat.mul_assoc 4 h h
      omega
    · have hsub : h - rangeSum π 0 u / (4 * h) = 0 := by omega
      have hpu := hle_TE u hu
      rw [hsub, Nat.mul_zero, Nat.zero_add]
      omega
  have hsum := sumTo_le_of_le _ (fun _ => 4 * (h * h) + 4 * h) (2 * h) hpt
  rw [sumTo_const] at hsum
  have e : (2 * h) * (4 * (h * h) + 4 * h) = 8 * (h * (h * h)) + 8 * (h * h) := by
    rw [Nat.mul_add]
    have e1 : 2 * h * (4 * (h * h)) = 8 * (h * (h * h)) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
    have e2 : 2 * h * (4 * h) = 8 * (h * h) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
    omega
  rw [e] at hsum
  exact hsum

theorem eo_flat_pre_le_TE (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h)
    (u : Nat) (hu : u < 2 * h) : rangeSum π 0 u ≤ 4 * (h * h) + 2 * h := by
  have h1 := pre_mono π u (2 * h - u)
  have e : u + (2 * h - u) = 2 * h := by omega
  rw [e, eo_flat_TE_eq h π hp heven hpairO] at h1
  exact h1

/-- **Theorem 4 (Universal 5:3 paired ceiling: 19/48 for EVERY `E ‖ O_flat`, arbitrary `E`).**
    For ANY permutation `π` of `{1, …, 4h}` with all evens first (in ANY order: any K, curved,
    or arbitrary) followed by odd pairs summing to `4h`:
    `48 * S(π) ≤ 19 n² + 48 n + 8`, so `S(π)/n² ≤ 19/48 = 0.395833 + O(1/n)`. -/
theorem eo_flat_19_48 (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    48 * distinctSumCount (4 * h) π ≤ 19 * ((4 * h) * (4 * h)) + 48 * (4 * h) + 8 := by
  cases h with
  | zero => simp [distinctSumCount, allConsecSums]
  | succ h' =>
    let h := h' + 1
    have hh : 1 ≤ h := by omega
    have hM := eo_flat_master h hh π hp heven hodd hpairO
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp heven hpairO)
    have hSumGe : sumTo (fun x => x * (x + 1)) (2 * h) ≤ sumTo (rangeSum π 0) (2 * h) :=
      sumTo_le_of_le _ _ (2 * h) (fun x hx => eo_flat_pre_even_ge h π hp heven x (by omega))
    have hClosed := sum_x_succ_closed (2 * h)
    have eCube : (2 * h) * ((2 * h) * (2 * h)) = 8 * (h * (h * h)) := by
      have e1 : (2 * h) * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
      rw [e1, Nat.mul_assoc, Nat.mul_left_comm h 4, ← Nat.mul_assoc]
    rw [eCube] at hClosed
    let Q := sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h)
    have h12Q : 12 * (h * Q) ≤ 16 * (h * (h * h)) + 24 * (h * h) + 2 * h := by
      have e1 : 4 * h * Q = 4 * (h * Q) := Nat.mul_assoc 4 h Q
      show 12 * (h * Q) ≤ _
      have hD' : 4 * (h * Q) + sumTo (rangeSum π 0) (2 * h) ≤ 8 * (h * (h * h)) + 8 * (h * h) := by
        simpa [Q, e1] using hD
      omega
    have hQ_le : 12 * Q ≤ 16 * (h * h) + 24 * h + 2 := by
      have hmul : h * (12 * Q) ≤ h * (16 * (h * h) + 24 * h + 2) := by
        have e1 : h * (12 * Q) = 12 * (h * Q) := Nat.mul_left_comm h 12 Q
        have e2 : h * (16 * (h * h) + 24 * h + 2) = 16 * (h * (h * h)) + 24 * (h * h) + 2 * h := by
          simp only [Nat.mul_add]
          have a1 : h * (16 * (h * h)) = 16 * (h * (h * h)) := Nat.mul_left_comm h 16 (h * h)
          have a2 : h * (24 * h) = 24 * (h * h) := Nat.mul_left_comm h 24 h
          have a3 : h * 2 = 2 * h := Nat.mul_comm h 2
          omega
        rw [e1, e2]
        exact h12Q
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < h)
    have eO : (3 * h + 1) * h = 3 * (h * h) + h := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have eN2 : (4 * h) * (4 * h) = 16 * (h * h) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
    rw [eO] at hM
    change distinctSumCount (4 * h) π ≤ 3 * (h * h) + h + (2 * (h * h) + h) + Q at hM
    show 48 * distinctSumCount (4 * h) π ≤ 19 * ((4 * h) * (4 * h)) + 48 * (4 * h) + 8
    rw [eN2]
    omega

/-- Helper: lower bound on `∑_{u < 2m} P(start + u)` when `m` consecutive pairs sum to `C`. -/
theorem sum_pairs_block_ge (π : Nat → Nat) (start m base C : Nat)
    (hbase : rangeSum π 0 start = base)
    (hpair : ∀ k, k < m → π (start + 2 * k) + π (start + 2 * k + 1) = C) :
    2 * m * base + m * m * C ≤ sumTo (fun t => rangeSum π 0 (start + t)) (2 * m) + m * C := by
  have hpre : ∀ k, k ≤ m → rangeSum π 0 (start + 2 * k) = base + k * C := by
    intro k hk
    rw [rangeSum_add, Nat.zero_add, hbase]
    rw [rangeSum_two_step π start C m hpair k hk]
  have hstep : ∀ k, k ≤ m →
      2 * k * base + 2 * sumTo (fun a => a * C) k ≤ sumTo (fun t => rangeSum π 0 (start + t)) (2 * k) := by
    intro k
    induction k with
    | zero => intro _; simp [sumTo]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      conv => rhs; rw [e]
      simp only [sumTo]
      have h0 : rangeSum π 0 (start + 2 * k) = base + k * C := hpre k (by omega)
      have h1 : base + k * C ≤ rangeSum π 0 (start + (2 * k + 1)) := by
        have hm := pre_mono π (start + 2 * k) 1
        have ea : start + 2 * k + 1 = start + (2 * k + 1) := by omega
        rw [ea, h0] at hm; exact hm
      have eb : 2 * (k + 1) * base = 2 * k * base + 2 * base := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
  have hfinal := hstep m (Nat.le_refl m)
  have hsumC : 2 * sumTo (fun a => a * C) m + m * C = m * m * C := by
    have hmul : sumTo (fun a => a * C) m = C * sumTo (fun a => a) m := by
      rw [← sumTo_mul_left]
      exact sumTo_ext _ _ m (fun a _ => Nat.mul_comm a C)
    rw [hmul]
    have hi := two_mul_sumId m
    have e1 : 2 * (C * sumTo (fun a => a) m) = C * (2 * sumTo (fun a => a) m) := Nat.mul_left_comm 2 C _
    have e2 : C * (2 * sumTo (fun a => a) m) + C * m = C * (m * m) := by
      rw [← Nat.mul_add, hi]
    have e3 : C * m = m * C := Nat.mul_comm C m
    have e4 : C * (m * m) = m * m * C := Nat.mul_comm C (m * m)
    omega
  omega

/-- **Theorem 5 (5:3 Flat `E_flat ‖ O_flat` ceiling: 3/8 directly on `distinctSumCount`).**
    `8 * S(π) ≤ 3 n² + 20 n + 8` (`S/n² ≤ 3/8 = 0.375 + O(1/n)`). -/
theorem eo_flat_one_step_3_8 (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairE : ∀ k, k < h → π (2 * k) + π (2 * k + 1) = 4 * h + 2)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    8 * distinctSumCount (4 * h) π ≤ 3 * ((4 * h) * (4 * h)) + 20 * (4 * h) + 8 := by
  cases h with
  | zero => simp [distinctSumCount, allConsecSums]
  | succ h' =>
    let h := h' + 1
    have hh : 1 ≤ h := by omega
    have hM := eo_flat_master h hh π hp heven hodd hpairO
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp heven hpairO)
    have hBlk := sum_pairs_block_ge π 0 h 0 (4 * h + 2) rfl (by intro k hk; simpa using hpairE k hk)
    simp only [Nat.zero_add, Nat.mul_zero] at hBlk
    let Q := sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h)
    have e1 : h * h * (4 * h + 2) = 4 * (h * (h * h)) + 2 * (h * h) := by
      rw [Nat.mul_add, Nat.mul_comm (h * h) (4 * h), Nat.mul_assoc 4 h (h * h), Nat.mul_comm (h * h) 2]
    have e2 : h * (4 * h + 2) = 4 * (h * h) + 2 * h := by
      rw [Nat.mul_add, Nat.mul_left_comm h 4 h, Nat.mul_comm h 2]
    rw [e1, e2] at hBlk
    have hBlk' : 4 * (h * (h * h)) + 2 * (h * h) ≤ sumTo (rangeSum π 0) (2 * h) + (4 * (h * h) + 2 * h) := hBlk
    have h4hQ : h * (4 * Q) ≤ h * (4 * (h * h) + 10 * h + 2) := by
      have ea : h * (4 * Q) = 4 * h * Q := by rw [Nat.mul_left_comm h 4 Q, Nat.mul_assoc]
      have eb : h * (4 * (h * h) + 10 * h + 2) = 4 * (h * (h * h)) + 10 * (h * h) + 2 * h := by
        simp only [Nat.mul_add]
        have a1 : h * (4 * (h * h)) = 4 * (h * (h * h)) := Nat.mul_left_comm h 4 (h * h)
        have a2 : h * (10 * h) = 10 * (h * h) := Nat.mul_left_comm h 10 h
        have a3 : h * 2 = 2 * h := Nat.mul_comm h 2
        omega
      rw [ea, eb]
      show 4 * h * Q ≤ _
      have hD' : 4 * h * Q + sumTo (rangeSum π 0) (2 * h) ≤ 8 * (h * (h * h)) + 8 * (h * h) := hD
      omega
    have hQ : 4 * Q ≤ 4 * (h * h) + 10 * h + 2 := Nat.le_of_mul_le_mul_left h4hQ (by omega : 0 < h)
    have eO : (3 * h + 1) * h = 3 * (h * h) + h := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have eN2 : (4 * h) * (4 * h) = 16 * (h * h) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc]
    rw [eO] at hM
    change distinctSumCount (4 * h) π ≤ 3 * (h * h) + h + (2 * (h * h) + h) + Q at hM
    show 8 * distinctSumCount (4 * h) π ≤ 3 * ((4 * h) * (4 * h)) + 20 * (4 * h) + 8
    rw [eN2]
    omega

/-- **Theorem 6 (5:3 Two-Step `E_2step ‖ O_flat` ceiling: 25/64 directly on `distinctSumCount`).**
    For `n = 8q` (`h = 2q`), first `q` pairs sum to `4q + 2`, next `q` pairs sum to `12q + 2`,
    and odd block pairs sum to `8q` (ANY pair orders/flips inside each slice):
    `64 * S(π) ≤ 25 n² + 72 n + 64`, so `S(π)/n² ≤ 25/64 = 0.390625 + O(1/n)`. -/
theorem eo_flat_two_step_25_64 (q : Nat) (π : Nat → Nat) (hp : IsPerm (8 * q) π)
    (heven : ∀ i, i < 4 * q → π i % 2 = 0)
    (hodd : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 1)
    (hpairE1 : ∀ k, k < q → π (2 * k) + π (2 * k + 1) = 4 * q + 2)
    (hpairE2 : ∀ k, k < q → π (2 * q + 2 * k) + π (2 * q + 2 * k + 1) = 12 * q + 2)
    (hpairO : ∀ k, k < 2 * q → π (4 * q + 2 * k) + π (4 * q + 2 * k + 1) = 8 * q) :
    64 * distinctSumCount (8 * q) π ≤ 25 * ((8 * q) * (8 * q)) + 72 * (8 * q) + 64 := by
  cases q with
  | zero => simp [distinctSumCount, allConsecSums]
  | succ q' =>
    let q := q' + 1
    let h := 2 * q
    have hh : 1 ≤ h := by omega
    have ehq : h = 2 * q := rfl
    have e4h : 4 * h = 8 * q := by omega
    have e2h : 2 * h = 4 * q := by omega
    have hp' : IsPerm (4 * h) π := e4h ▸ hp
    have heven' : ∀ i, i < 2 * h → π i % 2 = 0 := fun i hi => heven i (by omega)
    have hodd' : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1 := fun i h1 h2 => hodd i (by omega) (by omega)
    have hpairO' : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h := by
      intro k hk
      have := hpairO k (by omega)
      have e1 : 2 * h + 2 * k = 4 * q + 2 * k := by omega
      rw [e1, e4h]; exact this
    have hM := eo_flat_master h hh π hp' heven' hodd' hpairO'
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp' heven' hpairO')
    -- Split sumTo (rangeSum π 0) (4*q) = slice 1 + slice 2
    have hSplit : sumTo (rangeSum π 0) (2 * h) =
        sumTo (fun t => rangeSum π 0 t) (2 * q) +
        sumTo (fun t => rangeSum π 0 (2 * q + t)) (2 * q) := by
      have e2 : 2 * h = 2 * q + 2 * q := by omega
      rw [e2, sumTo_split]
    have hB1 := sum_pairs_block_ge π 0 q 0 (4 * q + 2) rfl (by intro k hk; simpa using hpairE1 k hk)
    have hBase2 : rangeSum π 0 (2 * q) = q * (4 * q + 2) :=
      rangeSum_two_step π 0 (4 * q + 2) q (by intro k hk; simpa using hpairE1 k hk) q (Nat.le_refl q)
    have hB2 := sum_pairs_block_ge π (2 * q) q (q * (4 * q + 2)) (12 * q + 2) hBase2 hpairE2
    -- Simplify polynomial terms in q^3, q^2, q
    have eq1 : q * q * (4 * q + 2) = 4 * (q * (q * q)) + 2 * (q * q) := by
      rw [Nat.mul_add, Nat.mul_comm (q * q) (4 * q), Nat.mul_assoc 4 q (q * q), Nat.mul_comm (q * q) 2]
    have eq2 : q * (4 * q + 2) = 4 * (q * q) + 2 * q := by
      rw [Nat.mul_add, Nat.mul_left_comm q 4 q, Nat.mul_comm q 2]
    have eq3 : 2 * q * (q * (4 * q + 2)) = 8 * (q * (q * q)) + 4 * (q * q) := by
      rw [eq2, Nat.mul_add]
      have a1 : 2 * q * (4 * (q * q)) = 8 * (q * (q * q)) := by
        rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 4, ← Nat.mul_assoc 2 4]
      have a2 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2, ← Nat.mul_assoc 2 2]
      omega
    have eq4 : q * q * (12 * q + 2) = 12 * (q * (q * q)) + 2 * (q * q) := by
      rw [Nat.mul_add, Nat.mul_comm (q * q) (12 * q), Nat.mul_assoc 12 q (q * q), Nat.mul_comm (q * q) 2]
    have eq5 : q * (12 * q + 2) = 12 * (q * q) + 2 * q := by
      rw [Nat.mul_add, Nat.mul_left_comm q 12 q, Nat.mul_comm q 2]
    simp only [Nat.mul_zero, Nat.zero_add] at hB1
    rw [eq1, eq2] at hB1
    rw [eq3, eq4, eq5] at hB2
    have hSumGe : 24 * (q * (q * q)) ≤ sumTo (rangeSum π 0) (2 * h) + 8 * (q * q) + 4 * q := by
      rw [hSplit]; omega
    let Q := sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h)
    have eh3 : h * (h * h) = 8 * (q * (q * q)) := by
      show (2 * q) * ((2 * q) * (2 * q)) = _
      have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2, ← Nat.mul_assoc 2 2]
      rw [a1, Nat.mul_assoc 2 q, Nat.mul_left_comm q 4, ← Nat.mul_assoc 2 4]
    have eh2 : h * h = 4 * (q * q) := by
      show (2 * q) * (2 * q) = _
      rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2, ← Nat.mul_assoc 2 2]
    have h8qQ : q * (8 * Q) ≤ q * (40 * (q * q) + 40 * q + 4) := by
      have ea : q * (8 * Q) = 4 * h * Q := by
        have : 4 * h = 8 * q := by omega
        rw [this, Nat.mul_left_comm q 8 Q, Nat.mul_assoc]
      have eb : q * (40 * (q * q) + 40 * q + 4) = 40 * (q * (q * q)) + 40 * (q * q) + 4 * q := by
        simp only [Nat.mul_add]
        have a1 : q * (40 * (q * q)) = 40 * (q * (q * q)) := Nat.mul_left_comm q 40 (q * q)
        have a2 : q * (40 * q) = 40 * (q * q) := Nat.mul_left_comm q 40 q
        have a3 : q * 4 = 4 * q := Nat.mul_comm q 4
        omega
      rw [ea, eb]
      have hD' : 4 * h * Q + sumTo (rangeSum π 0) (2 * h) ≤ 64 * (q * (q * q)) + 32 * (q * q) := by
        rw [eh3, eh2] at hD
        change 4 * h * Q + sumTo (rangeSum π 0) (2 * h) ≤ 8 * (8 * (q * (q * q))) + 8 * (4 * (q * q)) at hD
        omega
      omega
    have hQ : 8 * Q ≤ 40 * (q * q) + 40 * q + 4 := Nat.le_of_mul_le_mul_left h8qQ (by omega : 0 < q)
    have eO : (3 * h + 1) * h = 12 * (q * q) + 2 * q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, eh2]; omega
    have eN2 : (8 * q) * (8 * q) = 64 * (q * q) := by
      rw [Nat.mul_assoc 8 q, Nat.mul_left_comm q 8, ← Nat.mul_assoc 8 8]
    rw [eO, eh2] at hM
    change distinctSumCount (4 * h) π ≤ 12 * (q * q) + 2 * q + (2 * (4 * (q * q)) + h) + Q at hM
    have hM' : distinctSumCount (8 * q) π ≤ 20 * (q * q) + 4 * q + Q := by
      rw [← e4h]; omega
    show 64 * distinctSumCount (8 * q) π ≤ 25 * ((8 * q) * (8 * q)) + 72 * (8 * q) + 64
    rw [eN2]
    omega

end E34PairedSplit

#print axioms E34PairedSplit.const_pair_one_third
#print axioms E34PairedSplit.two_step_balanced_three_eighths
#print axioms E34PairedSplit.eo_flat_res_dedup
#print axioms E34PairedSplit.eo_flat_19_48
#print axioms E34PairedSplit.eo_flat_one_step_3_8
#print axioms E34PairedSplit.eo_flat_two_step_25_64



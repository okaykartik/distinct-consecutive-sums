/-
  Erdős Problem #34 & Odd Problem — All-n Minimum-Side Bounds (2026-12-16)
  Scopes (`SCOPES.md` §1 & §6): `MIN-ALL`, `MIN-ODD-ALL`, `MIN-DESIGN`, `MIN-LANES`, `ALL`, `ODD-ALL`.

  Core Lean 4.37.0 only (Init-only, imports `OEUpper`, `DigitAdditiveDefect`,
  `DigitAutomatonBounds`, `TensorFloor`; zero Mathlib, zero `Real`, zero `AnalyticBridge`,
  zero `sorry`, zero `native_decide`, zero warnings; all exported theorems depend strictly
  on `[propext, Classical.choice, Quot.sound]`).

  Contents:
    Part 1 — Universal DCD-set / permutation lower bounds (`BND-24 ✓`):
      * `dcd_linear_floor`: `2 * n - 1 ≤ S` for any positive injective sequence (`1 ≤ n`).
      * `dcd_short_long_bound`: `(r + 1) * (n * (n - 1)) ≤ 2 * S * (r * (r + 1) + (n - 1))`.
      * `dcd_n_sqrt_lower_bound`: `n * n * (n - 1) < 16 * (S * S)` for ALL `n ≥ 3` (`S > n √(n - 1) / 4`),
        pure sqrt-free `Nat` proof via `4 k² m - (k² - k + m)² = 4 k³ - (k + (k² - m))² > 0`.
      * `perm_min_lower_bound` (`MIN-ALL`), `affine_perm_min_lower_bound`, `odd_perm_min_lower_bound` (`MIN-ODD-ALL`).
    Part 2 — Unconditional discharge of `TensorFloor.lean` (`CNT-25 ✓`, `METH-110`):
      * `level_class_floor_unconditional`: `b ^ 3 ≤ m ^ 2` for EVERY `b ≥ 2` and `ValidPattern b pi e`,
        discharging both missing Lean hypotheses (`BND-24 ✓` and `METH-43 ✓` / `BND-25 ✓`).
    Part 3 — Mixed-base `digitLaneSeq` affine planar-expansion & exact `GF`-only lane-constant law (`METH-93 (2)`):
      * `mixedBasePadded_isPerm`, `append_tail_distinctSumCount_le`.
      * `digitLane_affine_GF_bound`: for EVERY `b ≥ 2, k ≥ 1, M ≥ 2`, `ValidPattern b pi e`,
        and EVERY affine reading `t ↦ A₀ * v t + B₀` (`#34`, `2v + 1`, `4v + 3`),
          `S_aff(2 b^k M) ≤ |P_k(D_GF)| * M² + 4 * b^(2k) * M + 2 * b^k * M`.
    Part 4 — All-`n` sub-quadratic upper bound (`BND-30 ✓` & `BND-26 ✓`, `O(n^{1181/653}) < O(n^{1.80858})`):
      * `base14_GF_automaton_bound`: `|P_k(D_GF)| * 10000^k ≤ 2 * 1049336^k` for ALL `k ≥ 1`.
      * `all_n_affine_subquadratic_bound` & `all_n_min_both_problems`:
        For EVERY `n ≥ 1`, there exists `π` with `IsPerm n π` such that simultaneously for EVERY
        affine reading `A₀ * π + B₀` (both `#34` and `2v + 1` odd problem):
          `(distinctSumCount n (fun i => A₀ * π i + B₀)) ^ 653 ≤ 6 ^ 653 * n ^ 1181`.
-/

import OEUpper
import DigitAdditiveDefect
import DigitAutomatonBounds
import TensorFloor

open E34OE
open E34DigitAdditiveDefect
open E34DigitAutomatonBounds

set_option exponentiation.threshold 2000

namespace E34AllNMin

private theorem natCast_one_int : ((1 : Nat) : Int) = 1 := rfl
private theorem natCast_two_int : ((2 : Nat) : Int) = 2 := rfl
private theorem natCast_four_int : ((4 : Nat) : Int) = 4 := rfl
private theorem natCast_nine_int : ((9 : Nat) : Int) = 9 := rfl
private theorem natCast_twelve_int : ((12 : Nat) : Int) = 12 := rfl

/-! ============================================================================
    PART 1: Universal DCD-Set & Permutation Lower Bounds (`BND-24 ✓`)
    ============================================================================ -/

private theorem rangeSum_add_eq (v : Nat → Nat) (a b c : Nat) :
    rangeSum v a (b + c) = rangeSum v a b + rangeSum v (a + b) c := by
  induction c with
  | zero => simp [rangeSum]
  | succ c ih =>
    have h1 : b + (c + 1) = (b + c) + 1 := by omega
    rw [h1, rangeSum, rangeSum, ih]
    have h2 : a + (b + c) = a + b + c := by omega
    rw [h2]; omega

private theorem rangeSum_mono_right (v : Nat → Nat) (a : Nat) :
    ∀ l1 l2, l1 ≤ l2 → rangeSum v a l1 ≤ rangeSum v a l2 := by
  intro l1 l2 hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [rangeSum_add_eq]; omega

private theorem rangeSum_strict_right (v : Nat → Nat) (n : Nat)
    (hpos : ∀ i, i < n → 1 ≤ v i) (a l1 l2 : Nat)
    (hlt : l1 < l2) (hb : a + l2 ≤ n) :
    rangeSum v a l1 < rangeSum v a l2 := by
  have h1 : rangeSum v a (l1 + 1) ≤ rangeSum v a l2 :=
    rangeSum_mono_right v a (l1 + 1) l2 (by omega)
  have h2 : rangeSum v a (l1 + 1) = rangeSum v a l1 + v (a + l1) := rfl
  have hp : 1 ≤ v (a + l1) := hpos (a + l1) (by omega)
  omega

private theorem rangeSum_strict_left (v : Nat → Nat) (n : Nat)
    (hpos : ∀ i, i < n → 1 ≤ v i) (j1 j2 k : Nat)
    (hlt : j1 < j2) (hjk : j2 ≤ k) (hkn : k ≤ n) :
    rangeSum v j2 (k - j2) < rangeSum v j1 (k - j1) := by
  have hlen : k - j1 = (j2 - j1) + (k - j2) := by omega
  rw [hlen, rangeSum_add_eq]
  have hidx : j1 + (j2 - j1) = j2 := by omega
  rw [hidx]
  have hpos_pref : 1 ≤ rangeSum v j1 (j2 - j1) := by
    have hge : rangeSum v j1 1 ≤ rangeSum v j1 (j2 - j1) :=
      rangeSum_mono_right v j1 1 (j2 - j1) (by omega)
    have h1 : rangeSum v j1 1 = v j1 := by simp [rangeSum]
    have hp := hpos j1 (by omega)
    omega
  omega

private theorem segSum_eq_rangeSum (v : Nat → Nat) (a len : Nat) (h : 1 ≤ len) :
    segSum v a (a + (len - 1)) = rangeSum v a len := by
  have hseg := seg_eq v a (len - 1)
  have hlen : len = (len - 1) + 1 := by omega
  have hsplit := rangeSum_add_eq v 0 a len
  simp only [Nat.zero_add] at hsplit
  rw [← hlen] at hseg
  omega

private theorem seg_mem_all (n : Nat) (v : Nat → Nat) (u d : Nat) (hu : u < n) (hd : d < n - u) :
    segSum v u (u + d) ∈ allConsecSums n v := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨u, hu, d, hd, rfl⟩

private theorem rangeSum_mem_eraseDups (v : Nat → Nat) (n a len : Nat)
    (hlen : 1 ≤ len) (hb : a + len ≤ n) :
    rangeSum v a len ∈ (allConsecSums n v).eraseDups := by
  rw [List.mem_eraseDups]
  rw [← segSum_eq_rangeSum v a len hlen]
  exact seg_mem_all n v a (len - 1) (by omega) (by omega)

/-- Existence of a maximum index on `[0, n)` for `1 ≤ n`. -/
private theorem exists_max_idx (v : Nat → Nat) :
    ∀ n, 1 ≤ n → ∃ m, m < n ∧ ∀ i, i < n → v i ≤ v m
  | 0, h => by omega
  | 1, _ => ⟨0, by omega, fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]; exact Nat.le_refl _⟩
  | n + 2, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max_idx v (n + 1) (by omega)
    by_cases hcmp : v (n + 1) ≤ v m
    · refine ⟨m, by omega, fun i hi => ?_⟩
      by_cases hi1 : i < n + 1
      · exact hmax i hi1
      · have : i = n + 1 := by omega
        subst this; exact hcmp
    · refine ⟨n + 1, by omega, fun i hi => ?_⟩
      by_cases hi1 : i < n + 1
      · have := hmax i hi1; omega
      · have : i = n + 1 := by omega
        subst this; exact Nat.le_refl _

/-- **Linear floor (`dcd_linear_floor`, `BND-24 ✓` part 1):**
    Every sequence of `n ≥ 1` distinct positive integers has at least `2 * n - 1` distinct
    contiguous run sums. -/
theorem dcd_linear_floor (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ v i)
    (hinj : ∀ i j, i < n → j < n → v i = v j → i = j) :
    2 * n - 1 ≤ distinctSumCount n v := by
  obtain ⟨m, hm, hmax⟩ := exists_max_idx v n hn
  let L1 : List Nat := (List.range n).map v
  let L2 : List Nat := (List.range (n - 1 - m)).map (fun t => rangeSum v m (t + 2))
  let L3 : List Nat := (List.range m).map (fun t => rangeSum v (m - 1 - t) (n - (m - 1 - t)))
  have hnd1 : L1.Nodup := by
    apply nodup_map_on v (List.range n) List.nodup_range
    intro a ha b hb heq
    exact hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb) heq
  have hnd2 : L2.Nodup := by
    apply nodup_map_on _ (List.range (n - 1 - m)) List.nodup_range
    intro a ha b hb heq
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    by_cases hlt : a < b
    · have := rangeSum_strict_right v n hpos m (a + 2) (b + 2) (by omega) (by omega); omega
    · by_cases hgt : b < a
      · have := rangeSum_strict_right v n hpos m (b + 2) (a + 2) (by omega) (by omega); omega
      · omega
  have hnd3 : L3.Nodup := by
    apply nodup_map_on _ (List.range m) List.nodup_range
    intro a ha b hb heq
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    by_cases hlt : a < b
    · have := rangeSum_strict_left v n hpos (m - 1 - b) (m - 1 - a) n (by omega) (by omega) (by omega); omega
    · by_cases hgt : b < a
      · have := rangeSum_strict_left v n hpos (m - 1 - a) (m - 1 - b) n (by omega) (by omega) (by omega); omega
      · omega
  have hL1_le : ∀ x ∈ L1, x ≤ v m := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hmax i (List.mem_range.mp hi)
  have hL2_gt : ∀ x ∈ L2, v m < x ∧ x ≤ rangeSum v m (n - m) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht' := List.mem_range.mp ht
    have h1 : rangeSum v m 1 < rangeSum v m (t + 2) :=
      rangeSum_strict_right v n hpos m 1 (t + 2) (by omega) (by omega)
    have h2 : rangeSum v m (t + 2) ≤ rangeSum v m (n - m) :=
      rangeSum_mono_right v m (t + 2) (n - m) (by omega)
    have hv : rangeSum v m 1 = v m := by simp [rangeSum]
    omega
  have hL3_gt : ∀ x ∈ L3, rangeSum v m (n - m) < x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht' := List.mem_range.mp ht
    exact rangeSum_strict_left v n hpos (m - 1 - t) m n (by omega) (by omega) (by omega)
  have hvm_le_full : v m ≤ rangeSum v m (n - m) := by
    have h1 := rangeSum_mono_right v m 1 (n - m) (by omega)
    have hv : rangeSum v m 1 = v m := by simp [rangeSum]
    omega
  have hnd12 : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb heq => ?_⟩
    subst heq
    have := hL1_le a ha
    have := (hL2_gt a hb).1
    omega
  have hnd123 : ((L1 ++ L2) ++ L3).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd12, hnd3, fun a ha b hb heq => ?_⟩
    subst heq
    have h3 := hL3_gt a hb
    rcases List.mem_append.mp ha with h1 | h2
    · have := hL1_le a h1; omega
    · have := (hL2_gt a h2).2; omega
  have hsub : ∀ x ∈ (L1 ++ L2) ++ L3, x ∈ (allConsecSums n v).eraseDups := by
    intro x hx
    rcases List.mem_append.mp hx with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        have hi' := List.mem_range.mp hi
        have hv : v i = rangeSum v i 1 := by simp [rangeSum]
        rw [hv]
        exact rangeSum_mem_eraseDups v n i 1 (by omega) (by omega)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        have ht' := List.mem_range.mp ht
        exact rangeSum_mem_eraseDups v n m (t + 2) (by omega) (by omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h3
      have ht' := List.mem_range.mp ht
      exact rangeSum_mem_eraseDups v n (m - 1 - t) (n - (m - 1 - t)) (by omega) (by omega)
  have hlen := length_le_of_nodup_subset hnd123 hsub
  simp only [List.length_append, L1, L2, L3, List.length_map, List.length_range] at hlen
  change ((allConsecSums n v).eraseDups).length ≥ 2 * n - 1
  omega

/-! ### Rank function on a `Nodup` list of `Nat`s (no sorting needed!) -/

private def rankIn (D : List Nat) (x : Nat) : Nat :=
  (D.filter (fun y => decide (y < x))).length

private theorem length_filter_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    have ih := length_filter_le_of_imp p q l (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq]
    · exact ih
    · omega
    · exact absurd (ha hp) (by rw [hq]; decide)
    · exact ih

private theorem length_filter_lt_of_witness {α : Type} (p q : α → Bool) :
    ∀ (l : List α) (w : α), w ∈ l → p w = false → q w = true →
      (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length < (l.filter q).length
  | [], _, hw, _, _, _ => by cases hw
  | a :: l, w, hw, hpw, hqw, himp => by
    rcases List.mem_cons.mp hw with rfl | hwl
    · have hle := length_filter_le_of_imp p q l (fun x hx => himp x (List.mem_cons_of_mem _ hx))
      simp [List.filter, hpw, hqw]; omega
    · have ih := length_filter_lt_of_witness p q l w hwl hpw hqw
        (fun x hx => himp x (List.mem_cons_of_mem a hx))
      have ha := himp a (List.mem_cons_self ..)
      cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq]
      · exact ih
      · omega
      · exact absurd (ha hp) (by rw [hq]; decide)
      · exact ih

private theorem filter_const_true {α : Type} : ∀ (l : List α), l.filter (fun _ => true) = l
  | [] => rfl
  | a :: l => by simp [List.filter, filter_const_true l]

private theorem rankIn_lt_length (D : List Nat) (x : Nat) (hx : x ∈ D) :
    rankIn D x < D.length := by
  have h := length_filter_lt_of_witness (fun y => decide (y < x)) (fun _ => true) D x hx
    (by simp) rfl (fun _ _ _ => rfl)
  rw [filter_const_true] at h
  exact h

private theorem rankIn_strict_mono (D : List Nat) (x y : Nat) (hx : x ∈ D) (hxy : x < y) :
    rankIn D x < rankIn D y := by
  exact length_filter_lt_of_witness (fun z => decide (z < x)) (fun z => decide (z < y)) D x hx
    (by simp) (decide_eq_true hxy)
    (fun z _ hz => decide_eq_true (Nat.lt_trans (of_decide_eq_true hz) hxy))

private theorem rankIn_inj (D : List Nat) (x y : Nat) (hx : x ∈ D) (hy : y ∈ D)
    (heq : rankIn D x = rankIn D y) : x = y := by
  by_cases hlt : x < y
  · have := rankIn_strict_mono D x y hx hlt; omega
  · by_cases hgt : y < x
    · have := rankIn_strict_mono D y x hy hgt; omega
    · omega

/-- Helper: list of all pairs `(j, k)` with `0 ≤ j < k < n`. -/
private def pairList (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun j => (List.range (n - 1 - j)).map (fun t => (j, j + 1 + t)))

private theorem mem_pairList (n : Nat) (p : Nat × Nat) :
    p ∈ pairList n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, t, ht, rfl⟩; dsimp only; omega
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, by omega, p.2 - p.1 - 1, by omega, ?_⟩
    ext <;> dsimp only <;> omega

private theorem nodup_flatMap_aux {α β : Type} (f : α → List β) :
    ∀ (l : List α), l.Nodup →
      (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, hnd, hall, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hall a (List.mem_cons_self ..),
            nodup_flatMap_aux f l hnd.2
              (fun b hb => hall b (List.mem_cons_of_mem a hb))
              (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc),
            ?_⟩
    intro x hxa y hy hxy
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

private theorem nodup_pairList (n : Nat) : (pairList n).Nodup := by
  apply nodup_flatMap_aux _ (List.range n) List.nodup_range
  · intro j _
    apply nodup_map_on_gen _ List.nodup_range
    intro t1 t2 _ _ heq
    have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
  · intro j1 _ j2 _ hne p hp1 hp2
    obtain ⟨t1, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨t2, _, heq⟩ := List.mem_map.mp hp2
    have h1 := congrArg Prod.fst heq; dsimp only at h1; exact hne h1.symm

private theorem length_flatMap_eq {α β : Type} (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).length = (l.map (fun a => (f a).length)).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, length_flatMap_eq]

private theorem sum_range_sub (n : Nat) :
    2 * ((List.range n).map (fun j => n - 1 - j)).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hsub : m + 1 - 1 - m = 0 := by omega
    rw [hsub, Nat.add_zero]
    have hmap : (List.range m).map (fun j => m + 1 - 1 - j) =
        (List.range m).map (fun j => (m - 1 - j) + 1) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      omega
    have hsum_inc : ∀ (l : List Nat), (l.map (fun x => x + 1)).sum = l.sum + l.length := by
      intro l; induction l with
      | nil => simp
      | cons a rest ihr => simp [List.sum_cons, ihr]; omega
    have hmap2 : (List.range m).map (fun j => (m - 1 - j) + 1) =
        ((List.range m).map (fun j => m - 1 - j)).map (fun x => x + 1) := by
      rw [List.map_map]; rfl
    rw [hmap, hmap2, hsum_inc, List.length_map, List.length_range]
    have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    rw [Nat.add_sub_cancel]
    omega

private theorem two_mul_length_pairList (n : Nat) :
    2 * (pairList n).length = n * (n - 1) := by
  unfold pairList
  rw [length_flatMap_eq]
  have hlen : (List.range n).map (fun j => ((List.range (n - 1 - j)).map (fun t => (j, j + 1 + t))).length) =
      (List.range n).map (fun j => n - 1 - j) := by
    apply List.map_congr_left; intro j _; simp
  rw [hlen]
  exact sum_range_sub n

/-- Telescoping bound on a strictly increasing `f : Nat → Nat` on `[0, m]`:
    for any threshold `T`, `T * #{t < m : f (t + 1) - f t ≥ T} ≤ f m - f 0`. -/
private theorem telescope_long_count (f : Nat → Nat) (T : Nat) :
    ∀ m, (∀ t, t < m → f t ≤ f (t + 1)) →
      T * ((List.range m).filter (fun t => decide (T ≤ f (t + 1) - f t))).length ≤ f m - f 0
  | 0, _ => by simp
  | m + 1, hmono => by
    have ih := telescope_long_count f T m (fun t ht => hmono t (by omega))
    have hlast := hmono m (by omega)
    have hf0m : f 0 ≤ f m := by
      clear ih hlast
      induction m with
      | zero => exact Nat.le_refl _
      | succ k ihk =>
        exact Nat.le_trans (ihk (fun t ht => hmono t (by omega))) (hmono k (by omega))
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hbig : T ≤ f (m + 1) - f m
    · simp only [decide_eq_true hbig, ite_true, List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [decide_eq_false hbig, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
      omega

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not p l
    cases hp : p a <;> simp [List.filter, hp] <;> omega

private theorem filter_flatMap_length {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), ((l.flatMap f).filter p).length =
      (l.map (fun a => ((f a).filter p).length)).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, List.filter_append, filter_flatMap_length]

private theorem sum_map_le_const {α : Type} (g : α → Nat) (C : Nat) :
    ∀ (l : List α), (∀ a ∈ l, g a ≤ C) → (l.map g).sum ≤ l.length * C
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_map_le_const g C l (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_mul_const (c : Nat) :
    ∀ (l : List Nat), c * l.sum = (l.map (fun x => c * x)).sum
  | [] => by simp
  | a :: l => by simp [List.sum_cons, Nat.mul_add, sum_mul_const]

/-- **Short/Long Trade-Off (`dcd_short_long_bound`, Solymosi–RSSS / `BND-24 ✓` core):**
    For EVERY `n ≥ 1`, EVERY `r ≥ 1`, and ANY positive injective sequence `v : Nat → Nat` on `[0, n)`,
      `(r + 1) * (n * (n - 1)) ≤ 2 * distinctSumCount n v * (r * (r + 1) + (n - 1))`. -/
theorem dcd_short_long_bound (n r : Nat) (_hr : 1 ≤ r) (v : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ v i)
    (hinj : ∀ i j, i < n → j < n → v i = v j → i = j) :
    (r + 1) * (n * (n - 1)) ≤ 2 * distinctSumCount n v * (r * (r + 1) + (n - 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m' =>
      let n := m' + 2
      let D := (allConsecSums n v).eraseDups
      let S := D.length
      have hS : S = distinctSumCount n v := rfl
      let pairs := pairList n
      let isShort : Nat × Nat → Bool := fun p =>
        decide (rankIn D (rangeSum v p.1 (p.2 + 1 - p.1)) - rankIn D (rangeSum v p.1 (p.2 - p.1)) ≤ r)
      let shortP := pairs.filter isShort
      let longP := pairs.filter (fun p => !isShort p)
      have hsplit : shortP.length + longP.length = pairs.length :=
        length_filter_add_not isShort pairs
      -- Part A: `#short ≤ r * S` via injection `(j, k) ↦ (rank D s, rank D s' - rank D s - 1) ∈ [0, S) × [0, r)`
      have hshort : shortP.length ≤ r * S := by
        let f : Nat × Nat → Nat × Nat := fun p =>
          (rankIn D (rangeSum v p.1 (p.2 - p.1)),
           rankIn D (rangeSum v p.1 (p.2 + 1 - p.1)) - rankIn D (rangeSum v p.1 (p.2 - p.1)) - 1)
        let box : List (Nat × Nat) := (List.range S).flatMap (fun a => (List.range r).map (fun b => (a, b)))
        have hbox_len : box.length = S * r := by
          unfold box
          rw [length_flatMap_eq]
          have hm : (List.range S).map (fun a => ((List.range r).map (fun b => (a, b))).length) =
              (List.range S).map (fun _ => r) := by
            apply List.map_congr_left; intro _ _; simp
          rw [hm]
          have hsc : ∀ k, ((List.range k).map (fun _ => r)).sum = k * r := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
              rw [List.range_succ, List.map_append, List.sum_append, ihk]
              simp [Nat.add_mul]
          exact hsc S
        have hnd_short : shortP.Nodup := (nodup_pairList n).filter _
        have hnd_img : (shortP.map f).Nodup := by
          apply nodup_map_on_gen f hnd_short
          intro p1 p2 hp1 hp2 hfeq
          have hp1m := (mem_pairList n p1).mp (List.mem_filter.mp hp1).1
          have hp2m := (mem_pairList n p2).mp (List.mem_filter.mp hp2).1
          have hs1_mem : rangeSum v p1.1 (p1.2 - p1.1) ∈ D :=
            rangeSum_mem_eraseDups v n p1.1 (p1.2 - p1.1) (by omega) (by omega)
          have hs1'_mem : rangeSum v p1.1 (p1.2 + 1 - p1.1) ∈ D :=
            rangeSum_mem_eraseDups v n p1.1 (p1.2 + 1 - p1.1) (by omega) (by omega)
          have hs2_mem : rangeSum v p2.1 (p2.2 - p2.1) ∈ D :=
            rangeSum_mem_eraseDups v n p2.1 (p2.2 - p2.1) (by omega) (by omega)
          have hs2'_mem : rangeSum v p2.1 (p2.2 + 1 - p2.1) ∈ D :=
            rangeSum_mem_eraseDups v n p2.1 (p2.2 + 1 - p2.1) (by omega) (by omega)
          have hlt1 : rangeSum v p1.1 (p1.2 - p1.1) < rangeSum v p1.1 (p1.2 + 1 - p1.1) :=
            rangeSum_strict_right v n hpos p1.1 (p1.2 - p1.1) (p1.2 + 1 - p1.1) (by omega) (by omega)
          have hlt2 : rangeSum v p2.1 (p2.2 - p2.1) < rangeSum v p2.1 (p2.2 + 1 - p2.1) :=
            rangeSum_strict_right v n hpos p2.1 (p2.2 - p2.1) (p2.2 + 1 - p2.1) (by omega) (by omega)
          have hrlt1 := rankIn_strict_mono D _ _ hs1_mem hlt1
          have hrlt2 := rankIn_strict_mono D _ _ hs2_mem hlt2
          have hfst := congrArg Prod.fst hfeq
          have hsnd := congrArg Prod.snd hfeq
          dsimp only [f] at hfst hsnd
          have heq_s : rangeSum v p1.1 (p1.2 - p1.1) = rangeSum v p2.1 (p2.2 - p2.1) :=
            rankIn_inj D _ _ hs1_mem hs2_mem hfst
          have heq_r' : rankIn D (rangeSum v p1.1 (p1.2 + 1 - p1.1)) =
              rankIn D (rangeSum v p2.1 (p2.2 + 1 - p2.1)) := by omega
          have heq_s' : rangeSum v p1.1 (p1.2 + 1 - p1.1) = rangeSum v p2.1 (p2.2 + 1 - p2.1) :=
            rankIn_inj D _ _ hs1'_mem hs2'_mem heq_r'
          have hstep1 : rangeSum v p1.1 (p1.2 + 1 - p1.1) = rangeSum v p1.1 (p1.2 - p1.1) + v p1.2 := by
            have he1 : p1.2 + 1 - p1.1 = (p1.2 - p1.1) + 1 := by omega
            have he2 : p1.1 + (p1.2 - p1.1) = p1.2 := by omega
            rw [he1, rangeSum, he2]
          have hstep2 : rangeSum v p2.1 (p2.2 + 1 - p2.1) = rangeSum v p2.1 (p2.2 - p2.1) + v p2.2 := by
            have he1 : p2.2 + 1 - p2.1 = (p2.2 - p2.1) + 1 := by omega
            have he2 : p2.1 + (p2.2 - p2.1) = p2.2 := by omega
            rw [he1, rangeSum, he2]
          have hv_eq : v p1.2 = v p2.2 := by omega
          have hk_eq : p1.2 = p2.2 := hinj p1.2 p2.2 hp1m.2 hp2m.2 hv_eq
          have hj_eq : p1.1 = p2.1 := by
            by_cases h1 : p1.1 < p2.1
            · rw [hk_eq] at heq_s
              have := rangeSum_strict_left v n hpos p1.1 p2.1 p2.2 h1 (by omega) (by omega); omega
            · by_cases h2 : p2.1 < p1.1
              · rw [hk_eq] at heq_s
                have := rangeSum_strict_left v n hpos p2.1 p1.1 p2.2 h2 (by omega) (by omega); omega
              · omega
          exact Prod.ext hj_eq hk_eq
        have hsub : ∀ q ∈ shortP.map f, q ∈ box := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have hpm := (mem_pairList n p).mp (List.mem_filter.mp hp).1
          have hps : rankIn D (rangeSum v p.1 (p.2 + 1 - p.1)) - rankIn D (rangeSum v p.1 (p.2 - p.1)) ≤ r :=
            of_decide_eq_true (List.mem_filter.mp hp).2
          have hs_mem : rangeSum v p.1 (p.2 - p.1) ∈ D :=
            rangeSum_mem_eraseDups v n p.1 (p.2 - p.1) (by omega) (by omega)
          have hlt := rangeSum_strict_right v n hpos p.1 (p.2 - p.1) (p.2 + 1 - p.1) (by omega) (by omega)
          have hrlt := rankIn_strict_mono D _ _ hs_mem hlt
          have hrS : rankIn D (rangeSum v p.1 (p.2 - p.1)) < S := rankIn_lt_length D _ hs_mem
          simp only [box, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨(f p).1, hrS, (f p).2, by dsimp only [f]; omega, rfl⟩
        have hle := length_le_of_nodup_subset hnd_img hsub
        rw [List.length_map, hbox_len, Nat.mul_comm] at hle
        exact hle
      -- Part B: `(r + 1) * #long ≤ (n - 1) * S` by telescoping per start index `j`
      have hlong : (r + 1) * longP.length ≤ (n - 1) * S := by
        unfold longP pairs pairList
        rw [filter_flatMap_length]
        -- Drop `j = n - 1` (whose inner list is empty)
        have hrange_split : List.range n = List.range (n - 1) ++ [n - 1] := by
          have h := List.range_succ (n := n - 1)
          have hn1 : (n - 1).succ = n := by omega
          rwa [hn1] at h
        rw [hrange_split, List.map_append, List.sum_append]
        have hlast_zero : [n - 1].map (fun j => (((List.range (n - 1 - j)).map (fun t => (j, j + 1 + t))).filter (fun p => !isShort p)).length) = [0] := by
          simp
        rw [hlast_zero, List.sum_cons, List.sum_nil]
        simp only [Nat.add_zero]
        rw [sum_mul_const, List.map_map]
        have hper_j : ∀ j ∈ List.range (n - 1),
            (r + 1) * (((List.range (n - 1 - j)).map (fun t => (j, j + 1 + t))).filter (fun p => !isShort p)).length ≤ S := by
          intro j hj
          have hj' := List.mem_range.mp hj
          let g : Nat → Nat := fun t => rankIn D (rangeSum v j (t + 1))
          have hlen_filt :
              (((List.range (n - 1 - j)).map (fun t => (j, j + 1 + t))).filter (fun p => !isShort p)).length =
              ((List.range (n - 1 - j)).filter (fun t => decide (r + 1 ≤ g (t + 1) - g t))).length := by
            rw [List.filter_map, List.length_map]
            congr 1
            apply List.filter_congr
            intro t _
            dsimp only [Function.comp, isShort, g]
            have e1 : j + 1 + t - j = t + 1 := by omega
            have e2 : j + 1 + t + 1 - j = t + 1 + 1 := by omega
            rw [e1, e2]
            by_cases hcmp : rankIn D (rangeSum v j (t + 1 + 1)) - rankIn D (rangeSum v j (t + 1)) ≤ r
            · have hnot : ¬ (r + 1 ≤ rankIn D (rangeSum v j (t + 1 + 1)) - rankIn D (rangeSum v j (t + 1))) := by omega
              simp [hcmp, hnot]
            · have hyes : r + 1 ≤ rankIn D (rangeSum v j (t + 1 + 1)) - rankIn D (rangeSum v j (t + 1)) := by omega
              simp [hcmp, hyes]
          rw [hlen_filt]
          have hmono : ∀ t, t < n - 1 - j → g t ≤ g (t + 1) := by
            intro t ht
            have hmem := rangeSum_mem_eraseDups v n j (t + 1) (by omega) (by omega)
            have hlt := rangeSum_strict_right v n hpos j (t + 1) (t + 2) (by omega) (by omega)
            exact Nat.le_of_lt (rankIn_strict_mono D _ _ hmem hlt)
          have htel := telescope_long_count g (r + 1) (n - 1 - j) hmono
          have hend_mem : rangeSum v j (n - 1 - j + 1) ∈ D :=
            rangeSum_mem_eraseDups v n j (n - 1 - j + 1) (by omega) (by omega)
          have hend_lt : g (n - 1 - j) < S := rankIn_lt_length D _ hend_mem
          omega
        have hsum_le := sum_map_le_const
          (fun j => (r + 1) * (((List.range (n - 1 - j)).map (fun t => (j, j + 1 + t))).filter (fun p => !isShort p)).length)
          S (List.range (n - 1)) hper_j
        rw [List.length_range] at hsum_le
        exact hsum_le
      -- Combine: `(r + 1) * (n * (n - 1)) = 2 * (r + 1) * (short + long)`
      have hplen := two_mul_length_pairList n
      have hcalc : (r + 1) * (n * (n - 1)) = 2 * ((r + 1) * shortP.length + (r + 1) * longP.length) := by
        rw [← hplen, ← hsplit]
        simp only [Nat.mul_add, Nat.mul_left_comm]
      have hshort_mul : (r + 1) * shortP.length ≤ (r + 1) * (r * S) :=
        Nat.mul_le_mul_left (r + 1) hshort
      have hrhs : 2 * S * (r * (r + 1) + (n - 1)) = 2 * ((r + 1) * (r * S) + (n - 1) * S) := by
        rw [Nat.mul_add (2 * S), Nat.mul_add 2]
        have h1 : 2 * S * (r * (r + 1)) = 2 * ((r + 1) * (r * S)) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        have h2 : 2 * S * (n - 1) = 2 * ((n - 1) * S) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        rw [h1, h2]
      rw [hcalc, ← hS, hrhs]
      omega

/-- Existence of `k ≥ 2` bracketing any `m ≥ 2` by `(k - 1)² < m ≤ k²`. -/
private theorem exists_ceil_sqrt (m : Nat) (hm : 2 ≤ m) :
    ∃ k : Nat, 2 ≤ k ∧ (k - 1) * (k - 1) < m ∧ m ≤ k * k := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm' : 2 ≤ m'
    · obtain ⟨k, hk, hlo, hhi⟩ := ih hm'
      by_cases hlt : m' < k * k
      · exact ⟨k, hk, by omega, by omega⟩
      · have heq : m' = k * k := by omega
        refine ⟨k + 1, by omega, by simp only [Nat.add_sub_cancel]; omega, ?_⟩
        have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
    · have : m' = 1 := by omega
      subst this
      exact ⟨2, by omega, by omega, by omega⟩

/-- Sqrt-free pure-`Nat` algebra for `BND-24 ✓`:
    whenever `k ≥ 2` and `(k - 1)² < m ≤ k²`, `(k * (k - 1) + m)² < 4 * k² * m`. -/
private theorem bnd24_sqrt_free_ineq (k m : Nat) (hk : 2 ≤ k)
    (hlo : (k - 1) * (k - 1) < m) (hhi : m ≤ k * k) :
    (k * (k - 1) + m) * (k * (k - 1) + m) < 4 * (k * k) * m := by
  let t := k * k - m
  have ht_def : m + t = k * k := by omega
  have ht_ub : t ≤ 2 * k - 2 := by
    have hexp : (k - 1) * (k - 1) + (2 * k - 1) = k * k := by
      have hkk : ((k - 1) + 1) * ((k - 1) + 1) = k * k := by
        have hk1 : (k - 1) + 1 = k := by omega
        rw [hk1]
      rw [← hkk]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  -- Exact identity: `(k*(k-1) + m)² + 4*k³ = 4*k²*m + (k + t)²`
  have hident :
      (k * (k - 1) + m) * (k * (k - 1) + m) + 4 * (k * k * k) =
      4 * (k * k) * m + (k + t) * (k + t) := by
    have hk1 : (k - 1) + 1 = k := by omega
    have hm_int : (m : Int) = (k : Int) * (k : Int) - (t : Int) := by omega
    have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hZ : (((k * (k - 1) + m) * (k * (k - 1) + m) + 4 * (k * k * k) : Nat) : Int) =
              ((4 * (k * k) * m + (k + t) * (k + t) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, natCast_four_int]
      rw [hm_int, hk1_int]
      have h1 : (k : Int) * ((k : Int) - 1) + ((k : Int) * (k : Int) - (t : Int)) =
                2 * (k : Int) * (k : Int) - ((k : Int) + (t : Int)) := by
        have h2k : (k : Int) * (k : Int) + (k : Int) * (k : Int) = 2 * (k : Int) * (k : Int) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [h2, Int.add_mul, Int.add_mul, Int.one_mul]
        rw [Int.mul_sub, Int.mul_one]; omega
      rw [h1]
      generalize (k : Int) = K
      generalize (t : Int) = T
      have hL : (2 * K * K - (K + T)) * (2 * K * K - (K + T)) =
                4 * K * K * (K * K) - 4 * K * K * (K + T) + (K + T) * (K + T) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
        have a1 : 2 * K * K * (2 * K * K) = 4 * K * K * (K * K) := by
          have h22 : (4 : Int) = 2 * 2 := rfl
          rw [h22]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        have a2 : 2 * K * K * K + K * (2 * K * K) = 4 * K * K * K := by
          have h22 : (4 : Int) = 2 + 2 := rfl
          have hK : K * (2 * K * K) = 2 * K * K * K := by simp only [Int.mul_comm]
          rw [hK, h22, Int.add_mul, Int.add_mul, Int.add_mul]
        have a3 : 2 * K * K * T + T * (2 * K * K) = 4 * K * K * T := by
          have h22 : (4 : Int) = 2 + 2 := rfl
          have hT : T * (2 * K * K) = 2 * K * K * T := by simp only [Int.mul_comm]
          rw [hT, h22, Int.add_mul, Int.add_mul, Int.add_mul]
        have a4 : 4 * K * K * K + 4 * K * K * T = 4 * K * K * (K + T) := (Int.mul_add _ _ _).symm
        omega
      have hR : 4 * (K * K) * (K * K - T) = 4 * K * K * (K * K) - 4 * K * K * T := by
        rw [Int.mul_sub]; simp only [Int.mul_assoc]
      have hmid : 4 * K * K * (K + T) = 4 * K * K * K + 4 * K * K * T := Int.mul_add _ _ _
      have hcube : 4 * (K * K * K) = 4 * K * K * K := by simp only [Int.mul_assoc]
      omega
    exact Int.ofNat.inj hZ
  -- Show `(k + t)² < 4 * k³`: since `k + t ≤ 3k - 2`, `(k + t)² ≤ 9k² - 12k + 4 < 4k³` for `k ≥ 2`.
  have hkt_le : k + t ≤ 3 * k - 2 := by omega
  have hsq_le : (k + t) * (k + t) ≤ (3 * k - 2) * (3 * k - 2) := Nat.mul_le_mul hkt_le hkt_le
  have h3k2 : (3 * k - 2) * (3 * k - 2) + 12 * k = 9 * (k * k) + 4 := by
    have hZ : (((3 * k - 2) * (3 * k - 2) + 12 * k : Nat) : Int) = ((9 * (k * k) + 4 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, natCast_four_int, natCast_nine_int, natCast_twelve_int]
      have hsub : ((3 * k - 2 : Nat) : Int) = 3 * (k : Int) - 2 := by omega
      rw [hsub]
      generalize (k : Int) = K
      simp only [Int.sub_mul, Int.mul_sub]
      have a1 : 3 * K * (3 * K) = 9 * (K * K) := by
        have h33 : (9 : Int) = 3 * 3 := rfl
        rw [h33]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    exact Int.ofNat.inj hZ
  have hcube_gt : 9 * (k * k) + 4 < 4 * (k * k * k) + 12 * k := by
    by_cases hk2 : k = 2
    · subst hk2; omega
    · have hk3 : 3 ≤ k := by omega
      have h4k : 12 * (k * k) ≤ 4 * (k * k * k) := by
        have : 12 * (k * k) = 4 * (k * k * 3) := by
          have h43 : (12 : Nat) = 4 * 3 := rfl
          rw [h43]; simp only [Nat.mul_assoc, Nat.mul_comm]
        rw [this]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (k * k) hk3)
      have hk2_pos : 9 ≤ k * k := Nat.mul_le_mul hk3 hk3
      omega
  omega

/-- **Universal DCD-set `n√(n−1)/4` Lower Bound (`dcd_n_sqrt_lower_bound`, `BND-24 ✓`):**
    For EVERY `n ≥ 3` and ANY sequence `v : Nat → Nat` of distinct positive integers on `[0, n)`:
      `n * n * (n - 1) < 16 * (distinctSumCount n v * distinctSumCount n v)`
    (equivalently `distinctSumCount n v > n * √(n - 1) / 4`, with ZERO square roots and ZERO `Real`). -/
theorem dcd_n_sqrt_lower_bound (n : Nat) (hn : 3 ≤ n) (v : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ v i)
    (hinj : ∀ i j, i < n → j < n → v i = v j → i = j) :
    n * n * (n - 1) < 16 * (distinctSumCount n v * distinctSumCount n v) := by
  let m := n - 1
  have hm : 2 ≤ m := by omega
  obtain ⟨k, hk, hlo, hhi⟩ := exists_ceil_sqrt m hm
  have hsl := dcd_short_long_bound n (k - 1) (by omega) v hpos hinj
  have hk1 : (k - 1) + 1 = k := by omega
  rw [hk1] at hsl
  change k * (n * m) ≤ 2 * distinctSumCount n v * ((k - 1) * k + m) at hsl
  have hcomm : (k - 1) * k + m = k * (k - 1) + m := by rw [Nat.mul_comm]
  rw [hcomm] at hsl
  let S := distinctSumCount n v
  have hS_pos : 1 ≤ S := by
    have hlin := dcd_linear_floor n (by omega) v hpos hinj; omega
  have hsq_sl : (k * (n * m)) * (k * (n * m)) ≤
      (2 * S * (k * (k - 1) + m)) * (2 * S * (k * (k - 1) + m)) :=
    Nat.mul_le_mul hsl hsl
  have hstrict := bnd24_sqrt_free_ineq k m hk hlo hhi
  have h4S2_pos : 0 < 4 * (S * S) := by
    have : 1 ≤ S * S := Nat.mul_le_mul hS_pos hS_pos; omega
  have hstrict_mul :
      4 * (S * S) * ((k * (k - 1) + m) * (k * (k - 1) + m)) <
      4 * (S * S) * (4 * (k * k) * m) :=
    Nat.mul_lt_mul_of_pos_left hstrict h4S2_pos
  have hL_eq : (k * (n * m)) * (k * (n * m)) = (k * k * m) * (n * n * m) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hM_eq : (2 * S * (k * (k - 1) + m)) * (2 * S * (k * (k - 1) + m)) =
      4 * (S * S) * ((k * (k - 1) + m) * (k * (k - 1) + m)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hR_eq : 4 * (S * S) * (4 * (k * k) * m) = (k * k * m) * (16 * (S * S)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hlt_all : (k * k * m) * (n * n * m) < (k * k * m) * (16 * (S * S)) := by
    rw [← hL_eq, ← hR_eq]
    exact Nat.lt_of_le_of_lt (by rw [← hM_eq]; exact hsq_sl) hstrict_mul
  exact Nat.lt_of_mul_lt_mul_left hlt_all

/-- **Scope `MIN-ALL` / `ALL` (`BND-24 ✓` for Erdős #34):**
    Every permutation `π` of `{1, …, n}` (`n ≥ 3`) satisfies `2 * n - 1 ≤ S(π)` and
    `n² (n - 1) < 16 S(π)²`. -/
theorem perm_min_lower_bound (n : Nat) (hn : 3 ≤ n) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * n - 1 ≤ distinctSumCount n π ∧
    n * n * (n - 1) < 16 * (distinctSumCount n π * distinctSumCount n π) := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  exact ⟨dcd_linear_floor n (by omega) π hpos hp.2.1,
         dcd_n_sqrt_lower_bound n hn π hpos hp.2.1⟩

/-- **Scope `MIN-ODD-ALL` / `ODD-ALL` (`BND-24 ✓` for every affine reading `A₀ * π + B₀`):**
    For EVERY `A₀ ≥ 1`, `B₀ : Nat`, `n ≥ 3`, and permutation `π` of `{1, …, n}`:
    `2 * n - 1 ≤ S(A₀ π + B₀)` and `n² (n - 1) < 16 S(A₀ π + B₀)²`. -/
theorem affine_perm_min_lower_bound (n A0 B0 : Nat) (hn : 3 ≤ n) (hA : 1 ≤ A0)
    (π : Nat → Nat) (hp : IsPerm n π) :
    2 * n - 1 ≤ distinctSumCount n (fun i => A0 * π i + B0) ∧
    n * n * (n - 1) <
      16 * (distinctSumCount n (fun i => A0 * π i + B0) *
            distinctSumCount n (fun i => A0 * π i + B0)) := by
  have hpos : ∀ i, i < n → 1 ≤ A0 * π i + B0 := fun i hi => by
    have h1 := (hp.1 i hi).1
    have : 1 * 1 ≤ A0 * π i := Nat.mul_le_mul hA h1
    omega
  have hinj : ∀ i j, i < n → j < n → A0 * π i + B0 = A0 * π j + B0 → i = j := fun i j hi hj heq => by
    have hmul : A0 * π i = A0 * π j := by omega
    have hpi : π i = π j := Nat.eq_of_mul_eq_mul_left (by omega : 0 < A0) hmul
    exact hp.2.1 i j hi hj hpi
  exact ⟨dcd_linear_floor n (by omega) _ hpos hinj,
         dcd_n_sqrt_lower_bound n hn _ hpos hinj⟩

/-- **Scope `MIN-ODD-ALL` / `ODD-ALL` (`BND-24 ✓` for the odd problem `2v + 1`):** -/
theorem odd_perm_min_lower_bound (n : Nat) (hn : 3 ≤ n) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * n - 1 ≤ distinctSumCount n (fun i => 2 * π i + 1) ∧
    n * n * (n - 1) <
      16 * (distinctSumCount n (fun i => 2 * π i + 1) *
            distinctSumCount n (fun i => 2 * π i + 1)) :=
  affine_perm_min_lower_bound n 2 1 hn (by omega) π hp

/-! ============================================================================
    PART 2: Unconditional Discharge of `TensorFloor.lean` (`CNT-25 ✓`)
    ============================================================================ -/

private theorem nodup_eraseDups_gen {α : Type} [BEq α] [LawfulBEq α] :
    (l : List α) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_gen (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

private theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length :=
  length_le_of_nodup_subset (nodup_eraseDups_gen l) (fun _ hx => List.mem_eraseDups.mp hx)

/-- **Unconditional Tensor-Power Floor (`level_class_floor_unconditional`, `CNT-25 ✓`, `MIN-DESIGN`):**
    Discharges BOTH hypotheses (`BND-24 ✓` and `METH-43 ✓` / `BND-25 ✓`) of
    `E34TensorFloor.level_class_floor`: for EVERY `b ≥ 2`, EVERY valid pattern `(π, e)`, and
    ANY covering lists `L_FF, L_GG, L_GF` of the single-level pairs `ffPair, ggPair, gfPair`,
      `b ^ 3 ≤ m ^ 2` where `m = max L_FF.length (max L_GG.length L_GF.length)`. -/
theorem level_class_floor_unconditional (b : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e)
    (L_FF L_GG L_GF : List (Int × Int))
    (hFF : ∀ d0 d1, d0 < b → d1 < b → ffPair pi e d0 d1 ∈ L_FF)
    (hGG : ∀ d0 d1, d0 < b → d1 < b → ggPair pi e d0 d1 ∈ L_GG)
    (hGF : ∀ d0 d1, d0 < b → d1 < b → gfPair pi e d0 d1 ∈ L_GF) :
    b ^ 3 ≤ (max L_FF.length (max L_GG.length L_GF.length)) ^ 2 := by
  have hb : 2 ≤ b := hpat.1
  -- Canonical deduplicated image lists `C_FF, C_GG` automatically satisfy `Nodup`, `(0,0) ∈`, `negPair`-closure,
  -- and `C_FF.length ≤ L_FF.length`, `C_GG.length ≤ L_GG.length`.
  let C_FF : List (Int × Int) :=
    ((List.range b).flatMap (fun d0 => (List.range b).map (fun d1 => ffPair pi e d0 d1))).eraseDups
  let C_GG : List (Int × Int) :=
    ((List.range b).flatMap (fun d0 => (List.range b).map (fun d1 => ggPair pi e d0 d1))).eraseDups
  have hCFF_nd : C_FF.Nodup := nodup_eraseDups_gen _
  have hCGG_nd : C_GG.Nodup := nodup_eraseDups_gen _
  have hCFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffPair pi e d0 d1 ∈ C_FF := by
    intro d0 d1 h0 h1
    rw [List.mem_eraseDups]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨d0, h0, d1, h1, rfl⟩
  have hCGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggPair pi e d0 d1 ∈ C_GG := by
    intro d0 d1 h0 h1
    rw [List.mem_eraseDups]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨d0, h0, d1, h1, rfl⟩
  have hCFF_0 : (0, 0) ∈ C_FF := by
    have h00 : ffPair pi e 0 0 = (0, 0) := by simp [ffPair]
    rw [← h00]; exact hCFF_cov 0 0 (by omega) (by omega)
  have hCGG_0 : (0, 0) ∈ C_GG := by
    have h00 : ggPair pi e 0 0 = (0, 0) := by simp [ggPair]
    rw [← h00]; exact hCGG_cov 0 0 (by omega) (by omega)
  have hCFF_neg : ∀ p ∈ C_FF, negPair p ∈ C_FF := by
    intro p hp
    have hp' := List.mem_eraseDups.mp hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp'
    obtain ⟨d0, h0, d1, h1, rfl⟩ := hp'
    have hneg : negPair (ffPair pi e d0 d1) = ffPair pi e d1 d0 := by
      simp only [negPair, ffPair]; ext <;> omega
    rw [hneg]; exact hCFF_cov d1 d0 h1 h0
  have hCGG_neg : ∀ p ∈ C_GG, negPair p ∈ C_GG := by
    intro p hp
    have hp' := List.mem_eraseDups.mp hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp'
    obtain ⟨d0, h0, d1, h1, rfl⟩ := hp'
    have hneg : negPair (ggPair pi e d0 d1) = ggPair pi e d1 d0 := by
      simp only [negPair, ggPair]; ext <;> omega
    rw [hneg]; exact hCGG_cov d1 d0 h1 h0
  have hCFF_le : C_FF.length ≤ L_FF.length := by
    apply length_le_of_nodup_subset hCFF_nd
    intro p hp
    have hp' := List.mem_eraseDups.mp hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp'
    obtain ⟨d0, h0, d1, h1, rfl⟩ := hp'
    exact hFF d0 d1 h0 h1
  have hCGG_le : C_GG.length ≤ L_GG.length := by
    apply length_le_of_nodup_subset hCGG_nd
    intro p hp
    have hp' := List.mem_eraseDups.mp hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp'
    obtain ⟨d0, h0, d1, h1, rfl⟩ := hp'
    exact hGG d0 d1 h0 h1
  let m := max L_FF.length (max L_GG.length L_GF.length)
  have hmFF : C_FF.length ≤ m := Nat.le_trans hCFF_le (Nat.le_max_left _ _)
  have hmGG : C_GG.length ≤ m := Nat.le_trans hCGG_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hmGF : L_GF.length ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hS_up : ∀ k, distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤ 2 * m ^ k + 2 * b ^ k := by
    intro k
    cases k with
    | zero =>
      have hlen : distinctSumCount 2 (minDigitSeq b 0 pi e) ≤ (allConsecSums 2 (minDigitSeq b 0 pi e)).length :=
        length_eraseDups_le _
      have hlen2 : (allConsecSums 2 (minDigitSeq b 0 pi e)).length = 3 := by
        simp [allConsecSums, List.range, List.range.loop, List.flatMap]
      simp only [Nat.pow_zero, Nat.mul_one]
      omega
    | succ k' =>
      have hsub := minDigit_subquadratic_bound b (k' + 1) (by omega) pi e hpat
        C_FF C_GG L_GF hCFF_nd hCFF_0 hCFF_neg hCFF_cov hCGG_nd hCGG_0 hCGG_neg hCGG_cov hGF
      have h1 : C_FF.length ^ (k' + 1) ≤ m ^ (k' + 1) := Nat.pow_le_pow_left hmFF _
      have h2 : C_GG.length ^ (k' + 1) ≤ m ^ (k' + 1) := Nat.pow_le_pow_left hmGG _
      have h3 : L_GF.length ^ (k' + 1) ≤ m ^ (k' + 1) := Nat.pow_le_pow_left hmGF _
      omega
  have hS_floor : ∀ k, 4 * b ^ (2 * k) * (2 * b ^ k - 1) <
      16 * (distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) *
            distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e)) := by
    intro k
    cases k with
    | zero =>
      have hp := minDigit_isPerm b 0 pi e hpat
      have hlin := dcd_linear_floor 2 (by omega) (minDigitSeq b 0 pi e)
        (fun i hi => (hp.1 i (by simpa using hi)).1)
        (fun i j hi hj => hp.2.1 i j (by simpa using hi) (by simpa using hj))
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hlin ⊢
      have : 9 ≤ distinctSumCount 2 (minDigitSeq b 0 pi e) * distinctSumCount 2 (minDigitSeq b 0 pi e) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    | succ k' =>
      have hbk : 2 ≤ b ^ (k' + 1) := by
        have h1 : b ^ 1 ≤ b ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb1 : b ^ 1 = b := Nat.pow_one b
        omega
      have hperm := minDigit_isPerm b (k' + 1) pi e hpat
      have hfl := (perm_min_lower_bound (2 * b ^ (k' + 1)) (by omega) _ hperm).2
      have heq : (2 * b ^ (k' + 1)) * (2 * b ^ (k' + 1)) = 4 * b ^ (2 * (k' + 1)) := by
        have hp2 : b ^ (2 * (k' + 1)) = b ^ (k' + 1) * b ^ (k' + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp2]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [← heq]; exact hfl
  exact E34TensorFloor.level_class_floor b m hb
    (fun k => distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e)) hS_up hS_floor

/-! ============================================================================
    PART 3: Mixed-Base `digitLaneSeq` Affine Planar Expansion & `GF` Law
    ============================================================================ -/

/-- Padded mixed-base sequence on `[0, 2 * b^k * M + r)`:
    `digitLaneSeq (b^k) M (digitVal b k pi) (yVal b k pi e)` on `[0, 2 * b^k * M)`,
    followed by `i + 1` on `[2 * b^k * M, 2 * b^k * M + r)`. -/
def mixedBasePaddedSeq (b k M : Nat) (pi e : Nat → Nat) (idx : Nat) : Nat :=
  if idx < 2 * b ^ k * M then
    digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e) idx
  else
    idx + 1

/-- Every valid base-`b` pattern yields valid upper tables `(digitVal, yVal)` for `B = b^k`. -/
theorem validUpperVY_of_pattern (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ValidUpperVY (b ^ k) (digitVal b k pi) (yVal b k pi e) :=
  ⟨fun u hu => digitVal_lt b pi e hpat k u hu,
   fun u1 u2 h1 h2 => digitVal_inj b pi e hpat k u1 u2 h1 h2,
   fun v hv => digitVal_surj b pi e hpat k v hv,
   fun u hu => yVal_bounds b pi e hpat k u hu,
   fun u1 u2 h1 h2 => yVal_inj b pi e hpat k u1 u2 h1 h2,
   fun y hlo hhi => yVal_surj b pi e hpat k y hlo hhi⟩

/-- `mixedBasePaddedSeq` is a valid permutation of `{1, …, 2 * b^k * M + r}` for every `M ≥ 2, r ≥ 0`. -/
theorem mixedBasePadded_isPerm (b k M r : Nat) (hM : 2 ≤ M) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    IsPerm (2 * b ^ k * M + r) (mixedBasePaddedSeq b k M pi e) := by
  have hb : 2 ≤ b := hpat.1
  have hB : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hbase := digitLane_isPerm (b ^ k) M hB hM (digitVal b k pi) (yVal b k pi e)
    (validUpperVY_of_pattern b k pi e hpat)
  let N0 := 2 * b ^ k * M
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold mixedBasePaddedSeq
    split
    · next hlt => have h1 := hbase.1 i hlt; omega
    · next hge => omega
  · intro i j hi hj heq
    unfold mixedBasePaddedSeq at heq
    split at heq <;> split at heq
    · next hi0 hj0 => exact hbase.2.1 i j hi0 hj0 heq
    · next hi0 hj0 => have := (hbase.1 i hi0).2; omega
    · next hi0 hj0 => have := (hbase.1 j hj0).2; omega
    · omega
  · intro y hy1 hy2
    by_cases hle : y ≤ N0
    · obtain ⟨i, hi, heq⟩ := hbase.2.2 y hy1 hle
      refine ⟨i, by omega, ?_⟩
      unfold mixedBasePaddedSeq
      split
      · exact heq
      · next hge => exact absurd hi hge
    · refine ⟨y - 1, by omega, ?_⟩
      unfold mixedBasePaddedSeq
      split
      · next hlt => omega
      · omega

/-- Appending `r` arbitrary entries to ANY sequence `v` adds at most `r * (N0 + r)` distinct run sums. -/
theorem append_tail_distinctSumCount_le (N0 r : Nat) (v : Nat → Nat) :
    distinctSumCount (N0 + r) v ≤ distinctSumCount N0 v + r * (N0 + r) := by
  let old := (allConsecSums N0 v).eraseDups
  let tail : List Nat :=
    (List.range r).flatMap (fun t =>
      (List.range (N0 + r)).map (fun u => segSum v u (N0 + t)))
  have htail_len : tail.length = r * (N0 + r) := by
    unfold tail
    rw [length_flatMap_eq]
    have hm : (List.range r).map (fun t => ((List.range (N0 + r)).map (fun u => segSum v u (N0 + t))).length) =
        (List.range r).map (fun _ => N0 + r) := by
      apply List.map_congr_left; intro _ _; simp
    rw [hm]
    have hsc : ∀ k, ((List.range k).map (fun _ => N0 + r)).sum = k * (N0 + r) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk]; simp [Nat.add_mul]
    exact hsc r
  have hsub : ∀ s ∈ (allConsecSums (N0 + r) v).eraseDups, s ∈ old ++ tail := by
    intro s hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (N0 + r) v s (List.mem_eraseDups.mp hs)
    rw [List.mem_append]
    by_cases hlt : u + d < N0
    · left
      rw [List.mem_eraseDups]
      exact seg_mem_all N0 v u d (by omega) (by omega)
    · right
      simp only [tail, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨u + d - N0, by omega, u, hu, ?_⟩
      have heq : N0 + (u + d - N0) = u + d := by omega
      rw [heq]
  have hle := length_le_of_nodup_subset (nodup_eraseDups _) hsub
  rw [List.length_append, htail_len] at hle
  exact hle

/-- Congruence of `rangeSum` on `[0, len)` when two functions agree on `< N0`. -/
private theorem rangeSum_congr_prefix (N0 : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < N0 → f i = g i) :
    ∀ a len, a + len ≤ N0 → rangeSum f a len = rangeSum g a len
  | _, 0, _ => rfl
  | a, len + 1, hb => by
    simp only [rangeSum, rangeSum_congr_prefix N0 f g h a len (by omega), h (a + len) (by omega)]

private theorem flatMap_congr_left {α β : Type} (f g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
               flatMap_congr_left f g l (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Congruence of `distinctSumCount` when two sequences agree on `< N0`. -/
private theorem distinctSumCount_congr (N0 : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < N0 → f i = g i) :
    distinctSumCount N0 f = distinctSumCount N0 g := by
  have hseg : ∀ u d, u + d < N0 → segSum f u (u + d) = segSum g u (u + d) := by
    intro u d hud
    have h1 := segSum_eq_rangeSum f u (d + 1) (by omega)
    have h2 := segSum_eq_rangeSum g u (d + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [h1, h2]
    exact rangeSum_congr_prefix N0 f g h u (d + 1) (by omega)
  have hall : allConsecSums N0 f = allConsecSums N0 g := by
    unfold allConsecSums
    apply flatMap_congr_left
    intro u hu
    have hu' := List.mem_range.mp hu
    apply List.map_congr_left
    intro d hd
    have hd' := List.mem_range.mp hd
    exact hseg u d (by omega)
  simp [distinctSumCount, hall]

/-- Exact prefix sum of an affine reading `t ↦ A0 * v t + B0`. -/
private theorem rangeSum_affine (A0 B0 : Nat) (v : Nat → Nat) :
    ∀ t, rangeSum (fun i => A0 * v i + B0) 0 t = A0 * rangeSum v 0 t + B0 * t
  | 0 => by simp [rangeSum]
  | t + 1 => by
    simp only [rangeSum, Nat.zero_add, rangeSum_affine A0 B0 v t, Nat.mul_add, Nat.mul_one]
    omega

/-- Exact interior pair sum of `digitLaneSeq B M V Y` for `i < M - 1`: `2 * B * M`. -/
private theorem digitLane_interior_pair_sum (B M : Nat) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) (u i : Nat) (hu : u < B) (hi : i < M - 1) :
    digitLaneSeq B M V Y (2 * (u * M + i)) + digitLaneSeq B M V Y (2 * (u * M + i) + 1) =
      2 * B * M := by
  have hVu : V u < B := hVY.1 u hu
  unfold digitLaneSeq
  have hm0 : 2 * (u * M + i) % 2 = 0 := Nat.mul_mod_right 2 _
  have hd0 : 2 * (u * M + i) / 2 = u * M + i := Nat.mul_div_right _ (by omega)
  have hm1 : (2 * (u * M + i) + 1) % 2 ≠ 0 := by omega
  have hd1 : (2 * (u * M + i) + 1) / 2 = u * M + i := by omega
  have hdiv : (u * M + i) / M = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < M), Nat.div_eq_of_lt (by omega : i < M), Nat.zero_add]
  have hmod : (u * M + i) % M = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < M)]
  simp only [hm0, hd0, hm1, hd1, hdiv, hmod, hi, ↓reduceIte]
  have hM_le : M * (V u + 1) ≤ B * M := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
  have h2BM : 2 * B * M = B * M + B * M := by
    have : 2 * B = B + B := by omega
    rw [this, Nat.add_mul]
  have hbound : 1 + M * V u + i ≤ 2 * B * M - 1 := by
    have : M * V u + M = M * (V u + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hBM : 2 ≤ B * M := by
      have : 1 * 2 ≤ B * M := Nat.mul_le_mul (by omega) hM; omega
    omega
  omega

/-- Exact boundary pair sum of `digitLaneSeq B M V Y` at `i = M - 1`: `M * (1 + V u + Y u)`. -/
private theorem digitLane_boundary_pair_sum (B M : Nat) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (u : Nat) :
    digitLaneSeq B M V Y (2 * (u * M + (M - 1))) + digitLaneSeq B M V Y (2 * (u * M + (M - 1)) + 1) =
      M * (1 + V u + Y u) := by
  unfold digitLaneSeq
  have hm0 : 2 * (u * M + (M - 1)) % 2 = 0 := Nat.mul_mod_right 2 _
  have hd0 : 2 * (u * M + (M - 1)) / 2 = u * M + (M - 1) := Nat.mul_div_right _ (by omega)
  have hm1 : (2 * (u * M + (M - 1)) + 1) % 2 ≠ 0 := by omega
  have hd1 : (2 * (u * M + (M - 1)) + 1) / 2 = u * M + (M - 1) := by omega
  have hdiv : (u * M + (M - 1)) / M = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < M), Nat.div_eq_of_lt (by omega : M - 1 < M), Nat.zero_add]
  have hmod : (u * M + (M - 1)) % M = M - 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
  have hnot : ¬ (M - 1 < M - 1) := by omega
  simp only [hm0, hd0, hm1, hd1, hdiv, hmod, hnot, ↓reduceIte]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  omega

/-- Exact even-index entry of `digitLaneSeq B M V Y` for ALL `i < M` (including `i = M - 1`!):
    `1 + M * V u + i`. -/
private theorem digitLane_even_entry (B M : Nat) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (u i : Nat) (hi : i < M) :
    digitLaneSeq B M V Y (2 * (u * M + i)) = 1 + M * V u + i := by
  unfold digitLaneSeq
  have hm0 : 2 * (u * M + i) % 2 = 0 := Nat.mul_mod_right 2 _
  have hd0 : 2 * (u * M + i) / 2 = u * M + i := Nat.mul_div_right _ (by omega)
  have hdiv : (u * M + i) / M = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < M), Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : (u * M + i) % M = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simp only [hm0, hd0, hdiv, hmod, ↓reduceIte]
  by_cases hlt : i < M - 1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hi_eq : i = M - 1 := by omega
    subst hi_eq
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (V u) M]
    omega

/-- Partial sum of `i` interior pairs inside block `u` (`i ≤ M - 1`). -/
private theorem digitLane_intra_block_sum (B M : Nat) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) (u : Nat) (hu : u < B) :
    ∀ i, i ≤ M - 1 →
      rangeSum (digitLaneSeq B M V Y) (2 * (u * M)) (2 * i) = 2 * B * M * i
  | 0, _ => by simp [rangeSum]
  | i + 1, hi => by
    have ih := digitLane_intra_block_sum B M hM V Y hVY u hu i (by omega)
    have hsplit : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [hsplit, rangeSum_add_eq, ih]
    have hidx : 2 * (u * M) + 2 * i = 2 * (u * M + i) := by omega
    rw [hidx]
    have hpair : rangeSum (digitLaneSeq B M V Y) (2 * (u * M + i)) 2 = 2 * B * M := by
      simp only [rangeSum, Nat.add_zero, Nat.zero_add]
      exact digitLane_interior_pair_sum B M hM V Y hVY u i hu (by omega)
    rw [hpair, Nat.mul_add, Nat.mul_one]

/-- Full block sum for block `u < B`: `2 * B * M * (M - 1) + M * (1 + V u + Y u)`. -/
private theorem digitLane_full_block_sum (B M : Nat) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) (u : Nat) (hu : u < B) :
    rangeSum (digitLaneSeq B M V Y) (2 * (u * M)) (2 * M) =
      2 * B * M * (M - 1) + M * (1 + V u + Y u) := by
  have h2M : 2 * M = 2 * (M - 1) + 2 := by omega
  rw [h2M, rangeSum_add_eq, digitLane_intra_block_sum B M hM V Y hVY u hu (M - 1) (Nat.le_refl _)]
  have hidx : 2 * (u * M) + 2 * (M - 1) = 2 * (u * M + (M - 1)) := by omega
  rw [hidx]
  have hpair : rangeSum (digitLaneSeq B M V Y) (2 * (u * M + (M - 1))) 2 = M * (1 + V u + Y u) := by
    simp only [rangeSum, Nat.add_zero, Nat.zero_add]
    exact digitLane_boundary_pair_sum B M hM V Y u
  rw [hpair]

/-- Exact block-boundary prefix sum of `digitLaneSeq (b^k) M (digitVal b k pi) (yVal b k pi e)`
    in terms of `minDigitSeq b k pi e`. -/
private theorem digitLane_prefix_block (b k M : Nat) (hM : 2 ≤ M) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    ∀ u, u ≤ b ^ k →
      rangeSum (digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e)) 0 (2 * (u * M)) =
        2 * b ^ k * M * (M - 1) * u + M * rangeSum (minDigitSeq b k pi e) 0 (2 * u)
  | 0, _ => by simp [rangeSum]
  | u + 1, hu => by
    have ih := digitLane_prefix_block b k M hM pi e hpat u (by omega)
    have hsplit : 2 * ((u + 1) * M) = 2 * (u * M) + 2 * M := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    rw [hsplit, rangeSum_add_eq, Nat.zero_add, ih,
        digitLane_full_block_sum (b ^ k) M hM _ _ (validUpperVY_of_pattern b k pi e hpat) u (by omega)]
    have hmd_split : 2 * (u + 1) = 2 * u + 2 := by omega
    rw [hmd_split, rangeSum_add_eq, Nat.zero_add]
    have hmd_pair : rangeSum (minDigitSeq b k pi e) (2 * u) 2 =
        1 + digitVal b k pi u + yVal b k pi e u := by
      simp only [rangeSum, Nat.add_zero, Nat.zero_add, minDigitSeq]
      have hm0 : 2 * u % 2 = 0 := Nat.mul_mod_right 2 u
      have hd0 : 2 * u / 2 = u := Nat.mul_div_right u (by omega)
      have hm1 : (2 * u + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * u + 1) / 2 = u := by omega
      simp only [hm0, hd0, hm1, hd1, ↓reduceIte, xVal]
    rw [hmd_pair]
    have hu1 : 2 * b ^ k * M * (M - 1) * (u + 1) =
        2 * b ^ k * M * (M - 1) * u + 2 * b ^ k * M * (M - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hM1 : M * (rangeSum (minDigitSeq b k pi e) 0 (2 * u) + (1 + digitVal b k pi u + yVal b k pi e u)) =
        M * rangeSum (minDigitSeq b k pi e) 0 (2 * u) + M * (1 + digitVal b k pi u + yVal b k pi e u) :=
      Nat.mul_add _ _ _
    rw [hu1, hM1]; omega

/-- Exact even-index prefix sum of `digitLaneSeq (b^k) M` at `2 * (u * M + i)` (`u < b^k, i < M`). -/
theorem digitLane_prefix_even (b k M : Nat) (hM : 2 ≤ M) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (u i : Nat) (hu : u < b ^ k) (hi : i < M) :
    rangeSum (digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e)) 0 (2 * (u * M + i)) =
      2 * b ^ k * M * ((M - 1) * u + i) + M * digitSum b (wF b k pi e) k u := by
  have hsplit : 2 * (u * M + i) = 2 * (u * M) + 2 * i := by omega
  rw [hsplit, rangeSum_add_eq, Nat.zero_add,
      digitLane_prefix_block b k M hM pi e hpat u (by omega),
      digitLane_intra_block_sum (b ^ k) M hM _ _ (validUpperVY_of_pattern b k pi e hpat) u hu i (by omega),
      minDigit_prefix_F b pi e hpat k u hu]
  rw [Nat.mul_add (2 * b ^ k * M), Nat.mul_assoc]
  omega

/-- Exact odd-index prefix sum of `digitLaneSeq (b^k) M` at `2 * (u * M + i) + 1` (`u < b^k, i < M`). -/
theorem digitLane_prefix_odd (b k M : Nat) (hM : 2 ≤ M) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (u i : Nat) (hu : u < b ^ k) (hi : i < M) :
    rangeSum (digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e)) 0 (2 * (u * M + i) + 1) =
      2 * b ^ k * M * ((M - 1) * u + i) + M * digitSum b (wG b k pi e) k u + i + 1 := by
  rw [rangeSum, Nat.zero_add, digitLane_prefix_even b k M hM pi e hpat u i hu hi,
      digitLane_even_entry (b ^ k) M hM _ _ u i hi]
  have hGF : digitSum b (wF b k pi e) k u + digitVal b k pi u = digitSum b (wG b k pi e) k u := by
    have h1 := minDigit_prefix_F b pi e hpat k u hu
    have h2 := minDigit_prefix_G b k pi e hpat u hu
    have hstep : rangeSum (minDigitSeq b k pi e) 0 (2 * u + 1) =
        rangeSum (minDigitSeq b k pi e) 0 (2 * u) + (1 + digitVal b k pi u) := by
      rw [rangeSum, Nat.zero_add]; unfold minDigitSeq
      have hm0 : 2 * u % 2 = 0 := Nat.mul_mod_right 2 u
      have hd0 : 2 * u / 2 = u := Nat.mul_div_right u (by omega)
      simp only [hm0, hd0, ↓reduceIte, xVal]
    omega
  have hmul : M * digitSum b (wF b k pi e) k u + M * digitVal b k pi u =
      M * digitSum b (wG b k pi e) k u := by
    rw [← Nat.mul_add, hGF]
  omega

/-- First coordinate of `sumVec b (digitPairs b (gfDigit b pi e) k a c)` equals `(c : Int) - (a : Int)`. -/
private theorem sumVec_fst_digitPairs (b : Nat) (hb : 2 ≤ b) (pi e : Nat → Nat) :
    ∀ k a c, a < b ^ k → c < b ^ k →
      (sumVec b (digitPairs b (gfDigit b pi e) k a c)).1 = (c : Int) - (a : Int)
  | 0, a, c, ha, hc => by
    simp only [Nat.pow_zero] at ha hc
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0; subst hc0; simp [digitPairs, sumVec]
  | k + 1, a, c, ha, hc => by
    have ha' : a / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [Nat.pow_succ] at ha; exact ha)
    have hc' : c / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [Nat.pow_succ] at hc; exact hc)
    have ih := sumVec_fst_digitPairs b hb pi e k (a / b) (c / b) ha' hc'
    simp only [digitPairs, sumVec, gfDigit, shear, gfPair]
    rw [ih]
    have ha_eq : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hc_eq : b * (c / b) + c % b = c := Nat.div_add_mod c b
    have ha_int : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
      exact_mod_cast ha_eq
    have hc_int : (b : Int) * ((c / b : Nat) : Int) + ((c % b : Nat) : Int) = (c : Int) := by
      exact_mod_cast hc_eq
    rw [Int.mul_sub]
    omega

/-- **Universal Affine Mixed-Base `GF`-Only Bound (`digitLane_affine_GF_bound`, `METH-93 (2)`):**
    For EVERY `b ≥ 2, k ≥ 1, M ≥ 2`, valid `(π, e)`, sheared digit set `D_GF` covering `gfDigit`,
    supporting box half-width `L_GF`, and **EVERY** affine reading `t ↦ A0 * v t + B0`
    (`#34` at `(1, 0)`, odd problem `2v + 1` at `(2, 1)`, `4v + 3` at `(4, 3)`):
      `distinctSumCount (2 * b^k * M) (fun t => A0 * digitLaneSeq ... t + B0) ≤
        |P_k(D_GF)| * M² + 4 * b^(2k) * M + 2 * b^k * M`. -/
theorem digitLane_affine_GF_bound (b k M A0 B0 : Nat) (hk : 1 ≤ k) (hM : 2 ≤ M)
    (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (D_GF : List (Int × Int))
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfDigit b pi e d0 d1 ∈ D_GF)
    (L_GF : Nat)
    (hsupp_GF : SuppMargin (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) 1) :
    distinctSumCount (2 * b ^ k * M)
        (fun t => A0 * digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e) t + B0) ≤
      (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat * (M * M) +
      4 * (b ^ k * b ^ k) * M + 2 * b ^ k * M := by
  have hb : 2 ≤ b := hpat.1
  let B := b ^ k
  let N0 := 2 * B * M
  let base := digitLaneSeq B M (digitVal b k pi) (yVal b k pi e)
  let seq : Nat → Nat := fun t => A0 * base t + B0
  let K : Int := ((2 * B : Nat) : Int)
  let ptsGF := boxPoints (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) (2 * L_GF)
  -- Explicit evaluation maps for the 4 pieces:
  -- (1) Even→Odd & Odd→Even combined via `|E_GF(pt, i1, i2)|`: length `|ptsGF| * M * M`
  let evalGF : Int × Int → Nat → Nat → Nat := fun pt i1 i2 =>
    ((A0 : Int) * (2 * (B : Int) * (M : Int) * (((M - 1 : Nat) : Int) * pt.1 + ((i2 : Int) - (i1 : Int))) +
        (M : Int) * evalPair K pt + (i2 : Int) + 1) +
      (B0 : Int) * (2 * (M : Int) * pt.1 + 2 * ((i2 : Int) - (i1 : Int)) + 1)).natAbs
  let covGF : List Nat :=
    ptsGF.flatMap (fun pt =>
      (List.range M).flatMap (fun i1 =>
        (List.range M).map (fun i2 => evalGF pt i1 i2)))
  -- (2) Even→Even via `(u1, u2, d)` (`d = i2 + M - i1 < 2*M`): length `B * B * (2 * M)`
  let evalFF : Nat → Nat → Nat → Nat := fun u1 u2 d =>
    ((A0 : Int) * (2 * (B : Int) * (M : Int) *
          ((((M - 1 : Nat) : Int) * ((u2 : Int) - (u1 : Int))) + ((d : Int) - (M : Int))) +
        (M : Int) * ((digitSum b (wF b k pi e) k u2 : Int) - (digitSum b (wF b k pi e) k u1 : Int))) +
      (B0 : Int) * (2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((d : Int) - (M : Int)))).natAbs
  let covFF : List Nat :=
    (List.range B).flatMap (fun u1 =>
      (List.range B).flatMap (fun u2 =>
        (List.range (2 * M)).map (fun d => evalFF u1 u2 d)))
  -- (3) Odd→Odd via `(u1, u2, d)` (`d = i2 + M - i1 < 2*M`): length `B * B * (2 * M)`
  let evalGG : Nat → Nat → Nat → Nat := fun u1 u2 d =>
    ((A0 : Int) * (2 * (B : Int) * (M : Int) *
          ((((M - 1 : Nat) : Int) * ((u2 : Int) - (u1 : Int))) + ((d : Int) - (M : Int))) +
        (M : Int) * ((digitSum b (wG b k pi e) k u2 : Int) - (digitSum b (wG b k pi e) k u1 : Int)) +
        ((d : Int) - (M : Int))) +
      (B0 : Int) * (2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((d : Int) - (M : Int)))).natAbs
  let covGG : List Nat :=
    (List.range B).flatMap (fun u1 =>
      (List.range B).flatMap (fun u2 =>
        (List.range (2 * M)).map (fun d => evalGG u1 u2 d)))
  -- (4) Boundary runs ending at `N0`: length `N0 = 2 * B * M`
  let covT : List Nat := (List.range N0).map (fun u => rangeSum seq 0 N0 - rangeSum seq 0 u)
  let cover : List Nat := covGF ++ covFF ++ covGG ++ covT
  have hev_GF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (gfDigit b pi e d0 d1) = (wG b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
    intro d0 d1 _ _
    change evalPair ((2 * b ^ k : Nat) : Int) (shear b (gfPair pi e d0 d1)) = _
    rw [evalPair_shear b k hb hk]
    simp only [evalPair, gfPair, wG, wF, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hdp_len : ∀ (a c : Nat), (digitPairs b (gfDigit b pi e) k a c).length = k := by
    intro a c
    have aux : ∀ m a c, (digitPairs b (gfDigit b pi e) m a c).length = m := by
      intro m; induction m with
      | zero => intro _ _; simp [digitPairs]
      | succ m ih => intro _ _; simp [digitPairs, ih]
    exact aux k a c
  have hdp_all : ∀ (a c : Nat) (p : Int × Int), p ∈ digitPairs b (gfDigit b pi e) k a c → p ∈ D_GF := by
    intro a c p hp
    have aux : ∀ m a c p, p ∈ digitPairs b (gfDigit b pi e) m a c → p ∈ D_GF := by
      intro m; induction m with
      | zero => intro _ _ _ h; simp [digitPairs] at h
      | succ m ih =>
        intro a c p h
        simp only [digitPairs, List.mem_cons] at h
        rcases h with rfl | htail
        · exact hGF_cov _ _ (Nat.mod_lt a (by omega)) (Nat.mod_lt c (by omega))
        · exact ih _ _ p htail
    exact aux k a c p hp
  have hsub : ∀ s ∈ (allConsecSums N0 seq).eraseDups, s ∈ cover := by
    intro s hs
    obtain ⟨t1, len, ht1, hlen, rfl⟩ := mem_all N0 seq s (List.mem_eraseDups.mp hs)
    have hseg := seg_eq seq t1 len
    let t2 := t1 + (len + 1)
    have ht2_def : t2 = t1 + (len + 1) := rfl
    have hseg_t2 : rangeSum seq 0 t2 = rangeSum seq 0 t1 + segSum seq t1 (t1 + len) := by
      rw [ht2_def]; exact hseg
    have hdiff : (segSum seq t1 (t1 + len) : Int) = (rangeSum seq 0 t2 : Int) - (rangeSum seq 0 t1 : Int) := by
      omega
    by_cases ht2_end : t2 = N0
    · have hmemT : segSum seq t1 (t1 + len) ∈ covT := by
        simp only [covT, List.mem_map, List.mem_range]
        refine ⟨t1, ht1, ?_⟩; rw [ht2_end] at hseg_t2; omega
      simp only [cover, List.mem_append]; exact Or.inr hmemT
    · have ht2_lt : t2 < N0 := by omega
      have hN0_eq : N0 = 2 * (B * M) := by dsimp only [N0]; rw [Nat.mul_assoc]
      let p1 := t1 / 2; let u1 := p1 / M; let i1 := p1 % M
      let p2 := t2 / 2; let u2 := p2 / M; let i2 := p2 % M
      have hp1_lt : p1 < B * M := by omega
      have hp2_lt : p2 < B * M := by omega
      have hu1_lt : u1 < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hp1_lt
      have hu2_lt : u2 < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hp2_lt
      have hi1_lt : i1 < M := Nat.mod_lt p1 (by omega)
      have hi2_lt : i2 < M := Nat.mod_lt p2 (by omega)
      have hp1_eq : u1 * M + i1 = p1 := by
        have := Nat.div_add_mod p1 M; rw [Nat.mul_comm] at this; exact this
      have hp2_eq : u2 * M + i2 = p2 := by
        have := Nat.div_add_mod p2 M; rw [Nat.mul_comm] at this; exact this
      by_cases e1 : t1 % 2 = 0 <;> by_cases e2 : t2 % 2 = 0
      · -- Even → Even (covFF)
        have ht1_eq : t1 = 2 * (u1 * M + i1) := by omega
        have ht2_eq : t2 = 2 * (u2 * M + i2) := by omega
        have hP1 : rangeSum seq 0 t1 =
            A0 * (2 * B * M * ((M - 1) * u1 + i1) + M * digitSum b (wF b k pi e) k u1) + B0 * t1 := by
          rw [rangeSum_affine, ht1_eq, digitLane_prefix_even b k M hM pi e hpat u1 i1 hu1_lt hi1_lt, ← ht1_eq]
        have hP2 : rangeSum seq 0 t2 =
            A0 * (2 * B * M * ((M - 1) * u2 + i2) + M * digitSum b (wF b k pi e) k u2) + B0 * t2 := by
          rw [rangeSum_affine, ht2_eq, digitLane_prefix_even b k M hM pi e hpat u2 i2 hu2_lt hi2_lt, ← ht2_eq]
        have hmemFF : segSum seq t1 (t1 + len) ∈ covFF := by
          simp only [covFF, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨u1, hu1_lt, u2, hu2_lt, i2 + M - i1, by omega, ?_⟩
          have hd_int : (((i2 + M - i1 : Nat) : Int) - (M : Int)) = (i2 : Int) - (i1 : Int) := by omega
          have ht_int : (t2 : Int) - (t1 : Int) = 2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((i2 : Int) - (i1 : Int)) := by
            have h1 : (t1 : Int) = 2 * ((u1 : Int) * (M : Int) + (i1 : Int)) := by exact_mod_cast ht1_eq
            have h2 : (t2 : Int) = 2 * ((u2 : Int) * (M : Int) + (i2 : Int)) := by exact_mod_cast ht2_eq
            rw [h1, h2, Int.mul_sub]; simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
          have heval_eq :
              ((A0 : Int) * (2 * (B : Int) * (M : Int) *
                  ((((M - 1 : Nat) : Int) * ((u2 : Int) - (u1 : Int))) + ((i2 : Int) - (i1 : Int))) +
                (M : Int) * ((digitSum b (wF b k pi e) k u2 : Int) - (digitSum b (wF b k pi e) k u1 : Int))) +
                (B0 : Int) * (2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((i2 : Int) - (i1 : Int)))) =
              (segSum seq t1 (t1 + len) : Int) := by
            rw [hdiff, hP1, hP2, ← ht_int]
            simp only [Int.natCast_add, Int.natCast_mul, natCast_two_int, Int.mul_add, Int.mul_sub]
            omega
          dsimp only [evalFF]
          rw [hd_int, heval_eq]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inr hmemFF))
      · -- Even → Odd (covGF with `(u1, u2)`, `(i1, i2)`)
        have ht1_eq : t1 = 2 * (u1 * M + i1) := by omega
        have ht2_eq : t2 = 2 * (u2 * M + i2) + 1 := by omega
        have hP1 : rangeSum seq 0 t1 =
            A0 * (2 * B * M * ((M - 1) * u1 + i1) + M * digitSum b (wF b k pi e) k u1) + B0 * t1 := by
          rw [rangeSum_affine, ht1_eq, digitLane_prefix_even b k M hM pi e hpat u1 i1 hu1_lt hi1_lt, ← ht1_eq]
        have hP2 : rangeSum seq 0 t2 =
            A0 * (2 * B * M * ((M - 1) * u2 + i2) + M * digitSum b (wG b k pi e) k u2 + i2 + 1) + B0 * t2 := by
          rw [rangeSum_affine, ht2_eq, digitLane_prefix_odd b k M hM pi e hpat u2 i2 hu2_lt hi2_lt, ← ht2_eq]
        let xs := digitPairs b (gfDigit b pi e) k u1 u2
        let pt := sumVec b xs
        have hpt_ex : expandP b D_GF k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_GF xs (hdp_all u1 u2)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsGF := by
          have hs' := hsupp_GF pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_fst : pt.1 = (u2 : Int) - (u1 : Int) := sumVec_fst_digitPairs b hb pi e k u1 u2 hu1_lt hu2_lt
        have hpt_ev : evalPair K pt = (digitSum b (wG b k pi e) k u2 : Int) - (digitSum b (wF b k pi e) k u1 : Int) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfDigit b pi e) K hev_GF hb k u1 u2]
        have hmemGF : segSum seq t1 (t1 + len) ∈ covGF := by
          simp only [covGF, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨pt, hpt_box, i1, hi1_lt, i2, hi2_lt, ?_⟩
          have ht_int : (t2 : Int) - (t1 : Int) = 2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((i2 : Int) - (i1 : Int)) + 1 := by
            have h1 : (t1 : Int) = 2 * ((u1 : Int) * (M : Int) + (i1 : Int)) := by exact_mod_cast ht1_eq
            have h2 : (t2 : Int) = 2 * ((u2 : Int) * (M : Int) + (i2 : Int)) + 1 := by exact_mod_cast ht2_eq
            rw [h1, h2, Int.mul_sub]; simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
          have heval_eq :
              ((A0 : Int) * (2 * (B : Int) * (M : Int) * (((M - 1 : Nat) : Int) * pt.1 + ((i2 : Int) - (i1 : Int))) +
                  (M : Int) * evalPair K pt + (i2 : Int) + 1) +
                (B0 : Int) * (2 * (M : Int) * pt.1 + 2 * ((i2 : Int) - (i1 : Int)) + 1)) =
              (segSum seq t1 (t1 + len) : Int) := by
            rw [hpt_fst, hpt_ev, hdiff, hP1, hP2, ← ht_int]
            simp only [Int.natCast_add, Int.natCast_mul, natCast_one_int, natCast_two_int, Int.mul_add, Int.mul_sub]
            omega
          dsimp only [evalGF]
          rw [heval_eq]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl hmemGF))
      · -- Odd → Even (covGF with SWAPPED `(u2, u1)`, `(i2, i1)` via `(-x).natAbs = x.natAbs`!)
        have ht1_eq : t1 = 2 * (u1 * M + i1) + 1 := by omega
        have ht2_eq : t2 = 2 * (u2 * M + i2) := by omega
        have hP1 : rangeSum seq 0 t1 =
            A0 * (2 * B * M * ((M - 1) * u1 + i1) + M * digitSum b (wG b k pi e) k u1 + i1 + 1) + B0 * t1 := by
          rw [rangeSum_affine, ht1_eq, digitLane_prefix_odd b k M hM pi e hpat u1 i1 hu1_lt hi1_lt, ← ht1_eq]
        have hP2 : rangeSum seq 0 t2 =
            A0 * (2 * B * M * ((M - 1) * u2 + i2) + M * digitSum b (wF b k pi e) k u2) + B0 * t2 := by
          rw [rangeSum_affine, ht2_eq, digitLane_prefix_even b k M hM pi e hpat u2 i2 hu2_lt hi2_lt, ← ht2_eq]
        let xs := digitPairs b (gfDigit b pi e) k u2 u1
        let pt := sumVec b xs
        have hpt_ex : expandP b D_GF k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_GF xs (hdp_all u2 u1)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsGF := by
          have hs' := hsupp_GF pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_fst : pt.1 = (u1 : Int) - (u2 : Int) := sumVec_fst_digitPairs b hb pi e k u2 u1 hu2_lt hu1_lt
        have hpt_ev : evalPair K pt = (digitSum b (wG b k pi e) k u1 : Int) - (digitSum b (wF b k pi e) k u2 : Int) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfDigit b pi e) K hev_GF hb k u2 u1]
        have hmemGF : segSum seq t1 (t1 + len) ∈ covGF := by
          simp only [covGF, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨pt, hpt_box, i2, hi2_lt, i1, hi1_lt, ?_⟩
          have ht_int : (t1 : Int) - (t2 : Int) = 2 * (M : Int) * ((u1 : Int) - (u2 : Int)) + 2 * ((i1 : Int) - (i2 : Int)) + 1 := by
            have h1 : (t1 : Int) = 2 * ((u1 : Int) * (M : Int) + (i1 : Int)) + 1 := by exact_mod_cast ht1_eq
            have h2 : (t2 : Int) = 2 * ((u2 : Int) * (M : Int) + (i2 : Int)) := by exact_mod_cast ht2_eq
            rw [h1, h2, Int.mul_sub]; simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
          have heval_eq :
              ((A0 : Int) * (2 * (B : Int) * (M : Int) * (((M - 1 : Nat) : Int) * pt.1 + ((i1 : Int) - (i2 : Int))) +
                  (M : Int) * evalPair K pt + (i1 : Int) + 1) +
                (B0 : Int) * (2 * (M : Int) * pt.1 + 2 * ((i1 : Int) - (i2 : Int)) + 1)) =
              -(segSum seq t1 (t1 + len) : Int) := by
            rw [hpt_fst, hpt_ev, hdiff, hP1, hP2, ← ht_int]
            simp only [Int.natCast_add, Int.natCast_mul, natCast_one_int, natCast_two_int, Int.mul_add, Int.mul_sub]
            omega
          dsimp only [evalGF]
          rw [heval_eq]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl hmemGF))
      · -- Odd → Odd (covGG)
        have ht1_eq : t1 = 2 * (u1 * M + i1) + 1 := by omega
        have ht2_eq : t2 = 2 * (u2 * M + i2) + 1 := by omega
        have hP1 : rangeSum seq 0 t1 =
            A0 * (2 * B * M * ((M - 1) * u1 + i1) + M * digitSum b (wG b k pi e) k u1 + i1 + 1) + B0 * t1 := by
          rw [rangeSum_affine, ht1_eq, digitLane_prefix_odd b k M hM pi e hpat u1 i1 hu1_lt hi1_lt, ← ht1_eq]
        have hP2 : rangeSum seq 0 t2 =
            A0 * (2 * B * M * ((M - 1) * u2 + i2) + M * digitSum b (wG b k pi e) k u2 + i2 + 1) + B0 * t2 := by
          rw [rangeSum_affine, ht2_eq, digitLane_prefix_odd b k M hM pi e hpat u2 i2 hu2_lt hi2_lt, ← ht2_eq]
        have hmemGG : segSum seq t1 (t1 + len) ∈ covGG := by
          simp only [covGG, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨u1, hu1_lt, u2, hu2_lt, i2 + M - i1, by omega, ?_⟩
          have hd_int : (((i2 + M - i1 : Nat) : Int) - (M : Int)) = (i2 : Int) - (i1 : Int) := by omega
          have ht_int : (t2 : Int) - (t1 : Int) = 2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((i2 : Int) - (i1 : Int)) := by
            have h1 : (t1 : Int) = 2 * ((u1 : Int) * (M : Int) + (i1 : Int)) + 1 := by exact_mod_cast ht1_eq
            have h2 : (t2 : Int) = 2 * ((u2 : Int) * (M : Int) + (i2 : Int)) + 1 := by exact_mod_cast ht2_eq
            rw [h1, h2, Int.mul_sub]; simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
          have heval_eq :
              ((A0 : Int) * (2 * (B : Int) * (M : Int) *
                  ((((M - 1 : Nat) : Int) * ((u2 : Int) - (u1 : Int))) + ((i2 : Int) - (i1 : Int))) +
                (M : Int) * ((digitSum b (wG b k pi e) k u2 : Int) - (digitSum b (wG b k pi e) k u1 : Int)) +
                ((i2 : Int) - (i1 : Int))) +
                (B0 : Int) * (2 * (M : Int) * ((u2 : Int) - (u1 : Int)) + 2 * ((i2 : Int) - (i1 : Int)))) =
              (segSum seq t1 (t1 + len) : Int) := by
            rw [hdiff, hP1, hP2, ← ht_int]
            simp only [Int.natCast_add, Int.natCast_mul, natCast_one_int, natCast_two_int, Int.mul_add, Int.mul_sub]
            omega
          dsimp only [evalGG]
          rw [hd_int, heval_eq]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inr hmemGG)
  -- Length bounds for the 4 pieces of `cover`:
  have hsum_const : ∀ (c : Nat) (l : List Nat), (l.map (fun _ => c)).sum = l.length * c := by
    intro c l; induction l with
    | nil => simp
    | cons _ rest ihr => simp [List.sum_cons, ihr, Nat.add_mul]; omega
  have hsum_const_gen : ∀ {α : Type} (c : Nat) (l : List α), (l.map (fun _ => c)).sum = l.length * c := by
    intro α c l; induction l with
    | nil => simp
    | cons _ rest ihr => simp [List.sum_cons, ihr, Nat.add_mul]; omega
  have hlen_GF : covGF.length = ptsGF.length * (M * M) := by
    unfold covGF
    rw [length_flatMap_eq]
    have hinner : ∀ pt : Int × Int,
        ((List.range M).flatMap (fun i1 => (List.range M).map (fun i2 => evalGF pt i1 i2))).length = M * M := by
      intro pt; rw [length_flatMap_eq]
      have hm : (List.range M).map (fun i1 => ((List.range M).map (fun i2 => evalGF pt i1 i2)).length) =
          (List.range M).map (fun _ => M) := by
        apply List.map_congr_left; intro _ _; simp
      rw [hm, hsum_const, List.length_range]
    have houter : ptsGF.map (fun pt => ((List.range M).flatMap (fun i1 => (List.range M).map (fun i2 => evalGF pt i1 i2))).length) =
        ptsGF.map (fun _ => M * M) := by
      apply List.map_congr_left; intro pt _; exact hinner pt
    rw [houter, hsum_const_gen]
  have hlen_FF : covFF.length = B * B * (2 * M) := by
    unfold covFF
    rw [length_flatMap_eq]
    have hinner : ∀ u1 : Nat,
        ((List.range B).flatMap (fun u2 => (List.range (2 * M)).map (fun d => evalFF u1 u2 d))).length = B * (2 * M) := by
      intro u1; rw [length_flatMap_eq]
      have hm : (List.range B).map (fun u2 => ((List.range (2 * M)).map (fun d => evalFF u1 u2 d)).length) =
          (List.range B).map (fun _ => 2 * M) := by
        apply List.map_congr_left; intro _ _; simp
      rw [hm, hsum_const, List.length_range]
    have houter : (List.range B).map (fun u1 => ((List.range B).flatMap (fun u2 => (List.range (2 * M)).map (fun d => evalFF u1 u2 d))).length) =
        (List.range B).map (fun _ => B * (2 * M)) := by
      apply List.map_congr_left; intro u1 _; exact hinner u1
    rw [houter, hsum_const, List.length_range, Nat.mul_assoc]
  have hlen_GG : covGG.length = B * B * (2 * M) := by
    unfold covGG
    rw [length_flatMap_eq]
    have hinner : ∀ u1 : Nat,
        ((List.range B).flatMap (fun u2 => (List.range (2 * M)).map (fun d => evalGG u1 u2 d))).length = B * (2 * M) := by
      intro u1; rw [length_flatMap_eq]
      have hm : (List.range B).map (fun u2 => ((List.range (2 * M)).map (fun d => evalGG u1 u2 d)).length) =
          (List.range B).map (fun _ => 2 * M) := by
        apply List.map_congr_left; intro _ _; simp
      rw [hm, hsum_const, List.length_range]
    have houter : (List.range B).map (fun u1 => ((List.range B).flatMap (fun u2 => (List.range (2 * M)).map (fun d => evalGG u1 u2 d))).length) =
        (List.range B).map (fun _ => B * (2 * M)) := by
      apply List.map_congr_left; intro u1 _; exact hinner u1
    rw [houter, hsum_const, List.length_range, Nat.mul_assoc]
  have hlen_T : covT.length = 2 * B * M := by simp [covT, N0]
  have hpts_len : ptsGF.length = (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat := by
    rw [← length_boxPoints_eq_cntPat (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF)]; rfl
  have hle := length_le_of_nodup_subset (nodup_eraseDups _) hsub
  simp only [cover, List.length_append, hlen_GF, hlen_FF, hlen_GG, hlen_T, hpts_len] at hle
  have h4 : B * B * (2 * M) + B * B * (2 * M) = 4 * (B * B) * M := by
    have h22 : (4 : Nat) = 2 + 2 := rfl
    rw [h22, Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hle' : ((allConsecSums N0 seq).eraseDups).length ≤
      (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat * (M * M) +
        (B * B * (2 * M) + B * B * (2 * M)) + 2 * B * M := by omega
  rw [h4] at hle'
  exact hle'

/-! ============================================================================
    PART 4: All-`n` `BND-30 ✓` & `BND-26 ✓` (`O(n^{1181/653}) < O(n^{1.80858})`, `C = 6`)
    ============================================================================ -/

/-- Base-14 `GF` sheared digit set & 3-state overlap automaton certificate (`P_GF = 1049336 / 10000`),
    reusing `DigitAutomatonBounds.automaton_lyapunov_toNat`. -/
private def b14_D_GF : List (Int × Int) :=
  [(-13, -3), (-12, -3), (-11, -3), (-10, -3), (-10, -2), (-9, -3), (-9, -2), (-9, -1),
   (-8, -2), (-8, -1), (-8, 0), (-7, -1), (-7, 0), (-7, 2), (-7, 7), (-6, 0), (-6, 2), (-6, 7),
   (-6, 8), (-5, 1), (-5, 2), (-5, 7), (-5, 8), (-4, 2), (-4, 3), (-4, 8), (-3, 2), (-3, 3),
   (-3, 4), (-3, 8), (-3, 9), (-2, 0), (-2, 2), (-2, 3), (-2, 4), (-2, 5), (-2, 6), (-2, 8),
   (-2, 9), (-2, 10), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7),
   (-1, 8), (-1, 9), (-1, 10), (-1, 11), (-1, 12), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
   (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (1, 1), (1, 2),
   (1, 4), (1, 5), (1, 7), (1, 8), (1, 10), (1, 11), (1, 12), (1, 13), (2, 2), (2, 5), (2, 8),
   (2, 11), (2, 12), (2, 13), (3, 3), (3, 9), (3, 12), (3, 13), (4, 4), (4, 10), (4, 11), (4, 13),
   (5, 5), (5, 11), (5, 12), (5, 13), (6, 11), (6, 12), (6, 13), (7, 11), (7, 12), (7, 13),
   (8, 11), (8, 12), (8, 13), (9, 9), (9, 12), (9, 13), (10, 10), (10, 13), (11, 11), (12, 12),
   (13, 13)]

private def b14_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [(0, 0)], [], [], [(0, 0)], [], [], [(0, 0)], [], [], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [(0, 0)], [], [], [], [], [], [(0, 0)], [], [(-1, -1)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [(0, 0)], [], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(0, 0)]],
  [[], [], [], [], [], [(0, 0)], [], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [], [], [], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [], [], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [], [], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, 0)], [(-1, 0)], [(0, 0)], [], [], [(0, 0)], [(0, 0)]],
  [[], [], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, 0)], [], [(0, 0)], [], [], [(0, 0)]],
  [[], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(-1, 0)], [(-1, 0)], [], [(0, 0)], [], []],
  [[(-1, 0)], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def b14_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)]]
private def b14_mat_GF : List (List Int) := [[112, -9, 0], [84, -3, 1], [80, -4, 2]]
private def b14_w_GF : List Int := [1000000, -83354, -809]

private theorem b14_valid : ValidPattern 14 pat14_pi pat14_e :=
  validPattern_of_check 14 pat14_pi pat14_e (by decide)

set_option maxRecDepth 4096 in
/-- Certified `GF` growth bound for base-14 `PATTERNS[14]`:
    for EVERY `k ≥ 1`, `M ≥ 2`, and EVERY affine reading `A0 * v + B0`:
      `distinctSumCount (2 * 14^k * M) (fun t => A0 * digitLaneSeq ... t + B0) * 10000^k ≤
        2 * 1049336^k * M² + (4 * 14^(2k) * M + 2 * 14^k * M) * 10000^k`. -/
theorem base14_GF_lane_affine_bound (k M A0 B0 : Nat) (hk : 1 ≤ k) (hM : 2 ≤ M) :
    distinctSumCount (2 * 14 ^ k * M)
        (fun t => A0 * digitLaneSeq (14 ^ k) M (digitVal 14 k pat14_pi) (yVal 14 k pat14_pi pat14_e) t + B0) *
        10000 ^ k ≤
      2 * 1049336 ^ k * (M * M) +
      (4 * (14 ^ k * 14 ^ k) * M + 2 * 14 ^ k * M) * 10000 ^ k := by
  have hGF_cov : ∀ d0 d1, d0 < 14 → d1 < 14 → gfDigit 14 pat14_pi pat14_e d0 d1 ∈ b14_D_GF :=
    all_range_cov 14 _ _ (by decide)
  have hGF_bnd : ∀ p ∈ b14_D_GF, -13 ≤ p.1 ∧ p.1 ≤ 13 ∧ -13 ≤ p.2 ∧ p.2 ≤ 13 :=
    all_D_bounds 13 _ (by decide)
  have hGF_supp : SuppMargin (expandP 14 b14_D_GF k) (-((2 * 14 ^ k : Nat) : Int)) (2 * (2 * 14 ^ k)) 1 := by
    have hs := expandP_suppMargin 14 1 13 2 (by omega) (by omega) (by omega) b14_D_GF hGF_bnd k
    have hlo : -((2 : Nat) : Int) * ((14 : Nat) : Int) ^ k = -((2 * 14 ^ k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
    have hw : 2 * 2 * 14 ^ k = 2 * (2 * 14 ^ k) := Nat.mul_assoc 2 2 (14 ^ k)
    rwa [hlo, hw] at hs
  have hplane := digitLane_affine_GF_bound 14 k M A0 B0 hk hM pat14_pi pat14_e b14_valid
    b14_D_GF hGF_cov (2 * 14 ^ k) hGF_supp
  have hGF_mul :
      (cntPat (expandP 14 b14_D_GF k) [(0, 0)] (-((2 * 14 ^ k : Nat) : Int)) (2 * (2 * 14 ^ k))).toNat * 10000 ^ k ≤
      2 * 1049336 ^ k :=
    automaton_lyapunov_toNat 14 1 13 2 (by omega) (by omega) (by omega)
      b14_D_GF hGF_bnd b14_tbl_GF (by decide) b14_st_GF b14_mat_GF b14_w_GF 1049336 10000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  have hS_mul := Nat.mul_le_mul_right (10000 ^ k) hplane
  rw [Nat.add_mul, Nat.add_mul] at hS_mul
  have h1 :
      (cntPat (expandP 14 b14_D_GF k) [(0, 0)] (-((2 * 14 ^ k : Nat) : Int)) (2 * (2 * 14 ^ k))).toNat * (M * M) * 10000 ^ k ≤
      2 * 1049336 ^ k * (M * M) := by
    calc _ = ((cntPat (expandP 14 b14_D_GF k) [(0, 0)] (-((2 * 14 ^ k : Nat) : Int)) (2 * (2 * 14 ^ k))).toNat * 10000 ^ k) * (M * M) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (2 * 1049336 ^ k) * (M * M) := Nat.mul_le_mul_right (M * M) hGF_mul
  rw [Nat.add_mul]
  omega

/-- Binary exponentiation for fast pure-kernel verification of high-exponent `Nat` certificates. -/
private def fastPow (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let half := fastPow a ((n + 1) / 2)
    if (n + 1) % 2 = 0 then half * half else a * (half * half)

private theorem fastPow_eq (a : Nat) : ∀ n, fastPow a n = a ^ n
  | 0 => by unfold fastPow; rfl
  | n + 1 => by
    unfold fastPow
    rw [fastPow_eq a ((n + 1) / 2)]
    by_cases he : (n + 1) % 2 = 0
    · simp only [he, ↓reduceIte, ← Nat.pow_add]
      have hsum : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [hsum]
    · simp only [he, ↓reduceIte, ← Nat.pow_add]
      have h1 : a * a ^ ((n + 1) / 2 + (n + 1) / 2) = a ^ (((n + 1) / 2 + (n + 1) / 2) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsum : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [h1, hsum]

/-- Certified numerical inequalities for `(u, v) = (528, 653)` (`1181 / 653 = 1.808575804… < 1.80858`),
    verified purely by Lean's kernel via binary exponentiation `fastPow`. -/
private theorem bnd30_cert_k1 : 14 ^ 653 ≤ 4096 ^ 528 := by
  rw [← fastPow_eq, ← fastPow_eq]; decide +kernel

private theorem bnd30_cert_exp : 14 ^ 125 * 131167 ^ 528 ≤ 245000 ^ 528 := by
  rw [← fastPow_eq, ← fastPow_eq, ← fastPow_eq]; decide +kernel

private theorem bnd30_cert_c1 : 14 ^ 125 ≤ 2 ^ 528 := by
  rw [← fastPow_eq, ← fastPow_eq]; decide +kernel

private theorem bnd30_cert_n0 : 4 ^ 653 ≤ 4096 ^ 125 := by
  rw [← fastPow_eq, ← fastPow_eq]; decide +kernel

private theorem bnd30_cert_small : 4096 ^ 125 ≤ 6 ^ 653 := by
  rw [← fastPow_eq, ← fastPow_eq]; decide +kernel

/-- Pure `Nat` helper: for `n ≥ 4096`, find the largest `k ≥ 1` with `14^(653 * k) ≤ n^528`. -/
private theorem exists_optimal_k (n : Nat) (hn : 4096 ≤ n) :
    ∃ k : Nat, 1 ≤ k ∧ 14 ^ (653 * k) ≤ n ^ 528 ∧ n ^ 528 < 14 ^ (653 * (k + 1)) := by
  have hk1 : 14 ^ 653 ≤ n ^ 528 :=
    Nat.le_trans bnd30_cert_k1 (Nat.pow_le_pow_left hn 528)
  have haux : ∀ F : Nat, n ^ 528 < 14 ^ (653 * (F + 1)) →
      ∃ k : Nat, 1 ≤ k ∧ 14 ^ (653 * k) ≤ n ^ 528 ∧ n ^ 528 < 14 ^ (653 * (k + 1)) := by
    intro F
    induction F with
    | zero =>
      intro hlt; exfalso
      have : 653 * 1 = 653 := by omega
      rw [this] at hlt; omega
    | succ F' ih =>
      intro hlt
      by_cases hprev : n ^ 528 < 14 ^ (653 * (F' + 1))
      · exact ih hprev
      · exact ⟨F' + 1, by omega, by omega, hlt⟩
  have hlt_pow2 : ∀ x : Nat, x < 2 ^ x := by
    intro x; induction x with
    | zero => simp
    | succ x ihx =>
      rw [Nat.pow_succ]; omega
  have hfuel : n ^ 528 < 14 ^ (653 * (n ^ 528 + 1)) := by
    have h1 := hlt_pow2 (n ^ 528)
    have h2 : 2 ^ (n ^ 528) ≤ 2 ^ (653 * (n ^ 528 + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (653 * (n ^ 528 + 1)) ≤ 14 ^ (653 * (n ^ 528 + 1)) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  exact haux (n ^ 528) hfuel

/-- Pure `Nat` helper: `a^p ≤ b^p → a ≤ b` for `1 ≤ p`. -/
private theorem le_of_pow_le_pow {a b p : Nat} (hp : 1 ≤ p) (h : a ^ p ≤ b ^ p) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro hlt
  have hst : b ^ p < a ^ p := by
    cases p with
    | zero => omega
    | succ q =>
      clear hp h
      induction q with
      | zero => simpa using hlt
      | succ q ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : b ^ (q + 1) * b ≤ b ^ (q + 1) * a := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
        have h2 : b ^ (q + 1) * a < a ^ (q + 1) * a :=
          Nat.mul_lt_mul_of_pos_right ih (Nat.zero_lt_of_lt hlt)
        exact Nat.lt_of_le_of_lt h1 h2
  omega

/-- Pure `Nat` helper: `(a * b)^p = a^p * b^p`. -/
private theorem mul_pow_eq (a b p : Nat) : (a * b) ^ p = a ^ p * b ^ p := Nat.mul_pow a b p

/-- Trivial upper bound `distinctSumCount n v ≤ n * n` for every `n ≥ 1` and `v : Nat → Nat`. -/
private theorem distinctSumCount_le_sq (n : Nat) (v : Nat → Nat) :
    distinctSumCount n v ≤ n * n := by
  have h1 : distinctSumCount n v ≤ (allConsecSums n v).length :=
    length_eraseDups_le _
  have h2 : (allConsecSums n v).length ≤ n * n := by
    unfold allConsecSums
    rw [length_flatMap_eq]
    have hle := sum_map_le_const (fun i => ((List.range (n - i)).map (fun d => segSum v i (i + d))).length)
      n (List.range n) (fun i _ => by simp)
    rw [List.length_range] at hle
    exact hle
  exact Nat.le_trans h1 h2

/-- **All-`n` Unified Sub-Quadratic Upper Bound (`all_n_affine_subquadratic_bound`, `BND-30 ✓` & `BND-26 ✓`):**
    Scopes **`MIN-ALL`** and **`MIN-ODD-ALL`**:
    For **EVERY `n ≥ 1`**, there exists a permutation `π` of `{1, …, n}` (`IsPerm n π`) such that
    for **EVERY** affine reading `A0 * π + B0` (simultaneously `#34` at `(1, 0)`, the odd problem
    `2v + 1` at `(2, 1)`, and `4v + 3` at `(4, 3)`):
      `(distinctSumCount n (fun i => A0 * π i + B0)) ^ 653 ≤ 6 ^ 653 * n ^ 1181`
    (`1181 / 653 = 1.808575804… < 1.80858`, explicit constant `C = 6`, zero `Real`, pure `Nat`). -/
theorem all_n_affine_subquadratic_bound (n : Nat) (hn : 1 ≤ n) :
    ∃ π : Nat → Nat, IsPerm n π ∧
      ∀ A0 B0 : Nat,
        (distinctSumCount n (fun i => A0 * π i + B0)) ^ 653 ≤ 6 ^ 653 * n ^ 1181 := by
  by_cases hsmall : n < 4096
  · -- Small `1 ≤ n < 4096`: identity permutation `i ↦ i + 1` satisfies `S ≤ n² ≤ 6 * n^{1181/653}`!
    refine ⟨fun i => i + 1,
      ⟨fun i hi => by dsimp only; omega,
       fun i j _ _ h => by dsimp only at h; omega,
       fun y hy1 hy2 => ⟨y - 1, by omega, by dsimp only; omega⟩⟩,
      fun A0 B0 => ?_⟩
    have hle : distinctSumCount n (fun i => A0 * (i + 1) + B0) ≤ n * n := distinctSumCount_le_sq n _
    have hpow := Nat.pow_le_pow_left hle 653
    have hnn : (n * n) ^ 653 = n ^ 125 * n ^ 1181 := by
      rw [mul_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
    have h125 : n ^ 125 ≤ 6 ^ 653 := Nat.le_trans (Nat.pow_le_pow_left (by omega) 125) bnd30_cert_small
    calc (distinctSumCount n (fun i => A0 * (i + 1) + B0)) ^ 653
        ≤ (n * n) ^ 653 := hpow
      _ = n ^ 125 * n ^ 1181 := hnn
      _ ≤ 6 ^ 653 * n ^ 1181 := Nat.mul_le_mul_right _ h125
  · -- Large `n ≥ 4096`: mixed-base `14^k × M` + `r`-tail padding with optimal `k ≥ 1`
    have hn_ge : 4096 ≤ n := by omega
    obtain ⟨k, hk1, hk_lo, hk_hi⟩ := exists_optimal_k n hn_ge
    let B := 14 ^ k
    have hB_pos : 1 ≤ B := Nat.one_le_pow k 14 (by omega)
    have hB_pow : B ^ 653 = 14 ^ (653 * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
    -- Show `4 * B ≤ n` from `4^653 * B^653 ≤ 4096^125 * n^528 ≤ n^125 * n^528 = n^653`
    have h4B_le_n : 4 * B ≤ n := by
      apply le_of_pow_le_pow (p := 653) (by omega)
      rw [mul_pow_eq, hB_pow]
      have h1 : 4 ^ 653 * 14 ^ (653 * k) ≤ 4096 ^ 125 * n ^ 528 :=
        Nat.mul_le_mul bnd30_cert_n0 hk_lo
      have h2 : 4096 ^ 125 * n ^ 528 ≤ n ^ 125 * n ^ 528 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn_ge 125)
      have h3 : n ^ 125 * n ^ 528 = n ^ 653 := by rw [← Nat.pow_add]
      omega
    let M := n / (2 * B)
    have hM2 : 2 ≤ M := by
      have : 2 * (2 * B) ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * B)).mpr this
    let N0 := 2 * B * M
    let r := n - N0
    have hN0_le : N0 ≤ n := by
      have := Nat.mul_div_le n (2 * B)
      simpa [N0, M, Nat.mul_assoc] using this
    have hn_eq : N0 + r = n := by omega
    have hr_lt : r < 2 * B := by
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * B)
      have hdm := Nat.div_add_mod n (2 * B)
      have hN0_eq : N0 = 2 * B * (n / (2 * B)) := rfl
      omega
    let π := mixedBasePaddedSeq 14 k M pat14_pi pat14_e
    have hperm : IsPerm n π := by
      rw [← hn_eq]; exact mixedBasePadded_isPerm 14 k M r hM2 pat14_pi pat14_e b14_valid
    refine ⟨π, hperm, fun A0 B0 => ?_⟩
    let v_aff : Nat → Nat := fun i => A0 * π i + B0
    have htail : distinctSumCount n v_aff ≤ distinctSumCount N0 v_aff + r * n := by
      have h := append_tail_distinctSumCount_le N0 r v_aff
      rw [hn_eq] at h; exact h
    have hcong : distinctSumCount N0 v_aff =
        distinctSumCount N0 (fun i => A0 * digitLaneSeq B M (digitVal 14 k pat14_pi) (yVal 14 k pat14_pi pat14_e) i + B0) := by
      apply distinctSumCount_congr N0
      intro i hi
      simp [v_aff, π, mixedBasePaddedSeq, hi, B, N0]
    rw [hcong] at htail
    have hGF := base14_GF_lane_affine_bound k M A0 B0 hk1 hM2
    let Qk := 10000 ^ k
    have hQk_pos : 0 < Qk := by have := Nat.one_le_pow k 10000 (by omega); omega
    have h4B2M : 4 * (B * B) * M ≤ 2 * B * n := by
      have h4eq : 4 * (B * B) * M = 2 * B * N0 := by
        have h22 : (4 : Nat) = 2 * 2 := rfl
        dsimp only [N0]; rw [h22]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [h4eq]; exact Nat.mul_le_mul_left (2 * B) hN0_le
    have h2BM : 2 * B * M ≤ B * n := by
      have h1 : 2 * B * M ≤ n := hN0_le
      have h2 : n ≤ B * n := by
        have := Nat.mul_le_mul_right n hB_pos; simpa using this
      omega
    have hrn : r * n ≤ 2 * B * n := Nat.mul_le_mul_right n (by omega)
    let P_term := 2 * 1049336 ^ k * (M * M)
    let E_term := 5 * B * n * Qk
    have hS_Qk : distinctSumCount n v_aff * Qk ≤ P_term + E_term := by
      have hm1 := Nat.mul_le_mul_right Qk htail
      rw [Nat.add_mul] at hm1
      have hlin : (4 * (B * B) * M + 2 * B * M) * Qk + r * n * Qk ≤ E_term := by
        have h5Bn : 2 * B * n + B * n + 2 * B * n = 5 * B * n := by
          have h5 : (5 : Nat) = 2 + 1 + 2 := rfl
          rw [h5, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hsum : 4 * (B * B) * M + 2 * B * M + r * n ≤ 5 * B * n := by omega
        calc (4 * (B * B) * M + 2 * B * M) * Qk + r * n * Qk
            = (4 * (B * B) * M + 2 * B * M + r * n) * Qk := (Nat.add_mul _ _ _).symm
          _ ≤ (5 * B * n) * Qk := Nat.mul_le_mul_right Qk hsum
      calc distinctSumCount n v_aff * Qk
          ≤ distinctSumCount N0 (fun i => A0 * digitLaneSeq B M (digitVal 14 k pat14_pi) (yVal 14 k pat14_pi pat14_e) i + B0) * Qk + r * n * Qk := hm1
        _ ≤ (P_term + (4 * (B * B) * M + 2 * B * M) * Qk) + r * n * Qk := Nat.add_le_add_right hGF _
        _ = P_term + ((4 * (B * B) * M + 2 * B * M) * Qk + r * n * Qk) := Nat.add_assoc _ _ _
        _ ≤ P_term + E_term := Nat.add_le_add_left hlin P_term
    -- Bound 1: `P_term ^ 653 ≤ Qk ^ 653 * n ^ 1181`
    have hP_pow : P_term ^ 653 ≤ Qk ^ 653 * n ^ 1181 := by
      have hP_lin : 2 * 245000 ^ k * P_term ≤ 131167 ^ k * (n * n) * Qk := by
        have h4BM : 4 * (B * B) * (M * M) ≤ n * n := by
          have hN2 : 4 * (B * B) * (M * M) = N0 * N0 := by
            have h22 : (4 : Nat) = 2 * 2 := rfl
            dsimp only [N0]; rw [h22]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          rw [hN2]; exact Nat.mul_le_mul hN0_le hN0_le
        have h1 : 2 * (B * B) * P_term ≤ 1049336 ^ k * (n * n) := by
          calc 2 * (B * B) * P_term
              = 1049336 ^ k * (4 * (B * B) * (M * M)) := by
                  have h22 : (4 : Nat) = 2 * 2 := rfl
                  dsimp only [P_term]; rw [h22]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ ≤ 1049336 ^ k * (n * n) := Nat.mul_le_mul_left _ h4BM
        have h2 := Nat.mul_le_mul_right Qk h1
        have hBB : B * B = 196 ^ k := by
          dsimp only [B]; rw [← mul_pow_eq]
        have hL : 2 * (B * B) * P_term * Qk = 8 ^ k * (2 * 245000 ^ k * P_term) := by
          rw [hBB]
          have h196 : 196 ^ k * Qk = 8 ^ k * 245000 ^ k := by
            dsimp only [Qk]; rw [← mul_pow_eq, ← mul_pow_eq]
          calc 2 * 196 ^ k * P_term * Qk
              = 2 * (196 ^ k * Qk) * P_term := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = 2 * (8 ^ k * 245000 ^ k) * P_term := by rw [h196]
            _ = 8 ^ k * (2 * 245000 ^ k * P_term) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have hR : 1049336 ^ k * (n * n) * Qk = 8 ^ k * (131167 ^ k * (n * n) * Qk) := by
          have h104 : 1049336 ^ k = 8 ^ k * 131167 ^ k := by rw [← mul_pow_eq]
          rw [h104]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [hL, hR] at h2
        exact Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 8 (by omega))))
      -- Next: show `131167 ^ (653 * k) * n ^ 125 ≤ 2 ^ 653 * 245000 ^ (653 * k)` by raising both sides to `528`!
      have hkey : 131167 ^ (653 * k) * n ^ 125 ≤ 2 ^ 653 * 245000 ^ (653 * k) := by
        apply le_of_pow_le_pow (p := 528) (by omega)
        rw [mul_pow_eq, mul_pow_eq, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have hn125 : n ^ (125 * 528) ≤ 14 ^ (653 * (k + 1) * 125) := by
          have e1 : n ^ (125 * 528) = (n ^ 528) ^ 125 := by rw [← Nat.pow_mul, Nat.mul_comm]
          have e2 : 14 ^ (653 * (k + 1) * 125) = (14 ^ (653 * (k + 1))) ^ 125 := by rw [← Nat.pow_mul]
          rw [e1, e2]; exact Nat.pow_le_pow_left (Nat.le_of_lt hk_hi) 125
        have h14split : 14 ^ (653 * (k + 1) * 125) = (14 ^ 125) ^ 653 * (14 ^ 125) ^ (653 * k) := by
          have he : 653 * (k + 1) * 125 = 125 * (653 + 653 * k) := by omega
          rw [he, Nat.pow_mul, Nat.pow_add]
        have h131_eq : 131167 ^ (653 * k * 528) = (131167 ^ 528) ^ (653 * k) := by
          have he : 653 * k * 528 = 528 * (653 * k) := by omega
          rw [he, Nat.pow_mul]
        have h245_eq : 245000 ^ (653 * k * 528) = (245000 ^ 528) ^ (653 * k) := by
          have he : 653 * k * 528 = 528 * (653 * k) := by omega
          rw [he, Nat.pow_mul]
        have h2_eq : 2 ^ (653 * 528) = (2 ^ 528) ^ 653 := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        calc 131167 ^ (653 * k * 528) * n ^ (125 * 528)
            ≤ 131167 ^ (653 * k * 528) * 14 ^ (653 * (k + 1) * 125) := Nat.mul_le_mul_left _ hn125
          _ = (14 ^ 125) ^ 653 * ((14 ^ 125) ^ (653 * k) * (131167 ^ 528) ^ (653 * k)) := by
                rw [h14split, h131_eq]; simp only [Nat.mul_assoc, Nat.mul_comm]
          _ = (14 ^ 125) ^ 653 * (14 ^ 125 * 131167 ^ 528) ^ (653 * k) := by rw [← mul_pow_eq]
          _ ≤ (2 ^ 528) ^ 653 * (245000 ^ 528) ^ (653 * k) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left bnd30_cert_c1 653) (Nat.pow_le_pow_left bnd30_cert_exp (653 * k))
          _ = 2 ^ (653 * 528) * 245000 ^ (653 * k * 528) := by rw [h2_eq, h245_eq]
      -- Now raise `hP_lin` to `653` and plug in `hkey`!
      have hp653 : (2 ^ 653 * 245000 ^ (653 * k)) * P_term ^ 653 ≤
          131167 ^ (653 * k) * (n ^ 125 * n ^ 1181) * Qk ^ 653 := by
        have hraw := Nat.pow_le_pow_left hP_lin 653
        have hL653 : (2 * 245000 ^ k * P_term) ^ 653 = (2 ^ 653 * 245000 ^ (653 * k)) * P_term ^ 653 := by
          rw [mul_pow_eq, mul_pow_eq, ← Nat.pow_mul, Nat.mul_comm k 653]
        have hR653 : (131167 ^ k * (n * n) * Qk) ^ 653 = 131167 ^ (653 * k) * (n ^ 125 * n ^ 1181) * Qk ^ 653 := by
          have hnn : (n * n) ^ 653 = n ^ 125 * n ^ 1181 := by
            rw [mul_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
          rw [mul_pow_eq, mul_pow_eq, ← Nat.pow_mul, Nat.mul_comm k 653, hnn]
        rwa [hL653, hR653] at hraw
      have hcomb : (2 ^ 653 * 245000 ^ (653 * k)) * P_term ^ 653 ≤
          (2 ^ 653 * 245000 ^ (653 * k)) * (Qk ^ 653 * n ^ 1181) := by
        calc (2 ^ 653 * 245000 ^ (653 * k)) * P_term ^ 653
            ≤ 131167 ^ (653 * k) * (n ^ 125 * n ^ 1181) * Qk ^ 653 := hp653
          _ = (131167 ^ (653 * k) * n ^ 125) * (Qk ^ 653 * n ^ 1181) := by
                simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ (2 ^ 653 * 245000 ^ (653 * k)) * (Qk ^ 653 * n ^ 1181) := Nat.mul_le_mul_right _ hkey
      have hpos_fac : 0 < 2 ^ 653 * 245000 ^ (653 * k) :=
        Nat.mul_pos (Nat.one_le_pow 653 2 (by omega)) (Nat.one_le_pow (653 * k) 245000 (by omega))
      exact Nat.le_of_mul_le_mul_left hcomb hpos_fac
    -- Bound 2: `E_term ^ 653 ≤ 5 ^ 653 * (Qk ^ 653 * n ^ 1181)`
    have hE_pow : E_term ^ 653 ≤ 5 ^ 653 * (Qk ^ 653 * n ^ 1181) := by
      dsimp only [E_term]
      rw [mul_pow_eq, mul_pow_eq, mul_pow_eq, hB_pow]
      have h1 : 5 ^ 653 * 14 ^ (653 * k) * n ^ 653 * Qk ^ 653 ≤
          5 ^ 653 * n ^ 528 * n ^ 653 * Qk ^ 653 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_lo))
      have h2 : 5 ^ 653 * n ^ 528 * n ^ 653 * Qk ^ 653 = 5 ^ 653 * (Qk ^ 653 * n ^ 1181) := by
        have : n ^ 528 * n ^ 653 = n ^ 1181 := by rw [← Nat.pow_add]
        calc 5 ^ 653 * n ^ 528 * n ^ 653 * Qk ^ 653
            = 5 ^ 653 * (Qk ^ 653 * (n ^ 528 * n ^ 653)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = 5 ^ 653 * (Qk ^ 653 * n ^ 1181) := by rw [this]
      omega
    -- Combine via `M0 := max (5 * P_term) E_term`:
    let M0 := max (5 * P_term) E_term
    have hM0_pow : M0 ^ 653 ≤ 5 ^ 653 * (Qk ^ 653 * n ^ 1181) := by
      dsimp only [M0]
      rcases Nat.le_total (5 * P_term) E_term with hle | hle
      · rw [Nat.max_eq_right hle]; exact hE_pow
      · rw [Nat.max_eq_left hle, mul_pow_eq]; exact Nat.mul_le_mul_left _ hP_pow
    have h5PE : 5 * (distinctSumCount n v_aff * Qk) ≤ 6 * M0 := by
      have h1 : 5 * P_term ≤ M0 := Nat.le_max_left _ _
      have h2 : E_term ≤ M0 := Nat.le_max_right _ _
      omega
    have h5PE_pow := Nat.pow_le_pow_left h5PE 653
    rw [mul_pow_eq, mul_pow_eq, mul_pow_eq] at h5PE_pow
    have hfinal : (5 ^ 653 * Qk ^ 653) * (distinctSumCount n v_aff) ^ 653 ≤
        (5 ^ 653 * Qk ^ 653) * (6 ^ 653 * n ^ 1181) := by
      calc (5 ^ 653 * Qk ^ 653) * (distinctSumCount n v_aff) ^ 653
          = 5 ^ 653 * ((distinctSumCount n v_aff) ^ 653 * Qk ^ 653) := by
              simp only [Nat.mul_assoc, Nat.mul_comm]
        _ ≤ 6 ^ 653 * M0 ^ 653 := h5PE_pow
        _ ≤ 6 ^ 653 * (5 ^ 653 * (Qk ^ 653 * n ^ 1181)) := Nat.mul_le_mul_left _ hM0_pow
        _ = (5 ^ 653 * Qk ^ 653) * (6 ^ 653 * n ^ 1181) := by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hpos5Q : 0 < 5 ^ 653 * Qk ^ 653 :=
      Nat.mul_pos (Nat.one_le_pow 653 5 (by omega)) (Nat.one_le_pow 653 Qk hQk_pos)
    exact Nat.le_of_mul_le_mul_left hfinal hpos5Q

/-- **Explicit Dual Corollary (`all_n_min_both_problems`, `BND-30 ✓`, `BND-26 ✓`):**
    For EVERY `n ≥ 1`, a SINGLE permutation `π` of `{1, …, n}` simultaneously attains
    `O(n^{1181/653}) < O(n^{1.80858})` (`C = 6`) in BOTH Problem `#34` (`MIN-ALL`) and
    the odd problem `2v + 1` (`MIN-ODD-ALL`). -/
theorem all_n_min_both_problems (n : Nat) (hn : 1 ≤ n) :
    ∃ π : Nat → Nat, IsPerm n π ∧
      (distinctSumCount n π) ^ 653 ≤ 6 ^ 653 * n ^ 1181 ∧
      (distinctSumCount n (fun i => 2 * π i + 1)) ^ 653 ≤ 6 ^ 653 * n ^ 1181 := by
  obtain ⟨π, hp, hall⟩ := all_n_affine_subquadratic_bound n hn
  refine ⟨π, hp, ?_, hall 2 1⟩
  have h10 : (fun i => 1 * π i + 0) = π := by funext i; omega
  have h := hall 1 0
  rwa [h10] at h

/-- **Complete Minimum-Side Sandwich for EVERY `n ≥ 3` (`min_side_all_n_sandwich`):**
    Simultaneously bounds BOTH `g(n)` (`MIN-ALL`) and `g_odd(n)` (`MIN-ODD-ALL`) from below
    (`n √(n - 1) / 4`, `BND-24 ✓`) and from above (`6 · n^{1181/653}`, `BND-30 ✓` / `BND-26 ✓`)
    for EVERY `n ≥ 3`. -/
theorem min_side_all_n_sandwich (n : Nat) (hn : 3 ≤ n) :
    (∀ π : Nat → Nat, IsPerm n π →
      n * n * (n - 1) < 16 * (distinctSumCount n π * distinctSumCount n π) ∧
      n * n * (n - 1) < 16 * (distinctSumCount n (fun i => 2 * π i + 1) *
                              distinctSumCount n (fun i => 2 * π i + 1))) ∧
    (∃ π : Nat → Nat, IsPerm n π ∧
      (distinctSumCount n π) ^ 653 ≤ 6 ^ 653 * n ^ 1181 ∧
      (distinctSumCount n (fun i => 2 * π i + 1)) ^ 653 ≤ 6 ^ 653 * n ^ 1181) :=
  ⟨fun π hp => ⟨(perm_min_lower_bound n hn π hp).2, (odd_perm_min_lower_bound n hn π hp).2⟩,
   all_n_min_both_problems n (by omega)⟩

end E34AllNMin

#print axioms E34AllNMin.dcd_linear_floor
#print axioms E34AllNMin.dcd_short_long_bound
#print axioms E34AllNMin.dcd_n_sqrt_lower_bound
#print axioms E34AllNMin.perm_min_lower_bound
#print axioms E34AllNMin.affine_perm_min_lower_bound
#print axioms E34AllNMin.odd_perm_min_lower_bound
#print axioms E34AllNMin.level_class_floor_unconditional
#print axioms E34AllNMin.mixedBasePadded_isPerm
#print axioms E34AllNMin.append_tail_distinctSumCount_le
#print axioms E34AllNMin.digitLane_prefix_even
#print axioms E34AllNMin.digitLane_prefix_odd
#print axioms E34AllNMin.digitLane_affine_GF_bound
#print axioms E34AllNMin.base14_GF_lane_affine_bound
#print axioms E34AllNMin.all_n_affine_subquadratic_bound
#print axioms E34AllNMin.all_n_min_both_problems
#print axioms E34AllNMin.min_side_all_n_sandwich

/-
QColourMoment.lean — Core Lean 4 formalization of:
  1. Single-odd-start (`FixedParityOne`) wrap-around invariance (`wrapLast_diff_le`: `|S(π') - S(π)| ≤ 2n - 1`).
  2. Exact prefix-area duality for `E ‖ O_flat` (`7/16 - p̄_E`) vs `O_flat ‖ E` (`5/16 + p̄_E`) and `FAM-125`'s
     exact `67/576 + 45/576` vs `67/576 + 27/576` decomposition (`eo_flat_prefix_area_bound`, `of_flat_prefix_area_bound`).
  3. Hardy–Littlewood first-moment bounds `1/3 ≤ μ_A ≤ 2/3` for ANY modulus `q ≥ 1` and ANY ordering `A`
     of `{q, 2q, …, qL}` (`first_moment_upper_mult_q`, `first_moment_lower_mult_q`).
  4. Universal `q`-colour first-moment & chirality ceilings directly on `E34OE.distinctSumCount` for EVERY
     modulus `q ≥ 2`, EVERY `L ≥ 1` with `2K = (q - 1)L`, and EVERY `A ‖ B_flat` or `B_flat ‖ A` permutation
     (`q_colour_first_moment_bound`, `q_colour_universal_cap`, `q_colour_reversed_chirality_bound`):
       `S(A ‖ B_flat) / n² ≤ (3q + 1)/(8q) - (1 - μ_A)/(2q²) + O(1/n)`
       `S(B_flat ‖ A) / n² ≤ (3q + 1)/(8q) - μ_A/(2q²) + O(1/n)`
       chirality gap `(2μ_A - 1)/(2q²)`.
  5. General arbitrary-`B` outer-tail crossing condition (`outer_tail_crossing_cond`: `P_A(u) + Q_B(v) < T_A`).

Init-only (no Mathlib, no `sorry`, no `native_decide`). Imports `OEUpper`, `Layouts`, `PairedSplitBounds`,
and `MomentChirality`.

Build from `erdos34_research/lean_oe`:
  LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean && \
  LEAN_PATH=. lean -o Layouts.olean Layouts.lean && \
  LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean && \
  LEAN_PATH=. lean -o MomentChirality.olean MomentChirality.lean && \
  LEAN_PATH=. lean QColourMoment.lean
-/

import OEUpper
import Layouts
import PairedSplitBounds
import MomentChirality

open E34OE
open E34PairedSplit
open E34MomentChirality

namespace E34QColourMoment

/-! ## 1. Single-Odd-Start (`FixedParityOne`) Wrap-Around Invariance -/

/-- Wrap the penultimate entry `π (n - 2)` to position `0`, shifting `0 .. n - 3` right by `1`
    and keeping `π (n - 1)` at position `n - 1`. On any `E ‖ O` permutation (`n = 4h`), this
    moves the last odd pair `(o₀, o₁)` to `o₀ ‖ E ‖ O_rest ‖ o₁` (`FixedParityOne`). -/
def wrapLast (n : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then π (n - 2)
  else if i + 1 < n then π (i - 1)
  else π i

theorem isPerm_wrapLast (n : Nat) (hn : 2 ≤ n) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm n (wrapLast n π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold wrapLast
    split
    · exact hp.1 (n - 2) (by omega)
    · split
      · exact hp.1 (i - 1) (by omega)
      · exact hp.1 i hi
  · intro i j hi hj heq
    unfold wrapLast at heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · by_cases hj1 : j + 1 < n
      · simp only [hi0, hj0, hj1, ↓reduceIte] at heq
        have := hp.2.1 (n - 2) (j - 1) (by omega) (by omega) heq; omega
      · simp only [hi0, hj0, hj1, ↓reduceIte] at heq
        have := hp.2.1 (n - 2) j (by omega) hj heq; omega
    · by_cases hi1 : i + 1 < n
      · simp only [hi0, hj0, hi1, ↓reduceIte] at heq
        have := hp.2.1 (i - 1) (n - 2) (by omega) (by omega) heq; omega
      · simp only [hi0, hj0, hi1, ↓reduceIte] at heq
        have := hp.2.1 i (n - 2) hi (by omega) heq; omega
    · by_cases hi1 : i + 1 < n <;> by_cases hj1 : j + 1 < n
      · simp only [hi0, hj0, hi1, hj1, ↓reduceIte] at heq
        have := hp.2.1 (i - 1) (j - 1) (by omega) (by omega) heq; omega
      · simp only [hi0, hj0, hi1, hj1, ↓reduceIte] at heq
        have := hp.2.1 (i - 1) j (by omega) hj heq; omega
      · simp only [hi0, hj0, hi1, hj1, ↓reduceIte] at heq
        have := hp.2.1 i (j - 1) hi (by omega) heq; omega
      · omega
  · intro v hv1 hv2
    obtain ⟨k, hk, hpk⟩ := hp.2.2 v hv1 hv2
    by_cases hk1 : k = n - 2
    · subst hk1
      refine ⟨0, by omega, ?_⟩
      simp [wrapLast, hpk]
    · by_cases hk2 : k = n - 1
      · subst hk2
        refine ⟨n - 1, by omega, ?_⟩
        have hne0 : n - 1 ≠ 0 := by omega
        have hlt : ¬(n - 1 + 1 < n) := by omega
        simp [wrapLast, hne0, hlt, hpk]
      · refine ⟨k + 1, by omega, ?_⟩
        have hlt : k + 1 + 1 < n := by omega
        have hsub : k + 1 - 1 = k := by omega
        simp [wrapLast, hlt, hsub, hpk]

theorem rangeSum_wrapLast_mid (n : Nat) (hn : 2 ≤ n) (π : Nat → Nat) (u len : Nat)
    (h : u + len ≤ n - 2) :
    rangeSum (wrapLast n π) (u + 1) len = rangeSum π u len := by
  induction len with
  | zero => simp [rangeSum]
  | succ len ih =>
    have ih' := ih (by omega)
    have e1 : rangeSum (wrapLast n π) (u + 1) (len + 1) =
        rangeSum (wrapLast n π) (u + 1) len + wrapLast n π (u + 1 + len) := rfl
    have e2 : rangeSum π u (len + 1) = rangeSum π u len + π (u + len) := rfl
    rw [e1, e2, ih']
    have hlt : u + 1 + len + 1 < n := by omega
    have hsub : u + 1 + len - 1 = u + len := by omega
    simp [wrapLast, hlt, hsub]

/-- Every `E ‖ O` permutation wrapped via `wrapLast` starts on an odd and puts every even entry
    at an odd count of prior odds (`FixedParity.lean` with `c = 0`, swapping `(z₀, z₁)` to `(h+1, 3h)`). -/
theorem wrapLast_fixedParityOne (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1) :
    wrapLast (4 * h) π 0 % 2 = 1 ∧
    (∀ i, i < 4 * h → wrapLast (4 * h) π i % 2 = 0 → oddPos (wrapLast (4 * h) π) i % 2 = 1) := by
  have h0 : wrapLast (4 * h) π 0 % 2 = 1 := by
    simp only [wrapLast, ↓reduceIte]
    exact hodd (4 * h - 2) (by omega) (by omega)
  refine ⟨h0, ?_⟩
  have hodd1 : ∀ k, k ≤ 2 * h → oddPos (wrapLast (4 * h) π) (k + 1) = 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.zero_add]
      change oddPos (wrapLast (4 * h) π) (0 + 1) = 1
      rw [oddPos_succ]
      simp only [oddPos, List.range_zero, List.countP_nil]
      omega
    | succ k ih =>
      rw [oddPos_succ, ih (by omega)]
      have hne0 : k + 1 ≠ 0 := by omega
      have hlt : k + 1 + 1 < 4 * h := by omega
      have hsub : k + 1 - 1 = k := by omega
      have hev : wrapLast (4 * h) π (k + 1) % 2 = 0 := by
        simp only [wrapLast, hne0, hlt, ↓reduceIte, hsub]
        exact heven k (by omega)
      omega
  intro i hi hevi
  by_cases hi0 : i = 0
  · subst hi0; omega
  · by_cases hiE : i ≤ 2 * h
    · have h1 := hodd1 (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at h1; omega
    · exfalso
      unfold wrapLast at hevi
      by_cases hi1 : i + 1 < 4 * h
      · simp only [hi0, hi1, ↓reduceIte] at hevi
        have := hodd (i - 1) (by omega) (by omega); omega
      · simp only [hi0, hi1, ↓reduceIte] at hevi
        have := hodd i (by omega) hi; omega

/-- Helper: if every element of a `Nodup` list `A` belongs to `B ++ C`, then `A.length ≤ B.length + C.length`. -/
theorem nodup_length_le_append (A B C : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x ∈ B ∨ x ∈ C) :
    A.length ≤ B.length + C.length := by
  have h : ∀ x ∈ A, x ∈ (B ++ C) := fun x hx => List.mem_append.mpr (hsub x hx)
  have hle := length_le_of_nodup_subset hnd h
  rw [List.length_append] at hle
  exact hle

/-- **Theorem 1 (`FixedParityOne` Single-Odd-Start Invariance):**
    For EVERY `n ≥ 2` and EVERY sequence `π`, wrapping the last pair `(π(n-2), π(n-1))` around
    the rest (`wrapLast n π`) changes `distinctSumCount` by at most `2n - 1`:
    `|S(wrapLast n π) - S(π)| ≤ 2n - 1`.
    Thus starting on a single odd (`o₀ ‖ E ‖ O_rest ‖ o₁`) never loses any `n²` term. -/
theorem wrapLast_diff_le (n : Nat) (hn : 2 ≤ n) (π : Nat → Nat) :
    distinctSumCount n π ≤ distinctSumCount n (wrapLast n π) + (2 * n - 1) ∧
    distinctSumCount n (wrapLast n π) ≤ distinctSumCount n π + (2 * n - 1) := by
  -- Direction 1: every sum of `π` either stays in `0 .. n-3` (hence in `wrapLast n π`)
  -- or ends at `n - 2` (`n - 1` runs) or `n - 1` (`n` runs).
  let extra1 :=
    ((List.range (n - 1)).map fun u => segSum π u (n - 2)) ++
    ((List.range n).map fun u => segSum π u (n - 1))
  have hex1_len : extra1.length = 2 * n - 1 := by
    simp only [extra1, List.length_append, List.length_map, List.length_range]; omega
  have h1 : distinctSumCount n π ≤ distinctSumCount n (wrapLast n π) + (2 * n - 1) := by
    unfold distinctSumCount
    rw [← hex1_len]
    apply nodup_length_le_append _ _ _ (nodup_eraseDups _)
    intro s hs
    rw [List.mem_eraseDups] at hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π s hs
    by_cases hend : u + d + 1 ≤ n - 2
    · left
      rw [List.mem_eraseDups]
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨u + 1, by omega, d, by omega, ?_⟩
      have e1 : u + 1 + d + 1 - (u + 1) = d + 1 := by omega
      have e2 : u + d + 1 - u = d + 1 := by omega
      simp only [segSum, e1, e2]
      exact rangeSum_wrapLast_mid n hn π u (d + 1) hend
    · right
      simp only [extra1, List.mem_append, List.mem_map, List.mem_range]
      by_cases hlast : u + d = n - 2
      · left; exact ⟨u, by omega, congrArg (segSum π u) hlast.symm⟩
      · right; exact ⟨u, by omega, congrArg (segSum π u) (by omega)⟩
  -- Direction 2: every sum of `wrapLast n π` either stays in `1 .. n-2` (hence in `π`)
  -- or starts at `0` (`n` runs) or ends at `n - 1` with start `≥ 1` (`n - 1` runs).
  let π' := wrapLast n π
  let extra2 :=
    ((List.range n).map fun d => segSum π' 0 d) ++
    ((List.range (n - 1)).map fun u => segSum π' (u + 1) (n - 1))
  have hex2_len : extra2.length = 2 * n - 1 := by
    simp only [extra2, List.length_append, List.length_map, List.length_range]; omega
  have h2 : distinctSumCount n π' ≤ distinctSumCount n π + (2 * n - 1) := by
    unfold distinctSumCount
    rw [← hex2_len]
    apply nodup_length_le_append _ _ _ (nodup_eraseDups _)
    intro s hs
    rw [List.mem_eraseDups] at hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π' s hs
    by_cases hu0 : u = 0
    · right
      subst hu0
      simp only [extra2, List.mem_append, List.mem_map, List.mem_range]
      left; exact ⟨d, by omega, by simp⟩
    · by_cases hend : u + d = n - 1
      · right
        simp only [extra2, List.mem_append, List.mem_map, List.mem_range]
        right
        refine ⟨u - 1, by omega, ?_⟩
        have e : u - 1 + 1 = u := by omega
        rw [e, hend]
      · left
        rw [List.mem_eraseDups]
        simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨u - 1, by omega, d, by omega, ?_⟩
        have e1 : u - 1 + d + 1 - (u - 1) = d + 1 := by omega
        have e2 : u + d + 1 - u = d + 1 := by omega
        have e3 : u - 1 + 1 = u := by omega
        simp only [segSum, e1, e2]
        have hm := rangeSum_wrapLast_mid n hn π (u - 1) (d + 1) (by omega)
        rw [e3] at hm
        exact hm.symm
  exact ⟨h1, h2⟩

/-! ## 2. Exact Prefix-Area Duality (`7/16 - p̄_E` vs `5/16 + p̄_E`) & `FAM-125` -/

/-- **Theorem 2a (Prefix-Area Ceiling for `E ‖ O_flat`):**
    `4h · S(4h, π) + ∑_{u < 2h} P_E(u) ≤ 28 h³ + 16 h²`
    (dividing by `64 h³`: `S/n² ≤ 7/16 - p̄_E + 1/(4n)`). -/
theorem eo_flat_prefix_area_bound (h : Nat) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ j, j < h → π (2 * h + 2 * j) + π (2 * h + 2 * j + 1) = 4 * h) :
    4 * h * distinctSumCount (4 * h) π + sumTo (rangeSum π 0) (2 * h) ≤
      28 * (h * (h * h)) + 16 * (h * h) := by
  have hFM := eo_flat_first_moment_bound h π hp heven hodd hpairO
  have hMom := sumTo_rangeSum_eq_moment π (2 * h)
  have hTE := eo_flat_TE_eq h π hp heven hpairO
  rw [hTE] at hMom
  have e2hTE : 2 * h * (4 * (h * h) + 2 * h) = 8 * (h * (h * h)) + 4 * (h * h) := by
    rw [Nat.mul_add]
    have a1 : 2 * h * (4 * (h * h)) = 8 * (h * (h * h)) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
    have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2, ← Nat.mul_assoc 2 2]
    rw [a1, a2]
  rw [e2hTE] at hMom
  omega

/-- **Theorem 2b (Exact Reversed-Chirality Prefix-Area Ceiling for `O_flat ‖ E`):**
    For ANY `O_flat ‖ E` permutation `π` of `{1, …, 4h}` with `E(i) := π(2h + i)` in its original order:
    `4h · S(4h, π) ≤ 20 h³ + 16 h² + 2h + ∑_{u < 2h} P_E(u)`
    (dividing by `64 h³`: `S/n² ≤ 5/16 + p̄_E + O(1/n)`, giving the exact chirality gap `1/8 - 2p̄_E`). -/
theorem of_flat_prefix_area_bound (h : Nat) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (hodd : ∀ i, i < 2 * h → π i % 2 = 1)
    (heven : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpairO : ∀ j, j < h → π (2 * j) + π (2 * j + 1) = 4 * h) :
    4 * h * distinctSumCount (4 * h) π ≤
      20 * (h * (h * h)) + 16 * (h * h) + 2 * h +
        sumTo (rangeSum (fun i => π (2 * h + i)) 0) (2 * h) := by
  by_cases hh0 : h = 0
  · subst hh0; simp [distinctSumCount, allConsecSums, sumTo]
  · have hh : 1 ≤ h := by omega
    let π' := revPerm (4 * h) π
    rw [(distinctSumCount_rev (4 * h) π).symm]
    have hp' : IsPerm (4 * h) π' := isPerm_rev (4 * h) π hp
    have hev' : ∀ i, i < 2 * h → π' i % 2 = 0 := by
      intro i hi; exact heven (4 * h - 1 - i) (by omega) (by omega)
    have hod' : ∀ i, 2 * h ≤ i → i < 4 * h → π' i % 2 = 1 := by
      intro i hi1 hi2; exact hodd (4 * h - 1 - i) (by omega)
    have hpairO' : ∀ j, j < h →
        π' (2 * h + 2 * j) + π' (2 * h + 2 * j + 1) = 4 * h := by
      intro j hj
      have h1 := hpairO (h - 1 - j) (by omega)
      have e1 : 4 * h - 1 - (2 * h + 2 * j) = 2 * (h - 1 - j) + 1 := by omega
      have e2 : 4 * h - 1 - (2 * h + 2 * j + 1) = 2 * (h - 1 - j) := by omega
      simp only [π', revPerm, e1, e2]
      omega
    have hPA := eo_flat_prefix_area_bound h π' hp' hev' hod' hpairO'
    let E := fun i => π (2 * h + i)
    have hrevE : ∀ u, u ≤ 2 * h → rangeSum π' 0 u = rangeSum (revPerm (2 * h) E) 0 u := by
      intro u hu
      induction u with
      | zero => simp [rangeSum]
      | succ u ih =>
        have ih' := ih (by omega)
        simp only [rangeSum, ih', π', E, revPerm]
        congr 1; congr 1; omega
    have hsum_eq : sumTo (rangeSum π' 0) (2 * h) = sumTo (rangeSum (revPerm (2 * h) E) 0) (2 * h) :=
      sumTo_ext _ _ (2 * h) (fun u hu => hrevE u (by omega))
    have hdual := rev_pre_duality E (2 * h) (by omega)
    have hTE_E : rangeSum E 0 (2 * h) = 4 * (h * h) + 2 * h := by
      rw [← rangeSum_rev_full E (2 * h), ← hrevE (2 * h) (by omega)]
      exact eo_flat_TE_eq h π' hp' hev' hpairO'
    rw [hTE_E] at hdual
    have eProd : (2 * h - 1) * (4 * (h * h) + 2 * h) + (4 * (h * h) + 2 * h) =
        8 * (h * (h * h)) + 4 * (h * h) := by
      have e1 : (2 * h - 1) * (4 * (h * h) + 2 * h) + (4 * (h * h) + 2 * h) =
          (2 * h) * (4 * (h * h) + 2 * h) := by
        have h1 : 2 * h - 1 + 1 = 2 * h := by omega
        calc (2 * h - 1) * (4 * (h * h) + 2 * h) + (4 * (h * h) + 2 * h)
            = (2 * h - 1) * (4 * (h * h) + 2 * h) + 1 * (4 * (h * h) + 2 * h) := by rw [Nat.one_mul]
          _ = (2 * h - 1 + 1) * (4 * (h * h) + 2 * h) := (Nat.add_mul _ _ _).symm
          _ = (2 * h) * (4 * (h * h) + 2 * h) := by rw [h1]
      rw [e1, Nat.mul_add]
      have a1 : 2 * h * (4 * (h * h)) = 8 * (h * (h * h)) := by
        rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4, ← Nat.mul_assoc 2 4]
      have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
        rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2, ← Nat.mul_assoc 2 2]
      rw [a1, a2]
    rw [hsum_eq] at hPA
    change 4 * h * distinctSumCount (4 * h) π' ≤
      20 * (h * (h * h)) + 16 * (h * h) + 2 * h + sumTo (rangeSum E 0) (2 * h)
    omega

/-- Exact rational arithmetic for the `FAM-125` prefix-area decomposition (`67/576 + 45/576 = 7/36`
    vs `67/576 + 27/576 = 47/288`, `3/64 + 5/64 = 1/8`, `1/24 + 1/12 = 1/8`). -/
theorem prefix_area_fam125_identities :
    (1 + 5 = 6 ∧ 6 * 64 = 3 * 128) ∧
    (3 + 7 = 10 ∧ 10 * 64 = 5 * 128) ∧
    (3 + 5 = 8 ∧ 8 * 8 = 64) ∧
    (67 + 45 = 112 ∧ 112 * 36 = 7 * 576) ∧
    (67 + 27 = 94 ∧ 94 * 288 = 47 * 576) ∧
    (45 - 27 = 18 ∧ 18 * 32 = 576) := by
  decide

/-! ## 3. Hardy–Littlewood First-Moment Bounds `1/3 ≤ μ_A ≤ 2/3` for ANY Modulus `q ≥ 1` -/

theorem mul_sum_div (q : Nat) (l : List Nat) (hq : ∀ x ∈ l, x % q = 0) :
    q * (l.map (· / q)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha := hq a List.mem_cons_self
    have hxs := ih (fun x hx => hq x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, hxs]
    have e : q * (a / q) = a := by
      have hdiv := Nat.div_add_mod a q
      omega
    rw [e]

theorem sum_mult_q_nodup_ge (q : Nat) (_hq : 1 ≤ q) (l : List Nat) (hnd : l.Nodup)
    (hm : ∀ x ∈ l, 1 ≤ x ∧ x % q = 0) :
    q * (l.length * (l.length + 1)) ≤ 2 * l.sum := by
  let lq := l.map (· / q)
  have hndq : lq.Nodup := nodup_map_on (· / q) l hnd (fun x hx y hy e => by
    have hxm := (hm x hx).2
    have hym := (hm y hy).2
    have ex := Nat.div_add_mod x q
    have ey := Nat.div_add_mod y q
    have : q * (x / q) = q * (y / q) := by rw [e]
    omega)
  have hposq : ∀ y ∈ lq, 1 ≤ y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have ⟨hx1, hxm⟩ := hm x hx
    have ex := Nat.div_add_mod x q
    by_cases h0 : x / q = 0
    · rw [h0] at ex; simp at ex; omega
    · exact Nat.pos_of_ne_zero h0
  have hge := sum_pos_nodup_ge lq hndq hposq
  have hlen : lq.length = l.length := List.length_map _
  rw [hlen] at hge
  have hmul := Nat.mul_le_mul_left q hge
  have hsum : q * lq.sum = l.sum := mul_sum_div q l (fun x hx => (hm x hx).2)
  rw [Nat.mul_left_comm q 2 lq.sum, hsum] at hmul
  exact hmul

theorem rangeSum_eq_sum_range (π : Nat → Nat) (u : Nat) :
    rangeSum π 0 u = ((List.range u).map π).sum := by
  induction u with
  | zero => simp [rangeSum]
  | succ u ih =>
    simp only [rangeSum, Nat.zero_add, List.range_succ, List.map_append, List.map_singleton,
               List.sum_append, List.sum_singleton, ih]

theorem pre_mult_q_ge (q L : Nat) (hq : 1 ≤ q) (A : Nat → Nat)
    (hpos : ∀ i, i < L → 1 ≤ A i ∧ A i % q = 0)
    (hinj : ∀ i j, i < L → j < L → A i = A j → i = j)
    (u : Nat) (hu : u ≤ L) :
    q * (u * (u + 1)) ≤ 2 * rangeSum A 0 u := by
  rw [rangeSum_eq_sum_range]
  have hnd : ((List.range u).map A).Nodup :=
    nodup_map_on A _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb
      exact hinj a b (by omega) (by omega) e)
  have hge := sum_mult_q_nodup_ge q hq ((List.range u).map A) hnd (by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [List.mem_range] at hi
    exact hpos i (by omega))
  simp only [List.length_map, List.length_range] at hge
  exact hge

theorem sumTo_pre_mult_q_ge (q L : Nat) (hq : 1 ≤ q) (A : Nat → Nat)
    (hpos : ∀ i, i < L → 1 ≤ A i ∧ A i % q = 0)
    (hinj : ∀ i j, i < L → j < L → A i = A j → i = j) :
    q * (L * (L * L)) ≤ 6 * sumTo (rangeSum A 0) L + q * L := by
  have h1 : sumTo (fun u => q * (u * (u + 1))) L ≤ sumTo (fun u => 2 * rangeSum A 0 u) L :=
    sumTo_le_of_le _ _ L (fun u hu => pre_mult_q_ge q L hq A hpos hinj u (by omega))
  rw [sumTo_mul_left, sumTo_mul_left] at h1
  have h3 := Nat.mul_le_mul_left 3 h1
  rw [Nat.mul_left_comm 3 q, ← Nat.mul_assoc 3 2] at h3
  have hc := sum_x_succ_closed L
  have hqL : q * (3 * sumTo (fun u => u * (u + 1)) L) + q * L = q * (L * (L * L)) := by
    rw [← Nat.mul_add, hc]
  omega

/-- **Theorem 3a (Hardy–Littlewood Upper Bound `μ_A ≤ 2/3` for ANY Modulus `q ≥ 1`):**
    If `A` is any ordering of `{q, 2q, …, qL}` (total sum `2 T_A = q L (L + 1)`), then
    `6 · M(A) ≤ q · (2 L³ + 3 L² + L)` (i.e. `μ_A ≤ 2/3 + 1/(3L)`). -/
theorem first_moment_upper_mult_q (q L : Nat) (hq : 1 ≤ q) (A : Nat → Nat)
    (hpos : ∀ i, i < L → 1 ≤ A i ∧ A i % q = 0)
    (hinj : ∀ i j, i < L → j < L → A i = A j → i = j)
    (hTA : 2 * rangeSum A 0 L = q * (L * (L + 1))) :
    6 * sumTo (fun i => (i + 1) * A i) L ≤ q * (2 * (L * (L * L)) + 3 * (L * L) + L) := by
  have hMom := sumTo_rangeSum_eq_moment A L
  have hPre := sumTo_pre_mult_q_ge q L hq A hpos hinj
  have h6L : 6 * (L * rangeSum A 0 L) = 3 * (L * (2 * rangeSum A 0 L)) := by
    rw [Nat.mul_left_comm L 2, ← Nat.mul_assoc 3 2]
  rw [hTA] at h6L
  have hExp : 3 * (L * (q * (L * (L + 1)))) = q * (3 * (L * (L * L)) + 3 * (L * L)) := by
    rw [Nat.mul_left_comm L q, Nat.mul_left_comm 3 q]
    congr 1
    calc 3 * (L * (L * (L + 1)))
        = 3 * (L * (L * L + L)) := by rw [Nat.mul_add L L 1, Nat.mul_one L]
      _ = 3 * (L * (L * L) + L * L) := by rw [Nat.mul_add L (L * L) L]
      _ = 3 * (L * (L * L)) + 3 * (L * L) := Nat.mul_add 3 (L * (L * L)) (L * L)
  have h6Mom : 6 * sumTo (rangeSum A 0) L + 6 * sumTo (fun i => (i + 1) * A i) L =
      q * (3 * (L * (L * L)) + 3 * (L * L)) := by
    rw [← Nat.mul_add, hMom, h6L, hExp]
  have hSplit : q * (3 * (L * (L * L)) + 3 * (L * L)) + q * L =
      q * (L * (L * L)) + q * (2 * (L * (L * L)) + 3 * (L * L) + L) := by
    rw [← Nat.mul_add q, ← Nat.mul_add q]
    congr 1; omega
  omega

/-- **Theorem 3b (Hardy–Littlewood Lower Bound `μ_A ≥ 1/3` for ANY Modulus `q ≥ 1`):**
    If `A` is any ordering of `{q, 2q, …, qL}`, then
    `q · (L³ + 3 L² + 2 L) ≤ 6 · M(A)` (i.e. `μ_A ≥ 1/3 + 1/(3L)`). -/
theorem first_moment_lower_mult_q (q L : Nat) (hq : 1 ≤ q) (A : Nat → Nat)
    (hpos : ∀ i, i < L → 1 ≤ A i ∧ A i % q = 0)
    (hinj : ∀ i j, i < L → j < L → A i = A j → i = j)
    (hTA : 2 * rangeSum A 0 L = q * (L * (L + 1))) :
    q * (L * (L * L) + 3 * (L * L) + 2 * L) ≤ 6 * sumTo (fun i => (i + 1) * A i) L := by
  let A' := revPerm L A
  have hpos' : ∀ i, i < L → 1 ≤ A' i ∧ A' i % q = 0 := fun i hi => hpos (L - 1 - i) (by omega)
  have hinj' : ∀ i j, i < L → j < L → A' i = A' j → i = j := by
    intro i j hi hj e
    have := hinj (L - 1 - i) (L - 1 - j) (by omega) (by omega) e
    omega
  have hTA' : 2 * rangeSum A' 0 L = q * (L * (L + 1)) := by
    rw [rangeSum_rev_full]; exact hTA
  have hUp := first_moment_upper_mult_q q L hq A' hpos' hinj' hTA'
  have hDual := rev_moment_duality A L
  have h6D : 6 * sumTo (fun i => (i + 1) * A i) L + 6 * sumTo (fun i => (i + 1) * A' i) L =
      3 * ((L + 1) * (2 * rangeSum A 0 L)) := by
    rw [← Nat.mul_add, hDual, Nat.mul_left_comm (L + 1) 2, ← Nat.mul_assoc 3 2]
  rw [hTA] at h6D
  have hExp : 3 * ((L + 1) * (q * (L * (L + 1)))) =
      q * (3 * (L * (L * L)) + 6 * (L * L) + 3 * L) := by
    rw [Nat.mul_left_comm (L + 1) q, Nat.mul_left_comm 3 q]
    congr 1
    have a1 : (L + 1) * (L * (L + 1)) = L * (L * L) + 2 * (L * L) + L := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have b1 : L * L * L = L * (L * L) := Nat.mul_assoc L L L
      omega
    rw [a1, Nat.mul_add, Nat.mul_add]
    have b2 : 3 * (2 * (L * L)) = 6 * (L * L) := by rw [← Nat.mul_assoc]
    rw [b2]
  have hSplit : q * (3 * (L * (L * L)) + 6 * (L * L) + 3 * L) =
      q * (L * (L * L) + 3 * (L * L) + 2 * L) + q * (2 * (L * (L * L)) + 3 * (L * L) + L) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [hExp, hSplit] at h6D
  omega

/-! ## 4. General `q`-Colour Diff-Run Identity & Cauchy–Schwarz -/

/-- Number of prefix positions `j < N` with `P(j) % q = c`. -/
def clsQ (q : Nat) (π : Nat → Nat) (c : Nat) (N : Nat) : Nat :=
  sumTo (fun j => if rangeSum π 0 j % q = c then 1 else 0) N

theorem clsQ_sum (q : Nat) (hq : 1 ≤ q) (π : Nat → Nat) (N : Nat) :
    sumTo (fun c => clsQ q π c N) q = N := by
  induction N with
  | zero =>
    have : sumTo (fun c => clsQ q π c 0) q = sumTo (fun _ => 0) q :=
      sumTo_ext _ _ q (fun c _ => rfl)
    rw [this, sumTo_const]; simp
  | succ N ih =>
    have hstep : sumTo (fun c => clsQ q π c (N + 1)) q =
        sumTo (fun c => clsQ q π c N) q +
        sumTo (fun c => if rangeSum π 0 N % q = c then 1 else 0) q := by
      rw [← sumTo_add]
      exact sumTo_ext _ _ q (fun c _ => rfl)
    have hind : ∀ (m v : Nat), v < m → sumTo (fun c => if v = c then 1 else 0) m = 1 := by
      intro m
      induction m with
      | zero => intro v hv; omega
      | succ m ih2 =>
        intro v hv
        simp only [sumTo]
        by_cases hvm : v = m
        · subst hvm
          have hz : sumTo (fun c => if v = c then 1 else 0) v = sumTo (fun _ => 0) v :=
            sumTo_ext _ _ v (fun c hc => by split <;> omega)
          rw [hz, sumTo_const]; simp
        · have hlt : v < m := by omega
          rw [ih2 v hlt]; simp [hvm]
    rw [hstep, ih, hind q (rangeSum π 0 N % q) (Nat.mod_lt _ (by omega))]

theorem seg_mod_q_ne_zero (q : Nat) (hq : 1 ≤ q) (π : Nat → Nat) (u d : Nat) :
    segSum π u (u + d) % q ≠ 0 ↔ rangeSum π 0 u % q ≠ rangeSum π 0 (u + d + 1) % q := by
  have h1 := seg_eq π u d
  have e : u + (d + 1) = u + d + 1 := by omega
  rw [e] at h1
  let a := rangeSum π 0 u
  let s := segSum π u (u + d)
  change rangeSum π 0 (u + d + 1) = a + s at h1
  rw [h1]
  change s % q ≠ 0 ↔ a % q ≠ (a + s) % q
  constructor
  · intro hs heq
    have hmod : (a + s) % q = (a % q + s % q) % q := Nat.add_mod a s q
    rw [hmod] at heq
    have ha : a % q < q := Nat.mod_lt a (by omega)
    have hs1 : s % q < q := Nat.mod_lt s (by omega)
    by_cases hlt : a % q + s % q < q
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hge : (a % q + s % q) % q = a % q + s % q - q := by
        have hsub : a % q + s % q - q < q := by omega
        have hadd : a % q + s % q = q + (a % q + s % q - q) := by omega
        calc (a % q + s % q) % q = (q + (a % q + s % q - q)) % q := congrArg (· % q) hadd
          _ = (a % q + s % q - q) % q := Nat.add_mod_left q _
          _ = a % q + s % q - q := Nat.mod_eq_of_lt hsub
      rw [hge] at heq; omega
  · intro hne hs0
    apply hne
    rw [Nat.add_mod, hs0, Nat.add_zero, Nat.mod_mod]

def mismQ (q : Nat) (π : Nat → Nat) (u d : Nat) : Bool :=
  decide (rangeSum π 0 u % q ≠ rangeSum π 0 (u + d + 1) % q)

def FmQ (q : Nat) (π : Nat → Nat) (n : Nat) : Nat :=
  sumTo (fun u => (List.range (n - u)).countP (mismQ q π u)) n

theorem mismatch_countQ (q : Nat) (π : Nat → Nat) (b N : Nat) :
    sumTo (fun u => if rangeSum π 0 u % q ≠ b then 1 else 0) N + clsQ q π b N = N := by
  unfold clsQ
  rw [← sumTo_add]
  have h1 : sumTo (fun u => (if rangeSum π 0 u % q ≠ b then 1 else 0) +
      (if rangeSum π 0 u % q = b then 1 else 0)) N = sumTo (fun _ => 1) N := by
    apply sumTo_ext
    intro u _
    by_cases h : rangeSum π 0 u % q = b <;> simp [h]
  rw [h1, sumTo_const, Nat.mul_one]

theorem sumTo_clsQ_pairs_step (q : Nat) (hq : 1 ≤ q) (π : Nat → Nat) (N : Nat) :
    sumTo (fun c => clsQ q π c (N + 1) * (clsQ q π c (N + 1) - 1)) q =
    sumTo (fun c => clsQ q π c N * (clsQ q π c N - 1)) q +
      2 * clsQ q π (rangeSum π 0 N % q) N := by
  let v := rangeSum π 0 N % q
  have hv : v < q := Nat.mod_lt _ (by omega)
  have hgen : ∀ m, v < m →
      sumTo (fun c => (clsQ q π c N + (if v = c then 1 else 0)) *
                      (clsQ q π c N + (if v = c then 1 else 0) - 1)) m =
      sumTo (fun c => clsQ q π c N * (clsQ q π c N - 1)) m + 2 * clsQ q π v N := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hlt
      simp only [sumTo]
      by_cases hvm : v = m
      · subst hvm
        have heq : sumTo (fun c => (clsQ q π c N + (if v = c then 1 else 0)) *
                                   (clsQ q π c N + (if v = c then 1 else 0) - 1)) v =
                   sumTo (fun c => clsQ q π c N * (clsQ q π c N - 1)) v := by
          apply sumTo_ext; intro c hc
          have hne : v ≠ c := by omega
          simp [hne]
        rw [heq]
        simp only [↓reduceIte]
        have hz : ∀ z : Nat, (z + 1) * (z + 1 - 1) = z * (z - 1) + 2 * z := by
          intro z
          cases z with
          | zero => simp
          | succ k =>
            have e1 : k + 1 + 1 - 1 = k + 1 := by omega
            have e2 : k + 1 - 1 = k := by omega
            rw [e1, e2]
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
        rw [hz (clsQ q π v N)]; omega
      · have hv' : v < m := by omega
        rw [ih hv']
        simp [hvm]
        omega
  have hgoal := hgen q hv
  have heqL : sumTo (fun c => clsQ q π c (N + 1) * (clsQ q π c (N + 1) - 1)) q =
      sumTo (fun c => (clsQ q π c N + (if v = c then 1 else 0)) *
                      (clsQ q π c N + (if v = c then 1 else 0) - 1)) q :=
    sumTo_ext _ _ q (fun c _ => rfl)
  rw [heqL, hgoal]

/-- **Theorem 4 (General `q`-Colour Diff-Run Master Identity):**
    For EVERY modulus `q ≥ 1`, length `n`, and sequence `π`:
    `2 · #(runs with sum % q ≠ 0) + ∑_{c < q} z_c (z_c - 1) = n (n + 1)`. -/
theorem diffRunsQ_master (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    2 * (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) +
      sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q = n * (n + 1) := by
  have hcount : (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) = FmQ q π n := by
    rw [countP_all]
    unfold FmQ
    apply sumTo_ext
    intro u _
    apply List.countP_congr
    intro d _
    simp only [mismQ, decide_eq_true_eq]
    exact seg_mod_q_ne_zero q hq π u d
  rw [hcount]
  clear hcount
  induction n with
  | zero =>
    have h0 : FmQ q π 0 = 0 := rfl
    have h1 : sumTo (fun c => clsQ q π c 1 * (clsQ q π c 1 - 1)) q = 0 := by
      have : sumTo (fun c => clsQ q π c 1 * (clsQ q π c 1 - 1)) q = sumTo (fun _ => 0) q := by
        apply sumTo_ext; intro c _
        unfold clsQ; simp only [sumTo, Nat.zero_add]
        split <;> simp
      rw [this, sumTo_const]; simp
    rw [h0, h1]
  | succ n ih =>
    have step : ∀ u, u < n + 1 → (List.range (n + 1 - u)).countP (mismQ q π u) =
        (List.range (n - u)).countP (mismQ q π u) +
        (if rangeSum π 0 u % q ≠ rangeSum π 0 (n + 1) % q then 1 else 0) := by
      intro u hu
      have e : n + 1 - u = (n - u) + 1 := by omega
      rw [e, List.range_succ, List.countP_append, List.countP_singleton]
      have e2 : u + (n - u) + 1 = n + 1 := by omega
      simp only [mismQ, e2, decide_eq_true_eq]
    have hF : FmQ q π (n + 1) = sumTo (fun u => (List.range (n - u)).countP (mismQ q π u)) (n + 1) +
        sumTo (fun u => if rangeSum π 0 u % q ≠ rangeSum π 0 (n + 1) % q then 1 else 0) (n + 1) := by
      unfold FmQ
      rw [← sumTo_add]
      exact sumTo_ext _ _ (n + 1) step
    have h1 : sumTo (fun u => (List.range (n - u)).countP (mismQ q π u)) (n + 1) = FmQ q π n := by
      simp only [sumTo, Nat.sub_self, List.range_zero, List.countP_nil, Nat.add_zero]; rfl
    have hmis := mismatch_countQ q π (rangeSum π 0 (n + 1) % q) (n + 1)
    have hpair := sumTo_clsQ_pairs_step q hq π (n + 1)
    have hnn : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hF, h1, hpair, hnn]
    omega

/-- Elementary AM-GM on `Nat`: `2 * x * y ≤ x * x + y * y`. -/
theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d x]; omega
    have e2 : 2 * (x * (x + d)) = 2 * (x * x) + 2 * (x * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [e1, e2]; omega
  · have h' : y ≤ x := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have e1 : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm d y]; omega
    have e2 : 2 * ((y + d) * y) = 2 * (y * y) + 2 * (y * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm d y]
    rw [e1, e2]; omega

/-- Discrete Cauchy–Schwarz on `sumTo`: `(∑_{i < m} f i)² ≤ m · ∑_{i < m} (f i)²`. -/
theorem cauchy_schwarz_sumTo (f : Nat → Nat) (m : Nat) :
    sumTo f m * sumTo f m ≤ m * sumTo (fun i => f i * f i) m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo]
    let S := sumTo f m
    let Q := sumTo (fun i => f i * f i) m
    let a := f m
    change S * S ≤ m * Q at ih
    change (S + a) * (S + a) ≤ (m + 1) * (Q + a * a)
    have hcross : 2 * (S * a) ≤ Q + m * (a * a) := by
      have hle : sumTo (fun i => 2 * (f i * a)) m ≤ sumTo (fun i => f i * f i + a * a) m :=
        sumTo_le_of_le _ _ m (fun i _ => two_mul_le_sq_add_sq (f i) a)
      have hL : sumTo (fun i => 2 * (f i * a)) m = 2 * (S * a) := by
        rw [sumTo_mul_left]
        congr 1
        have hr : sumTo (fun i => f i * a) m = sumTo (fun i => a * f i) m :=
          sumTo_ext _ _ m (fun i _ => Nat.mul_comm (f i) a)
        rw [hr, sumTo_mul_left, Nat.mul_comm a S]
      have hR : sumTo (fun i => f i * f i + a * a) m = Q + m * (a * a) := by
        rw [sumTo_add, sumTo_const]
      rw [hL, hR] at hle; exact hle
    have eL : (S + a) * (S + a) = S * S + 2 * (S * a) + a * a := by
      simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm a S]; omega
    have eR : (m + 1) * (Q + a * a) = m * Q + Q + m * (a * a) + a * a := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    rw [eL, eR]
    omega

/-! ## 5. Universal `q`-Colour First-Moment & Chirality Ceilings (Every `q ≥ 2`) -/

/-- Exact sum of positive multiples of `q` up to `q * L`: if `π` is a permutation of `1 .. q * L`
    whose first `L` entries are multiples of `q` and remaining entries are non-multiples of `q`,
    then `2 * rangeSum π 0 L = q * L * (L + 1)`. -/
theorem sum_nodup_subset_le (l1 l2 : List Nat) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.sum ≤ l2.sum := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hndxs⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hp := List.perm_cons_erase ha
    have hsum2 : l2.sum = a + (l2.erase a).sum := by
      have h1 : l2.sum = (a :: l2.erase a).sum := List.Perm.sum_nat hp
      simpa [List.sum_cons] using h1
    have hsub' : ∀ x ∈ xs, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) hne
    have ih' := ih (l2.erase a) hndxs hsub'
    simp only [List.sum_cons]; omega

theorem posUpTo_sum (L : Nat) : 2 * (posUpTo L).sum = L * (L + 1) := by
  induction L with
  | zero => simp [posUpTo]
  | succ L ih =>
    unfold posUpTo at *
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have e : (L + 1) * (L + 1 + 1) = L * (L + 1) + 2 * (L + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega

theorem posUpTo_nodup (L : Nat) : (posUpTo L).Nodup := by
  unfold posUpTo
  exact nodup_map_on (· + 1) (List.range L) List.nodup_range (fun a _ b _ e => by omega)

theorem q_colour_TA_eq (q L : Nat) (hq : 1 ≤ q) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hB : ∀ i, L ≤ i → i < q * L → π i % q ≠ 0) :
    2 * rangeSum π 0 L = q * (L * (L + 1)) := by
  let l1 := (List.range L).map (fun i => π i / q)
  let l2 := posUpTo L
  have hnd1 : l1.Nodup := nodup_map_on _ _ List.nodup_range (fun a ha b hb e => by
    rw [List.mem_range] at ha hb
    have hma := hA a ha; have hmb := hA b hb
    have ea := Nat.div_add_mod (π a) q
    have eb := Nat.div_add_mod (π b) q
    have hqeq : q * (π a / q) = q * (π b / q) := by rw [e]
    exact hp.2.1 a b (by have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega); omega)
                     (by have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega); omega) (by omega))
  have hsub12 : ∀ x ∈ l1, x ∈ l2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    have hLle : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega)
    have ⟨h1, h2⟩ := hp.1 i (by omega)
    have hm := hA i hi
    have ed := Nat.div_add_mod (π i) q
    have hlo : 1 ≤ π i / q := by
      by_cases h0 : π i / q = 0
      · rw [h0] at ed; simp at ed; omega
      · exact Nat.pos_of_ne_zero h0
    have hhi : π i / q ≤ L := by
      have : q * (π i / q) ≤ q * L := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    exact mem_posUpTo L _ hlo hhi
  have hsub21 : ∀ x ∈ l2, x ∈ l1 := by
    intro x hx
    simp only [l2, posUpTo, List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have h1 : 1 ≤ q * (k + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : q * (k + 1) ≤ q * L := Nat.mul_le_mul_left q (by omega)
    obtain ⟨i, hi, hpi⟩ := hp.2.2 (q * (k + 1)) h1 h2
    have hiL : i < L := by
      by_cases hge : L ≤ i
      · exfalso
        have hne := hB i hge hi
        rw [hpi, Nat.mul_mod_right] at hne
        exact hne rfl
      · omega
    simp only [l1, List.mem_map, List.mem_range]
    refine ⟨i, hiL, ?_⟩
    rw [hpi, Nat.mul_div_cancel_left (k + 1) (by omega)]
  have hle1 := sum_nodup_subset_le l1 l2 hnd1 hsub12
  have hle2 := sum_nodup_subset_le l2 l1 (posUpTo_nodup L) hsub21
  have hsum_eq : l1.sum = l2.sum := by omega
  have hmul : q * l1.sum = rangeSum π 0 L := by
    rw [rangeSum_eq_sum_range]
    have hmap : l1 = ((List.range L).map π).map (· / q) := by
      simp [l1, List.map_map, Function.comp]
    rw [hmap]
    exact mul_sum_div q _ (fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_range] at hi
      exact hA i hi)
  rw [← hmul, hsum_eq, Nat.mul_left_comm 2 q l2.sum, posUpTo_sum]

/-- Prefix sums inside `B_flat` (neutral pairs of sum `n`) step by `n` at pair boundaries. -/
theorem q_colour_pre_B (L K n : Nat) (π : Nat → Nat)
    (hpair : ∀ j, j < K → π (L + 2 * j) + π (L + 2 * j + 1) = n) :
    ∀ j, j ≤ K → rangeSum π 0 (L + 2 * j) = rangeSum π 0 L + j * n := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (by omega)
    have e1 : L + 2 * (j + 1) = (L + 2 * j) + 1 + 1 := by omega
    rw [e1]
    simp only [rangeSum, Nat.zero_add]
    have hp := hpair j (by omega)
    have e2 : (j + 1) * n = j * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [ih', e2]
    omega

/-- Exact count of colour-`0` prefix positions in `A ‖ B_flat`: `clsQ q π 0 (n + 1) = L + K + 1`. -/
theorem q_colour_cls0 (q L K : Nat) (_hq : 2 ≤ q) (π : Nat → Nat)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBpair : ∀ j, j < K → π (L + 2 * j) + π (L + 2 * j + 1) = q * L) :
    clsQ q π 0 (L + 2 * K + 1) = L + K + 1 := by
  have hpreA : ∀ u, u ≤ L → rangeSum π 0 u % q = 0 := by
    intro u hu
    induction u with
    | zero => simp [rangeSum]
    | succ u ih =>
      simp only [rangeSum, Nat.zero_add]
      have h1 := ih (by omega)
      have h2 := hA u (by omega)
      rw [Nat.add_mod, h1, h2]; simp
  have hAcls : clsQ q π 0 (L + 1) = L + 1 := by
    unfold clsQ
    have : sumTo (fun j => if rangeSum π 0 j % q = 0 then 1 else 0) (L + 1) =
        sumTo (fun _ => 1) (L + 1) :=
      sumTo_ext _ _ (L + 1) (fun j hj => by simp [hpreA j (by omega)])
    rw [this, sumTo_const, Nat.mul_one]
  have hBcls : ∀ k, k ≤ K → clsQ q π 0 (L + 1 + 2 * k) = L + 1 + k := by
    intro k hk
    induction k with
    | zero => simpa using hAcls
    | succ k ih =>
      have ih' := ih (by omega)
      have e1 : L + 1 + 2 * (k + 1) = (L + 1 + 2 * k) + 1 + 1 := by omega
      rw [e1]
      unfold clsQ at ih' ⊢
      simp only [sumTo]
      have eMid : L + 1 + 2 * k = L + 2 * k + 1 := by omega
      have eEnd : L + 1 + 2 * k + 1 = L + 2 * (k + 1) := by omega
      have hP0 := q_colour_pre_B L K (q * L) π hBpair k (by omega)
      have hP1 := q_colour_pre_B L K (q * L) π hBpair (k + 1) (by omega)
      have hTA0 := hpreA L (by omega)
      have hEndMod : rangeSum π 0 (L + 1 + 2 * k + 1) % q = 0 := by
        rw [eEnd, hP1, Nat.add_mod, hTA0, Nat.zero_add,
            show (k + 1) * (q * L) = q * ((k + 1) * L) from Nat.mul_left_comm (k + 1) q L,
            Nat.mul_mod_right, Nat.zero_mod]
      have hMidMod : rangeSum π 0 (L + 1 + 2 * k) % q ≠ 0 := by
        rw [eMid]
        have hstep : rangeSum π 0 (L + 2 * k + 1) = rangeSum π 0 (L + 2 * k) + π (L + 2 * k) := by
          simp [rangeSum]
        rw [hstep, hP0, Nat.add_mod]
        have hleft : (rangeSum π 0 L + k * (q * L)) % q = 0 := by
          rw [Nat.add_mod, hTA0, Nat.zero_add,
              show k * (q * L) = q * (k * L) from Nat.mul_left_comm k q L,
              Nat.mul_mod_right, Nat.zero_mod]
        rw [hleft, Nat.zero_add, Nat.mod_mod]
        exact hBmid k (by omega)
      simp only [hMidMod, hEndMod, ↓reduceIte]
      omega
  have e : L + 2 * K + 1 = L + 1 + 2 * K := by omega
  rw [e, hBcls K (by omega)]; omega

/-- **Theorem 5 (Universal `q`-Colour First-Moment Ceiling — EVERY Modulus `q ≥ 2`):**
    For EVERY modulus `q ≥ 2`, EVERY `L ≥ 1`, `2K = (q - 1)L`, `n = q L`, and EVERY permutation `π`
    of `{1, …, n}` with all multiples of `q` in positions `0 .. L - 1` (arbitrary order `A`) and all
    non-multiples of `q` in positions `L .. n - 1` as `K` neutral pairs summing to `n` (`B_flat`):
    `8 · (q L) · distinctSumCount (q L) π ≤ (3q² + q - 4) · q L³ + 4(q + 1) · q L² + 8 · M(A)`
    (asymptotically `S/n² ≤ (3q + 1)/(8q) - (1 - μ_A)/(2q²) + O(1/n)`). -/
theorem q_colour_first_moment_bound (q L K : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBpair : ∀ j, j < K → π (L + 2 * j) + π (L + 2 * j + 1) = q * L) :
    8 * (q * L) * distinctSumCount (q * L) π ≤
      (3 * (q * q) + q - 4) * (q * (L * (L * L))) +
      4 * (q + 1) * (q * (L * L)) +
      8 * sumTo (fun i => (i + 1) * π i) L := by
  let n := q * L
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) hL
  have hn_eq : L + 2 * K = n := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  have hBne : ∀ i, L ≤ i → i < n → π i % q ≠ 0 := by
    intro i hi1 hi2
    have hidx : i - L < 2 * K := by omega
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hsum := hBpair j hj
      have hne := hBmid j hj
      intro h0
      apply hne
      have hmod : (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0 := by
        rw [hsum, Nat.mul_mod_right]
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod
      exact hmod
  have hTA := q_colour_TA_eq q L (by omega) π hp hA hBne
  -- Note: TA ≤ (K + 1) * n for ALL q ≥ 2, L ≥ 1!
  have hTA_le : rangeSum π 0 L ≤ (K + 1) * n := by
    have h2 : 2 * rangeSum π 0 L ≤ 2 * ((K + 1) * n) := by
      rw [hTA]
      have hLle : L + 1 ≤ 2 * K + 2 := by
        have h1 : 1 * L ≤ (q - 1) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.one_mul] at h1; omega
      have hmul : q * (L * (L + 1)) ≤ q * (L * (2 * K + 2)) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left L hLle)
      have eR : q * (L * (2 * K + 2)) = 2 * ((K + 1) * (q * L)) := by
        rw [← Nat.mul_assoc q L, show 2 * K + 2 = 2 * (K + 1) from by omega,
            Nat.mul_comm (q * L) (2 * (K + 1)), Nat.mul_assoc 2 (K + 1)]
      rw [eR] at hmul; exact hmul
    omega
  -- Partition `allConsecSums n π` into 3 buckets:
  -- B1: `s % q = 0 ∧ s ≤ (K + 1) * n`  (at most `(K + 1) * L` targets)
  -- B2: `s % q = 0 ∧ s > (K + 1) * n`  (top-band crossing runs, at most `∑_{u < L} (TA - P(u)) / n`)
  -- B3: `s % q ≠ 0`                    (diff-colour runs)
  let U := (allConsecSums n π).eraseDups
  have hU_nd : U.Nodup := nodup_eraseDups _
  let L1 := (posUpTo ((K + 1) * L)).map (fun t => q * t)
  have hL1_len : L1.length = (K + 1) * L := by
    simp [L1, List.length_map, length_posUpTo]
  let L2 := (List.range L).flatMap fun u =>
    (List.range ((rangeSum π 0 L - rangeSum π 0 u) / n)).map fun r =>
      (rangeSum π 0 L - rangeSum π 0 u) + (K - r) * n
  have hL2_len : L2.length = sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u) / n) L := by
    unfold L2
    rw [length_flatMap_range]
    apply sumTo_ext; intro u _; simp
  let U0 := U.filter (fun s => decide (s % q = 0))
  let U1 := U.filter (fun s => decide (s % q ≠ 0))
  have hU_split : U.length = U0.length + U1.length := by
    have hfilt : ∀ (l : List Nat) (p : Nat → Bool),
        l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
      intro l p
      induction l with
      | nil => simp
      | cons a xs ih =>
        cases hpa : p a <;> simp [hpa] <;> omega
    have h := hfilt U (fun s => decide (s % q = 0))
    have hcomp : U.filter (fun a => !decide (a % q = 0)) = U1 := by
      apply List.filter_congr; intro x _; simp
    rw [hcomp] at h; exact h
  have hnodup_filter : ∀ (l : List Nat) (p : Nat → Bool), l.Nodup → (l.filter p).Nodup := by
    intro l p hnd
    induction l with
    | nil => simp
    | cons a xs ih =>
      have ⟨hna, hndxs⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp [hpa]; exact ih hndxs
      · simp only [List.filter_cons, hpa]
        refine List.nodup_cons.mpr ⟨?_, ih hndxs⟩
        intro hmem
        exact hna (List.mem_filter.mp hmem).1
  -- Bound U0 by L1 ++ L2
  have hU0_le : U0.length ≤ L1.length + L2.length := by
    apply nodup_length_le_append _ _ _ (hnodup_filter U _ hU_nd)
    intro s hs
    rw [List.mem_filter, List.mem_eraseDups] at hs
    obtain ⟨hs_all, hs0⟩ := hs
    simp only [decide_eq_true_eq] at hs0
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π s hs_all
    by_cases hle : segSum π u (u + d) ≤ (K + 1) * n
    · left
      simp only [L1, List.mem_map]
      have hpos_s : 1 ≤ segSum π u (u + d) := seg_pos π u d (hp.1 _ (by omega)).1
      have ed := Nat.div_add_mod (segSum π u (u + d)) q
      have hlo : 1 ≤ segSum π u (u + d) / q := by
        by_cases h0 : segSum π u (u + d) / q = 0
        · rw [h0] at ed; simp at ed; omega
        · exact Nat.pos_of_ne_zero h0
      have hhi : segSum π u (u + d) / q ≤ (K + 1) * L := by
        have eR : q * ((K + 1) * L) = (K + 1) * n := by
          simp only [n]; rw [Nat.mul_left_comm q (K + 1) L]
        have : q * (segSum π u (u + d) / q) ≤ q * ((K + 1) * L) := by
          rw [eR]; omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨segSum π u (u + d) / q, mem_posUpTo _ _ hlo hhi, ?_⟩
      omega
    · right
      have hgt : (K + 1) * n < segSum π u (u + d) := by omega
      have hseg := seg_eq π u d
      have ev_eq : u + (d + 1) = u + d + 1 := by omega
      rw [ev_eq] at hseg
      let v := u + d + 1
      change rangeSum π 0 v = rangeSum π 0 u + segSum π u (u + d) at hseg
      have hv_le : v ≤ n := by omega
      -- Must have u < L (otherwise run lies in B_flat, sum ≤ K * n)
      have huL : u < L := by
        by_cases hge : L ≤ u
        · exfalso
          have hPB := q_colour_pre_B L K n π hBpair K (by omega)
          have hPn : rangeSum π 0 n = rangeSum π 0 L + K * n := by
            calc rangeSum π 0 n = rangeSum π 0 (L + 2 * K) := by rw [hn_eq]
              _ = rangeSum π 0 L + K * n := hPB
          have h1 := pre_mono π L (u - L)
          have e1 : L + (u - L) = u := by omega
          rw [e1] at h1
          have h2 := pre_mono π v (n - v)
          have e2 : v + (n - v) = n := by omega
          rw [e2] at h2
          have hKn : K * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega
        · omega
      -- Must have L < v (otherwise run lies in A, sum ≤ TA ≤ (K + 1) * n)
      have hvL : L < v := by
        by_cases hle' : v ≤ L
        · exfalso
          have h2 := pre_mono π v (L - v)
          have e2 : v + (L - v) = L := by omega
          rw [e2] at h2
          omega
        · omega
      -- Prefix sum at u is 0 mod q, so prefix sum at v must be 0 mod q
      have hPu0 : rangeSum π 0 u % q = 0 := by
        have haux : ∀ t, t ≤ L → rangeSum π 0 t % q = 0 := by
          intro t ht
          induction t with
          | zero => simp [rangeSum]
          | succ t ih =>
            simp only [rangeSum, Nat.zero_add]
            rw [Nat.add_mod, ih (by omega), hA t (by omega)]; simp
        exact haux u (by omega)
      have hPv0 : rangeSum π 0 v % q = 0 := by
        rw [hseg, Nat.add_mod, hPu0, hs0]; simp
      -- Therefore v - L must be even (cannot be a midpoint L + 2j + 1)
      have hv_even : (v - L) % 2 = 0 := by
        by_cases hodd : (v - L) % 2 = 1
        · exfalso
          let j := (v - L) / 2
          have hj : j < K := by omega
          have evj : v = L + 2 * j + 1 := by omega
          rw [evj] at hPv0
          have hstep : rangeSum π 0 (L + 2 * j + 1) = rangeSum π 0 (L + 2 * j) + π (L + 2 * j) := by
            simp [rangeSum]
          rw [hstep, q_colour_pre_B L K n π hBpair j (by omega)] at hPv0
          have hTA0 : rangeSum π 0 L % q = 0 := by
            have haux : ∀ t, t ≤ L → rangeSum π 0 t % q = 0 := by
              intro t ht
              induction t with
              | zero => simp [rangeSum]
              | succ t ih =>
                simp only [rangeSum, Nat.zero_add]
                rw [Nat.add_mod, ih (by omega), hA t (by omega)]; simp
            exact haux L (by omega)
          have hleft : (rangeSum π 0 L + j * n) % q = 0 := by
            rw [Nat.add_mod, hTA0, Nat.zero_add,
                show j * n = q * (j * L) by simp only [n]; rw [Nat.mul_left_comm j q L],
                Nat.mul_mod_right, Nat.zero_mod]
          rw [Nat.add_mod, hleft, Nat.zero_add, Nat.mod_mod] at hPv0
          exact hBmid j hj hPv0
        · omega
      let k := (v - L) / 2
      have hk1 : 1 ≤ k := by omega
      have hkK : k ≤ K := by omega
      have evk : v = L + 2 * k := by omega
      have hPv_eq : rangeSum π 0 v = rangeSum π 0 L + k * n := by
        rw [evk]; exact q_colour_pre_B L K n π hBpair k hkK
      have hPu_le : rangeSum π 0 u ≤ rangeSum π 0 L := by
        have h := pre_mono π u (L - u)
        have e : u + (L - u) = L := by omega
        rw [e] at h; exact h
      have hs_eq : segSum π u (u + d) = (rangeSum π 0 L - rangeSum π 0 u) + k * n := by omega
      let r := K - k
      have hrK : K - r = k := by omega
      have hlt_r : r < (rangeSum π 0 L - rangeSum π 0 u) / n := by
        have hstep : (r + 1) * n < rangeSum π 0 L - rangeSum π 0 u := by
          have e1 : (r + 1) * n + k * n = (K + 1) * n := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        have hdiv : r + 1 ≤ (rangeSum π 0 L - rangeSum π 0 u) / n := by
          have := Nat.div_le_div_right (c := n) (by omega : (r + 1) * n ≤ rangeSum π 0 L - rangeSum π 0 u)
          rw [Nat.mul_div_cancel (r + 1) (by omega)] at this
          exact this
        omega
      simp only [L2, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨u, huL, r, hlt_r, by rw [hrK, hs_eq]⟩
  -- Bound U1 by countP of diff-colour runs in allConsecSums
  have hU1_le : U1.length ≤ (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) := by
    rw [List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (hnodup_filter U _ hU_nd)
    intro x hx
    rw [List.mem_filter, List.mem_eraseDups] at hx
    rw [List.mem_filter]; exact hx
  -- Bound diff-colour runs via Theorem 4 + Cauchy-Schwarz on minor colours 1 .. q - 1
  let D := (allConsecSums n π).countP (fun s => decide (s % q ≠ 0))
  have hDM := diffRunsQ_master q (by omega) n π
  change 2 * D + sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q = n * (n + 1) at hDM
  have hz0 : clsQ q π 0 (n + 1) = L + K + 1 := by
    rw [← hn_eq]; exact q_colour_cls0 q L K hq π hA hBmid hBpair
  have hcls_split : sumTo (fun c => clsQ q π c (n + 1)) q =
      clsQ q π 0 (n + 1) + sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1) := by
    have hsp := sumTo_split (fun c => clsQ q π c (n + 1)) 1 (q - 1)
    have e : 1 + (q - 1) = q := by omega
    rw [e] at hsp
    rw [hsp]
    have h1 : sumTo (fun c => clsQ q π c (n + 1)) 1 = clsQ q π 0 (n + 1) := by simp [sumTo]
    rw [h1]
    congr 1
    exact sumTo_ext _ _ (q - 1) (fun r _ => by congr 1; omega)
  have hsum_minor : sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1) = K := by
    have htot := clsQ_sum q (by omega) π (n + 1)
    rw [hcls_split, hz0] at htot
    omega
  have hpairs_split :
      sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q =
      (L + K + 1) * (L + K) +
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) := by
    have hsp := sumTo_split (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) 1 (q - 1)
    have e : 1 + (q - 1) = q := by omega
    rw [e] at hsp
    rw [hsp]
    have h1 : sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) 1 =
        (L + K + 1) * (L + K) := by
      simp [sumTo, hz0]
    rw [h1]
    congr 1
    exact sumTo_ext _ _ (q - 1) (fun r _ => by
      have : 1 + r = r + 1 := by omega
      rw [this])
  have hsq_rel :
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) + K =
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * clsQ q π (r + 1) (n + 1)) (q - 1) := by
    rw [← hsum_minor, ← sumTo_add]
    apply sumTo_ext; intro r _
    cases hz : clsQ q π (r + 1) (n + 1) with
    | zero => simp
    | succ k =>
      have e : k + 1 - 1 = k := by omega
      rw [e, Nat.mul_add, Nat.mul_one]
  have hCS := cauchy_schwarz_sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1)
  rw [hsum_minor] at hCS
  -- From hDM, hpairs_split, hsq_rel, hCS:
  -- 2 * (q - 1) * D + (q - 1) * (L + K + 1) * (L + K) + K² ≤ (q - 1) * n * (n + 1) + (q - 1) * K
  have hD_raw : 2 * (q - 1) * D + (q - 1) * ((L + K + 1) * (L + K)) + K * K ≤
      (q - 1) * (n * (n + 1)) + (q - 1) * K := by
    rw [hpairs_split] at hDM
    have hmul : (q - 1) * (2 * D) + (q - 1) * ((L + K + 1) * (L + K)) +
        (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) =
        (q - 1) * (n * (n + 1)) := by
      have h1 := congrArg ((q - 1) * ·) hDM
      rw [Nat.mul_add (q - 1) (2 * D), Nat.mul_add (q - 1) ((L + K + 1) * (L + K))] at h1
      omega
    have hsq_m : (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) +
        (q - 1) * K =
        (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * clsQ q π (r + 1) (n + 1)) (q - 1) := by
      rw [← Nat.mul_add, hsq_rel]
    have e2D : (q - 1) * (2 * D) = 2 * (q - 1) * D := by
      rw [Nat.mul_left_comm (q - 1) 2 D, Nat.mul_assoc 2 (q - 1) D]
    rw [e2D] at hmul
    omega
  -- Multiply by 4 and substitute 2K = (q - 1)L, n = qL, then cancel (q - 1) > 0:
  have hD_bound : 8 * D ≤ 3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L := by
    have h4 := Nat.mul_le_mul_left 4 hD_raw
    -- Algebraic identities cleared of fractions (with 2K = (q - 1)*L):
    have h2K2 : 4 * (K * K) = (q - 1) * ((q - 1) * (L * L)) := by
      have e1 : 4 * (K * K) = (2 * K) * (2 * K) := by
        rw [Nat.mul_assoc 2 K, Nat.mul_left_comm K 2 K, ← Nat.mul_assoc 2 2]
      rw [e1, hK]
      rw [Nat.mul_assoc (q - 1) L, Nat.mul_left_comm L (q - 1) L]
    have h2LK : 2 * (L + K) = (q + 1) * L := by
      have e : (q - 1) * L + 2 * L = (q + 1) * L := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hLK_prod : 4 * ((L + K + 1) * (L + K)) =
        ((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L := by
      have e1 : 4 * ((L + K + 1) * (L + K)) = (2 * (L + K) + 2) * (2 * (L + K)) := by
        have a1 : 2 * (L + K + 1) = 2 * (L + K) + 2 := by omega
        rw [← a1, Nat.mul_assoc 2 (L + K + 1), Nat.mul_left_comm (L + K + 1) 2 (L + K),
            ← Nat.mul_assoc 2 2]
      rw [e1, h2LK, Nat.add_mul]
      have a2 : (q + 1) * L * ((q + 1) * L) = (q + 1) * (q + 1) * (L * L) := by
        rw [Nat.mul_assoc (q + 1) L, Nat.mul_left_comm L (q + 1) L, ← Nat.mul_assoc]
      have a3 : 2 * ((q + 1) * L) = 2 * (q + 1) * L := (Nat.mul_assoc 2 (q + 1) L).symm
      rw [a2, a3]
    have hn_prod : 4 * (n * (n + 1)) = 4 * (q * q) * (L * L) + 4 * q * L := by
      have a1 : n * (n + 1) = (q * q) * (L * L) + q * L := by
        rw [Nat.mul_add, Nat.mul_one]
        congr 1
        simp only [n]; rw [Nat.mul_assoc q L, Nat.mul_left_comm L q L, ← Nat.mul_assoc]
      rw [a1, Nat.mul_add, ← Nat.mul_assoc 4 (q * q) (L * L), ← Nat.mul_assoc 4 q L]
    have h4K : 4 * K = 2 * (q - 1) * L := by
      have : 4 * K = 2 * (2 * K) := by omega
      rw [this, hK, Nat.mul_assoc]
    -- Now every term in h4 has an explicit factor `(q - 1)`:
    have hcancel : (q - 1) * (8 * D) ≤
        (q - 1) * (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) := by
      have eL1 : 4 * (2 * (q - 1) * D) = (q - 1) * (8 * D) := by
        calc 4 * (2 * (q - 1) * D)
            = 4 * (2 * ((q - 1) * D)) := by rw [Nat.mul_assoc 2 (q - 1) D]
          _ = (4 * 2) * ((q - 1) * D) := (Nat.mul_assoc 4 2 _).symm
          _ = 8 * ((q - 1) * D) := rfl
          _ = (q - 1) * (8 * D) := Nat.mul_left_comm 8 (q - 1) D
      have eL2 : 4 * ((q - 1) * ((L + K + 1) * (L + K))) =
          (q - 1) * (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), hLK_prod]
      have eR1 : 4 * ((q - 1) * (n * (n + 1))) =
          (q - 1) * (4 * (q * q) * (L * L) + 4 * q * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), hn_prod]
      have eR2 : 4 * ((q - 1) * K) = (q - 1) * (2 * (q - 1) * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), h4K]
      rw [Nat.mul_add 4 _ (K * K), Nat.mul_add 4 (2 * (q - 1) * D),
          Nat.mul_add 4 ((q - 1) * (n * (n + 1)))] at h4
      rw [eL1, eL2, h2K2, eR1, eR2] at h4
      have hpoly :
          (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) + (q - 1) * (L * L) +
          (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) =
          (4 * (q * q) * (L * L) + 4 * q * L) + 2 * (q - 1) * L := by
        have hcoef2 : (q + 1) * (q + 1) + (q - 1) + 3 * q * (q - 1) = 4 * (q * q) := by
          obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
          have e1 : t + 2 - 1 = t + 1 := by omega
          rw [e1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have ea : 3 * t * t = 3 * (t * t) := Nat.mul_assoc 3 t t
          omega
        have hcoef1 : 2 * (q + 1) + 4 * (q - 1) = 4 * q + 2 * (q - 1) := by omega
        have eLL : ((q + 1) * (q + 1)) * (L * L) + (q - 1) * (L * L) + 3 * q * (q - 1) * (L * L) =
            4 * (q * q) * (L * L) := by
          rw [← Nat.add_mul, ← Nat.add_mul, hcoef2]
        have eL : 2 * (q + 1) * L + 4 * (q - 1) * L = 4 * q * L + 2 * (q - 1) * L := by
          rw [← Nat.add_mul, ← Nat.add_mul, hcoef1]
        omega
      have hpoly_m :
          (q - 1) * (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) +
          (q - 1) * ((q - 1) * (L * L)) +
          (q - 1) * (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) =
          (q - 1) * (4 * (q * q) * (L * L) + 4 * q * L) +
          (q - 1) * (2 * (q - 1) * L) := by
        rw [← Nat.mul_add (q - 1), ← Nat.mul_add (q - 1), ← Nat.mul_add (q - 1), hpoly]
      omega
    exact Nat.le_of_mul_le_mul_left hcancel (by omega : 0 < q - 1)
  -- Bound n * L2.length ≤ M(A) using summation by parts!
  have hnL2 : n * L2.length ≤ sumTo (fun i => (i + 1) * π i) L := by
    rw [hL2_len, ← sumTo_mul_left]
    have hle : sumTo (fun u => n * ((rangeSum π 0 L - rangeSum π 0 u) / n)) L ≤
        sumTo (fun u => rangeSum π 0 L - rangeSum π 0 u) L :=
      sumTo_le_of_le _ _ L (fun u _ => Nat.mul_div_le _ n)
    have hsub : sumTo (fun u => rangeSum π 0 L - rangeSum π 0 u) L + sumTo (rangeSum π 0) L =
        L * rangeSum π 0 L := by
      rw [← sumTo_add]
      have h1 : sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u) + rangeSum π 0 u) L =
          sumTo (fun _ => rangeSum π 0 L) L := by
        apply sumTo_ext; intro u hu
        have hm := pre_mono π u (L - u)
        have e : u + (L - u) = L := by omega
        rw [e] at hm; omega
      rw [h1, sumTo_const]
    have hMom := sumTo_rangeSum_eq_moment π L
    omega
  -- Combine: S = U.length ≤ L1.length + L2.length + D
  have hS_le : distinctSumCount n π ≤ (K + 1) * L + L2.length + D := by
    change U.length ≤ (K + 1) * L + L2.length + D
    rw [hU_split, ← hL1_len]; omega
  -- Multiply by 8 * n:
  -- 8 * (K + 1) * L = 4 * (2K) * L + 8 * L = 4 * (q - 1) * L² + 8 * L
  have h8L1 : 8 * ((K + 1) * L) = 4 * (q - 1) * (L * L) + 8 * L := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    congr 1
    calc 8 * (K * L) = (4 * 2) * (K * L) := rfl
      _ = 4 * (2 * K) * L := by rw [Nat.mul_assoc 4 2, ← Nat.mul_assoc 2 K L, ← Nat.mul_assoc 4 (2 * K) L]
      _ = 4 * ((q - 1) * L) * L := by rw [hK]
      _ = 4 * (q - 1) * (L * L) := by rw [← Nat.mul_assoc 4 (q - 1) L, Nat.mul_assoc (4 * (q - 1)) L L]
  have h8LD : 8 * ((K + 1) * L + D) ≤ (3 * (q * q) + q - 4) * (L * L) + 4 * (q + 1) * L := by
    have hcoef2 : 4 * (q - 1) + 3 * q * (q - 1) = 3 * (q * q) + q - 4 := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
      have e1 : t + 2 - 1 = t + 1 := by omega
      rw [e1]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have ea : 3 * t * t = 3 * (t * t) := Nat.mul_assoc 3 t t
      omega
    have hcoef1 : 8 + 4 * (q - 1) = 4 * (q + 1) := by omega
    have e2 : 4 * (q - 1) * (L * L) + 3 * q * (q - 1) * (L * L) = (3 * (q * q) + q - 4) * (L * L) := by
      rw [← Nat.add_mul, hcoef2]
    have e1 : 8 * L + 4 * (q - 1) * L = 4 * (q + 1) * L := by
      rw [← Nat.add_mul, hcoef1]
    rw [Nat.mul_add, h8L1]
    omega
  have h8nLD := Nat.mul_le_mul_left n h8LD
  have eLHS : n * (8 * ((K + 1) * L + D)) = 8 * n * ((K + 1) * L + D) := by
    rw [Nat.mul_left_comm n 8, Nat.mul_assoc 8 n]
  have eRHS : n * ((3 * (q * q) + q - 4) * (L * L) + 4 * (q + 1) * L) =
      (3 * (q * q) + q - 4) * (q * (L * (L * L))) + 4 * (q + 1) * (q * (L * L)) := by
    rw [Nat.mul_add]
    congr 1
    · simp only [n]
      rw [Nat.mul_left_comm (q * L) (3 * (q * q) + q - 4) (L * L), Nat.mul_assoc q L (L * L)]
    · simp only [n]
      rw [Nat.mul_left_comm (q * L) (4 * (q + 1)) L, Nat.mul_assoc q L L]
  rw [eLHS, eRHS] at h8nLD
  have h8nS : 8 * n * distinctSumCount n π ≤ 8 * n * ((K + 1) * L + D) + 8 * (n * L2.length) := by
    have hm := Nat.mul_le_mul_left (8 * n) hS_le
    have e : 8 * n * ((K + 1) * L + L2.length + D) = 8 * n * ((K + 1) * L + D) + 8 * (n * L2.length) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; omega
    rw [e] at hm; exact hm
  change 8 * n * distinctSumCount n π ≤ _
  omega

/-- **Theorem 6 (Universal `q`-Colour Ceiling — Arbitrary Ordering `A`, Every `q ≥ 2`):**
    Plugging Hardy–Littlewood's `μ_A ≤ 2/3` into Theorem 5 gives, for EVERY `q ≥ 2` and ANY ordering `A`:
    `24 · distinctSumCount (q L) π ≤ (9q² + 3q - 4) L² + (12q + 24) L + 4`
    (i.e. `S/n² ≤ (3q + 1)/(8q) - 1/(6q²) + O(1/n)`: `19/48` at `q=2`, `43/108` at `q=3`,
    `59/150` at `q=5`, `229/588` at `q=7`, `559/1452` at `q=11`). -/
theorem q_colour_universal_cap (q L K : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBpair : ∀ j, j < K → π (L + 2 * j) + π (L + 2 * j + 1) = q * L) :
    24 * distinctSumCount (q * L) π ≤
      (9 * (q * q) + 3 * q - 4) * (L * L) + (12 * q + 24) * L + 4 := by
  have hFM := q_colour_first_moment_bound q L K hq hL hK π hp hA hBmid hBpair
  have hn_eq : L + 2 * K = q * L := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  have hBne : ∀ i, L ≤ i → i < q * L → π i % q ≠ 0 := by
    intro i hi1 hi2
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hsum := hBpair j hj
      have hne := hBmid j hj
      intro h0
      apply hne
      have hmod : (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0 := by
        rw [hsum, Nat.mul_mod_right]
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod
      exact hmod
  have hTA := q_colour_TA_eq q L (by omega) π hp hA hBne
  have hLle : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega)
  have hUp := first_moment_upper_mult_q q L (by omega) π
    (fun i hi => ⟨(hp.1 i (by omega)).1, hA i hi⟩)
    (fun i j hi hj e => hp.2.1 i j (by omega) (by omega) e)
    hTA
  have h3FM := Nat.mul_le_mul_left 3 hFM
  have h4Up := Nat.mul_le_mul_left 4 hUp
  have hqL_pos : 0 < q * L := Nat.mul_pos (by omega) hL
  have hmul : (q * L) * (24 * distinctSumCount (q * L) π) ≤
      (q * L) * ((9 * (q * q) + 3 * q - 4) * (L * L) + (12 * q + 24) * L + 4) := by
    have eL : (q * L) * (24 * distinctSumCount (q * L) π) =
        3 * (8 * (q * L) * distinctSumCount (q * L) π) := by
      calc (q * L) * (24 * distinctSumCount (q * L) π)
          = (q * L) * ((3 * 8) * distinctSumCount (q * L) π) := rfl
        _ = (q * L) * (3 * (8 * distinctSumCount (q * L) π)) := by rw [Nat.mul_assoc 3 8]
        _ = 3 * ((q * L) * (8 * distinctSumCount (q * L) π)) := Nat.mul_left_comm (q * L) 3 _
        _ = 3 * (8 * (q * L) * distinctSumCount (q * L) π) := by
              rw [Nat.mul_left_comm (q * L) 8, Nat.mul_assoc 8 (q * L)]
    have eR : (q * L) * ((9 * (q * q) + 3 * q - 4) * (L * L) + (12 * q + 24) * L + 4) =
        3 * ((3 * (q * q) + q - 4) * (q * (L * (L * L)))) +
        3 * (4 * (q + 1) * (q * (L * L))) +
        4 * (q * (2 * (L * (L * L)) + 3 * (L * L) + L)) := by
      have h1 : (q * L) * ((9 * (q * q) + 3 * q - 4) * (L * L)) =
          (9 * (q * q) + 3 * q - 4) * (q * (L * (L * L))) := by
        rw [Nat.mul_left_comm (q * L), Nat.mul_assoc q L (L * L)]
      have h2 : (q * L) * ((12 * q + 24) * L) = (12 * q + 24) * (q * (L * L)) := by
        rw [Nat.mul_left_comm (q * L), Nat.mul_assoc q L L]
      have h3 : (q * L) * 4 = 4 * (q * L) := Nat.mul_comm _ 4
      rw [Nat.mul_add, Nat.mul_add, h1, h2, h3]
      have a1 : 3 * ((3 * (q * q) + q - 4) * (q * (L * (L * L)))) =
          (3 * (3 * (q * q) + q - 4)) * (q * (L * (L * L))) := (Nat.mul_assoc _ _ _).symm
      have a2 : 3 * (4 * (q + 1) * (q * (L * L))) =
          (12 * (q + 1)) * (q * (L * L)) := by
        rw [← Nat.mul_assoc 3 (4 * (q + 1)), ← Nat.mul_assoc 3 4]
      have a3 : 4 * (q * (2 * (L * (L * L)) + 3 * (L * L) + L)) =
          8 * (q * (L * (L * L))) + 12 * (q * (L * L)) + 4 * (q * L) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have b1 : 4 * (q * (2 * (L * (L * L)))) = 8 * (q * (L * (L * L))) := by
          rw [Nat.mul_left_comm q 2, ← Nat.mul_assoc 4 2]
        have b2 : 4 * (q * (3 * (L * L))) = 12 * (q * (L * L)) := by
          rw [Nat.mul_left_comm q 3, ← Nat.mul_assoc 4 3]
        rw [b1, b2]
      rw [a1, a2, a3]
      have c3 : 3 * (3 * (q * q) + q - 4) + 8 = 9 * (q * q) + 3 * q - 4 := by
        have hqq : 4 ≤ 3 * (q * q) + q := by
          have : 4 ≤ q * q := Nat.mul_le_mul hq hq; omega
        omega
      have c2 : 12 * (q + 1) + 12 = 12 * q + 24 := by omega
      have m3 : (3 * (3 * (q * q) + q - 4)) * (q * (L * (L * L))) + 8 * (q * (L * (L * L))) =
          (9 * (q * q) + 3 * q - 4) * (q * (L * (L * L))) := by
        rw [← Nat.add_mul, c3]
      have m2 : (12 * (q + 1)) * (q * (L * L)) + 12 * (q * (L * L)) =
          (12 * q + 24) * (q * (L * L)) := by
        rw [← Nat.add_mul, c2]
      omega
    have e3M : 3 * (8 * sumTo (fun i => (i + 1) * π i) L) =
        4 * (6 * sumTo (fun i => (i + 1) * π i) L) := by
      rw [← Nat.mul_assoc 3 8, ← Nat.mul_assoc 4 6]
    simp only [Nat.mul_add] at h3FM
    rw [eL, eR]
    omega
  exact Nat.le_of_mul_le_mul_left hmul hqL_pos

/-- **Theorem 7 (Universal `q`-Colour Reversed-Chirality Ceiling for `B_flat ‖ A`):**
    For EVERY `q ≥ 2`, keeping `A(i) := π(2K + i)` in its original order and placing `B_flat` first:
    `8 · (q L) · S(q L, π) + 8 · M(A) ≤ (3q² + q) · q L³ + 4(q + 3) · q L² + 4 q L`
    (asymptotically `S/n² ≤ (3q + 1)/(8q) - μ_A/(2q²) + O(1/n)`, establishing the exact chirality gap
    `(2μ_A - 1)/(2q²)` for every modulus `q ≥ 2`). -/
theorem q_colour_reversed_chirality_bound (q L K : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hBmid : ∀ j, j < K → π (2 * j) % q ≠ 0)
    (hBpair : ∀ j, j < K → π (2 * j) + π (2 * j + 1) = q * L)
    (hA : ∀ i, i < L → π (2 * K + i) % q = 0) :
    8 * (q * L) * distinctSumCount (q * L) π +
      8 * sumTo (fun i => (i + 1) * π (2 * K + i)) L ≤
      (3 * (q * q) + q) * (q * (L * (L * L))) +
      4 * (q + 3) * (q * (L * L)) +
      4 * (q * L) := by
  have hn_eq : 2 * K + L = q * L := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  let π' := revPerm (q * L) π
  rw [(distinctSumCount_rev (q * L) π).symm]
  have hp' : IsPerm (q * L) π' := isPerm_rev (q * L) π hp
  have hA' : ∀ i, i < L → π' i % q = 0 := by
    intro i hi
    have e : q * L - 1 - i = 2 * K + (L - 1 - i) := by omega
    simp only [π', revPerm, e]
    exact hA (L - 1 - i) (by omega)
  have hBpair' : ∀ j, j < K → π' (L + 2 * j) + π' (L + 2 * j + 1) = q * L := by
    intro j hj
    have h1 := hBpair (K - 1 - j) (by omega)
    have e1 : q * L - 1 - (L + 2 * j) = 2 * (K - 1 - j) + 1 := by omega
    have e2 : q * L - 1 - (L + 2 * j + 1) = 2 * (K - 1 - j) := by omega
    simp only [π', revPerm, e1, e2]
    omega
  have hBmid' : ∀ j, j < K → π' (L + 2 * j) % q ≠ 0 := by
    intro j hj
    have e1 : q * L - 1 - (L + 2 * j) = 2 * (K - 1 - j) + 1 := by omega
    simp only [π', revPerm, e1]
    have hsum := hBpair (K - 1 - j) (by omega)
    have hne := hBmid (K - 1 - j) (by omega)
    intro h0
    apply hne
    have hmod : (π (2 * (K - 1 - j)) + π (2 * (K - 1 - j) + 1)) % q = 0 := by
      rw [hsum, Nat.mul_mod_right]
    rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod
    exact hmod
  have hFM := q_colour_first_moment_bound q L K hq hL hK π' hp' hA' hBmid' hBpair'
  let A := fun i => π (2 * K + i)
  have hM_eq : sumTo (fun i => (i + 1) * π' i) L =
      sumTo (fun i => (i + 1) * revPerm L A i) L := by
    apply sumTo_ext; intro i hi
    have e : q * L - 1 - i = 2 * K + (L - 1 - i) := by omega
    simp only [π', A, revPerm, e]
  have hDual := rev_moment_duality A L
  have hBne' : ∀ i, L ≤ i → i < q * L → π' i % q ≠ 0 := by
    intro i hi1 hi2
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid' j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hsum := hBpair' j hj; have hne := hBmid' j hj
      intro h0; apply hne
      have hmod : (π' (L + 2 * j) + π' (L + 2 * j + 1)) % q = 0 := by
        rw [hsum, Nat.mul_mod_right]
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod; exact hmod
  have hTA' := q_colour_TA_eq q L (by omega) π' hp' hA' hBne'
  have hTA_A : 2 * rangeSum A 0 L = q * (L * (L + 1)) := by
    have hrev : rangeSum A 0 L = rangeSum π' 0 L := by
      rw [← rangeSum_rev_full A L]
      have hgen : ∀ u, u ≤ L → rangeSum (revPerm L A) 0 u = rangeSum π' 0 u := by
        intro u hu
        induction u with
        | zero => simp [rangeSum]
        | succ u ih =>
          simp only [rangeSum, ih (by omega), A, π', revPerm]
          congr 1; congr 1; omega
      exact hgen L (by omega)
    rw [hrev]; exact hTA'
  have h8Dual : 8 * sumTo (fun i => (i + 1) * A i) L + 8 * sumTo (fun i => (i + 1) * π' i) L =
      4 * (q * (L * (L * L))) + 8 * (q * (L * L)) + 4 * (q * L) := by
    rw [hM_eq, ← Nat.mul_add, hDual]
    have e1 : 8 * ((L + 1) * rangeSum A 0 L) = 4 * ((L + 1) * (2 * rangeSum A 0 L)) := by
      rw [Nat.mul_left_comm (L + 1) 2, ← Nat.mul_assoc 4 2]
    rw [e1, hTA_A]
    have e2 : (L + 1) * (q * (L * (L + 1))) = q * (L * (L * L) + 2 * (L * L) + L) := by
      rw [Nat.mul_left_comm (L + 1) q]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have b1 : L * L * L = L * (L * L) := Nat.mul_assoc L L L
      omega
    rw [e2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have b2 : 4 * (q * (2 * (L * L))) = 8 * (q * (L * L)) := by
      rw [Nat.mul_left_comm q 2, ← Nat.mul_assoc 4 2]
    rw [b2]
  have hcoef3 : (3 * (q * q) + q - 4) + 4 = 3 * (q * q) + q := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq; omega
  have hsum3 : (3 * (q * q) + q - 4) * (q * (L * (L * L))) + 4 * (q * (L * (L * L))) =
      (3 * (q * q) + q) * (q * (L * (L * L))) := by
    rw [← Nat.add_mul, hcoef3]
  have hsum2 : 4 * (q + 1) * (q * (L * L)) + 8 * (q * (L * L)) = 4 * (q + 3) * (q * (L * L)) := by
    rw [← Nat.add_mul]; congr 1
  change 8 * (q * L) * distinctSumCount (q * L) π' + 8 * sumTo (fun i => (i + 1) * A i) L ≤ _
  omega

/-! ## 6. General Arbitrary-`B` Outer-Tail Crossing Condition (`P_A(u) + Q_B(v) < T_A`) -/

/-- **Theorem 8 (General Outer-Tail Crossing Condition — Dropping Flat `B`):**
    In ANY split `A ‖ B` of length `n = L + m` (`TA = rangeSum π 0 L`, `TB = rangeSum π L m`),
    every run `(u, d)` with sum exceeding both `TA` and `TB` crosses the junction (`u < L < v`,
    `v := u + d + 1`), satisfies the outer-tail convolution inequality `P_A(u) + Q_B(v) < TA`
    where `Q_B(v) := rangeSum π v (n - v)` is measured from `B`'s outer end, and if `A` holds
    only multiples of `q` (`q ≥ 1`), has sum `≡ 0 (mod q)` iff `P(v) ≡ 0 (mod q)`. -/
theorem outer_tail_crossing_cond (q L m : Nat) (_hq : 1 ≤ q) (π : Nat → Nat)
    (u d : Nat) (hu : u < L + m) (hd : d < L + m - u)
    (hgtA : rangeSum π 0 L < segSum π u (u + d))
    (hgtB : rangeSum π L m < segSum π u (u + d))
    (hA : ∀ i, i < L → π i % q = 0) :
    u < L ∧ L < u + d + 1 ∧
    rangeSum π 0 u + rangeSum π (u + d + 1) (L + m - (u + d + 1)) < rangeSum π 0 L ∧
    (segSum π u (u + d) % q = 0 ↔ rangeSum π 0 (u + d + 1) % q = 0) := by
  let v := u + d + 1
  have hseg := seg_eq π u d
  have ev : u + (d + 1) = v := by omega
  rw [ev] at hseg
  have htot := rangeSum_add π 0 L m
  simp only [Nat.zero_add] at htot
  have hT_v := rangeSum_add π 0 v (L + m - v)
  have evn : v + (L + m - v) = L + m := by omega
  simp only [Nat.zero_add, evn] at hT_v
  have huL : u < L := by
    by_cases hge : L ≤ u
    · exfalso
      have h1 := pre_mono π L (u - L)
      have e1 : L + (u - L) = u := by omega
      rw [e1] at h1
      omega
    · omega
  have hvL : L < v := by
    by_cases hle : v ≤ L
    · exfalso
      have h2 := pre_mono π v (L - v)
      have e2 : v + (L - v) = L := by omega
      rw [e2] at h2
      omega
    · omega
  have houter : rangeSum π 0 u + rangeSum π v (L + m - v) < rangeSum π 0 L := by omega
  have hPu0 : rangeSum π 0 u % q = 0 := by
    have haux : ∀ t, t ≤ L → rangeSum π 0 t % q = 0 := by
      intro t ht
      induction t with
      | zero => simp [rangeSum]
      | succ t ih =>
        simp only [rangeSum, Nat.zero_add]
        rw [Nat.add_mod, ih (by omega), hA t (by omega)]; simp
    exact haux u (by omega)
  have hmod : segSum π u (u + d) % q = 0 ↔ rangeSum π 0 v % q = 0 := by
    rw [hseg, Nat.add_mod, hPu0, Nat.zero_add, Nat.mod_mod]
  exact ⟨huL, hvL, houter, hmod⟩

end E34QColourMoment

#print axioms E34QColourMoment.isPerm_wrapLast
#print axioms E34QColourMoment.wrapLast_fixedParityOne
#print axioms E34QColourMoment.wrapLast_diff_le
#print axioms E34QColourMoment.eo_flat_prefix_area_bound
#print axioms E34QColourMoment.of_flat_prefix_area_bound
#print axioms E34QColourMoment.prefix_area_fam125_identities
#print axioms E34QColourMoment.first_moment_upper_mult_q
#print axioms E34QColourMoment.first_moment_lower_mult_q
#print axioms E34QColourMoment.diffRunsQ_master
#print axioms E34QColourMoment.cauchy_schwarz_sumTo
#print axioms E34QColourMoment.q_colour_first_moment_bound
#print axioms E34QColourMoment.q_colour_universal_cap
#print axioms E34QColourMoment.q_colour_reversed_chirality_bound
#print axioms E34QColourMoment.outer_tail_crossing_cond

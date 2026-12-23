import OEUpper
import TwoAxisAndAffineViews
import OddEvenOverlapAndJointCeiling

/-!
# Complete Odd-`n` `I(π) = 0` Classification & Upper-Quarter Bound,
# Zero-Overlap ↔ Zero-Cross-Length Equivalence, Exact `v + s` Unfreezing Ramp on Divisor-Snakes,
# and Universal `A ≥ 1` Affine Freeze Classification

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34TwoAxis.sameLenCount`, and `E34OddEvenOverlap.oddEvenOverlap`
(ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`/`AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`,
ZERO custom `axiom`).

## Main Theorems (`E34DivisorSnakeRamp`)

1. **Section 1 — Universal Zero-Overlap ↔ Zero-Cross-Length Equivalence:**
   - `distinctSumCount_add_oddEvenOverlap_le_sameLen` &
     `distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero`: for EVERY `n : Nat` and EVERY
     sequence `π : Nat → Nat`, `distinctSumCount n π + oddEvenOverlap n π ≤ sameLenCount n π`,
     so `S_v(π) = E(π) → I(π) = 0`.
   - `divisorSnake_no_crossLen_collision` & `divisorSnake_distinctSumCount_eq_sameLen`:
     every even-`n` divisor-snake `divisorSnake m g` (`g ∣ m`) has zero cross-length collisions
     (`S_v = E`).
   - `even_n_oddEvenOverlap_zero_iff_eq_sameLen`: for EVERY `m : Nat` and EVERY `IsPerm (2 * m) π`,
     `oddEvenOverlap (2 * m) π = 0 ↔ distinctSumCount (2 * m) π = sameLenCount (2 * m) π`.

2. **Section 2 — Complete Odd-`n` `I(π) = 0` Classification & All-`n` Upper-Quarter Theorem (`ALL`):**
   - `oddDivisorSnake`: exact lifted divisor-snake family on `S_{2m+1}` parametrized by `g ∣ m`
     (with `m + 1` inserted at index `2 * ((m / g + 1) / 2) * g`, matching `pi7Witness` at `m=3, g=1`).
   - `oddDivisorSnake_isPerm`, `oddDivisorSnake_no_crossLen_collision`,
     `oddDivisorSnake_distinctSumCount_eq_sameLen`, `oddDivisorSnake_oddEvenOverlap_zero`.
   - `oddDivisorSnake_exact_counts`: exact closed-form counts
     `|R_o| = c² + c'² + 2m + c' + 1 + (g - 1) ⌊(q - 1)/2⌋`,
     `|R_e| = 2 c c' + m + c`,
     `S = E = m² + 4m + 1 + (g - 1) ⌊(q - 1)/2⌋`.
   - `zero_oddEvenOverlap_odd_is_oddDivisorSnake`: complete classification on `S_{2m+1}` (`m ≥ 1`):
     `I(π) = 0` iff (up to reversal) `π = oddDivisorSnake m g` for some `g ∣ m` (`2 d(m)` solutions).
   - `odd_n_oddEvenOverlap_zero_iff_eq_sameLen` & `all_n_oddEvenOverlap_zero_iff_eq_sameLen`:
     for EVERY `n : Nat` and EVERY `IsPerm n π`, `oddEvenOverlap n π = 0 ↔ distinctSumCount n π = sameLenCount n π`.
   - `odd_n_zero_oddEvenOverlap_upper_quarter` & `all_n_zero_oddEvenOverlap_upper_quarter`:
     for EVERY odd `n = 2m + 1` (`m ≥ 1`), `2 * S(π) ≤ 2m² + 9m + 1` (equivalently `4 S ≤ n² + 7n - 6`);
     and for EVERY `n : Nat` (both even and odd), `4 * distinctSumCount n π ≤ n * n + 8 * n`
     (and `4 * distinctSumCount n π ≤ n * n + 8 * n - 8` for `n ≥ 2`).

3. **Section 3 — Exact `v + s` Unfreezing Ramp on Divisor-Snakes (`ALL-AFFINE`, `PAIRED`):**
   - `divisorSnake_affine_oddEvenOverlap_shift`: for `m = g * q` (`1 ≤ g`, `1 ≤ q`) and shift `s : Nat`,
     `oddEvenOverlap (2 * m) (affineSeq 1 s (divisorSnake m g))` equals `s * (q - 1)` for `1 ≤ s ≤ g - 1`
     and `0` for `s = 0 ∨ g ≤ s`.
   - `divisorSnake_shift_ramp`: exact affine distinct sum count `S_{1,s}(divisorSnake m g) = E - s(q - 1)`
     for `1 ≤ s ≤ g - 1` and `= E` for `s = 0 ∨ g ≤ s`.

4. **Section 4 — Complete Universal `A ≥ 1` Affine Freeze Classification on `S_{2m}` (`ALL-AFFINE`, `PAIRED`):**
   - `divisorSnake_two_v_plus_odd_freeze`: every `divisorSnake m g` freezes in every `2v + B` (`B` odd).
   - `snake_universal_affine_freeze` & `snakeOddEven_universal_affine_freeze`: both `divisorSnake m m`
     and `divisorSnake m 1` freeze across ALL `A ≥ 1`, `B : Nat`.
   - `universal_affine_freeze_iff_snake_or_snakeOddEven`: a permutation `π ∈ S_{2m}` (`m ≥ 1`)
     satisfies `∀ A B, 1 ≤ A → affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π`
     IFF `π` (or `revPerm (2 * m) π`) is `divisorSnake m m` or `divisorSnake m 1`.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34DivisorSnakeRamp

open E34OE E34MomentChirality E34TwoAxis E34OddEvenOverlap

/-! ## Section 0: Shared List, Congruence, and Reversal Helpers -/

private theorem nodup_append_local {α : Type} (l1 l2 : List α)
    (hl1 : l1.Nodup) (hl2 : l2.Nodup) (hdj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact hl2
  | cons a as ih =>
    rw [List.nodup_cons] at hl1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hl1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hl1.1 h1
    · exact hdj a (List.mem_cons_self ..) h2

private theorem nodup_filter_local {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], _ => by simp
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter_local p as hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_local p as hnd.2⟩

private theorem mem_iff_countP_pos_local (L : List Nat) (x : Nat) :
    x ∈ L ↔ 1 ≤ L.countP (· == x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.mem_cons, List.countP_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hb : (a == x) = false := beq_false_of_ne hax
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨fun h => ih.mp (h.resolve_left (fun he => hax he.symm)),
             fun h => Or.inr (ih.mpr h)⟩

private theorem mem_oddLenRuns_iff_local (n : Nat) (π : Nat → Nat) (s : Nat) :
    s ∈ oddLenRuns n π ↔ ∃ u d, u < n ∧ d < n - u ∧ d % 2 = 0 ∧ s = segSum π u (u + d) := by
  unfold oddLenRuns
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩; exact ⟨u, d, hu, hd, hmod, rfl⟩
  · rintro ⟨u, d, hu, hd, hmod, rfl⟩; exact ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩

private theorem mem_evenLenRuns_iff_local (n : Nat) (π : Nat → Nat) (s : Nat) :
    s ∈ evenLenRuns n π ↔ ∃ u d, u < n ∧ d < n - u ∧ d % 2 = 1 ∧ s = segSum π u (u + d) := by
  unfold evenLenRuns
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩; exact ⟨u, d, hu, hd, hmod, rfl⟩
  · rintro ⟨u, d, hu, hd, hmod, rfl⟩; exact ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩

private theorem sumTo_eq_zero_iff (f : Nat → Nat) (n : Nat) :
    E34OE.sumTo f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => simp [E34OE.sumTo]
  | succ k ih =>
    simp only [E34OE.sumTo]
    constructor
    · intro h i hi
      have h1 : E34OE.sumTo f k = 0 := by omega
      have h2 : f k = 0 := by omega
      by_cases hik : i < k
      · exact (ih.mp h1) i hik
      · have : i = k := by omega
        subst this; exact h2
    · intro h
      have h1 := ih.mpr (fun i hi => h i (by omega))
      have h2 := h k (by omega)
      omega

private theorem sumTo_filter_length (k : Nat) (q : Nat → Bool) :
    (((List.range k).map (· + 1)).filter q).length =
      E34OE.sumTo (fun s => if q (s + 1) then 1 else 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, E34OE.sumTo]
    cases q (k + 1) <;> simp

private theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem list_contains_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [List.contains, List.elem]
  | cons a as ih =>
    simp only [List.contains, List.elem, List.mem_cons] at ih ⊢
    by_cases hxa : x = a
    · subst hxa; simp
    · have hb : (x == a) = false := beq_false_of_ne hxa
      rw [hb]
      simp [hxa]

theorem oddEvenOverlap_eq_zero_iff (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    oddEvenOverlap n π = 0 ↔
      ∀ s, s ∈ oddLenRuns n π → s ∉ evenLenRuns n π := by
  unfold oddEvenOverlap
  rw [sumTo_eq_zero_iff]
  constructor
  · intro hz s ho he
    obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_oddLenRuns_iff_local n π s).mp ho
    have hbd : 1 ≤ segSum π u (u + d) ∧ segSum π u (u + d) ≤ rangeSum π 0 n :=
      E34OE.sum_bounds n π hpos _ (by
        simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨u, hu, d, hd, rfl⟩)
    have h1 := hz (segSum π u (u + d) - 1) (by omega)
    have hsub : segSum π u (u + d) - 1 + 1 = segSum π u (u + d) := by omega
    rw [hsub] at h1
    have hro : 1 ≤ runMultOdd n π (segSum π u (u + d)) :=
      (mem_iff_countP_pos_local (oddLenRuns n π) _).mp ho
    have hre : 1 ≤ runMultEven n π (segSum π u (u + d)) :=
      (mem_iff_countP_pos_local (evenLenRuns n π) _).mp he
    simp only [hro, hre, and_self, ↓reduceIte] at h1
    omega
  · intro hdisj s _
    by_cases hc : 1 ≤ runMultOdd n π (s + 1) ∧ 1 ≤ runMultEven n π (s + 1)
    · exfalso
      have ho : s + 1 ∈ oddLenRuns n π := (mem_iff_countP_pos_local (oddLenRuns n π) _).mpr hc.1
      have he : s + 1 ∈ evenLenRuns n π := (mem_iff_countP_pos_local (evenLenRuns n π) _).mpr hc.2
      exact hdisj (s + 1) ho he
    · simp [hc]

private theorem rangeSum_congr (π1 π2 : Nat → Nat) (u k : Nat)
    (h : ∀ i, u ≤ i → i < u + k → π1 i = π2 i) :
    rangeSum π1 u k = rangeSum π2 u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeSum]
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)), h (u + k) (by omega) (by omega)]

private theorem segSum_congr (n : Nat) (π1 π2 : Nat → Nat)
    (h : ∀ i, i < n → π1 i = π2 i) (u d : Nat) (hu : u < n) (hd : d < n - u) :
    segSum π1 u (u + d) = segSum π2 u (u + d) := by
  unfold segSum
  exact rangeSum_congr π1 π2 u (u + d + 1 - u) (fun i _ hi2 => h i (by omega))

private theorem list_flatMap_congr {α β : Type} (l : List α) (f1 f2 : α → List β)
    (h : ∀ x ∈ l, f1 x = f2 x) : l.flatMap f1 = l.flatMap f2 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_map_congr {α β : Type} (l : List α) (f1 f2 : α → β)
    (h : ∀ x ∈ l, f1 x = f2 x) : l.map f1 = l.map f2 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem distinctSumCount_congr (n : Nat) (π1 π2 : Nat → Nat)
    (h : ∀ i, i < n → π1 i = π2 i) :
    distinctSumCount n π1 = distinctSumCount n π2 := by
  unfold distinctSumCount allConsecSums
  congr 2
  apply list_flatMap_congr; intro u hu
  apply list_map_congr; intro d hd
  exact segSum_congr n π1 π2 h u d (List.mem_range.mp hu) (List.mem_range.mp hd)

private theorem sameLenCount_congr (n : Nat) (π1 π2 : Nat → Nat)
    (h : ∀ i, i < n → π1 i = π2 i) :
    sameLenCount n π1 = sameLenCount n π2 := by
  unfold sameLenCount allLenSums
  congr 2
  apply list_flatMap_congr; intro u hu
  apply list_map_congr; intro d hd
  rw [segSum_congr n π1 π2 h u d (List.mem_range.mp hu) (List.mem_range.mp hd)]

private theorem affineDistinctCount_congr (A B n : Nat) (π1 π2 : Nat → Nat)
    (h : ∀ i, i < n → π1 i = π2 i) :
    affineDistinctCount A B n π1 = affineDistinctCount A B n π2 := by
  unfold affineDistinctCount
  apply distinctSumCount_congr
  intro i hi; unfold affineSeq; rw [h i hi]

private theorem segSum_rev (n : Nat) (π : Nat → Nat) (u d : Nat)
    (hu : u < n) (hd : d < n - u) :
    segSum (revPerm n π) u (u + d) = segSum π (n - 1 - (u + d)) (n - 1 - u) := by
  unfold segSum
  have e1 : u + d + 1 - u = d + 1 := by omega
  have e2 : n - 1 - u + 1 - (n - 1 - (u + d)) = d + 1 := by omega
  rw [e1, e2, E34MomentChirality.rangeSum_rev π n u (d + 1) (by omega)]
  have e3 : n - u - (d + 1) = n - 1 - (u + d) := by omega
  rw [e3]

private theorem sameLenCount_rev (n : Nat) (π : Nat → Nat) :
    sameLenCount n (revPerm n π) = sameLenCount n π := by
  unfold sameLenCount
  have hsub1 : ∀ p ∈ (allLenSums n (revPerm n π)).eraseDups, p ∈ (allLenSums n π).eraseDups := by
    intro p hp
    rw [E34TwoAxis.mem_eraseDups_iff] at hp ⊢
    simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp ⊢
    obtain ⟨u, hu, d, hd, rfl⟩ := hp
    refine ⟨n - 1 - (u + d), by omega, d, by omega, ?_⟩
    rw [segSum_rev n π u d hu hd]
    have e : n - 1 - (u + d) + d = n - 1 - u := by omega
    rw [e]
  have hsub2 : ∀ p ∈ (allLenSums n π).eraseDups, p ∈ (allLenSums n (revPerm n π)).eraseDups := by
    intro p hp
    rw [E34TwoAxis.mem_eraseDups_iff] at hp ⊢
    simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp ⊢
    obtain ⟨u, hu, d, hd, rfl⟩ := hp
    refine ⟨n - 1 - (u + d), by omega, d, by omega, ?_⟩
    rw [segSum_rev n π (n - 1 - (u + d)) d (by omega) (by omega)]
    have e1 : n - 1 - (n - 1 - (u + d) + d) = u := by omega
    have e2 : n - 1 - (n - 1 - (u + d)) = u + d := by omega
    rw [e1, e2]
  have h1 := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _) hsub1
  have h2 := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _) hsub2
  omega

private theorem affineDistinctCount_rev (A B n : Nat) (π : Nat → Nat) :
    affineDistinctCount A B n (revPerm n π) = affineDistinctCount A B n π := by
  unfold affineDistinctCount
  have heq : ∀ i, i < n → affineSeq A B (revPerm n π) i = revPerm n (affineSeq A B π) i := by
    intro i _; rfl
  rw [distinctSumCount_congr n _ _ heq, E34MomentChirality.distinctSumCount_rev n (affineSeq A B π)]

private theorem isPerm_rev (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm n (revPerm n π) := by
  refine ⟨fun i hi => hp.1 (n - 1 - i) (by omega),
          fun i j hi hj heq => by have := hp.2.1 _ _ (by omega) (by omega) heq; omega,
          fun y hy1 hy2 => ?_⟩
  obtain ⟨j, hj, hpy⟩ := hp.2.2 y hy1 hy2
  refine ⟨n - 1 - j, by omega, ?_⟩
  unfold revPerm
  rwa [show n - 1 - (n - 1 - j) = j by omega]

private theorem oddEvenOverlap_rev_zero (n : Nat) (π : Nat → Nat)
    (hdisj : ∀ s, s ∈ oddLenRuns n π → s ∉ evenLenRuns n π) :
    ∀ s, s ∈ oddLenRuns n (revPerm n π) → s ∉ evenLenRuns n (revPerm n π) := by
  intro s ho he
  obtain ⟨u1, d1, hu1, hd1, hp1, rfl⟩ := (mem_oddLenRuns_iff_local n _ s).mp ho
  obtain ⟨u2, d2, hu2, hd2, hp2, heq⟩ := (mem_evenLenRuns_iff_local n _ _).mp he
  rw [segSum_rev n π u1 d1 hu1 hd1] at heq
  rw [segSum_rev n π u2 d2 hu2 hd2] at heq
  have ho' : segSum π (n - 1 - (u1 + d1)) (n - 1 - u1) ∈ oddLenRuns n π := by
    rw [mem_oddLenRuns_iff_local]
    refine ⟨n - 1 - (u1 + d1), d1, by omega, by omega, hp1, ?_⟩
    rw [show n - 1 - (u1 + d1) + d1 = n - 1 - u1 by omega]
  have he' : segSum π (n - 1 - (u2 + d2)) (n - 1 - u2) ∈ evenLenRuns n π := by
    rw [mem_evenLenRuns_iff_local]
    refine ⟨n - 1 - (u2 + d2), d2, by omega, by omega, hp2, ?_⟩
    rw [show n - 1 - (u2 + d2) + d2 = n - 1 - u2 by omega]
  rw [heq] at ho'
  exact hdisj _ ho' he'

private theorem distinctSumCount_eq_sameLen_of_no_crossLen (n : Nat) (π : Nat → Nat)
    (hinj : ∀ u1 d1 u2 d2, u1 < n → d1 < n - u1 → u2 < n → d2 < n - u2 →
      segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) → d1 = d2) :
    distinctSumCount n π = sameLenCount n π := by
  unfold distinctSumCount sameLenCount
  have hmap : allConsecSums n π = (allLenSums n π).map Prod.snd := by
    unfold allConsecSums allLenSums
    rw [List.map_flatMap]
    congr 1; funext u
    rw [List.map_map]; rfl
  rw [hmap]
  apply E34TwoAxis.eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hd := hinj u1 d1 u2 d2 hu1 hd1 hu2 hd2 heq
  exact Prod.ext (by omega) heq

/-! ## Section 1: Universal Zero-Overlap ↔ Zero-Cross-Length Bridge -/

private def oddLenPairs (n : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u =>
    ((List.range (n - u)).filter (fun d => d % 2 == 0)).map fun d => (d + 1, segSum π u (u + d))

private def evenLenPairs (n : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u =>
    ((List.range (n - u)).filter (fun d => d % 2 == 1)).map fun d => (d + 1, segSum π u (u + d))

private theorem sameLenCount_eq_oddPairs_add_evenPairs (n : Nat) (π : Nat → Nat) :
    sameLenCount n π = (oddLenPairs n π).eraseDups.length + (evenLenPairs n π).eraseDups.length := by
  have hdisj : ∀ p ∈ (oddLenPairs n π).eraseDups, p ∉ (evenLenPairs n π).eraseDups := by
    intro p hp1 hp2
    rw [E34TwoAxis.mem_eraseDups_iff] at hp1 hp2
    simp only [oddLenPairs, evenLenPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, beq_iff_eq] at hp1 hp2
    obtain ⟨u1, _, d1, ⟨_, hm1⟩, rfl⟩ := hp1
    obtain ⟨u2, _, d2, ⟨_, hm2⟩, heq⟩ := hp2
    have hL := (Prod.mk.inj heq).1
    omega
  have hnd_u : ((oddLenPairs n π).eraseDups ++ (evenLenPairs n π).eraseDups).Nodup :=
    nodup_append_local _ _ (E34TwoAxis.eraseDups_nodup _) (E34TwoAxis.eraseDups_nodup _) hdisj
  have hsub1 : ∀ p ∈ (allLenSums n π).eraseDups,
      p ∈ (oddLenPairs n π).eraseDups ++ (evenLenPairs n π).eraseDups := by
    intro p hp
    rw [E34TwoAxis.mem_eraseDups_iff] at hp
    simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨u, hu, d, hd, rfl⟩ := hp
    rw [List.mem_append, E34TwoAxis.mem_eraseDups_iff, E34TwoAxis.mem_eraseDups_iff]
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · left
      simp only [oddLenPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨u, hu, d, ⟨hd, h0⟩, rfl⟩
    · right
      simp only [evenLenPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨u, hu, d, ⟨hd, h1⟩, rfl⟩
  have hsub2 : ∀ p ∈ (oddLenPairs n π).eraseDups ++ (evenLenPairs n π).eraseDups,
      p ∈ (allLenSums n π).eraseDups := by
    intro p hp
    rw [List.mem_append, E34TwoAxis.mem_eraseDups_iff, E34TwoAxis.mem_eraseDups_iff] at hp
    rw [E34TwoAxis.mem_eraseDups_iff]
    simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range]
    rcases hp with ho | he
    · simp only [oddLenPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at ho
      obtain ⟨u, hu, d, ⟨hd, _⟩, rfl⟩ := ho
      exact ⟨u, hu, d, hd, rfl⟩
    · simp only [evenLenPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at he
      obtain ⟨u, hu, d, ⟨hd, _⟩, rfl⟩ := he
      exact ⟨u, hu, d, hd, rfl⟩
  have h1 := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _) hsub1
  have h2 := E34TwoAxis.nodup_length_le_of_subset _ _ hnd_u hsub2
  rw [List.length_append] at h1 h2
  unfold sameLenCount; omega

/-- **Universal `S + I ≤ |R_o| + |R_e| ≤ E` inequality (`ALL`, zero hypotheses on `π`):**
    For EVERY `n : Nat` and EVERY sequence `π : Nat → Nat`,
    `distinctSumCount n π + oddEvenOverlap n π ≤ sameLenCount n π`. -/
theorem distinctSumCount_add_oddEvenOverlap_le_sameLen (n : Nat) (π : Nat → Nat) :
    distinctSumCount n π + oddEvenOverlap n π ≤ sameLenCount n π := by
  let Lo := (oddLenRuns n π).eraseDups
  let Le := (evenLenRuns n π).eraseDups
  let La := (allConsecSums n π).eraseDups
  let LeIn := Le.filter (fun x => Lo.contains x)
  let LeOut := Le.filter (fun x => !Lo.contains x)
  have hsplit : LeIn.length + LeOut.length = Le.length :=
    length_filter_add_not (fun x => Lo.contains x) Le
  have hsub_all : ∀ x ∈ La, x ∈ Lo ++ LeOut := by
    intro x hx
    obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n π x (List.mem_eraseDups.mp hx)
    rw [List.mem_append]
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · left; exact List.mem_eraseDups.mpr ((mem_oddLenRuns_iff_local n π _).mpr ⟨u, d, hu, hd, h0, rfl⟩)
    · by_cases hmem : segSum π u (u + d) ∈ Lo
      · exact Or.inl hmem
      · right
        rw [List.mem_filter]
        refine ⟨List.mem_eraseDups.mpr ((mem_evenLenRuns_iff_local n π _).mpr ⟨u, d, hu, hd, h1, rfl⟩), ?_⟩
        cases hc : Lo.contains (segSum π u (u + d))
        · rfl
        · exact absurd ((list_contains_iff Lo _).mp hc) hmem
  have hLa_le : La.length ≤ Lo.length + LeOut.length := by
    have h := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub_all
    rwa [List.length_append] at h
  let T := rangeSum π 0 n
  let Uov := ((List.range T).map (· + 1)).filter
    (fun x => decide (1 ≤ runMultOdd n π x ∧ 1 ≤ runMultEven n π x))
  have hUov_len : Uov.length = oddEvenOverlap n π := by
    dsimp [Uov]
    rw [sumTo_filter_length]
    unfold oddEvenOverlap
    have hcongr : ∀ (f g : Nat → Nat) (k : Nat), (∀ i, i < k → f i = g i) → E34OE.sumTo f k = E34OE.sumTo g k := by
      intro f g k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro h; simp only [E34OE.sumTo, ih (fun i hi => h i (by omega)), h k (by omega)]
    apply hcongr; intro s _
    by_cases hc : 1 ≤ runMultOdd n π (s + 1) ∧ 1 ≤ runMultEven n π (s + 1) <;> simp [hc]
  have hUov_nd : Uov.Nodup :=
    nodup_filter_local _ _ (E34TwoAxis.nodup_range_map (· + 1) T (fun _ _ _ _ h => by omega))
  have hUov_sub : ∀ x ∈ Uov, x ∈ LeIn := by
    intro x hx
    rw [List.mem_filter] at hx
    have ⟨ho, he⟩ := of_decide_eq_true hx.2
    have hmo : x ∈ Lo := List.mem_eraseDups.mpr ((mem_iff_countP_pos_local (oddLenRuns n π) x).mpr ho)
    have hme : x ∈ Le := List.mem_eraseDups.mpr ((mem_iff_countP_pos_local (evenLenRuns n π) x).mpr he)
    rw [List.mem_filter]
    exact ⟨hme, (list_contains_iff Lo x).mpr hmo⟩
  have hI_le : oddEvenOverlap n π ≤ LeIn.length := by
    rw [← hUov_len]
    exact E34OE.length_le_of_nodup_subset hUov_nd hUov_sub
  have hmap_o : oddLenRuns n π = (oddLenPairs n π).map Prod.snd := by
    unfold oddLenRuns oddLenPairs
    rw [List.map_flatMap]; congr 1; funext u; rw [List.map_map]; rfl
  have hmap_e : evenLenRuns n π = (evenLenPairs n π).map Prod.snd := by
    unfold evenLenRuns evenLenPairs
    rw [List.map_flatMap]; congr 1; funext u; rw [List.map_map]; rfl
  have hLo_le : Lo.length ≤ (oddLenPairs n π).eraseDups.length := by
    dsimp [Lo]; rw [hmap_o]; exact E34TwoAxis.eraseDups_map_le Prod.snd _
  have hLe_le : Le.length ≤ (evenLenPairs n π).eraseDups.length := by
    dsimp [Le]; rw [hmap_e]; exact E34TwoAxis.eraseDups_map_le Prod.snd _
  have hE := sameLenCount_eq_oddPairs_add_evenPairs n π
  unfold distinctSumCount
  dsimp [La] at hLa_le
  omega

/-- **Universal Zero-Cross-Length → Zero-Overlap Bridge (`ALL`):**
    For EVERY `n : Nat` and EVERY sequence `π : Nat → Nat`,
    `distinctSumCount n π = sameLenCount n π → oddEvenOverlap n π = 0`. -/
theorem distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero (n : Nat) (π : Nat → Nat)
    (heq : distinctSumCount n π = sameLenCount n π) :
    oddEvenOverlap n π = 0 := by
  have h := distinctSumCount_add_oddEvenOverlap_le_sameLen n π
  omega

private theorem divisorSnake_segSum_div_odd (m g u d : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hu : u < 2 * m) (hd : d < 2 * m - u) (hdm : d % 2 = 0) :
    segSum (divisorSnake m g) u (u + d) / (2 * m + 1) = d / 2 := by
  have hc := divisorSnake_constPairSum m g hg hdvd
  have hM : 0 < 2 * m + 1 := by omega
  have hseg : segSum (divisorSnake m g) u (u + d) = rangeSum (divisorSnake m g) u (d + 1) := by
    unfold segSum; congr 1; omega
  have hbd := (E34TwoAxis.constPairSum_run_bounds m _ hc u (d + 1) (by omega) (by omega)).1 (by omega)
  rw [← hseg] at hbd
  have hdiv_d : (d + 1) / 2 = d / 2 := by omega
  rw [hdiv_d] at hbd
  have hm1 : (d / 2 + 1) * (2 * m + 1) = (d / 2) * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul (d / 2) (2 * m + 1)
  let rem := segSum (divisorSnake m g) u (u + d) - (d / 2) * (2 * m + 1)
  have hrem_lt : rem < 2 * m + 1 := by dsimp [rem]; omega
  have hre : segSum (divisorSnake m g) u (u + d) = (2 * m + 1) * (d / 2) + rem := by
    rw [Nat.mul_comm]; dsimp [rem]; omega
  rw [hre, Nat.mul_add_div hM, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem divisorSnake_segSum_div_even (m g u d : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hu : u < 2 * m) (hd : d < 2 * m - u) (hdm : d % 2 = 1) :
    segSum (divisorSnake m g) u (u + d) / (2 * m + 1) = d / 2 + 1 := by
  have hc := divisorSnake_constPairSum m g hg hdvd
  have hM : 0 < 2 * m + 1 := by omega
  have hpi_e : ∀ k, k < m → divisorSnake m g (2 * k) = divisorSnakeA g k := by
    intro k _; unfold divisorSnake
    simp [Nat.mul_mod_right, Nat.mul_div_right k (by decide : 0 < 2)]
  have hseg := E34OE.seg_eq (divisorSnake m g) u d
  let q := d / 2 + 1
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1'
  · let i := u / 2
    have hu_eq : u = 2 * i := by omega
    have huv : u + (d + 1) = 2 * (i + q) := by omega
    rw [huv, hu_eq, E34TwoAxis.constPairSum_prefix_even m _ hc i (by omega),
        E34TwoAxis.constPairSum_prefix_even m _ hc (i + q) (by omega)] at hseg
    have hm : (i + q) * (2 * m + 1) = i * (2 * m + 1) + q * (2 * m + 1) := Nat.add_mul i q (2 * m + 1)
    have hs : segSum (divisorSnake m g) (2 * i) (2 * i + d) = q * (2 * m + 1) := by omega
    rw [hu_eq, hs, Nat.mul_div_cancel q hM]
  · let i := u / 2
    have hu_eq : u = 2 * i + 1 := by omega
    have huv : u + (d + 1) = 2 * (i + q) + 1 := by omega
    rw [huv, hu_eq] at hseg
    have hp1 : rangeSum (divisorSnake m g) 0 (2 * i + 1) = i * (2 * m + 1) + divisorSnakeA g i := by
      simp only [rangeSum, Nat.zero_add, E34TwoAxis.constPairSum_prefix_even m _ hc i (by omega),
        hpi_e i (by omega)]
    have hp2 : rangeSum (divisorSnake m g) 0 (2 * (i + q) + 1) =
        (i + q) * (2 * m + 1) + divisorSnakeA g (i + q) := by
      simp only [rangeSum, Nat.zero_add, E34TwoAxis.constPairSum_prefix_even m _ hc (i + q) (by omega),
        hpi_e (i + q) (by omega)]
    rw [hp1, hp2] at hseg
    have hmono := divisorSnakeA_strict_mono g i (i + q) hg (by omega)
    have hb1 := divisorSnakeA_bounds m g i hg hdvd (by omega)
    have hb2 := divisorSnakeA_bounds m g (i + q) hg hdvd (by omega)
    have hm : (i + q) * (2 * m + 1) = i * (2 * m + 1) + q * (2 * m + 1) := Nat.add_mul i q (2 * m + 1)
    have hs : segSum (divisorSnake m g) (2 * i + 1) (2 * i + 1 + d) =
        (2 * m + 1) * q + (divisorSnakeA g (i + q) - divisorSnakeA g i) := by
      rw [Nat.mul_comm (2 * m + 1) q]; omega
    rw [hu_eq, hs, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- **Zero Cross-Length Collisions on Every Even-`n` Divisor-Snake:**
    In `divisorSnake m g` (`1 ≤ g`, `g ∣ m`), two consecutive runs with equal sum MUST have equal length. -/
theorem divisorSnake_no_crossLen_collision (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    ∀ u1 d1 u2 d2, u1 < 2 * m → d1 < 2 * m - u1 → u2 < 2 * m → d2 < 2 * m - u2 →
      segSum (divisorSnake m g) u1 (u1 + d1) = segSum (divisorSnake m g) u2 (u2 + d2) →
      d1 = d2 := by
  intro u1 d1 u2 d2 hu1 hd1 hu2 hd2 heq
  have hdisj := divisorSnake_oddEvenOverlap_zero m g hg hdvd
  have hpar : d1 % 2 = d2 % 2 := by
    rcases Nat.mod_two_eq_zero_or_one d1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one d2 with h2 | h2
    · omega
    · exfalso
      have ho : segSum (divisorSnake m g) u1 (u1 + d1) ∈ oddLenRuns (2 * m) (divisorSnake m g) :=
        (mem_oddLenRuns_iff_local (2 * m) _ _).mpr ⟨u1, d1, hu1, hd1, h1, rfl⟩
      have he : segSum (divisorSnake m g) u1 (u1 + d1) ∈ evenLenRuns (2 * m) (divisorSnake m g) :=
        (mem_evenLenRuns_iff_local (2 * m) _ _).mpr ⟨u2, d2, hu2, hd2, h2, heq⟩
      exact hdisj _ ho he
    · exfalso
      have ho : segSum (divisorSnake m g) u1 (u1 + d1) ∈ oddLenRuns (2 * m) (divisorSnake m g) :=
        (mem_oddLenRuns_iff_local (2 * m) _ _).mpr ⟨u2, d2, hu2, hd2, h2, heq⟩
      have he : segSum (divisorSnake m g) u1 (u1 + d1) ∈ evenLenRuns (2 * m) (divisorSnake m g) :=
        (mem_evenLenRuns_iff_local (2 * m) _ _).mpr ⟨u1, d1, hu1, hd1, h1, rfl⟩
      exact hdisj _ ho he
    · omega
  rcases Nat.mod_two_eq_zero_or_one d1 with h1 | h1
  · have hq1 := divisorSnake_segSum_div_odd m g u1 d1 hg hdvd hu1 hd1 h1
    have hq2 := divisorSnake_segSum_div_odd m g u2 d2 hg hdvd hu2 hd2 (by omega)
    rw [heq] at hq1; omega
  · have hq1 := divisorSnake_segSum_div_even m g u1 d1 hg hdvd hu1 hd1 h1
    have hq2 := divisorSnake_segSum_div_even m g u2 d2 hg hdvd hu2 hd2 (by omega)
    rw [heq] at hq1; omega

/-- Every even-`n` divisor-snake attains `distinctSumCount = sameLenCount`. -/
theorem divisorSnake_distinctSumCount_eq_sameLen (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    distinctSumCount (2 * m) (divisorSnake m g) = sameLenCount (2 * m) (divisorSnake m g) :=
  distinctSumCount_eq_sameLen_of_no_crossLen (2 * m) (divisorSnake m g)
    (divisorSnake_no_crossLen_collision m g hg hdvd)

/-- **Even-`n` Zero-Overlap ↔ Zero-Cross-Length Equivalence (`ALL`):**
    For EVERY `m : Nat` and EVERY permutation `IsPerm (2 * m) π`,
    `oddEvenOverlap (2 * m) π = 0 ↔ distinctSumCount (2 * m) π = sameLenCount (2 * m) π`. -/
theorem even_n_oddEvenOverlap_zero_iff_eq_sameLen (m : Nat) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π) :
    oddEvenOverlap (2 * m) π = 0 ↔ distinctSumCount (2 * m) π = sameLenCount (2 * m) π := by
  constructor
  · intro hI
    cases m with
    | zero => rfl
    | succ k =>
      have hdisj := (oddEvenOverlap_eq_zero_iff (2 * (k + 1)) π (fun i hi => (hp.1 i hi).1)).mp hI
      obtain ⟨g, hg1, hdvd, hcases⟩ :=
        zero_oddEvenOverlap_is_divisorSnake (k + 1) (by omega) π hp hdisj
      have hds := divisorSnake_distinctSumCount_eq_sameLen (k + 1) g hg1 hdvd
      rcases hcases with h1 | h2
      · rw [distinctSumCount_congr (2 * (k + 1)) π (divisorSnake (k + 1) g) h1,
            sameLenCount_congr (2 * (k + 1)) π (divisorSnake (k + 1) g) h1]
        exact hds
      · rw [← E34MomentChirality.distinctSumCount_rev (2 * (k + 1)) π,
            ← sameLenCount_rev (2 * (k + 1)) π,
            distinctSumCount_congr (2 * (k + 1)) _ (divisorSnake (k + 1) g) h2,
            sameLenCount_congr (2 * (k + 1)) _ (divisorSnake (k + 1) g) h2]
        exact hds
  · exact distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero (2 * m) π

/-- Helper: exact two-case formula for `divisorSnakeA g (i + r) - divisorSnakeA g i`. -/
private theorem divisorSnakeA_diff_cases (g i r : Nat) (hg : 1 ≤ g) :
    (i % g + r % g < g ∧
      divisorSnakeA g (i + r) - divisorSnakeA g i = 2 * g * (r / g) + r % g) ∨
    (g ≤ i % g + r % g ∧ 1 ≤ r % g ∧
      divisorSnakeA g (i + r) - divisorSnakeA g i = 2 * g * (r / g) + g + r % g) := by
  let t := r / g; let u := r % g; let r2 := i / g; let v := i % g
  have hu_lt : u < g := Nat.mod_lt r (by omega)
  have hv_lt : v < g := Nat.mod_lt i (by omega)
  have hr_eq : r = g * t + u := (Nat.div_add_mod r g).symm
  have hi_eq : i = g * r2 + v := (Nat.div_add_mod i g).symm
  unfold divisorSnakeA
  by_cases hvu : v + u < g
  · left; refine ⟨hvu, ?_⟩
    have hdiv : (i + r) / g = r2 + t := by
      have e : i + r = g * (r2 + t) + (v + u) := by rw [hi_eq, hr_eq, Nat.mul_add]; omega
      rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hvu, Nat.add_zero]
    have hmod : (i + r) % g = v + u := by
      have e : i + r = g * (r2 + t) + (v + u) := by rw [hi_eq, hr_eq, Nat.mul_add]; omega
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hvu]
    rw [hdiv, hmod]
    have hm1 : 2 * g * (r2 + t) = 2 * g * r2 + 2 * g * t := Nat.mul_add (2 * g) r2 t
    rw [hm1]; dsimp [t, u, r2, v]; omega
  · right; refine ⟨by omega, by omega, ?_⟩
    have hdiv : (i + r) / g = r2 + t + 1 := by
      have e : i + r = g * (r2 + t + 1) + (v + u - g) := by
        rw [hi_eq, hr_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (i + r) % g = v + u - g := by
      have e : i + r = g * (r2 + t + 1) + (v + u - g) := by
        rw [hi_eq, hr_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    have hm1 : 2 * g * (r2 + t + 1) = 2 * g * r2 + 2 * g * t + 2 * g := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [hm1]; dsimp [t, u, r2, v]; omega

/-! ## Section 2: Complete Odd-`n` `I(π) = 0` Classification, Exact Counts, & All-`n` Upper-Quarter Theorem -/

/-- Exact odd-`n` divisor-snake on `{1, ..., 2m + 1}` parametrized by `g ∣ m`:
    lifts `divisorSnake m g` across `{1..m} ∪ {m+2..2m+1}` and inserts `m + 1`
    at the unique crossing index `2 * c` where `c = ((m / g + 1) / 2) * g`. -/
def oddDivisorSnake (m g i : Nat) : Nat :=
  let q := m / g
  let c := ((q + 1) / 2) * g
  let lift := fun x => if x ≤ m then x else x + 1
  if i < 2 * c then lift (divisorSnake m g i)
  else if i = 2 * c then m + 1
  else lift (divisorSnake m g (i - 1))

theorem oddDivisorSnake_pi7_eq : ∀ i, i < 7 → oddDivisorSnake 3 1 i = pi7Witness i := by
  decide

private theorem divisorSnakeA_le_m_iff (g q k : Nat) (hg : 1 ≤ g) (_hq : 1 ≤ q) (_hk : k < g * q) :
    divisorSnakeA g k ≤ g * q ↔ k < ((q + 1) / 2) * g := by
  have hmod : k % g < g := Nat.mod_lt k (by omega)
  have hdm : k = g * (k / g) + k % g := (Nat.div_add_mod k g).symm
  unfold divisorSnakeA
  constructor
  · intro hle
    apply Classical.byContradiction; intro hge
    have hdiv_ge : (q + 1) / 2 ≤ k / g := by
      apply Classical.byContradiction; intro hlt
      have h1 : g * (k / g + 1) ≤ g * ((q + 1) / 2) := Nat.mul_le_mul_left g (by omega)
      have : g * (k / g + 1) = g * (k / g) + g := by rw [Nat.mul_add, Nat.mul_one]
      have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
      omega
    have h2div : q ≤ 2 * (k / g) := by omega
    have hmul : g * q ≤ g * (2 * (k / g)) := Nat.mul_le_mul_left g h2div
    have : 2 * g * (k / g) = g * (2 * (k / g)) := by grind
    omega
  · intro hlt
    have hdiv_lt : k / g < (q + 1) / 2 := by
      apply Classical.byContradiction; intro hge
      have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ k / g by omega)
      have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
      omega
    have h2div : 2 * (k / g) + 1 ≤ q := by omega
    have hmul : g * (2 * (k / g) + 1) ≤ g * q := Nat.mul_le_mul_left g h2div
    have : 2 * g * (k / g) + g = g * (2 * (k / g) + 1) := by grind
    omega

private theorem div_mul_add_eq (g q r : Nat) (hr : r < g) : (g * q + r) / g = q := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mod_mul_add_eq (g q r : Nat) (hr : r < g) : (g * q + r) % g = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem divisorSnakeA_mul_add (g q r : Nat) (hr : r < g) :
    divisorSnakeA g (g * q + r) = 2 * g * q + r + 1 := by
  unfold divisorSnakeA
  rw [div_mul_add_eq g q r hr, mod_mul_add_eq g q r hr]

/-- Every `oddDivisorSnake m g` (`1 ≤ g`, `g ∣ m`) is a valid permutation of `{1, ..., 2m + 1}`. -/
theorem oddDivisorSnake_isPerm (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    IsPerm (2 * m + 1) (oddDivisorSnake m g) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  have hc_le : ((q + 1) / 2) * g ≤ g * q := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hdp := divisorSnake_isPerm (g * q) g hg ⟨q, rfl⟩
  have hlift_bd : ∀ x, 1 ≤ x → x ≤ 2 * (g * q) →
      1 ≤ (if x ≤ g * q then x else x + 1) ∧
      (if x ≤ g * q then x else x + 1) ≤ 2 * (g * q) + 1 ∧
      (if x ≤ g * q then x else x + 1) ≠ g * q + 1 := by
    intro x hx1 hx2; split <;> omega
  have hlift_inj : ∀ x y,
      (if x ≤ g * q then x else x + 1) = (if y ≤ g * q then y else y + 1) → x = y := by
    intro x y h; split at h <;> split at h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold oddDivisorSnake; rw [hdiv_gq]
    by_cases h1 : i < 2 * (((q + 1) / 2) * g)
    · simp only [h1, ↓reduceIte]
      have hb := hdp.1 i (by omega)
      have := hlift_bd _ hb.1 hb.2; exact ⟨this.1, this.2.1⟩
    · by_cases h2 : i = 2 * (((q + 1) / 2) * g)
      · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
        have hb := hdp.1 (i - 1) (by omega)
        have := hlift_bd _ hb.1 hb.2; exact ⟨this.1, this.2.1⟩
  · intro i j hi hj heq
    unfold oddDivisorSnake at heq; rw [hdiv_gq] at heq
    by_cases hi1 : i < 2 * (((q + 1) / 2) * g) <;> by_cases hj1 : j < 2 * (((q + 1) / 2) * g)
    · simp only [hi1, hj1, ↓reduceIte] at heq
      exact hdp.2.1 i j (by omega) (by omega) (hlift_inj _ _ heq)
    · by_cases hj2 : j = 2 * (((q + 1) / 2) * g)
      · simp only [hi1, hj1, ↓reduceIte] at heq; simp only [hj2, ↓reduceIte] at heq
        have hb := hdp.1 i (by omega)
        exact absurd heq (hlift_bd _ hb.1 hb.2).2.2
      · simp only [hi1, hj1, hj2, ↓reduceIte] at heq
        have := hdp.2.1 i (j - 1) (by omega) (by omega) (hlift_inj _ _ heq); omega
    · by_cases hi2 : i = 2 * (((q + 1) / 2) * g)
      · simp only [hi1, hj1, ↓reduceIte] at heq; simp only [hi2, ↓reduceIte] at heq
        have hb := hdp.1 j (by omega)
        exact absurd heq.symm (hlift_bd _ hb.1 hb.2).2.2
      · simp only [hi1, hi2, hj1, ↓reduceIte] at heq
        have := hdp.2.1 (i - 1) j (by omega) (by omega) (hlift_inj _ _ heq); omega
    · by_cases hi2 : i = 2 * (((q + 1) / 2) * g) <;> by_cases hj2 : j = 2 * (((q + 1) / 2) * g)
      · omega
      · simp only [hi1, hj1, ↓reduceIte] at heq; simp only [hi2, hj2, ↓reduceIte] at heq
        have hb := hdp.1 (j - 1) (by omega)
        exact absurd heq.symm (hlift_bd _ hb.1 hb.2).2.2
      · simp only [hi1, hj1, ↓reduceIte] at heq; simp only [hi2, hj2, ↓reduceIte] at heq
        have hb := hdp.1 (i - 1) (by omega)
        exact absurd heq (hlift_bd _ hb.1 hb.2).2.2
      · simp only [hi1, hi2, hj1, hj2, ↓reduceIte] at heq
        have := hdp.2.1 (i - 1) (j - 1) (by omega) (by omega) (hlift_inj _ _ heq); omega
  · intro y hy1 hy2
    by_cases hym : y = g * q + 1
    · refine ⟨2 * (((q + 1) / 2) * g), by omega, ?_⟩
      unfold oddDivisorSnake; rw [hdiv_gq]; simp [hym]
    · let y0 := if y ≤ g * q then y else y - 1
      have hy0_bd : 1 ≤ y0 ∧ y0 ≤ 2 * (g * q) := by dsimp [y0]; split <;> omega
      have hlift_y0 : (if y0 ≤ g * q then y0 else y0 + 1) = y := by
        dsimp [y0]
        by_cases h : y ≤ g * q
        · simp [h]
        · simp only [h, ↓reduceIte]; split <;> omega
      obtain ⟨idx, hidx, hpi⟩ := hdp.2.2 y0 hy0_bd.1 hy0_bd.2
      by_cases hlt : idx < 2 * (((q + 1) / 2) * g)
      · refine ⟨idx, by omega, ?_⟩
        unfold oddDivisorSnake; rw [hdiv_gq]; simp only [hlt, ↓reduceIte, hpi]; exact hlift_y0
      · refine ⟨idx + 1, by omega, ?_⟩
        unfold oddDivisorSnake; rw [hdiv_gq]
        simp only [show ¬ idx + 1 < 2 * (((q + 1) / 2) * g) by omega,
          show ¬ idx + 1 = 2 * (((q + 1) / 2) * g) by omega, ↓reduceIte,
          Nat.add_sub_cancel, hpi]
        exact hlift_y0

private theorem oddDivisorSnake_left_even (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk : k < ((q + 1) / 2) * g) :
    oddDivisorSnake (g * q) g (2 * k) = divisorSnakeA g k := by
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  have hc_le : ((q + 1) / 2) * g ≤ g * q := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hle := (divisorSnakeA_le_m_iff g q k hg hq (by omega)).mpr hk
  unfold oddDivisorSnake divisorSnake
  rw [hdiv_gq]
  simp only [show 2 * k < 2 * (((q + 1) / 2) * g) by omega, ↓reduceIte,
    Nat.mul_mod_right, Nat.mul_div_right k (by decide : 0 < 2), hle]

private theorem oddDivisorSnake_left_odd (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk : k < ((q + 1) / 2) * g) :
    oddDivisorSnake (g * q) g (2 * k + 1) = 2 * (g * q) + 2 - divisorSnakeA g k := by
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  have hc_le : ((q + 1) / 2) * g ≤ g * q := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hle := (divisorSnakeA_le_m_iff g q k hg hq (by omega)).mpr hk
  have hbd := divisorSnakeA_bounds (g * q) g k hg ⟨q, rfl⟩ (by omega)
  unfold oddDivisorSnake divisorSnake
  rw [hdiv_gq]
  have hm1 : (2 * k + 1) % 2 = 1 := by omega
  have hd1 : (2 * k + 1) / 2 = k := by omega
  simp only [show 2 * k + 1 < 2 * (((q + 1) / 2) * g) by omega, ↓reduceIte,
    hm1, hd1, show (1 : Nat) = 0 ↔ False by decide,
    show ¬ (2 * (g * q) + 1 - divisorSnakeA g k ≤ g * q) by omega]
  omega

private theorem oddDivisorSnake_mid (g q : Nat) (hg : 1 ≤ g) :
    oddDivisorSnake (g * q) g (2 * (((q + 1) / 2) * g)) = g * q + 1 := by
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  unfold oddDivisorSnake; rw [hdiv_gq]; simp

private theorem oddDivisorSnake_right_odd (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk1 : ((q + 1) / 2) * g ≤ k) (hk2 : k < g * q) :
    oddDivisorSnake (g * q) g (2 * k + 1) = divisorSnakeA g k + 1 := by
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  have hgt : ¬ (divisorSnakeA g k ≤ g * q) := by
    intro hle; have := (divisorSnakeA_le_m_iff g q k hg hq hk2).mp hle; omega
  unfold oddDivisorSnake divisorSnake
  rw [hdiv_gq]
  simp only [show ¬ (2 * k + 1 < 2 * (((q + 1) / 2) * g)) by omega,
    show ¬ (2 * k + 1 = 2 * (((q + 1) / 2) * g)) by omega, ↓reduceIte,
    Nat.add_sub_cancel, Nat.mul_mod_right, Nat.mul_div_right k (by decide : 0 < 2), hgt]

private theorem oddDivisorSnake_right_even (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk1 : ((q + 1) / 2) * g ≤ k) (hk2 : k < g * q) :
    oddDivisorSnake (g * q) g (2 * k + 2) = 2 * (g * q) + 1 - divisorSnakeA g k := by
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  have hgt : ¬ (divisorSnakeA g k ≤ g * q) := by
    intro hle; have := (divisorSnakeA_le_m_iff g q k hg hq hk2).mp hle; omega
  have hbd := divisorSnakeA_bounds (g * q) g k hg ⟨q, rfl⟩ hk2
  unfold oddDivisorSnake divisorSnake
  rw [hdiv_gq]
  have e1 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  have hm1 : (2 * k + 1) % 2 = 1 := by omega
  have hd1 : (2 * k + 1) / 2 = k := by omega
  simp only [show ¬ (2 * k + 2 < 2 * (((q + 1) / 2) * g)) by omega,
    show ¬ (2 * k + 2 = 2 * (((q + 1) / 2) * g)) by omega, ↓reduceIte,
    e1, hm1, hd1, show (1 : Nat) = 0 ↔ False by decide,
    show 2 * (g * q) + 1 - divisorSnakeA g k ≤ g * q by omega]

private theorem oddDivisorSnake_prefix_L0 (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk : k ≤ ((q + 1) / 2) * g) :
    rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k) = 2 * k * (g * q + 1) := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    have hc_le : ((q + 1) / 2) * g ≤ g * q := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    have hstep : rangeSum (oddDivisorSnake (g * q) g) 0 (2 * (k + 1)) =
        rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k) +
        oddDivisorSnake (g * q) g (2 * k) +
        oddDivisorSnake (g * q) g (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, rangeSum, rangeSum]
      simp only [Nat.zero_add]
    rw [hstep, ih (by omega),
        oddDivisorSnake_left_even g q k hg hq (by omega),
        oddDivisorSnake_left_odd g q k hg hq (by omega)]
    have hbd := divisorSnakeA_bounds (g * q) g k hg ⟨q, rfl⟩ (by omega)
    have : 2 * (k + 1) * (g * q + 1) = 2 * k * (g * q + 1) + (2 * (g * q) + 2) := by grind
    omega

private theorem oddDivisorSnake_prefix_L1 (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk : k < ((q + 1) / 2) * g) :
    rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k + 1) =
      2 * k * (g * q + 1) + divisorSnakeA g k := by
  simp only [rangeSum, Nat.zero_add,
    oddDivisorSnake_prefix_L0 g q k hg hq (by omega),
    oddDivisorSnake_left_even g q k hg hq hk]

private theorem oddDivisorSnake_prefix_R1 (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk1 : ((q + 1) / 2) * g ≤ k) (hk2 : k ≤ g * q) :
    rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k + 1) = (2 * k + 1) * (g * q + 1) := by
  let c := ((q + 1) / 2) * g
  have hgen : ∀ d, c + d ≤ g * q →
      rangeSum (oddDivisorSnake (g * q) g) 0 (2 * (c + d) + 1) =
        (2 * (c + d) + 1) * (g * q + 1) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero, rangeSum, Nat.zero_add,
        oddDivisorSnake_prefix_L0 g q c hg hq (Nat.le_refl c)]
      dsimp [c]
      rw [oddDivisorSnake_mid g q hg]
      have : (2 * (((q + 1) / 2) * g) + 1) * (g * q + 1) =
          2 * (((q + 1) / 2) * g) * (g * q + 1) + (g * q + 1) := by grind
      omega
    | succ d ih =>
      intro hd
      have hstep : rangeSum (oddDivisorSnake (g * q) g) 0 (2 * (c + (d + 1)) + 1) =
          rangeSum (oddDivisorSnake (g * q) g) 0 (2 * (c + d) + 1) +
          oddDivisorSnake (g * q) g (2 * (c + d) + 1) +
          oddDivisorSnake (g * q) g (2 * (c + d) + 2) := by
        rw [show 2 * (c + (d + 1)) + 1 = (2 * (c + d) + 2) + 1 by omega, rangeSum, rangeSum]
        simp only [Nat.zero_add]
      rw [hstep, ih (by omega),
          oddDivisorSnake_right_odd g q (c + d) hg hq (by omega) (by omega),
          oddDivisorSnake_right_even g q (c + d) hg hq (by omega) (by omega)]
      have hbd := divisorSnakeA_bounds (g * q) g (c + d) hg ⟨q, rfl⟩ (by omega)
      have : (2 * (c + (d + 1)) + 1) * (g * q + 1) =
          (2 * (c + d) + 1) * (g * q + 1) + (2 * (g * q) + 2) := by grind
      omega
  have := hgen (k - c) (by omega)
  rwa [show c + (k - c) = k by omega] at this

private theorem oddDivisorSnake_prefix_R0 (g q k : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hk1 : ((q + 1) / 2) * g ≤ k) (hk2 : k < g * q) :
    rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k + 2) =
      (2 * k + 2) * (g * q + 1) + (divisorSnakeA g k - g * q) := by
  have hgt : g * q < divisorSnakeA g k := by
    apply Classical.byContradiction; intro hle
    have := (divisorSnakeA_le_m_iff g q k hg hq hk2).mp (by omega); omega
  have hstep : rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k + 2) =
      rangeSum (oddDivisorSnake (g * q) g) 0 (2 * k + 1) +
      oddDivisorSnake (g * q) g (2 * k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, rangeSum, Nat.zero_add]
  rw [hstep,
      oddDivisorSnake_prefix_R1 g q k hg hq hk1 (by omega),
      oddDivisorSnake_right_odd g q k hg hq hk1 hk2]
  have : (2 * k + 2) * (g * q + 1) = (2 * k + 1) * (g * q + 1) + (g * q + 1) := by grind
  omega

private theorem divisorSnakeA_right_even_q (g q j : Nat) (hg : 1 ≤ g) (heven : q % 2 = 0) :
    divisorSnakeA g (((q + 1) / 2) * g + j) - g * q = divisorSnakeA g j := by
  have hq : q = 2 * ((q + 1) / 2) := by omega
  unfold divisorSnakeA
  have e : ((q + 1) / 2) * g + j = g * ((q + 1) / 2) + j := by rw [Nat.mul_comm]
  rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
  have hmul : 2 * g * ((q + 1) / 2 + j / g) = g * q + 2 * g * (j / g) := by
    rw [hq]; grind
  omega

private theorem divisorSnakeA_right_odd_q (g q j : Nat) (hg : 1 ≤ g) (hodd : q % 2 = 1) :
    divisorSnakeA g (((q + 1) / 2) * g + j) - g * q = divisorSnakeA g j + g := by
  have hq : q + 1 = 2 * ((q + 1) / 2) := by omega
  unfold divisorSnakeA
  have e : ((q + 1) / 2) * g + j = g * ((q + 1) / 2) + j := by rw [Nat.mul_comm]
  rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
  have hmul : 2 * g * ((q + 1) / 2 + j / g) = g * q + g + 2 * g * (j / g) := by
    have h1 : 2 * g * ((q + 1) / 2) = g * (q + 1) := by
      calc 2 * g * ((q + 1) / 2) = g * (2 * ((q + 1) / 2)) := by grind
        _ = g * (q + 1) := by rw [← hq]
    have h2 : g * (q + 1) = g * q + g := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add]; omega
  omega

private theorem divisorSnakeA_mod2g (g k : Nat) (hg : 1 ≤ g) :
    (divisorSnakeA g k - 1) % (2 * g) = k % g ∧ (divisorSnakeA g k - 1) % (2 * g) < g := by
  have hmk : k % g < g := Nat.mod_lt k (by omega)
  unfold divisorSnakeA
  have h1 : 2 * g * (k / g) + k % g + 1 - 1 = 2 * g * (k / g) + k % g := by omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hmk⟩

private theorem divisorSnakeA_add_g_mod2g (g j : Nat) (hg : 1 ≤ g) :
    (divisorSnakeA g j + g - 1) % (2 * g) = g + j % g ∧ g ≤ (divisorSnakeA g j + g - 1) % (2 * g) := by
  have hmj : j % g < g := Nat.mod_lt j (by omega)
  unfold divisorSnakeA
  have h1 : 2 * g * (j / g) + j % g + 1 + g - 1 = 2 * g * (j / g) + (g + j % g) := by omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

private theorem divisorSnakeA_reflect_even_q_mod (g q k : Nat) (hg : 1 ≤ g) (_hq : 1 ≤ q)
    (heven : q % 2 = 0) (hk : k < ((q + 1) / 2) * g) :
    g ≤ (g * q + 1 - divisorSnakeA g k - 1) % (2 * g) := by
  have hkd : k / g < (q + 1) / 2 := by
    apply Classical.byContradiction; intro hge
    have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ k / g by omega)
    have hdm := Nat.div_add_mod k g
    have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
    omega
  have hkm : k % g < g := Nat.mod_lt k (by omega)
  have hq2 : q = 2 * ((q + 1) / 2) := by omega
  have hmul : g * q = 2 * g * ((q + 1) / 2 - 1 - k / g) + 2 * g * (k / g) + 2 * g := by
    have e : ((q + 1) / 2 - 1 - k / g) + k / g + 1 = (q + 1) / 2 := by omega
    calc g * q = g * (2 * ((q + 1) / 2)) := congrArg (g * ·) hq2
      _ = 2 * g * ((q + 1) / 2) := by grind
      _ = 2 * g * (((q + 1) / 2 - 1 - k / g) + k / g + 1) := by rw [e]
      _ = 2 * g * ((q + 1) / 2 - 1 - k / g) + 2 * g * (k / g) + 2 * g := by grind
  unfold divisorSnakeA
  have hsub : g * q + 1 - (2 * g * (k / g) + k % g + 1) - 1 =
      2 * g * ((q + 1) / 2 - 1 - k / g) + (2 * g - 1 - k % g) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem divisorSnakeA_reflect_odd_q (g q k : Nat) (hg : 1 ≤ g) (_hq : 1 ≤ q)
    (hodd : q % 2 = 1) (hk : k < ((q + 1) / 2) * g) :
    g * q + 1 - divisorSnakeA g k = divisorSnakeA g (((q + 1) / 2) * g - 1 - k) := by
  have hq2 : q + 1 = 2 * ((q + 1) / 2) := by omega
  have hkd : k / g < (q + 1) / 2 := by
    apply Classical.byContradiction; intro hge
    have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ k / g by omega)
    have hdm := Nat.div_add_mod k g
    have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
    omega
  have hkm : k % g < g := Nat.mod_lt k (by omega)
  have hdm := Nat.div_add_mod k g
  have hsub_idx : ((q + 1) / 2) * g - 1 - k = g * ((q + 1) / 2 - 1 - k / g) + (g - 1 - k % g) := by
    have : ((q + 1) / 2) * g = g * ((q + 1) / 2 - 1 - k / g) + g * (k / g) + g := by
      have e : ((q + 1) / 2 - 1 - k / g) + k / g + 1 = (q + 1) / 2 := by omega
      calc ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
        _ = g * (((q + 1) / 2 - 1 - k / g) + k / g + 1) := by rw [e]
        _ = g * ((q + 1) / 2 - 1 - k / g) + g * (k / g) + g := by grind
    omega
  rw [hsub_idx, divisorSnakeA_mul_add g ((q + 1) / 2 - 1 - k / g) (g - 1 - k % g) (by omega)]
  unfold divisorSnakeA
  have hmul : g * q + g = 2 * g * ((q + 1) / 2 - 1 - k / g) + 2 * g * (k / g) + 2 * g := by
    have e : ((q + 1) / 2 - 1 - k / g) + k / g + 1 = (q + 1) / 2 := by omega
    calc g * q + g = g * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = g * (2 * ((q + 1) / 2)) := congrArg (g * ·) hq2
      _ = 2 * g * ((q + 1) / 2) := by grind
      _ = 2 * g * (((q + 1) / 2 - 1 - k / g) + k / g + 1) := by rw [e]
      _ = 2 * g * ((q + 1) / 2 - 1 - k / g) + 2 * g * (k / g) + 2 * g := by grind
  omega

private theorem divisorSnakeB_reflect_odd_q (g q j : Nat) (hg : 1 ≤ g) (_hq : 1 ≤ q)
    (hodd : q % 2 = 1) (hj : j < (q / 2) * g) :
    g * q + 1 - (divisorSnakeA g j + g) = divisorSnakeA g ((q / 2) * g - 1 - j) + g := by
  have hq2 : q = 2 * (q / 2) + 1 := by omega
  have hjd : j / g < q / 2 := by
    apply Classical.byContradiction; intro hge
    have h1 := Nat.mul_le_mul_left g (show q / 2 ≤ j / g by omega)
    have hdm := Nat.div_add_mod j g
    have : (q / 2) * g = g * (q / 2) := Nat.mul_comm _ _
    omega
  have hjm : j % g < g := Nat.mod_lt j (by omega)
  have hdm := Nat.div_add_mod j g
  have hsub_idx : (q / 2) * g - 1 - j = g * (q / 2 - 1 - j / g) + (g - 1 - j % g) := by
    have : (q / 2) * g = g * (q / 2 - 1 - j / g) + g * (j / g) + g := by
      have e : (q / 2 - 1 - j / g) + j / g + 1 = q / 2 := by omega
      calc (q / 2) * g = g * (q / 2) := Nat.mul_comm _ _
        _ = g * ((q / 2 - 1 - j / g) + j / g + 1) := by rw [e]
        _ = g * (q / 2 - 1 - j / g) + g * (j / g) + g := by grind
    omega
  rw [hsub_idx, divisorSnakeA_mul_add g (q / 2 - 1 - j / g) (g - 1 - j % g) (by omega)]
  unfold divisorSnakeA
  have hmul : g * q = 2 * g * (q / 2 - 1 - j / g) + 2 * g * (j / g) + 2 * g + g := by
    have e : (q / 2 - 1 - j / g) + j / g + 1 = q / 2 := by omega
    calc g * q = g * (2 * (q / 2) + 1) := congrArg (g * ·) hq2
      _ = 2 * g * (q / 2) + g := by grind
      _ = 2 * g * ((q / 2 - 1 - j / g) + j / g + 1) + g := by rw [e]
      _ = 2 * g * (q / 2 - 1 - j / g) + 2 * g * (j / g) + 2 * g + g := by grind
  omega

private theorem oddDivisorSnake_diff_in_E3_E4 (g q i r : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hr1 : 1 ≤ r) (hir : i + r < ((q + 1) / 2) * g) :
    let m := g * q
    let c := ((q + 1) / 2) * g
    let c' := m - c
    let rem := divisorSnakeA g (i + r) - divisorSnakeA g i
    (∃ j, j < c' ∧ j + 1 ≤ r ∧ r ≤ c + j + 1 ∧ rem = divisorSnakeA g (c + j) - m) ∨
    (∃ k, k < c ∧ c - k ≤ r ∧ r ≤ m - k ∧ rem = m + 1 - divisorSnakeA g k) := by
  dsimp only
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  have hrm : r % g < g := Nat.mod_lt r (by omega)
  have hrdm : r = g * (r / g) + r % g := (Nat.div_add_mod r g).symm
  have hc_le : c ≤ m := by
    dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hdiff := divisorSnakeA_diff_cases g i r hg
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hc_eq : c' = c := by
      have : m = 2 * c := by
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        dsimp [m, c]; rw [hq2]; grind
      dsimp [c']; omega
    rcases hdiff with ⟨_, hval⟩ | ⟨hge, hrm1, hval⟩
    · by_cases hr0 : r % g = 0
      · right
        refine ⟨c - r, by dsimp [c]; omega, by dsimp [c]; omega, by dsimp [m, c]; omega, ?_⟩
        rw [hval, hr0, Nat.add_zero]
        have h1 : r = g * (r / g) := by omega
        have hle : r / g ≤ (q + 1) / 2 := by
          apply Classical.byContradiction; intro hgt
          have := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ r / g by omega)
          have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        have ecr : c - r = g * ((q + 1) / 2 - r / g) + 0 := by
          have hmul : g * ((q + 1) / 2 - r / g) + g * (r / g) = g * ((q + 1) / 2) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          have : c = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        rw [show c - r = g * ((q + 1) / 2 - r / g) + 0 from ecr,
            divisorSnakeA_mul_add g ((q + 1) / 2 - r / g) 0 (by omega)]
        have hmul : 2 * g * ((q + 1) / 2 - r / g) + 2 * g * (r / g) = m := by
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          calc 2 * g * ((q + 1) / 2 - r / g) + 2 * g * (r / g)
              = 2 * g * (((q + 1) / 2 - r / g) + r / g) := (Nat.mul_add (2 * g) _ _).symm
            _ = 2 * g * ((q + 1) / 2) := by rw [Nat.sub_add_cancel hle]
            _ = g * (2 * ((q + 1) / 2)) := by grind
            _ = m := by dsimp [m]; exact (congrArg (g * ·) hq2).symm
        dsimp [m] at hmul; omega
      · left
        refine ⟨r - 1, by dsimp [c', m, c] at hc_eq ⊢; omega, by omega, by omega, ?_⟩
        rw [hval, divisorSnakeA_right_even_q g q (r - 1) hg hq0]
        have er : r - 1 = g * (r / g) + (r % g - 1) := by omega
        rw [er, divisorSnakeA_mul_add g (r / g) (r % g - 1) (by omega)]
        omega
    · right
      refine ⟨c - r, by dsimp [c]; omega, by dsimp [c]; omega, by dsimp [m, c]; omega, ?_⟩
      rw [hval]
      have hdiv_lt : r / g < (q + 1) / 2 := by
        apply Classical.byContradiction; intro hge'
        have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ r / g by omega)
        have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
        omega
      have ecr : c - r = g * ((q + 1) / 2 - 1 - r / g) + (g - r % g) := by
        have hmul : c = g * ((q + 1) / 2 - 1 - r / g) + g * (r / g) + g := by
          have e : ((q + 1) / 2 - 1 - r / g) + r / g + 1 = (q + 1) / 2 := by omega
          calc c = g * ((q + 1) / 2) := Nat.mul_comm _ _
            _ = g * (((q + 1) / 2 - 1 - r / g) + r / g + 1) := by rw [e]
            _ = g * ((q + 1) / 2 - 1 - r / g) + g * (r / g) + g := by grind
        omega
      rw [ecr, divisorSnakeA_mul_add g ((q + 1) / 2 - 1 - r / g) (g - r % g) (by omega)]
      have hmul : m = 2 * g * ((q + 1) / 2 - 1 - r / g) + 2 * g * (r / g) + 2 * g := by
        have e : ((q + 1) / 2 - 1 - r / g) + r / g + 1 = (q + 1) / 2 := by omega
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        calc m = g * (2 * ((q + 1) / 2)) := by dsimp [m]; exact congrArg (g * ·) hq2
          _ = 2 * g * ((q + 1) / 2) := by grind
          _ = 2 * g * (((q + 1) / 2 - 1 - r / g) + r / g + 1) := by rw [e]
          _ = 2 * g * ((q + 1) / 2 - 1 - r / g) + 2 * g * (r / g) + 2 * g := by grind
      dsimp [m] at hmul; omega
  · have hc'_eq : c' = (q / 2) * g := by
      have e : (q + 1) / 2 + q / 2 = q := by omega
      have : c + (q / 2) * g = m := by
        dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
      dsimp [c']; omega
    have hc_c' : c = c' + g := by
      have e : (q + 1) / 2 = q / 2 + 1 := by omega
      dsimp [c]; rw [e, Nat.add_mul, Nat.one_mul, hc'_eq]
    rcases hdiff with ⟨_, hval⟩ | ⟨hge, hrm1, hval⟩
    · by_cases hr0 : r % g = 0
      · left
        have hrg_pos : 1 ≤ r / g := by
          by_cases hz : r / g = 0
          · rw [hz, Nat.mul_zero] at hrdm; omega
          · have := Nat.zero_le (r / g); omega
        have hrg_le : r / g ≤ q / 2 := by
          apply Classical.byContradiction; intro hgt
          have h1 := Nat.mul_le_mul_left g (show q / 2 + 1 ≤ r / g by omega)
          have : ((q + 1) / 2) * g = g * (q / 2 + 1) := by
            have e : (q + 1) / 2 = q / 2 + 1 := by omega
            rw [e, Nat.mul_comm]
          omega
        have hr_le_c' : r ≤ c' := by
          rw [hc'_eq, Nat.mul_comm]; have := Nat.mul_le_mul_left g hrg_le; omega
        refine ⟨r - 1, by dsimp [c', m, c] at hr_le_c' ⊢; omega, by omega, by omega, ?_⟩
        rw [hval, hr0, Nat.add_zero, divisorSnakeA_right_odd_q g q (r - 1) hg hq1]
        have er : r - 1 = g * (r / g - 1) + (g - 1) := by
          have : g * (r / g) = g * (r / g - 1) + g := by
            have e : (r / g - 1) + 1 = r / g := by omega
            calc g * (r / g) = g * ((r / g - 1) + 1) := by rw [e]
              _ = g * (r / g - 1) + g := by rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [er, divisorSnakeA_mul_add g (r / g - 1) (g - 1) (by omega)]
        have : 2 * g * (r / g) = 2 * g * (r / g - 1) + 2 * g := by
          have e : (r / g - 1) + 1 = r / g := by omega
          calc 2 * g * (r / g) = 2 * g * ((r / g - 1) + 1) := by rw [e]
            _ = 2 * g * (r / g - 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · right
        refine ⟨c - r, by dsimp [c]; omega, by dsimp [c]; omega, by dsimp [m, c]; omega, ?_⟩
        rw [hval, divisorSnakeA_reflect_odd_q g q (c - r) hg hq hq1 (by dsimp [c]; omega)]
        have e : ((q + 1) / 2) * g - 1 - (c - r) = r - 1 := by dsimp [c]; omega
        rw [e]
        have er : r - 1 = g * (r / g) + (r % g - 1) := by omega
        rw [er, divisorSnakeA_mul_add g (r / g) (r % g - 1) (by omega)]
        omega
    · left
      have hrg_lt : r / g < q / 2 := by
        have hidm := Nat.div_add_mod i g
        have hle_ir : g * (i / g + r / g + 1) ≤ i + r := by
          have : g * (i / g + r / g + 1) = g * (i / g) + g * (r / g) + g := by grind
          omega
        have hlt_t : i / g + r / g + 1 < (q + 1) / 2 := by
          apply Classical.byContradiction; intro hge'
          have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ i / g + r / g + 1 by omega)
          have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        have hi0 : 0 ≤ i / g := Nat.zero_le _
        have hq_step : (q + 1) / 2 = q / 2 + 1 := by omega
        omega
      have hr_le_c' : r ≤ c' := by
        have h1 : g * (r / g + 1) ≤ g * (q / 2) := Nat.mul_le_mul_left g (by omega)
        have : g * (r / g + 1) = g * (r / g) + g := by rw [Nat.mul_add, Nat.mul_one]
        have : c' = g * (q / 2) := by rw [hc'_eq, Nat.mul_comm]
        omega
      refine ⟨r - 1, by dsimp [c', m, c] at hr_le_c' ⊢; omega, by omega, by omega, ?_⟩
      rw [hval, divisorSnakeA_right_odd_q g q (r - 1) hg hq1]
      have er : r - 1 = g * (r / g) + (r % g - 1) := by omega
      rw [er, divisorSnakeA_mul_add g (r / g) (r % g - 1) (by omega)]
      omega

private theorem oddDivisorSnake_l1r0_lt_in_L1L0_R1R0 (g q i j : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hi : i < ((q + 1) / 2) * g) (hj : j < g * q - ((q + 1) / 2) * g)
    (hlt : divisorSnakeA g (((q + 1) / 2) * g + j) - g * q < divisorSnakeA g i) :
    let m := g * q
    let c := ((q + 1) / 2) * g
    let c' := m - c
    let r := c + j - i
    let rem := m + 1 - (divisorSnakeA g i - (divisorSnakeA g (c + j) - m))
    r < c ∧
    ((rem = m + 1 - divisorSnakeA g (c - 1 - r)) ∨ (r < c' ∧ rem = divisorSnakeA g (c + r) - m)) := by
  dsimp only
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  have hc_le : c ≤ m := by
    dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hc_eq : c' = c := by
      have : m = 2 * c := by
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        dsimp [m, c]; rw [hq2]; grind
      dsimp [c']; omega
    rw [divisorSnakeA_right_even_q g q j hg hq0] at hlt ⊢
    have hji : j < i := by
      apply Classical.byContradiction; intro hge
      by_cases he : i = j
      · subst he; omega
      · have := divisorSnakeA_strict_mono g i j hg (by omega); omega
    let d := i - j
    have hr_eq : c + j - i = c - d := by dsimp [d]; omega
    have hjd : j + d = i := by dsimp [d]; omega
    refine ⟨by omega, ?_⟩
    have hd_cases := divisorSnakeA_diff_cases g j d hg
    rw [hjd] at hd_cases
    have hdm_d := Nat.div_add_mod d g
    have hmod_d : d % g < g := Nat.mod_lt d (by omega)
    have hle_ai : divisorSnakeA g i ≤ m := (divisorSnakeA_le_m_iff g q i hg hq (by dsimp [m, c] at hc_le ⊢; omega)).mpr hi
    rcases hd_cases with ⟨_, hval⟩ | ⟨_, hd1, hval⟩
    · by_cases hd0 : d % g = 0
      · right; refine ⟨by dsimp [c', m, c] at hc_eq ⊢; omega, ?_⟩
        rw [show ((q + 1) / 2) * g + j - i = c - d from hr_eq,
            divisorSnakeA_right_even_q g q (c - d) hg hq0, hval, hd0, Nat.add_zero]
        have hle_dg : d / g ≤ (q + 1) / 2 := by
          apply Classical.byContradiction; intro hgt
          have := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ d / g by omega)
          have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        have ecd : c - d = g * ((q + 1) / 2 - d / g) + 0 := by
          have hmul : g * ((q + 1) / 2 - d / g) + g * (d / g) = g * ((q + 1) / 2) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle_dg]
          have : c = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        rw [ecd, divisorSnakeA_mul_add g ((q + 1) / 2 - d / g) 0 (by omega)]
        have hmul : 2 * g * ((q + 1) / 2 - d / g) + 2 * g * (d / g) = m := by
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          calc 2 * g * ((q + 1) / 2 - d / g) + 2 * g * (d / g)
              = 2 * g * (((q + 1) / 2 - d / g) + d / g) := (Nat.mul_add _ _ _).symm
            _ = 2 * g * ((q + 1) / 2) := by rw [Nat.sub_add_cancel hle_dg]
            _ = g * (2 * ((q + 1) / 2)) := by grind
            _ = m := by dsimp [m]; exact (congrArg (g * ·) hq2).symm
        dsimp [m] at hmul hle_ai; omega
      · left
        have ek : ((q + 1) / 2) * g - 1 - (((q + 1) / 2) * g + j - i) = d - 1 := by dsimp [d]; omega
        rw [ek, hval]
        have ed : d - 1 = g * (d / g) + (d % g - 1) := by omega
        rw [ed, divisorSnakeA_mul_add g (d / g) (d % g - 1) (by omega)]
        omega
    · right; refine ⟨by dsimp [c', m, c] at hc_eq ⊢; omega, ?_⟩
      rw [show ((q + 1) / 2) * g + j - i = c - d from hr_eq,
          divisorSnakeA_right_even_q g q (c - d) hg hq0, hval]
      have hdiv_lt : d / g < (q + 1) / 2 := by
        apply Classical.byContradiction; intro hge
        have := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ d / g by omega)
        have : ((q + 1) / 2) * g = g * ((q + 1) / 2) := Nat.mul_comm _ _
        omega
      have ecd : c - d = g * ((q + 1) / 2 - 1 - d / g) + (g - d % g) := by
        have hmul : c = g * ((q + 1) / 2 - 1 - d / g) + g * (d / g) + g := by
          have e : ((q + 1) / 2 - 1 - d / g) + d / g + 1 = (q + 1) / 2 := by omega
          calc c = g * ((q + 1) / 2) := Nat.mul_comm _ _
            _ = g * (((q + 1) / 2 - 1 - d / g) + d / g + 1) := by rw [e]
            _ = g * ((q + 1) / 2 - 1 - d / g) + g * (d / g) + g := by grind
        omega
      rw [ecd, divisorSnakeA_mul_add g ((q + 1) / 2 - 1 - d / g) (g - d % g) (by omega)]
      have hmul : m = 2 * g * ((q + 1) / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g := by
        have e : ((q + 1) / 2 - 1 - d / g) + d / g + 1 = (q + 1) / 2 := by omega
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        calc m = g * (2 * ((q + 1) / 2)) := by dsimp [m]; exact congrArg (g * ·) hq2
          _ = 2 * g * ((q + 1) / 2) := by grind
          _ = 2 * g * (((q + 1) / 2 - 1 - d / g) + d / g + 1) := by rw [e]
          _ = 2 * g * ((q + 1) / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g := by grind
      dsimp [m] at hmul hle_ai; omega
  · have hc'_eq : c' = (q / 2) * g := by
      have e : (q + 1) / 2 + q / 2 = q := by omega
      have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
      dsimp [c']; omega
    have hc_c' : c = c' + g := by
      have e : (q + 1) / 2 = q / 2 + 1 := by omega
      dsimp [c]; rw [e, Nat.add_mul, Nat.one_mul, hc'_eq]
    rw [divisorSnakeA_right_odd_q g q j hg hq1] at hlt ⊢
    have hig_gt : j / g < i / g := by
      apply Classical.byContradiction; intro hle
      have h1 : 2 * g * (i / g) ≤ 2 * g * (j / g) := Nat.mul_le_mul_left (2 * g) (by omega)
      have him : i % g < g := Nat.mod_lt i (by omega)
      unfold divisorSnakeA at hlt; omega
    have hji : j < i := by
      have h1 := Nat.mul_le_mul_left g (show j / g + 1 ≤ i / g by omega)
      have : g * (j / g + 1) = g * (j / g) + g := by rw [Nat.mul_add, Nat.mul_one]
      have hdmj := Nat.div_add_mod j g
      have hdmi := Nat.div_add_mod i g
      have hmj : j % g < g := Nat.mod_lt j (by omega)
      omega
    refine ⟨by omega, ?_⟩
    by_cases hlt_jg : i < j + g
    · left
      have hig_eq : i / g = j / g + 1 := by
        apply Classical.byContradiction; intro hne
        have h1 := Nat.mul_le_mul_left g (show j / g + 2 ≤ i / g by omega)
        have : g * (j / g + 2) = g * (j / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_comm g 2]
        have hdmj := Nat.div_add_mod j g
        have hdmi := Nat.div_add_mod i g
        have hmj : j % g < g := Nat.mod_lt j (by omega)
        omega
      have hdmj := Nat.div_add_mod j g
      have hdmi := Nat.div_add_mod i g
      rw [hig_eq] at hdmi
      have : g * (j / g + 1) = g * (j / g) + g := by rw [Nat.mul_add, Nat.mul_one]
      have hmod_lt : i % g < j % g := by omega
      have h2g : 2 * g * (j / g + 1) = 2 * g * (j / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
      have ek : ((q + 1) / 2) * g - 1 - (((q + 1) / 2) * g + j - i) = i - j - 1 := by omega
      have eij : i - j = g + i % g - j % g := by omega
      have hlt_g : i - j - 1 < g := by omega
      rw [ek]
      have ha_sub : divisorSnakeA g (i - j - 1) = i - j := by
        unfold divisorSnakeA; rw [Nat.div_eq_of_lt hlt_g, Nat.mod_eq_of_lt hlt_g]; omega
      rw [ha_sub]; unfold divisorSnakeA; rw [hig_eq]; omega
    · let d := i - (j + g)
      have hijd : (j + g) + d = i := by dsimp [d]; omega
      have ha_jg : divisorSnakeA g (j + g) = divisorSnakeA g j + 2 * g := by
        unfold divisorSnakeA
        have e : j + g = g * 1 + j := by omega
        rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
        have : 2 * g * (1 + j / g) = 2 * g * (j / g) + 2 * g := by grind
        omega
      by_cases hd0 : d = 0
      · left
        have hij_eq : i = j + g := by dsimp [d] at hd0; omega
        have ek : ((q + 1) / 2) * g - 1 - (((q + 1) / 2) * g + j - i) = g - 1 := by omega
        rw [ek, hij_eq, ha_jg]
        have hag : divisorSnakeA g (g - 1) = g := by
          unfold divisorSnakeA; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hag]; omega
      · have hd_cases := divisorSnakeA_diff_cases g (j + g) d hg
        rw [hijd, ha_jg] at hd_cases
        have hdm_d := Nat.div_add_mod d g
        have hmod_d : d % g < g := Nat.mod_lt d (by omega)
        rcases hd_cases with ⟨_, hval⟩ | ⟨_, hd1, hval⟩
        · by_cases hdm0 : d % g = 0
          · left
            have ek : ((q + 1) / 2) * g - 1 - (((q + 1) / 2) * g + j - i) = d + g - 1 := by dsimp [d]; omega
            rw [ek]
            have ed : d + g - 1 = g * (d / g) + (g - 1) := by omega
            rw [ed, divisorSnakeA_mul_add g (d / g) (g - 1) (by omega)]
            have hle_ai : divisorSnakeA g j + 2 * g ≤ divisorSnakeA g i := by
              rw [← ha_jg]; exact Nat.le_of_lt (divisorSnakeA_strict_mono g (j + g) i hg (by dsimp [d] at hd0; omega))
            omega
          · right
            have hr_eq : ((q + 1) / 2) * g + j - i = c' - d := by dsimp [c, c', m, d] at hc_c' ⊢; omega
            refine ⟨by dsimp [c', m, c, d] at hc_c' ⊢; omega, ?_⟩
            rw [hr_eq, divisorSnakeA_right_odd_q g q (c' - d) hg hq1]
            have hdiv_lt : d / g < q / 2 := by
              apply Classical.byContradiction; intro hge
              have := Nat.mul_le_mul_left g (show q / 2 ≤ d / g by omega)
              have : c' = g * (q / 2) := by rw [hc'_eq, Nat.mul_comm]
              dsimp [c, c', m, d] at hc_c' hi ⊢; omega
            have ecd : c' - d = g * (q / 2 - 1 - d / g) + (g - d % g) := by
              have hmul : c' = g * (q / 2 - 1 - d / g) + g * (d / g) + g := by
                have e : (q / 2 - 1 - d / g) + d / g + 1 = q / 2 := by omega
                calc c' = g * (q / 2) := by rw [hc'_eq, Nat.mul_comm]
                  _ = g * ((q / 2 - 1 - d / g) + d / g + 1) := by rw [e]
                  _ = g * (q / 2 - 1 - d / g) + g * (d / g) + g := by grind
              omega
            rw [ecd, divisorSnakeA_mul_add g (q / 2 - 1 - d / g) (g - d % g) (by omega)]
            have hmul : m = 2 * g * (q / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g + g := by
              have e : (q / 2 - 1 - d / g) + d / g + 1 = q / 2 := by omega
              have hq2 : q = 2 * (q / 2) + 1 := by omega
              calc m = g * (2 * (q / 2) + 1) := by dsimp [m]; exact congrArg (g * ·) hq2
                _ = 2 * g * (q / 2) + g := by grind
                _ = 2 * g * ((q / 2 - 1 - d / g) + d / g + 1) + g := by rw [e]
                _ = 2 * g * (q / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g + g := by grind
            have hle_ai : divisorSnakeA g j + 2 * g ≤ divisorSnakeA g i := by
              rw [← ha_jg]; exact Nat.le_of_lt (divisorSnakeA_strict_mono g (j + g) i hg (by dsimp [d] at hd0; omega))
            dsimp [m] at hmul; omega
        · left
          have ek : ((q + 1) / 2) * g - 1 - (((q + 1) / 2) * g + j - i) = d + g - 1 := by dsimp [d]; omega
          rw [ek]
          have ed : d + g - 1 = g * (d / g + 1) + (d % g - 1) := by
            have : g * (d / g + 1) = g * (d / g) + g := by rw [Nat.mul_add, Nat.mul_one]
            omega
          rw [ed, divisorSnakeA_mul_add g (d / g + 1) (d % g - 1) (by omega)]
          have : 2 * g * (d / g + 1) = 2 * g * (d / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          have hle_ai : divisorSnakeA g j + 2 * g ≤ divisorSnakeA g i := by
            rw [← ha_jg]; exact Nat.le_of_lt (divisorSnakeA_strict_mono g (j + g) i hg (by dsimp [d] at hd0; omega))
          omega

/-- Helper: every even-length run `(u, d)` (`d % 2 = 1`, `r = d / 2 + 1`) of `oddDivisorSnake (g * q) g`
    has `segSum = 2 * r * (g * q + 1) + rem` with `rem ≤ g * q` and `(r, rem)` in `(E0) ∪ (E3) ∪ (E4)`. -/
private theorem oddDivisorSnake_even_run_form (g q u d : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hu : u < 2 * (g * q) + 1) (hd : d < 2 * (g * q) + 1 - u) (hdm : d % 2 = 1) :
    let m := g * q
    let c := ((q + 1) / 2) * g
    let c' := m - c
    let r := d / 2 + 1
    let s := segSum (oddDivisorSnake m g) u (u + d)
    ∃ rem, rem ≤ m ∧ s = 2 * r * (m + 1) + rem ∧
      ((rem = 0 ∧ 1 ≤ r ∧ r ≤ c) ∨
       (∃ j, j < c' ∧ j + 1 ≤ r ∧ r ≤ c + j + 1 ∧ rem = divisorSnakeA g (c + j) - m) ∨
       (∃ k, k < c ∧ c - k ≤ r ∧ r ≤ m - k ∧ rem = m + 1 - divisorSnakeA g k)) := by
  dsimp only
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  let r := d / 2 + 1
  have hc_le : c ≤ m := by dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hc'_le_c : c' ≤ c := by
    have h1 : q ≤ 2 * ((q + 1) / 2) := by omega
    have h2 : g * q ≤ g * (2 * ((q + 1) / 2)) := Nat.mul_le_mul_left g h1
    have : 2 * c = g * (2 * ((q + 1) / 2)) := by dsimp [c]; grind
    dsimp [c', m]; omega
  have hseg := E34OE.seg_eq (oddDivisorSnake m g) u d
  have huv_eq : u + (d + 1) = u + 2 * r := by dsimp [r]; omega
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · let k1 := u / 2
    have hu_eq : u = 2 * k1 := by omega
    by_cases hk1_le : k1 ≤ c
    · -- `u` is `L0`
      have hp1 := oddDivisorSnake_prefix_L0 g q k1 hg hq hk1_le
      by_cases hv_le : k1 + r ≤ c
      · -- `(L0, L0)`
        have hp2 := oddDivisorSnake_prefix_L0 g q (k1 + r) hg hq hv_le
        have hv_eq : u + (d + 1) = 2 * (k1 + r) := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : 2 * (k1 + r) * (g * q + 1) = 2 * k1 * (g * q + 1) + 2 * r * (g * q + 1) := by grind
        refine ⟨0, by omega, ?_, Or.inl ⟨rfl, by omega, by dsimp [r, c] at hv_le ⊢; omega⟩⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
      · -- `(L0, R0)`
        let j := k1 + r - 1 - c
        have hj_lt : j < c' := by dsimp [j, c', m]; omega
        have hp2 := oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by omega)
        have hv_eq : u + (d + 1) = 2 * (c + j) + 2 := by dsimp [j]; omega
        have e2 : 2 * (c + j) + 2 = 2 * (k1 + r) := by dsimp [j]; omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : (2 * (c + j) + 2) * (g * q + 1) = 2 * k1 * (g * q + 1) + 2 * r * (g * q + 1) := by
          rw [e2]; grind
        have hbd := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by omega)
        refine ⟨divisorSnakeA g (c + j) - m, by omega, ?_, Or.inr (Or.inl ⟨j, hj_lt, by dsimp [j, r]; omega, by dsimp [j, r]; omega, rfl⟩)⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
    · -- `u` is `R0`, so `v` is `R0`: `(R0, R0)`
      let j1 := k1 - 1 - c
      have hj1_lt : j1 < c' := by dsimp [j1, c', m]; omega
      have hj2_lt : j1 + r < c' := by dsimp [j1, c', m]; omega
      have hu_eq2 : u = 2 * (c + j1) + 2 := by dsimp [j1]; omega
      have hv_eq2 : u + (d + 1) = 2 * (c + (j1 + r)) + 2 := by dsimp [j1]; omega
      have hp1 := oddDivisorSnake_prefix_R0 g q (c + j1) hg hq (by omega) (by omega)
      have hp2 := oddDivisorSnake_prefix_R0 g q (c + (j1 + r)) hg hq (by omega) (by omega)
      rw [hv_eq2, hu_eq2] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
      have hm : (2 * (c + (j1 + r)) + 2) * (g * q + 1) =
          (2 * (c + j1) + 2) * (g * q + 1) + 2 * r * (g * q + 1) := by grind
      have hdiff_eq : (divisorSnakeA g (c + (j1 + r)) - g * q) - (divisorSnakeA g (c + j1) - g * q) =
          divisorSnakeA g (j1 + r) - divisorSnakeA g j1 := by
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · rw [divisorSnakeA_right_even_q g q (j1 + r) hg hq0, divisorSnakeA_right_even_q g q j1 hg hq0]
        · rw [divisorSnakeA_right_odd_q g q (j1 + r) hg hq1, divisorSnakeA_right_odd_q g q j1 hg hq1]; omega
      have hmono := divisorSnakeA_strict_mono g (c + j1) (c + (j1 + r)) hg (by dsimp [r]; omega)
      have hgt1 : g * q < divisorSnakeA g (c + j1) := by
        apply Classical.byContradiction; intro hle
        have := (divisorSnakeA_le_m_iff g q (c + j1) hg hq (by omega)).mp (by omega); omega
      have hbd2 := divisorSnakeA_bounds m g (c + (j1 + r)) hg ⟨q, rfl⟩ (by omega)
      have hseg_eq : segSum (oddDivisorSnake m g) u (u + d) =
          2 * r * (m + 1) + (divisorSnakeA g (j1 + r) - divisorSnakeA g j1) := by
        rw [hu_eq2]; dsimp [m] at hseg hm hdiff_eq hmono hgt1 hbd2 ⊢; omega
      have habs := oddDivisorSnake_diff_in_E3_E4 g q j1 r hg hq (by dsimp [r]; omega) (by omega)
      refine ⟨divisorSnakeA g (j1 + r) - divisorSnakeA g j1, by omega, hseg_eq, ?_⟩
      rcases habs with h3 | h4
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
  · let k1 := u / 2
    have hu_eq : u = 2 * k1 + 1 := by omega
    by_cases hk1_lt : k1 < c
    · -- `u` is `L1`
      have hp1 := oddDivisorSnake_prefix_L1 g q k1 hg hq hk1_lt
      by_cases hv_lt : k1 + r < c
      · -- `(L1, L1)`
        have hp2 := oddDivisorSnake_prefix_L1 g q (k1 + r) hg hq hv_lt
        have hv_eq : u + (d + 1) = 2 * (k1 + r) + 1 := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : 2 * (k1 + r) * (g * q + 1) = 2 * k1 * (g * q + 1) + 2 * r * (g * q + 1) := by grind
        have hmono := divisorSnakeA_strict_mono g k1 (k1 + r) hg (by dsimp [r]; omega)
        have hle2 := (divisorSnakeA_le_m_iff g q (k1 + r) hg hq (by omega)).mpr hv_lt
        have habs := oddDivisorSnake_diff_in_E3_E4 g q k1 r hg hq (by dsimp [r]; omega) hv_lt
        refine ⟨divisorSnakeA g (k1 + r) - divisorSnakeA g k1, by omega, ?_, ?_⟩
        · rw [hu_eq]; dsimp [m, r] at hseg hm hmono ⊢; omega
        · rcases habs with h3 | h4
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
      · -- `(L1, R1)`
        have hp2 := oddDivisorSnake_prefix_R1 g q (k1 + r) hg hq (by omega) (by omega)
        have hv_eq : u + (d + 1) = 2 * (k1 + r) + 1 := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : (2 * (k1 + r) + 1) * (g * q + 1) =
            2 * k1 * (g * q + 1) + 2 * r * (g * q + 1) + (g * q + 1) := by grind
        have hle1 := (divisorSnakeA_le_m_iff g q k1 hg hq (by omega)).mpr hk1_lt
        have hbd1 := divisorSnakeA_bounds m g k1 hg ⟨q, rfl⟩ (by omega)
        refine ⟨m + 1 - divisorSnakeA g k1, by omega, ?_, Or.inr (Or.inr ⟨k1, hk1_lt, by omega, by omega, rfl⟩)⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
    · -- `u` is `R1`, so `v` is `R1`: `(R1, R1)`
      have hp1 := oddDivisorSnake_prefix_R1 g q k1 hg hq (by omega) (by omega)
      have hp2 := oddDivisorSnake_prefix_R1 g q (k1 + r) hg hq (by omega) (by omega)
      have hv_eq : u + (d + 1) = 2 * (k1 + r) + 1 := by omega
      rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
      have hm : (2 * (k1 + r) + 1) * (g * q + 1) =
          (2 * k1 + 1) * (g * q + 1) + 2 * r * (g * q + 1) := by grind
      refine ⟨0, by omega, ?_, Or.inl ⟨rfl, by omega, by omega⟩⟩
      rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega

/-- Helper: every odd-length run `(u, d)` (`d % 2 = 0`, `r = d / 2`) of `oddDivisorSnake (g * q) g`
    falls into one of three quotient buckets modulo `m + 1`:
    1. Odd quotient `2 * r + 1` (exact length `d + 1`), remainder in `(L0,R1) ∪ (L1,L0) ∪ (R1,R0)`.
    2. Even quotient `2 * r` (`= d`), remainder in `(O1) ∪ (O2)`.
    3. Even quotient `2 * (r + 1)` (`= d + 2`), remainder in `(O3)`. -/
private theorem oddDivisorSnake_odd_run_form (g q u d : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hu : u < 2 * (g * q) + 1) (hd : d < 2 * (g * q) + 1 - u) (hdm : d % 2 = 0) :
    let m := g * q
    let c := ((q + 1) / 2) * g
    let c' := m - c
    let r := d / 2
    let s := segSum (oddDivisorSnake m g) u (u + d)
    (∃ rem, rem ≤ m ∧ s = (2 * r + 1) * (m + 1) + rem ∧
      ((rem = 0 ∧ r ≤ m) ∨
       (∃ k, k + r < c ∧ rem = m + 1 - divisorSnakeA g k) ∨
       (∃ j, r ≤ j ∧ j < c' ∧ rem = divisorSnakeA g (c + j) - m))) ∨
    (∃ rem, 1 ≤ rem ∧ rem ≤ m ∧ s = 2 * r * (m + 1) + rem ∧
      ((∃ k, r ≤ k ∧ k < c ∧ rem = divisorSnakeA g k) ∨
       (∃ j, j + r < c' ∧ rem = m + 1 - (divisorSnakeA g (c + j) - m)))) ∨
    (∃ rem, rem ≤ m ∧ s = 2 * (r + 1) * (m + 1) + rem ∧
      ∃ i j, i < c ∧ j < c' ∧ c + j = i + r ∧
        divisorSnakeA g i ≤ divisorSnakeA g (c + j) - m ∧
        rem = (divisorSnakeA g (c + j) - m) - divisorSnakeA g i) := by
  dsimp only
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  let r := d / 2
  have hc_le : c ≤ m := by dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hseg := E34OE.seg_eq (oddDivisorSnake m g) u d
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · let k1 := u / 2
    have hu_eq : u = 2 * k1 := by omega
    by_cases hk1_le : k1 ≤ c
    · -- `u` is `L0`
      have hp1 := oddDivisorSnake_prefix_L0 g q k1 hg hq hk1_le
      by_cases hv_lt : k1 + r < c
      · -- `(L0, L1)` → bucket 2 (`O1`)
        have hp2 := oddDivisorSnake_prefix_L1 g q (k1 + r) hg hq hv_lt
        have hv_eq : u + (d + 1) = 2 * (k1 + r) + 1 := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : 2 * (k1 + r) * (g * q + 1) = 2 * k1 * (g * q + 1) + 2 * r * (g * q + 1) := by grind
        have hbd := divisorSnakeA_bounds m g (k1 + r) hg ⟨q, rfl⟩ (by omega)
        have hle := (divisorSnakeA_le_m_iff g q (k1 + r) hg hq (by omega)).mpr hv_lt
        right; left
        refine ⟨divisorSnakeA g (k1 + r), hbd.1, hle, ?_, Or.inl ⟨k1 + r, by omega, hv_lt, rfl⟩⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
      · -- `(L0, R1)` → bucket 1 (`rem = 0`)
        have hp2 := oddDivisorSnake_prefix_R1 g q (k1 + r) hg hq (by omega) (by omega)
        have hv_eq : u + (d + 1) = 2 * (k1 + r) + 1 := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : (2 * (k1 + r) + 1) * (g * q + 1) =
            2 * k1 * (g * q + 1) + (2 * r + 1) * (g * q + 1) := by grind
        left
        refine ⟨0, by omega, ?_, Or.inl ⟨rfl, by omega⟩⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
    · -- `u` is `R0`, `v` is `R1`: `(R0, R1)` → bucket 2 (`O2`)
      let j := k1 - 1 - c
      have hu_eq2 : u = 2 * (c + j) + 2 := by dsimp [j]; omega
      have hv_eq2 : u + (d + 1) = 2 * (c + j + r + 1) + 1 := by dsimp [j]; omega
      have hp1 := oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by omega)
      have hp2 := oddDivisorSnake_prefix_R1 g q (c + j + r + 1) hg hq (by omega) (by omega)
      rw [hv_eq2, hu_eq2] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
      have hm : (2 * (c + j + r + 1) + 1) * (g * q + 1) =
          (2 * (c + j) + 2) * (g * q + 1) + 2 * r * (g * q + 1) + (g * q + 1) := by grind
      have hgt : g * q < divisorSnakeA g (c + j) := by
        apply Classical.byContradiction; intro hle
        have := (divisorSnakeA_le_m_iff g q (c + j) hg hq (by omega)).mp (by omega); omega
      have hbd := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by omega)
      right; left
      refine ⟨m + 1 - (divisorSnakeA g (c + j) - m), by omega, by omega, ?_,
        Or.inr ⟨j, by dsimp [j, c', m, r]; omega, rfl⟩⟩
      rw [hu_eq2]; dsimp [m, r] at hseg hm ⊢; omega
  · let k1 := u / 2
    have hu_eq : u = 2 * k1 + 1 := by omega
    by_cases hk1_lt : k1 < c
    · -- `u` is `L1`
      have hp1 := oddDivisorSnake_prefix_L1 g q k1 hg hq hk1_lt
      by_cases hv_le : k1 + r + 1 ≤ c
      · -- `(L1, L0)` → bucket 1
        have hp2 := oddDivisorSnake_prefix_L0 g q (k1 + r + 1) hg hq hv_le
        have hv_eq : u + (d + 1) = 2 * (k1 + r + 1) := by omega
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hm : 2 * (k1 + r + 1) * (g * q + 1) =
            2 * k1 * (g * q + 1) + (2 * r + 1) * (g * q + 1) + (g * q + 1) := by grind
        have hbd := divisorSnakeA_bounds m g k1 hg ⟨q, rfl⟩ (by omega)
        have hle := (divisorSnakeA_le_m_iff g q k1 hg hq (by omega)).mpr hk1_lt
        left
        refine ⟨m + 1 - divisorSnakeA g k1, by omega, ?_, Or.inr (Or.inl ⟨k1, by omega, rfl⟩)⟩
        rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
      · -- `(L1, R0)` → split on `b j < a k1` vs `a k1 ≤ b j`
        let j := k1 + r - c
        have hj_lt : j < c' := by dsimp [j, c', m]; omega
        have hv_eq : u + (d + 1) = 2 * (c + j) + 2 := by dsimp [j]; omega
        have hp2 := oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by omega)
        rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
        have hbd_i := divisorSnakeA_bounds m g k1 hg ⟨q, rfl⟩ (by omega)
        have hle_i := (divisorSnakeA_le_m_iff g q k1 hg hq (by omega)).mpr hk1_lt
        have hbd_j := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by omega)
        have hgt_j : m < divisorSnakeA g (c + j) := by
          apply Classical.byContradiction; intro hle
          have := (divisorSnakeA_le_m_iff g q (c + j) hg hq (by omega)).mp (by omega); omega
        by_cases hlt : divisorSnakeA g (c + j) - m < divisorSnakeA g k1
        · -- Absorbed into bucket 1 via `oddDivisorSnake_l1r0_lt_in_L1L0_R1R0`!
          have habs := oddDivisorSnake_l1r0_lt_in_L1L0_R1R0 g q k1 j hg hq hk1_lt hj_lt hlt
          dsimp only at habs
          have hr_eq : ((q + 1) / 2) * g + j - k1 = r := by dsimp [j, c]; omega
          have hm : (2 * (c + j) + 2) * (g * q + 1) =
              2 * k1 * (g * q + 1) + (2 * r + 1) * (g * q + 1) + (g * q + 1) := by
            have : c + j = k1 + r := by dsimp [j]; omega
            rw [this]; grind
          left
          refine ⟨m + 1 - (divisorSnakeA g k1 - (divisorSnakeA g (c + j) - m)), by omega, ?_, ?_⟩
          · rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
          · rw [hr_eq] at habs
            rcases habs.2 with hL | ⟨hrc', hR⟩
            · exact Or.inr (Or.inl ⟨c - 1 - r, by dsimp [c, r] at habs ⊢; omega, hL⟩)
            · exact Or.inr (Or.inr ⟨r, Nat.le_refl r, hrc', hR⟩)
        · -- Bucket 3 (`O3`)
          have hm : (2 * (c + j) + 2) * (g * q + 1) =
              2 * k1 * (g * q + 1) + 2 * (r + 1) * (g * q + 1) := by
            have : c + j = k1 + r := by dsimp [j]; omega
            rw [this]; grind
          right; right
          refine ⟨(divisorSnakeA g (c + j) - m) - divisorSnakeA g k1, by omega, ?_,
            k1, j, hk1_lt, hj_lt, by dsimp [j]; omega, by dsimp [m, c] at hlt ⊢; omega, rfl⟩
          rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega
    · -- `u` is `R1`, `v` is `R0`: `(R1, R0)` → bucket 1
      let j := k1 + r - c
      have hj_lt : j < c' := by dsimp [j, c', m]; omega
      have hv_eq : u + (d + 1) = 2 * (c + j) + 2 := by dsimp [j]; omega
      have hp1 := oddDivisorSnake_prefix_R1 g q k1 hg hq (by omega) (by omega)
      have hp2 := oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by omega)
      rw [hv_eq, hu_eq] at hseg; dsimp [m] at hseg; rw [hp1, hp2] at hseg
      have hm : (2 * (c + j) + 2) * (g * q + 1) =
          (2 * k1 + 1) * (g * q + 1) + (2 * r + 1) * (g * q + 1) := by
        have : c + j = k1 + r := by dsimp [j]; omega
        rw [this]; grind
      have hbd_j := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by omega)
      left
      refine ⟨divisorSnakeA g (c + j) - m, by omega, ?_, Or.inr (Or.inr ⟨j, by dsimp [j]; omega, hj_lt, rfl⟩)⟩
      rw [hu_eq]; dsimp [m, r] at hseg hm ⊢; omega

private def InOddSnakeE (g q r rem : Nat) : Prop :=
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  (rem = 0 ∧ 1 ≤ r ∧ r ≤ c) ∨
  (∃ j, j < c' ∧ j + 1 ≤ r ∧ r ≤ c + j + 1 ∧ rem = divisorSnakeA g (c + j) - m) ∨
  (∃ k, k < c ∧ c - k ≤ r ∧ r ≤ m - k ∧ rem = m + 1 - divisorSnakeA g k)

private def InOddSnakeOPlus (g q r rem : Nat) : Prop :=
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  (∃ k, r ≤ k ∧ k < c ∧ rem = divisorSnakeA g k) ∨
  (∃ j, j + r < c' ∧ rem = m + 1 - (divisorSnakeA g (c + j) - m))

private def InOddSnakeOMinus (g q r rem : Nat) : Prop :=
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  ∃ i j, i < c ∧ j < c' ∧ c + j + 1 = i + r ∧
    divisorSnakeA g i ≤ divisorSnakeA g (c + j) - m ∧
    rem = (divisorSnakeA g (c + j) - m) - divisorSnakeA g i

private theorem oddDivisorSnake_disj_E_OPlus (g q r rem : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hE : InOddSnakeE g q r rem) (hO : InOddSnakeOPlus g q r rem) : False := by
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  have hc_le : c ≤ m := by dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hrem_pos : 1 ≤ rem := by
    rcases hO with ⟨k, _, hkc, rfl⟩ | ⟨j, hjr, rfl⟩
    · exact (divisorSnakeA_bounds m g k hg ⟨q, rfl⟩ (by omega)).1
    · have hbd := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by omega)
      dsimp [c, m] at hbd; omega
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hc_eq : c' = c := by
      have : m = 2 * c := by
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        dsimp [m, c]; rw [hq2]; grind
      dsimp [c']; omega
    rcases hE with ⟨rfl, _, _⟩ | ⟨j, hj, hjr1, _, rfl⟩ | ⟨k, hk, hkr1, _, rfl⟩
    · omega
    · rw [divisorSnakeA_right_even_q g q j hg hq0] at hO
      rcases hO with ⟨k, hkr, hkc, heq⟩ | ⟨l, hlr, heq⟩
      · have := divisorSnakeA_strict_mono g j k hg (by omega); omega
      · rw [divisorSnakeA_right_even_q g q l hg hq0] at heq
        have hm1 := (divisorSnakeA_mod2g g j hg).2
        have hm2 := divisorSnakeA_reflect_even_q_mod g q l hg hq hq0 (by omega)
        rw [heq] at hm1; omega
    · rcases hO with ⟨l, hlr, hlc, heq⟩ | ⟨j, hjr, heq⟩
      · have hm1 := divisorSnakeA_reflect_even_q_mod g q k hg hq hq0 hk
        have hm2 := (divisorSnakeA_mod2g g l hg).2
        rw [heq] at hm1; omega
      · rw [divisorSnakeA_right_even_q g q j hg hq0] at heq
        have hle1 := (divisorSnakeA_le_m_iff g q k hg hq (by omega)).mpr hk
        have hle2 := (divisorSnakeA_le_m_iff g q j hg hq (by omega)).mpr (by omega)
        have hlt := divisorSnakeA_strict_mono g j k hg (by omega)
        omega
  · have hc'_eq : c' = (q / 2) * g := by
      have e : (q + 1) / 2 + q / 2 = q := by omega
      have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
      dsimp [c']; omega
    rcases hE with ⟨rfl, _, _⟩ | ⟨j, hj, hjr1, _, rfl⟩ | ⟨k, hk, hkr1, _, rfl⟩
    · omega
    · rw [divisorSnakeA_right_odd_q g q j hg hq1] at hO
      rcases hO with ⟨k, hkr, hkc, heq⟩ | ⟨l, hlr, heq⟩
      · have hm1 := (divisorSnakeA_add_g_mod2g g j hg).2
        have hm2 := (divisorSnakeA_mod2g g k hg).2
        rw [heq] at hm1; omega
      · rw [divisorSnakeA_right_odd_q g q l hg hq1,
            divisorSnakeB_reflect_odd_q g q l hg hq hq1 (by rw [← hc'_eq]; omega)] at heq
        have hlt := divisorSnakeA_strict_mono g j ((q / 2) * g - 1 - l) hg (by rw [← hc'_eq]; omega)
        omega
    · rw [divisorSnakeA_reflect_odd_q g q k hg hq hq1 hk] at hO
      rcases hO with ⟨l, hlr, hlc, heq⟩ | ⟨j, hjr, heq⟩
      · have hlt := divisorSnakeA_strict_mono g (c - 1 - k) l hg (by dsimp [c]; omega)
        dsimp [c] at hlt; omega
      · rw [divisorSnakeA_right_odd_q g q j hg hq1,
            divisorSnakeB_reflect_odd_q g q j hg hq hq1 (by rw [← hc'_eq]; omega)] at heq
        have hm1 := (divisorSnakeA_mod2g g (((q + 1) / 2) * g - 1 - k) hg).2
        have hm2 := (divisorSnakeA_add_g_mod2g g ((q / 2) * g - 1 - j) hg).2
        rw [heq] at hm1; omega

private theorem oddDivisorSnake_disj_E_OMinus (g q r rem : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hE : InOddSnakeE g q r rem) (hM : InOddSnakeOMinus g q r rem) : False := by
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  have hc_le : c ≤ m := by dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  obtain ⟨i, j, hi, hj, hcr, hle_ab, hrem⟩ := hM
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hc_eq : c' = c := by
      have : m = 2 * c := by
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        dsimp [m, c]; rw [hq2]; grind
      dsimp [c']; omega
    rw [divisorSnakeA_right_even_q g q j hg hq0] at hle_ab hrem
    have hij : i ≤ j := by
      apply Classical.byContradiction; intro hgt
      have := divisorSnakeA_strict_mono g j i hg (by omega); omega
    by_cases heij : i = j
    · subst heij
      have hrem0 : rem = 0 := by omega
      rcases hE with ⟨_, _, hrc⟩ | ⟨l, hl, _, _, heq⟩ | ⟨k, hk, _, _, heq⟩
      · omega
      · rw [divisorSnakeA_right_even_q g q l hg hq0] at heq
        have := (divisorSnakeA_bounds m g l hg ⟨q, rfl⟩ (by omega)).1; omega
      · have := (divisorSnakeA_le_m_iff g q k hg hq (by omega)).mpr hk; omega
    · let d := j - i
      have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hijd : i + d = j := by dsimp [d]; omega
      have hdiff := divisorSnakeA_diff_cases g i d hg
      rw [hijd] at hdiff
      -- `2*g*(d/g) + g + d%g < 2*c + 1 - a k` for all `k + d < c`
      have hcomp_gt : ∀ k, k + d < c → 2 * g * (d / g) + g + d % g < m + 1 - divisorSnakeA g k := by
        intro k hkd
        have hdm := Nat.div_add_mod d g
        have hmd : d % g < g := Nat.mod_lt d (by omega)
        have hdt : d / g < (q + 1) / 2 := by
          apply Classical.byContradiction; intro hge
          have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ d / g by omega)
          have : c = g * ((q + 1) / 2) := Nat.mul_comm _ _
          omega
        have hmax : k ≤ g * ((q + 1) / 2 - 1 - d / g) + (g - 1 - d % g) := by
          have : g * ((q + 1) / 2 - 1 - d / g) + g * (d / g) + g = c := by
            have e : ((q + 1) / 2 - 1 - d / g) + d / g + 1 = (q + 1) / 2 := by omega
            calc g * ((q + 1) / 2 - 1 - d / g) + g * (d / g) + g
                = g * (((q + 1) / 2 - 1 - d / g) + d / g + 1) := by grind
              _ = g * ((q + 1) / 2) := by rw [e]
              _ = c := Nat.mul_comm _ _
          omega
        have ha_le : divisorSnakeA g k ≤ divisorSnakeA g (g * ((q + 1) / 2 - 1 - d / g) + (g - 1 - d % g)) := by
          by_cases he : k = g * ((q + 1) / 2 - 1 - d / g) + (g - 1 - d % g)
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (divisorSnakeA_strict_mono g k _ hg (by omega))
        have ha_val : divisorSnakeA g (g * ((q + 1) / 2 - 1 - d / g) + (g - 1 - d % g)) =
            2 * g * ((q + 1) / 2 - 1 - d / g) + (g - 1 - d % g) + 1 :=
          divisorSnakeA_mul_add g ((q + 1) / 2 - 1 - d / g) (g - 1 - d % g) (by omega)
        have hmul2 : 2 * g * ((q + 1) / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g = m := by
          have e : ((q + 1) / 2 - 1 - d / g) + d / g + 1 = (q + 1) / 2 := by omega
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          calc 2 * g * ((q + 1) / 2 - 1 - d / g) + 2 * g * (d / g) + 2 * g
              = 2 * g * (((q + 1) / 2 - 1 - d / g) + d / g + 1) := by grind
            _ = 2 * g * ((q + 1) / 2) := by rw [e]
            _ = g * (2 * ((q + 1) / 2)) := by grind
            _ = m := by dsimp [m]; exact (congrArg (g * ·) hq2).symm
        omega
      rcases hE with ⟨_, _, hrc⟩ | ⟨l, hl, _, hrc2, heq⟩ | ⟨k, hk, _, hrmk, heq⟩
      · omega
      · rw [divisorSnakeA_right_even_q g q l hg hq0] at heq
        have hdl : d ≤ l := by dsimp [d]; omega
        rcases hdiff with ⟨_, hval⟩ | ⟨_, hd_mod1, hval⟩
        · have ha_ge : divisorSnakeA g d ≤ divisorSnakeA g l := by
            by_cases he : d = l
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (divisorSnakeA_strict_mono g d l hg (by omega))
          have had : divisorSnakeA g d = 2 * g * (d / g) + d % g + 1 := rfl
          omega
        · have hmL := (divisorSnakeA_mod2g g l hg).2
          have hdm_lt : d % g < g := Nat.mod_lt d (by omega)
          have hmR : (2 * g * (d / g) + g + d % g - 1) % (2 * g) = g + d % g - 1 := by
            have e : 2 * g * (d / g) + g + d % g - 1 = 2 * g * (d / g) + (g + d % g - 1) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hrem, hval] at heq
          rw [← heq] at hmL; omega
      · have hkd : k + d < c := by dsimp [d, c'] at *; omega
        have hgt := hcomp_gt k hkd
        rcases hdiff with ⟨_, hval⟩ | ⟨_, _, hval⟩ <;> omega
  · have hc'_eq : c' = (q / 2) * g := by
      have e : (q + 1) / 2 + q / 2 = q := by omega
      have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
      dsimp [c']; omega
    have hc_c' : c = c' + g := by
      have e : (q + 1) / 2 = q / 2 + 1 := by omega
      dsimp [c]; rw [e, Nat.add_mul, Nat.one_mul, hc'_eq]
    rw [divisorSnakeA_right_odd_q g q j hg hq1] at hle_ab hrem
    have hrem_pos : 1 ≤ rem := by
      have hne : divisorSnakeA g i ≠ divisorSnakeA g j + g := by
        intro heq
        have hm1 := (divisorSnakeA_mod2g g i hg).2
        have hm2 := (divisorSnakeA_add_g_mod2g g j hg).2
        rw [heq] at hm1; omega
      omega
    have hig_le : i / g ≤ j / g := by
      apply Classical.byContradiction; intro hgt
      have h1 := Nat.mul_le_mul_left (2 * g) (show j / g + 1 ≤ i / g by omega)
      have : 2 * g * (j / g + 1) = 2 * g * (j / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
      have hmj : j % g < g := Nat.mod_lt j (by omega)
      unfold divisorSnakeA at hle_ab; omega
    have hi_lt_jg : i < j + g := by
      have h1 := Nat.mul_le_mul_left g hig_le
      have hdmi := Nat.div_add_mod i g
      have hdmj := Nat.div_add_mod j g
      have hmi : i % g < g := Nat.mod_lt i (by omega)
      omega
    let r0 := j + g - i
    have hr0_1 : 1 ≤ r0 := by dsimp [r0]; omega
    have hir0 : i + r0 = j + g := by dsimp [r0]; omega
    have ha_jg : divisorSnakeA g (j + g) = divisorSnakeA g j + 2 * g := by
      unfold divisorSnakeA
      have e : j + g = g * 1 + j := by omega
      rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
      have : 2 * g * (1 + j / g) = 2 * g * (j / g) + 2 * g := by grind
      omega
    have hdiff := divisorSnakeA_diff_cases g i r0 hg
    rw [hir0, ha_jg] at hdiff
    have hmod_r0 : r0 % g < g := Nat.mod_lt r0 (by omega)
    have hdm_r0 : r0 = g * (r0 / g) + r0 % g := (Nat.div_add_mod r0 g).symm
    rcases hdiff with ⟨_, hval⟩ | ⟨_, hr0m1, hval⟩
    · -- No wrap: `a j + 2g - a i = 2g(r0/g) + r0%g`, so `rem = 2g(r0/g) + r0%g - g`, hence `r0 / g ≥ 1`, `r0 ≥ g`
      have hr0g_pos : 1 ≤ r0 / g := by
        by_cases hz : r0 / g = 0
        · rw [hz, Nat.mul_zero, Nat.zero_add] at hval; omega
        · have := Nat.zero_le (r0 / g); omega
      have hr0_ge_g : g ≤ r0 := by
        have := Nat.mul_le_mul_left g hr0g_pos; omega
      have hrem_val : rem = 2 * g * (r0 / g - 1) + g + r0 % g := by
        have h2g : 2 * g * (r0 / g) = 2 * g * (r0 / g - 1) + 2 * g := by
          have e : (r0 / g - 1) + 1 = r0 / g := by omega
          calc 2 * g * (r0 / g) = 2 * g * ((r0 / g - 1) + 1) := by rw [e]
            _ = 2 * g * (r0 / g - 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        omega
      rcases hE with ⟨rfl, _, _⟩ | ⟨l, hl, _, hrc2, heq⟩ | ⟨k, hk, _, hrmk, heq⟩
      · omega
      · rw [divisorSnakeA_right_odd_q g q l hg hq1] at heq
        by_cases hrm0 : r0 % g = 0
        · have hmL := (divisorSnakeA_add_g_mod2g g l hg).2
          have hmR : (rem - 1) % (2 * g) = g - 1 := by
            rw [hrem_val, hrm0, Nat.add_zero]
            have e : 2 * g * (r0 / g - 1) + g - 1 = 2 * g * (r0 / g - 1) + (g - 1) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [heq] at hmR; omega
        · have hl_ge : r0 - g ≤ l := by dsimp [r0] at *; omega
          have ha_ge : divisorSnakeA g (r0 - g) ≤ divisorSnakeA g l := by
            by_cases he : r0 - g = l
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (divisorSnakeA_strict_mono g (r0 - g) l hg (by omega))
          have ha_rg : divisorSnakeA g (r0 - g) = 2 * g * (r0 / g - 1) + r0 % g + 1 := by
            have erg : r0 - g = g * (r0 / g - 1) + r0 % g := by
              have : g * (r0 / g) = g * (r0 / g - 1) + g := by
                have e : (r0 / g - 1) + 1 = r0 / g := by omega
                calc g * (r0 / g) = g * ((r0 / g - 1) + 1) := by rw [e]
                  _ = g * (r0 / g - 1) + g := by rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [erg, divisorSnakeA_mul_add g (r0 / g - 1) (r0 % g) hmod_r0]
          omega
      · rw [divisorSnakeA_reflect_odd_q g q k hg hq hq1 hk] at heq
        by_cases hrm0 : r0 % g = 0
        · have hck_ge : r0 ≤ c - 1 - k := by dsimp [r0, m, c'] at *; omega
          have ha_ge : divisorSnakeA g r0 ≤ divisorSnakeA g (c - 1 - k) := by
            by_cases he : r0 = c - 1 - k
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (divisorSnakeA_strict_mono g r0 (c - 1 - k) hg (by omega))
          have har0 : divisorSnakeA g r0 = 2 * g * (r0 / g) + 1 := by
            unfold divisorSnakeA; rw [hrm0, Nat.add_zero]
          have h2g : 2 * g * (r0 / g) = 2 * g * (r0 / g - 1) + 2 * g := by
            have e : (r0 / g - 1) + 1 = r0 / g := by omega
            calc 2 * g * (r0 / g) = 2 * g * ((r0 / g - 1) + 1) := by rw [e]
              _ = 2 * g * (r0 / g - 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          dsimp [c] at ha_ge; omega
        · have hmL := (divisorSnakeA_mod2g g (((q + 1) / 2) * g - 1 - k) hg).2
          have hmR : (rem - 1) % (2 * g) = g + r0 % g - 1 := by
            rw [hrem_val]
            have e : 2 * g * (r0 / g - 1) + g + r0 % g - 1 = 2 * g * (r0 / g - 1) + (g + r0 % g - 1) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [heq] at hmR; omega
    · -- Wrap: `rem = 2*g*(r0/g) + r0%g = a r0 - 1` (`1 ≤ r0 % g`)
      have hrem_val : rem = 2 * g * (r0 / g) + r0 % g := by omega
      rcases hE with ⟨rfl, _, _⟩ | ⟨l, hl, _, _, heq⟩ | ⟨k, hk, _, hrmk, heq⟩
      · omega
      · rw [divisorSnakeA_right_odd_q g q l hg hq1] at heq
        have hmL := (divisorSnakeA_add_g_mod2g g l hg).2
        have hmR : (rem - 1) % (2 * g) = r0 % g - 1 := by
          rw [hrem_val]
          have e : 2 * g * (r0 / g) + r0 % g - 1 = 2 * g * (r0 / g) + (r0 % g - 1) := by omega
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [heq] at hmR; omega
      · rw [divisorSnakeA_reflect_odd_q g q k hg hq hq1 hk] at heq
        have hck_ge : r0 ≤ c - 1 - k := by dsimp [r0, m, c'] at *; omega
        have ha_ge : divisorSnakeA g r0 ≤ divisorSnakeA g (c - 1 - k) := by
          by_cases he : r0 = c - 1 - k
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (divisorSnakeA_strict_mono g r0 (c - 1 - k) hg (by omega))
        have har0 : divisorSnakeA g r0 = 2 * g * (r0 / g) + r0 % g + 1 := rfl
        dsimp [c] at ha_ge; omega

private theorem oddDivisorSnake_disj_OPlus_OMinus (g q r rem : Nat) (hg : 1 ≤ g) (hq : 1 ≤ q)
    (hO : InOddSnakeOPlus g q r rem) (hM : InOddSnakeOMinus g q r rem) : False := by
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  obtain ⟨i, j, hi, hj, hcr, hle_ab, hrem⟩ := hM
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have hc_eq : c' = c := by
      have : m = 2 * c := by
        have hq2 : q = 2 * ((q + 1) / 2) := by omega
        dsimp [m, c]; rw [hq2]; grind
      dsimp [c']; omega
    rw [divisorSnakeA_right_even_q g q j hg hq0] at hle_ab
    have hij : i ≤ j := by
      apply Classical.byContradiction; intro hgt
      have := divisorSnakeA_strict_mono g j i hg (by omega); omega
    rcases hO with ⟨k, hkr, hkc, _⟩ | ⟨l, hlr, _⟩ <;> omega
  · have hc'_eq : c' = (q / 2) * g := by
      have e : (q + 1) / 2 + q / 2 = q := by omega
      have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
      dsimp [c']; omega
    have hc_c' : c = c' + g := by
      have e : (q + 1) / 2 = q / 2 + 1 := by omega
      dsimp [c]; rw [e, Nat.add_mul, Nat.one_mul, hc'_eq]
    rw [divisorSnakeA_right_odd_q g q j hg hq1] at hle_ab hrem
    have hig_le : i / g ≤ j / g := by
      apply Classical.byContradiction; intro hgt
      have h1 := Nat.mul_le_mul_left (2 * g) (show j / g + 1 ≤ i / g by omega)
      have : 2 * g * (j / g + 1) = 2 * g * (j / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
      have hmj : j % g < g := Nat.mod_lt j (by omega)
      unfold divisorSnakeA at hle_ab; omega
    have hi_lt_jg : i < j + g := by
      have h1 := Nat.mul_le_mul_left g hig_le
      have hdmi := Nat.div_add_mod i g
      have hdmj := Nat.div_add_mod j g
      have hmi : i % g < g := Nat.mod_lt i (by omega)
      omega
    let r0 := j + g - i
    have hr0_1 : 1 ≤ r0 := by dsimp [r0]; omega
    have hir0 : i + r0 = j + g := by dsimp [r0]; omega
    have ha_jg : divisorSnakeA g (j + g) = divisorSnakeA g j + 2 * g := by
      unfold divisorSnakeA
      have e : j + g = g * 1 + j := by omega
      rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
      have : 2 * g * (1 + j / g) = 2 * g * (j / g) + 2 * g := by grind
      omega
    have hdiff := divisorSnakeA_diff_cases g i r0 hg
    rw [hir0, ha_jg] at hdiff
    have hmod_r0 : r0 % g < g := Nat.mod_lt r0 (by omega)
    have hdm_r0 : r0 = g * (r0 / g) + r0 % g := (Nat.div_add_mod r0 g).symm
    rcases hdiff with ⟨_, hval⟩ | ⟨_, hr0m1, hval⟩
    · -- No wrap forces `r0 ≥ g`, hence `r ≥ c + 1`, contradicting `r < c` in `InOddSnakeOPlus`!
      have hr0g_pos : 1 ≤ r0 / g := by
        by_cases hz : r0 / g = 0
        · rw [hz, Nat.mul_zero, Nat.zero_add] at hval; omega
        · have := Nat.zero_le (r0 / g); omega
      have hr0_ge_g : g ≤ r0 := by
        have := Nat.mul_le_mul_left g hr0g_pos; omega
      rcases hO with ⟨k, hkr, hkc, _⟩ | ⟨l, hlr, _⟩ <;> (dsimp [r0] at *; omega)
    · -- Wrap: `rem = 2*g*(r0/g) + r0%g = a r0 - 1`
      have hrem_val : rem = 2 * g * (r0 / g) + r0 % g := by omega
      rcases hO with ⟨k, hkr, hkc, heq⟩ | ⟨l, hlr, heq⟩
      · have hr0_le_k : r0 ≤ k := by dsimp [r0]; omega
        have ha_ge : divisorSnakeA g r0 ≤ divisorSnakeA g k := by
          by_cases he : r0 = k
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (divisorSnakeA_strict_mono g r0 k hg (by omega))
        have har0 : divisorSnakeA g r0 = 2 * g * (r0 / g) + r0 % g + 1 := rfl
        omega
      · rw [divisorSnakeA_right_odd_q g q l hg hq1,
            divisorSnakeB_reflect_odd_q g q l hg hq hq1 (by rw [← hc'_eq]; omega)] at heq
        have hmL := (divisorSnakeA_add_g_mod2g g ((q / 2) * g - 1 - l) hg).2
        have hmR : (rem - 1) % (2 * g) = r0 % g - 1 := by
          rw [hrem_val]
          have e : 2 * g * (r0 / g) + r0 % g - 1 = 2 * g * (r0 / g) + (r0 % g - 1) := by omega
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [heq] at hmR; omega

/-- **Zero Cross-Length Collisions on Every Odd-`n` Divisor-Snake:**
    In `oddDivisorSnake m g` (`1 ≤ g`, `g ∣ m`), two consecutive runs with equal sum MUST have equal length. -/
theorem oddDivisorSnake_no_crossLen_collision (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    ∀ u1 d1 u2 d2, u1 < 2 * m + 1 → d1 < 2 * m + 1 - u1 →
      u2 < 2 * m + 1 → d2 < 2 * m + 1 - u2 →
      segSum (oddDivisorSnake m g) u1 (u1 + d1) = segSum (oddDivisorSnake m g) u2 (u2 + d2) →
      d1 = d2 := by
  obtain ⟨q, rfl⟩ := hdvd
  intro u1 d1 u2 d2 hu1 hd1 hu2 hd2 heq
  by_cases hq0 : q = 0
  · subst hq0; omega
  have hq : 1 ≤ q := by omega
  -- Helper: classify any run `(u, d)` into `(s / h, s % h)` and its bucket!
  have hclass : ∀ u d, u < 2 * (g * q) + 1 → d < 2 * (g * q) + 1 - u →
      let s := segSum (oddDivisorSnake (g * q) g) u (u + d)
      let Q := s / (g * q + 1)
      let rem := s % (g * q + 1)
      (Q % 2 = 1 ∧ Q = d + 1) ∨
      (Q % 2 = 0 ∧ Q = d + 1 ∧ InOddSnakeE g q (Q / 2) rem) ∨
      (Q % 2 = 0 ∧ Q = d ∧ InOddSnakeOPlus g q (Q / 2) rem) ∨
      (Q % 2 = 0 ∧ Q = d + 2 ∧ InOddSnakeOMinus g q (Q / 2) rem) := by
    intro u d hu hd
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1'
    · rcases oddDivisorSnake_odd_run_form g q u d hg hq hu hd hd0 with
        ⟨rem, hrem_le, hs_eq, _⟩ | ⟨rem, _, hrem_le, hs_eq, hO⟩ | ⟨rem, hrem_le, hs_eq, hM'⟩
      · left
        have hQ : segSum (oddDivisorSnake (g * q) g) u (u + d) / (g * q + 1) = 2 * (d / 2) + 1 := by
          rw [hs_eq, Nat.mul_comm _ (g * q + 1), div_mul_add_eq (g * q + 1) _ rem (by omega)]
        omega
      · right; right; left
        have hQ : segSum (oddDivisorSnake (g * q) g) u (u + d) / (g * q + 1) = 2 * (d / 2) := by
          rw [hs_eq, Nat.mul_comm _ (g * q + 1), div_mul_add_eq (g * q + 1) _ rem (by omega)]
        have hR : segSum (oddDivisorSnake (g * q) g) u (u + d) % (g * q + 1) = rem := by
          rw [hs_eq, Nat.mul_comm _ (g * q + 1), mod_mul_add_eq (g * q + 1) _ rem (by omega)]
        refine ⟨by omega, by omega, ?_⟩
        rw [hQ, hR, show 2 * (d / 2) / 2 = d / 2 by omega]
        exact hO
      · right; right; right
        have hQ : segSum (oddDivisorSnake (g * q) g) u (u + d) / (g * q + 1) = 2 * (d / 2 + 1) := by
          rw [hs_eq, Nat.mul_comm _ (g * q + 1), div_mul_add_eq (g * q + 1) _ rem (by omega)]
        have hR : segSum (oddDivisorSnake (g * q) g) u (u + d) % (g * q + 1) = rem := by
          rw [hs_eq, Nat.mul_comm _ (g * q + 1), mod_mul_add_eq (g * q + 1) _ rem (by omega)]
        refine ⟨by omega, by omega, ?_⟩
        rw [hQ, hR, show 2 * (d / 2 + 1) / 2 = d / 2 + 1 by omega]
        obtain ⟨i, j, hi, hj, hcj, hle, rfl⟩ := hM'
        exact ⟨i, j, hi, hj, by omega, hle, rfl⟩
    · obtain ⟨rem, hrem_le, hs_eq, hE⟩ := oddDivisorSnake_even_run_form g q u d hg hq hu hd hd1'
      right; left
      have hQ : segSum (oddDivisorSnake (g * q) g) u (u + d) / (g * q + 1) = 2 * (d / 2 + 1) := by
        rw [hs_eq, Nat.mul_comm _ (g * q + 1), div_mul_add_eq (g * q + 1) _ rem (by omega)]
      have hR : segSum (oddDivisorSnake (g * q) g) u (u + d) % (g * q + 1) = rem := by
        rw [hs_eq, Nat.mul_comm _ (g * q + 1), mod_mul_add_eq (g * q + 1) _ rem (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      rw [hQ, hR, show 2 * (d / 2 + 1) / 2 = d / 2 + 1 by omega]
      exact hE
  have hc1 := hclass u1 d1 hu1 hd1
  have hc2 := hclass u2 d2 hu2 hd2
  rw [← heq] at hc2
  rcases hc1 with ⟨h1p, h1d⟩ | ⟨h1p, h1d, h1E⟩ | ⟨h1p, h1d, h1O⟩ | ⟨h1p, h1d, h1M⟩ <;>
    rcases hc2 with ⟨h2p, h2d⟩ | ⟨h2p, h2d, h2E⟩ | ⟨h2p, h2d, h2O⟩ | ⟨h2p, h2d, h2M⟩
  all_goals try omega
  · exact absurd h2O (oddDivisorSnake_disj_E_OPlus g q _ _ hg hq h1E)
  · exact absurd h2M (oddDivisorSnake_disj_E_OMinus g q _ _ hg hq h1E)
  · exact absurd h1O (oddDivisorSnake_disj_E_OPlus g q _ _ hg hq h2E)
  · exact absurd h2M (oddDivisorSnake_disj_OPlus_OMinus g q _ _ hg hq h1O)
  · exact absurd h1M (oddDivisorSnake_disj_E_OMinus g q _ _ hg hq h2E)
  · exact absurd h1M (oddDivisorSnake_disj_OPlus_OMinus g q _ _ hg hq h2O)

/-- Every odd-`n` divisor-snake attains `distinctSumCount = sameLenCount`. -/
theorem oddDivisorSnake_distinctSumCount_eq_sameLen (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    distinctSumCount (2 * m + 1) (oddDivisorSnake m g) =
      sameLenCount (2 * m + 1) (oddDivisorSnake m g) :=
  distinctSumCount_eq_sameLen_of_no_crossLen (2 * m + 1) (oddDivisorSnake m g)
    (oddDivisorSnake_no_crossLen_collision m g hg hdvd)

/-- Every odd-`n` divisor-snake has zero odd/even overlap `I(oddDivisorSnake m g) = 0`. -/
theorem oddDivisorSnake_oddEvenOverlap_zero (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    oddEvenOverlap (2 * m + 1) (oddDivisorSnake m g) = 0 :=
  distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero (2 * m + 1) (oddDivisorSnake m g)
    (oddDivisorSnake_distinctSumCount_eq_sameLen m g hg hdvd)

private theorem filter_mod_pos_range_mul_length (g k : Nat) (hg : 1 ≤ g) :
    ((List.range (k * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).length = (g - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ s, s ≤ g →
        ((List.range (k * g + s)).filter (fun r => decide (1 ≤ (r + 1) % g))).length =
        ((List.range (k * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).length +
        (if s < g then s else g - 1) := by
      intro s; induction s with
      | zero => intro _; simp [show 0 < g by omega]
      | succ s ihs =>
        intro hs
        have e : k * g + (s + 1) = (k * g + s) + 1 := by omega
        rw [e, List.range_succ, List.filter_append, List.length_append, ihs (by omega)]
        simp only [List.filter_cons, List.filter_nil]
        have hmod : (k * g + s + 1) % g = (s + 1) % g := by
          have e1 : k * g + s + 1 = g * k + (s + 1) := by rw [Nat.mul_comm]; omega
          rw [e1, Nat.mul_add_mod]
        by_cases hlt : s + 1 < g
        · have hdt : decide (1 ≤ (k * g + s + 1) % g) = true :=
            decide_eq_true (by rw [hmod, Nat.mod_eq_of_lt hlt]; omega)
          rw [hdt]; simp [show s < g by omega, hlt]; omega
        · have hsg : s + 1 = g := by omega
          have hdf : decide (1 ≤ (k * g + s + 1) % g) = false :=
            decide_eq_false (by rw [hmod, hsg, Nat.mod_self]; omega)
          rw [hdf]; simp [show s < g by omega, hlt]; omega
    have h := hstep g (Nat.le_refl g)
    have e : (k + 1) * g = k * g + g := by rw [Nat.add_mul, Nat.one_mul]
    rw [e, h, ih]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [Nat.mul_succ]

private theorem flatMap_range_const_len {α : Type} (n c : Nat) (f : Nat → List α)
    (hf : ∀ k, k < n → (f k).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
        ih (fun k hk => hf k (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf n (by omega)]
    rw [Nat.succ_mul]

private theorem flatMap_range_succ_tri_len {α : Type} (n : Nat) (f : Nat → List α)
    (hf : ∀ k, k < n → (f k).length = k + 1) :
    2 * ((List.range n).flatMap f).length = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf n (by omega)]
    have := ih (fun k hk => hf k (by omega))
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by grind
    omega

private theorem flatMap_range_sub_tri_len {α : Type} (n : Nat) (f : Nat → List α)
    (hf : ∀ k, k < n → (f k).length = n - k) :
    2 * ((List.range n).flatMap f).length = n * (n + 1) := by
  have hgen : ∀ r, r ≤ n →
      2 * ((List.range r).flatMap f).length = r * (2 * n + 1 - r) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf r (by omega)]
      have := ih (by omega)
      have e1 : 2 * n + 1 - r = (2 * n + 1 - (r + 1)) + 1 := by omega
      have e2 : (r + 1) * (2 * n + 1 - (r + 1)) = r * (2 * n + 1 - r) + 2 * (n - r) := by
        rw [e1]; grind
      omega
  have := hgen n (Nat.le_refl n)
  rwa [show 2 * n + 1 - n = n + 1 by omega] at this

/-- **Exact Closed-Form Counts for Every Odd-`n` Divisor-Snake (`oddDivisorSnake m g`):**
    For every `m, g` with `1 ≤ g`, `g ∣ m` (setting `q = m / g`, `c = ((q + 1) / 2) * g`, `c' = m - c`):
    1. `(oddLenRuns (2m+1) (oddDivisorSnake m g)).eraseDups.length = c² + c'² + 2m + c' + 1 + (g - 1) * ((q - 1) / 2)`.
    2. `(evenLenRuns (2m+1) (oddDivisorSnake m g)).eraseDups.length = 2 * c * c' + m + c`.
    3. `distinctSumCount (2m+1) (oddDivisorSnake m g) = m² + 4m + 1 + (g - 1) * ((q - 1) / 2)`. -/
theorem oddDivisorSnake_exact_counts (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    let q := m / g
    let c := ((q + 1) / 2) * g
    let c' := m - c
    (oddLenRuns (2 * m + 1) (oddDivisorSnake m g)).eraseDups.length =
      c * c + c' * c' + 2 * m + c' + 1 + (g - 1) * ((q - 1) / 2) ∧
    (evenLenRuns (2 * m + 1) (oddDivisorSnake m g)).eraseDups.length =
      2 * c * c' + m + c ∧
    distinctSumCount (2 * m + 1) (oddDivisorSnake m g) =
      m * m + 4 * m + 1 + (g - 1) * ((q - 1) / 2) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_add, Nat.zero_sub, Nat.zero_mul,
      Nat.add_zero, show (1 : Nat) / 2 = 0 by decide]
    have h0 : oddDivisorSnake 0 g 0 = 1 := by unfold oddDivisorSnake; simp
    have hodd1 : oddLenRuns 1 (oddDivisorSnake 0 g) = [1] := by
      unfold oddLenRuns; simp [List.range_succ, segSum, rangeSum, h0]
    have heven1 : evenLenRuns 1 (oddDivisorSnake 0 g) = [] := by
      unfold evenLenRuns; simp [List.range_succ]
    have hall1 : distinctSumCount 1 (oddDivisorSnake 0 g) = 1 := by
      unfold distinctSumCount allConsecSums; simp [List.range_succ, segSum, rangeSum, h0]; decide
    rw [hodd1, heven1, hall1]
    exact ⟨rfl, rfl, rfl⟩
  have hq : 1 ≤ q := by omega
  let m := g * q
  let c := ((q + 1) / 2) * g
  let c' := m - c
  let h := m + 1
  have hh_pos : 0 < h := by dsimp [h]; omega
  have hc_le : c ≤ m := by dsimp [c, m]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
  have hc_pos : 1 ≤ c := by
    have : 1 ≤ (q + 1) / 2 := by omega
    dsimp [c]; exact Nat.mul_pos this hg
  have hdiv_rem : ∀ Q rem, rem < h → (Q * h + rem) / h = Q ∧ (Q * h + rem) % h = rem := by
    intro Q rem hrem
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div hh_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hb_bd : ∀ j, j < c' → 1 ≤ divisorSnakeA g (c + j) - m ∧ divisorSnakeA g (c + j) - m ≤ m := by
    intro j hj
    have hgt : m < divisorSnakeA g (c + j) := by
      apply Classical.byContradiction; intro hle
      have := (divisorSnakeA_le_m_iff g q (c + j) hg hq (by dsimp [c', m] at *; omega)).mp (by omega)
      omega
    have hbd := divisorSnakeA_bounds m g (c + j) hg ⟨q, rfl⟩ (by dsimp [c', m] at *; omega)
    omega
  have ha_bd : ∀ k, k < c → 1 ≤ divisorSnakeA g k ∧ divisorSnakeA g k ≤ m := by
    intro k hk
    exact ⟨(divisorSnakeA_bounds m g k hg ⟨q, rfl⟩ (by omega)).1,
           (divisorSnakeA_le_m_iff g q k hg hq (by omega)).mpr hk⟩
  have hb_inj : ∀ j1 j2, j1 < c' → j2 < c' →
      divisorSnakeA g (c + j1) - m = divisorSnakeA g (c + j2) - m → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    have h1 := hb_bd j1 hj1; have h2 := hb_bd j2 hj2
    by_cases hlt : j1 < j2
    · have := divisorSnakeA_strict_mono g (c + j1) (c + j2) hg (by omega); omega
    · by_cases hgt : j2 < j1
      · have := divisorSnakeA_strict_mono g (c + j2) (c + j1) hg (by omega); omega
      · omega
  have ha_inj : ∀ k1 k2, k1 < c → k2 < c → divisorSnakeA g k1 = divisorSnakeA g k2 → k1 = k2 := by
    intro k1 k2 _ _ heq
    by_cases hlt : k1 < k2
    · have := divisorSnakeA_strict_mono g k1 k2 hg hlt; omega
    · by_cases hgt : k2 < k1
      · have := divisorSnakeA_strict_mono g k2 k1 hg hgt; omega
      · omega
  have hb_disj_href : ∀ j k, j < c' → k < c → divisorSnakeA g (c + j) - m ≠ h - divisorSnakeA g k := by
    intro j k hj hk heq
    rcases Nat.mod_two_eq_zero_or_one q with hq0' | hq1'
    · rw [divisorSnakeA_right_even_q g q j hg hq0'] at heq
      have h1 := (divisorSnakeA_mod2g g j hg).2
      have h2 := divisorSnakeA_reflect_even_q_mod g q k hg hq hq0' hk
      dsimp [h, m] at heq; rw [heq] at h1; omega
    · rw [divisorSnakeA_right_odd_q g q j hg hq1'] at heq
      have h1 := (divisorSnakeA_add_g_mod2g g j hg).2
      have h2 := (divisorSnakeA_mod2g g (((q + 1) / 2) * g - 1 - k) hg).2
      dsimp [h, m] at heq
      rw [divisorSnakeA_reflect_odd_q g q k hg hq hq1' hk] at heq
      rw [heq] at h1; omega
  have ha_disj_hbref : ∀ k j, k < c → j < c' → divisorSnakeA g k ≠ h - (divisorSnakeA g (c + j) - m) := by
    intro k j hk hj heq
    rcases Nat.mod_two_eq_zero_or_one q with hq0' | hq1'
    · rw [divisorSnakeA_right_even_q g q j hg hq0'] at heq
      have hc_eq : c' = c := by
        have : m = 2 * c := by
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          dsimp [m, c]; rw [hq2]; grind
        dsimp [c']; omega
      have h1 := (divisorSnakeA_mod2g g k hg).2
      have h2 := divisorSnakeA_reflect_even_q_mod g q j hg hq hq0' (by omega)
      dsimp [h, m] at heq; rw [heq] at h1; omega
    · have hc'_eq : c' = (q / 2) * g := by
        have e : (q + 1) / 2 + q / 2 = q := by omega
        have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
        dsimp [c']; omega
      rw [divisorSnakeA_right_odd_q g q j hg hq1'] at heq
      dsimp [h, m] at heq
      rw [divisorSnakeB_reflect_odd_q g q j hg hq hq1' (by rw [← hc'_eq]; exact hj)] at heq
      have h1 := (divisorSnakeA_mod2g g k hg).2
      have h2 := (divisorSnakeA_add_g_mod2g g ((q / 2) * g - 1 - j) hg).2
      rw [heq] at h1; omega
  -- Helper: flatMap Nodup over `(List.range K)`
  have hfm_nd : ∀ (K : Nat) (F : Nat → List Nat),
      (∀ k, k < K → (F k).Nodup) →
      (∀ k1 k2, k1 < K → k2 < K → k1 ≠ k2 → ∀ x ∈ F k1, x ∉ F k2) →
      ((List.range K).flatMap F).Nodup := by
    intro K F hndF hdjF
    have hgen : ∀ r, r ≤ K → ((List.range r).flatMap F).Nodup := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine nodup_append_local _ _ (ih (by omega)) (hndF r (by omega)) ?_
        intro x hx1 hx2
        rw [List.mem_flatMap] at hx1
        obtain ⟨k, hk, hxk⟩ := hx1
        exact hdjF k r (by rw [List.mem_range] at hk; omega) (by omega) (by rw [List.mem_range] at hk; omega) x hxk hx2
    exact hgen K (Nat.le_refl K)
  -- =========================================================================
  -- PART 1: EXACT EVEN-LENGTH RUN COUNT (`2 * c * c' + m + c`)
  -- =========================================================================
  let Tev0 : List Nat := (List.range c).map fun t => 2 * (t + 1) * h
  let Tev3 : List Nat := (List.range c').flatMap fun j =>
    (List.range (c + 1)).map fun k1 => 2 * (c + j + 1 - k1) * h + (divisorSnakeA g (c + j) - m)
  let Tev4 : List Nat := (List.range c).flatMap fun k1 =>
    (List.range (c' + 1)).map fun t => 2 * (c - k1 + t) * h + (h - divisorSnakeA g k1)
  let Tev : List Nat := Tev0 ++ Tev3 ++ Tev4
  have hTev_len : Tev.length = 2 * c * c' + m + c := by
    dsimp [Tev, Tev0, Tev3, Tev4]
    rw [List.length_append, List.length_append, List.length_map, List.length_range,
        flatMap_range_const_len c' (c + 1) _ (fun _ _ => by simp),
        flatMap_range_const_len c (c' + 1) _ (fun _ _ => by simp)]
    have : c' * (c + 1) + c * (c' + 1) = 2 * c * c' + (c + c') := by grind
    dsimp [c'] at this ⊢; omega
  have hTev_nd : Tev.Nodup := by
    have hnd0 : Tev0.Nodup := E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
      have := Nat.eq_of_mul_eq_mul_right hh_pos heq; omega)
    have hnd3 : Tev3.Nodup := hfm_nd c' _
      (fun j hj => E34TwoAxis.nodup_range_map _ _ (fun a b ha hb heq => by
        have hbj := hb_bd j hj
        have h1 := (hdiv_rem (2 * (c + j + 1 - a)) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * (c + j + 1 - b)) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun j1 j2 hj1 hj2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have h1 := (hdiv_rem (2 * (c + j1 + 1 - a)) (divisorSnakeA g (c + j1) - m) (by have := hb_bd j1 hj1; dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * (c + j2 + 1 - b)) (divisorSnakeA g (c + j2) - m) (by have := hb_bd j2 hj2; dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (hb_inj j1 j2 hj1 hj2 (by omega)))
    have hnd4 : Tev4.Nodup := hfm_nd c _
      (fun k hk => E34TwoAxis.nodup_range_map _ _ (fun a b ha hb heq => by
        have hak := ha_bd k hk
        have h1 := (hdiv_rem (2 * (c - k + a)) (h - divisorSnakeA g k) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * (c - k + b)) (h - divisorSnakeA g k) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun k1 k2 hk1 hk2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have hak1 := ha_bd k1 hk1; have hak2 := ha_bd k2 hk2
        have h1 := (hdiv_rem (2 * (c - k1 + a)) (h - divisorSnakeA g k1) (by dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * (c - k2 + b)) (h - divisorSnakeA g k2) (by dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (ha_inj k1 k2 hk1 hk2 (by dsimp [h] at *; omega)))
    have hd03 : ∀ x ∈ Tev0, x ∉ Tev3 := by
      intro x hx0 hx3
      simp only [Tev0, Tev3, List.mem_flatMap, List.mem_map, List.mem_range] at hx0 hx3
      obtain ⟨t, _, rfl⟩ := hx0; obtain ⟨j, hj, k1, _, heq⟩ := hx3
      have hbj := hb_bd j hj
      have h1 := (hdiv_rem (2 * (t + 1)) 0 hh_pos).2
      have h2 := (hdiv_rem (2 * (c + j + 1 - k1)) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).2
      rw [Nat.add_zero] at h1; rw [← heq] at h1; omega
    have hd03_4 : ∀ x ∈ Tev0 ++ Tev3, x ∉ Tev4 := by
      intro x hx hx4
      simp only [Tev0, Tev3, Tev4, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx hx4
      obtain ⟨k, hk, t, _, heq4⟩ := hx4
      have hak := ha_bd k hk
      have h4 := (hdiv_rem (2 * (c - k + t)) (h - divisorSnakeA g k) (by dsimp [h]; omega)).2
      rcases hx with ⟨a, _, rfl⟩ | ⟨j, hj, k1, _, rfl⟩
      · have h0 := (hdiv_rem (2 * (a + 1)) 0 hh_pos).2
        rw [Nat.add_zero] at h0; rw [heq4] at h4; dsimp [h] at *; omega
      · have hbj := hb_bd j hj
        have h3 := (hdiv_rem (2 * (c + j + 1 - k1)) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).2
        rw [heq4] at h4
        exact hb_disj_href j k hj hk (by omega)
    exact nodup_append_local _ _ (nodup_append_local _ _ hnd0 hnd3 hd03) hnd4 hd03_4
  have hev_iff : ∀ s, s ∈ evenLenRuns (2 * m + 1) (oddDivisorSnake m g) ↔ s ∈ Tev := by
    intro s; rw [mem_evenLenRuns_iff_local]
    dsimp [Tev, Tev0, Tev3, Tev4]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨u, d, hu, hd, hdm, rfl⟩
      obtain ⟨rem, _, hs_eq, hcases⟩ := oddDivisorSnake_even_run_form g q u d hg hq hu hd hdm
      rcases hcases with ⟨rfl, hr1, hrc⟩ | ⟨j, hj, hjr1, hjr2, rfl⟩ | ⟨k, hk, hkr1, hkr2, rfl⟩
      · left; left; refine ⟨d / 2, by omega, ?_⟩
        dsimp [h, m]; rw [hs_eq]; exact (Nat.add_zero _).symm
      · left; right; refine ⟨j, hj, c + j + 1 - (d / 2 + 1), by omega, ?_⟩
        have e : c + j + 1 - (c + j + 1 - (d / 2 + 1)) = d / 2 + 1 := by omega
        rw [e]; dsimp [h, m, c]; exact hs_eq.symm
      · right; refine ⟨k, hk, (d / 2 + 1) - (c - k), by dsimp [c'] at *; omega, ?_⟩
        have e : c - k + (d / 2 + 1 - (c - k)) = d / 2 + 1 := by omega
        rw [e]; dsimp [h, m]; exact hs_eq.symm
    · rintro ((⟨t, ht, rfl⟩ | ⟨j, hj, k1, hk1, rfl⟩) | ⟨k, hk, t, ht, rfl⟩)
      · refine ⟨0, 2 * t + 1, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (oddDivisorSnake m g) 0 (2 * t + 1)
        have hz : rangeSum (oddDivisorSnake m g) 0 0 = 0 := rfl
        have e : 0 + (2 * t + 1 + 1) = 2 * (t + 1) := by omega
        rw [e, hz, Nat.zero_add] at hseg
        rw [← hseg]; exact (oddDivisorSnake_prefix_L0 g q (t + 1) hg hq (by omega)).symm
      · refine ⟨2 * k1, 2 * (c + j + 1 - k1) - 1, by omega, by dsimp [c', m] at *; omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * k1) (2 * (c + j + 1 - k1) - 1)
        have e : 2 * k1 + (2 * (c + j + 1 - k1) - 1 + 1) = 2 * (c + j) + 2 := by omega
        rw [e] at hseg; dsimp [m] at hseg
        rw [oddDivisorSnake_prefix_L0 g q k1 hg hq (by omega),
            oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by dsimp [c', m] at *; omega)] at hseg
        have hm : (2 * (c + j) + 2) * h = 2 * k1 * h + 2 * (c + j + 1 - k1) * h := by
          have : 2 * (c + j) + 2 = 2 * k1 + 2 * (c + j + 1 - k1) := by omega
          rw [this, Nat.add_mul]
        dsimp [h, m] at hm ⊢; omega
      · refine ⟨2 * k + 1, 2 * (c - k + t) - 1, by omega, by dsimp [c', m] at *; omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * k + 1) (2 * (c - k + t) - 1)
        have e : 2 * k + 1 + (2 * (c - k + t) - 1 + 1) = 2 * (c + t) + 1 := by omega
        rw [e] at hseg; dsimp [m] at hseg
        rw [oddDivisorSnake_prefix_L1 g q k hg hq hk,
            oddDivisorSnake_prefix_R1 g q (c + t) hg hq (by omega) (by dsimp [c', m] at *; omega)] at hseg
        have hak := ha_bd k hk
        have hm : (2 * (c + t) + 1) * h = 2 * k * h + 2 * (c - k + t) * h + h := by
          have : 2 * (c + t) + 1 = 2 * k + 2 * (c - k + t) + 1 := by omega
          rw [this]; grind
        dsimp [h, m] at hm ⊢; omega
  have heven_len : (evenLenRuns (2 * m + 1) (oddDivisorSnake m g)).eraseDups.length =
      2 * c * c' + m + c := by
    have h1 := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _)
      (fun x hx => (hev_iff x).mp (List.mem_eraseDups.mp hx))
    have h2 := E34OE.length_le_of_nodup_subset hTev_nd
      (fun x hx => List.mem_eraseDups.mpr ((hev_iff x).mpr hx))
    omega
  -- =========================================================================
  -- PART 2: EXACT ODD-LENGTH RUN COUNT
  -- =========================================================================
  let T_L0R1 : List Nat := (List.range (m + 1)).map fun r => (2 * r + 1) * h
  let T_L1L0 : List Nat := (List.range c).flatMap fun k =>
    (List.range (c - k)).map fun r => (2 * r + 1) * h + (h - divisorSnakeA g k)
  let T_R1R0 : List Nat := (List.range c').flatMap fun j =>
    (List.range (j + 1)).map fun r => (2 * r + 1) * h + (divisorSnakeA g (c + j) - m)
  let T_O1 : List Nat := (List.range c).flatMap fun k =>
    (List.range (k + 1)).map fun r => 2 * r * h + divisorSnakeA g k
  let T_O2 : List Nat := (List.range c').flatMap fun j =>
    (List.range (c' - j)).map fun r => 2 * r * h + (h - (divisorSnakeA g (c + j) - m))
  let T_O3_even : List Nat :=
    [2 * (c + 1) * h] ++
    ((List.range (c' - 1)).map fun r => 2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g)) ++
    (((List.range ((q / 2 - 1) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
      2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + g + (r + 1) % g))
  let T_O3_odd : List Nat :=
    ((List.range c').map fun r => 2 * (c + r + 1) * h + (2 * g * (r / g) + g + r % g)) ++
    (((List.range ((q / 2) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
      2 * (c' + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g))
  let T_O3 : List Nat := if q % 2 = 0 then T_O3_even else T_O3_odd
  let T_oddQ : List Nat := T_L0R1 ++ T_L1L0 ++ T_R1R0
  let T_evenQ : List Nat := T_O1 ++ T_O2 ++ T_O3
  let T_odd : List Nat := T_oddQ ++ T_evenQ
  -- Length of T_O3
  have hTO3_len : T_O3.length = c' + (g - 1) * ((q - 1) / 2) := by
    dsimp [T_O3]
    rcases Nat.mod_two_eq_zero_or_one q with hq0' | hq1'
    · simp only [hq0', ↓reduceIte]
      dsimp [T_O3_even]
      simp only [List.length_append, List.length_map, List.length_range]
      rw [filter_mod_pos_range_mul_length g (q / 2 - 1) hg]
      have hc'_pos : 1 ≤ c' := by
        have : c' = c := by
          have : m = 2 * c := by
            have hq2 : q = 2 * ((q + 1) / 2) := by omega
            dsimp [m, c]; rw [hq2]; grind
          dsimp [c']; omega
        omega
      have eq_q : q / 2 - 1 = (q - 1) / 2 := by omega
      rw [eq_q]; omega
    · simp only [hq1', show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
      dsimp [T_O3_odd]
      rw [List.length_append, List.length_map, List.length_range, List.length_map,
          filter_mod_pos_range_mul_length g (q / 2) hg]
      have eq_q : q / 2 = (q - 1) / 2 := by omega
      rw [eq_q]
  have hTodd_len : T_odd.length = c * c + c' * c' + 2 * m + c' + 1 + (g - 1) * ((q - 1) / 2) := by
    dsimp [T_odd, T_oddQ, T_evenQ]
    simp only [List.length_append]
    have hL0R1 : T_L0R1.length = m + 1 := by simp [T_L0R1]
    have hL1L0 : 2 * T_L1L0.length = c * (c + 1) :=
      flatMap_range_sub_tri_len c _ (fun k _ => by simp)
    have hR1R0 : 2 * T_R1R0.length = c' * (c' + 1) :=
      flatMap_range_succ_tri_len c' _ (fun j _ => by simp)
    have hO1 : 2 * T_O1.length = c * (c + 1) :=
      flatMap_range_succ_tri_len c _ (fun k _ => by simp)
    have hO2 : 2 * T_O2.length = c' * (c' + 1) :=
      flatMap_range_sub_tri_len c' _ (fun j _ => by simp)
    have ec : c * (c + 1) = c * c + c := by rw [Nat.mul_add, Nat.mul_one]
    have ec' : c' * (c' + 1) = c' * c' + c' := by rw [Nat.mul_add, Nat.mul_one]
    dsimp [c'] at *
    omega
  -- Exact membership characterization for `T_O3`: `s ∈ T_O3 ↔ (s / h) % 2 = 0 ∧ InOddSnakeOMinus g q (s / h / 2) (s % h)`!
  have hTO3_props : T_O3.Nodup ∧
      (∀ s, s ∈ T_O3 → (s / h) % 2 = 0 ∧ InOddSnakeOMinus g q (s / h / 2) (s % h)) ∧
      (∀ r rem, rem ≤ m → InOddSnakeOMinus g q r rem → 2 * r * h + rem ∈ T_O3) := by
    dsimp [T_O3]
    rcases Nat.mod_two_eq_zero_or_one q with hq0' | hq1'
    · simp only [hq0', ↓reduceIte]
      have hc_eq : c' = c := by
        have : m = 2 * c := by
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          dsimp [m, c]; rw [hq2]; grind
        dsimp [c']; omega
      have hrem1_lt : ∀ r, r < c' - 1 → 2 * g * ((r + 1) / g) + (r + 1) % g < h := by
        intro r hr
        have hdm := Nat.div_add_mod (r + 1) g
        have hmod : (r + 1) % g < g := Nat.mod_lt (r + 1) (by omega)
        have : 2 * g * ((r + 1) / g) = 2 * (g * ((r + 1) / g)) := Nat.mul_assoc 2 g _
        have : m = 2 * c := by
          have hq2 : q = 2 * ((q + 1) / 2) := by omega
          dsimp [m, c]; rw [hq2]; grind
        dsimp [h]; omega
      have hrem2_lt : ∀ r, r < (q / 2 - 1) * g → 1 ≤ (r + 1) % g →
          2 * g * ((r + 1) / g) + g + (r + 1) % g < h := by
        intro r hr hm1
        have hdm := Nat.div_add_mod (r + 1) g
        have hmod : (r + 1) % g < g := Nat.mod_lt (r + 1) (by omega)
        have hdiv_lt : (r + 1) / g < q / 2 - 1 := by
          apply Classical.byContradiction; intro hge
          have h1 := Nat.mul_le_mul_left g (show q / 2 - 1 ≤ (r + 1) / g by omega)
          have : (q / 2 - 1) * g = g * (q / 2 - 1) := Nat.mul_comm _ _
          omega
        have h1 := Nat.mul_le_mul_left (2 * g) (show (r + 1) / g + 1 ≤ q / 2 - 1 by omega)
        have : 2 * g * ((r + 1) / g + 1) = 2 * g * ((r + 1) / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        have hq2 : q = 2 * (q / 2) := by omega
        have : 2 * g * (q / 2) = m := by dsimp [m]; rw [hq2]; grind
        have h2 : 2 * g * (q / 2 - 1) ≤ 2 * g * (q / 2) := Nat.mul_le_mul_left (2 * g) (by omega)
        dsimp [h]; omega
      refine ⟨?_, ?_, ?_⟩
      · -- Nodup for `T_O3_even`
        dsimp [T_O3_even]
        have hnd0 : ([2 * (c + 1) * h]).Nodup := by simp
        have hnd1 : ((List.range (c' - 1)).map fun r => 2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g)).Nodup :=
          E34TwoAxis.nodup_range_map _ _ (fun a b ha hb heq => by
            have h1 := (hdiv_rem (2 * (c + a + 2)) _ (hrem1_lt a ha)).1
            have h2 := (hdiv_rem (2 * (c + b + 2)) _ (hrem1_lt b hb)).1
            rw [heq] at h1; omega)
        have hnd2 : (((List.range ((q / 2 - 1) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
            2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + g + (r + 1) % g)).Nodup := by
          apply E34OE.nodup_map_on
          · exact nodup_filter_local _ _ List.nodup_range
          · intro a ha b hb heq
            rw [List.mem_filter, List.mem_range] at ha hb
            have h1 := (hdiv_rem (2 * (c + a + 2)) _ (hrem2_lt a ha.1 (of_decide_eq_true ha.2))).1
            have h2 := (hdiv_rem (2 * (c + b + 2)) _ (hrem2_lt b hb.1 (of_decide_eq_true hb.2))).1
            rw [heq] at h1; omega
        have hd01 : ∀ x ∈ [2 * (c + 1) * h],
            x ∉ (List.range (c' - 1)).map fun r => 2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g) := by
          intro x hx0 hx1
          simp only [List.mem_singleton, List.mem_map, List.mem_range] at hx0 hx1
          subst hx0; obtain ⟨r, hr, heq⟩ := hx1
          have h0 := (hdiv_rem (2 * (c + 1)) 0 hh_pos).1
          have h1 := (hdiv_rem (2 * (c + r + 2)) _ (hrem1_lt r hr)).1
          rw [Nat.add_zero] at h0; rw [heq] at h1; omega
        have hd01_2 : ∀ x ∈ [2 * (c + 1) * h] ++
              (List.range (c' - 1)).map (fun r => 2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g)),
            x ∉ ((List.range ((q / 2 - 1) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
              2 * (c + r + 2) * h + (2 * g * ((r + 1) / g) + g + (r + 1) % g) := by
          intro x hx hx2
          simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter, List.mem_range] at hx hx2
          obtain ⟨b, ⟨hb1, hb2⟩, heq2⟩ := hx2
          have hb_mod := of_decide_eq_true hb2
          have h2q := (hdiv_rem (2 * (c + b + 2)) _ (hrem2_lt b hb1 hb_mod)).1
          have h2r := (hdiv_rem (2 * (c + b + 2)) _ (hrem2_lt b hb1 hb_mod)).2
          rcases hx with rfl | ⟨a, ha, rfl⟩
          · have h0 := (hdiv_rem (2 * (c + 1)) 0 hh_pos).1
            rw [Nat.add_zero] at h0; rw [heq2] at h2q; omega
          · have h1q := (hdiv_rem (2 * (c + a + 2)) _ (hrem1_lt a ha)).1
            have h1r := (hdiv_rem (2 * (c + a + 2)) _ (hrem1_lt a ha)).2
            rw [heq2] at h2q h2r
            have hab : a = b := by omega
            subst hab; omega
        exact nodup_append_local _ _ (nodup_append_local _ _ hnd0 hnd1 hd01) hnd2 hd01_2
      · -- Every `s ∈ T_O3_even` lies in `InOddSnakeOMinus`
        intro s hs
        dsimp [T_O3_even] at hs
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hs
        rcases hs with rfl | ⟨r, hr, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩
        · have hqr := hdiv_rem (2 * (c + 1)) 0 hh_pos
          rw [Nat.add_zero] at hqr
          rw [hqr.1, hqr.2]
          refine ⟨by omega, 0, 0, by omega, by omega, by omega, ?_, ?_⟩
          · rw [divisorSnakeA_right_even_q g q 0 hg hq0']; exact Nat.le_refl _
          · rw [divisorSnakeA_right_even_q g q 0 hg hq0']; omega
        · have hqr := hdiv_rem (2 * (c + r + 2)) _ (hrem1_lt r hr)
          rw [hqr.1, hqr.2]
          refine ⟨by omega, 0, r + 1, by omega, by omega, by omega, ?_, ?_⟩
          · rw [divisorSnakeA_right_even_q g q (r + 1) hg hq0']
            exact Nat.le_of_lt (divisorSnakeA_strict_mono g 0 (r + 1) hg (by omega))
          · rw [divisorSnakeA_right_even_q g q (r + 1) hg hq0']
            unfold divisorSnakeA; simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
        · have hrm := of_decide_eq_true hr2
          have hqr := hdiv_rem (2 * (c + r + 2)) _ (hrem2_lt r hr1 hrm)
          rw [hqr.1, hqr.2]
          have hlt_c' : (g - 1) + (r + 1) < c' := by
            have : (q / 2 - 1) * g + g = c' := by
              have e : (q / 2 - 1) + 1 = (q + 1) / 2 := by omega
              rw [hc_eq]; dsimp [c]; rw [← e, Nat.add_mul, Nat.one_mul]
            omega
          refine ⟨by omega, g - 1, (g - 1) + (r + 1), by omega, hlt_c', by omega, ?_, ?_⟩
          · rw [divisorSnakeA_right_even_q g q _ hg hq0']
            exact Nat.le_of_lt (divisorSnakeA_strict_mono g (g - 1) _ hg (by omega))
          · rw [divisorSnakeA_right_even_q g q _ hg hq0']
            have hdiff := divisorSnakeA_diff_cases g (g - 1) (r + 1) hg
            have hmod1 : (g - 1) % g = g - 1 := Nat.mod_eq_of_lt (by omega)
            rcases hdiff with ⟨hlt, _⟩ | ⟨_, _, hval⟩
            · rw [hmod1] at hlt; omega
            · exact hval.symm
      · -- Every `InOddSnakeOMinus` lies in `T_O3_even`
        intro r rem hrem ⟨i, j, hi, hj, hcr, hle_ab, hrem_eq⟩
        rw [divisorSnakeA_right_even_q g q j hg hq0'] at hle_ab hrem_eq
        have hij : i ≤ j := by
          apply Classical.byContradiction; intro hgt
          have := divisorSnakeA_strict_mono g j i hg (by omega); omega
        dsimp [T_O3_even]
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
        by_cases he : i = j
        · subst he; left
          have er : r = c + 1 := by omega
          rw [er, hrem_eq]; omega
        · let d := j - i
          have hd1 : 1 ≤ d := by dsimp [d]; omega
          have hijd : i + d = j := by dsimp [d]; omega
          have hdiff := divisorSnakeA_diff_cases g i d hg
          rw [hijd] at hdiff
          rcases hdiff with ⟨_, hval⟩ | ⟨hge_g, hdm1, hval⟩
          · right; left; refine ⟨d - 1, by dsimp [d]; omega, ?_⟩
            have e1 : d - 1 + 1 = d := by omega
            have e2 : c + (d - 1) + 2 = r := by dsimp [d]; omega
            rw [e1, e2, hrem_eq, hval]
          · right; right
            have hlt_blk : d - 1 < (q / 2 - 1) * g := by
              have hidm := Nat.div_add_mod i g
              have hddm := Nat.div_add_mod d g
              have hle_j : g * (i / g + d / g + 1) ≤ j := by
                have : g * (i / g + d / g + 1) = g * (i / g) + g * (d / g) + g := by grind
                omega
              have hlt_half : i / g + d / g + 1 < q / 2 := by
                apply Classical.byContradiction; intro hge'
                have h1 := Nat.mul_le_mul_left g (show q / 2 ≤ i / g + d / g + 1 by omega)
                have : c' = g * (q / 2) := by
                  rw [hc_eq]; dsimp [c]; rw [show (q + 1) / 2 = q / 2 by omega, Nat.mul_comm]
                omega
              have hi0 : 0 ≤ i / g := Nat.zero_le _
              have h1 : g * (d / g + 1) ≤ g * (q / 2 - 1) := Nat.mul_le_mul_left g (by omega)
              have : g * (d / g + 1) = g * (d / g) + g := by rw [Nat.mul_add, Nat.mul_one]
              have : (q / 2 - 1) * g = g * (q / 2 - 1) := Nat.mul_comm _ _
              have hmd : d % g < g := Nat.mod_lt d (by omega)
              omega
            refine ⟨d - 1, ⟨hlt_blk, decide_eq_true (by rwa [show d - 1 + 1 = d by omega])⟩, ?_⟩
            have e1 : d - 1 + 1 = d := by omega
            have e2 : c + (d - 1) + 2 = r := by dsimp [d]; omega
            rw [e1, e2, hrem_eq, hval]
    · simp only [hq1', show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
      have hc'_eq : c' = (q / 2) * g := by
        have e : (q + 1) / 2 + q / 2 = q := by omega
        have : c + (q / 2) * g = m := by dsimp [c, m]; rw [← Nat.add_mul, e, Nat.mul_comm]
        dsimp [c']; omega
      have hc_c' : c = c' + g := by
        have e : (q + 1) / 2 = q / 2 + 1 := by omega
        dsimp [c]; rw [e, Nat.add_mul, Nat.one_mul, hc'_eq]
      have hrem1_lt : ∀ r, r < c' → 2 * g * (r / g) + g + r % g < h := by
        intro r hr
        have hdm := Nat.div_add_mod r g
        have hmod : r % g < g := Nat.mod_lt r (by omega)
        have : 2 * g * (r / g) = 2 * (g * (r / g)) := Nat.mul_assoc 2 g _
        have : m = 2 * c' + g := by
          have hq2 : q = 2 * (q / 2) + 1 := by omega
          dsimp [m]; rw [hc'_eq]; conv => lhs; rw [hq2]
          grind
        dsimp [h]; omega
      have hrem2_lt : ∀ r, r < (q / 2) * g → 1 ≤ (r + 1) % g →
          2 * g * ((r + 1) / g) + (r + 1) % g < h := by
        intro r hr _
        have hdm := Nat.div_add_mod (r + 1) g
        have hmod : (r + 1) % g < g := Nat.mod_lt (r + 1) (by omega)
        have : 2 * g * ((r + 1) / g) = 2 * (g * ((r + 1) / g)) := Nat.mul_assoc 2 g _
        have : m = 2 * c' + g := by
          have hq2 : q = 2 * (q / 2) + 1 := by omega
          dsimp [m]; rw [hc'_eq]; conv => lhs; rw [hq2]
          grind
        dsimp [h]; omega
      refine ⟨?_, ?_, ?_⟩
      · -- Nodup for `T_O3_odd`
        dsimp [T_O3_odd]
        have hnd1 : ((List.range c').map fun r => 2 * (c + r + 1) * h + (2 * g * (r / g) + g + r % g)).Nodup :=
          E34TwoAxis.nodup_range_map _ _ (fun a b ha hb heq => by
            have h1 := (hdiv_rem (2 * (c + a + 1)) _ (hrem1_lt a ha)).1
            have h2 := (hdiv_rem (2 * (c + b + 1)) _ (hrem1_lt b hb)).1
            rw [heq] at h1; omega)
        have hnd2 : (((List.range ((q / 2) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
            2 * (c' + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g)).Nodup := by
          apply E34OE.nodup_map_on
          · exact nodup_filter_local _ _ List.nodup_range
          · intro a ha b hb heq
            rw [List.mem_filter, List.mem_range] at ha hb
            have h1 := (hdiv_rem (2 * (c' + a + 2)) _ (hrem2_lt a ha.1 (of_decide_eq_true ha.2))).1
            have h2 := (hdiv_rem (2 * (c' + b + 2)) _ (hrem2_lt b hb.1 (of_decide_eq_true hb.2))).1
            rw [heq] at h1; omega
        have hd12 : ∀ x ∈ (List.range c').map (fun r => 2 * (c + r + 1) * h + (2 * g * (r / g) + g + r % g)),
            x ∉ ((List.range ((q / 2) * g)).filter (fun r => decide (1 ≤ (r + 1) % g))).map fun r =>
              2 * (c' + r + 2) * h + (2 * g * ((r + 1) / g) + (r + 1) % g) := by
          intro x hx1 hx2
          simp only [List.mem_map, List.mem_filter, List.mem_range] at hx1 hx2
          obtain ⟨a, ha, rfl⟩ := hx1
          obtain ⟨b, ⟨hb1, hb2⟩, heq⟩ := hx2
          have hb_mod := of_decide_eq_true hb2
          have h1r := (hdiv_rem (2 * (c + a + 1)) _ (hrem1_lt a ha)).2
          have h2r := (hdiv_rem (2 * (c' + b + 2)) _ (hrem2_lt b hb1 hb_mod)).2
          rw [heq] at h2r
          have hma : a % g < g := Nat.mod_lt a (by omega)
          have hmb : (b + 1) % g < g := Nat.mod_lt (b + 1) (by omega)
          have hm1 : (2 * g * (a / g) + g + a % g - 1) % (2 * g) = g + a % g - 1 := by
            have e : 2 * g * (a / g) + g + a % g - 1 = 2 * g * (a / g) + (g + a % g - 1) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (2 * g * ((b + 1) / g) + (b + 1) % g - 1) % (2 * g) = (b + 1) % g - 1 := by
            have e : 2 * g * ((b + 1) / g) + (b + 1) % g - 1 = 2 * g * ((b + 1) / g) + ((b + 1) % g - 1) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hreq : 2 * g * (a / g) + g + a % g = 2 * g * ((b + 1) / g) + (b + 1) % g := by omega
          rw [hreq] at hm1; omega
        exact nodup_append_local _ _ hnd1 hnd2 hd12
      · -- Every `s ∈ T_O3_odd` lies in `InOddSnakeOMinus`
        intro s hs
        dsimp [T_O3_odd] at hs
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hs
        rcases hs with ⟨r, hr, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩
        · have hqr := hdiv_rem (2 * (c + r + 1)) _ (hrem1_lt r hr)
          rw [hqr.1, hqr.2]
          refine ⟨by omega, 0, r, by omega, hr, by omega, ?_, ?_⟩
          · rw [divisorSnakeA_right_odd_q g q r hg hq1']
            have : divisorSnakeA g 0 = 1 := by unfold divisorSnakeA; simp
            have := (divisorSnakeA_bounds m g r hg ⟨q, rfl⟩ (by omega)).1; omega
          · rw [divisorSnakeA_right_odd_q g q r hg hq1']
            unfold divisorSnakeA; simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]; omega
        · have hrm := of_decide_eq_true hr2
          have hqr := hdiv_rem (2 * (c' + r + 2)) _ (hrem2_lt r hr1 hrm)
          rw [hqr.1, hqr.2]
          refine ⟨by omega, g - 1, r, by omega, by have : g * q - (q + 1) / 2 * g = c' := rfl; rw [this, hc'_eq]; exact hr1, by omega, ?_, ?_⟩
          · rw [divisorSnakeA_right_odd_q g q r hg hq1']
            have hag : divisorSnakeA g (g - 1) = g := by
              unfold divisorSnakeA; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hag]; omega
          · rw [divisorSnakeA_right_odd_q g q r hg hq1']
            have hag : divisorSnakeA g (g - 1) = g := by
              unfold divisorSnakeA; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hag]
            have hmod_r : r % g < g - 1 := by
              have h1 := Nat.mod_lt r (by omega : 0 < g)
              by_cases he : r % g = g - 1
              · exfalso
                have hdm := Nat.div_add_mod r g
                have e : r + 1 = g * (r / g + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                rw [e, Nat.mul_mod_right] at hrm; omega
              · omega
            have hdm := Nat.div_add_mod r g
            have er1 : r + 1 = g * (r / g) + (r % g + 1) := by omega
            have hdiv1 : (r + 1) / g = r / g := by
              rw [er1, div_mul_add_eq g (r / g) (r % g + 1) (by omega)]
            have hmod1 : (r + 1) % g = r % g + 1 := by
              rw [er1, mod_mul_add_eq g (r / g) (r % g + 1) (by omega)]
            rw [hdiv1, hmod1]; unfold divisorSnakeA; omega
      · -- Every `InOddSnakeOMinus` lies in `T_O3_odd`
        intro r rem hrem ⟨i, j, hi, hj, hcr, hle_ab, hrem_eq⟩
        rw [divisorSnakeA_right_odd_q g q j hg hq1'] at hle_ab hrem_eq
        have hig_le : i / g ≤ j / g := by
          apply Classical.byContradiction; intro hgt
          have h1 := Nat.mul_le_mul_left (2 * g) (show j / g + 1 ≤ i / g by omega)
          have : 2 * g * (j / g + 1) = 2 * g * (j / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          have hmj : j % g < g := Nat.mod_lt j (by omega)
          unfold divisorSnakeA at hle_ab; omega
        have hi_lt_jg : i < j + g := by
          have h1 := Nat.mul_le_mul_left g hig_le
          have hdmi := Nat.div_add_mod i g; have hdmj := Nat.div_add_mod j g
          have hmi : i % g < g := Nat.mod_lt i (by omega)
          omega
        let r0 := j + g - i
        have hr0_1 : 1 ≤ r0 := by dsimp [r0]; omega
        have hir0 : i + r0 = j + g := by dsimp [r0]; omega
        have ha_jg : divisorSnakeA g (j + g) = divisorSnakeA g j + 2 * g := by
          unfold divisorSnakeA
          have e : j + g = g * 1 + j := by omega
          rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
          have : 2 * g * (1 + j / g) = 2 * g * (j / g) + 2 * g := by grind
          omega
        have hdiff := divisorSnakeA_diff_cases g i r0 hg
        rw [hir0, ha_jg] at hdiff
        have hmod_r0 : r0 % g < g := Nat.mod_lt r0 (by omega)
        have hdm_r0 : r0 = g * (r0 / g) + r0 % g := (Nat.div_add_mod r0 g).symm
        dsimp [T_O3_odd]
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
        rcases hdiff with ⟨_, hval⟩ | ⟨hge_g, hr0m1, hval⟩
        · left
          have hr0g_pos : 1 ≤ r0 / g := by
            by_cases hz : r0 / g = 0
            · rw [hz, Nat.mul_zero, Nat.zero_add] at hval; omega
            · have := Nat.zero_le (r0 / g); omega
          have hr0_ge_g : g ≤ r0 := by have := Nat.mul_le_mul_left g hr0g_pos; omega
          refine ⟨r0 - g, by dsimp [r0]; omega, ?_⟩
          have e1 : c + (r0 - g) + 1 = r := by dsimp [r0]; omega
          have erg : r0 - g = g * (r0 / g - 1) + r0 % g := by
            have : g * (r0 / g) = g * (r0 / g - 1) + g := by
              have e : (r0 / g - 1) + 1 = r0 / g := by omega
              calc g * (r0 / g) = g * ((r0 / g - 1) + 1) := by rw [e]
                _ = g * (r0 / g - 1) + g := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have hd_rg : (r0 - g) / g = r0 / g - 1 := by
            rw [erg, div_mul_add_eq g (r0 / g - 1) (r0 % g) hmod_r0]
          have hm_rg : (r0 - g) % g = r0 % g := by
            rw [erg, mod_mul_add_eq g (r0 / g - 1) (r0 % g) hmod_r0]
          have h2g : 2 * g * (r0 / g) = 2 * g * (r0 / g - 1) + 2 * g := by
            have e : (r0 / g - 1) + 1 = r0 / g := by omega
            calc 2 * g * (r0 / g) = 2 * g * ((r0 / g - 1) + 1) := by rw [e]
              _ = 2 * g * (r0 / g - 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          rw [e1, hd_rg, hm_rg]; omega
        · right
          have hr0_le_c' : r0 ≤ (q / 2) * g := by
            have hidm := Nat.div_add_mod i g
            have hle_jg : g * (i / g + r0 / g + 1) ≤ j + g := by
              have : g * (i / g + r0 / g + 1) = g * (i / g) + g * (r0 / g) + g := by grind
              omega
            have hlt_q : i / g + r0 / g + 1 < (q + 1) / 2 := by
              apply Classical.byContradiction; intro hge'
              have h1 := Nat.mul_le_mul_left g (show (q + 1) / 2 ≤ i / g + r0 / g + 1 by omega)
              have : c = g * ((q + 1) / 2) := Nat.mul_comm _ _
              omega
            have hi0 : 0 ≤ i / g := Nat.zero_le _
            have hq_step : (q + 1) / 2 = q / 2 + 1 := by omega
            have h1 : g * (r0 / g + 1) ≤ g * (q / 2) := Nat.mul_le_mul_left g (by omega)
            have : g * (r0 / g + 1) = g * (r0 / g) + g := by rw [Nat.mul_add, Nat.mul_one]
            have : (q / 2) * g = g * (q / 2) := Nat.mul_comm _ _
            omega
          refine ⟨r0 - 1, ⟨by omega, decide_eq_true (by rwa [show r0 - 1 + 1 = r0 by omega])⟩, ?_⟩
          have e1 : r0 - 1 + 1 = r0 := by omega
          have e2 : c' + (r0 - 1) + 2 = r := by dsimp [r0]; omega
          rw [e1, e2]; omega
  -- Nodup of `T_odd`
  have hTodd_nd : T_odd.Nodup := by
    have hnd_L0R1 : T_L0R1.Nodup := E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
      have := Nat.eq_of_mul_eq_mul_right hh_pos heq; omega)
    have hnd_L1L0 : T_L1L0.Nodup := hfm_nd c _
      (fun k hk => E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
        have hak := ha_bd k hk
        have h1 := (hdiv_rem (2 * a + 1) (h - divisorSnakeA g k) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * b + 1) (h - divisorSnakeA g k) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun k1 k2 hk1 hk2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have hak1 := ha_bd k1 hk1; have hak2 := ha_bd k2 hk2
        have h1 := (hdiv_rem (2 * a + 1) (h - divisorSnakeA g k1) (by dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * b + 1) (h - divisorSnakeA g k2) (by dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (ha_inj k1 k2 hk1 hk2 (by dsimp [h] at *; omega)))
    have hnd_R1R0 : T_R1R0.Nodup := hfm_nd c' _
      (fun j hj => E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
        have hbj := hb_bd j hj
        have h1 := (hdiv_rem (2 * a + 1) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * b + 1) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun j1 j2 hj1 hj2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have h1 := (hdiv_rem (2 * a + 1) (divisorSnakeA g (c + j1) - m) (by have := hb_bd j1 hj1; dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * b + 1) (divisorSnakeA g (c + j2) - m) (by have := hb_bd j2 hj2; dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (hb_inj j1 j2 hj1 hj2 (by omega)))
    have hd_oddQ1 : ∀ x ∈ T_L0R1, x ∉ T_L1L0 := by
      intro x hx1 hx2
      simp only [T_L0R1, T_L1L0, List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨k, hk, b, _, heq⟩ := hx2
      have hak := ha_bd k hk
      have h1 := (hdiv_rem (2 * a + 1) 0 hh_pos).2
      have h2 := (hdiv_rem (2 * b + 1) (h - divisorSnakeA g k) (by dsimp [h]; omega)).2
      rw [Nat.add_zero] at h1; rw [← heq] at h1; dsimp [h] at *; omega
    have hd_oddQ2 : ∀ x ∈ T_L0R1 ++ T_L1L0, x ∉ T_R1R0 := by
      intro x hx1 hx2
      simp only [T_L0R1, T_L1L0, T_R1R0, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨j, hj, b, _, heq2⟩ := hx2
      have hbj := hb_bd j hj
      have h2 := (hdiv_rem (2 * b + 1) (divisorSnakeA g (c + j) - m) (by dsimp [h]; omega)).2
      rcases hx1 with ⟨a, _, rfl⟩ | ⟨k, hk, a, _, rfl⟩
      · have h1 := (hdiv_rem (2 * a + 1) 0 hh_pos).2
        rw [Nat.add_zero] at h1; rw [heq2] at h2; omega
      · have hak := ha_bd k hk
        have h1 := (hdiv_rem (2 * a + 1) (h - divisorSnakeA g k) (by dsimp [h]; omega)).2
        rw [heq2] at h2; exact hb_disj_href j k hj hk (by omega)
    have hnd_oddQ : T_oddQ.Nodup :=
      nodup_append_local _ _ (nodup_append_local _ _ hnd_L0R1 hnd_L1L0 hd_oddQ1) hnd_R1R0 hd_oddQ2
    have hnd_O1 : T_O1.Nodup := hfm_nd c _
      (fun k hk => E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
        have hak := ha_bd k hk
        have h1 := (hdiv_rem (2 * a) (divisorSnakeA g k) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * b) (divisorSnakeA g k) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun k1 k2 hk1 hk2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have h1 := (hdiv_rem (2 * a) (divisorSnakeA g k1) (by have := ha_bd k1 hk1; dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * b) (divisorSnakeA g k2) (by have := ha_bd k2 hk2; dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (ha_inj k1 k2 hk1 hk2 (by omega)))
    have hnd_O2 : T_O2.Nodup := hfm_nd c' _
      (fun j hj => E34TwoAxis.nodup_range_map _ _ (fun a b _ _ heq => by
        have hbj := hb_bd j hj
        have h1 := (hdiv_rem (2 * a) (h - (divisorSnakeA g (c + j) - m)) (by dsimp [h]; omega)).1
        have h2 := (hdiv_rem (2 * b) (h - (divisorSnakeA g (c + j) - m)) (by dsimp [h]; omega)).1
        rw [heq] at h1; omega))
      (fun j1 j2 hj1 hj2 hne x hx1 hx2 => by
        simp only [List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, heq⟩ := hx2
        have hbj1 := hb_bd j1 hj1; have hbj2 := hb_bd j2 hj2
        have h1 := (hdiv_rem (2 * a) (h - (divisorSnakeA g (c + j1) - m)) (by dsimp [h]; omega)).2
        have h2 := (hdiv_rem (2 * b) (h - (divisorSnakeA g (c + j2) - m)) (by dsimp [h]; omega)).2
        rw [← heq] at h1; exact hne (hb_inj j1 j2 hj1 hj2 (by dsimp [h] at *; omega)))
    have hd_O12 : ∀ x ∈ T_O1, x ∉ T_O2 := by
      intro x hx1 hx2
      simp only [T_O1, T_O2, List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨k, hk, a, _, rfl⟩ := hx1; obtain ⟨j, hj, b, _, heq⟩ := hx2
      have hak := ha_bd k hk; have hbj := hb_bd j hj
      have h1 := (hdiv_rem (2 * a) (divisorSnakeA g k) (by dsimp [h]; omega)).2
      have h2 := (hdiv_rem (2 * b) (h - (divisorSnakeA g (c + j) - m)) (by dsimp [h]; omega)).2
      rw [← heq] at h1; exact ha_disj_hbref k j hk hj (by omega)
    have hd_O12_3 : ∀ x ∈ T_O1 ++ T_O2, x ∉ T_O3 := by
      intro x hx1 hx3
      have ⟨_, hM⟩ := hTO3_props.2.1 x hx3
      have hO : InOddSnakeOPlus g q (x / h / 2) (x % h) := by
        simp only [T_O1, T_O2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx1
        rcases hx1 with ⟨k, hk, r, hr, rfl⟩ | ⟨j, hj, r, hr, rfl⟩
        · have hak := ha_bd k hk
          have hqr := hdiv_rem (2 * r) (divisorSnakeA g k) (by dsimp [h]; omega)
          rw [hqr.1, hqr.2, show 2 * r / 2 = r by omega]
          exact Or.inl ⟨k, by omega, hk, rfl⟩
        · have hbj := hb_bd j hj
          have hqr := hdiv_rem (2 * r) (h - (divisorSnakeA g (c + j) - m)) (by dsimp [h]; omega)
          rw [hqr.1, hqr.2, show 2 * r / 2 = r by omega]
          exact Or.inr ⟨j, by omega, rfl⟩
      exact oddDivisorSnake_disj_OPlus_OMinus g q (x / h / 2) (x % h) hg hq hO hM
    have hnd_evenQ : T_evenQ.Nodup :=
      nodup_append_local _ _ (nodup_append_local _ _ hnd_O1 hnd_O2 hd_O12) hTO3_props.1 hd_O12_3
    have hd_QE : ∀ x ∈ T_oddQ, x ∉ T_evenQ := by
      intro x hx1 hx2
      have hq1 : (x / h) % 2 = 1 := by
        simp only [T_oddQ, T_L0R1, T_L1L0, T_R1R0, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx1
        rcases hx1 with (⟨r, _, rfl⟩ | ⟨k, hk, r, _, rfl⟩) | ⟨j, hj, r, _, rfl⟩
        · have h1 := (hdiv_rem (2 * r + 1) 0 hh_pos).1; rw [Nat.add_zero] at h1; omega
        · have h1 := (hdiv_rem (2 * r + 1) (h - divisorSnakeA g k) (by have := ha_bd k hk; dsimp [h]; omega)).1; omega
        · have h1 := (hdiv_rem (2 * r + 1) (divisorSnakeA g (c + j) - m) (by have := hb_bd j hj; dsimp [h]; omega)).1; omega
      have hq2 : (x / h) % 2 = 0 := by
        simp only [T_evenQ, List.mem_append] at hx2
        rcases hx2 with (hxO1 | hxO2) | hxO3
        · simp only [T_O1, List.mem_flatMap, List.mem_map, List.mem_range] at hxO1
          obtain ⟨k, hk, r, _, rfl⟩ := hxO1
          have h1 := (hdiv_rem (2 * r) (divisorSnakeA g k) (by have := ha_bd k hk; dsimp [h]; omega)).1; omega
        · simp only [T_O2, List.mem_flatMap, List.mem_map, List.mem_range] at hxO2
          obtain ⟨j, hj, r, _, rfl⟩ := hxO2
          have h1 := (hdiv_rem (2 * r) (h - (divisorSnakeA g (c + j) - m)) (by have := hb_bd j hj; dsimp [h]; omega)).1; omega
        · exact (hTO3_props.2.1 x hxO3).1
      omega
    exact nodup_append_local _ _ hnd_oddQ hnd_evenQ hd_QE
  have hodd_iff : ∀ s, s ∈ oddLenRuns (2 * m + 1) (oddDivisorSnake m g) ↔ s ∈ T_odd := by
    intro s; rw [mem_oddLenRuns_iff_local]
    constructor
    · rintro ⟨u, d, hu, hd, hdm, rfl⟩
      dsimp [T_odd, T_oddQ, T_evenQ]
      rcases oddDivisorSnake_odd_run_form g q u d hg hq hu hd hdm with
        ⟨rem, _, hs_eq, hcases⟩ | ⟨rem, _, _, hs_eq, hcases⟩ | ⟨rem, hrem_le, hs_eq, hM'⟩
      · rw [List.mem_append]; left
        simp only [T_L0R1, T_L1L0, T_R1R0, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        rcases hcases with ⟨rfl, hrm⟩ | ⟨k, hkr, rfl⟩ | ⟨j, hrj, hjc', rfl⟩
        · left; left; exact ⟨d / 2, by omega, by dsimp [h, m]; rw [hs_eq]; exact (Nat.add_zero _).symm⟩
        · left; right; exact ⟨k, by omega, d / 2, by omega, by dsimp [h, m]; exact hs_eq.symm⟩
        · right; exact ⟨j, hjc', d / 2, by omega, by dsimp [h, m, c]; exact hs_eq.symm⟩
      · rw [List.mem_append]; right; rw [List.mem_append]; left
        simp only [T_O1, T_O2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        rcases hcases with ⟨k, hrk, hkc, rfl⟩ | ⟨j, hjr, rfl⟩
        · left; exact ⟨k, hkc, d / 2, by omega, by dsimp [h, m]; exact hs_eq.symm⟩
        · right; exact ⟨j, by omega, d / 2, by omega, by dsimp [h, m, c]; exact hs_eq.symm⟩
      · rw [List.mem_append]; right; rw [List.mem_append]; right
        rw [hs_eq]
        obtain ⟨i, j, hi, hj, hcj, hle, rfl⟩ := hM'
        exact hTO3_props.2.2 (d / 2 + 1) _ hrem_le ⟨i, j, hi, hj, by omega, hle, rfl⟩
    · intro hs
      dsimp [T_odd, T_oddQ, T_evenQ] at hs
      rcases List.mem_append.mp hs with hQ | hE
      · simp only [T_L0R1, T_L1L0, T_R1R0, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hQ
        rcases hQ with (⟨r, hr, rfl⟩ | ⟨k, hk, r, hr, rfl⟩) | ⟨j, hj, r, hr, rfl⟩
        · -- `(L0, R1)`: if `r ≤ c`, `u = 2 * (c - r)`; else `u = 0`!
          by_cases hrc : r ≤ c
          · refine ⟨2 * (c - r), 2 * r, by omega, by omega, by omega, ?_⟩
            have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * (c - r)) (2 * r)
            have e : 2 * (c - r) + (2 * r + 1) = 2 * c + 1 := by omega
            rw [e] at hseg; dsimp [m] at hseg
            rw [oddDivisorSnake_prefix_L0 g q (c - r) hg hq (by omega),
                oddDivisorSnake_prefix_R1 g q c hg hq (Nat.le_refl c) hc_le] at hseg
            have hm : (2 * c + 1) * h = 2 * (c - r) * h + (2 * r + 1) * h := by
              have : 2 * c + 1 = 2 * (c - r) + (2 * r + 1) := by omega
              rw [this, Nat.add_mul]
            dsimp [h, m] at hm ⊢; omega
          · refine ⟨0, 2 * r, by omega, by omega, by omega, ?_⟩
            have hseg := E34OE.seg_eq (oddDivisorSnake m g) 0 (2 * r)
            have hz : rangeSum (oddDivisorSnake m g) 0 0 = 0 := rfl
            rw [hz, Nat.zero_add, Nat.zero_add] at hseg
            rw [← hseg]; exact (oddDivisorSnake_prefix_R1 g q r hg hq (by omega) (by omega)).symm
        · -- `(L1, L0)`: `u = 2 * k + 1`, `d = 2 * r`
          refine ⟨2 * k + 1, 2 * r, by omega, by omega, by omega, ?_⟩
          have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * k + 1) (2 * r)
          have e : 2 * k + 1 + (2 * r + 1) = 2 * (k + r + 1) := by omega
          rw [e] at hseg; dsimp [m] at hseg
          rw [oddDivisorSnake_prefix_L1 g q k hg hq hk,
              oddDivisorSnake_prefix_L0 g q (k + r + 1) hg hq (by omega)] at hseg
          have hak := ha_bd k hk
          have hm : 2 * (k + r + 1) * h = 2 * k * h + (2 * r + 1) * h + h := by
            have : 2 * (k + r + 1) = 2 * k + (2 * r + 1) + 1 := by omega
            rw [this]; grind
          dsimp [h, m] at hm ⊢; omega
        · -- `(R1, R0)`: `u = 2 * (c + j - r) + 1`, `d = 2 * r`
          refine ⟨2 * (c + j - r) + 1, 2 * r, by dsimp [c', m] at *; omega, by dsimp [c', m] at *; omega, by omega, ?_⟩
          have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * (c + j - r) + 1) (2 * r)
          have e : 2 * (c + j - r) + 1 + (2 * r + 1) = 2 * (c + j) + 2 := by omega
          rw [e] at hseg; dsimp [m] at hseg
          rw [oddDivisorSnake_prefix_R1 g q (c + j - r) hg hq (by omega) (by dsimp [c', m] at *; omega),
              oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by dsimp [c', m] at *; omega)] at hseg
          have hm : (2 * (c + j) + 2) * h = (2 * (c + j - r) + 1) * h + (2 * r + 1) * h := by
            have : 2 * (c + j) + 2 = (2 * (c + j - r) + 1) + (2 * r + 1) := by omega
            rw [this, Nat.add_mul]
          dsimp [h, m] at hm ⊢; omega
      · rcases List.mem_append.mp hE with hO12 | hO3
        · simp only [T_O1, T_O2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hO12
          rcases hO12 with ⟨k, hk, r, hr, rfl⟩ | ⟨j, hj, r, hr, rfl⟩
          · -- `(L0, L1)`: `u = 2 * (k - r)`, `d = 2 * r`
            refine ⟨2 * (k - r), 2 * r, by omega, by omega, by omega, ?_⟩
            have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * (k - r)) (2 * r)
            have e : 2 * (k - r) + (2 * r + 1) = 2 * k + 1 := by omega
            rw [e] at hseg; dsimp [m] at hseg
            rw [oddDivisorSnake_prefix_L0 g q (k - r) hg hq (by omega),
                oddDivisorSnake_prefix_L1 g q k hg hq hk] at hseg
            have hm : 2 * k * h = 2 * (k - r) * h + 2 * r * h := by
              have : 2 * k = 2 * (k - r) + 2 * r := by omega
              rw [this, Nat.add_mul]
            dsimp [h, m] at hm ⊢; omega
          · -- `(R0, R1)`: `u = 2 * (c + j) + 2`, `d = 2 * r`
            refine ⟨2 * (c + j) + 2, 2 * r, by dsimp [c', m] at *; omega, by dsimp [c', m] at *; omega, by omega, ?_⟩
            have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * (c + j) + 2) (2 * r)
            have e : 2 * (c + j) + 2 + (2 * r + 1) = 2 * (c + j + r + 1) + 1 := by omega
            rw [e] at hseg; dsimp [m] at hseg
            rw [oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by dsimp [c', m] at *; omega),
                oddDivisorSnake_prefix_R1 g q (c + j + r + 1) hg hq (by omega) (by dsimp [c', m] at *; omega)] at hseg
            have hbj := hb_bd j hj
            have hm : (2 * (c + j + r + 1) + 1) * h = (2 * (c + j) + 2) * h + 2 * r * h + h := by
              have : 2 * (c + j + r + 1) + 1 = (2 * (c + j) + 2) + 2 * r + 1 := by omega
              rw [this]; grind
            dsimp [h, m] at hm ⊢; omega
        · -- `(L1, R0)` with `a i ≤ b j`
          have ⟨hpar, ⟨i, j, hi, hj, hcr, hle_ab, hrem_eq⟩⟩ := hTO3_props.2.1 s hO3
          have hdm_s : s = 2 * (s / h / 2) * h + s % h := by
            have h1 := Nat.div_add_mod s h
            have h2 : s / h = 2 * (s / h / 2) := by omega
            rw [h2, Nat.mul_comm] at h1; exact h1.symm
          have hr_pos : 1 ≤ s / h / 2 := by omega
          let r := s / h / 2 - 1
          refine ⟨2 * i + 1, 2 * r, by omega, by dsimp [r, c', m] at *; omega, by omega, ?_⟩
          have hseg := E34OE.seg_eq (oddDivisorSnake m g) (2 * i + 1) (2 * r)
          have e : 2 * i + 1 + (2 * r + 1) = 2 * (c + j) + 2 := by dsimp [r]; omega
          rw [e] at hseg; dsimp [m] at hseg
          rw [oddDivisorSnake_prefix_L1 g q i hg hq hi,
              oddDivisorSnake_prefix_R0 g q (c + j) hg hq (by omega) (by dsimp [c', m] at *; omega)] at hseg
          have hm : (2 * (c + j) + 2) * h = 2 * i * h + 2 * (s / h / 2) * h := by
            have : 2 * (c + j) + 2 = 2 * i + 2 * (s / h / 2) := by omega
            rw [this, Nat.add_mul]
          dsimp [c, h, m] at hseg hm hdm_s hrem_eq hle_ab ⊢; omega
  have hodd_len : (oddLenRuns (2 * m + 1) (oddDivisorSnake m g)).eraseDups.length =
      c * c + c' * c' + 2 * m + c' + 1 + (g - 1) * ((q - 1) / 2) := by
    have h1 := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _)
      (fun x hx => (hodd_iff x).mp (List.mem_eraseDups.mp hx))
    have h2 := E34OE.length_le_of_nodup_subset hTodd_nd
      (fun x hx => List.mem_eraseDups.mpr ((hodd_iff x).mpr hx))
    omega
  -- =========================================================================
  -- PART 3: TOTAL `distinctSumCount = |R_o| + |R_e|`
  -- =========================================================================
  have hpos_odd : ∀ i, i < 2 * m + 1 → 1 ≤ oddDivisorSnake m g i :=
    fun i hi => (oddDivisorSnake_isPerm m g hg ⟨q, rfl⟩).1 i hi |>.1
  have hie := distinctSumCount_eq_odd_plus_even_sub_overlap (2 * m + 1) (oddDivisorSnake m g) hpos_odd
  have hI0 := oddDivisorSnake_oddEvenOverlap_zero m g hg ⟨q, rfl⟩
  rw [hdiv_gq]
  refine ⟨hodd_len, heven_len, ?_⟩
  have hsq : c * c + c' * c' + 2 * c * c' = m * m := by
    have : c + c' = m := by dsimp [c']; omega
    rw [← this]; grind
  dsimp [m, c, c'] at hodd_len heven_len hsq hie hI0 ⊢
  omega

/-- Standalone two-gap rigidity lemma: any strictly increasing sequence `a : Nat → Nat` on `0 .. m - 1`
    with `a 0 = 1`, `a k ∈ [1, 2m]`, complementary partition (`a_i + a_j ≠ 2m + 1`, covering one of
    each `{v, 2m + 1 - v}`), and consecutive gaps in `{1, 2m + 1 - a (m - 1)}` MUST equal
    `divisorSnakeA g` for some `g ∣ m` (`1 ≤ g`). -/
private theorem divisorSnakeA_of_two_gap (m : Nat) (hm : 1 ≤ m) (a : Nat → Nat)
    (ha0 : a 0 = 1)
    (ha_mono : ∀ i j, i < j → j < m → a i < a j)
    (ha_bd : ∀ k, k < m → 1 ≤ a k ∧ a k ≤ 2 * m)
    (ha_disj : ∀ i j, i < m → j < m → a i + a j ≠ 2 * m + 1)
    (hpart : ∀ v, 1 ≤ v → v ≤ 2 * m → (∃ k, k < m ∧ a k = v) ∨ (∃ k, k < m ∧ a k = 2 * m + 1 - v))
    (hgap : ∀ i, i + 1 < m → a (i + 1) - a i = 1 ∨ a (i + 1) - a i = 2 * m + 1 - a (m - 1)) :
    ∃ g, 1 ≤ g ∧ g ∣ m ∧ ∀ k, k < m → a k = divisorSnakeA g k := by
  let D := 2 * m + 1 - a (m - 1)
  by_cases hall1 : ∀ k, k < m → a k = k + 1
  · refine ⟨m, hm, Nat.dvd_refl m, fun k hk => ?_⟩
    unfold divisorSnakeA
    rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.mul_zero, Nat.zero_add]
    exact hall1 k hk
  · have hex_g : ∃ g, 1 ≤ g ∧ g < m ∧ (∀ k, k < g → a k = k + 1) ∧ a g ≠ g + 1 := by
      have hgen : ∀ r, r ≤ m → (∃ k, k < r ∧ a k ≠ k + 1) →
          ∃ g, g < r ∧ (∀ k, k < g → a k = k + 1) ∧ a g ≠ g + 1 := by
        intro r; induction r with
        | zero => intro _ ⟨k, hk, _⟩; omega
        | succ r ih =>
          intro hr hex
          by_cases hpre : ∃ k, k < r ∧ a k ≠ k + 1
          · obtain ⟨g, hgr, h1, h2⟩ := ih (by omega) hpre
            exact ⟨g, by omega, h1, h2⟩
          · obtain ⟨k, hkr, hne⟩ := hex
            have hkr_eq : k = r := by
              apply Classical.byContradiction; intro hk'
              exact hpre ⟨k, by omega, hne⟩
            subst hkr_eq
            refine ⟨k, by omega, fun j hj => ?_, hne⟩
            apply Classical.byContradiction; intro hne'
            exact hpre ⟨j, hj, hne'⟩
      have hex0 : ∃ k, k < m ∧ a k ≠ k + 1 :=
        Classical.byContradiction fun h => hall1 fun k hk =>
          Classical.byContradiction fun hne => h ⟨k, hk, hne⟩
      obtain ⟨g, hgm, hpre, hne⟩ := hgen m (Nat.le_refl m) hex0
      have hg1 : 1 ≤ g := by
        by_cases hg0 : g = 0
        · subst hg0; exfalso; exact hne ha0
        · omega
      exact ⟨g, hg1, hgm, hpre, hne⟩
    obtain ⟨g, hg1, hgm, hpre, hg_ne⟩ := hex_g
    have hg_gt : g + 1 < a g := by
      have h1 := ha_mono (g - 1) g (by omega) hgm
      have hprev := hpre (g - 1) (by omega)
      omega
    have hnot_gp1 : ∀ k, k < m → a k ≠ g + 1 := by
      intro k hkm
      by_cases hkg : k < g
      · have := hpre k hkg; omega
      · by_cases hke : k = g
        · subst hke; omega
        · have := ha_mono g k (by omega) hkm; omega
    have hD_le : D ≤ g + 1 := by
      rcases hpart (g + 1) (by omega) (by omega) with ⟨k, hkm, hkeq⟩ | ⟨k, hkm, hkeq⟩
      · exact absurd hkeq (hnot_gp1 k hkm)
      · have hle : a k ≤ a (m - 1) := by
          by_cases he : k = m - 1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
        dsimp [D]; omega
    have hD_ge : g + 1 ≤ D := by
      apply Classical.byContradiction; intro hlt
      have hD_pos : 1 ≤ D := by have := ha_bd (m - 1) (by omega); dsimp [D]; omega
      have hprev := hpre (D - 1) (by omega)
      have hdis := ha_disj (D - 1) (m - 1) (by omega) (by omega)
      dsimp [D] at hdis hprev; omega
    have hD_eq : D = g + 1 := by omega
    have ham1_eq : a (m - 1) = 2 * m - g := by
      have := ha_bd (m - 1) (by omega); dsimp [D] at hD_eq; omega
    let inA : Nat → Prop := fun x => ∃ k, k < m ∧ a k = x
    have hinA_iff : ∀ x, 1 ≤ x → x ≤ 2 * m → (inA x ↔ ¬ inA (2 * m + 1 - x)) := by
      intro x hx1 hx2
      constructor
      · rintro ⟨k, hkm, hkeq⟩ ⟨j, hjm, hjeq⟩
        exact ha_disj k j hkm hjm (by omega)
      · intro hnot
        rcases hpart x hx1 hx2 with h1 | h2
        · exact h1
        · exact absurd h2 hnot
    have hnot2m : ¬ inA (2 * m) := fun ⟨k, hkm, hkeq⟩ => by
      have hle : a k ≤ a (m - 1) := by
        by_cases he : k = m - 1
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
      omega
    have hgap_block : ∀ x, 1 ≤ x → x < 2 * m → inA x → ¬ inA (x + 1) →
        (∀ t, 1 ≤ t → t ≤ g → x + t ≤ 2 * m ∧ ¬ inA (x + t)) ∧
        (x + g + 1 ≤ 2 * m → inA (x + g + 1)) := by
      intro x hx1 hx2 ⟨i, him, hix⟩ hnot1
      by_cases hilast : i = m - 1
      · have hx_eq : x = 2 * m - g := by subst hilast; omega
        refine ⟨fun t ht1 htg => ⟨by omega, fun ⟨k, hkm, hkeq⟩ => ?_⟩, fun hle => by omega⟩
        have hle : a k ≤ a (m - 1) := by
          by_cases he : k = m - 1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
        omega
      · have hne1 : a (i + 1) - a i ≠ 1 := fun h1 => hnot1 ⟨i + 1, by omega, by omega⟩
        have hstep : a (i + 1) = x + g + 1 := by
          rcases hgap i (by omega) with h1 | h2
          · exact absurd h1 hne1
          · have := ha_mono i (i + 1) (by omega) (by omega); dsimp [D] at hD_eq; omega
        have hbd_next := ha_bd (i + 1) (by omega)
        refine ⟨fun t ht1 htg => ⟨by omega, fun ⟨k, hkm, hkeq⟩ => ?_⟩, fun _ => ⟨i + 1, by omega, hstep⟩⟩
        by_cases hki : k ≤ i
        · have hle : a k ≤ a i := by
            by_cases he : k = i
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (ha_mono k i (by omega) (by omega))
          omega
        · have hge : a (i + 1) ≤ a k := by
            by_cases he : i + 1 = k
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (ha_mono (i + 1) k (by omega) hkm)
          omega
    have hrun_block : ∀ x, 1 ≤ x → x < 2 * m → ¬ inA x → inA (x + 1) →
        (∀ t, 1 ≤ t → t ≤ g → x + t ≤ 2 * m ∧ inA (x + t)) ∧
        (x + g + 1 ≤ 2 * m → ¬ inA (x + g + 1)) := by
      intro x hx1 hx2 hnotx hinx1
      have hex_z : ∃ z, x + 1 ≤ z ∧ z < 2 * m ∧ (∀ u, x + 1 ≤ u → u ≤ z → inA u) ∧ ¬ inA (z + 1) := by
        have hgen : ∀ rem r, 2 * m - (x + 1 + r) = rem → 1 ≤ r → x + 1 + r ≤ 2 * m →
            (∀ u, x + 1 ≤ u → u < x + 1 + r → inA u) →
            ∃ z, x + 1 ≤ z ∧ z < 2 * m ∧ (∀ u, x + 1 ≤ u → u ≤ z → inA u) ∧ ¬ inA (z + 1) := by
          intro rem; induction rem with
          | zero =>
            intro r hd hr1 hle hall
            have he : x + 1 + r = 2 * m := by omega
            refine ⟨2 * m - 1, by omega, by omega, fun u hu1 hu2 => hall u hu1 (by omega), ?_⟩
            rwa [show 2 * m - 1 + 1 = 2 * m by omega]
          | succ rem ih =>
            intro r hd hr1 hle hall
            by_cases hnext : inA (x + 1 + r)
            · exact ih (r + 1) (by omega) (by omega) (by omega) (fun u hu1 hu2 => by
                by_cases he : u = x + 1 + r
                · subst he; exact hnext
                · exact hall u hu1 (by omega))
            · refine ⟨x + r, by omega, by omega, fun u hu1 hu2 => hall u hu1 (by omega), ?_⟩
              rwa [show x + r + 1 = x + 1 + r by omega]
        by_cases hx1_eq : x + 1 = 2 * m
        · exfalso; rw [hx1_eq] at hinx1; exact hnot2m hinx1
        · exact hgen (2 * m - (x + 2)) 1 (by omega) (by omega) (by omega)
            (fun u hu1 hu2 => by rw [show u = x + 1 by omega]; exact hinx1)
      obtain ⟨z, hxz, hz2m, hrun_z, hnot_z1⟩ := hex_z
      let y := 2 * m - z
      have hy1 : 1 ≤ y := by omega
      have hy2m : y < 2 * m := by omega
      have hy_in : inA y := (hinA_iff y hy1 (by omega)).mpr (by rwa [show 2 * m + 1 - y = z + 1 by dsimp [y]; omega])
      have hy1_not : ¬ inA (y + 1) := fun h =>
        ((hinA_iff (y + 1) (by omega) (by omega)).mp h)
          (by rw [show 2 * m + 1 - (y + 1) = z by dsimp [y]; omega]; exact hrun_z z hxz (Nat.le_refl z))
      have ⟨hgb1, hgb2⟩ := hgap_block y hy1 hy2m hy_in hy1_not
      have hy_g_le : y + g ≤ 2 * m := (hgb1 g (by omega) (Nat.le_refl g)).1
      have hz_le_xg : z ≤ x + g := by
        apply Classical.byContradiction; intro hgt
        have h1 : y + g + 1 ≤ 2 * m := by omega
        have hin_yg1 : inA (y + g + 1) := hgb2 h1
        have hnot_zg : ¬ inA (z - g) := by
          have := (hinA_iff (y + g + 1) (by omega) (by omega)).mp hin_yg1
          rwa [show 2 * m + 1 - (y + g + 1) = z - g by dsimp [y]; omega] at this
        exact hnot_zg (hrun_z (z - g) (by omega) (by omega))
      have hz_ge_xg : x + g ≤ z := by
        apply Classical.byContradiction; intro hlt
        have hnot_yt := (hgb1 (z + 1 - x) (by omega) (by omega)).2
        have hsub_eq : 2 * m + 1 - x = y + (z + 1 - x) := by
          have haux : ∀ M a b : Nat, a ≤ b → b ≤ M → M + 1 - a = (M - b) + (b + 1 - a) := fun M a b _ _ => by omega
          exact haux (2 * m) x z (by omega) (by omega)
        have hinx : inA x := (hinA_iff x hx1 (by omega)).mpr (by rwa [hsub_eq])
        exact hnotx hinx
      have hz_eq : z = x + g := by omega
      refine ⟨fun t ht1 htg => ⟨by omega, hrun_z (x + t) (by omega) (by omega)⟩, fun _ => ?_⟩
      rwa [← hz_eq]
    have hperiodic : ∀ r, 2 * g * r < 2 * m →
        2 * g * (r + 1) ≤ 2 * m ∧
        (∀ s, 1 ≤ s → s ≤ g → inA (2 * g * r + s)) ∧
        (∀ s, 1 ≤ s → s ≤ g → ¬ inA (2 * g * r + g + s)) := by
      intro r; induction r with
      | zero =>
        intro _
        have hA0 : ∀ s, 1 ≤ s → s ≤ g → inA s := fun s hs1 hsg => ⟨s - 1, by omega, by have := hpre (s - 1) (by omega); omega⟩
        have hnot_g1 : ¬ inA (g + 1) := fun ⟨k, hkm, hkeq⟩ => hnot_gp1 k hkm hkeq
        have ⟨hgb1, _⟩ := hgap_block g (by omega) (by omega) (hA0 g (by omega) (Nat.le_refl g)) hnot_g1
        refine ⟨by have := (hgb1 g (by omega) (Nat.le_refl g)).1; omega,
                fun s hs1 hsg => by simpa using hA0 s hs1 hsg,
                fun s hs1 hsg => by simpa using (hgb1 s hs1 hsg).2⟩
      | succ r ih =>
        intro hlt
        have hprev_lt : 2 * g * r < 2 * m := by
          have : 2 * g * (r + 1) = 2 * g * r + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          omega
        have ⟨hle_prev, hA_prev, hnot_prev⟩ := ih hprev_lt
        have hprev_in : inA (2 * g * r + g) := hA_prev g (by omega) (Nat.le_refl g)
        have hprev_not1 : ¬ inA (2 * g * r + g + 1) := hnot_prev 1 (by omega) (by omega)
        have hmul_step : 2 * g * (r + 1) = 2 * g * r + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        have ⟨_, hnext_in⟩ := hgap_block (2 * g * r + g) (by omega) (by omega) hprev_in hprev_not1
        have hstart_in : inA (2 * g * (r + 1) + 1) := by
          have e : 2 * g * r + g + g + 1 = 2 * g * (r + 1) + 1 := by omega
          rw [← e]; exact hnext_in (by omega)
        have hprev_end_not : ¬ inA (2 * g * (r + 1)) := by
          have e : 2 * g * r + g + g = 2 * g * (r + 1) := by omega
          rw [← e]; exact hnot_prev g (by omega) (Nat.le_refl g)
        have ⟨hrb1, hrb2⟩ := hrun_block (2 * g * (r + 1)) (by omega) hlt hprev_end_not hstart_in
        have hmid_in : inA (2 * g * (r + 1) + g) := (hrb1 g (by omega) (Nat.le_refl g)).2
        have hmid_le : 2 * g * (r + 1) + g < 2 * m := by
          have hle' := (hrb1 g (by omega) (Nat.le_refl g)).1
          by_cases heq : 2 * g * (r + 1) + g = 2 * m
          · rw [heq] at hmid_in; exact absurd hmid_in hnot2m
          · omega
        have hmid_not1 : ¬ inA (2 * g * (r + 1) + g + 1) := hrb2 (by omega)
        have ⟨hgb1', _⟩ := hgap_block (2 * g * (r + 1) + g) (by omega) hmid_le hmid_in hmid_not1
        have hmul_step2 : 2 * g * (r + 1 + 1) = 2 * g * (r + 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        refine ⟨by have := (hgb1' g (by omega) (Nat.le_refl g)).1; omega,
                fun s hs1 hsg => (hrb1 s hs1 hsg).2,
                fun s hs1 hsg => (hgb1' s hs1 hsg).2⟩
    have hdvd : g ∣ m := by
      by_cases hrem : m % g = 0
      · exact Nat.dvd_of_mod_eq_zero hrem
      · exfalso
        have hdm := Nat.div_add_mod m g
        have hlt : 2 * g * (m / g) < 2 * m := by
          have : 2 * g * (m / g) = 2 * (g * (m / g)) := Nat.mul_assoc 2 g (m / g)
          omega
        have hle := (hperiodic (m / g) hlt).1
        have : 2 * g * (m / g + 1) = 2 * (g * (m / g)) + 2 * g := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        have hmod_lt : m % g < g := Nat.mod_lt m (by omega)
        omega
    have hmem_iff : ∀ x, 1 ≤ x → x ≤ 2 * m → (inA x ↔ ∃ k, k < m ∧ divisorSnakeA g k = x) := by
      intro x hx1 hx2
      obtain ⟨q, hm_eq⟩ := hdvd
      let r := (x - 1) / (2 * g)
      let s := (x - 1) % (2 * g)
      have h2g : 0 < 2 * g := by omega
      have hs_lt : s < 2 * g := Nat.mod_lt (x - 1) h2g
      have hx_eq : x - 1 = 2 * g * r + s := (Nat.div_add_mod (x - 1) (2 * g)).symm
      have hr_lt : 2 * g * r < 2 * m := by omega
      have ⟨_, h1, h2⟩ := hperiodic r hr_lt
      constructor
      · intro hinx
        have hsg : s < g := by
          apply Classical.byContradiction; intro hge
          have hnot := h2 (s + 1 - g) (by omega) (by omega)
          have ex : 2 * g * r + g + (s + 1 - g) = x := by omega
          rw [ex] at hnot; exact hnot hinx
        refine ⟨r * g + s, ?_, ?_⟩
        · have hrq : r < q := by
            have h2gq : 2 * g * q = 2 * m := by rw [hm_eq, Nat.mul_assoc]
            apply Classical.byContradiction; intro hge
            have := Nat.mul_le_mul_left (2 * g) (show q ≤ r by omega)
            omega
          have hle' : g * (r + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
          have : r * g + g = g * (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
          omega
        · unfold divisorSnakeA
          rw [Nat.mul_comm r g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsg,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hsg]
          simp only [Nat.add_zero]; omega
      · rintro ⟨k, hkm, rfl⟩
        have hkm' : k % g < g := Nat.mod_lt k (by omega)
        have hsub1 : divisorSnakeA g k - 1 = 2 * g * (k / g) + k % g := by unfold divisorSnakeA; omega
        have hkr : r = k / g := by
          dsimp [r]
          have hlt' : k % g < 2 * g := by omega
          rw [hsub1, Nat.mul_add_div h2g, Nat.div_eq_of_lt hlt', Nat.add_zero]
        have hmem := h1 (k % g + 1) (by omega) (by omega)
        rw [hkr] at hmem
        have he : 2 * g * (k / g) + (k % g + 1) = divisorSnakeA g k := by unfold divisorSnakeA; omega
        rwa [he] at hmem
    have hstrict_eq : ∀ (f1 f2 : Nat → Nat),
        (∀ i j, i < j → j < m → f1 i < f1 j) →
        (∀ i j, i < j → j < m → f2 i < f2 j) →
        (∀ k, k < m → ∃ j, j < m ∧ f2 j = f1 k) →
        (∀ k, k < m → ∃ j, j < m ∧ f1 j = f2 k) →
        ∀ k, k < m → f1 k = f2 k := by
      intro f1 f2 hm1 hm2 h12 h21 k
      induction k with
      | zero =>
        intro h0m
        obtain ⟨j1, hj1, he1⟩ := h12 0 h0m
        obtain ⟨j2, hj2, he2⟩ := h21 0 h0m
        have hle1 : f2 0 ≤ f1 0 := by
          rw [← he1]; by_cases hj : j1 = 0
          · rw [hj]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hm2 0 j1 (by omega) hj1)
        have hle2 : f1 0 ≤ f2 0 := by
          rw [← he2]; by_cases hj : j2 = 0
          · rw [hj]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hm1 0 j2 (by omega) hj2)
        omega
      | succ k ih =>
        intro hkm
        have ih' := ih (by omega)
        obtain ⟨j1, hj1, he1⟩ := h12 (k + 1) hkm
        obtain ⟨j2, hj2, he2⟩ := h21 (k + 1) hkm
        have hj1_ge : k + 1 ≤ j1 := by
          apply Classical.byContradiction; intro hlt
          have h1 := hm1 k (k + 1) (by omega) hkm
          have h2 : f2 j1 ≤ f2 k := by
            by_cases he : j1 = k
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hm2 j1 k (by omega) (by omega))
          omega
        have hj2_ge : k + 1 ≤ j2 := by
          apply Classical.byContradiction; intro hlt
          have h1 := hm2 k (k + 1) (by omega) hkm
          have h2 : f1 j2 ≤ f1 k := by
            by_cases he : j2 = k
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hm1 j2 k (by omega) (by omega))
          omega
        have hle1 : f2 (k + 1) ≤ f1 (k + 1) := by
          rw [← he1]; by_cases he : k + 1 = j1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hm2 (k + 1) j1 (by omega) hj1)
        have hle2 : f1 (k + 1) ≤ f2 (k + 1) := by
          rw [← he2]; by_cases he : k + 1 = j2
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hm1 (k + 1) j2 (by omega) hj2)
        omega
    refine ⟨g, hg1, hdvd, hstrict_eq a (divisorSnakeA g) ha_mono
      (fun i j hij _ => divisorSnakeA_strict_mono g i j hg1 hij)
      (fun k hk => (hmem_iff (a k) (ha_bd k hk).1 (ha_bd k hk).2).mp ⟨k, hk, rfl⟩)
      (fun k hk => (hmem_iff (divisorSnakeA g k) (divisorSnakeA_bounds m g k hg1 hdvd hk).1
        (divisorSnakeA_bounds m g k hg1 hdvd hk).2).mpr ⟨k, hk, rfl⟩)⟩

/-- **Complete Odd-`n` `I(π) = 0` Classification (`ALL`):**
    For EVERY `m ≥ 1` and EVERY permutation `IsPerm (2 * m + 1) π`,
    `oddEvenOverlap (2 * m + 1) π = 0` holds IF AND ONLY IF there exists `g ∣ m` (`1 ≤ g`)
    such that `π` or `revPerm (2 * m + 1) π` agrees with `oddDivisorSnake m g` on `0 .. 2m`.
    In particular, there are exactly `2 * d(m)` global `I(π) = 0` permutations in `S_{2m + 1}`! -/
theorem zero_oddEvenOverlap_odd_is_oddDivisorSnake (m : Nat) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m + 1) π)
    (hI : oddEvenOverlap (2 * m + 1) π = 0) :
    ∃ g, 1 ≤ g ∧ g ∣ m ∧
      ((∀ i, i < 2 * m + 1 → π i = oddDivisorSnake m g i) ∨
       (∀ i, i < 2 * m + 1 → revPerm (2 * m + 1) π i = oddDivisorSnake m g i)) := by
  have hdisj := (oddEvenOverlap_eq_zero_iff (2 * m + 1) π (fun i hi => (hp.1 i hi).1)).mp hI
  -- Structural lemma for any `I(σ) = 0` permutation on `{1, ..., 2m + 1}`
  have hstruct : ∀ (σ : Nat → Nat), IsPerm (2 * m + 1) σ →
      (∀ s, s ∈ oddLenRuns (2 * m + 1) σ → s ∉ evenLenRuns (2 * m + 1) σ) →
      ∃ c, c ≤ m ∧ σ (2 * c) = m + 1 ∧
        (∀ k, k ≤ m → σ (2 * k) ≤ m + 1) ∧
        (∀ k, k < m → m + 2 ≤ σ (2 * k + 1)) ∧
        (∀ k, k < c → σ (2 * k) + σ (2 * k + 1) = 2 * m + 2) ∧
        (∀ k, c ≤ k → k < m → σ (2 * k + 1) + σ (2 * k + 2) = 2 * m + 2) ∧
        (∀ k, k + 1 < c → σ (2 * k) < σ (2 * (k + 1))) ∧
        (∀ k, c ≤ k → k + 1 < m → σ (2 * k + 1) < σ (2 * (k + 1) + 1)) := by
    intro σ hps hds
    have hpair_ge : ∀ i, i < 2 * m → 2 * m + 2 ≤ σ i + σ (i + 1) := by
      intro i hi
      apply Classical.byContradiction; intro hlt
      have hpos_i : 1 ≤ σ i := (hps.1 i (by omega)).1
      have hsum_le : σ i + σ (i + 1) ≤ 2 * m + 1 := by omega
      obtain ⟨u, hu, hsig⟩ := hps.2.2 (σ i + σ (i + 1)) (by omega) hsum_le
      have hodd : σ i + σ (i + 1) ∈ oddLenRuns (2 * m + 1) σ := by
        rw [mem_oddLenRuns_iff_local]
        refine ⟨u, 0, hu, by omega, rfl, ?_⟩
        unfold segSum; simp [rangeSum, hsig]
      have heven : σ i + σ (i + 1) ∈ evenLenRuns (2 * m + 1) σ := by
        rw [mem_evenLenRuns_iff_local]
        refine ⟨i, 1, by omega, by omega, rfl, ?_⟩
        unfold segSum
        rw [show i + 1 + 1 - i = 2 by omega]; simp [rangeSum]
      exact hds _ hodd heven
    have htot : rangeSum σ 0 (2 * m + 1) = m * (2 * m + 2) + (m + 1) := by
      have h2T := E34OddFlat.perm_total_sum_exact (2 * m + 1) σ hps
      have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * (m * (2 * m + 2) + (m + 1)) := by grind
      omega
    have hsumTo_le : ∀ (f1 f2 : Nat → Nat) (n : Nat), (∀ i, i < n → f1 i ≤ f2 i) →
        E34OE.sumTo f1 n ≤ E34OE.sumTo f2 n := by
      intro f1 f2 n; induction n with
      | zero => intro _; exact Nat.le_refl 0
      | succ k ih => intro h; simp only [E34OE.sumTo]; have := ih (fun i hi => h i (by omega)); have := h k (by omega); omega
    have hsumTo_const : ∀ (v n : Nat), E34OE.sumTo (fun _ => v) n = n * v := by
      intro v n; induction n with
      | zero => simp [E34OE.sumTo]
      | succ k ih => simp only [E34OE.sumTo, ih, Nat.succ_mul]
    have hsumTo_add : ∀ (f1 f2 : Nat → Nat) (n : Nat),
        E34OE.sumTo (fun i => f1 i + f2 i) n = E34OE.sumTo f1 n + E34OE.sumTo f2 n := by
      intro f1 f2 n; induction n with
      | zero => rfl
      | succ k ih => simp only [E34OE.sumTo, ih]; omega
    have hleft_eq : ∀ r, E34OE.sumTo (fun k => σ (2 * k) + σ (2 * k + 1)) r = rangeSum σ 0 (2 * r) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        simp only [E34OE.sumTo, ih]
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        simp only [rangeSum, Nat.zero_add]; omega
    have hright_eq : ∀ c r, E34OE.sumTo (fun k => σ (2 * (c + k) + 1) + σ (2 * (c + k) + 2)) r =
        rangeSum σ (2 * c + 1) (2 * r) := by
      intro c r; induction r with
      | zero => rfl
      | succ r ih =>
        simp only [E34OE.sumTo, ih]
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        simp only [rangeSum]
        have e1 : 2 * c + 1 + 2 * r = 2 * (c + r) + 1 := by omega
        have e2 : 2 * c + 1 + (2 * r + 1) = 2 * (c + r) + 2 := by omega
        rw [e1, e2]; omega
    have hsplit : ∀ c, c ≤ m →
        rangeSum σ 0 (2 * m + 1) =
          E34OE.sumTo (fun k => σ (2 * k) + σ (2 * k + 1)) c + σ (2 * c) +
          E34OE.sumTo (fun k => σ (2 * (c + k) + 1) + σ (2 * (c + k) + 2)) (m - c) := by
      intro c hc
      rw [hleft_eq c, hright_eq c (m - c)]
      have h1 := E34OE.rangeSum_add σ 0 (2 * c + 1) (2 * (m - c))
      have e1 : 2 * c + 1 + 2 * (m - c) = 2 * m + 1 := by omega
      rw [e1, Nat.zero_add] at h1
      rw [h1]; simp only [rangeSum, Nat.zero_add]
    have heven_le : ∀ c, c ≤ m → σ (2 * c) ≤ m + 1 := by
      intro c hc
      have hs := hsplit c hc
      have hL : c * (2 * m + 2) ≤ E34OE.sumTo (fun k => σ (2 * k) + σ (2 * k + 1)) c := by
        rw [← hsumTo_const]; exact hsumTo_le _ _ c (fun k hk => hpair_ge (2 * k) (by omega))
      have hR : (m - c) * (2 * m + 2) ≤ E34OE.sumTo (fun k => σ (2 * (c + k) + 1) + σ (2 * (c + k) + 2)) (m - c) := by
        rw [← hsumTo_const]; exact hsumTo_le _ _ (m - c) (fun k hk => hpair_ge (2 * (c + k) + 1) (by omega))
      have hmul : c * (2 * m + 2) + (m - c) * (2 * m + 2) = m * (2 * m + 2) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hc]
      omega
    -- Pigeonhole: `{σ(2k) : k ≤ m}` has `m + 1` distinct elements in `{1..m+1}`, so it covers `{1..m+1}`!
    let Lev := (List.range (m + 1)).map (fun k => σ (2 * k))
    have hLev_nd : Lev.Nodup := E34TwoAxis.nodup_range_map _ _ (fun a b ha hb heq => by
      have := hps.2.1 (2 * a) (2 * b) (by omega) (by omega) heq; omega)
    have hLev_surj : ∀ y, 1 ≤ y → y ≤ m + 1 → ∃ k, k ≤ m ∧ σ (2 * k) = y := by
      intro y hy1 hy2
      apply Classical.byContradiction; intro hnot
      let U := ((List.range (m + 1)).map (· + 1)).erase y
      have hy_in : y ∈ (List.range (m + 1)).map (· + 1) := by
        simp only [List.mem_map, List.mem_range]; exact ⟨y - 1, by omega, by omega⟩
      have hU_len : U.length = m := by
        have h1 := E34OE.length_erase_lt hy_in
        have h2 : ((List.range (m + 1)).map (· + 1)).length = m + 1 := by simp
        dsimp [U]; omega
      have hsub : ∀ x ∈ Lev, x ∈ U := by
        intro x hx
        simp only [Lev, List.mem_map, List.mem_range] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        have hb1 := (hps.1 (2 * k) (by omega)).1
        have hb2 := heven_le k (by omega)
        have hne : σ (2 * k) ≠ y := fun h => hnot ⟨k, by omega, h⟩
        exact E34OE.mem_erase_of_ne (by simp only [List.mem_map, List.mem_range]; exact ⟨σ (2 * k) - 1, by omega, by omega⟩) hne
      have hle := E34OE.length_le_of_nodup_subset hLev_nd hsub
      have hLlen : Lev.length = m + 1 := by simp [Lev]
      omega
    have hodd_ge : ∀ k, k < m → m + 2 ≤ σ (2 * k + 1) := by
      intro k hk
      apply Classical.byContradiction; intro hlt
      have hb1 := (hps.1 (2 * k + 1) (by omega)).1
      obtain ⟨j, hj, hjeq⟩ := hLev_surj (σ (2 * k + 1)) hb1 (by omega)
      have := hps.2.1 (2 * j) (2 * k + 1) (by omega) (by omega) hjeq
      omega
    obtain ⟨c, hc, hsig_c⟩ := hLev_surj (m + 1) (by omega) (Nat.le_refl _)
    -- Exact pair sums left & right of `2c`
    have hs_c := hsplit c hc
    rw [htot, hsig_c] at hs_c
    have hL_ge : c * (2 * m + 2) ≤ E34OE.sumTo (fun k => σ (2 * k) + σ (2 * k + 1)) c := by
      rw [← hsumTo_const]; exact hsumTo_le _ _ c (fun k hk => hpair_ge (2 * k) (by omega))
    have hR_ge : (m - c) * (2 * m + 2) ≤ E34OE.sumTo (fun k => σ (2 * (c + k) + 1) + σ (2 * (c + k) + 2)) (m - c) := by
      rw [← hsumTo_const]; exact hsumTo_le _ _ (m - c) (fun k hk => hpair_ge (2 * (c + k) + 1) (by omega))
    have hmul : c * (2 * m + 2) + (m - c) * (2 * m + 2) = m * (2 * m + 2) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hc]
    have hL_eq : E34OE.sumTo (fun k => σ (2 * k) + σ (2 * k + 1)) c = c * (2 * m + 2) := by omega
    have hR_eq : E34OE.sumTo (fun k => σ (2 * (c + k) + 1) + σ (2 * (c + k) + 2)) (m - c) = (m - c) * (2 * m + 2) := by omega
    have hconst_of_sum : ∀ (f : Nat → Nat) (n v : Nat),
        (∀ i, i < n → v ≤ f i) → E34OE.sumTo f n = n * v → ∀ i, i < n → f i = v := by
      intro f n v hge heq i hi
      apply Classical.byContradiction; intro hne
      have hgt : v + 1 ≤ f i := by have := hge i hi; omega
      have h1 : E34OE.sumTo (fun j => v + if j = i then 1 else 0) n ≤ E34OE.sumTo f n :=
        hsumTo_le _ _ n (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; omega
          · simp only [hji, ↓reduceIte, Nat.add_zero]; exact hge j hj)
      rw [hsumTo_add, hsumTo_const] at h1
      have hind : 1 ≤ E34OE.sumTo (fun j => if j = i then 1 else 0) n := by
        have hgen : ∀ r, i < r → 1 ≤ E34OE.sumTo (fun j => if j = i then 1 else 0) r := by
          intro r; induction r with
          | zero => omega
          | succ r ih =>
            intro hir; simp only [E34OE.sumTo]
            by_cases he : r = i
            · simp [he]
            · have := ih (by omega); omega
        exact hgen n hi
      omega
    have hpairL : ∀ k, k < c → σ (2 * k) + σ (2 * k + 1) = 2 * m + 2 :=
      hconst_of_sum _ c (2 * m + 2) (fun k hk => hpair_ge (2 * k) (by omega)) hL_eq
    have hpairR : ∀ k, c ≤ k → k < m → σ (2 * k + 1) + σ (2 * k + 2) = 2 * m + 2 := by
      intro k hk1 hk2
      have := hconst_of_sum _ (m - c) (2 * m + 2)
        (fun j hj => hpair_ge (2 * (c + j) + 1) (by omega)) hR_eq (k - c) (by omega)
      rwa [show c + (k - c) = k by omega] at this
    refine ⟨c, hc, hsig_c, heven_le, hodd_ge, hpairL, hpairR, ?_, ?_⟩
    · intro k hk
      have h1 := hpairL k (by omega)
      have h2 := hpair_ge (2 * k + 1) (by omega)
      have hne : σ (2 * k) ≠ σ (2 * (k + 1)) := fun h => by
        have := hps.2.1 (2 * k) (2 * (k + 1)) (by omega) (by omega) h; omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h2; omega
    · intro k hk1 hk2
      have h1 := hpairR k hk1 (by omega)
      have h2 := hpair_ge (2 * k + 2) (by omega)
      have hne : σ (2 * k + 1) ≠ σ (2 * (k + 1) + 1) := fun h => by
        have := hps.2.1 (2 * k + 1) (2 * (k + 1) + 1) (by omega) (by omega) h; omega
      rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega] at h2; omega
  -- Normalized case: `σ 0 = 1`
  have hnorm : ∀ (σ : Nat → Nat), IsPerm (2 * m + 1) σ → σ 0 = 1 →
      (∀ s, s ∈ oddLenRuns (2 * m + 1) σ → s ∉ evenLenRuns (2 * m + 1) σ) →
      ∃ g, 1 ≤ g ∧ g ∣ m ∧ ∀ i, i < 2 * m + 1 → σ i = oddDivisorSnake m g i := by
    intro σ hps h0 hds
    obtain ⟨c, hc, hsig_c, heven_le, hodd_ge, hpairL, hpairR, hmonoL, hmonoR⟩ := hstruct σ hps hds
    have hc_pos : 1 ≤ c := by
      by_cases hc0 : c = 0
      · subst hc0; simp at hsig_c; omega
      · omega
    -- Prefix sums of `σ`
    have hpre_L0 : ∀ k, k ≤ c → rangeSum σ 0 (2 * k) = k * (2 * m + 2) := by
      intro k; induction k with
      | zero => intro _; simp [rangeSum]
      | succ k ih =>
        intro hk
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, rangeSum, rangeSum, ih (by omega)]
        simp only [Nat.zero_add]
        have := hpairL k (by omega)
        have : (k + 1) * (2 * m + 2) = k * (2 * m + 2) + (2 * m + 2) := Nat.succ_mul k _
        omega
    have hpre_L1 : ∀ k, k < c → rangeSum σ 0 (2 * k + 1) = k * (2 * m + 2) + σ (2 * k) := by
      intro k hk; simp only [rangeSum, Nat.zero_add, hpre_L0 k (by omega)]
    have hpre_R1 : ∀ k, c ≤ k → k ≤ m → rangeSum σ 0 (2 * k + 1) = k * (2 * m + 2) + (m + 1) := by
      intro k hk1 hk2
      have hgen : ∀ d, c + d ≤ m → rangeSum σ 0 (2 * (c + d) + 1) = (c + d) * (2 * m + 2) + (m + 1) := by
        intro d; induction d with
        | zero => intro _; simp only [Nat.add_zero, rangeSum, Nat.zero_add, hpre_L0 c (Nat.le_refl c), hsig_c]
        | succ d ih =>
          intro hd
          rw [show 2 * (c + (d + 1)) + 1 = (2 * (c + d) + 2) + 1 by omega, rangeSum, rangeSum]
          simp only [Nat.zero_add]
          rw [ih (by omega)]
          have := hpairR (c + d) (by omega) (by omega)
          have : (c + (d + 1)) * (2 * m + 2) = (c + d) * (2 * m + 2) + (2 * m + 2) := by grind
          omega
      have := hgen (k - c) (by omega)
      rwa [show c + (k - c) = k by omega] at this
    have hpre_R0 : ∀ k, c ≤ k → k < m →
        rangeSum σ 0 (2 * k + 2) = k * (2 * m + 2) + (m + 1) + σ (2 * k + 1) := by
      intro k hk1 hk2
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, rangeSum, Nat.zero_add, hpre_R1 k hk1 (by omega)]
    -- Define unlifted `a k` on `0 .. m - 1`
    let a : Nat → Nat := fun k => if k < c then σ (2 * k) else σ (2 * k + 1) - 1
    have ha0 : a 0 = 1 := by dsimp [a]; simp only [show 0 < c by omega, ↓reduceIte, h0]
    have ha_bd : ∀ k, k < m → 1 ≤ a k ∧ a k ≤ 2 * m := by
      intro k hk; dsimp [a]
      by_cases hkc : k < c
      · simp only [hkc, ↓reduceIte]
        have h1 := (hps.1 (2 * k) (by omega)).1
        have h2 := heven_le k (by omega)
        have hne : σ (2 * k) ≠ m + 1 := fun h => by
          have := hps.2.1 (2 * k) (2 * c) (by omega) (by omega) (h.trans hsig_c.symm); omega
        omega
      · simp only [hkc, ↓reduceIte]
        have h1 := hodd_ge k hk
        have h2 := (hps.1 (2 * k + 1) (by omega)).2
        omega
    have ha_le_m : ∀ k, k < c → a k ≤ m := by
      intro k hk; dsimp [a]; simp only [hk, ↓reduceIte]
      have h2 := heven_le k (by omega)
      have hne : σ (2 * k) ≠ m + 1 := fun h => by
        have := hps.2.1 (2 * k) (2 * c) (by omega) (by omega) (h.trans hsig_c.symm); omega
      omega
    have ha_gt_m : ∀ k, c ≤ k → k < m → m + 1 ≤ a k := by
      intro k hk1 hk2; dsimp [a]; simp only [show ¬ k < c by omega, ↓reduceIte]
      have := hodd_ge k hk2; omega
    have ha_step : ∀ k, k + 1 < m → a k < a (k + 1) := by
      intro k hk
      by_cases h1 : k + 1 < c
      · dsimp [a]; simp only [show k < c by omega, h1, ↓reduceIte]; exact hmonoL k h1
      · by_cases h2 : k < c
        · have hle := ha_le_m k h2; have hge := ha_gt_m (k + 1) (by omega) hk; omega
        · dsimp [a]; simp only [h2, h1, ↓reduceIte]
          have hgt1 := hodd_ge k (by omega); have hgt2 := hodd_ge (k + 1) hk
          have := hmonoR k (by omega) hk; omega
    have ha_mono : ∀ i j, i < j → j < m → a i < a j := by
      intro i j hij hjm; induction j with
      | zero => omega
      | succ j ih =>
        by_cases he : i = j
        · subst he; exact ha_step i hjm
        · exact Nat.lt_trans (ih (by omega) (by omega)) (ha_step j hjm)
    have ha_disj : ∀ i j, i < m → j < m → a i + a j ≠ 2 * m + 1 := by
      intro i j hi hj heq
      by_cases hic : i < c <;> by_cases hjc : j < c
      · have := ha_le_m i hic; have := ha_le_m j hjc; omega
      · dsimp [a] at heq; simp only [hic, hjc, ↓reduceIte] at heq
        have hpr := hpairR j (by omega) hj
        have hodd_j := hodd_ge j hj
        have hsig_eq : σ (2 * i) = σ (2 * j + 2) := by omega
        have := hps.2.1 (2 * i) (2 * j + 2) (by omega) (by omega) hsig_eq; omega
      · dsimp [a] at heq; simp only [hic, hjc, ↓reduceIte] at heq
        have hpr := hpairR i (by omega) hi
        have hodd_i := hodd_ge i hi
        have hsig_eq : σ (2 * j) = σ (2 * i + 2) := by omega
        have := hps.2.1 (2 * j) (2 * i + 2) (by omega) (by omega) hsig_eq; omega
      · have := ha_gt_m i (by omega) hi; have := ha_gt_m j (by omega) hj; omega
    have hpart : ∀ v, 1 ≤ v → v ≤ 2 * m →
        (∃ k, k < m ∧ a k = v) ∨ (∃ k, k < m ∧ a k = 2 * m + 1 - v) := by
      intro v hv1 hv2
      by_cases hvm : v ≤ m
      · obtain ⟨idx, hidx, hsig⟩ := hps.2.2 v hv1 (by omega)
        rcases Nat.mod_two_eq_zero_or_one idx with hi0 | hi1
        · let j := idx / 2
          have hj_eq : 2 * j = idx := by omega
          have hne_c : j ≠ c := fun h => by subst h; rw [← hj_eq, hsig_c] at hsig; omega
          by_cases hjc : j < c
          · left; refine ⟨j, by omega, ?_⟩
            dsimp [a]; simp only [hjc, ↓reduceIte]; rwa [hj_eq]
          · right; refine ⟨j - 1, by omega, ?_⟩
            dsimp [a]; simp only [show ¬ j - 1 < c by omega, ↓reduceIte]
            have hpr := hpairR (j - 1) (by omega) (by omega)
            have hodd_j := hodd_ge (j - 1) (by omega)
            have e : 2 * (j - 1) + 2 = idx := by omega
            rw [e, hsig] at hpr; omega
        · exfalso
          have hgt := hodd_ge (idx / 2) (by omega)
          have e : 2 * (idx / 2) + 1 = idx := by omega
          rw [e, hsig] at hgt; omega
      · obtain ⟨idx, hidx, hsig⟩ := hps.2.2 (v + 1) (by omega) (by omega)
        rcases Nat.mod_two_eq_zero_or_one idx with hi0 | hi1
        · exfalso
          have hle := heven_le (idx / 2) (by omega)
          have e : 2 * (idx / 2) = idx := by omega
          rw [e, hsig] at hle; omega
        · let k := idx / 2
          have hk_eq : 2 * k + 1 = idx := by omega
          by_cases hkc : k < c
          · right; refine ⟨k, by omega, ?_⟩
            dsimp [a]; simp only [hkc, ↓reduceIte]
            have hpl := hpairL k hkc; rw [hk_eq, hsig] at hpl; omega
          · left; refine ⟨k, by omega, ?_⟩
            dsimp [a]; simp only [hkc, ↓reduceIte]; rw [hk_eq, hsig]; omega
    -- Key gap constraint: any `r ∈ [1, m]` with `(2m+2) + r ∈ evenLenRuns σ` satisfies `r = 1 ∨ r = 2m+1 - a (m-1)`!
    have hrem_gap : ∀ r, 1 ≤ r → r ≤ m → (2 * m + 2) + r ∈ evenLenRuns (2 * m + 1) σ →
        r = 1 ∨ r = 2 * m + 1 - a (m - 1) := by
      intro r hr1 hrm hev
      obtain ⟨idx, hidx, hsig⟩ := hps.2.2 r hr1 (by omega)
      rcases Nat.mod_two_eq_zero_or_one idx with hi0 | hi1
      · let j := idx / 2
        have hj_eq : 2 * j = idx := by omega
        have hne_c : j ≠ c := fun h => by subst h; rw [← hj_eq, hsig_c] at hsig; omega
        by_cases hjc : j < c
        · by_cases hj0 : j = 0
          · left; rw [← h0, ← hsig, show idx = 0 by omega]
          · exfalso
            have hodd : (2 * m + 2) + r ∈ oddLenRuns (2 * m + 1) σ := by
              rw [mem_oddLenRuns_iff_local]
              refine ⟨2 * (j - 1), 2, by omega, by omega, rfl, ?_⟩
              have hseg := E34OE.seg_eq σ (2 * (j - 1)) 2
              have e : 2 * (j - 1) + (2 + 1) = 2 * j + 1 := by omega
              rw [e, hpre_L0 (j - 1) (by omega), hpre_L1 j hjc] at hseg
              have hm' : j * (2 * m + 2) = (j - 1) * (2 * m + 2) + (2 * m + 2) := by
                have : (j - 1) + 1 = j := by omega
                calc j * (2 * m + 2) = ((j - 1) + 1) * (2 * m + 2) := by rw [this]
                  _ = (j - 1) * (2 * m + 2) + (2 * m + 2) := Nat.succ_mul _ _
              rw [hj_eq, hsig] at hseg; omega
            exact hds _ hodd hev
        · by_cases hjm : j = m
          · right
            have hcm : c < m := by omega
            dsimp [a]; simp only [show ¬ m - 1 < c by omega, ↓reduceIte]
            have hpr := hpairR (m - 1) (by omega) (by omega)
            have hodd_m := hodd_ge (m - 1) (by omega)
            have e : 2 * (m - 1) + 2 = idx := by omega
            rw [e, hsig] at hpr; omega
          · exfalso
            let k := j - 1
            have hodd : (2 * m + 2) + r ∈ oddLenRuns (2 * m + 1) σ := by
              rw [mem_oddLenRuns_iff_local]
              refine ⟨2 * k + 2, 2, by dsimp [k]; omega, by dsimp [k]; omega, rfl, ?_⟩
              have hseg := E34OE.seg_eq σ (2 * k + 2) 2
              have e : 2 * k + 2 + (2 + 1) = 2 * (k + 2) + 1 := by omega
              rw [e, hpre_R0 k (by dsimp [k]; omega) (by dsimp [k]; omega),
                  hpre_R1 (k + 2) (by dsimp [k]; omega) (by dsimp [k]; omega)] at hseg
              have hpr := hpairR k (by dsimp [k]; omega) (by dsimp [k]; omega)
              have e2 : 2 * k + 2 = idx := by dsimp [k]; omega
              rw [e2, hsig] at hpr
              have hm' : (k + 2) * (2 * m + 2) = k * (2 * m + 2) + 2 * (2 * m + 2) := by grind
              omega
            exact hds _ hodd hev
      · exfalso
        have hgt := hodd_ge (idx / 2) (by omega)
        have e : 2 * (idx / 2) + 1 = idx := by omega
        rw [e, hsig] at hgt; omega
    -- Deduce `hgap` for EVERY `i + 1 < m`!
    have hgap : ∀ i, i + 1 < m → a (i + 1) - a i = 1 ∨ a (i + 1) - a i = 2 * m + 1 - a (m - 1) := by
      intro i hi
      by_cases h1 : i + 1 < c
      · apply hrem_gap (a (i + 1) - a i) (by have := ha_step i hi; omega)
          (by have := ha_le_m (i + 1) h1; omega)
        rw [mem_evenLenRuns_iff_local]
        refine ⟨2 * i + 1, 1, by omega, by omega, rfl, ?_⟩
        have hseg := E34OE.seg_eq σ (2 * i + 1) 1
        have e : 2 * i + 1 + (1 + 1) = 2 * (i + 1) + 1 := by omega
        rw [e, hpre_L1 i (by omega), hpre_L1 (i + 1) h1] at hseg
        have hm' : (i + 1) * (2 * m + 2) = i * (2 * m + 2) + (2 * m + 2) := Nat.succ_mul i _
        have hmono_i := hmonoL i h1
        dsimp [a]; simp only [show i < c by omega, h1, ↓reduceIte]; omega
      · by_cases h2 : c ≤ i
        · apply hrem_gap (a (i + 1) - a i) (by have := ha_step i hi; omega)
            (by have := ha_gt_m i h2 (by omega); have := (ha_bd (i + 1) hi).2; omega)
          rw [mem_evenLenRuns_iff_local]
          refine ⟨2 * i + 2, 1, by omega, by omega, rfl, ?_⟩
          have hseg := E34OE.seg_eq σ (2 * i + 2) 1
          have e : 2 * i + 2 + (1 + 1) = 2 * (i + 1) + 2 := by omega
          rw [e, hpre_R0 i h2 (by omega), hpre_R0 (i + 1) (by omega) hi] at hseg
          have hm' : (i + 1) * (2 * m + 2) = i * (2 * m + 2) + (2 * m + 2) := Nat.succ_mul i _
          have hmono_i := hmonoR i h2 hi
          have hgt1 := hodd_ge i (by omega); have hgt2 := hodd_ge (i + 1) hi
          dsimp [a]; simp only [show ¬ i < c by omega, h1, ↓reduceIte]; omega
        · -- Crossing case `i + 1 = c` (`1 ≤ c < m`)!
          have hic_eq : i = c - 1 := by omega
          have hleft_ev : (2 * m + 2) + (m + 1 - a (c - 1)) ∈ evenLenRuns (2 * m + 1) σ := by
            rw [mem_evenLenRuns_iff_local]
            refine ⟨2 * (c - 1) + 1, 1, by omega, by omega, rfl, ?_⟩
            have hseg := E34OE.seg_eq σ (2 * (c - 1) + 1) 1
            have e : 2 * (c - 1) + 1 + (1 + 1) = 2 * c + 1 := by omega
            rw [e, hpre_L1 (c - 1) (by omega), hpre_R1 c (Nat.le_refl c) hc] at hseg
            have hm' : c * (2 * m + 2) = (c - 1) * (2 * m + 2) + (2 * m + 2) := by
              have : (c - 1) + 1 = c := by omega
              calc c * (2 * m + 2) = ((c - 1) + 1) * (2 * m + 2) := by rw [this]
                _ = (c - 1) * (2 * m + 2) + (2 * m + 2) := Nat.succ_mul _ _
            have hle := ha_le_m (c - 1) (by omega)
            dsimp [a] at hle ⊢; simp only [show c - 1 < c by omega, ↓reduceIte] at hle ⊢; omega
          have hright_ev : (2 * m + 2) + (a c - m) ∈ evenLenRuns (2 * m + 1) σ := by
            rw [mem_evenLenRuns_iff_local]
            refine ⟨2 * c, 1, by omega, by omega, rfl, ?_⟩
            have hseg := E34OE.seg_eq σ (2 * c) 1
            have e : 2 * c + (1 + 1) = 2 * c + 2 := by omega
            rw [e, hpre_L0 c (Nat.le_refl c), hpre_R0 c (Nat.le_refl c) (by omega)] at hseg
            have hgt := hodd_ge c (by omega)
            dsimp [a]; simp only [show ¬ c < c by omega, ↓reduceIte]; omega
          have hle_cm1 := ha_le_m (c - 1) (by omega)
          have hbd_cm1 := ha_bd (c - 1) (by omega)
          have hge_c := ha_gt_m c (Nat.le_refl c) (by omega)
          have hbd_c := ha_bd c (by omega)
          have hg1 := hrem_gap (m + 1 - a (c - 1)) (by omega) (by omega) hleft_ev
          have hg2 := hrem_gap (a c - m) (by omega) (by omega) hright_ev
          have hdis := ha_disj (c - 1) c (by omega) (by omega)
          have hbd_last := ha_bd (m - 1) (by omega)
          rw [hic_eq, show c - 1 + 1 = c by omega]
          rcases hg1 with hL1 | hLD <;> rcases hg2 with hR1 | hRD <;> omega
    -- Apply standalone two-gap rigidity!
    obtain ⟨g, hg1, hdvd, ha_eq⟩ := divisorSnakeA_of_two_gap m hm a ha0 ha_mono ha_bd ha_disj hpart hgap
    obtain ⟨q, hm_eq⟩ := hdvd
    have hq1 : 1 ≤ q := by cases q with | zero => simp at hm_eq; omega | succ _ => omega
    have hdiv_gq : m / g = q := by rw [hm_eq]; exact Nat.mul_div_right q (by omega)
    -- Deduce `c = ((q + 1) / 2) * g`!
    let c0 := ((q + 1) / 2) * g
    have hc0_le : c0 ≤ m := by rw [hm_eq]; dsimp [c0]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    have hc_eq : c = c0 := by
      by_cases hlt : c < c0
      · exfalso
        have h1 := ha_gt_m c (Nat.le_refl c) (by omega)
        have h2 := ha_eq c (by omega)
        have h3 := (divisorSnakeA_le_m_iff g q c hg1 hq1 (by rw [← hm_eq]; omega)).mpr hlt
        omega
      · by_cases hgt : c0 < c
        · exfalso
          have h1 := ha_le_m c0 hgt
          have h2 := ha_eq c0 (by omega)
          have h3 := (divisorSnakeA_le_m_iff g q c0 hg1 hq1 (by rw [← hm_eq]; omega)).mp (by rw [← hm_eq, ← h2]; exact h1)
          omega
        · omega
    -- Reconstruct `σ i = oddDivisorSnake m g i` for all `i < 2 * m + 1`!
    refine ⟨g, hg1, ⟨q, hm_eq⟩, fun i hi => ?_⟩
    subst hm_eq
    by_cases hlt : i < 2 * c0
    · rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · let k := i / 2
        have ei : i = 2 * k := by omega
        rw [ei, oddDivisorSnake_left_even g q k hg1 hq1 (by dsimp [c0] at hlt; omega)]
        have := ha_eq k (by omega)
        dsimp [a] at this; simp only [show k < c by omega, ↓reduceIte] at this; exact this
      · let k := i / 2
        have ei : i = 2 * k + 1 := by omega
        rw [ei, oddDivisorSnake_left_odd g q k hg1 hq1 (by dsimp [c0] at hlt; omega)]
        have hpl := hpairL k (by omega)
        have := ha_eq k (by omega)
        dsimp [a] at this; simp only [show k < c by omega, ↓reduceIte] at this; omega
    · by_cases heq : i = 2 * c0
      · rw [heq, oddDivisorSnake_mid g q hg1, ← hc_eq]; exact hsig_c
      · rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
        · let k := i / 2 - 1
          have ei : i = 2 * k + 2 := by omega
          rw [ei, oddDivisorSnake_right_even g q k hg1 hq1 (by dsimp [c0, k] at *; omega) (by dsimp [k]; omega)]
          have hpr := hpairR k (by omega) (by omega)
          have hgt := hodd_ge k (by omega)
          have := ha_eq k (by omega)
          dsimp [a] at this; simp only [show ¬ k < c by omega, ↓reduceIte] at this; omega
        · let k := i / 2
          have ei : i = 2 * k + 1 := by omega
          rw [ei, oddDivisorSnake_right_odd g q k hg1 hq1 (by dsimp [c0, k] at *; omega) (by dsimp [k]; omega)]
          have hgt := hodd_ge k (by omega)
          have := ha_eq k (by omega)
          dsimp [a] at this; simp only [show ¬ k < c by omega, ↓reduceIte] at this; omega
  -- Locate `1` at `0` or `2 * m`!
  obtain ⟨c, hc, hsig_c, heven_le, hodd_ge, hpairL, hpairR, hmonoL, hmonoR⟩ := hstruct π hp hdisj
  obtain ⟨idx, hidx, hpi1⟩ := hp.2.2 1 (by decide) (by omega)
  have hidx_even : idx % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
    · exact h0
    · exfalso
      have hgt := hodd_ge (idx / 2) (by omega)
      have e : 2 * (idx / 2) + 1 = idx := by omega
      rw [e, hpi1] at hgt; omega
  let j := idx / 2
  have hj_eq : 2 * j = idx := by omega
  have hne_c : j ≠ c := fun h => by subst h; rw [← hj_eq, hsig_c] at hpi1; omega
  by_cases hjc : j < c
  · have hj0 : j = 0 := by
      by_cases hz : j = 0
      · exact hz
      · exfalso
        have hlt : π 0 < π (2 * j) := by
          have hgen : ∀ r, 0 < r → r < c → π 0 < π (2 * r) := by
            intro r; induction r with
            | zero => omega
            | succ r ih =>
              intro _ hrc
              by_cases hr0 : r = 0
              · subst hr0; exact hmonoL 0 hrc
              · exact Nat.lt_trans (ih (by omega) (by omega)) (hmonoL r hrc)
          exact hgen j (by omega) hjc
        rw [hj_eq, hpi1] at hlt
        have := (hp.1 0 (by omega)).1; omega
    have h0 : π 0 = 1 := by rw [← hpi1, ← hj_eq, hj0]
    obtain ⟨g, hg1, hdvd, heq⟩ := hnorm π hp h0 hdisj
    exact ⟨g, hg1, hdvd, Or.inl heq⟩
  · have hjm : j = m := by
      by_cases hm' : j = m
      · exact hm'
      · exfalso
        have hgt_odd : π (2 * (j - 1) + 1) < π (2 * (m - 1) + 1) := by
          have hgen : ∀ r, j - 1 < r → r < m → π (2 * (j - 1) + 1) < π (2 * r + 1) := by
            intro r; induction r with
            | zero => omega
            | succ r ih =>
              intro h1 hrm
              by_cases he : j - 1 = r
              · subst he; exact hmonoR (j - 1) (by omega) hrm
              · exact Nat.lt_trans (ih (by omega) (by omega)) (hmonoR r (by omega) hrm)
          exact hgen (m - 1) (by omega) (by omega)
        have hpr1 := hpairR (j - 1) (by omega) (by omega)
        have hpr2 := hpairR (m - 1) (by omega) (by omega)
        have e1 : 2 * (j - 1) + 2 = idx := by omega
        have e2 : 2 * (m - 1) + 2 = 2 * m := by omega
        rw [e1, hpi1] at hpr1
        have hpos_m := (hp.1 (2 * m) (by omega)).1
        rw [e2] at hpr2; omega
    have hrev0 : revPerm (2 * m + 1) π 0 = 1 := by
      unfold revPerm; rw [show 2 * m + 1 - 1 - 0 = idx by omega]; exact hpi1
    obtain ⟨g, hg1, hdvd, heq⟩ :=
      hnorm _ (isPerm_rev (2 * m + 1) π hp) hrev0 (oddEvenOverlap_rev_zero (2 * m + 1) π hdisj)
    exact ⟨g, hg1, hdvd, Or.inr heq⟩

/-- **Odd-`n` Zero-Overlap ↔ Zero-Cross-Length Equivalence (`ALL`):**
    For EVERY `m : Nat` and EVERY permutation `IsPerm (2 * m + 1) π`,
    `oddEvenOverlap (2 * m + 1) π = 0 ↔ distinctSumCount (2 * m + 1) π = sameLenCount (2 * m + 1) π`. -/
theorem odd_n_oddEvenOverlap_zero_iff_eq_sameLen (m : Nat) (π : Nat → Nat)
    (hp : IsPerm (2 * m + 1) π) :
    oddEvenOverlap (2 * m + 1) π = 0 ↔
      distinctSumCount (2 * m + 1) π = sameLenCount (2 * m + 1) π := by
  constructor
  · intro hI
    cases m with
    | zero =>
      have h1 : π 0 = 1 := by have := hp.1 0 (by decide); omega
      have hcongr : ∀ i, i < 1 → π i = (fun _ => 1) i := by
        intro i hi; have : i = 0 := by omega
        subst this; exact h1
      rw [distinctSumCount_congr 1 π (fun _ => 1) hcongr, sameLenCount_congr 1 π (fun _ => 1) hcongr]
      decide
    | succ k =>
      obtain ⟨g, hg1, hdvd, hcases⟩ := zero_oddEvenOverlap_odd_is_oddDivisorSnake (k + 1) (by omega) π hp hI
      have hds := oddDivisorSnake_distinctSumCount_eq_sameLen (k + 1) g hg1 hdvd
      rcases hcases with h1 | h2
      · rw [distinctSumCount_congr (2 * (k + 1) + 1) π _ h1, sameLenCount_congr (2 * (k + 1) + 1) π _ h1]
        exact hds
      · rw [← E34MomentChirality.distinctSumCount_rev (2 * (k + 1) + 1) π,
            ← sameLenCount_rev (2 * (k + 1) + 1) π,
            distinctSumCount_congr (2 * (k + 1) + 1) _ _ h2,
            sameLenCount_congr (2 * (k + 1) + 1) _ _ h2]
        exact hds
  · exact distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero (2 * m + 1) π

/-- **All-`n` Zero-Overlap ↔ Zero-Cross-Length Equivalence (`ALL`):**
    For EVERY `n : Nat` (both even AND odd!) and EVERY permutation `IsPerm n π`,
    `oddEvenOverlap n π = 0 ↔ distinctSumCount n π = sameLenCount n π`. -/
theorem all_n_oddEvenOverlap_zero_iff_eq_sameLen (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) :
    oddEvenOverlap n π = 0 ↔ distinctSumCount n π = sameLenCount n π := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn] at hp ⊢
    exact even_n_oddEvenOverlap_zero_iff_eq_sameLen (n / 2) π hp
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn] at hp ⊢
    exact odd_n_oddEvenOverlap_zero_iff_eq_sameLen (n / 2) π hp

/-- **Sharp Odd-`n` Upper-Quarter Theorem (`ALL`):**
    For EVERY `m ≥ 1` and EVERY permutation `IsPerm (2 * m + 1) π` with `oddEvenOverlap (2 * m + 1) π = 0`:
    - `2 * distinctSumCount (2 * m + 1) π ≤ 2 * m * m + 9 * m + 1` (sharp equality at `m = 1`, `n = 3`),
    - `4 * distinctSumCount (2 * m + 1) π ≤ (2 * m + 1) * (2 * m + 1) + 7 * (2 * m + 1) - 6`. -/
theorem odd_n_zero_oddEvenOverlap_upper_quarter (m : Nat) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m + 1) π) (hI : oddEvenOverlap (2 * m + 1) π = 0) :
    2 * distinctSumCount (2 * m + 1) π ≤ 2 * m * m + 9 * m + 1 ∧
    4 * distinctSumCount (2 * m + 1) π ≤ (2 * m + 1) * (2 * m + 1) + 7 * (2 * m + 1) - 6 := by
  obtain ⟨g, hg1, hdvd, hcases⟩ := zero_oddEvenOverlap_odd_is_oddDivisorSnake m hm π hp hI
  have hS_eq : distinctSumCount (2 * m + 1) π = distinctSumCount (2 * m + 1) (oddDivisorSnake m g) := by
    rcases hcases with h1 | h2
    · exact distinctSumCount_congr (2 * m + 1) π _ h1
    · rw [← E34MomentChirality.distinctSumCount_rev (2 * m + 1) π]
      exact distinctSumCount_congr (2 * m + 1) _ _ h2
  have hcnt := (oddDivisorSnake_exact_counts m g hg1 hdvd).2.2
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv_gq : (g * q) / g = q := Nat.mul_div_right q (by omega)
  rw [hdiv_gq] at hcnt
  have hq1 : 1 ≤ q := by cases q with | zero => simp at hm | succ _ => omega
  have hprod_le : 2 * ((g - 1) * ((q - 1) / 2)) ≤ g * q - 1 := by
    have h1 : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
    have h2 : (g - 1) * (2 * ((q - 1) / 2)) ≤ (g - 1) * (q - 1) := Nat.mul_le_mul_left (g - 1) h1
    have h3 : 2 * ((g - 1) * ((q - 1) / 2)) = (g - 1) * (2 * ((q - 1) / 2)) := by grind
    have h4 : (g - 1) * (q - 1) + g + q = g * q + 1 := by
      have hI' : (((g - 1 : Nat) : Int)) * (((q - 1 : Nat) : Int)) + (g : Int) + (q : Int) = (g : Int) * (q : Int) + 1 := by
        have eg : ((g - 1 : Nat) : Int) = (g : Int) - 1 := by omega
        have eq' : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
        rw [eg, eq']; grind
      have hN : (((g - 1) * (q - 1) + g + q : Nat) : Int) = ((g * q + 1 : Nat) : Int) := by push_cast; exact hI'
      omega
    omega
  have h1 : 2 * distinctSumCount (2 * (g * q) + 1) π ≤ 2 * (g * q) * (g * q) + 9 * (g * q) + 1 := by
    have hassoc : 2 * ((g * q) * (g * q)) = 2 * (g * q) * (g * q) := (Nat.mul_assoc 2 (g * q) (g * q)).symm
    rw [hS_eq, hcnt]; omega
  refine ⟨h1, ?_⟩
  have e : (2 * (g * q) + 1) * (2 * (g * q) + 1) + 7 * (2 * (g * q) + 1) - 6 =
      2 * (2 * (g * q) * (g * q) + 9 * (g * q) + 1) := by grind
  omega

/-- **Unconditional All-`n` Zero-Overlap Upper-Quarter Theorem (`ALL`):**
    For EVERY `n : Nat` (both even AND odd!) and EVERY permutation `IsPerm n π` with
    `oddEvenOverlap n π = 0`:
    - `4 * distinctSumCount n π ≤ n * n + 8 * n` (holds for ALL `n ≥ 0`),
    - `2 ≤ n → 4 * distinctSumCount n π ≤ n * n + 8 * n - 8` (sharp equality at `n = 2`). -/
theorem all_n_zero_oddEvenOverlap_upper_quarter (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hI : oddEvenOverlap n π = 0) :
    4 * distinctSumCount n π ≤ n * n + 8 * n ∧
    (2 ≤ n → 4 * distinctSumCount n π ≤ n * n + 8 * n - 8) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    cases hm : n / 2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [distinctSumCount, allConsecSums]
    | succ k =>
      have hn' : n = 2 * (k + 1) := by omega
      rw [hn'] at hp hI ⊢
      have hdisj := (oddEvenOverlap_eq_zero_iff (2 * (k + 1)) π (fun i hi => (hp.1 i hi).1)).mp hI
      have hbd := zero_oddEvenOverlap_upper_quarter (k + 1) (by omega) π hp hdisj
      have e : (2 * (k + 1)) * (2 * (k + 1)) + 8 * (2 * (k + 1)) - 8 =
          4 * ((k + 1) * (k + 1) + 4 * (k + 1) - 2) := by grind
      omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    cases hm : n / 2 with
    | zero =>
      have hn1 : n = 1 := by omega
      subst hn1
      have hpi0 : π 0 = 1 := by have := hp.1 0 (by decide); omega
      have hcongr : ∀ i, i < 1 → π i = (fun _ => 1) i := by
        intro i hi; have : i = 0 := by omega
        subst this; exact hpi0
      rw [distinctSumCount_congr 1 π (fun _ => 1) hcongr]
      refine ⟨by decide, fun h => by omega⟩
    | succ k =>
      have hn' : n = 2 * (k + 1) + 1 := by omega
      rw [hn'] at hp hI ⊢
      have hbd := (odd_n_zero_oddEvenOverlap_upper_quarter (k + 1) (by omega) π hp hI).2
      omega

/-! ## Section 3: Exact `v + s` Unfreezing Ramp on Divisor-Snakes (`ALL-AFFINE`, `PAIRED`) -/

private theorem divisorSnake_shift_prefix_even (m g s k : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hk : k ≤ m) :
    rangeSum (affineSeq 1 s (divisorSnake m g)) 0 (2 * k) = k * (2 * m + 1 + 2 * s) := by
  have hc := divisorSnake_constPairSum m g hg hdvd
  rw [E34TwoAxis.affine_rangeSum, Nat.one_mul, E34TwoAxis.constPairSum_prefix_even m _ hc k hk]
  have e1 : k * (2 * m + 1 + 2 * s) = k * (2 * m + 1) + k * (2 * s) := Nat.mul_add k _ _
  have e2 : s * (2 * k) = k * (2 * s) := by grind
  omega

private theorem divisorSnake_shift_prefix_odd (m g s k : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hk : k < m) :
    rangeSum (affineSeq 1 s (divisorSnake m g)) 0 (2 * k + 1) =
      k * (2 * m + 1 + 2 * s) + (divisorSnakeA g k + s) := by
  simp only [rangeSum, Nat.zero_add, divisorSnake_shift_prefix_even m g s k hg hdvd (by omega)]
  unfold affineSeq divisorSnake
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right k (by decide : 0 < 2), Nat.one_mul]

private theorem divisorSnake_shift_segSum_div_odd (m g s u d : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hu : u < 2 * m) (hd : d < 2 * m - u) (hdm : d % 2 = 0) :
    segSum (affineSeq 1 s (divisorSnake m g)) u (u + d) / (2 * m + 1 + 2 * s) = d / 2 := by
  have hM : 0 < 2 * m + 1 + 2 * s := by omega
  have hseg := E34OE.seg_eq (affineSeq 1 s (divisorSnake m g)) u d
  let r := d / 2
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · let i := u / 2
    have hu_eq : u = 2 * i := by omega
    have huv : u + (d + 1) = 2 * (i + r) + 1 := by omega
    rw [huv, hu_eq, divisorSnake_shift_prefix_even m g s i hg hdvd (by omega),
        divisorSnake_shift_prefix_odd m g s (i + r) hg hdvd (by omega)] at hseg
    have hb := divisorSnakeA_bounds m g (i + r) hg hdvd (by omega)
    have hm : (i + r) * (2 * m + 1 + 2 * s) = i * (2 * m + 1 + 2 * s) + r * (2 * m + 1 + 2 * s) :=
      Nat.add_mul i r _
    have hs : segSum (affineSeq 1 s (divisorSnake m g)) (2 * i) (2 * i + d) =
        (2 * m + 1 + 2 * s) * r + (divisorSnakeA g (i + r) + s) := by
      rw [Nat.mul_comm (2 * m + 1 + 2 * s) r]; omega
    rw [hu_eq, hs, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · let i := u / 2
    have hu_eq : u = 2 * i + 1 := by omega
    have huv : u + (d + 1) = 2 * (i + r + 1) := by omega
    rw [huv, hu_eq, divisorSnake_shift_prefix_odd m g s i hg hdvd (by omega),
        divisorSnake_shift_prefix_even m g s (i + r + 1) hg hdvd (by omega)] at hseg
    have hb := divisorSnakeA_bounds m g i hg hdvd (by omega)
    have hm : (i + r + 1) * (2 * m + 1 + 2 * s) =
        i * (2 * m + 1 + 2 * s) + r * (2 * m + 1 + 2 * s) + (2 * m + 1 + 2 * s) := by grind
    have hs : segSum (affineSeq 1 s (divisorSnake m g)) (2 * i + 1) (2 * i + 1 + d) =
        (2 * m + 1 + 2 * s) * r + (2 * m + 1 - divisorSnakeA g i + s) := by
      rw [Nat.mul_comm (2 * m + 1 + 2 * s) r]; omega
    rw [hu_eq, hs, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem divisorSnake_shift_segSum_div_even (m g s u d : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hu : u < 2 * m) (hd : d < 2 * m - u) (hdm : d % 2 = 1) :
    segSum (affineSeq 1 s (divisorSnake m g)) u (u + d) / (2 * m + 1 + 2 * s) = d / 2 + 1 := by
  have hM : 0 < 2 * m + 1 + 2 * s := by omega
  have hseg := E34OE.seg_eq (affineSeq 1 s (divisorSnake m g)) u d
  let r := d / 2 + 1
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
  · let i := u / 2
    have hu_eq : u = 2 * i := by omega
    have huv : u + (d + 1) = 2 * (i + r) := by omega
    rw [huv, hu_eq, divisorSnake_shift_prefix_even m g s i hg hdvd (by omega),
        divisorSnake_shift_prefix_even m g s (i + r) hg hdvd (by omega)] at hseg
    have hm : (i + r) * (2 * m + 1 + 2 * s) = i * (2 * m + 1 + 2 * s) + r * (2 * m + 1 + 2 * s) :=
      Nat.add_mul i r _
    have hs : segSum (affineSeq 1 s (divisorSnake m g)) (2 * i) (2 * i + d) =
        r * (2 * m + 1 + 2 * s) := by omega
    rw [hu_eq, hs, Nat.mul_div_cancel r hM]
  · let i := u / 2
    have hu_eq : u = 2 * i + 1 := by omega
    have huv : u + (d + 1) = 2 * (i + r) + 1 := by omega
    rw [huv, hu_eq, divisorSnake_shift_prefix_odd m g s i hg hdvd (by omega),
        divisorSnake_shift_prefix_odd m g s (i + r) hg hdvd (by omega)] at hseg
    have hmono := divisorSnakeA_strict_mono g i (i + r) hg (by omega)
    have hb1 := divisorSnakeA_bounds m g i hg hdvd (by omega)
    have hb2 := divisorSnakeA_bounds m g (i + r) hg hdvd (by omega)
    have hm : (i + r) * (2 * m + 1 + 2 * s) = i * (2 * m + 1 + 2 * s) + r * (2 * m + 1 + 2 * s) :=
      Nat.add_mul i r _
    have hs : segSum (affineSeq 1 s (divisorSnake m g)) (2 * i + 1) (2 * i + 1 + d) =
        (2 * m + 1 + 2 * s) * r + (divisorSnakeA g (i + r) - divisorSnakeA g i) := by
      rw [Nat.mul_comm (2 * m + 1 + 2 * s) r]; omega
    rw [hu_eq, hs, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem divisorSnake_shift_parity_counts_eq (m g s : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    (oddLenRuns (2 * m) (affineSeq 1 s (divisorSnake m g))).eraseDups.length =
      (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups.length ∧
    (evenLenRuns (2 * m) (affineSeq 1 s (divisorSnake m g))).eraseDups.length =
      (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups.length := by
  let π := divisorSnake m g
  let πs := affineSeq 1 s π
  let fo : Nat → Nat := fun x => x + s * (2 * (x / (2 * m + 1)) + 1)
  let fe : Nat → Nat := fun x => x + s * (2 * (x / (2 * m + 1)))
  have hodd_map : oddLenRuns (2 * m) πs = (oddLenRuns (2 * m) π).map fo := by
    unfold oddLenRuns
    rw [List.map_flatMap]
    apply list_flatMap_congr; intro u hu
    have hu' := List.mem_range.mp hu
    rw [List.map_map]
    apply list_map_congr; intro d hd
    rw [List.mem_filter, List.mem_range] at hd
    have hdm : d % 2 = 0 := by simpa using hd.2
    have hdiv := divisorSnake_segSum_div_odd m g u d hg hdvd hu' hd.1 hdm
    dsimp [πs, π, fo]
    rw [E34TwoAxis.affine_segSum, Nat.one_mul, hdiv]
    have e : 2 * (d / 2) + 1 = d + 1 := by omega
    rw [e]
  have heven_map : evenLenRuns (2 * m) πs = (evenLenRuns (2 * m) π).map fe := by
    unfold evenLenRuns
    rw [List.map_flatMap]
    apply list_flatMap_congr; intro u hu
    have hu' := List.mem_range.mp hu
    rw [List.map_map]
    apply list_map_congr; intro d hd
    rw [List.mem_filter, List.mem_range] at hd
    have hdm : d % 2 = 1 := by simpa using hd.2
    have hdiv := divisorSnake_segSum_div_even m g u d hg hdvd hu' hd.1 hdm
    dsimp [πs, π, fe]
    rw [E34TwoAxis.affine_segSum, Nat.one_mul, hdiv]
    have e : 2 * (d / 2 + 1) = d + 1 := by omega
    rw [e]
  constructor
  · rw [hodd_map]
    apply E34TwoAxis.eraseDups_map_eq_of_inj
    intro x hx y hy hxy
    obtain ⟨u1, d1, hu1, hd1, hm1, rfl⟩ := (mem_oddLenRuns_iff_local (2 * m) π x).mp hx
    obtain ⟨u2, d2, hu2, hd2, hm2, rfl⟩ := (mem_oddLenRuns_iff_local (2 * m) π y).mp hy
    have h1 := divisorSnake_segSum_div_odd m g u1 d1 hg hdvd hu1 hd1 hm1
    have h2 := divisorSnake_segSum_div_odd m g u2 d2 hg hdvd hu2 hd2 hm2
    have hs1 : fo (segSum π u1 (u1 + d1)) = segSum πs u1 (u1 + d1) := by
      dsimp [fo, πs, π]; rw [E34TwoAxis.affine_segSum, Nat.one_mul, h1, show 2 * (d1 / 2) + 1 = d1 + 1 by omega]
    have hs2 : fo (segSum π u2 (u2 + d2)) = segSum πs u2 (u2 + d2) := by
      dsimp [fo, πs, π]; rw [E34TwoAxis.affine_segSum, Nat.one_mul, h2, show 2 * (d2 / 2) + 1 = d2 + 1 by omega]
    rw [hs1, hs2] at hxy
    have hq1 := divisorSnake_shift_segSum_div_odd m g s u1 d1 hg hdvd hu1 hd1 hm1
    have hq2 := divisorSnake_shift_segSum_div_odd m g s u2 d2 hg hdvd hu2 hd2 hm2
    have hd_eq : d1 / 2 = d2 / 2 := by rw [← hq1, ← hq2]; exact congrArg (· / (2 * m + 1 + 2 * s)) hxy
    dsimp [πs, π] at hxy ⊢
    rw [E34TwoAxis.affine_segSum, E34TwoAxis.affine_segSum, Nat.one_mul, Nat.one_mul] at hxy
    have : d1 + 1 = d2 + 1 := by omega
    rw [this] at hxy; omega
  · rw [heven_map]
    apply E34TwoAxis.eraseDups_map_eq_of_inj
    intro x hx y hy hxy
    obtain ⟨u1, d1, hu1, hd1, hm1, rfl⟩ := (mem_evenLenRuns_iff_local (2 * m) π x).mp hx
    obtain ⟨u2, d2, hu2, hd2, hm2, rfl⟩ := (mem_evenLenRuns_iff_local (2 * m) π y).mp hy
    have h1 := divisorSnake_segSum_div_even m g u1 d1 hg hdvd hu1 hd1 hm1
    have h2 := divisorSnake_segSum_div_even m g u2 d2 hg hdvd hu2 hd2 hm2
    have hs1 : fe (segSum π u1 (u1 + d1)) = segSum πs u1 (u1 + d1) := by
      dsimp [fe, πs, π]; rw [E34TwoAxis.affine_segSum, Nat.one_mul, h1, show 2 * (d1 / 2 + 1) = d1 + 1 by omega]
    have hs2 : fe (segSum π u2 (u2 + d2)) = segSum πs u2 (u2 + d2) := by
      dsimp [fe, πs, π]; rw [E34TwoAxis.affine_segSum, Nat.one_mul, h2, show 2 * (d2 / 2 + 1) = d2 + 1 by omega]
    rw [hs1, hs2] at hxy
    have hq1 := divisorSnake_shift_segSum_div_even m g s u1 d1 hg hdvd hu1 hd1 hm1
    have hq2 := divisorSnake_shift_segSum_div_even m g s u2 d2 hg hdvd hu2 hd2 hm2
    have hd_eq : d1 / 2 = d2 / 2 := by
      have := congrArg (· / (2 * m + 1 + 2 * s)) hxy
      rw [hq1, hq2] at this; omega
    dsimp [πs, π] at hxy ⊢
    rw [E34TwoAxis.affine_segSum, E34TwoAxis.affine_segSum, Nat.one_mul, Nat.one_mul] at hxy
    have : d1 + 1 = d2 + 1 := by omega
    rw [this] at hxy; omega

/-- **Exact `v + s` Odd/Even Overlap Ramp on Divisor-Snakes (`ALL-AFFINE`, `PAIRED`):**
    For every `m = g * q` (`1 ≤ g`, `1 ≤ q`) and every shift `s : Nat`,
    `oddEvenOverlap (2 * m) (affineSeq 1 s (divisorSnake m g))` equals:
    - `s * (q - 1)` when `1 ≤ s ≤ g - 1`, and
    - `0` when `s = 0` or `g ≤ s`. -/
theorem divisorSnake_affine_oddEvenOverlap_shift (m g q s : Nat)
    (hg : 1 ≤ g) (hq : 1 ≤ q) (hm : m = g * q) :
    (1 ≤ s ∧ s ≤ g - 1 →
      oddEvenOverlap (2 * m) (affineSeq 1 s (divisorSnake m g)) = s * (q - 1)) ∧
    ((s = 0 ∨ g ≤ s) →
      oddEvenOverlap (2 * m) (affineSeq 1 s (divisorSnake m g)) = 0) := by
  subst hm
  have hdvd : g ∣ g * q := ⟨q, rfl⟩
  let π := divisorSnake (g * q) g
  let πs := affineSeq 1 s π
  let Ms := 2 * (g * q) + 1 + 2 * s
  have hMs_pos : 0 < Ms := by dsimp [Ms]; omega
  have hpos_πs : ∀ i, i < 2 * (g * q) → 1 ≤ πs i := by
    intro i hi; dsimp [πs, π, affineSeq]
    have := (divisorSnake_isPerm (g * q) g hg hdvd).1 i hi; omega
  let Tov : List Nat := (List.range (q - 1)).flatMap fun t =>
    (List.range s).map fun j => (g * t + (j + 1)) * Ms + (2 * g * t + g + (j + 1))
  -- Exact characterization of elements in `oddLenRuns πs ∩ evenLenRuns πs`
  have hov_iff : ∀ x, (x ∈ oddLenRuns (2 * (g * q)) πs ∧ x ∈ evenLenRuns (2 * (g * q)) πs) ↔
      (1 ≤ s ∧ s ≤ g - 1 ∧ x ∈ Tov) := by
    intro x
    constructor
    · rintro ⟨ho, he⟩
      obtain ⟨u1, d1, hu1, hd1, hm1, hxeq1⟩ := (mem_oddLenRuns_iff_local (2 * (g * q)) πs x).mp ho
      obtain ⟨u2, d2, hu2, hd2, hm2, hxeq2⟩ := (mem_evenLenRuns_iff_local (2 * (g * q)) πs x).mp he
      let r1 := d1 / 2
      let r2 := d2 / 2 + 1
      have hq1 := divisorSnake_shift_segSum_div_odd (g * q) g s u1 d1 hg hdvd hu1 hd1 hm1
      have hq2 := divisorSnake_shift_segSum_div_even (g * q) g s u2 d2 hg hdvd hu2 hd2 hm2
      rw [← hxeq1] at hq1; rw [← hxeq2] at hq2
      have hr_eq : r1 = r2 := by dsimp [r1, r2]; rw [← hq1, ← hq2]
      -- Odd run form
      have hodd_form : ∃ rem1, 1 + s ≤ rem1 ∧ rem1 ≤ 2 * (g * q) + s ∧ x = r1 * Ms + rem1 ∧
          ((∃ k, r1 ≤ k ∧ k < g * q ∧ rem1 = divisorSnakeA g k + s) ∨
           (∃ i, i + r1 < g * q ∧ rem1 = 2 * (g * q) + 1 - divisorSnakeA g i + s)) := by
        have hseg1 := E34OE.seg_eq πs u1 d1
        rcases Nat.mod_two_eq_zero_or_one u1 with hu1_0 | hu1_1
        · let i1 := u1 / 2
          have e1 : u1 = 2 * i1 := by omega
          have e2 : u1 + (d1 + 1) = 2 * (i1 + r1) + 1 := by omega
          rw [e2, e1, divisorSnake_shift_prefix_even (g * q) g s i1 hg hdvd (by omega),
              divisorSnake_shift_prefix_odd (g * q) g s (i1 + r1) hg hdvd (by omega)] at hseg1
          have hb := divisorSnakeA_bounds (g * q) g (i1 + r1) hg hdvd (by omega)
          have hm' : (i1 + r1) * Ms = i1 * Ms + r1 * Ms := Nat.add_mul i1 r1 Ms
          refine ⟨divisorSnakeA g (i1 + r1) + s, by omega, by omega, ?_, Or.inl ⟨i1 + r1, by omega, by omega, rfl⟩⟩
          rw [hxeq1, e1]; dsimp [Ms] at hm' ⊢; omega
        · let i1 := u1 / 2
          have e1 : u1 = 2 * i1 + 1 := by omega
          have e2 : u1 + (d1 + 1) = 2 * (i1 + r1 + 1) := by omega
          rw [e2, e1, divisorSnake_shift_prefix_odd (g * q) g s i1 hg hdvd (by omega),
              divisorSnake_shift_prefix_even (g * q) g s (i1 + r1 + 1) hg hdvd (by omega)] at hseg1
          have hb := divisorSnakeA_bounds (g * q) g i1 hg hdvd (by omega)
          have hm' : (i1 + r1 + 1) * Ms = i1 * Ms + r1 * Ms + Ms := by grind
          refine ⟨2 * (g * q) + 1 - divisorSnakeA g i1 + s, by omega, by omega, ?_, Or.inr ⟨i1, by omega, rfl⟩⟩
          rw [hxeq1, e1]; dsimp [Ms] at hm' ⊢; omega
      obtain ⟨rem1, hrem1_lo, hrem1_hi, hx_odd, hrem1_cases⟩ := hodd_form
      -- Even run form
      have hseg2 := E34OE.seg_eq πs u2 d2
      rcases Nat.mod_two_eq_zero_or_one u2 with hu2_0 | hu2_1
      · exfalso
        let i2 := u2 / 2
        have e1 : u2 = 2 * i2 := by omega
        have e2 : u2 + (d2 + 1) = 2 * (i2 + r2) := by omega
        rw [e2, e1, divisorSnake_shift_prefix_even (g * q) g s i2 hg hdvd (by omega),
            divisorSnake_shift_prefix_even (g * q) g s (i2 + r2) hg hdvd (by omega)] at hseg2
        have hm' : (i2 + r2) * Ms = i2 * Ms + r2 * Ms := Nat.add_mul i2 r2 Ms
        have hx_ev : x = r2 * Ms := by rw [hxeq2, e1]; dsimp [Ms] at hm' ⊢; omega
        rw [hr_eq] at hx_odd; omega
      · let i2 := u2 / 2
        have e1 : u2 = 2 * i2 + 1 := by omega
        have e2 : u2 + (d2 + 1) = 2 * (i2 + r2) + 1 := by omega
        rw [e2, e1, divisorSnake_shift_prefix_odd (g * q) g s i2 hg hdvd (by omega),
            divisorSnake_shift_prefix_odd (g * q) g s (i2 + r2) hg hdvd (by omega)] at hseg2
        have hmono := divisorSnakeA_strict_mono g i2 (i2 + r2) hg (by omega)
        have hb1 := divisorSnakeA_bounds (g * q) g i2 hg hdvd (by omega)
        have hb2 := divisorSnakeA_bounds (g * q) g (i2 + r2) hg hdvd (by omega)
        have hm' : (i2 + r2) * Ms = i2 * Ms + r2 * Ms := Nat.add_mul i2 r2 Ms
        have hx_ev : x = r2 * Ms + (divisorSnakeA g (i2 + r2) - divisorSnakeA g i2) := by
          rw [hxeq2, e1]; dsimp [Ms] at hm' ⊢; omega
        have hrem_eq : rem1 = divisorSnakeA g (i2 + r2) - divisorSnakeA g i2 := by
          rw [hr_eq] at hx_odd; omega
        have hdiff := divisorSnakeA_diff_cases g i2 r2 hg
        let t := r2 / g
        let u := r2 % g
        have hu_lt : u < g := Nat.mod_lt r2 (by omega)
        have hr2_dm : r2 = g * t + u := (Nat.div_add_mod r2 g).symm
        -- Upper bound on `2*g*t + g + u` vs `2*(g*q) + 1 - a_i`
        have hcomp_gt : ∀ i, i + r2 < g * q → 2 * g * t + g + u < 2 * (g * q) + 1 - divisorSnakeA g i := by
          intro i hir
          have ht_lt : t < q := Nat.div_lt_of_lt_mul (by omega)
          have hmax : i ≤ g * (q - 1 - t) + (g - 1 - u) := by
            have : g * (q - 1 - t) + g * t + g = g * q := by
              have h1 : (q - 1 - t) + t + 1 = q := by omega
              calc g * (q - 1 - t) + g * t + g = g * ((q - 1 - t) + t + 1) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                _ = g * q := by rw [h1]
            omega
          have ha_le : divisorSnakeA g i ≤ divisorSnakeA g (g * (q - 1 - t) + (g - 1 - u)) := by
            by_cases he : i = g * (q - 1 - t) + (g - 1 - u)
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (divisorSnakeA_strict_mono g i _ hg (by omega))
          have ha_val : divisorSnakeA g (g * (q - 1 - t) + (g - 1 - u)) = 2 * g * (q - 1 - t) + (g - 1 - u) + 1 := by
            unfold divisorSnakeA
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.add_zero]
          have hmul2 : 2 * g * (q - 1 - t) + 2 * g * t + 2 * g = 2 * (g * q) := by
            have h1 : (q - 1 - t) + t + 1 = q := by omega
            calc 2 * g * (q - 1 - t) + 2 * g * t + 2 * g = 2 * g * ((q - 1 - t) + t + 1) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
              _ = 2 * g * q := by rw [h1]
              _ = 2 * (g * q) := Nat.mul_assoc 2 g q
          omega
        rcases hrem1_cases with ⟨k, hkr1, hkm, rfl⟩ | ⟨i, hir1, rfl⟩
        · have hkr2 : r2 ≤ k := by omega
          rcases hdiff with ⟨_, hval⟩ | ⟨hge_g, hu1', hval⟩
          · exfalso
            have ha_ge : divisorSnakeA g r2 ≤ divisorSnakeA g k := by
              by_cases he : r2 = k
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (divisorSnakeA_strict_mono g r2 k hg (by omega))
            have ha_r2 : divisorSnakeA g r2 = 2 * g * t + u + 1 := rfl
            rw [hval] at hrem_eq
            dsimp [t, u] at ha_r2 ⊢
            omega
          · -- Must have `t + 1 < q` since `i2 % g + u ≥ g` and `i2 + r2 < g * q`
            rw [hval] at hrem_eq
            have ht1_lt : t + 1 < q := by
              have hi2_dm : i2 = g * (i2 / g) + i2 % g := (Nat.div_add_mod i2 g).symm
              have hle_iq : g * (i2 / g + t + 1) ≤ i2 + r2 := by
                have h1 : g * (i2 / g + t + 1) = g * (i2 / g) + g * t + g := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                dsimp [t, u] at h1 hr2_dm ⊢; omega
              have hlt_q : i2 / g + t + 1 < q := by
                apply Classical.byContradiction; intro hge
                have := Nat.mul_le_mul_left g (show q ≤ i2 / g + t + 1 by omega); omega
              have hy0 : 0 ≤ i2 / g := Nat.zero_le _
              dsimp [t] at hlt_q ⊢; omega
            -- `k / g = t`
            have hkg_ge : t ≤ k / g := by
              apply Classical.byContradiction; intro hlt
              have h1 := Nat.mul_le_mul_left g (show k / g + 1 ≤ t by omega)
              have : g * (k / g + 1) = g * (k / g) + g := by rw [Nat.mul_add, Nat.mul_one]
              have hkdm := Nat.div_add_mod k g
              have hkmod := Nat.mod_lt k (by omega : 0 < g)
              omega
            have hkg_le : k / g ≤ t := by
              apply Classical.byContradiction; intro hgt
              have h1 := Nat.mul_le_mul_left (2 * g) (show t + 1 ≤ k / g by omega)
              have : 2 * g * (t + 1) = 2 * g * t + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
              unfold divisorSnakeA at hrem_eq
              dsimp [t, u] at h1 this hu_lt ⊢
              omega
            have hkg_eq : k / g = t := by omega
            have hkm_ge : u ≤ k % g := by
              have hkdm := Nat.div_add_mod k g; rw [hkg_eq] at hkdm; omega
            have hkm_lt : k % g < g := Nat.mod_lt k (by omega)
            have heq_rem : 2 * g * t + k % g + 1 + s = 2 * g * t + g + u := by
              unfold divisorSnakeA at hrem_eq; rw [hkg_eq] at hrem_eq
              dsimp [t, u] at hrem_eq ⊢; omega
            have hs_ge1 : 1 ≤ s := by omega
            have hs_le : s ≤ g - 1 := by omega
            refine ⟨hs_ge1, hs_le, ?_⟩
            dsimp [Tov]
            simp only [List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨t, by omega, u - 1, by omega, ?_⟩
            have eu : u - 1 + 1 = u := by omega
            rw [eu, ← hr2_dm, hx_ev, hval]
        · exfalso
          have hgt := hcomp_gt i (by omega)
          rcases hdiff with ⟨_, hval⟩ | ⟨_, _, hval⟩ <;> (rw [hval] at hrem_eq; dsimp [t, u] at hgt; omega)
    · rintro ⟨hs1, hs2, hmem⟩
      dsimp [Tov] at hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      obtain ⟨t, ht, j, hj, rfl⟩ := hmem
      let r := g * t + (j + 1)
      have hr_lt : r < g * q := by
        have h1 : g * (t + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
        have : g * (t + 1) = g * t + g := by rw [Nat.mul_add, Nat.mul_one]
        omega
      constructor
      · -- Odd run witness: `k = g * t + (g + j - s)`, `u = 2 * (k - r)`, `d = 2 * r`
        let k := g * t + (g + j - s)
        have hk_ge : r ≤ k := by dsimp [k, r]; omega
        have hk_lt : k < g * q := by
          have h1 : g * (t + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
          have : g * (t + 1) = g * t + g := by rw [Nat.mul_add, Nat.mul_one]
          dsimp [k]; omega
        rw [mem_oddLenRuns_iff_local]
        refine ⟨2 * (k - r), 2 * r, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq πs (2 * (k - r)) (2 * r)
        have e1 : 2 * (k - r) + (2 * r + 1) = 2 * k + 1 := by omega
        rw [e1, divisorSnake_shift_prefix_even (g * q) g s (k - r) hg hdvd (by omega),
            divisorSnake_shift_prefix_odd (g * q) g s k hg hdvd hk_lt] at hseg
        have hm' : k * Ms = (k - r) * Ms + r * Ms := by
          have : (k - r) + r = k := by omega
          calc k * Ms = ((k - r) + r) * Ms := by rw [this]
            _ = (k - r) * Ms + r * Ms := Nat.add_mul (k - r) r Ms
        have hak : divisorSnakeA g k = 2 * g * t + (g + j - s) + 1 := by
          unfold divisorSnakeA; dsimp [k]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [Nat.add_zero]
        rw [hak] at hseg
        dsimp [r, Ms] at hm' hseg ⊢; omega
      · -- Even run witness: `i = g - 1`, `u = 2 * (g - 1) + 1`, `d = 2 * r - 1`
        have hir_lt : (g - 1) + r < g * q := by
          have h1 : g * (t + 2) ≤ g * q := Nat.mul_le_mul_left g (by omega)
          have : g * (t + 2) = g * t + 2 * g := by rw [Nat.mul_add, Nat.mul_comm g 2]
          dsimp [r]; omega
        rw [mem_evenLenRuns_iff_local]
        refine ⟨2 * (g - 1) + 1, 2 * r - 1, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq πs (2 * (g - 1) + 1) (2 * r - 1)
        have e1 : 2 * (g - 1) + 1 + (2 * r - 1 + 1) = 2 * ((g - 1) + r) + 1 := by dsimp [r]; omega
        rw [e1, divisorSnake_shift_prefix_odd (g * q) g s (g - 1) hg hdvd (by omega),
            divisorSnake_shift_prefix_odd (g * q) g s ((g - 1) + r) hg hdvd hir_lt] at hseg
        have hm' : ((g - 1) + r) * Ms = (g - 1) * Ms + r * Ms := Nat.add_mul (g - 1) r Ms
        have ha1 : divisorSnakeA g (g - 1) = g := by
          unfold divisorSnakeA
          rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have ha2 : divisorSnakeA g ((g - 1) + r) = 2 * g * (t + 1) + j + 1 := by
          unfold divisorSnakeA
          have er : (g - 1) + r = g * (t + 1) + j := by
            have : g * (t + 1) = g * t + g := by rw [Nat.mul_add, Nat.mul_one]
            dsimp [r]; omega
          rw [er, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2g : 2 * g * (t + 1) = 2 * g * t + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        rw [ha1, ha2] at hseg
        dsimp [r, Ms] at hm' hseg ⊢; omega
  -- Now conclude both branches!
  constructor
  · rintro ⟨hs1, hs2⟩
    let T := rangeSum πs 0 (2 * (g * q))
    let Uov := ((List.range T).map (· + 1)).filter
      (fun x => decide (1 ≤ runMultOdd (2 * (g * q)) πs x ∧ 1 ≤ runMultEven (2 * (g * q)) πs x))
    have hUov_len : Uov.length = oddEvenOverlap (2 * (g * q)) πs := by
      dsimp [Uov]
      rw [sumTo_filter_length]
      unfold oddEvenOverlap
      have hcongr : ∀ (f1 f2 : Nat → Nat) (k : Nat), (∀ i, i < k → f1 i = f2 i) → E34OE.sumTo f1 k = E34OE.sumTo f2 k := by
        intro f1 f2 k; induction k with
        | zero => intro _; rfl
        | succ k ih => intro h; simp only [E34OE.sumTo, ih (fun i hi => h i (by omega)), h k (by omega)]
      apply hcongr; intro x _
      by_cases hc : 1 ≤ runMultOdd (2 * (g * q)) πs (x + 1) ∧ 1 ≤ runMultEven (2 * (g * q)) πs (x + 1) <;> simp [hc]
    have hUov_nd : Uov.Nodup :=
      nodup_filter_local _ _ (E34TwoAxis.nodup_range_map (· + 1) T (fun _ _ _ _ h => by omega))
    have hTov_len : Tov.length = s * (q - 1) := by
      dsimp [Tov]
      have hgen : ∀ k, ((List.range k).flatMap fun t =>
          (List.range s).map fun j => (g * t + (j + 1)) * Ms + (2 * g * t + g + (j + 1))).length = s * k := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
          rw [Nat.mul_succ]
      exact hgen (q - 1)
    have hTov_nd : Tov.Nodup := by
      dsimp [Tov]
      have hgen : ∀ k, k ≤ q - 1 →
          ((List.range k).flatMap fun t =>
            (List.range s).map fun j => (g * t + (j + 1)) * Ms + (2 * g * t + g + (j + 1))).Nodup := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hnd1 := ih (by omega)
          have hrem_lt : ∀ t j, t < q - 1 → j < s → 2 * g * t + g + (j + 1) < Ms := by
            intro t j ht hj
            have h1 : g * (t + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
            have : 2 * g * t + 2 * g = 2 * (g * (t + 1)) := by grind
            dsimp [Ms]; omega
          have hnd2 : ((List.range s).map fun j => (g * k + (j + 1)) * Ms + (2 * g * k + g + (j + 1))).Nodup :=
            E34TwoAxis.nodup_range_map _ _ (fun j1 j2 hj1 hj2 heq => by
              have hq1 : ((g * k + (j1 + 1)) * Ms + (2 * g * k + g + (j1 + 1))) / Ms = g * k + (j1 + 1) := by
                rw [Nat.mul_comm, Nat.mul_add_div hMs_pos, Nat.div_eq_of_lt (hrem_lt k j1 (by omega) hj1), Nat.add_zero]
              have hq2 : ((g * k + (j2 + 1)) * Ms + (2 * g * k + g + (j2 + 1))) / Ms = g * k + (j2 + 1) := by
                rw [Nat.mul_comm, Nat.mul_add_div hMs_pos, Nat.div_eq_of_lt (hrem_lt k j2 (by omega) hj2), Nat.add_zero]
              rw [heq] at hq1; omega)
          have hdj : ∀ x ∈ ((List.range k).flatMap fun t =>
                (List.range s).map fun j => (g * t + (j + 1)) * Ms + (2 * g * t + g + (j + 1))),
              x ∉ ((List.range s).map fun j => (g * k + (j + 1)) * Ms + (2 * g * k + g + (j + 1))) := by
            intro x hx1 hx2
            simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
            obtain ⟨t, ht, j1, hj1, rfl⟩ := hx1
            obtain ⟨j2, hj2, heq⟩ := hx2
            have hq1 : ((g * t + (j1 + 1)) * Ms + (2 * g * t + g + (j1 + 1))) / Ms = g * t + (j1 + 1) := by
              rw [Nat.mul_comm, Nat.mul_add_div hMs_pos, Nat.div_eq_of_lt (hrem_lt t j1 (by omega) hj1), Nat.add_zero]
            have hq2 : ((g * k + (j2 + 1)) * Ms + (2 * g * k + g + (j2 + 1))) / Ms = g * k + (j2 + 1) := by
              rw [Nat.mul_comm, Nat.mul_add_div hMs_pos, Nat.div_eq_of_lt (hrem_lt k j2 (by omega) hj2), Nat.add_zero]
            rw [heq] at hq2
            have hle : g * (t + 1) ≤ g * k := Nat.mul_le_mul_left g (by omega)
            have : g * (t + 1) = g * t + g := by rw [Nat.mul_add, Nat.mul_one]
            omega
          exact nodup_append_local _ _ hnd1 hnd2 hdj
      exact hgen (q - 1) (Nat.le_refl _)
    have hsub1 : ∀ x ∈ Uov, x ∈ Tov := by
      intro x hx
      rw [List.mem_filter] at hx
      have ⟨ho, he⟩ := of_decide_eq_true hx.2
      have hmo := (mem_iff_countP_pos_local (oddLenRuns (2 * (g * q)) πs) x).mpr ho
      have hme := (mem_iff_countP_pos_local (evenLenRuns (2 * (g * q)) πs) x).mpr he
      exact ((hov_iff x).mp ⟨hmo, hme⟩).2.2
    have hsub2 : ∀ x ∈ Tov, x ∈ Uov := by
      intro x hx
      have ⟨hmo, hme⟩ := (hov_iff x).mpr ⟨hs1, hs2, hx⟩
      obtain ⟨u, d, hu, hd, _, hxe⟩ := (mem_oddLenRuns_iff_local (2 * (g * q)) πs x).mp hmo
      have hbd : 1 ≤ x ∧ x ≤ T := by
        rw [hxe]
        exact E34OE.sum_bounds (2 * (g * q)) πs hpos_πs _ (by
          simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨u, hu, d, hd, rfl⟩)
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true ⟨(mem_iff_countP_pos_local _ x).mp hmo, (mem_iff_countP_pos_local _ x).mp hme⟩⟩
      simp only [List.mem_map, List.mem_range]
      exact ⟨x - 1, by omega, by omega⟩
    have hle1 := E34OE.length_le_of_nodup_subset hUov_nd hsub1
    have hle2 := E34OE.length_le_of_nodup_subset hTov_nd hsub2
    dsimp [πs, π] at hUov_len
    rw [← hUov_len, ← hTov_len]
    omega
  · intro houtside
    rw [oddEvenOverlap_eq_zero_iff (2 * (g * q)) πs hpos_πs]
    intro x ho he
    have ⟨hs1, hs2, _⟩ := (hov_iff x).mp ⟨ho, he⟩
    omega

/-- **Exact `v + s` Unfreezing Ramp on Divisor-Snakes (`ALL-AFFINE`, `PAIRED`):**
    For every `m = g * q` (`1 ≤ g`, `1 ≤ q`) and every shift `s : Nat`:
    - For `1 ≤ s ≤ g - 1`: `affineDistinctCount 1 s (2 * m) (divisorSnake m g) + s * (q - 1) = sameLenCount (2 * m) (divisorSnake m g)`
      (equivalently `affineDistinctCount 1 s (2 * m) (divisorSnake m g) = sameLenCount (2 * m) (divisorSnake m g) - s * (q - 1)`).
    - For `s = 0` or `g ≤ s`: `affineDistinctCount 1 s (2 * m) (divisorSnake m g) = sameLenCount (2 * m) (divisorSnake m g)`. -/
theorem divisorSnake_shift_ramp (m g q s : Nat)
    (hg : 1 ≤ g) (hq : 1 ≤ q) (hm : m = g * q) :
    (1 ≤ s ∧ s ≤ g - 1 →
      affineDistinctCount 1 s (2 * m) (divisorSnake m g) + s * (q - 1) =
        sameLenCount (2 * m) (divisorSnake m g) ∧
      affineDistinctCount 1 s (2 * m) (divisorSnake m g) =
        sameLenCount (2 * m) (divisorSnake m g) - s * (q - 1)) ∧
    ((s = 0 ∨ g ≤ s) →
      affineDistinctCount 1 s (2 * m) (divisorSnake m g) =
        sameLenCount (2 * m) (divisorSnake m g)) := by
  have hdvd : g ∣ m := ⟨q, hm⟩
  have hpos_π : ∀ i, i < 2 * m → 1 ≤ divisorSnake m g i :=
    fun i hi => (divisorSnake_isPerm m g hg hdvd).1 i hi |>.1
  have hpos_πs : ∀ i, i < 2 * m → 1 ≤ affineSeq 1 s (divisorSnake m g) i := by
    intro i hi; unfold affineSeq; have := hpos_π i hi; omega
  have hie_s := distinctSumCount_eq_odd_plus_even_sub_overlap (2 * m) (affineSeq 1 s (divisorSnake m g)) hpos_πs
  have hie_0 := distinctSumCount_eq_odd_plus_even_sub_overlap (2 * m) (divisorSnake m g) hpos_π
  have hI0 : oddEvenOverlap (2 * m) (divisorSnake m g) = 0 :=
    (oddEvenOverlap_eq_zero_iff (2 * m) _ hpos_π).mpr (divisorSnake_oddEvenOverlap_zero m g hg hdvd)
  have hpar := divisorSnake_shift_parity_counts_eq m g s hg hdvd
  have hE0 := divisorSnake_distinctSumCount_eq_sameLen m g hg hdvd
  have hov := divisorSnake_affine_oddEvenOverlap_shift m g q s hg hq hm
  have hbase : affineDistinctCount 1 s (2 * m) (divisorSnake m g) +
      oddEvenOverlap (2 * m) (affineSeq 1 s (divisorSnake m g)) =
      sameLenCount (2 * m) (divisorSnake m g) := by
    unfold affineDistinctCount
    omega
  constructor
  · intro hs
    have h1 := hov.1 hs
    omega
  · intro hs
    have h2 := hov.2 hs
    omega

/-! ## Section 4: Complete Universal `A ≥ 1` Affine Freeze Classification on `S_{2m}` -/

private theorem gcd_reduce_coprime (A B : Nat) (hA : 1 ≤ A) :
    let d := Nat.gcd A B
    1 ≤ d ∧ d * (A / d) = A ∧ d * (B / d) = B ∧ 1 ≤ A / d ∧ Nat.gcd (A / d) (B / d) = 1 := by
  let d := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B (by omega)
  have hdA : d ∣ A := Nat.gcd_dvd_left A B
  have hdB : d ∣ B := Nat.gcd_dvd_right A B
  have hmulA : d * (A / d) = A := Nat.mul_div_cancel' hdA
  have hmulB : d * (B / d) = B := Nat.mul_div_cancel' hdB
  have hA'_pos : 1 ≤ A / d := by
    cases h : A / d with
    | zero => rw [h, Nat.mul_zero] at hmulA; omega
    | succ _ => omega
  have hcop : Nat.gcd (A / d) (B / d) = 1 := by
    let e := Nat.gcd (A / d) (B / d)
    have heA : e ∣ A / d := Nat.gcd_dvd_left _ _
    have heB : e ∣ B / d := Nat.gcd_dvd_right _ _
    have hdeA : d * e ∣ A := by
      obtain ⟨k, hk⟩ := heA
      exact ⟨k, by rw [← hmulA, hk, Nat.mul_assoc]⟩
    have hdeB : d * e ∣ B := by
      obtain ⟨k, hk⟩ := heB
      exact ⟨k, by rw [← hmulB, hk, Nat.mul_assoc]⟩
    have hde_dvd : d * e ∣ d := Nat.dvd_gcd hdeA hdeB
    have hle : d * e ≤ d := Nat.le_of_dvd hd_pos hde_dvd
    have he_pos : 0 < e := Nat.gcd_pos_of_pos_left (B / d) (by omega)
    have hge : d * 1 ≤ d * e := Nat.mul_le_mul_left d (by omega)
    have he1 : e = 1 := by
      by_cases hgt : 2 ≤ e
      · have := Nat.mul_le_mul_left d hgt; omega
      · omega
    exact he1
  exact ⟨by omega, hmulA, hmulB, hA'_pos, hcop⟩

/-- **Universal `2v + B` (`B` odd) Freeze on Every Divisor-Snake (`ALL-AFFINE`, `PAIRED`):**
    For every `m, g` with `1 ≤ g`, `g ∣ m`, and every odd `B`,
    `affineDistinctCount 2 B (2 * m) (divisorSnake m g) = sameLenCount (2 * m) (divisorSnake m g)`. -/
theorem divisorSnake_two_v_plus_odd_freeze (m g B : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hB : B % 2 = 1) :
    affineDistinctCount 2 B (2 * m) (divisorSnake m g) =
      sameLenCount (2 * m) (divisorSnake m g) := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [E34TwoAxis.allConsecSums_affine_eq_map]
  apply E34TwoAxis.eraseDups_map_eq_of_inj
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hpar : (d1 + 1) % 2 = (d2 + 1) % 2 := by
    have hmod := congrArg (· % 2) heq
    have hm1 : (2 * segSum (divisorSnake m g) u1 (u1 + d1) + B * (d1 + 1)) % 2 = (d1 + 1) % 2 := by
      rw [Nat.mul_add_mod, Nat.mul_mod, hB, Nat.one_mul, Nat.mod_mod]
    have hm2 : (2 * segSum (divisorSnake m g) u2 (u2 + d2) + B * (d2 + 1)) % 2 = (d2 + 1) % 2 := by
      rw [Nat.mul_add_mod, Nat.mul_mod, hB, Nat.one_mul, Nat.mod_mod]
    omega
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · exfalso
      have hB_le : B * (d1 + 1) ≤ B * (d2 + 1) := Nat.mul_le_mul_left B (by omega)
      have hS_ge : segSum (divisorSnake m g) u2 (u2 + d2) ≤ segSum (divisorSnake m g) u1 (u1 + d1) := by omega
      have hdiv_le : segSum (divisorSnake m g) u2 (u2 + d2) / (2 * m + 1) ≤
          segSum (divisorSnake m g) u1 (u1 + d1) / (2 * m + 1) :=
        Nat.div_le_div_right hS_ge
      rcases Nat.mod_two_eq_zero_or_one d1 with h1 | h1
      · have hq1 := divisorSnake_segSum_div_odd m g u1 d1 hg hdvd hu1 hd1 h1
        have hq2 := divisorSnake_segSum_div_odd m g u2 d2 hg hdvd hu2 hd2 (by omega)
        omega
      · have hq1 := divisorSnake_segSum_div_even m g u1 d1 hg hdvd hu1 hd1 h1
        have hq2 := divisorSnake_segSum_div_even m g u2 d2 hg hdvd hu2 hd2 (by omega)
        omega
    · by_cases hgt : d2 < d1
      · exfalso
        have hB_le : B * (d2 + 1) ≤ B * (d1 + 1) := Nat.mul_le_mul_left B (by omega)
        have hS_ge : segSum (divisorSnake m g) u1 (u1 + d1) ≤ segSum (divisorSnake m g) u2 (u2 + d2) := by omega
        have hdiv_le : segSum (divisorSnake m g) u1 (u1 + d1) / (2 * m + 1) ≤
            segSum (divisorSnake m g) u2 (u2 + d2) / (2 * m + 1) :=
          Nat.div_le_div_right hS_ge
        rcases Nat.mod_two_eq_zero_or_one d1 with h1 | h1
        · have hq1 := divisorSnake_segSum_div_odd m g u1 d1 hg hdvd hu1 hd1 h1
          have hq2 := divisorSnake_segSum_div_odd m g u2 d2 hg hdvd hu2 hd2 (by omega)
          omega
        · have hq1 := divisorSnake_segSum_div_even m g u1 d1 hg hdvd hu1 hd1 h1
          have hq2 := divisorSnake_segSum_div_even m g u2 d2 hg hdvd hu2 hd2 (by omega)
          omega
      · omega
  rw [hL] at heq
  exact Prod.ext hL (by omega)

/-- **Universal `A ≥ 1` Affine Freeze for the Standard Snake (`g = m`):**
    For EVERY `m ≥ 1`, EVERY `A ≥ 1`, and EVERY `B : Nat`,
    `affineDistinctCount A B (2 * m) (divisorSnake m m) = sameLenCount (2 * m) (divisorSnake m m)`. -/
theorem snake_universal_affine_freeze (m A B : Nat) (hm : 1 ≤ m) (hA : 1 ≤ A) :
    affineDistinctCount A B (2 * m) (divisorSnake m m) =
      sameLenCount (2 * m) (divisorSnake m m) := by
  have hcop_case : ∀ A' B', 1 ≤ A' → Nat.gcd A' B' = 1 →
      affineDistinctCount A' B' (2 * m) (divisorSnake m m) =
        sameLenCount (2 * m) (divisorSnake m m) := by
    intro A' B' hA'1 hcop
    by_cases h1 : A' = 1
    · rw [h1]
      have hramp := divisorSnake_shift_ramp m m 1 B' hm (by decide) (by omega)
      by_cases hB0 : B' = 0 ∨ m ≤ B'
      · exact hramp.2 hB0
      · have := (hramp.1 (by omega)).1; simp at this; exact this
    · by_cases h2 : A' = 2
      · rw [h2]
        have hBodd : B' % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one B' with h0 | hodd
          · exfalso
            have h2dvd : 2 ∣ Nat.gcd 2 B' := Nat.dvd_gcd (Nat.dvd_refl 2) (Nat.dvd_of_mod_eq_zero h0)
            rw [← h2, hcop] at h2dvd
            have := Nat.le_of_dvd (by decide) h2dvd; omega
          · exact hodd
        exact divisorSnake_two_v_plus_odd_freeze m m B' hm (Nat.dvd_refl m) hBodd
      · exact E34TwoAxis.constPairSum_affine_eq_sameLen m A' B' (divisorSnake m m)
          (divisorSnake_constPairSum m m hm (Nat.dvd_refl m)) hcop (by omega)
  obtain ⟨hd1, hmulA, hmulB, hA'1, hcop⟩ := gcd_reduce_coprime A B hA
  have hred := E34TwoAxis.affine_gcd_invariance (Nat.gcd A B) (A / Nat.gcd A B) (B / Nat.gcd A B)
    (2 * m) (by omega) (divisorSnake m m)
  rw [hmulA, hmulB] at hred
  rw [hred]
  exact hcop_case (A / Nat.gcd A B) (B / Nat.gcd A B) hA'1 hcop

/-- **Universal `A ≥ 1` Affine Freeze for the Odd/Even Snake (`g = 1`):**
    For EVERY `m ≥ 1`, EVERY `A ≥ 1`, and EVERY `B : Nat`,
    `affineDistinctCount A B (2 * m) (divisorSnake m 1) = sameLenCount (2 * m) (divisorSnake m 1)`. -/
theorem snakeOddEven_universal_affine_freeze (m A B : Nat) (hm : 1 ≤ m) (hA : 1 ≤ A) :
    affineDistinctCount A B (2 * m) (divisorSnake m 1) =
      sameLenCount (2 * m) (divisorSnake m 1) := by
  have hcop_case : ∀ A' B', 1 ≤ A' → Nat.gcd A' B' = 1 →
      affineDistinctCount A' B' (2 * m) (divisorSnake m 1) =
        sameLenCount (2 * m) (divisorSnake m 1) := by
    intro A' B' hA'1 hcop
    by_cases h1 : A' = 1
    · rw [h1]
      exact (divisorSnake_shift_ramp m 1 m B' (by decide) hm (by omega)).2 (by omega)
    · by_cases h2 : A' = 2
      · rw [h2]
        have hBodd : B' % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one B' with h0 | hodd
          · exfalso
            have h2dvd : 2 ∣ Nat.gcd 2 B' := Nat.dvd_gcd (Nat.dvd_refl 2) (Nat.dvd_of_mod_eq_zero h0)
            rw [← h2, hcop] at h2dvd
            have := Nat.le_of_dvd (by decide) h2dvd; omega
          · exact hodd
        exact divisorSnake_two_v_plus_odd_freeze m 1 B' (by decide) (Nat.one_dvd m) hBodd
      · exact E34TwoAxis.constPairSum_affine_eq_sameLen m A' B' (divisorSnake m 1)
          (divisorSnake_constPairSum m 1 (by decide) (Nat.one_dvd m)) hcop (by omega)
  obtain ⟨hd1, hmulA, hmulB, hA'1, hcop⟩ := gcd_reduce_coprime A B hA
  have hred := E34TwoAxis.affine_gcd_invariance (Nat.gcd A B) (A / Nat.gcd A B) (B / Nat.gcd A B)
    (2 * m) (by omega) (divisorSnake m 1)
  rw [hmulA, hmulB] at hred
  rw [hred]
  exact hcop_case (A / Nat.gcd A B) (B / Nat.gcd A B) hA'1 hcop

/-- **Complete Universal `A ≥ 1` Affine Freeze Classification on `S_{2m}` (`ALL-AFFINE`, `PAIRED`):**
    For EVERY `m ≥ 1` and EVERY permutation `IsPerm (2 * m) π`, `π` is frozen at `sameLenCount`
    across ALL affine readings `A * v + B` (`A ≥ 1`, `B ≥ 0`) IF AND ONLY IF `π` (or its reversal)
    is `divisorSnake m m` (the standard snake) or `divisorSnake m 1` (the odd/even snake). -/
theorem universal_affine_freeze_iff_snake_or_snakeOddEven (m : Nat) (hm : 1 ≤ m)
    (π : Nat → Nat) (hp : IsPerm (2 * m) π) :
    (∀ A B : Nat, 1 ≤ A → affineDistinctCount A B (2 * m) π = sameLenCount (2 * m) π) ↔
      ((∀ i, i < 2 * m → π i = divisorSnake m m i) ∨
       (∀ i, i < 2 * m → revPerm (2 * m) π i = divisorSnake m m i) ∨
       (∀ i, i < 2 * m → π i = divisorSnake m 1 i) ∨
       (∀ i, i < 2 * m → revPerm (2 * m) π i = divisorSnake m 1 i)) := by
  constructor
  · intro hall
    -- Step 1: `A = 1, B = 0` gives `S_v(π) = E(π)`, hence `I(π) = 0`, hence `divisorSnake m g`.
    have h10 : distinctSumCount (2 * m) π = sameLenCount (2 * m) π := by
      have h := hall 1 0 (by decide)
      have haff : affineDistinctCount 1 0 (2 * m) π = distinctSumCount (2 * m) π := by
        unfold affineDistinctCount
        apply distinctSumCount_congr
        intro i _; unfold affineSeq; omega
      omega
    have hI0 := distinctSumCount_eq_sameLen_implies_oddEvenOverlap_zero (2 * m) π h10
    have hdisj := (oddEvenOverlap_eq_zero_iff (2 * m) π (fun i hi => (hp.1 i hi).1)).mp hI0
    obtain ⟨g, hg1, hdvd, hcases⟩ := zero_oddEvenOverlap_is_divisorSnake m hm π hp hdisj
    -- Step 2: `A = 1, B = 1` (`v + 1`) rules out all intermediate divisors `1 < g < m` via `divisorSnake_shift_ramp`.
    have h11_ds : affineDistinctCount 1 1 (2 * m) (divisorSnake m g) =
        sameLenCount (2 * m) (divisorSnake m g) := by
      have h11 := hall 1 1 (by decide)
      rcases hcases with h1 | h2
      · rw [← affineDistinctCount_congr 1 1 (2 * m) π (divisorSnake m g) h1,
            ← sameLenCount_congr (2 * m) π (divisorSnake m g) h1]
        exact h11
      · rw [← affineDistinctCount_congr 1 1 (2 * m) (revPerm (2 * m) π) (divisorSnake m g) h2,
            ← sameLenCount_congr (2 * m) (revPerm (2 * m) π) (divisorSnake m g) h2,
            affineDistinctCount_rev, sameLenCount_rev]
        exact h11
    obtain ⟨q, hmq⟩ := hdvd
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hmq; omega
      | succ _ => omega
    have hg_or_q : g = 1 ∨ q = 1 := by
      by_cases hg1' : g = 1
      · exact Or.inl hg1'
      · by_cases hq1' : q = 1
        · exact Or.inr hq1'
        · exfalso
          have hramp := (divisorSnake_shift_ramp m g q 1 hg1 hq1 hmq).1 (by omega)
          omega
    rcases hg_or_q with rfl | rfl
    · rcases hcases with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
    · have hgm : g = m := by omega
      subst hgm
      rcases hcases with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · intro hcases A B hA
    rcases hcases with h1 | h2 | h3 | h4
    · rw [affineDistinctCount_congr A B (2 * m) π _ h1, sameLenCount_congr (2 * m) π _ h1]
      exact snake_universal_affine_freeze m A B hm hA
    · rw [← affineDistinctCount_rev A B (2 * m) π, ← sameLenCount_rev (2 * m) π,
          affineDistinctCount_congr A B (2 * m) _ _ h2, sameLenCount_congr (2 * m) _ _ h2]
      exact snake_universal_affine_freeze m A B hm hA
    · rw [affineDistinctCount_congr A B (2 * m) π _ h3, sameLenCount_congr (2 * m) π _ h3]
      exact snakeOddEven_universal_affine_freeze m A B hm hA
    · rw [← affineDistinctCount_rev A B (2 * m) π, ← sameLenCount_rev (2 * m) π,
          affineDistinctCount_congr A B (2 * m) _ _ h4, sameLenCount_congr (2 * m) _ _ h4]
      exact snakeOddEven_universal_affine_freeze m A B hm hA

end E34DivisorSnakeRamp

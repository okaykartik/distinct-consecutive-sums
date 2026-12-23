/-
CrossingRuns.lean — sums above both part totals come only from runs that cross the junction.

Core Lean 4 only (no Mathlib).  Compile with:  lean CrossingRuns.lean

An arrangement is a list A ++ B.  A run is r with A ++ B = p ++ (r ++ s).

Proved here:
  * `crossing`      a run whose sum exceeds A.sum and B.sum is (a suffix of A) ++ (a prefix of B)
  * `topk`          k distinct naturals below N have sum at most k*N - k(k+1)/2
  * `piece_bound`   the same for the values c*x + d
  * `odds_first`    #34 with the odd values first (odd part 2x+1, even part 2x+2, x < m distinct):
                    a run with sum above both part totals takes the last k values of the odd part
                    and the first j of the even part, its sum has the parity of k, and
                      sum + k^2 + j^2 <= 2km + 2jm + j,   i.e.  sum <= k(2m - k) + j(2m + 1 - j)
  * `three_first`   the odd problem with the values 3 mod 4 first (4x+3 then 4x+1, x < h distinct):
                    such a run has sum = 3k + j (mod 4) and
                      sum + 2k^2 + 2j^2 + j <= 4kh + k + 4jh,   i.e.  sum <= k(4h+1-2k) + j(4h-1-2j)

So the sums above the part totals are indexed by pairs (k, j) in an explicit region, whatever
the order inside the two parts.  Not in Lean: the number of pairs in the region (lattice points
in a quarter disc, pi/32 * n^2 for the even sums of `odds_first`) and the comparison with the
number of targets.
-/

namespace CrossingRuns

theorem crossing (A B p r s : List Nat) (h : A ++ B = p ++ (r ++ s))
    (hA : A.sum < r.sum) (hB : B.sum < r.sum) :
    ∃ t u v w, A = t ++ u ∧ B = v ++ w ∧ r = u ++ v := by
  rcases List.append_eq_append_iff.1 h with ⟨c, hp, hB'⟩ | ⟨c, hA', hrs⟩
  · exfalso; subst hB'; simp [List.sum_append] at hB; omega
  · rcases List.append_eq_append_iff.1 hrs with ⟨d, hc, hs⟩ | ⟨d, hr, hB'⟩
    · exfalso; subst hc; subst hA'; simp [List.sum_append] at hA; omega
    · exact ⟨p, c, d, s, hA', hB', hr⟩

theorem sum_erase_add (l : List Nat) (a : Nat) (h : a ∈ l) : (l.erase a).sum + a = l.sum := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    by_cases hb : b = a
    · subst hb; simp; omega
    · have ha : a ∈ t := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hb
        · exact e
      have := ih ha
      simp [hb]; omega

/-- k distinct naturals below N have sum at most k*N - k(k+1)/2. -/
theorem topk : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) →
    2 * l.sum + l.length * (l.length + 1) ≤ 2 * l.length * N
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons a t => exact absurd (h a (by simp)) (by omega)
  | N+1, l, hn, h => by
    by_cases hm : N ∈ l
    · have ih := topk N (l.erase N) (hn.erase N) (fun x hx => by
        have hx' := (hn.mem_erase_iff).1 hx
        have := h x hx'.2
        have := hx'.1
        omega)
      have hl := List.length_erase_of_mem hm
      have hs := sum_erase_add l N hm
      have hpos : 0 < l.length := List.length_pos_of_mem hm
      obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
      rw [hl, hk] at ih
      rw [hk, ← hs]
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at *
      omega
    · have ih := topk N l hn (fun x hx => by
        have := h x hx
        have : x ≠ N := fun e => hm (e ▸ hx)
        omega)
      have : 2 * l.length * N ≤ 2 * l.length * (N+1) := Nat.mul_le_mul_left _ (by omega)
      omega

theorem sum_map_affine (c d : Nat) (l : List Nat) :
    (l.map (fun x => c * x + d)).sum = c * l.sum + d * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]; omega

/-- The top-k bound for the values c*x + d. -/
theorem piece_bound (c d N : Nat) (X : List Nat) (hn : X.Nodup) (hN : ∀ x ∈ X, x < N) :
    2 * (X.map (fun x => c * x + d)).sum + c * (X.length * (X.length + 1))
      ≤ c * (2 * X.length * N) + 2 * (d * X.length) := by
  have := Nat.mul_le_mul_left c (topk N X hn hN)
  rw [sum_map_affine]
  simp only [Nat.mul_add] at *
  have e : c * (2 * X.sum) = 2 * (c * X.sum) := Nat.mul_left_comm _ _ _
  omega

/-- #34 with the odd values first. -/
theorem odds_first (m : Nat) (X Y : List Nat) (hX : X.Nodup) (hY : Y.Nodup)
    (hXm : ∀ x ∈ X, x < m) (hYm : ∀ y ∈ Y, y < m) (p r s : List Nat)
    (h : X.map (fun x => 2 * x + 1) ++ Y.map (fun x => 2 * x + 2) = p ++ (r ++ s))
    (hA : (X.map (fun x => 2 * x + 1)).sum < r.sum)
    (hB : (Y.map (fun x => 2 * x + 2)).sum < r.sum) :
    ∃ X1 X2 Y1 Y2, X = X1 ++ X2 ∧ Y = Y1 ++ Y2 ∧
      r = X2.map (fun x => 2 * x + 1) ++ Y1.map (fun x => 2 * x + 2) ∧
      r.sum % 2 = X2.length % 2 ∧
      r.sum + X2.length * X2.length + Y1.length * Y1.length
        ≤ 2 * X2.length * m + 2 * Y1.length * m + Y1.length := by
  obtain ⟨t, u, v, w, hAu, hBv, hr⟩ := crossing _ _ p r s h hA hB
  obtain ⟨X1, X2, hXs, -, hu⟩ := List.map_eq_append_iff.1 hAu
  obtain ⟨Y1, Y2, hYs, hv, -⟩ := List.map_eq_append_iff.1 hBv
  refine ⟨X1, X2, Y1, Y2, hXs, hYs, by rw [hr, hu, hv], ?_, ?_⟩
  · rw [hr, ← hu, ← hv, List.sum_append, sum_map_affine, sum_map_affine]; omega
  · have hX2 : X2.Nodup := hX.sublist (hXs ▸ List.sublist_append_right X1 X2)
    have hY1 : Y1.Nodup := hY.sublist (hYs ▸ List.sublist_append_left Y1 Y2)
    have b1 := piece_bound 2 1 m X2 hX2 (fun x hx => hXm x (hXs ▸ List.mem_append_right X1 hx))
    have b2 := piece_bound 2 2 m Y1 hY1 (fun y hy => hYm y (hYs ▸ List.mem_append_left Y2 hy))
    rw [hr, ← hu, ← hv, List.sum_append]
    simp only [Nat.mul_add, Nat.mul_one] at b1 b2
    omega

/-- The odd problem with the values 3 mod 4 first. -/
theorem three_first (hh : Nat) (X Y : List Nat) (hX : X.Nodup) (hY : Y.Nodup)
    (hXm : ∀ x ∈ X, x < hh) (hYm : ∀ y ∈ Y, y < hh) (p r s : List Nat)
    (h : X.map (fun x => 4 * x + 3) ++ Y.map (fun x => 4 * x + 1) = p ++ (r ++ s))
    (hA : (X.map (fun x => 4 * x + 3)).sum < r.sum)
    (hB : (Y.map (fun x => 4 * x + 1)).sum < r.sum) :
    ∃ X1 X2 Y1 Y2, X = X1 ++ X2 ∧ Y = Y1 ++ Y2 ∧
      r = X2.map (fun x => 4 * x + 3) ++ Y1.map (fun x => 4 * x + 1) ∧
      r.sum % 4 = (3 * X2.length + Y1.length) % 4 ∧
      r.sum + 2 * (X2.length * X2.length) + 2 * (Y1.length * Y1.length) + Y1.length
        ≤ 4 * X2.length * hh + X2.length + 4 * Y1.length * hh := by
  obtain ⟨t, u, v, w, hAu, hBv, hr⟩ := crossing _ _ p r s h hA hB
  obtain ⟨X1, X2, hXs, -, hu⟩ := List.map_eq_append_iff.1 hAu
  obtain ⟨Y1, Y2, hYs, hv, -⟩ := List.map_eq_append_iff.1 hBv
  refine ⟨X1, X2, Y1, Y2, hXs, hYs, by rw [hr, hu, hv], ?_, ?_⟩
  · rw [hr, ← hu, ← hv, List.sum_append, sum_map_affine, sum_map_affine]; omega
  · have hX2 : X2.Nodup := hX.sublist (hXs ▸ List.sublist_append_right X1 X2)
    have hY1 : Y1.Nodup := hY.sublist (hYs ▸ List.sublist_append_left Y1 Y2)
    have b1 := piece_bound 4 3 hh X2 hX2 (fun x hx => hXm x (hXs ▸ List.mem_append_right X1 hx))
    have b2 := piece_bound 4 1 hh Y1 hY1 (fun y hy => hYm y (hYs ▸ List.mem_append_left Y2 hy))
    rw [hr, ← hu, ← hv, List.sum_append]
    simp only [Nat.mul_add, Nat.mul_one] at b1 b2
    have e1 : 4 * X2.length * hh = 2 * (2 * X2.length * hh) := by
      rw [Nat.mul_assoc 4, Nat.mul_assoc 2]; omega
    have e2 : 4 * Y1.length * hh = 2 * (2 * Y1.length * hh) := by
      rw [Nat.mul_assoc 4, Nat.mul_assoc 2]; omega
    omega

end CrossingRuns

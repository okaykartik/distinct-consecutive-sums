/-
StrictCount.lean — one coincidence of odd-sum runs makes the 7/16 bound strict.
Builds on OEUpper.lean (imported).  Core Lean 4 only.

  lean -o OEUpper.olean OEUpper.lean        (once, with LEAN_PATH set to this folder)
  lean StrictCount.lean

Proved here:
  * `count_ge_two`    two runs with different starts and one sum put that sum twice in the list of runs
  * `odd_strict`      a list with an odd value twice has fewer distinct odd values than odd entries
  * `strict_bound`    for positive values: if two runs with different starts have one odd sum, then
                        S + 1 <= floor(T/2) + #(runs with odd sum)
  * `oe_strict`       for an O || E permutation with such a coincidence:  16 S <= 7 n^2 + 16 n
                      (`oe_upper` gives 7 n^2 + 16 n + 16)
  * `oe_strict_small_pair`
                      an O || E permutation with an even number k >= 4 of odd values in front whose
                      second and third values sum to at most n has 16 S <= 7 n^2 + 16 n, with no
                      further hypothesis: that sum is one of the even values, and the runs from
                      position 1 up to it and from position 3 through it have one odd sum

Not here: a coincidence for every O || E permutation (the hypothesis of `oe_strict` is not always
met), and any loss of order n or n^2 from the pairs (ODD-7).
-/
import OEUpper

namespace E34OE

theorem sumTo_ge_one (f : Nat → Nat) (u : Nat) : ∀ N, u < N → f u ≤ sumTo f N := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h
    simp only [sumTo]
    by_cases e : u = N
    · subst e; omega
    · have := ih (by omega); omega

theorem sumTo_ge_two (f : Nat → Nat) (u w : Nat) (h : u < w) : ∀ N, w < N → f u + f w ≤ sumTo f N := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hw
    simp only [sumTo]
    by_cases e : w = N
    · subst e; have := sumTo_ge_one f u w h; omega
    · have := ih (by omega); omega

/-- Two runs with different starts and one sum: that sum occurs twice in the list of all runs. -/
theorem count_ge_two (n : Nat) (π : Nat → Nat) (u d u' d' : Nat) (huu : u < u')
    (h1 : u + d < n) (h2 : u' + d' < n) (heq : segSum π u (u + d) = segSum π u' (u' + d')) :
    2 ≤ (allConsecSums n π).count (segSum π u (u + d)) := by
  unfold allConsecSums
  rw [List.count_flatMap, sum_map_range]
  have key := sumTo_ge_two
    (List.count (segSum π u (u + d)) ∘ fun u => (List.range (n - u)).map fun d => segSum π u (u + d))
    u u' huu n (by omega)
  have c1 : 0 < List.count (segSum π u (u + d)) ((List.range (n - u)).map fun d => segSum π u (u + d)) :=
    List.count_pos_iff.2 (List.mem_map.2 ⟨d, List.mem_range.2 (by omega), rfl⟩)
  have c2 : 0 < List.count (segSum π u (u + d)) ((List.range (n - u')).map fun d => segSum π u' (u' + d)) :=
    List.count_pos_iff.2 (List.mem_map.2 ⟨d', List.mem_range.2 (by omega), heq.symm⟩)
  simp only [Function.comp] at key
  omega

/-- A list with an odd value twice has fewer distinct odd values than odd entries. -/
theorem odd_strict (L : List Nat) (s : Nat) (hs : s % 2 = 1) (hc : 2 ≤ L.count s) :
    L.eraseDups.countP (fun s => s % 2 == 1) + 1 ≤ L.countP (fun s => s % 2 == 1) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hp : (fun s => s % 2 == 1) s = true := by simp [hs]
  have hcF : (L.filter fun s => s % 2 == 1).count s = L.count s := List.count_filter hp
  have hmemF : s ∈ L.filter fun s => s % 2 == 1 := List.count_pos_iff.1 (by omega)
  have her := length_erase_lt hmemF
  have hle := length_le_of_nodup_subset
    (l₁ := L.eraseDups.filter fun s => s % 2 == 1)
    (l₂ := (L.filter fun s => s % 2 == 1).erase s)
    (List.Nodup.sublist List.filter_sublist (nodup_eraseDups L)) (by
      intro x hx
      rw [List.mem_filter] at hx
      have hxF : x ∈ L.filter fun s => s % 2 == 1 :=
        List.mem_filter.2 ⟨List.mem_eraseDups.mp hx.1, hx.2⟩
      by_cases e : x = s
      · subst e
        apply List.count_pos_iff.1
        rw [List.count_erase_self]
        omega
      · exact mem_erase_of_ne hxF e)
  omega

/-- The general bound, strict by one when two runs with different starts have one odd sum. -/
theorem strict_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (u d u' d' : Nat) (huu : u < u') (h1 : u + d < n) (h2 : u' + d' < n)
    (heq : segSum π u (u + d) = segSum π u' (u' + d')) (hs1 : segSum π u (u + d) % 2 = 1) :
    distinctSumCount n π + 1 ≤
      rangeSum π 0 n / 2 + (allConsecSums n π).countP (fun s => s % 2 == 1) := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP (fun s => s % 2 == 1)
    (l := (allConsecSums n π).eraseDups)
  have hodd := odd_strict (allConsecSums n π) _ hs1 (count_ge_two n π u d u' d' huu h1 h2 heq)
  have heven : (allConsecSums n π).eraseDups.countP
      (fun a => decide ¬(a % 2 == 1) = true) ≤ rangeSum π 0 n / 2 := by
    rw [List.countP_eq_length_filter]
    have hle := length_le_of_nodup_subset (l₂ := evensUpTo (rangeSum π 0 n))
      (l₁ := (allConsecSums n π).eraseDups.filter (fun a => decide ¬(a % 2 == 1) = true))
      (List.Nodup.sublist (List.filter_sublist (p := fun a => decide ¬(a % 2 == 1) = true)) hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨b1, b2⟩ := sum_bounds n π hpos x (hmem x hx.1)
        apply mem_evensUpTo _ x b1 b2
        rcases Nat.mod_two_eq_zero_or_one x with h | h
        · exact h
        · have := hx.2
          simp [h] at this)
    have hlen : (evensUpTo (rangeSum π 0 n)).length = rangeSum π 0 n / 2 := by
      simp [evensUpTo]
    omega
  unfold distinctSumCount
  omega

/-- The 7/16 bound for O ‖ E permutations, strict by one given such a coincidence. -/
theorem oe_strict (n k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hk : k ≤ n)
    (hodd : ∀ i, i < k → π i % 2 = 1) (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0)
    (u d u' d' : Nat) (huu : u < u') (h1 : u + d < n) (h2 : u' + d' < n)
    (heq : segSum π u (u + d) = segSum π u' (u' + d')) (hs1 : segSum π u (u + d) % 2 = 1) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 16 * n := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hS := strict_bound n π hpos u d u' d' huu h1 h2 heq hs1
  rw [oddRuns_eq n k π hk hodd heven] at hS
  have hT := total_le n π hp
  have hK := odd_count n k π hp hk hodd
  have hA := A_closed k
  -- atoms: X = (k+1)(k+1), W = n(k+1), R = n n, Y = (n-k)(k+1)
  have hB : 2 * ((n - k) * ((k + 1) / 2)) ≤ (n - k) * (k + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (n - k), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hY : (n - k) * (k + 1) + (k + 1) * (k + 1) = n * (k + 1) + (k + 1) := by
    rw [← Nat.add_mul]
    have : n - k + (k + 1) = n + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hW : 2 * (n * (k + 1)) ≤ n * n + 3 * n := by
    have h2 : 2 * (k + 1) ≤ n + 3 := by omega
    have h3 := Nat.mul_le_mul_left n h2
    have e1 : n * (2 * (k + 1)) = 2 * (n * (k + 1)) := Nat.mul_left_comm n 2 (k + 1)
    have e2 : n * (n + 3) = n * n + 3 * n := by rw [Nat.mul_add, Nat.mul_comm n 3]
    omega
  have hAM := amgm (n + 3) (2 * (k + 1))
  have e1 : (n + 3) * (2 * (k + 1)) = 2 * (n * (k + 1)) + 6 * (k + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have : n * (2 * k) = 2 * (n * k) := by rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    have : 3 * (2 * k) = 6 * k := by omega
    omega
  have e2 : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by simp only [Nat.add_mul, Nat.mul_add]; omega
  have e3 : (2 * (k + 1)) * (2 * (k + 1)) = 4 * ((k + 1) * (k + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_comm (k + 1) (2 * (k + 1)), Nat.mul_assoc, ← Nat.mul_assoc 2 2]
  have e4 : n * (n + 1) = n * n + n := by rw [Nat.mul_succ]
  rw [e1, e2, e3] at hAM
  rw [e4] at hT
  revert hA
  split
  all_goals intro hA; omega


/-- An O ‖ E permutation with an even number k ≥ 4 of odd values whose second and third values
    sum to at most n. -/
theorem oe_strict_small_pair (n k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hk : k ≤ n)
    (hodd : ∀ i, i < k → π i % 2 = 1) (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0)
    (hk3 : 3 ≤ k) (hk2 : k % 2 = 0) (hsmall : π 1 + π 2 ≤ n) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 16 * n := by
  have o1 := hodd 1 (by omega)
  have o2 := hodd 2 (by omega)
  obtain ⟨q, hq, hπq⟩ := hp.2.2 (π 1 + π 2) (by omega) hsmall
  have hqk : k ≤ q := by
    apply Classical.byContradiction; intro hc
    have := hodd q (by omega); omega
  -- run A: positions 1 .. q-1 ; run B: positions 3 .. q
  have eA := seg_eq π 1 (q - 2)
  have eB := seg_eq π 3 (q - 3)
  have a1 : 1 + (q - 2 + 1) = q := by omega
  have a2 : 3 + (q - 3 + 1) = q + 1 := by omega
  rw [a1] at eA; rw [a2] at eB
  have p3 : rangeSum π 0 3 = rangeSum π 0 1 + π 1 + π 2 := by simp [rangeSum]
  have pq : rangeSum π 0 (q + 1) = rangeSum π 0 q + π q := by simp [rangeSum]
  have par1 := pre_parity n k π hodd heven 1 (by omega)
  have parq := pre_parity n k π hodd heven q (by omega)
  have m1 : min 1 k = 1 := by omega
  have mq : min q k = k := by omega
  rw [m1] at par1; rw [mq] at parq
  have heq : segSum π 1 (1 + (q - 2)) = segSum π 3 (3 + (q - 3)) := by omega
  exact oe_strict n k π hp hk hodd heven 1 (q - 2) 3 (q - 3) (by omega) (by omega) (by omega) heq (by omega)

end E34OE

#print axioms E34OE.strict_bound
#print axioms E34OE.oe_strict_small_pair

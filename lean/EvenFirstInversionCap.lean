/-
  Erdős Problem #34: the cap of an arrangement with all even values first, with the exact cost of the order of
  the even values (claim CNT-75; `synthesis/effective_steps.tex`, Lemma 2 and Theorem 3).
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`, no custom `axiom`.

  Scope `E‖O`: permutations π of {1, …, 2m} on positions 0 … 2m-1 whose first m entries are the even values, in
  any order, and whose last m entries are the odd values, in any order.

  `winv π m` is W: the sum of π i - π j over the pairs i < j < m with π i > π j (the subtraction is the natural
  one, so the other pairs contribute 0).  It is 0 exactly for the increasing order.

  Main results:
  * `pre_tot_inversion` (the inversion identity): the sum of the prefix sums P(0), …, P(m-1) of the even part is
    its value for the increasing order, ∑ x(x+1), plus W.
  * `eo_flat_19_48_inv`: for n = 4h and an odd part in pairs of sum 4h (the hypotheses of
    `E34PairedSplit.eo_flat_19_48`, CNT-12 item 4):  48·n·S + 48·W ≤ 19 n³ + 48 n² + 8 n,
    that is S ≤ (19/48) n² + n + 1/6 - W/n.  With W = 0 this is `eo_flat_19_48` multiplied by n.
  * `even_first_cap` (Theorem 3 of the paper): for n = 2m and ANY order of the odd part, if
    B(2k) ≤ 2k·m + E for the sums B(2k) of the first 2k odd entries, then
        48·n·S + 48·W ≤ 19 n³ + 60 n² + 20 n + 24·n·E,
    that is S ≤ (19/48) n² - W/n + E/2 + 5n/4 + 5/12.  Only the upper half of the paper's flatness error is used.

  Not proved here: anything about arrangements that mix even and odd values, and nothing about the pair
  (CAND-28).
-/
import OEUpper
import Layouts
import PairedSplitBounds

set_option autoImplicit false

namespace E34EvenFirst

open E34OE E34PairedSplit

/-! ## 1. The weighted inversion sum and three triangular identities -/

/-- W: the sum over i < j < m of `e i - e j` (natural subtraction). -/
def winv (e : Nat → Nat) (m : Nat) : Nat := sumTo (fun j => sumTo (fun i => e i - e j) j) m

/-- The same sum with the roles exchanged: over i < j < m of `e j - e i`. -/
def winvUp (e : Nat → Nat) (m : Nat) : Nat := sumTo (fun j => sumTo (fun i => e j - e i) j) m

/-- The sum over all ordered pairs i, j < m of `e i - e j`: the sum of |e i - e j| over unordered pairs. -/
def absAll (e : Nat → Nat) (m : Nat) : Nat := sumTo (fun j => sumTo (fun i => e i - e j) m) m

/-- The sum of the prefix sums e 0 + … + e (j-1), j < m. -/
def preTot (e : Nat → Nat) (m : Nat) : Nat := sumTo (fun j => sumTo e j) m

theorem tri_point (e : Nat → Nat) (c : Nat) : ∀ N,
    sumTo (fun i => e i - c) N + N * c = sumTo (fun i => c - e i) N + sumTo e N := by
  intro N
  induction N with
  | zero => simp [sumTo]
  | succ N ih => simp only [sumTo, Nat.add_mul, Nat.one_mul]; omega

theorem winv_add_weighted (e : Nat → Nat) : ∀ m,
    winv e m + sumTo (fun j => j * e j) m = winvUp e m + preTot e m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := tri_point e (e m) m
    simp only [winv, winvUp, preTot, sumTo] at ih ⊢
    omega

theorem absAll_split (e : Nat → Nat) : ∀ m, absAll e m = winv e m + winvUp e m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hA : absAll e (m + 1) =
        absAll e m + sumTo (fun j => e m - e j) m + sumTo (fun i => e i - e m) m := by
      simp only [absAll, sumTo, Nat.sub_self, Nat.add_zero]
      rw [sumTo_add]
    have hW : winv e (m + 1) = winv e m + sumTo (fun i => e i - e m) m := rfl
    have hU : winvUp e (m + 1) = winvUp e m + sumTo (fun i => e m - e i) m := rfl
    omega

theorem weighted_add_preTot (e : Nat → Nat) : ∀ m,
    sumTo (fun j => j * e j) m + preTot e m + sumTo e m = m * sumTo e m := by
  intro m
  induction m with
  | zero => simp [preTot, sumTo]
  | succ m ih =>
    simp only [preTot, sumTo] at ih ⊢
    have e1 : (m + 1) * (sumTo e m + e m) = m * sumTo e m + m * e m + sumTo e m + e m := by grind
    omega

/-- For any sequence: twice the sum of the prefix sums, in terms of W, the order-free sum of |e i - e j|
    and the total. -/
theorem inv_key (e : Nat → Nat) (m : Nat) :
    2 * preTot e m + absAll e m + sumTo e m = 2 * winv e m + m * sumTo e m := by
  have h1 := winv_add_weighted e m
  have h2 := absAll_split e m
  have h3 := weighted_add_preTot e m
  omega

/-! ## 2. The order-free parts do not change under a permutation -/

def dsum (l : List Nat) : Nat := (l.map fun y => (l.map fun x => x - y).sum).sum

theorem dsum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : dsum l₁ = dsum l₂ := by
  unfold dsum
  have h1 : (l₁.map fun y => (l₁.map fun x => x - y).sum) =
      (l₁.map fun y => (l₂.map fun x => x - y).sum) :=
    List.map_congr_left (fun y _ => (h.map _).sum_nat)
  rw [h1]
  exact (h.map _).sum_nat

theorem absAll_eq_dsum (e : Nat → Nat) (m : Nat) : absAll e m = dsum ((List.range m).map e) := by
  unfold absAll dsum
  rw [← sum_map_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [← sum_map_range]
  show _ = (List.map (fun x => x - e j) (List.map e (List.range m))).sum
  rw [List.map_map]
  rfl

/-- The even values in increasing order. -/
def evenSeq (a : Nat) : Nat := 2 * a + 2

theorem sumTo_evenSeq : ∀ j, sumTo evenSeq j = j * (j + 1) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp only [sumTo, ih, evenSeq]; grind

theorem winv_evenSeq (m : Nat) : winv evenSeq m = 0 := by
  unfold winv
  have h : sumTo (fun j => sumTo (fun i => evenSeq i - evenSeq j) j) m = sumTo (fun _ => 0) m :=
    sumTo_ext _ _ m (fun j _ => by
      have h' : sumTo (fun i => evenSeq i - evenSeq j) j = sumTo (fun _ => 0) j :=
        sumTo_ext _ _ j (fun i hi => by simp only [evenSeq]; omega)
      rw [h', sumTo_const, Nat.mul_zero])
  rw [h, sumTo_const, Nat.mul_zero]

theorem rangeSum_zero (π : Nat → Nat) : ∀ j, rangeSum π 0 j = sumTo π j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp only [rangeSum, sumTo, ih, Nat.zero_add]

/-- The first m entries of an even-first permutation of {1, …, 2m} are a rearrangement of 2, 4, …, 2m. -/
theorem evens_perm (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1) :
    ((List.range m).map π).Perm ((List.range m).map evenSeq) := by
  have hnd1 : ((List.range m).map π).Nodup :=
    nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb
      exact hp.2.1 a b (by omega) (by omega) e)
  have hnd2 : ((List.range m).map evenSeq).Nodup :=
    nodup_map_on evenSeq _ List.nodup_range (fun a _ b _ e => by
      simp only [evenSeq] at e; omega)
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun a => ?_)
  simp only [List.mem_map, List.mem_range, evenSeq]
  constructor
  · intro ⟨i, hi, hia⟩
    have h1 := hp.1 i (by omega)
    have h2 := heven i hi
    exact ⟨a / 2 - 1, by omega, by omega⟩
  · intro ⟨b, hb, hba⟩
    obtain ⟨i, hi, hie⟩ := hp.2.2 a (by omega) (by omega)
    refine ⟨i, ?_, hie⟩
    by_cases hlt : i < m
    · exact hlt
    · have := hodd i (by omega) hi
      omega

/-- **The inversion identity** (Lemma 2 of the paper, in the form the cap uses): the sum of the prefix sums
    of the even part is its value for the increasing order plus W. -/
theorem pre_tot_inversion (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1) :
    sumTo (rangeSum π 0) m = sumTo (fun x => x * (x + 1)) m + winv π m := by
  have hperm := evens_perm m π hp heven hodd
  have hT : sumTo π m = sumTo evenSeq m := by
    rw [← sum_map_range, ← sum_map_range]; exact hperm.sum_nat
  have hA : absAll π m = absAll evenSeq m := by
    rw [absAll_eq_dsum, absAll_eq_dsum]; exact dsum_perm hperm
  have k1 := inv_key π m
  have k2 := inv_key evenSeq m
  rw [winv_evenSeq] at k2
  have hP1 : preTot π m = sumTo (rangeSum π 0) m :=
    sumTo_ext _ _ m (fun j _ => (rangeSum_zero π j).symm)
  have hP2 : preTot evenSeq m = sumTo (fun x => x * (x + 1)) m :=
    sumTo_ext _ _ m (fun j _ => sumTo_evenSeq j)
  rw [hT, hA] at k1
  omega

/-- The even part sums to m(m+1). -/
theorem even_total (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1) :
    rangeSum π 0 m = m * (m + 1) := by
  have hperm := evens_perm m π hp heven hodd
  rw [rangeSum_zero, ← sumTo_evenSeq, ← sum_map_range, ← sum_map_range]
  exact hperm.sum_nat

/-! ## 3. n = 4h, the odd part in pairs of sum 4h: the cap of CNT-12 item 4 with the cost of the order -/

/-- For every permutation of {1, …, 4h} with the even values first, in any order, and the odd values in pairs
    of sum 4h:  `48·n·S + 48·W ≤ 19 n³ + 48 n² + 8 n`, so `S ≤ (19/48) n² + n + 1/6 - W/n`. -/
theorem eo_flat_19_48_inv (h : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairO : ∀ k, k < h → π (2 * h + 2 * k) + π (2 * h + 2 * k + 1) = 4 * h) :
    48 * ((4 * h) * distinctSumCount (4 * h) π) + 48 * winv π (2 * h) ≤
      19 * ((4 * h) * ((4 * h) * (4 * h))) + 48 * ((4 * h) * (4 * h)) + 8 * (4 * h) := by
  by_cases hz : h = 0
  · subst hz; simp [winv, sumTo]
  · have hh : 1 ≤ h := by omega
    have hM := eo_flat_master h hh π hp heven hodd hpairO
    have hD := eo_flat_div_sum_bound h hh π (eo_flat_pre_le_TE h π hp heven hpairO)
    have e4 : 2 * (2 * h) = 4 * h := by omega
    have hI := pre_tot_inversion (2 * h) π (by rw [e4]; exact hp) heven
      (fun i h1 h2 => hodd i h1 (by omega))
    have hC := sum_x_succ_closed (2 * h)
    generalize distinctSumCount (4 * h) π = S at hM ⊢
    generalize sumTo (fun u => h - rangeSum π 0 u / (4 * h)) (2 * h) = Q at hM hD
    generalize sumTo (rangeSum π 0) (2 * h) = Ps at hD hI
    generalize sumTo (fun x => x * (x + 1)) (2 * h) = X at hI hC
    generalize winv π (2 * h) = W at hI ⊢
    have hmul := Nat.mul_le_mul_left h hM
    grind

/-! ## 4. n = 2m, any order of the odd part (Theorem 3 of the paper) -/

theorem ef_pre_even_parity (m : Nat) (π : Nat → Nat) (heven : ∀ i, i < m → π i % 2 = 0) :
    ∀ u, u ≤ m → rangeSum π 0 u % 2 = 0 := by
  intro u
  induction u with
  | zero => intro _; simp [rangeSum]
  | succ u ih =>
    intro hu
    simp only [rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := heven u (by omega)
    omega

theorem ef_pre_odd_parity (m : Nat) (π : Nat → Nat) (heven : ∀ i, i < m → π i % 2 = 0)
    (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1) :
    ∀ t, t ≤ m → rangeSum π 0 (m + t) % 2 = t % 2 := by
  intro t
  induction t with
  | zero => intro _; simpa using ef_pre_even_parity m π heven m (Nat.le_refl _)
  | succ t ih =>
    intro ht
    have e : m + (t + 1) = (m + t) + 1 := by omega
    rw [e, rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := hodd (m + t) (by omega) (by omega)
    omega

theorem sumTo_mod_two : ∀ m, sumTo (fun t => t % 2) (m + 1) = (m + 1) / 2 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, ih]; omega

/-- The number of runs with odd sum: (positions of even colour) times (positions of odd colour). -/
theorem ef_odd_runs (m : Nat) (π : Nat → Nat) (heven : ∀ i, i < m → π i % 2 = 0)
    (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1) :
    (allConsecSums (2 * m) π).countP (fun s => s % 2 == 1) =
      (2 * m + 1 - (m + 1) / 2) * ((m + 1) / 2) := by
  rw [oddRuns_master]
  have hz1 : cls π 1 (2 * m + 1) = (m + 1) / 2 := by
    unfold cls
    have eSplit : 2 * m + 1 = m + (m + 1) := by omega
    rw [eSplit, sumTo_split]
    have hpart1 : sumTo (fun j => if rangeSum π 0 j % 2 = 1 then 1 else 0) m = 0 := by
      have : sumTo (fun j => if rangeSum π 0 j % 2 = 1 then 1 else 0) m = sumTo (fun _ => 0) m :=
        sumTo_ext _ _ m (fun j hj => by
          have := ef_pre_even_parity m π heven j (by omega); simp [this])
      rw [this, sumTo_const]; omega
    have hpart2 : sumTo (fun t => if rangeSum π 0 (m + t) % 2 = 1 then 1 else 0) (m + 1) =
        (m + 1) / 2 := by
      have : sumTo (fun t => if rangeSum π 0 (m + t) % 2 = 1 then 1 else 0) (m + 1) =
          sumTo (fun t => t % 2) (m + 1) :=
        sumTo_ext _ _ (m + 1) (fun t ht => by
          have := ef_pre_odd_parity m π heven hodd t (by omega)
          rw [this]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;> simp [h0])
      rw [this, sumTo_mod_two]
    omega
  have hz0 := cls_sum π (2 * m + 1)
  have hz0_eq : cls π 0 (2 * m + 1) = 2 * m + 1 - (m + 1) / 2 := by omega
  rw [hz0_eq, hz1]

theorem odd_runs_le (m : Nat) :
    4 * ((2 * m + 1 - (m + 1) / 2) * ((m + 1) / 2)) ≤ 3 * (m * m) + 4 * m + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, m = 2 * a ∨ m = 2 * a + 1 := ⟨m / 2, by omega⟩
  rcases ha with rfl | rfl
  · have e1 : (2 * a + 1) / 2 = a := by omega
    have e0 : 2 * (2 * a) + 1 - a = 3 * a + 1 := by omega
    rw [e1, e0]; grind
  · have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have e0 : 2 * (2 * a + 1) + 1 - (a + 1) = 3 * a + 2 := by omega
    rw [e1, e0]; grind

/-- Three classes of sums for any sequence of positive entries and any threshold C: odd sums, even sums up
    to C, and a list covering the even sums above C. -/
theorem three_bucket (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (C : Nat)
    (hiList : List Nat)
    (hcover : ∀ s, s ∈ allConsecSums n π → s % 2 = 0 → C < s → s ∈ hiList) :
    distinctSumCount n π ≤
      (allConsecSums n π).countP (fun s => s % 2 == 1) + C / 2 + hiList.length := by
  let U := (allConsecSums n π).eraseDups
  have hnd : U.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ U, x ∈ allConsecSums n π := fun x hx => List.mem_eraseDups.mp hx
  have hsplit1 := List.length_eq_countP_add_countP (fun s => s % 2 == 1) (l := U)
  have hodd_le : U.countP (fun s => s % 2 == 1) ≤
      (allConsecSums n π).countP (fun s => s % 2 == 1) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd) (fun x hx => by
      rw [List.mem_filter] at hx ⊢; exact ⟨hmem x hx.1, hx.2⟩)
  let Ueven := U.filter (fun a => decide ¬(a % 2 == 1) = true)
  have hnd_e : Ueven.Nodup := List.Nodup.sublist List.filter_sublist hnd
  have hsplit2 := List.length_eq_countP_add_countP (fun s => decide (s ≤ C)) (l := Ueven)
  have heven_lo : Ueven.countP (fun s => decide (s ≤ C)) ≤ C / 2 := by
    rw [List.countP_eq_length_filter]
    have hle := length_le_of_nodup_subset (l₂ := evensUpTo C)
      (l₁ := Ueven.filter (fun s => decide (s ≤ C)))
      (List.Nodup.sublist List.filter_sublist hnd_e) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hxe : x ∈ Ueven := hx.1
        rw [List.mem_filter] at hxe
        obtain ⟨b1, _⟩ := sum_bounds n π hpos x (hmem x hxe.1)
        have hle_C : x ≤ C := of_decide_eq_true hx.2
        have hpar : x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact h0
          · have := hxe.2; simp [h1] at this
        exact mem_evensUpTo _ x b1 hle_C hpar)
    have hlen : (evensUpTo C).length = C / 2 := by simp [evensUpTo]
    omega
  have heven_hi : Ueven.countP (fun a => decide ¬(decide (a ≤ C) = true)) ≤ hiList.length := by
    rw [List.countP_eq_length_filter]
    exact length_le_of_nodup_subset (l₂ := hiList)
      (l₁ := Ueven.filter (fun a => decide ¬(decide (a ≤ C) = true)))
      (List.Nodup.sublist List.filter_sublist hnd_e) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hxe : x ∈ Ueven := hx.1
        rw [List.mem_filter] at hxe
        have hpar : x % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · exact h0
          · have := hxe.2; simp [h1] at this
        have hgt : C < x := by
          have hn : ¬(x ≤ C) := by
            intro hle
            have ht : decide (x ≤ C) = true := decide_eq_true hle
            have := hx.2; simp [ht] at this
          omega
        exact hcover x (hmem x hxe.1) hpar hgt)
  have heven_len : U.countP (fun a => decide ¬(a % 2 == 1) = true) = Ueven.length :=
    List.countP_eq_length_filter
  unfold distinctSumCount
  show U.length ≤ _
  omega

/-- Every even sum above the total m(m+1) of the even part is a run from a position u < m to the position
    m + 2k of the odd part. -/
theorem ef_even_hi_form (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1)
    (s : Nat) (hs : s ∈ allConsecSums (2 * m) π) (hse : s % 2 = 0) (hgt : rangeSum π 0 m < s) :
    ∃ u k, u < m ∧ 1 ≤ k ∧ 2 * k ≤ m ∧ s + rangeSum π 0 u = rangeSum π 0 (m + 2 * k) := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (2 * m) π s hs
  have hseg := segSum_eq_sub π u (u + d) (by omega)
  have hTE := even_total m π hp heven hodd
  have e4 : m * (m + 1) = m * m + m := by grind
  have hv : m ≤ u + d := by
    by_cases hlt : u + d < m
    · have hle := pre_mono π (u + d + 1) (m - (u + d + 1))
      have e : u + d + 1 + (m - (u + d + 1)) = m := by omega
      rw [e] at hle; omega
    · omega
  have hu2 : u < m := by
    by_cases hge : m ≤ u
    · have htot := total_le (2 * m) π hp
      have h1 := pre_mono π m (u - m)
      have e1 : m + (u - m) = u := by omega
      rw [e1] at h1
      have h2 := pre_mono π (u + d + 1) (2 * m - (u + d + 1))
      have e2 : u + d + 1 + (2 * m - (u + d + 1)) = 2 * m := by omega
      rw [e2] at h2
      have e3 : (2 * m) * (2 * m + 1) = 4 * (m * m) + 2 * m := by grind
      omega
    · omega
  have hpu : rangeSum π 0 u % 2 = 0 := ef_pre_even_parity m π heven u (by omega)
  have hpv := ef_pre_odd_parity m π heven hodd (u + d + 1 - m) (by omega)
  have ev1 : m + (u + d + 1 - m) = u + d + 1 := by omega
  rw [ev1] at hpv
  refine ⟨u, (u + d + 1 - m) / 2, hu2, by omega, by omega, ?_⟩
  have ek : m + 2 * ((u + d + 1 - m) / 2) = u + d + 1 := by omega
  rw [ek]; omega

/-- The quotient that counts the long even runs starting at position u. -/
def qlow (m E : Nat) (π : Nat → Nat) (u : Nat) : Nat := (rangeSum π 0 u - E) / (2 * m)

/-- `S ≤ (odd-sum runs) + m(m+1)/2 + ∑_{u < m} (m/2 - qlow u)`. -/
theorem ef_master (m E : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1)
    (hE : ∀ k, 2 * k ≤ m → rangeSum π m (2 * k) ≤ 2 * k * m + E) :
    distinctSumCount (2 * m) π ≤
      (allConsecSums (2 * m) π).countP (fun s => s % 2 == 1) + m * (m + 1) / 2 +
        sumTo (fun u => m / 2 - qlow m E π u) m := by
  have hpos : ∀ i, i < 2 * m → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hTE := even_total m π hp heven hodd
  let hiList : List Nat := (List.range m).flatMap fun u =>
    (List.range (m / 2 - qlow m E π u)).map fun t =>
      rangeSum π 0 (m + 2 * (qlow m E π u + t + 1)) - rangeSum π 0 u
  have hcov : ∀ s, s ∈ allConsecSums (2 * m) π → s % 2 = 0 → m * (m + 1) < s → s ∈ hiList := by
    intro s hs hse hgt
    rw [← hTE] at hgt
    obtain ⟨u, k, hu, hk1, hk2, hsk⟩ := ef_even_hi_form m π hp heven hodd s hs hse hgt
    have hB := hE k hk2
    have hadd := rangeSum_add π 0 m (2 * k)
    simp only [Nat.zero_add] at hadd
    have hq : qlow m E π u < k := by
      unfold qlow
      by_cases hle : k ≤ (rangeSum π 0 u - E) / (2 * m)
      · have h1 : (2 * m) * k ≤ (2 * m) * ((rangeSum π 0 u - E) / (2 * m)) :=
          Nat.mul_le_mul_left _ hle
        have h2 := Nat.mul_div_le (rangeSum π 0 u - E) (2 * m)
        have h3 := Nat.div_le_self (rangeSum π 0 u - E) (2 * m)
        have e : 2 * k * m = (2 * m) * k := by grind
        omega
      · omega
    simp only [hiList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨u, hu, k - qlow m E π u - 1, by omega, ?_⟩
    have ek : qlow m E π u + (k - qlow m E π u - 1) + 1 = k := by omega
    rw [ek]; omega
  have hlen : hiList.length = sumTo (fun u => m / 2 - qlow m E π u) m := by
    simp only [hiList, length_flatMap_range, List.length_map, List.length_range]
  rw [← hlen]
  exact three_bucket (2 * m) π hpos (m * (m + 1)) hiList hcov

theorem ef_div_sum_bound (m E : Nat) (π : Nat → Nat)
    (hle : ∀ u, u < m → rangeSum π 0 u ≤ m * (m + 1)) :
    2 * m * sumTo (fun u => m / 2 - qlow m E π u) m + sumTo (rangeSum π 0) m ≤
      m * (m * m + 2 * m + E) := by
  rw [← sumTo_mul_left, ← sumTo_add]
  have hpt : ∀ u, u < m →
      2 * m * (m / 2 - qlow m E π u) + rangeSum π 0 u ≤ m * m + 2 * m + E := by
    intro u hu
    unfold qlow
    have hdm := Nat.div_add_mod (rangeSum π 0 u - E) (2 * m)
    have hmlt : (rangeSum π 0 u - E) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    have hpu := hle u hu
    have e4 : m * (m + 1) = m * m + m := by grind
    by_cases hq : (rangeSum π 0 u - E) / (2 * m) ≤ m / 2
    · have e1 : 2 * m * (m / 2 - (rangeSum π 0 u - E) / (2 * m)) +
          2 * m * ((rangeSum π 0 u - E) / (2 * m)) = 2 * m * (m / 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      have e2 : 2 * m * (m / 2) ≤ m * m := by
        have h1 : m * (2 * (m / 2)) ≤ m * m := Nat.mul_le_mul_left m (by omega)
        have h2 : 2 * m * (m / 2) = m * (2 * (m / 2)) := by grind
        omega
      omega
    · have hsub : m / 2 - (rangeSum π 0 u - E) / (2 * m) = 0 := by omega
      rw [hsub, Nat.mul_zero, Nat.zero_add]
      omega
  have hsum := sumTo_le_of_le _ (fun _ => m * m + 2 * m + E) m hpt
  rw [sumTo_const] at hsum
  exact hsum

/-- **Theorem 3 of `synthesis/effective_steps.tex` (CNT-75).**  For every permutation π of {1, …, n}, n = 2m,
    whose first m entries are the even values in any order and whose last m entries are the odd values in any
    order, with `B(2k) ≤ 2k·m + E` for the sum B(2k) of the first 2k odd entries:
    `48·n·S + 48·W ≤ 19 n³ + 60 n² + 20 n + 24·n·E`, that is `S ≤ (19/48) n² - W/n + E/2 + 5n/4 + 5/12`. -/
theorem even_first_cap (m E : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1)
    (hE : ∀ k, 2 * k ≤ m → rangeSum π m (2 * k) ≤ 2 * k * m + E) :
    48 * ((2 * m) * distinctSumCount (2 * m) π) + 48 * winv π m ≤
      19 * ((2 * m) * ((2 * m) * (2 * m))) + 60 * ((2 * m) * (2 * m)) + 20 * (2 * m) +
        24 * ((2 * m) * E) := by
  have hM := ef_master m E π hp heven hodd hE
  rw [ef_odd_runs m π heven hodd] at hM
  have hO := odd_runs_le m
  have hTE := even_total m π hp heven hodd
  have hD := ef_div_sum_bound m E π (fun u hu => by
    have h1 := pre_mono π u (m - u)
    have e : u + (m - u) = m := by omega
    rw [e, hTE] at h1; exact h1)
  have hI := pre_tot_inversion m π hp heven hodd
  have hC := sum_x_succ_closed m
  have hhalf : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have h2 := two_mul_triSum m
    rw [← h2]; omega
  generalize distinctSumCount (2 * m) π = S at hM ⊢
  generalize (2 * m + 1 - (m + 1) / 2) * ((m + 1) / 2) = Z at hM hO
  generalize m * (m + 1) / 2 = H at hM hhalf
  generalize sumTo (fun u => m / 2 - qlow m E π u) m = Q at hM hD
  generalize sumTo (rangeSum π 0) m = Ps at hD hI
  generalize sumTo (fun x => x * (x + 1)) m = X at hI hC
  generalize winv π m = W at hI ⊢
  have hmul := Nat.mul_le_mul_left m hM
  have hmulO := Nat.mul_le_mul_left m hO
  have hmH : m * (2 * H) = m * (m * (m + 1)) := by rw [hhalf]
  grind

/-- The increasing order has W = 0, so `even_first_cap` then has the leading term (19/48) n². -/
theorem winv_increasing (m : Nat) : winv evenSeq m = 0 := winv_evenSeq m

end E34EvenFirst

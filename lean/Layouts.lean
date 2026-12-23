/-
  Erdős Problem #34: the 7/16 ceiling for more block layouts.  Builds on `OEUpper.lean` (imported).
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.

  New, layout-independent ingredient (`oddRuns_master`): for EVERY π,
      #(runs with odd sum) = z₀ · z₁,   z_c = #{ j ≤ n : P(j) ≡ c (mod 2) }.
  Combined with `general_bound` (S ≤ ⌊T/2⌋ + #odd runs) this gives S ≤ ⌊T/2⌋ + z₀z₁ for every permutation;
  a layout only has to show that one parity class of prefix sums is small (≤ (n+9)/4).

  Theorems (π a permutation of {1..n} on positions 0..n-1; "odd/even on [a,b)" = π i odd/even for a ≤ i < b):
  * `oeo_upper`  O ‖ E ‖ O : odd on [0,k₁), even on [k₁,k₁+e), odd on [k₁+e,n)
  * `eeo_upper`  E ‖ E ‖ O : even on [0,e₁+e₂), odd on [e₁+e₂,n)   (the same as E ‖ O)
  * `eoe_upper`  E ‖ O ‖ E : even on [0,e₁), odd on [e₁,e₁+k), even on [e₁+k,n), with k EVEN
  each concluding  16 · S(π) ≤ 7n² + 26n + 81,  i.e.  S(π)/n² ≤ 7/16 + O(1/n).

  E ‖ O ‖ E with k odd is a genuine exception: the two even blocks then freeze the prefix parity in OPPOSITE classes,
  z₀ ≈ z₁ ≈ n/2, and this method gives only the trivial 1/2 (for a permutation k = ⌈n/2⌉, so this is n ≡ 1, 2 mod 4).
-/
import OEUpper
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34OE

/-! ## Small sumTo lemmas -/

theorem sumTo_ext (f g : Nat → Nat) : ∀ N, (∀ u, u < N → f u = g u) → sumTo f N = sumTo g N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih => intro h; simp only [sumTo]; rw [ih (fun u hu => h u (by omega)), h N (by omega)]

theorem sumTo_add (f g : Nat → Nat) (N : Nat) :
    sumTo (fun u => f u + g u) N = sumTo f N + sumTo g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumTo]; rw [ih]; omega

theorem sumTo_closed (ind closed : Nat → Nat) (h0 : closed 0 = 0)
    (hs : ∀ N, closed (N + 1) = closed N + ind N) : ∀ N, sumTo ind N = closed N := by
  intro N
  induction N with
  | zero => simp [sumTo, h0]
  | succ N ih => simp only [sumTo]; rw [ih, hs N]

/-! ## Parity classes of prefix sums and the master count -/

/-- number of j < N whose prefix sum P(j) has parity c -/
def cls (π : Nat → Nat) (c N : Nat) : Nat := sumTo (fun j => if rangeSum π 0 j % 2 = c then 1 else 0) N

theorem cls_sum (π : Nat → Nat) (N : Nat) : cls π 0 N + cls π 1 N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [cls, sumTo] at *
    rcases Nat.mod_two_eq_zero_or_one (rangeSum π 0 N) with h | h <;> simp [h] <;> omega

theorem seg_odd_gen (π : Nat → Nat) (u d : Nat) :
    segSum π u (u + d) % 2 = 1 ↔ rangeSum π 0 u % 2 ≠ rangeSum π 0 (u + d + 1) % 2 := by
  have h1 := seg_eq π u d
  have e : u + (d + 1) = u + d + 1 := by omega
  rw [e] at h1
  omega

def mism (π : Nat → Nat) (u d : Nat) : Bool := decide (rangeSum π 0 u % 2 ≠ rangeSum π 0 (u + d + 1) % 2)

def Fm (π : Nat → Nat) (n : Nat) : Nat := sumTo (fun u => (List.range (n - u)).countP (mism π u)) n

theorem mismatch_count (π : Nat → Nat) (b N : Nat) (hb : b < 2) :
    sumTo (fun u => if rangeSum π 0 u % 2 ≠ b then 1 else 0) N = cls π (1 - b) N := by
  unfold cls
  apply sumTo_ext
  intro u _
  rcases Nat.mod_two_eq_zero_or_one (rangeSum π 0 u) with h | h <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [h]

theorem Fm_eq (π : Nat → Nat) : ∀ n, Fm π n = cls π 0 (n + 1) * cls π 1 (n + 1) := by
  intro n
  induction n with
  | zero => simp [Fm, cls, sumTo, rangeSum]
  | succ n ih =>
    have step : ∀ u, u < n + 1 → (List.range (n + 1 - u)).countP (mism π u) =
        (List.range (n - u)).countP (mism π u) + (if rangeSum π 0 u % 2 ≠ rangeSum π 0 (n + 1) % 2 then 1 else 0) := by
      intro u hu
      have e : n + 1 - u = (n - u) + 1 := by omega
      rw [e, List.range_succ, List.countP_append, List.countP_singleton]
      have e2 : u + (n - u) + 1 = n + 1 := by omega
      simp only [mism, e2, decide_eq_true_eq]
    have hF : Fm π (n + 1) = sumTo (fun u => (List.range (n - u)).countP (mism π u)) (n + 1) +
        sumTo (fun u => if rangeSum π 0 u % 2 ≠ rangeSum π 0 (n + 1) % 2 then 1 else 0) (n + 1) := by
      unfold Fm
      rw [← sumTo_add]
      exact sumTo_ext _ _ (n + 1) step
    have h1 : sumTo (fun u => (List.range (n - u)).countP (mism π u)) (n + 1) = Fm π n := by
      simp only [sumTo, Nat.sub_self, List.range_zero, List.countP_nil, Nat.add_zero]; rfl
    rw [hF, h1, ih, mismatch_count π _ _ (Nat.mod_lt _ (by omega))]
    have hc0 : cls π 0 (n + 1 + 1) = cls π 0 (n + 1) + (if rangeSum π 0 (n + 1) % 2 = 0 then 1 else 0) := rfl
    have hc1 : cls π 1 (n + 1 + 1) = cls π 1 (n + 1) + (if rangeSum π 0 (n + 1) % 2 = 1 then 1 else 0) := rfl
    rw [hc0, hc1]
    have htl : rangeSum π 0 (n + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
    generalize rangeSum π 0 (n + 1) % 2 = t at htl ⊢
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have q1 : (if (0 : Nat) = 0 then 1 else 0) = 1 := rfl
      have q2 : (if (0 : Nat) = 1 then 1 else 0) = 0 := rfl
      rw [q1, q2, Nat.sub_zero]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      try omega
    · have q1 : (if (1 : Nat) = 0 then 1 else 0) = 0 := rfl
      have q2 : (if (1 : Nat) = 1 then 1 else 0) = 1 := rfl
      rw [q1, q2, Nat.sub_self]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      try omega

/-- For every π: the number of odd-sum runs is z₀ · z₁. -/
theorem oddRuns_master (n : Nat) (π : Nat → Nat) :
    (allConsecSums n π).countP (fun s => s % 2 == 1) = cls π 0 (n + 1) * cls π 1 (n + 1) := by
  rw [countP_all, ← Fm_eq]
  unfold Fm
  apply sumTo_ext
  intro u hu
  apply List.countP_congr
  intro d _
  have := seg_odd_gen π u d
  simp only [mism, beq_iff_eq, decide_eq_true_eq]
  exact this

/-! ## Odd positions: prefix parity and pigeonhole -/

def oddPos (π : Nat → Nat) (j : Nat) : Nat := (List.range j).countP fun i => π i % 2 == 1

theorem oddPos_succ (π : Nat → Nat) (j : Nat) : oddPos π (j + 1) = oddPos π j + π j % 2 := by
  unfold oddPos
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  rcases Nat.mod_two_eq_zero_or_one (π j) with h | h <;> simp [h]

theorem pre_parity_gen (π : Nat → Nat) (j : Nat) : rangeSum π 0 j % 2 = oddPos π j % 2 := by
  induction j with
  | zero => simp [rangeSum, oddPos]
  | succ j ih =>
    rw [oddPos_succ]
    simp only [rangeSum, Nat.zero_add]
    omega

/-- if f follows the odd/even pattern of π step by step, f is the odd-position count -/
theorem oddPos_eq (π : Nat → Nat) (n : Nat) (f : Nat → Nat) (h0 : f 0 = 0)
    (hs : ∀ j, j < n → f (j + 1) = f j + π j % 2) : ∀ j, j ≤ n → oddPos π j = f j := by
  intro j
  induction j with
  | zero => intro _; simp [oddPos, h0]
  | succ j ih => intro hj; rw [oddPos_succ, ih (by omega), hs j (by omega)]

/-- pigeonhole: a permutation has at most ⌈n/2⌉ odd entries -/
theorem oddPos_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) : 2 * oddPos π n ≤ n + 1 := by
  have hnd : (((List.range n).filter fun i => π i % 2 == 1).map π).Nodup :=
    nodup_map_on π _ (List.Nodup.sublist List.filter_sublist List.nodup_range) (fun a ha b hb e => by
      rw [List.mem_filter, List.mem_range] at ha hb; exact hp.2.1 a b ha.1 hb.1 e)
  have hle := length_le_of_nodup_subset (l₂ := oddsUpTo n) hnd (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_filter, List.mem_range] at hi
    have h1 := hp.1 i hi.1
    have h2 : π i % 2 = 1 := by simpa using hi.2
    simp only [oddsUpTo, List.mem_map, List.mem_range]
    exact ⟨π i / 2, by omega, by omega⟩)
  simp only [List.length_map, oddsUpTo, List.length_range] at hle
  rw [oddPos, List.countP_eq_length_filter]
  omega

/-! ## The arithmetic finisher -/

theorem finish (n m T S : Nat) (hS : S ≤ T / 2 + m * (n + 1 - m)) (hT : 2 * T ≤ n * (n + 1))
    (hm : 4 * m ≤ n + 9) : 16 * S ≤ 7 * (n * n) + 26 * n + 81 := by
  have e4 : n * (n + 1) = n * n + n := by rw [Nat.mul_succ]
  rw [e4] at hT
  by_cases hmn : n + 1 ≤ m
  · have : n + 1 - m = 0 := by omega
    rw [this, Nat.mul_zero] at hS; omega
  · -- m + r = n + 1, y + 4m = n + 9
    have hr : m * (n + 1 - m) + m * m = m * n + m := by
      rw [← Nat.mul_add, show n + 1 - m + m = n + 1 by omega, Nat.mul_succ]
    obtain ⟨y, hy⟩ : ∃ y, y + 4 * m = n + 9 := ⟨n + 9 - 4 * m, by omega⟩
    have ha : y * y + 8 * (y * m) + 16 * (m * m) = n * n + 18 * n + 81 := by
      have h := congrArg (fun t => t * t) hy
      simp only [Nat.add_mul, Nat.mul_add] at h
      have c1 : y * (4 * m) = 4 * (y * m) := Nat.mul_left_comm y 4 m
      have c2 : 4 * m * y = 4 * (y * m) := by rw [Nat.mul_assoc, Nat.mul_comm m y]
      have c3 : 4 * m * (4 * m) = 16 * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 4 m, ← Nat.mul_assoc]
      omega
    have hb : y * m + 4 * (m * m) = m * n + 9 * m := by
      have h := congrArg (fun t => t * m) hy
      simp only [Nat.add_mul] at h
      have c1 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
      have c2 : n * m = m * n := Nat.mul_comm n m
      omega
    have hc : 4 * (m * n) + n * y = n * n + 9 * n := by
      have h := congrArg (fun t => n * t) hy
      simp only [Nat.mul_add] at h
      have c1 : n * (4 * m) = 4 * (m * n) := by rw [Nat.mul_left_comm, Nat.mul_comm n m]
      have c2 : n * 9 = 9 * n := Nat.mul_comm n 9
      omega
    have hd := amgm 7 y
    omega

/-! ## Combining: a small parity class of prefix sums gives 7/16 -/

theorem small_class (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (c m : Nat) (hc : c < 2)
    (hcls : cls π c (n + 1) = m) (hm : 4 * m ≤ n + 9) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hS := general_bound n π hpos
  rw [oddRuns_master] at hS
  have hsum := cls_sum π (n + 1)
  have hprod : cls π 0 (n + 1) * cls π 1 (n + 1) = m * (n + 1 - m) := by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [hcls, show cls π 1 (n + 1) = n + 1 - m by omega]
    · rw [hcls, show cls π 0 (n + 1) = n + 1 - m by omega, Nat.mul_comm]
  rw [hprod] at hS
  exact finish n m _ _ hS (total_le n π hp) hm

/-- the class count only depends on the odd-position count f (when f matches π) -/
theorem cls_via (π : Nat → Nat) (n : Nat) (f : Nat → Nat) (hf : ∀ j, j ≤ n → oddPos π j = f j) (c : Nat) :
    cls π c (n + 1) = sumTo (fun j => if f j % 2 = c then 1 else 0) (n + 1) := by
  unfold cls
  apply sumTo_ext
  intro j hj
  rw [pre_parity_gen, hf j (by omega)]

/-! ## O ‖ E ‖ O -/

theorem oeo_upper (n k₁ e : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hle : k₁ + e ≤ n)
    (h1 : ∀ i, i < k₁ → π i % 2 = 1) (h2 : ∀ i, k₁ ≤ i → i < k₁ + e → π i % 2 = 0)
    (h3 : ∀ i, k₁ + e ≤ i → i < n → π i % 2 = 1) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  let f : Nat → Nat := fun j => min j k₁ + (j - min j (k₁ + e))
  have hf : ∀ j, j ≤ n → oddPos π j = f j := oddPos_eq π n f (by simp [f]) (by
    intro j hj
    simp only [f]
    by_cases a : j < k₁
    · have := h1 j a; omega
    · by_cases b : j < k₁ + e
      · have := h2 j (by omega) b; omega
      · have := h3 j (by omega) hj; omega)
  have hk := oddPos_le n π hp
  rw [hf n (Nat.le_refl n)] at hk
  let cl : Nat → Nat := fun N => (min N (k₁ + 1) + k₁ % 2) / 2 + (N - min N (k₁ + e + 1) + 1) / 2
  have hcount : sumTo (fun j => if f j % 2 = (k₁ + 1) % 2 then 1 else 0) (n + 1) = cl (n + 1) :=
    sumTo_closed _ cl (by simp [cl]) (by
      intro N
      simp only [cl, f]
      split <;> omega) (n + 1)
  apply small_class n π hp ((k₁ + 1) % 2) (cl (n + 1)) (Nat.mod_lt _ (by omega))
  · rw [cls_via π n f hf, hcount]
  · simp only [cl, f] at hk ⊢; omega

/-! ## E ‖ E ‖ O  (two even blocks, then the odd block) -/

theorem eeo_upper (n e₁ e₂ : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hle : e₁ + e₂ ≤ n)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + e₂ → π i % 2 = 0)
    (h3 : ∀ i, e₁ + e₂ ≤ i → i < n → π i % 2 = 1) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  let f : Nat → Nat := fun j => j - min j (e₁ + e₂)
  have hf : ∀ j, j ≤ n → oddPos π j = f j := oddPos_eq π n f (by simp [f]) (by
    intro j hj
    simp only [f]
    by_cases a : j < e₁
    · have := h1 j a; omega
    · by_cases b : j < e₁ + e₂
      · have := h2 j (by omega) b; omega
      · have := h3 j (by omega) hj; omega)
  have hk := oddPos_le n π hp
  rw [hf n (Nat.le_refl n)] at hk
  let cl : Nat → Nat := fun N => (N - min N (e₁ + e₂)) / 2
  have hcount : sumTo (fun j => if f j % 2 = 1 then 1 else 0) (n + 1) = cl (n + 1) :=
    sumTo_closed _ cl (by simp [cl]) (by
      intro N
      simp only [cl, f]
      split <;> omega) (n + 1)
  apply small_class n π hp 1 (cl (n + 1)) (by omega)
  · rw [cls_via π n f hf, hcount]
  · simp only [cl, f] at hk ⊢; omega

/-! ## E ‖ O ‖ E with an even number of odd entries -/

theorem eoe_upper (n e₁ k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hle : e₁ + k ≤ n) (hk2 : k % 2 = 0)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  let f : Nat → Nat := fun j => min j (e₁ + k) - min j e₁
  have hf : ∀ j, j ≤ n → oddPos π j = f j := oddPos_eq π n f (by simp [f]) (by
    intro j hj
    simp only [f]
    by_cases a : j < e₁
    · have := h1 j a; omega
    · by_cases b : j < e₁ + k
      · have := h2 j (by omega) b; omega
      · have := h3 j (by omega) hj; omega)
  have hk := oddPos_le n π hp
  rw [hf n (Nat.le_refl n)] at hk
  let cl : Nat → Nat := fun N => (min N (e₁ + k) - min N e₁) / 2
  have hcount : sumTo (fun j => if f j % 2 = 1 then 1 else 0) (n + 1) = cl (n + 1) :=
    sumTo_closed _ cl (by simp [cl]) (by
      intro N
      simp only [cl, f]
      split <;> omega) (n + 1)
  apply small_class n π hp 1 (cl (n + 1)) (by omega)
  · rw [cls_via π n f hf, hcount]
  · simp only [cl, f] at hk ⊢; omega

end E34OE

#print axioms E34OE.oddRuns_master
#print axioms E34OE.oeo_upper
#print axioms E34OE.eeo_upper
#print axioms E34OE.eoe_upper

/-
  Erdős Problem #34: an upper bound for parity-split ("O ‖ E") permutations.
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.

  Main theorem `E34OE.oe_upper`: let π be a permutation of {1, …, n} on positions 0 … n-1 whose first k entries
  are odd and whose remaining entries are even.  Then

      16 · S(π) ≤ 7 n² + 16 n + 16,      so   S(π) / n² ≤ 7/16 + O(1/n).

  Every best construction of the form O ‖ E (all odd values first, then all even values, in any order inside
  each part) satisfies the hypotheses, so 7/16 = 0.4375 is a proved ceiling for that whole family.

  Proof outline:
  * distinct even sums ≤ number of even integers in [1, T]  (T = total sum ≤ n(n+1)/2);
  * distinct odd sums ≤ number of runs with an odd sum;
  * in an O ‖ E arrangement the prefix sums satisfy P(j) ≡ min(j, k) (mod 2), so the number of odd-sum runs is
    exactly A(k) + (n-k)·⌊(k+1)/2⌋ with 4·A(k) ≤ (k+1)²;
  * pigeonhole: the k odd entries are distinct odd numbers ≤ n, so 2k ≤ n+1.

  Definitions `rangeSum`, `segSum`, `allConsecSums`, `distinctSumCount`, `IsPerm` are copied verbatim from
  `lean1409/Core.lean` (the 1409/4608 lower-bound proof), so the statement is about the same S(π).
-/
set_option autoImplicit false

namespace E34OE

/-! ## Definitions (verbatim from Core.lean) -/

def rangeSum (π : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rangeSum π u k + π (u + k)

def segSum (π : Nat → Nat) (u v : Nat) : Nat := rangeSum π u (v + 1 - u)

def allConsecSums (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u => (List.range (n - u)).map fun d => segSum π u (u + d)

/-- S(π): the number of distinct consecutive sums of π on positions 0..n-1. -/
def distinctSumCount (n : Nat) (π : Nat → Nat) : Nat := (allConsecSums n π).eraseDups.length

def IsPerm (n : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < n → 1 ≤ π i ∧ π i ≤ n) ∧
  (∀ i j, i < n → j < n → π i = π j → i = j) ∧
  (∀ y, 1 ≤ y → y ≤ n → ∃ i, i < n ∧ π i = y)

/-! ## Prefix sums -/

theorem rangeSum_add (π : Nat → Nat) (u a b : Nat) :
    rangeSum π u (a + b) = rangeSum π u a + rangeSum π (u + a) b := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
    rw [← Nat.add_assoc, rangeSum, rangeSum, ih]
    have : u + (a + b) = u + a + b := by omega
    rw [this]; omega

theorem seg_eq (π : Nat → Nat) (u d : Nat) :
    rangeSum π 0 (u + (d + 1)) = rangeSum π 0 u + segSum π u (u + d) := by
  have h := rangeSum_add π 0 u (d + 1)
  have e : u + d + 1 - u = d + 1 := by omega
  simp only [segSum, e]
  simpa using h

theorem pre_mono (π : Nat → Nat) (a b : Nat) : rangeSum π 0 a ≤ rangeSum π 0 (a + b) := by
  rw [rangeSum_add]; omega

theorem seg_pos (π : Nat → Nat) (u d : Nat) (h : 1 ≤ π (u + d)) : 1 ≤ segSum π u (u + d) := by
  have e : u + d + 1 - u = d + 1 := by omega
  simp only [segSum, e, rangeSum]; omega

theorem mem_all (n : Nat) (π : Nat → Nat) (s : Nat) (hs : s ∈ allConsecSums n π) :
    ∃ u d, u < n ∧ d < n - u ∧ s = segSum π u (u + d) := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hs
  obtain ⟨u, hu, d, hd, rfl⟩ := hs
  exact ⟨u, d, hu, hd, rfl⟩

theorem sum_bounds (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (s : Nat)
    (hs : s ∈ allConsecSums n π) : 1 ≤ s ∧ s ≤ rangeSum π 0 n := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π s hs
  refine ⟨seg_pos π u d (hpos _ (by omega)), ?_⟩
  have h1 := seg_eq π u d
  have h2 := pre_mono π (u + (d + 1)) (n - (u + (d + 1)))
  have e : u + (d + 1) + (n - (u + (d + 1))) = n := by omega
  rw [e] at h2; omega

/-! ## List lemmas -/

theorem nodup_eraseDups : (l : List Nat) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

theorem length_erase_lt {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} (ha : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hax : (x == a) = true
    · have hEq : x = a := by simpa using hax
      subst hEq; simp
    · have hf : (x == a) = false := Bool.eq_false_iff.mpr hax
      simp [hf]
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · simp at hax
        · exact hmem
      have := ih ha'; omega

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α} (h : b ∈ l)
    (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hax : (x == a) = true
    · have hEq : x = a := by simpa using hax
      subst hEq
      simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · have hf : (x == a) = false := Bool.eq_false_iff.mpr hax
      simp [hf]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (ih hmem)

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ xs, x ∈ l₂.erase a := fun x hx =>
      mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) (fun hEq => hna (hEq ▸ hx))
    have hle := ih hnd' hsub'
    have her := length_erase_lt ha2
    simp only [List.length_cons]; omega

theorem nodup_map_on (f : Nat → Nat) : (l : List Nat) → l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: as, hnd, hinj => by
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on f as hnd' (fun x hx y hy e =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) e)⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, e⟩ := hm
    have := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self e
    exact hna (this ▸ hb)

/-! ## General bound: S ≤ ⌊T/2⌋ + #(runs with odd sum) -/

def evensUpTo (T : Nat) : List Nat := (List.range (T / 2)).map fun j => 2 * j + 2

theorem mem_evensUpTo (T x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ T) (he : x % 2 = 0) : x ∈ evensUpTo T := by
  simp only [evensUpTo, List.mem_map, List.mem_range]
  exact ⟨x / 2 - 1, by omega, by omega⟩

theorem general_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    distinctSumCount n π ≤
      rangeSum π 0 n / 2 + (allConsecSums n π).countP (fun s => s % 2 == 1) := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP (fun s => s % 2 == 1)
    (l := (allConsecSums n π).eraseDups)
  have hodd : (allConsecSums n π).eraseDups.countP (fun s => s % 2 == 1) ≤
      (allConsecSums n π).countP (fun s => s % 2 == 1) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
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

/-! ## O ‖ E: parity of prefix sums and the number of odd-sum runs -/

theorem pre_parity (n k : Nat) (π : Nat → Nat) (hodd : ∀ i, i < k → π i % 2 = 1)
    (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0) :
    ∀ j, j ≤ n → rangeSum π 0 j % 2 = (min j k) % 2 := by
  intro j hj
  induction j with
  | zero => simp [rangeSum]
  | succ j ih =>
    have ih := ih (by omega)
    simp only [rangeSum, Nat.zero_add]
    by_cases hjk : j < k
    · have := hodd j hjk; omega
    · have := heven j (by omega) (by omega); omega

theorem seg_odd_iff (n k : Nat) (π : Nat → Nat) (hodd : ∀ i, i < k → π i % 2 = 1)
    (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0) (u d : Nat) (h : u + d + 1 ≤ n) :
    segSum π u (u + d) % 2 = 1 ↔ (min u k) % 2 ≠ (min (u + d + 1) k) % 2 := by
  have h1 := seg_eq π u d
  have p1 := pre_parity n k π hodd heven u (by omega)
  have p2 := pre_parity n k π hodd heven (u + (d + 1)) (by omega)
  have e : u + (d + 1) = u + d + 1 := by omega
  rw [e] at h1 p2
  omega

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo f N + f N

theorem sum_map_range (f : Nat → Nat) (N : Nat) : ((List.range N).map f).sum = sumTo f N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [sumTo]

theorem countP_all (n : Nat) (π : Nat → Nat) (p : Nat → Bool) :
    (allConsecSums n π).countP p =
      sumTo (fun u => (List.range (n - u)).countP fun d => p (segSum π u (u + d))) n := by
  simp only [allConsecSums, List.countP_flatMap, List.countP_map, Function.comp_def]
  exact sum_map_range _ n

def oddCnt (k u m : Nat) : Nat :=
  (List.range m).countP fun d => decide ((min u k) % 2 ≠ (min (u + d + 1) k) % 2)

def gform (k u m : Nat) : Nat :=
  if k ≤ u then 0
  else if m ≤ k - u then (m + 1) / 2
  else (k - u + 1) / 2 + (if (k - u) % 2 = 1 then m - (k - u) else 0)

theorem oddCnt_eq (k u m : Nat) : oddCnt k u m = gform k u m := by
  induction m with
  | zero => simp [oddCnt, gform]
  | succ m ih =>
    unfold oddCnt at *
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Nat.zero_add]
    unfold gform
    repeat' split
    all_goals omega

/-- odd-sum runs starting at position u, as a function of u (for k ≤ n, u < n) -/
def G (k n u : Nat) : Nat := if k ≤ u then 0 else (k - u + 1) / 2 + (if (k - u) % 2 = 1 then n - k else 0)

theorem gform_G (k n u : Nat) (hk : k ≤ n) (hu : u < n) : gform k u (n - u) = G k n u := by
  unfold gform G
  repeat' split
  all_goals omega

def A : Nat → Nat
  | 0 => 0
  | t + 1 => A t + (t + 2) / 2

theorem A_closed (t : Nat) : 4 * A t + (if t % 2 = 0 then 1 else 0) = (t + 1) * (t + 1) := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
    simp only [A]
    have e1 : (t + 1 + 1) * (t + 1 + 1) = (t + 1) * (t + 1) + 2 * t + 3 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [e1]
    revert ih
    repeat' split
    all_goals omega

theorem sumG_partial (k n : Nat) : ∀ N, N ≤ k →
    sumTo (G k n) N + A (k - N) + (n - k) * ((k - N + 1) / 2) = A k + (n - k) * ((k + 1) / 2) := by
  intro N
  induction N with
  | zero => intro _; simp [sumTo]
  | succ N ih =>
    intro hN
    have ih := ih (by omega)
    have e1 : k - N = (k - (N + 1)) + 1 := by omega
    have hA : A (k - N) = A (k - (N + 1)) + (k - (N + 1) + 2) / 2 := by rw [e1]; rfl
    have hG : G k n N = (k - N + 1) / 2 + (n - k) * ((k - N) % 2) := by
      unfold G
      have : ¬ k ≤ N := by omega
      simp only [this, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (k - N) with h | h <;> simp [h]
    have hB : (n - k) * ((k - N + 1) / 2) = (n - k) * ((k - (N + 1) + 1) / 2) + (n - k) * ((k - N) % 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    simp only [sumTo]
    rw [hG]
    have e2 : (k - (N + 1) + 2) / 2 = (k - N + 1) / 2 := by omega
    omega

theorem sumG_tail (k n : Nat) : ∀ t, sumTo (G k n) (k + t) = sumTo (G k n) k := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, sumTo, ih]
    have : G k n (k + t) = 0 := by unfold G; simp
    omega

theorem oddRuns_eq (n k : Nat) (π : Nat → Nat) (hk : k ≤ n) (hodd : ∀ i, i < k → π i % 2 = 1)
    (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0) :
    (allConsecSums n π).countP (fun s => s % 2 == 1) = A k + (n - k) * ((k + 1) / 2) := by
  rw [countP_all]
  have step : ∀ u, u < n → ((List.range (n - u)).countP fun d => (segSum π u (u + d) % 2 == 1)) = G k n u := by
    intro u hu
    rw [← gform_G k n u hk hu, ← oddCnt_eq]
    unfold oddCnt
    apply List.countP_congr
    intro d hd
    rw [List.mem_range] at hd
    have := seg_odd_iff n k π hodd heven u d (by omega)
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact this
  have hsum : ∀ N, N ≤ n → sumTo (fun u => (List.range (n - u)).countP fun d => (segSum π u (u + d) % 2 == 1)) N
      = sumTo (G k n) N := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih => intro hN; simp only [sumTo]; rw [ih (by omega), step N (by omega)]
  rw [hsum n (Nat.le_refl n)]
  have h1 := sumG_tail k n (n - k)
  rw [show k + (n - k) = n by omega] at h1
  rw [h1]
  have h2 := sumG_partial k n k (Nat.le_refl k)
  simp [A] at h2
  omega

/-! ## Permutation facts: total sum and the number of odd entries -/

theorem rangeSum_eq_sum (π : Nat → Nat) (n : Nat) : rangeSum π 0 n = ((List.range n).map π).sum := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ← ih]; simp [rangeSum]

theorem sum_nodup_le : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x ≤ N) →
    2 * l.sum ≤ N * (N + 1)
  | 0, l, _, hb => by
    cases l with
    | nil => simp
    | cons x xs => have := hb x List.mem_cons_self; omega
  | N + 1, l, hnd, hb => by
    by_cases hm : (N + 1) ∈ l
    · have hp := List.perm_cons_erase hm
      have hs := List.Perm.sum_nat hp
      simp only [List.sum_cons] at hs
      have hnd' : (l.erase (N + 1)).Nodup := List.Nodup.erase (N + 1) hnd
      have hb' : ∀ x ∈ l.erase (N + 1), 1 ≤ x ∧ x ≤ N := by
        intro x hx
        have hxl : x ∈ l := List.mem_of_mem_erase hx
        have hne : x ≠ N + 1 := by
          intro hx1
          subst hx1
          have hc := List.Perm.nodup_iff hp |>.mp hnd
          exact (List.nodup_cons.mp hc).1 hx
        have := hb x hxl; omega
      have ih := sum_nodup_le N (l.erase (N + 1)) hnd' hb'
      have e : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [e]; omega
    · have hb' : ∀ x ∈ l, 1 ≤ x ∧ x ≤ N := by
        intro x hx
        have := hb x hx
        have hne : x ≠ N + 1 := fun h => hm (h ▸ hx)
        omega
      have ih := sum_nodup_le N l hnd hb'
      have e : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [e]; omega

theorem total_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) : 2 * rangeSum π 0 n ≤ n * (n + 1) := by
  rw [rangeSum_eq_sum]
  apply sum_nodup_le n
  · exact nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb; exact hp.2.1 a b ha hb e)
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    exact hp.1 i hi

def oddsUpTo (n : Nat) : List Nat := (List.range ((n + 1) / 2)).map fun j => 2 * j + 1

theorem odd_count (n k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hk : k ≤ n)
    (hodd : ∀ i, i < k → π i % 2 = 1) : 2 * k ≤ n + 1 := by
  have hnd : ((List.range k).map π).Nodup :=
    nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb; exact hp.2.1 a b (by omega) (by omega) e)
  have hle := length_le_of_nodup_subset (l₂ := oddsUpTo n) hnd (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    have h1 := hp.1 i (by omega)
    have h2 := hodd i hi
    simp only [oddsUpTo, List.mem_map, List.mem_range]
    exact ⟨π i / 2, by omega, by omega⟩)
  simp [oddsUpTo] at hle
  omega

/-! ## Arithmetic -/

theorem amgm (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total b a with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    have := Nat.mul_comm b t
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add]
    have := Nat.mul_comm a t
    omega

/-! ## Main theorem -/

theorem oe_upper (n k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hk : k ≤ n)
    (hodd : ∀ i, i < k → π i % 2 = 1) (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 16 * n + 16 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hS := general_bound n π hpos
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

end E34OE

#print axioms E34OE.oe_upper

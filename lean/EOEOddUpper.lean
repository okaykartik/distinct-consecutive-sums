/-
  Erdős Problem #34: closing the E ‖ O ‖ E parity-block exception (`|O|` odd).
  Builds on `OEUpper.lean` and `Layouts.lean` (imported).
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.

  `Layouts.lean` proved `16 · S(π) ≤ 7n² + 26n + 81` for O ‖ E ‖ O, E ‖ E ‖ O, and E ‖ O ‖ E with `k = |O|` EVEN.
  When `k` is ODD, the two even blocks freeze the prefix-sum parity in opposite classes (`z₀ ≈ z₁ ≈ n/2`), so
  the prefix-parity count alone gives only the trivial `1/2` (this was the open exception `CASE P9` / `CNT-4`).

  This file closes that gap unconditionally:
  * `eoe_odd_upper` : E ‖ O ‖ E with `k % 2 = 1` satisfies `16 · S(π) ≤ 7n² + 18n + 11`.
  * `eoe_upper_all` : E ‖ O ‖ E for ALL `k` (even or odd) satisfies `16 · S(π) ≤ 7n² + 26n + 81`.

  Proof outline for `k` odd (`π = E₁ ‖ O ‖ E₂`, `|E₁| = e₁`, `|O| = k`, `S_O = sum(O)`, `T = sum(π)`,
  `T_E = T - S_O`, `M = max S_O T_E`):
  1. Surjectivity of `IsPerm` onto `{1..n}` puts all odd numbers `1, 3, …, 2⌊(n+1)/2⌋ - 1` inside `O`,
     giving `4 · S_O ≥ n²` and hence `4 · (⌊M/2⌋ + ⌊(T - S_O + 1)/2⌋) ≤ n² + 2n + 2`.
  2. Partition the distinct consecutive sums `U` into four buckets:
       - even `≤ M`  : at most `⌊M/2⌋`;
       - even `> M`  : cannot lie inside `E₁`, `E₂` (`≤ T_E ≤ M`), inside `O` (`≤ S_O ≤ M`), or span
         `E₁ → O → E₂` (`k` odd ⇒ sum is odd), so every such sum comes from a crossing run `E₁ → O` or `O → E₂`
         with even sum `> S_O` (`≤ X_E1 + X_E2`);
       - odd `> S_O` : at most `⌊(T - S_O + 1)/2⌋`;
       - odd `≤ S_O` : cannot lie inside `E₁` or `E₂` (even), nor span `E₁ → O → E₂` (contains all of `O` plus
         a positive entry in `E₁`, so `> S_O`), so every such sum comes from an odd run inside `O` (`A(k)`) or an
         odd crossing run `≤ S_O` (`(n - k)·(k + 1)/2 - X_O1 - X_O2`).
  3. For each fixed outer endpoint, as the inner endpoint sweeps across `O`, the crossing-run sums are strictly
     increasing, alternate parity, and end on an ODD sum (since `k` is odd).  Hence every tail `> S_O` has at
     least as many odd sums as even sums: `X_E1 ≤ X_O1` and `X_E2 ≤ X_O2`.  The crossing tails cancel completely!
-/
import OEUpper
import Layouts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34OE

/-! ## Helper lemmas on lists and range sums -/

theorem sum_le_of_nodup_subset {l₁ l₂ : List Nat} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hp := List.perm_cons_erase ha2
    have hs := List.Perm.sum_nat hp
    simp only [List.sum_cons] at hs ⊢
    have hsub' : ∀ x ∈ xs, x ∈ l₂.erase a := fun x hx =>
      mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) (fun hEq => hna (hEq ▸ hx))
    have hle := ih hnd' hsub'
    omega

theorem rangeSum_eq_map_sum (π : Nat → Nat) (u k : Nat) :
    rangeSum π u k = ((List.range k).map fun j => π (u + j)).sum := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    simp [rangeSum]

theorem sum_odds_range (m : Nat) : ((List.range m).map fun j => 2 * j + 1).sum = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem rangeSum_even_of_all_even (π : Nat → Nat) (u len : Nat)
    (he : ∀ i, u ≤ i → i < u + len → π i % 2 = 0) : rangeSum π u len % 2 = 0 := by
  induction len with
  | zero => simp [rangeSum]
  | succ len ih =>
    rw [rangeSum]
    have h1 := ih (fun i h1 h2 => he i h1 (by omega))
    have h2 := he (u + len) (by omega) (by omega)
    omega

theorem rangeSum_parity_of_all_odd (π : Nat → Nat) (u len : Nat)
    (ho : ∀ i, u ≤ i → i < u + len → π i % 2 = 1) : rangeSum π u len % 2 = len % 2 := by
  induction len with
  | zero => simp [rangeSum]
  | succ len ih =>
    rw [rangeSum]
    have h1 := ih (fun i h1 h2 => ho i h1 (by omega))
    have h2 := ho (u + len) (by omega) (by omega)
    omega

theorem rangeSum_sub_le (π : Nat → Nat) (a u len b : Nat) (h1 : a ≤ u) (h2 : u + len ≤ a + b) :
    rangeSum π u len ≤ rangeSum π a b := by
  have hL := rangeSum_add π a (u - a) (a + b - u)
  have e1 : u - a + (a + b - u) = b := by omega
  have e2 : a + (u - a) = u := by omega
  rw [e1, e2] at hL
  have hR := rangeSum_add π u len (a + b - u - len)
  have e3 : len + (a + b - u - len) = a + b - u := by omega
  rw [e3] at hR
  omega

theorem rangeSum_pos_of_pos (π : Nat → Nat) (u len : Nat) (hlen : 0 < len)
    (hpos : 1 ≤ π u) : 1 ≤ rangeSum π u len := by
  cases len with
  | zero => omega
  | succ len =>
    have h := rangeSum_add π u 1 len
    have e : 1 + len = len + 1 := by omega
    rw [e] at h
    have h1 : rangeSum π u 1 = π u := by simp [rangeSum]
    rw [h1] at h
    omega

/-! ## Lower bound on the odd-block sum `S_O` -/

theorem odd_block_sum_lower (n e₁ k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (_hle : e₁ + k ≤ n)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    n * n ≤ 4 * rangeSum π e₁ k := by
  let m := (n + 1) / 2
  have hnd : (oddsUpTo n).Nodup :=
    nodup_map_on (fun j => 2 * j + 1) (List.range m) List.nodup_range (fun a _ b _ e => by omega)
  have hsub : ∀ x ∈ oddsUpTo n, x ∈ (List.range k).map (fun j => π (e₁ + j)) := by
    intro x hx
    simp only [oddsUpTo, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨i, hi, hpi⟩ := hp.2.2 (2 * j + 1) (by omega) (by omega)
    have hlo : e₁ ≤ i := by
      rcases Nat.lt_or_ge i e₁ with hlt | hge
      · have := h1 i hlt; omega
      · exact hge
    have hhi : i < e₁ + k := by
      rcases Nat.lt_or_ge i (e₁ + k) with hlt | hge
      · exact hlt
      · have := h3 i hge hi; omega
    simp only [List.mem_map, List.mem_range]
    exact ⟨i - e₁, by omega, by rw [show e₁ + (i - e₁) = i by omega]; exact hpi⟩
  have hsum := sum_le_of_nodup_subset hnd hsub
  rw [← rangeSum_eq_map_sum, oddsUpTo, sum_odds_range] at hsum
  have h2m : n ≤ 2 * m := by omega
  have hsq : n * n ≤ (2 * m) * (2 * m) := Nat.mul_le_mul h2m h2m
  have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc]
  dsimp only [m] at hsq h4
  omega

/-! ## Odd numbers in `(lo, hi]` -/

def oddsAbove (lo hi : Nat) : List Nat :=
  (List.range ((hi + 1) / 2 - (lo + 1) / 2)).map fun j => 2 * ((lo + 1) / 2 + j) + 1

theorem mem_oddsAbove (lo hi x : Nat) (h1 : lo < x) (h2 : x ≤ hi) (ho : x % 2 = 1) :
    x ∈ oddsAbove lo hi := by
  simp only [oddsAbove, List.mem_map, List.mem_range]
  exact ⟨x / 2 - (lo + 1) / 2, by omega, by omega⟩

theorem oddsAbove_length_le (lo hi : Nat) : (oddsAbove lo hi).length ≤ (hi - lo + 1) / 2 := by
  simp only [oddsAbove, List.length_map, List.length_range]
  omega

/-! ## Four-bucket partition of a list -/

theorem four_bucket_length (M S_O : Nat) (l : List Nat) :
    l.length =
      (l.filter fun s => s % 2 == 0 && decide (s ≤ M)).length +
      (l.filter fun s => s % 2 == 0 && decide (M < s)).length +
      (l.filter fun s => s % 2 == 1 && decide (S_O < s)).length +
      (l.filter fun s => s % 2 == 1 && decide (s ≤ S_O)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · by_cases hM : x ≤ M
      · have hM' : ¬(M < x) := by omega
        simp [h, hM, hM']; omega
      · have hM' : M < x := by omega
        simp [h, hM, hM']; omega
    · by_cases hS : x ≤ S_O
      · have hS' : ¬(S_O < x) := by omega
        simp [h, hS, hS']; omega
      · have hS' : S_O < x := by omega
        simp [h, hS, hS']; omega

/-! ## Parity-alternation cancellation on strictly increasing sequences -/

theorem mono_of_step_lt (g : Nat → Nat) (m : Nat) (hinc : ∀ j, j + 1 < m → g j < g (j + 1)) :
    ∀ a b, a ≤ b → b < m → g a ≤ g b := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h (by omega)
      have h2 := hinc b hb
      omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem countP_zero_of_all_false {α : Type} (p : α → Bool) (l : List α)
    (hf : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, hf x List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy))

theorem alt_inc_tail_le (g : Nat → Nat) (C : Nat) :
    ∀ m, (∀ j, j + 1 < m → g j < g (j + 1)) →
         (∀ j, j + 1 < m → g (j + 1) % 2 ≠ g j % 2) →
         ((List.range m).countP fun j => decide (C < g j) && (g j % 2 == 0)) ≤
         ((List.range m).countP fun j => decide (C < g j) && (g j % 2 == 1)) +
           (if 0 < m ∧ g (m - 1) % 2 = 0 then 1 else 0) := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro hinc halt
    by_cases hle : g m ≤ C
    · have hzero : ((List.range (m + 1)).countP fun j => decide (C < g j) && (g j % 2 == 0)) = 0 := by
        apply countP_zero_of_all_false
        intro j hj
        rw [List.mem_range] at hj
        have hjm := mono_of_step_lt g (m + 1) hinc j m (by omega) (by omega)
        have hnc : ¬(C < g j) := by omega
        simp [hnc]
      omega
    · have hgt : C < g m := by omega
      rw [List.range_succ, List.countP_append, List.countP_singleton,
          List.countP_append, List.countP_singleton]
      cases m with
      | zero =>
        simp only [List.range_zero, List.countP_nil, Nat.zero_add, Nat.sub_self, hgt, decide_true, Bool.true_and]
        rcases Nat.mod_two_eq_zero_or_one (g 0) with h | h <;> simp [h]
      | succ m' =>
        have hih := ih (fun j hj => hinc j (by omega)) (fun j hj => halt j (by omega))
        have hflip := halt m' (by omega)
        simp only [Nat.add_sub_cancel] at hih ⊢
        simp only [hgt, decide_true, Bool.true_and]
        rcases Nat.mod_two_eq_zero_or_one (g (m' + 1)) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (g m') with h0 | h0
        · omega
        · simp [h1, h0] at hih ⊢; omega
        · simp [h1, h0] at hih ⊢; omega
        · omega

/-! ## Crossing-run and inside-O run lists -/

def crossLeft (π : Nat → Nat) (e₁ k : Nat) : List Nat :=
  (List.range e₁).flatMap fun u => (List.range k).map fun j => segSum π u (e₁ + j)

def crossRight (π : Nat → Nat) (n e₁ k : Nat) : List Nat :=
  (List.range (n - (e₁ + k))).flatMap fun r =>
    (List.range k).map fun j => segSum π (e₁ + k - 1 - j) (e₁ + k + r)

def inO (π : Nat → Nat) (e₁ k : Nat) : List Nat :=
  (List.range k).flatMap fun a => (List.range (k - a)).map fun d => segSum π (e₁ + a) (e₁ + a + d)

theorem countP_odd_inO (π : Nat → Nat) (e₁ k : Nat)
    (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1) :
    (inO π e₁ k).countP (fun s => s % 2 == 1) = A k := by
  unfold inO
  rw [List.countP_flatMap, sum_map_range]
  simp only [Function.comp_def]
  have hinner : ∀ a, a < k →
      (((List.range (k - a)).map fun d => segSum π (e₁ + a) (e₁ + a + d)).countP fun s => s % 2 == 1) =
        (k - a + 1) / 2 := by
    intro a ha
    rw [List.countP_map]
    have hcongr : ∀ d ∈ List.range (k - a),
        (((fun s => s % 2 == 1) ∘ fun d => segSum π (e₁ + a) (e₁ + a + d)) d = true) ↔
        (decide ((d + 1) % 2 = 1) = true) := by
      intro d hd
      rw [List.mem_range] at hd
      simp only [Function.comp_def, segSum, show e₁ + a + d + 1 - (e₁ + a) = d + 1 by omega,
        beq_iff_eq, decide_eq_true_eq]
      have hp := rangeSum_parity_of_all_odd π (e₁ + a) (d + 1) (fun i hlo hhi => h2 i (by omega) (by omega))
      rw [hp]
    rw [List.countP_congr hcongr]
    clear hcongr
    generalize k - a = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> simp [h] <;> omega
  have hsum : ∀ N, N ≤ k →
      sumTo (fun a => (((List.range (k - a)).map fun d => segSum π (e₁ + a) (e₁ + a + d)).countP fun s => s % 2 == 1)) N
        + A (k - N) = A k := by
    intro N
    induction N with
    | zero => intro _; simp [sumTo]
    | succ N ih =>
      intro hN
      have ih := ih (by omega)
      simp only [sumTo]
      rw [hinner N (by omega)]
      have e1 : k - N = (k - (N + 1)) + 1 := by omega
      have hA : A (k - N) = A (k - (N + 1)) + (k - (N + 1) + 2) / 2 := by rw [e1]; rfl
      have e2 : (k - (N + 1) + 2) / 2 = (k - N + 1) / 2 := by omega
      omega
  have hfin := hsum k (Nat.le_refl k)
  simp only [Nat.sub_self, A, Nat.add_zero] at hfin
  exact hfin

theorem countP_odd_alt_range (f : Nat → Nat) (k : Nat)
    (hf : ∀ j, j < k → f j % 2 = (j + 1) % 2) :
    ((List.range k).map f).countP (fun s => s % 2 == 1) = (k + 1) / 2 := by
  rw [List.countP_map]
  have hcongr : ∀ j ∈ List.range k,
      (((fun s => s % 2 == 1) ∘ f) j = true) ↔ (decide ((j + 1) % 2 = 1) = true) := by
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp_def, hf j hj, beq_iff_eq, decide_eq_true_eq]
  rw [List.countP_congr hcongr]
  clear hcongr hf
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h <;> simp [h] <;> omega

theorem sumTo_const (c N : Nat) : sumTo (fun _ => c) N = N * c := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih => simp only [sumTo, ih, Nat.add_mul, Nat.one_mul]

theorem countP_odd_split (C : Nat) (l : List Nat) :
    l.countP (fun s => s % 2 == 1) =
      l.countP (fun s => s % 2 == 1 && decide (s ≤ C)) +
      l.countP (fun s => s % 2 == 1 && decide (C < s)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]; omega
    · by_cases hC : x ≤ C
      · have hC' : ¬(C < x) := by omega
        simp [h, hC, hC']; omega
      · have hC' : C < x := by omega
        simp [h, hC, hC']; omega

theorem sumTo_le_of_le (f g : Nat → Nat) (N : Nat) (h : ∀ u, u < N → f u ≤ g u) :
    sumTo f N ≤ sumTo g N := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo]
    have h1 := ih (fun u hu => h u (by omega))
    have h2 := h N (by omega)
    omega

/-! ## Properties of `crossLeft` and `crossRight` -/

theorem crossLeft_step (π : Nat → Nat) (u e₁ j : Nat) (hu : u < e₁) :
    segSum π u (e₁ + (j + 1)) = segSum π u (e₁ + j) + π (e₁ + j + 1) := by
  simp only [segSum]
  have e1 : e₁ + (j + 1) + 1 - u = (e₁ + j + 1 - u) + 1 := by omega
  have e2 : u + (e₁ + j + 1 - u) = e₁ + j + 1 := by omega
  rw [e1, rangeSum, e2]

theorem crossLeft_parity (π : Nat → Nat) (e₁ k u j : Nat) (hu : u < e₁) (hj : j < k)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1) :
    segSum π u (e₁ + j) % 2 = (j + 1) % 2 := by
  simp only [segSum]
  have hadd := rangeSum_add π u (e₁ - u) (j + 1)
  have e1 : e₁ - u + (j + 1) = e₁ + j + 1 - u := by omega
  have e2 : u + (e₁ - u) = e₁ := by omega
  rw [e1, e2] at hadd
  rw [hadd]
  have he := rangeSum_even_of_all_even π u (e₁ - u) (fun i hlo hhi => h1 i (by omega))
  have ho := rangeSum_parity_of_all_odd π e₁ (j + 1) (fun i hlo hhi => h2 i hlo (by omega))
  omega

theorem crossLeft_odd_total (π : Nat → Nat) (e₁ k : Nat)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1) :
    (crossLeft π e₁ k).countP (fun s => s % 2 == 1) = e₁ * ((k + 1) / 2) := by
  unfold crossLeft
  rw [List.countP_flatMap, sum_map_range]
  simp only [Function.comp_def]
  rw [sumTo_ext _ (fun _ => (k + 1) / 2) e₁ (fun u hu =>
    countP_odd_alt_range _ k (fun j hj => crossLeft_parity π e₁ k u j hu hj h1 h2))]
  exact sumTo_const _ e₁

theorem crossLeft_tail_le (π : Nat → Nat) (e₁ k C : Nat) (hk2 : k % 2 = 1)
    (hpos : ∀ i, e₁ ≤ i → i < e₁ + k → 1 ≤ π i)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1) :
    (crossLeft π e₁ k).countP (fun s => s % 2 == 0 && decide (C < s)) ≤
    (crossLeft π e₁ k).countP (fun s => s % 2 == 1 && decide (C < s)) := by
  unfold crossLeft
  rw [List.countP_flatMap, sum_map_range, List.countP_flatMap, sum_map_range]
  simp only [Function.comp_def]
  apply sumTo_le_of_le
  intro u hu
  rw [List.countP_map, List.countP_map]
  have hle := alt_inc_tail_le (fun j => segSum π u (e₁ + j)) C k
    (fun j hj => by
      rw [crossLeft_step π u e₁ j hu]
      have := hpos (e₁ + j + 1) (by omega) (by omega)
      omega)
    (fun j hj => by
      rw [crossLeft_step π u e₁ j hu]
      have := h2 (e₁ + j + 1) (by omega) (by omega)
      omega)
  have hlast : segSum π u (e₁ + (k - 1)) % 2 = 1 := by
    rw [crossLeft_parity π e₁ k u (k - 1) hu (by omega) h1 h2]; omega
  have hite : (if 0 < k ∧ segSum π u (e₁ + (k - 1)) % 2 = 0 then 1 else 0) = 0 := by
    simp [hlast]
  rw [hite, Nat.add_zero] at hle
  have hL : ((List.range k).countP ((fun s => s % 2 == 0 && decide (C < s)) ∘ fun j => segSum π u (e₁ + j))) =
      ((List.range k).countP fun j => decide (C < segSum π u (e₁ + j)) && (segSum π u (e₁ + j) % 2 == 0)) := by
    apply List.countP_congr; intro j _; simp [Function.comp_def, Bool.and_comm]
  have hR : ((List.range k).countP ((fun s => s % 2 == 1 && decide (C < s)) ∘ fun j => segSum π u (e₁ + j))) =
      ((List.range k).countP fun j => decide (C < segSum π u (e₁ + j)) && (segSum π u (e₁ + j) % 2 == 1)) := by
    apply List.countP_congr; intro j _; simp [Function.comp_def, Bool.and_comm]
  rw [hL, hR]; exact hle

theorem crossRight_step (π : Nat → Nat) (e₁ k r j : Nat) (hj : j + 1 < k) :
    segSum π (e₁ + k - 1 - (j + 1)) (e₁ + k + r) =
      π (e₁ + k - 1 - (j + 1)) + segSum π (e₁ + k - 1 - j) (e₁ + k + r) := by
  simp only [segSum]
  have hadd := rangeSum_add π (e₁ + k - 1 - (j + 1)) 1 (e₁ + k + r + 1 - (e₁ + k - 1 - j))
  have e1 : 1 + (e₁ + k + r + 1 - (e₁ + k - 1 - j)) = e₁ + k + r + 1 - (e₁ + k - 1 - (j + 1)) := by omega
  have e2 : e₁ + k - 1 - (j + 1) + 1 = e₁ + k - 1 - j := by omega
  rw [e1, e2] at hadd
  simp only [rangeSum, Nat.add_zero, Nat.zero_add] at hadd
  exact hadd

theorem crossRight_parity (π : Nat → Nat) (n e₁ k r j : Nat) (hle : e₁ + k ≤ n)
    (hr : r < n - (e₁ + k)) (hj : j < k)
    (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    segSum π (e₁ + k - 1 - j) (e₁ + k + r) % 2 = (j + 1) % 2 := by
  simp only [segSum]
  have hadd := rangeSum_add π (e₁ + k - 1 - j) (j + 1) (r + 1)
  have e1 : j + 1 + (r + 1) = e₁ + k + r + 1 - (e₁ + k - 1 - j) := by omega
  have e2 : e₁ + k - 1 - j + (j + 1) = e₁ + k := by omega
  rw [e1, e2] at hadd
  rw [hadd]
  have ho := rangeSum_parity_of_all_odd π (e₁ + k - 1 - j) (j + 1) (fun i hlo hhi => h2 i (by omega) (by omega))
  have he := rangeSum_even_of_all_even π (e₁ + k) (r + 1) (fun i hlo hhi => h3 i hlo (by omega))
  omega

theorem crossRight_odd_total (π : Nat → Nat) (n e₁ k : Nat) (hle : e₁ + k ≤ n)
    (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    (crossRight π n e₁ k).countP (fun s => s % 2 == 1) = (n - (e₁ + k)) * ((k + 1) / 2) := by
  unfold crossRight
  rw [List.countP_flatMap, sum_map_range]
  simp only [Function.comp_def]
  rw [sumTo_ext _ (fun _ => (k + 1) / 2) (n - (e₁ + k)) (fun r hr =>
    countP_odd_alt_range _ k (fun j hj => crossRight_parity π n e₁ k r j hle hr hj h2 h3))]
  exact sumTo_const _ (n - (e₁ + k))

theorem crossRight_tail_le (π : Nat → Nat) (n e₁ k C : Nat) (hle : e₁ + k ≤ n) (hk2 : k % 2 = 1)
    (hpos : ∀ i, e₁ ≤ i → i < e₁ + k → 1 ≤ π i)
    (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    (crossRight π n e₁ k).countP (fun s => s % 2 == 0 && decide (C < s)) ≤
    (crossRight π n e₁ k).countP (fun s => s % 2 == 1 && decide (C < s)) := by
  unfold crossRight
  rw [List.countP_flatMap, sum_map_range, List.countP_flatMap, sum_map_range]
  simp only [Function.comp_def]
  apply sumTo_le_of_le
  intro r hr
  rw [List.countP_map, List.countP_map]
  have hle' := alt_inc_tail_le (fun j => segSum π (e₁ + k - 1 - j) (e₁ + k + r)) C k
    (fun j hj => by
      rw [crossRight_step π e₁ k r j hj]
      have := hpos (e₁ + k - 1 - (j + 1)) (by omega) (by omega)
      omega)
    (fun j hj => by
      rw [crossRight_step π e₁ k r j hj]
      have := h2 (e₁ + k - 1 - (j + 1)) (by omega) (by omega)
      omega)
  have hlast : segSum π (e₁ + k - 1 - (k - 1)) (e₁ + k + r) % 2 = 1 := by
    rw [crossRight_parity π n e₁ k r (k - 1) hle hr (by omega) h2 h3]; omega
  have hite : (if 0 < k ∧ segSum π (e₁ + k - 1 - (k - 1)) (e₁ + k + r) % 2 = 0 then 1 else 0) = 0 := by
    simp [hlast]
  rw [hite, Nat.add_zero] at hle'
  have hL : ((List.range k).countP
      ((fun s => s % 2 == 0 && decide (C < s)) ∘ fun j => segSum π (e₁ + k - 1 - j) (e₁ + k + r))) =
      ((List.range k).countP fun j =>
        decide (C < segSum π (e₁ + k - 1 - j) (e₁ + k + r)) && (segSum π (e₁ + k - 1 - j) (e₁ + k + r) % 2 == 0)) := by
    apply List.countP_congr; intro j _; simp [Function.comp_def, Bool.and_comm]
  have hR : ((List.range k).countP
      ((fun s => s % 2 == 1 && decide (C < s)) ∘ fun j => segSum π (e₁ + k - 1 - j) (e₁ + k + r))) =
      ((List.range k).countP fun j =>
        decide (C < segSum π (e₁ + k - 1 - j) (e₁ + k + r)) && (segSum π (e₁ + k - 1 - j) (e₁ + k + r) % 2 == 1)) := by
    apply List.countP_congr; intro j _; simp [Function.comp_def, Bool.and_comm]
  rw [hL, hR]; exact hle'

/-! ## Spanning-run properties (`E₁ → O → E₂`) -/

theorem span_odd_and_gt (π : Nat → Nat) (e₁ k u v : Nat) (hk2 : k % 2 = 1)
    (hu : u < e₁) (hv : e₁ + k ≤ v)
    (hpos : 1 ≤ π u)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0)
    (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i ≤ v → π i % 2 = 0) :
    segSum π u v % 2 = 1 ∧ rangeSum π e₁ k < segSum π u v := by
  simp only [segSum]
  have hadd1 := rangeSum_add π u (e₁ - u) (v + 1 - e₁)
  have e1 : e₁ - u + (v + 1 - e₁) = v + 1 - u := by omega
  have e2 : u + (e₁ - u) = e₁ := by omega
  rw [e1, e2] at hadd1
  have hadd2 := rangeSum_add π e₁ k (v + 1 - (e₁ + k))
  have e3 : k + (v + 1 - (e₁ + k)) = v + 1 - e₁ := by omega
  rw [e3] at hadd2
  rw [hadd1, hadd2]
  have hp1 := rangeSum_even_of_all_even π u (e₁ - u) (fun i hlo hhi => h1 i (by omega))
  have hp2 := rangeSum_parity_of_all_odd π e₁ k (fun i hlo hhi => h2 i hlo hhi)
  have hp3 := rangeSum_even_of_all_even π (e₁ + k) (v + 1 - (e₁ + k)) (fun i hlo hhi => h3 i hlo (by omega))
  have hpos1 := rangeSum_pos_of_pos π u (e₁ - u) (by omega) hpos
  omega

/-! ## Total-sum split `T = sum(E₁) + S_O + sum(E₂)` -/

theorem total_split_eoe (π : Nat → Nat) (n e₁ k : Nat) (hle : e₁ + k ≤ n) :
    rangeSum π 0 n = rangeSum π 0 e₁ + rangeSum π e₁ k + rangeSum π (e₁ + k) (n - (e₁ + k)) := by
  have h1 := rangeSum_add π 0 (e₁ + k) (n - (e₁ + k))
  have e1 : e₁ + k + (n - (e₁ + k)) = n := by omega
  rw [e1, Nat.zero_add] at h1
  have h2 := rangeSum_add π 0 e₁ k
  rw [Nat.zero_add] at h2
  omega

/-! ## Main theorem: E ‖ O ‖ E with `|O|` odd -/

theorem eoe_odd_upper (n e₁ k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hle : e₁ + k ≤ n) (hk2 : k % 2 = 1)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 18 * n + 11 := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  let T := rangeSum π 0 n
  let S_O := rangeSum π e₁ k
  let T_E := T - S_O
  let M := max S_O T_E
  have hTsplit : T = rangeSum π 0 e₁ + S_O + rangeSum π (e₁ + k) (n - (e₁ + k)) :=
    total_split_eoe π n e₁ k hle
  have hSO_le_T : S_O ≤ T := by omega
  have hE1_le_TE : rangeSum π 0 e₁ ≤ T_E := by omega
  have hE2_le_TE : rangeSum π (e₁ + k) (n - (e₁ + k)) ≤ T_E := by omega
  let U := (allConsecSums n π).eraseDups
  have hnd : U.Nodup := nodup_eraseDups _
  have hmemU : ∀ x ∈ U, x ∈ allConsecSums n π := fun x hx => List.mem_eraseDups.mp hx

  -- Bucket 1: even sums ≤ M
  have hb1 : (U.filter fun s => s % 2 == 0 && decide (s ≤ M)).length ≤ M / 2 := by
    have hle1 := length_le_of_nodup_subset
      (l₁ := U.filter fun s => s % 2 == 0 && decide (s ≤ M)) (l₂ := evensUpTo M)
      (List.Nodup.sublist List.filter_sublist hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨b1, _⟩ := sum_bounds n π hpos x (hmemU x hx.1)
        have hcond : x % 2 = 0 ∧ x ≤ M := by simpa using hx.2
        exact mem_evensUpTo M x b1 hcond.2 hcond.1)
    simpa [evensUpTo] using hle1

  -- Bucket 3: odd sums > S_O
  have hb3 : (U.filter fun s => s % 2 == 1 && decide (S_O < s)).length ≤ (T - S_O + 1) / 2 := by
    have hle3 := length_le_of_nodup_subset
      (l₁ := U.filter fun s => s % 2 == 1 && decide (S_O < s)) (l₂ := oddsAbove S_O T)
      (List.Nodup.sublist List.filter_sublist hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨_, b2⟩ := sum_bounds n π hpos x (hmemU x hx.1)
        have hcond : x % 2 = 1 ∧ S_O < x := by simpa using hx.2
        exact mem_oddsAbove S_O T x hcond.2 b2 hcond.1)
    have hlen := oddsAbove_length_le S_O T
    omega

  -- Bucket 2: even sums > M come only from crossing runs > S_O
  have hb2 : (U.filter fun s => s % 2 == 0 && decide (M < s)).length ≤
      (crossLeft π e₁ k).countP (fun s => s % 2 == 0 && decide (S_O < s)) +
      (crossRight π n e₁ k).countP (fun s => s % 2 == 0 && decide (S_O < s)) := by
    have hle2 := length_le_of_nodup_subset
      (l₁ := U.filter fun s => s % 2 == 0 && decide (M < s))
      (l₂ := ((crossLeft π e₁ k) ++ (crossRight π n e₁ k)).filter (fun s => s % 2 == 0 && decide (S_O < s)))
      (List.Nodup.sublist List.filter_sublist hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hcond : x % 2 = 0 ∧ M < x := by simpa using hx.2
        obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π x (hmemU x hx.1)
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_append]
          by_cases hv1 : u + d < e₁
          · have hbd : segSum π u (u + d) ≤ rangeSum π 0 e₁ := by
              simp only [segSum]
              exact rangeSum_sub_le π 0 u (u + d + 1 - u) e₁ (by omega) (by omega)
            omega
          · by_cases hu2 : e₁ + k ≤ u
            · have hbd : segSum π u (u + d) ≤ rangeSum π (e₁ + k) (n - (e₁ + k)) := by
                simp only [segSum]
                exact rangeSum_sub_le π (e₁ + k) u (u + d + 1 - u) (n - (e₁ + k)) (by omega) (by omega)
              omega
            · by_cases hu1 : u < e₁
              · by_cases hv2 : u + d < e₁ + k
                · left
                  simp only [crossLeft, List.mem_flatMap, List.mem_map, List.mem_range]
                  exact ⟨u, hu1, u + d - e₁, by omega, by congr 1; omega⟩
                · have hsp := span_odd_and_gt π e₁ k u (u + d) hk2 hu1 (by omega) (hpos u hu) h1 h2
                    (fun i hi1 hi2 => h3 i hi1 (by omega))
                  omega
              · by_cases hv2 : u + d < e₁ + k
                · have hbd : segSum π u (u + d) ≤ S_O := by
                    simp only [segSum]
                    exact rangeSum_sub_le π e₁ u (u + d + 1 - u) k (by omega) (by omega)
                  omega
                · right
                  simp only [crossRight, List.mem_flatMap, List.mem_map, List.mem_range]
                  exact ⟨u + d - (e₁ + k), by omega, e₁ + k - 1 - u, by omega, by
                    have ea : e₁ + k - 1 - (e₁ + k - 1 - u) = u := by omega
                    have eb : e₁ + k + (u + d - (e₁ + k)) = u + d := by omega
                    rw [ea, eb]⟩
        · simp [hcond.1, show S_O < segSum π u (u + d) by omega])
    rw [List.filter_append, List.length_append] at hle2
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact hle2

  -- Bucket 4: odd sums ≤ S_O come only from inside-O odd runs or crossing odd runs ≤ S_O
  have hb4 : (U.filter fun s => s % 2 == 1 && decide (s ≤ S_O)).length ≤
      (inO π e₁ k).countP (fun s => s % 2 == 1) +
      (crossLeft π e₁ k).countP (fun s => s % 2 == 1 && decide (s ≤ S_O)) +
      (crossRight π n e₁ k).countP (fun s => s % 2 == 1 && decide (s ≤ S_O)) := by
    have hle4 := length_le_of_nodup_subset
      (l₁ := U.filter fun s => s % 2 == 1 && decide (s ≤ S_O))
      (l₂ := (inO π e₁ k).filter (fun s => s % 2 == 1) ++
             ((crossLeft π e₁ k).filter (fun s => s % 2 == 1 && decide (s ≤ S_O)) ++
              (crossRight π n e₁ k).filter (fun s => s % 2 == 1 && decide (s ≤ S_O))))
      (List.Nodup.sublist List.filter_sublist hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        have hcond : x % 2 = 1 ∧ x ≤ S_O := by simpa using hx.2
        obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π x (hmemU x hx.1)
        by_cases hv1 : u + d < e₁
        · have hev : segSum π u (u + d) % 2 = 0 := by
            simp only [segSum]
            exact rangeSum_even_of_all_even π u (u + d + 1 - u) (fun i hlo hhi => h1 i (by omega))
          omega
        · by_cases hu2 : e₁ + k ≤ u
          · have hev : segSum π u (u + d) % 2 = 0 := by
              simp only [segSum]
              exact rangeSum_even_of_all_even π u (u + d + 1 - u) (fun i hlo hhi => h3 i (by omega) (by omega))
            omega
          · by_cases hu1 : u < e₁
            · by_cases hv2 : u + d < e₁ + k
              · rw [List.mem_append]; right; rw [List.mem_append]; left
                rw [List.mem_filter]
                refine ⟨?_, by simp [hcond.1, hcond.2]⟩
                simp only [crossLeft, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨u, hu1, u + d - e₁, by omega, by congr 1; omega⟩
              · have hsp := span_odd_and_gt π e₁ k u (u + d) hk2 hu1 (by omega) (hpos u hu) h1 h2
                  (fun i hi1 hi2 => h3 i hi1 (by omega))
                omega
            · by_cases hv2 : u + d < e₁ + k
              · rw [List.mem_append]; left
                rw [List.mem_filter]
                refine ⟨?_, by simp [hcond.1]⟩
                simp only [inO, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨u - e₁, by omega, d, by omega, by
                  have ea : e₁ + (u - e₁) = u := by omega
                  rw [ea]⟩
              · rw [List.mem_append]; right; rw [List.mem_append]; right
                rw [List.mem_filter]
                refine ⟨?_, by simp [hcond.1, hcond.2]⟩
                simp only [crossRight, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨u + d - (e₁ + k), by omega, e₁ + k - 1 - u, by omega, by
                  have ea : e₁ + k - 1 - (e₁ + k - 1 - u) = u := by omega
                  have eb : e₁ + k + (u + d - (e₁ + k)) = u + d := by omega
                  rw [ea, eb]⟩)
    rw [List.length_append, List.length_append] at hle4
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
    omega

  -- Cancellation of crossing tails
  have htailL := crossLeft_tail_le π e₁ k S_O hk2 (fun i hlo hhi => hpos i (by omega)) h1 h2
  have htailR := crossRight_tail_le π n e₁ k S_O hle hk2 (fun i hlo hhi => hpos i (by omega)) h2 h3
  have htotL := crossLeft_odd_total π e₁ k h1 h2
  have htotR := crossRight_odd_total π n e₁ k hle h2 h3
  have hsplL := countP_odd_split S_O (crossLeft π e₁ k)
  have hsplR := countP_odd_split S_O (crossRight π n e₁ k)
  have hinO := countP_odd_inO π e₁ k h2

  -- Combine the four buckets
  have hfour := four_bucket_length M S_O U
  have hS_comb : distinctSumCount n π ≤
      M / 2 + (T - S_O + 1) / 2 + A k + (n - k) * ((k + 1) / 2) := by
    have hnk : e₁ * ((k + 1) / 2) + (n - (e₁ + k)) * ((k + 1) / 2) = (n - k) * ((k + 1) / 2) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hU : distinctSumCount n π = U.length := rfl
    omega

  -- Bound 4 * (M / 2 + (T - S_O + 1) / 2) ≤ n² + 2n + 2
  have hT_le : 2 * T ≤ n * n + n := by
    have h := total_le n π hp
    rw [Nat.mul_succ] at h
    exact h
  have hSO_lb : n * n ≤ 4 * S_O := odd_block_sum_lower n e₁ k π hp hle h1 h3
  have hcap : 4 * (M / 2 + (T - S_O + 1) / 2) ≤ n * n + 2 * n + 2 := by
    have hM : M = S_O ∨ M = T_E := by
      dsimp only [M]
      rcases Nat.le_total S_O T_E with h | h
      · right; exact Nat.max_eq_right h
      · left; exact Nat.max_eq_left h
    rcases hM with hM | hM <;> omega

  -- Odd-count bound 2k ≤ n + 1
  have hk_le : 2 * k ≤ n + 1 := by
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
    simp only [f] at hk
    omega

  -- Final algebra: 4·(k+1)² + 8·(n - k)·(k + 1) ≤ 3n² + 10n + 3
  have hA := A_closed k
  have hA_odd : 4 * A k = (k + 1) * (k + 1) := by
    simp [hk2] at hA; omega
  have hcross_eq : 2 * ((n - k) * ((k + 1) / 2)) = (n - k) * (k + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (n - k), Nat.mul_assoc]
    congr 1; omega
  have hquad : 4 * ((k + 1) * (k + 1)) + 8 * ((n - k) * (k + 1)) ≤ 3 * (n * n) + 10 * n + 3 := by
    let x := k + 1
    let y := n + 3 - 2 * x
    have hy : y + 2 * x = n + 3 := by omega
    have hprod_eq : 4 * (x * x) + 8 * ((n - k) * x) = (2 * x) * (3 * n + 1 + y) := by
      have h1' : 3 * n + 1 + y = 2 * x + 4 * (n - k) := by omega
      rw [h1', Nat.mul_add (2 * x)]
      have c1 : 2 * x * (2 * x) = 4 * (x * x) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x 2 x, ← Nat.mul_assoc]
      have c2 : 2 * x * (4 * (n - k)) = 8 * ((n - k) * x) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm x 4 (n - k), ← Nat.mul_assoc, Nat.mul_comm x (n - k)]
      rw [c1, c2]
    have hstep : y * (3 * n + 1 + y) + (2 * x) * (3 * n + 1 + y) = (n + 3) * (3 * n + 1 + y) := by
      rw [← Nat.add_mul, hy]
    have hL : y * (3 * n + 1 + y) = 3 * (n * y) + y + y * y := by
      simp only [Nat.mul_add, Nat.mul_one]
      have e_yn : y * (3 * n) = 3 * (n * y) := by rw [Nat.mul_left_comm, Nat.mul_comm y n]
      omega
    have hR : (n + 3) * (3 * n + 1 + y) = 3 * (n * n) + 10 * n + 3 + n * y + 3 * y := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have e_n3n : n * (3 * n) = 3 * (n * n) := by rw [Nat.mul_left_comm]
      have e_33n : 3 * (3 * n) = 9 * n := by omega
      omega
    have e_nm1 : (n - 1) * y + y = n * y := by
      have hn1 : (n - 1) + 1 = n := by omega
      calc (n - 1) * y + y = (n - 1) * y + 1 * y := by rw [Nat.one_mul]
        _ = ((n - 1) + 1) * y := by rw [← Nat.add_mul]
        _ = n * y := by rw [hn1]
    have hident : (2 * x) * (3 * n + 1 + y) + 2 * ((n - 1) * y) + y * y = 3 * (n * n) + 10 * n + 3 := by
      omega
    have hq : 4 * (x * x) + 8 * ((n - k) * x) ≤ 3 * (n * n) + 10 * n + 3 := by omega
    exact hq
  omega

/-! ## Complete E ‖ O ‖ E ceiling (all `k`, closing `CNT-4` / `CASE P9`) -/

theorem eoe_upper_all (n e₁ k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hle : e₁ + k ≤ n)
    (h1 : ∀ i, i < e₁ → π i % 2 = 0) (h2 : ∀ i, e₁ ≤ i → i < e₁ + k → π i % 2 = 1)
    (h3 : ∀ i, e₁ + k ≤ i → i < n → π i % 2 = 0) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · exact eoe_upper n e₁ k π hp hle hk0 h1 h2 h3
  · have h := eoe_odd_upper n e₁ k π hp hle hk1 h1 h2 h3
    omega

end E34OE

#print axioms E34OE.eoe_odd_upper
#print axioms E34OE.eoe_upper_all

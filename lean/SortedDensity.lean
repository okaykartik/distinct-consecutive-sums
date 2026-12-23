/-
SortedDensity.lean — the run density of the sorted arrangement 1, 2, 3, ... is logarithmic.

Core Lean 4 only (no Mathlib).  Compile with:  lean SortedDensity.lean

A run is the block a+1, a+2, ..., a+L (start a, length L >= 1); its sum is `S a L`.

Proved here:
  * `two_S`           2 * S a L = L * (2a + L + 1)
  * `S_step`          runs of one length L have sums in arithmetic progression, step L
  * `S_min`           a run of length L has sum at least L(L+1)/2
  * `run_iff_factor`  s is a sum of a length-L run  iff  2s = L * M with L < M, L + M odd
  * `window_le`, `window_ge`
                      a window of W consecutive integers holds between W/L and W/L + 1
                      sums of length-L runs (the lower bound once L(L+1)/2 <= s)
  * `harmonic_le`, `harmonic_ge`
                      sum_{L <= m} floor(W/L) is at most W*t for m < 2^t,
                      and at least (T*W - 2^(T+1))/2 for m = 2^T
  * `density_le`, `density_ge`
                      the number of runs with sum in (s, s+W] is
                        at most  W*t + m            ((m+1)(m+2) > 2(s+W), m < 2^t)
                        at least (T*W - 2^(T+1))/2  (2^T (2^T+1) <= 2s, enough starts)
    With m ~ sqrt(2s): per integer, between about (1/4) log2 s and (1/2) log2 s + 1.

  * `collision_of_odd_factor`, `collision_three`
                      every multiple (2h+1)q of an odd number >= 3, with q >= h+1, is the sum
                      of two different runs; so every 3 consecutive integers >= 6 hold a repeat
  * `odd_divisor_of_run`, `run_of_odd_divisor`, `S_inj`
                      runs with sum s <-> odd divisors of s (length d, or length 2s/d);
                      the equality of the two counts as numbers is not formalised

Not proved here (needs real analysis, i.e. Mathlib): the limiting density
arcosh(1/sqrt(2s)) and the shape ceiling tanh(k)/2.
-/

namespace SortedDensity

/-- Sum of the run a+1, ..., a+L. -/
def S (a : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => S a L + (a + L + 1)

theorem two_S (a L : Nat) : 2 * S a L = L * (2*a + L + 1) := by
  induction L with
  | zero => simp [S]
  | succ L ih =>
    simp only [S, Nat.mul_add, Nat.add_mul] at *
    omega

/-- Sums of runs of one length form an arithmetic progression with step L. -/
theorem S_step (a L : Nat) : S (a+1) L = S a L + L := by
  induction L with
  | zero => simp [S]
  | succ L ih => simp only [S, ih]; omega

theorem S_shift (a L : Nat) : S a L = S 0 L + a * L := by
  induction a with
  | zero => simp
  | succ a ih => rw [S_step, ih, Nat.add_mul]; omega

/-- A run of length L has sum at least L(L+1)/2. -/
theorem S_min (a L : Nat) : L * (L+1) ≤ 2 * S a L := by
  rw [two_S]; apply Nat.mul_le_mul_left; omega

/-- Runs of length L with sum s correspond to factorisations 2s = L*M,
    L < M, of opposite parity. -/
theorem run_iff_factor (s L : Nat) :
    (∃ a, S a L = s) ↔ ∃ M, L * M = 2 * s ∧ L < M ∧ (L + M) % 2 = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨2*a + L + 1, (two_S a L).symm, by omega, by omega⟩
  · rintro ⟨M, hM, hlt, hpar⟩
    refine ⟨(M - L - 1) / 2, ?_⟩
    have h2 : 2 * ((M - L - 1) / 2) + L + 1 = M := by omega
    have := two_S ((M - L - 1) / 2) L
    rw [h2, hM] at this
    omega

/-! ### Counting -/

/-- Number of a < N with p a. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N+1 => cnt p N + (if p N then 1 else 0)

theorem cnt_le_of_interval (p : Nat → Bool) (lo k : Nat)
    (h : ∀ a, p a = true → lo ≤ a ∧ a < lo + k) :
    ∀ N, cnt p N ≤ k ∧ cnt p N ≤ N - lo := by
  intro N
  induction N with
  | zero => simp [cnt]
  | succ N ih =>
    simp only [cnt]
    by_cases hp : p N = true
    · have := h N hp
      simp [hp]; omega
    · simp [hp]; omega

theorem cnt_ge_of_interval (p : Nat → Bool) (lo k : Nat)
    (h : ∀ a, lo ≤ a → a < lo + k → p a = true) :
    ∀ N, N ≤ lo + k → N - lo ≤ cnt p N := by
  intro N
  induction N with
  | zero => simp [cnt]
  | succ N ih =>
    intro hN
    simp only [cnt]
    by_cases hlo : lo ≤ N
    · have := h N hlo (by omega)
      simp [this]; omega
    · omega

theorem cnt_mono (p : Nat → Bool) (N j : Nat) : cnt p N ≤ cnt p (N + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc]; simp only [cnt]; omega

theorem cnt_zero (p : Nat → Bool) (h : ∀ a, p a = false) : ∀ N, cnt p N = 0 := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => simp [cnt, ih, h]

/-- The run (a, L) has its sum in the window (s, s+W]. -/
def win (s W L a : Nat) : Bool := decide (s < S a L ∧ S a L ≤ s + W)

/-- A window of W integers holds at most W/L + 1 sums of length-L runs. -/
theorem window_le (s W L N : Nat) (hL : 0 < L) : cnt (win s W L) N ≤ W / L + 1 := by
  have hW : W < L * (W / L + 1) := Nat.lt_mul_div_succ W hL
  by_cases hs : S 0 L ≤ s
  · -- starts lie in [d/L + 1, d/L + W/L + 1]
    have hd : s - S 0 L < L * ((s - S 0 L) / L + 1) := Nat.lt_mul_div_succ _ hL
    have hd' : L * ((s - S 0 L) / L) ≤ s - S 0 L := Nat.mul_div_le _ _
    refine (cnt_le_of_interval _ ((s - S 0 L) / L + 1) (W / L + 1) ?_ N).1
    intro a ha
    simp only [win, decide_eq_true_eq] at ha
    rw [S_shift a L] at ha
    constructor
    · -- a*L > d  →  a ≥ d/L + 1
      apply Classical.byContradiction; intro hc
      have : a ≤ (s - S 0 L) / L := by omega
      have := Nat.mul_le_mul_left L this
      rw [Nat.mul_comm L a] at this
      omega
    · apply Classical.byContradiction; intro hc
      have : ((s - S 0 L) / L + 1) + (W / L + 1) ≤ a := by omega
      have := Nat.mul_le_mul_left L this
      rw [Nat.mul_add, Nat.mul_comm L a] at this
      omega
  · refine (cnt_le_of_interval _ 0 (W / L + 1) ?_ N).1
    intro a ha
    simp only [win, decide_eq_true_eq] at ha
    rw [S_shift a L] at ha
    constructor
    · omega
    · apply Classical.byContradiction; intro hc
      have : W / L + 1 ≤ a := by omega
      have := Nat.mul_le_mul_left L this
      rw [Nat.mul_comm L a] at this
      omega

/-- Once length L can reach below s, and there are enough starts, the window
    holds at least W/L sums of length-L runs. -/
theorem window_ge (s W L N : Nat) (hL : 0 < L) (hs : S 0 L ≤ s) (hN : s + W < N) :
    W / L ≤ cnt (win s W L) N := by
  have hd : s - S 0 L < L * ((s - S 0 L) / L + 1) := Nat.lt_mul_div_succ _ hL
  have hd' : L * ((s - S 0 L) / L) ≤ s - S 0 L := Nat.mul_div_le _ _
  have hW' : L * (W / L) ≤ W := Nat.mul_div_le _ _
  have h1 : (s - S 0 L) / L ≤ s - S 0 L := Nat.div_le_self _ _
  have h2 : W / L ≤ W := Nat.div_le_self _ _
  have key := cnt_ge_of_interval (win s W L) ((s - S 0 L) / L + 1) (W / L) (by
    intro a hlo hhi
    simp only [win, decide_eq_true_eq]
    rw [S_shift a L]
    have ha1 := Nat.mul_le_mul_left L hlo
    have ha2 : a ≤ (s - S 0 L) / L + W / L := by omega
    have ha3 := Nat.mul_le_mul_left L ha2
    rw [Nat.mul_add] at ha3
    rw [Nat.mul_comm L a] at ha1 ha3
    omega) ((s - S 0 L) / L + 1 + W / L) (Nat.le_refl _)
  have hm := cnt_mono (win s W L) ((s - S 0 L) / L + 1 + W / L)
    (N - ((s - S 0 L) / L + 1 + W / L))
  have : (s - S 0 L) / L + 1 + W / L + (N - ((s - S 0 L) / L + 1 + W / L)) = N := by omega
  rw [this] at hm
  omega

/-! ### Sums over lengths -/

/-- f 1 + f 2 + ... + f m. -/
def tot (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => tot f m + f (m+1)

theorem tot_le_tot (f g : Nat → Nat) (m : Nat) (h : ∀ L, 0 < L → L ≤ m → f L ≤ g L) :
    tot f m ≤ tot g m := by
  induction m with
  | zero => simp [tot]
  | succ m ih =>
    simp only [tot]
    have := ih (fun L h0 hl => h L h0 (by omega))
    have := h (m+1) (by omega) (Nat.le_refl _)
    omega

theorem tot_add (f g : Nat → Nat) (m : Nat) :
    tot (fun L => f L + g L) m = tot f m + tot g m := by
  induction m with
  | zero => simp [tot]
  | succ m ih => simp only [tot, ih]; omega

theorem tot_one (m : Nat) : tot (fun _ => 1) m = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [tot, ih]

theorem tot_mono (f : Nat → Nat) (m j : Nat) : tot f m ≤ tot f (m + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc]; simp only [tot]; omega

theorem tot_ext_zero (f : Nat → Nat) (m : Nat) (h : ∀ L, m < L → f L = 0) :
    ∀ j, tot f (m + j) = tot f m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc]; simp only [tot, ih, h (m + j + 1) (by omega)]; omega

theorem tot_block_le (f : Nat → Nat) (m B : Nat) (h : ∀ L, m < L → f L ≤ B) :
    ∀ j, tot f (m + j) ≤ tot f m + j * B := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc]; simp only [tot, Nat.add_mul]
    have := h (m + j + 1) (by omega)
    omega

theorem tot_block_ge (f : Nat → Nat) (m B : Nat) :
    ∀ j, (∀ L, m < L → L ≤ m + j → B ≤ f L) → tot f m + j * B ≤ tot f (m + j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h
    rw [← Nat.add_assoc]; simp only [tot, Nat.add_mul]
    have := ih (fun L h1 h2 => h L h1 (by omega))
    have := h (m + j + 1) (by omega) (by omega)
    omega

/-- The harmonic sum floor(W/1) + ... + floor(W/m). -/
def H (W m : Nat) : Nat := tot (fun L => W / L) m

theorem H_dyadic_le (W : Nat) : ∀ t, H W (2^t - 1) ≤ W * t := by
  intro t
  induction t with
  | zero => simp [H, tot]
  | succ t ih =>
    have hpos : 0 < 2^t := Nat.two_pow_pos t
    have hb := tot_block_le (fun L => W / L) (2^t - 1) (W / 2^t)
      (fun L hL => Nat.div_le_div_left (by omega) hpos) (2^t)
    have hm : 2^t * (W / 2^t) ≤ W := Nat.mul_div_le _ _
    have he : 2^t - 1 + 2^t = 2^(t+1) - 1 := by rw [Nat.pow_succ]; omega
    rw [he] at hb
    simp only [H] at *
    rw [Nat.mul_add]
    omega

/-- Upper harmonic bound: for m < 2^t the sum is at most W * t. -/
theorem harmonic_le (W m t : Nat) (hm : m < 2^t) : H W m ≤ W * t := by
  have h := tot_mono (fun L => W / L) m (2^t - 1 - m)
  have : m + (2^t - 1 - m) = 2^t - 1 := by omega
  rw [this] at h
  exact Nat.le_trans h (H_dyadic_le W t)

/-- Lower harmonic bound: T * W ≤ 2 * (sum up to 2^T) + 2^(T+1). -/
theorem harmonic_ge (W : Nat) : ∀ T, T * W ≤ 2 * H W (2^T) + 2^(T+1) := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    have hpos : 0 < 2^(T+1) := Nat.two_pow_pos _
    have hb := tot_block_ge (fun L => W / L) (2^T) (W / 2^(T+1)) (2^T)
      (fun L h1 h2 => Nat.div_le_div_left (by rw [Nat.pow_succ]; omega) (by omega))
    have hw : W < 2^(T+1) * (W / 2^(T+1) + 1) := Nat.lt_mul_div_succ W hpos
    have he : 2^T + 2^T = 2^(T+1) := by rw [Nat.pow_succ]; omega
    have e2 : 2^(T+1+1) = 2^(T+1) + 2^(T+1) := by rw [Nat.pow_succ]; omega
    have e3 : 2^(T+1) * (W / 2^(T+1) + 1) = 2 * (2^T * (W / 2^(T+1))) + 2^(T+1) := by
      rw [Nat.mul_add, ← he, Nat.add_mul]; omega
    rw [he] at hb
    simp only [H] at *
    rw [Nat.add_mul]
    omega

/-! ### The density of runs -/

/-- Number of runs (start a < N, length 1 ≤ L ≤ M) with sum in (s, s+W]. -/
def R (s W N M : Nat) : Nat := tot (fun L => cnt (win s W L) N) M

theorem win_false_of_long (s W L : Nat) (h : 2 * (s + W) < L * (L + 1)) :
    ∀ a, win s W L a = false := by
  intro a
  have := S_min a L
  simp only [win, decide_eq_false_iff_not]
  omega

theorem long_mono (m L : Nat) (h : m < L) : (m+1) * (m+2) ≤ L * (L+1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- Upper bound.  If (m+1)(m+2) > 2(s+W) and m < 2^t, then for every number of
    starts N and every length cap M, at most W*t + m runs have sum in (s, s+W]. -/
theorem density_le (s W m t : Nat) (hm : 2 * (s + W) < (m+1) * (m+2)) (ht : m < 2^t)
    (N M : Nat) : R s W N M ≤ W * t + m := by
  have hz : ∀ L, m < L → cnt (win s W L) N = 0 := fun L hL =>
    cnt_zero _ (win_false_of_long s W L (Nat.lt_of_lt_of_le hm (long_mono m L hL))) N
  have hcap : R s W N M ≤ R s W N m := by
    simp only [R]
    by_cases hM : M ≤ m
    · have := tot_mono (fun L => cnt (win s W L) N) M (m - M)
      have e : M + (m - M) = m := by omega
      rw [e] at this; exact this
    · have := tot_ext_zero (fun L => cnt (win s W L) N) m hz (M - m)
      have e : m + (M - m) = M := by omega
      rw [e] at this; omega
  have hsum : R s W N m ≤ tot (fun L => W / L + 1) m :=
    tot_le_tot _ _ m (fun L h0 _ => window_le s W L N h0)
  have hadd := tot_add (fun L => W / L) (fun _ => 1) m
  rw [tot_one] at hadd
  have hh := harmonic_le W m t ht
  simp only [H] at hh
  omega

/-- Lower bound.  If 2^T (2^T + 1) ≤ 2s and N > s + W, then the runs with
    start a < N and length ≤ 2^T already give  T*W ≤ 2 * (count) + 2^(T+1). -/
theorem density_ge (s W T N : Nat) (hT : 2^T * (2^T + 1) ≤ 2 * s) (hN : s + W < N) :
    T * W ≤ 2 * R s W N (2^T) + 2^(T+1) := by
  have hsum : tot (fun L => W / L) (2^T) ≤ R s W N (2^T) := by
    apply tot_le_tot
    intro L h0 hl
    apply window_ge s W L N h0 _ hN
    have h2 := two_S 0 L
    have : L * (2 * 0 + L + 1) ≤ 2^T * (2^T + 1) := Nat.mul_le_mul hl (by omega)
    omega
  have := harmonic_ge W T
  simp only [H] at this
  omega

/-! ### Collisions are arithmetic: one run per odd divisor -/

/-- For one length, different starts give different sums. -/
theorem S_inj (a b L : Nat) (hL : 0 < L) (h : S a L = S b L) : a = b := by
  rw [S_shift a L, S_shift b L] at h
  exact Nat.eq_of_mul_eq_mul_right hL (by omega)

/-- The run of odd length 2h+1 centred on q has sum (2h+1) * q. -/
theorem S_odd_length (h q : Nat) (hq : h + 1 ≤ q) : S (q - h - 1) (2*h+1) = (2*h+1) * q := by
  have := two_S (q - h - 1) (2*h+1)
  have e : 2 * (q - h - 1) + (2*h+1) + 1 = 2 * q := by omega
  rw [e, Nat.mul_left_comm] at this
  omega

/-- The run of even length 2q straddling h + 1/2 has sum q * (2h+1). -/
theorem S_even_length (h q : Nat) (hq : q ≤ h) : S (h - q) (2*q) = q * (2*h+1) := by
  have := two_S (h - q) (2*q)
  have e : 2 * (h - q) + 2*q + 1 = 2*h+1 := by omega
  rw [e, Nat.mul_assoc] at this
  omega

/-- Every multiple (2h+1) * q of an odd number 2h+1 ≥ 3, with q ≥ h+1, is hit twice:
    by the single value itself and by a run of length 2h+1. -/
theorem collision_of_odd_factor (h q : Nat) (hh : 0 < h) (hq : h + 1 ≤ q) :
    S ((2*h+1) * q - 1) 1 = (2*h+1) * q ∧ S (q - h - 1) (2*h+1) = (2*h+1) * q ∧
    (1 : Nat) ≠ 2*h+1 := by
  refine ⟨?_, S_odd_length h q hq, by omega⟩
  have : 0 < (2*h+1) * q := Nat.mul_pos (by omega) (by omega)
  simp only [S]; omega

/-- So every three consecutive integers from 6 on contain a repeated sum: 3q = (q-1)+q+(q+1). -/
theorem collision_three (q : Nat) (hq : 2 ≤ q) : S (3*q - 1) 1 = 3*q ∧ S (q - 2) 3 = 3*q := by
  simp only [S]; omega

/-- Each run with sum s gives an odd divisor d of s: its length L, or the cofactor 2s / L. -/
theorem odd_divisor_of_run (a L : Nat) :
    ∃ d, d % 2 = 1 ∧ d ∣ S a L ∧ (L = d ∨ L * d = 2 * S a L) := by
  have h2 := two_S a L
  by_cases hL : L % 2 = 1
  · refine ⟨L, hL, ⟨a + (L+1)/2, ?_⟩, Or.inl rfl⟩
    have e : 2*a + L + 1 = 2 * (a + (L+1)/2) := by omega
    rw [e, Nat.mul_left_comm] at h2
    omega
  · refine ⟨2*a + L + 1, by omega, ⟨L/2, ?_⟩, Or.inr h2.symm⟩
    have e : L = 2 * (L/2) := by omega
    rw [e, Nat.mul_assoc, Nat.mul_comm (L/2)] at h2
    rw [← e] at h2
    omega

/-- Each odd divisor d = 2h+1 of s = d * q (q ≥ 1) gives a run with sum s,
    of length d or of length 2s / d. -/
theorem run_of_odd_divisor (h q : Nat) (hq : 0 < q) :
    ∃ a L, 0 < L ∧ S a L = (2*h+1) * q ∧ (L = 2*h+1 ∨ L * (2*h+1) = 2 * ((2*h+1) * q)) := by
  by_cases hc : h + 1 ≤ q
  · exact ⟨q - h - 1, 2*h+1, by omega, S_odd_length h q hc, Or.inl rfl⟩
  · refine ⟨h - q, 2*q, by omega, ?_, Or.inr ?_⟩
    · rw [S_even_length h q (by omega), Nat.mul_comm]
    · rw [Nat.mul_assoc, Nat.mul_comm q]

end SortedDensity

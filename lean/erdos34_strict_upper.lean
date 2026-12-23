/-
  ==============================================================================
  ERDŐS PROBLEM #34: THE KERNEL UPPER BOUND IS STRICT (c < 0.4379188)
  ==============================================================================

  Pure Lean 4 (Init only, no Mathlib, no sorry, no axiom declarations).
  Checked with Lean 4.36.0: `lean erdos34_strict_upper.lean`.

  Theorem B (`erdos34_upper_cert_verified.lean`) applies the pointwise inequality
  `indicator_le_linear`,  1[r ≥ 1] ≤ Λ + (1 − Λ) r,  to every target sum s ∈ {1, …, T_n},
  sums, and bounds the resulting kernel functional
      K_Λ(π) = Σ_s [ Λ(s/n²) + (1 − Λ(s/n²)) r_π(s) ]
  by (0.4379188 + o(1)) n².  This file proves the finite, exact part of an argument
  showing that the bound is never attained, without computing the gap:

  1. `kernelB_strict_margin`: Λ_B never touches 0 or 1.  The four Bernstein
     certificates of Theorem B have strictly positive coefficients, so they leave
     headroom: 7/480000 ≤ Λ_B ≤ 1 − 7/480000.  (Any positive margin would do.)
  2. `pointwise_strict_slack`: if m ≤ Λ ≤ 1 − m, then
         1[r ≥ 1] + m |r − 1| ≤ Λ + (1 − Λ) r      for every integer r ≥ 0.
     A sum that is missed (r = 0) or repeated (r ≥ 2) leaves slack at least m.
  3. `strict_kernel_bound`: summing, with Σ_s r(s) = T (every interval has a sum)
     and the exact L¹ identity Σ_s |r(s) − 1| = 2 (T − S):
         (1 − 2m) S(π) ≤ K_Λ(π) − 2m T.
  4. `strict_improvement`: dividing by n² and letting n → ∞ (T/n² → 1/2) gives
         limsup S/n² ≤ (U − m)/(1 − 2m),   which is < U exactly when U < 1/2.
     Theorem B's own value U = 0.4379188 is below 1/2, so it forces ≈ 0.062 n²
     missed sums, each costing at least m: the bound improves itself.
     The rational inequality is proved here; with m = 7/480000 it gives
     (U − m)/(1 − 2m) = 26274253/59998250 < 0.4379170.

  The passage to the limit in step 4 uses the same analytic input as Theorem B
  (the weak-limit step behind its `AnalyticBridge`); see
  `synthesis/strict_upper_bound.md` for the full written proof. Section 5 (`stair_kernel_bound`) does the same for every kernel, including kernels that touch 0 or 1.
-/

namespace Erdos34Strict

-- ============================================================================
-- SECTION 1: FINITE SUMS (as in erdos34_unified_L1.lean)
-- ============================================================================

def sumInt (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

def absInt (x : Int) : Int := if 0 <= x then x else -x

def indPos (r : Nat) : Int := if 1 <= r then 1 else 0

theorem sumInt_congr (f g : Nat -> Int) (M : Nat) (h : forall s, s < M -> f s = g s) :
    sumInt f M = sumInt g M := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun s hs => h s (by omega)), h k (by omega)]

theorem sumInt_add (f g : Nat -> Int) (M : Nat) :
    sumInt (fun s => f s + g s) M = sumInt f M + sumInt g M := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

theorem sumInt_sub (f g : Nat -> Int) (M : Nat) :
    sumInt (fun s => f s - g s) M = sumInt f M - sumInt g M := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

theorem sumInt_const (c : Int) (M : Nat) :
    sumInt (fun _ => c) M = (M : Int) * c := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

theorem sumInt_mul_left (c : Int) (f : Nat -> Int) (M : Nat) :
    sumInt (fun s => c * f s) M = c * sumInt f M := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [ih, Int.mul_add]

theorem sumInt_le (f g : Nat -> Int) (M : Nat) (h : forall s, s < M -> f s <= g s) :
    sumInt f M <= sumInt g M := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun s hs => h s (by omega))
    have h2 := h k (by omega)
    omega

theorem pointwise_L1_identity (r : Nat) :
    2 * (1 - indPos r) + ((r : Int) - 1) = absInt ((r : Int) - 1) := by
  unfold indPos absInt
  by_cases h : 1 <= r
  · simp [h]; omega
  · have hr0 : r = 0 := by omega
    subst hr0; simp

/-- Exact L¹ identity: if the counts r(0), …, r(M−1) sum to M, then
    Σ |r(s) − 1| = 2 (M − S), where S = #{s : r(s) ≥ 1}. -/
theorem exact_L1_identity (r : Nat -> Nat) (M : Nat)
    (hsum : sumInt (fun s => (r s : Int)) M = (M : Int)) :
    2 * ((M : Int) - sumInt (fun s => indPos (r s)) M) =
      sumInt (fun s => absInt ((r s : Int) - 1)) M := by
  have hzero : sumInt (fun s => (r s : Int) - 1) M = 0 := by
    rw [sumInt_sub, hsum, sumInt_const]; omega
  have hpw : sumInt (fun s => 2 * (1 - indPos (r s)) + ((r s : Int) - 1)) M =
      sumInt (fun s => absInt ((r s : Int) - 1)) M :=
    sumInt_congr _ _ M (fun s _ => pointwise_L1_identity (r s))
  rw [← hpw, sumInt_add, hzero, Int.add_zero, sumInt_mul_left, sumInt_sub, sumInt_const]
  omega

-- ============================================================================
-- SECTION 2: Λ_B STAYS STRICTLY INSIDE (0, 1)
-- ============================================================================

private theorem pow_nonneg_int (x : Int) (hx : 0 <= x) : ∀ n : Nat, 0 <= x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_nonneg_int x hx n) hx

private theorem bernstein_term_nonneg (c v1 v2 : Int) (k n : Nat)
    (hc : 0 <= c) (h1 : 0 <= v1) (h2 : 0 <= v2) :
    0 <= c * (v1 ^ k) * (v2 ^ n) := by
  have p1 := pow_nonneg_int v1 h1 k
  have p2 := pow_nonneg_int v2 h2 n
  exact Int.mul_nonneg (Int.mul_nonneg hc p1) p2

/-- Theorem B's homogenized kernel numerator, `10000 * S^9 * Λ_B(u / S)` with u = S cos(ω s)
    (identical to `kernelBNum` in `erdos34_upper_cert_verified.lean`). -/
def kernelBNum (S u : Int) : Int :=
  5000 * S ^ 9 + 14531 * u * S ^ 8 - 26620 * u ^ 3 * S ^ 6
    + 32256 * u ^ 5 * S ^ 4 - 20288 * u ^ 7 * S ^ 2 + 5120 * u ^ 9

private theorem kernelB_odd_sym (S u : Int) :
    kernelBNum S (-u) = 10000 * S ^ 9 - kernelBNum S u := by
  unfold kernelBNum
  grind

private def bern9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 v1 v2 : Int) : Int :=
  c0 * v1 ^ 0 * v2 ^ 9 + c1 * v1 ^ 1 * v2 ^ 8 + c2 * v1 ^ 2 * v2 ^ 7 +
  c3 * v1 ^ 3 * v2 ^ 6 + c4 * v1 ^ 4 * v2 ^ 5 + c5 * v1 ^ 5 * v2 ^ 4 +
  c6 * v1 ^ 6 * v2 ^ 3 + c7 * v1 ^ 7 * v2 ^ 2 + c8 * v1 ^ 8 * v2 ^ 1 +
  c9 * v1 ^ 9 * v2 ^ 0

private theorem bern9_nonneg (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 v1 v2 : Int)
    (h0 : 0 <= c0) (h1 : 0 <= c1) (h2 : 0 <= c2) (h3 : 0 <= c3) (h4 : 0 <= c4)
    (h5 : 0 <= c5) (h6 : 0 <= c6) (h7 : 0 <= c7) (h8 : 0 <= c8) (h9 : 0 <= c9)
    (hv1 : 0 <= v1) (hv2 : 0 <= v2) :
    0 <= bern9 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 v1 v2 := by
  unfold bern9
  have t0 := bernstein_term_nonneg c0 v1 v2 0 9 h0 hv1 hv2
  have t1 := bernstein_term_nonneg c1 v1 v2 1 8 h1 hv1 hv2
  have t2 := bernstein_term_nonneg c2 v1 v2 2 7 h2 hv1 hv2
  have t3 := bernstein_term_nonneg c3 v1 v2 3 6 h3 hv1 hv2
  have t4 := bernstein_term_nonneg c4 v1 v2 4 5 h4 hv1 hv2
  have t5 := bernstein_term_nonneg c5 v1 v2 5 4 h5 hv1 hv2
  have t6 := bernstein_term_nonneg c6 v1 v2 6 3 h6 hv1 hv2
  have t7 := bernstein_term_nonneg c7 v1 v2 7 2 h7 hv1 hv2
  have t8 := bernstein_term_nonneg c8 v1 v2 8 1 h8 hv1 hv2
  have t9 := bernstein_term_nonneg c9 v1 v2 9 0 h9 hv1 hv2
  omega

/- Theorem B's Bernstein vectors c^(j) on the four pieces of [-1, 1] satisfy
   c^(j)_k ≥ (7/48) σ_j binom(9, k), so subtracting (7/48) (x + y)^9 = (7/48) S^9 keeps every
   coefficient nonnegative: d^(j)_k = 48 c^(j)_k − 7 σ_j binom(9, k) ≥ 0. -/
private theorem margin_seg1 (S u : Int) :
    48 * (10000 * S ^ 9 - kernelBNum S u) - 7 * S ^ 9 =
      bern9 479945 4318785 17318916 39856692 61445166 61631886 38411316 14219652 2857425 239993
        (u + S) (-u) := by
  unfold kernelBNum bern9; grind

private theorem margin_seg2 (S u : Int) :
    2 * (48 * (10000 * S ^ 9 - kernelBNum S u) - 7 * S ^ 9) =
      bern9 479986 3622386 11699592 21108600 23335548 16348908 7261224 1976040 299970 19426
        (2 * u) (S - 2 * u) := by
  unfold kernelBNum bern9; grind

private theorem margin_seg3 (S u : Int) :
    256 * (48 * (10000 * S ^ 9 - kernelBNum S u) - 7 * S ^ 9) =
      bern9 2486528 14370048 34265088 43221504 30604416 11784000 2149920 168528 51936 13568
        (4 * u - 2 * S) (3 * S - 4 * u) := by
  unfold kernelBNum bern9; grind

private theorem margin_seg4 (S u : Int) :
    256 * (48 * (10000 * S ^ 9 - kernelBNum S u) - 7 * S ^ 9) =
      bern9 13568 192288 1291344 3510336 4227072 1966080 6912 0 140544 10496
        (4 * u - 3 * S) (4 * S - 4 * u) := by
  unfold kernelBNum bern9; grind

/-- **Λ_B has a strict margin.**  For all `-S ≤ u ≤ S`:
    `7 S⁹ ≤ 48 · kernelBNum S u ≤ 48 · 10000 S⁹ − 7 S⁹`,
    i.e. 7/480000 ≤ Λ_B(s) ≤ 1 − 7/480000 for every s ∈ ℝ. -/
theorem kernelB_strict_margin (S u : Int) (hlo : -S <= u) (hhi : u <= S) :
    7 * S ^ 9 <= 48 * kernelBNum S u ∧
      48 * kernelBNum S u <= 48 * (10000 * S ^ 9) - 7 * S ^ 9 := by
  have hupper : ∀ v, -S <= v -> v <= S ->
      7 * S ^ 9 <= 48 * (10000 * S ^ 9 - kernelBNum S v) := by
    intro v hvlo hvhi
    by_cases h1 : v <= 0
    · have hid := margin_seg1 S v
      have hnn := bern9_nonneg 479945 4318785 17318916 39856692 61445166 61631886 38411316
        14219652 2857425 239993 (v + S) (-v)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · by_cases h2 : 2 * v <= S
      · have hid := margin_seg2 S v
        have hnn := bern9_nonneg 479986 3622386 11699592 21108600 23335548 16348908 7261224
          1976040 299970 19426 (2 * v) (S - 2 * v)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · by_cases h3 : 4 * v <= 3 * S
        · have hid := margin_seg3 S v
          have hnn := bern9_nonneg 2486528 14370048 34265088 43221504 30604416 11784000 2149920
            168528 51936 13568 (4 * v - 2 * S) (3 * S - 4 * v)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
        · have hid := margin_seg4 S v
          have hnn := bern9_nonneg 13568 192288 1291344 3510336 4227072 1966080 6912 0 140544 10496
            (4 * v - 3 * S) (4 * S - 4 * v)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
  have hu1 := hupper u hlo hhi
  have hu2 := hupper (-u) (by omega) (by omega)
  have hsym := kernelB_odd_sym S u
  constructor
  · rw [hsym] at hu2; omega
  · omega

-- ============================================================================
-- SECTION 3: STRICT SLACK OF THE KERNEL INEQUALITY
-- ============================================================================

/-- Theorem B's pointwise step, `indicator_le_linear` (D = 1 after scaling):
    D · 1[r ≥ 1] ≤ λ + (D − λ) r  for 0 ≤ λ ≤ D. -/
theorem indicator_le_linear (D lam : Int) (r : Nat) (h0 : 0 <= lam) (hD : lam <= D) :
    D * indPos r <= lam + (D - lam) * (r : Int) := by
  unfold indPos
  by_cases h : 1 <= r
  · simp only [h, ite_true, Int.mul_one]
    have hm : 0 <= (D - lam) * ((r : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (D - lam) * ((r : Int) - 1) = (D - lam) * (r : Int) - (D - lam) := by grind
    omega
  · have hr0 : r = 0 := by omega
    subst hr0; simp; omega

/-- **Strict slack.**  If the scaled kernel value λ keeps a margin μ from both ends
    (μ ≤ λ ≤ D − μ), then every missed sum (r = 0) and every repeat (r ≥ 2) leaves slack:
    D · 1[r ≥ 1] + μ |r − 1| ≤ λ + (D − λ) r. -/
theorem pointwise_strict_slack (D lam mu : Int) (r : Nat)
    (hlo : mu <= lam) (hhi : lam <= D - mu) :
    D * indPos r + mu * absInt ((r : Int) - 1) <= lam + (D - lam) * (r : Int) := by
  unfold indPos absInt
  by_cases h : 1 <= r
  · have hnn : 0 <= (r : Int) - 1 := by omega
    simp only [h, ite_true, hnn, Int.mul_one]
    have hm : mu * ((r : Int) - 1) <= (D - lam) * ((r : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hnn
    have hexp : (D - lam) * ((r : Int) - 1) = (D - lam) * (r : Int) - (D - lam) := by grind
    omega
  · have hr0 : r = 0 := by omega
    subst hr0; simp; omega

/-- Summed strict slack over the targets s < M. -/
theorem summed_strict_slack (r : Nat -> Nat) (lam : Nat -> Int) (M : Nat) (D mu : Int)
    (hlo : forall s, s < M -> mu <= lam s) (hhi : forall s, s < M -> lam s <= D - mu) :
    D * sumInt (fun s => indPos (r s)) M + mu * sumInt (fun s => absInt ((r s : Int) - 1)) M <=
      sumInt (fun s => lam s + (D - lam s) * (r s : Int)) M := by
  have h := sumInt_le _ _ M (fun s hs => pointwise_strict_slack D (lam s) mu (r s) (hlo s hs) (hhi s hs))
  rw [sumInt_add, sumInt_mul_left, sumInt_mul_left] at h
  exact h

/-- **The strict kernel bound (finite n, exact).**  Let r(s) be the number of intervals of π with
    sum s (indexed s < M = T_n, so Σ r = M), S = #{s : r(s) ≥ 1}, and
    K = Σ_s [λ(s) + (D − λ(s)) r(s)] the (D-scaled) kernel functional that Theorem B bounds.
    If μ ≤ λ ≤ D − μ, then  (D − 2μ) S ≤ K − 2μ M.
    For μ = 0 this is Theorem B's step S ≤ K/D; for μ > 0 the missed sums are charged. -/
theorem strict_kernel_bound (r : Nat -> Nat) (lam : Nat -> Int) (M : Nat) (D mu : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = (M : Int))
    (hlo : forall s, s < M -> mu <= lam s) (hhi : forall s, s < M -> lam s <= D - mu) :
    (D - 2 * mu) * sumInt (fun s => indPos (r s)) M <=
      sumInt (fun s => lam s + (D - lam s) * (r s : Int)) M - 2 * mu * (M : Int) := by
  have hs := summed_strict_slack r lam M D mu hlo hhi
  rw [← exact_L1_identity r M hsum] at hs
  have hexp1 : mu * (2 * ((M : Int) - sumInt (fun s => indPos (r s)) M)) =
      2 * mu * (M : Int) - 2 * mu * sumInt (fun s => indPos (r s)) M := by grind
  have hexp2 : (D - 2 * mu) * sumInt (fun s => indPos (r s)) M =
      D * sumInt (fun s => indPos (r s)) M - 2 * mu * sumInt (fun s => indPos (r s)) M := by grind
  omega

/-- The same bound read as slack: the kernel functional exceeds D · S by at least
    2μ times the number of missed sums M − S. -/
theorem missed_sums_are_charged (r : Nat -> Nat) (lam : Nat -> Int) (M : Nat) (D mu : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = (M : Int))
    (hlo : forall s, s < M -> mu <= lam s) (hhi : forall s, s < M -> lam s <= D - mu) :
    D * sumInt (fun s => indPos (r s)) M + 2 * mu * ((M : Int) - sumInt (fun s => indPos (r s)) M) <=
      sumInt (fun s => lam s + (D - lam s) * (r s : Int)) M := by
  have h := strict_kernel_bound r lam M D mu hsum hlo hhi
  have hexp1 : 2 * mu * ((M : Int) - sumInt (fun s => indPos (r s)) M) =
      2 * mu * (M : Int) - 2 * mu * sumInt (fun s => indPos (r s)) M := by grind
  have hexp2 : (D - 2 * mu) * sumInt (fun s => indPos (r s)) M =
      D * sumInt (fun s => indPos (r s)) M - 2 * mu * sumInt (fun s => indPos (r s)) M := by grind
  omega

-- ============================================================================
-- SECTION 4: THE IMPROVEMENT IS STRICT WHENEVER THE BOUND IS BELOW 1/2
-- ============================================================================

/-- With U = p/q and m = μ/D, the improved bound (U − m)/(1 − 2m) = (pD − μq)/(q(D − 2μ))
    is strictly below U as soon as m > 0 and U < 1/2 (i.e. 2p < q).  No value of m is needed.
    (`_hD`, i.e. 1 − 2m > 0, is what lets the integer inequality be read as one between fractions.) -/
theorem strict_improvement (p q D mu : Int)
    (hq : 0 < q) (hmu : 0 < mu) (_hD : 2 * mu < D) (hhalf : 2 * p < q) :
    (p * D - mu * q) * q < p * (q * (D - 2 * mu)) := by
  have hpos : 0 < mu * q * (q - 2 * p) :=
    Int.mul_pos (Int.mul_pos hmu hq) (by omega)
  have hexp : p * (q * (D - 2 * mu)) - (p * D - mu * q) * q = mu * q * (q - 2 * p) := by grind
  omega

/-- Theorem B: U = 4379188/10⁷ < 1/2, and Λ_B has margin m = 7/480000 > 0 (Section 2). -/
theorem theoremB_strict :
    ((4379188 : Int) * 480000 - 7 * 10000000) * 10000000 < 4379188 * (10000000 * (480000 - 2 * 7)) :=
  strict_improvement 4379188 10000000 480000 7 (by decide) (by decide) (by decide) (by decide)

/-- The bound this margin gives:  (U − m)/(1 − 2m) = 26274253/59998250 < 4379170/10⁷.
    The proof of strictness does not need this number. -/
theorem theoremB_strict_value :
    (4379188 * 480000 - 7 * 10000000 : Int) * 59998250 = 26274253 * (10000000 * (480000 - 2 * 7)) ∧
      (26274253 : Int) * 10000000 < 4379170 * 59998250 := by
  decide

-- ============================================================================
-- SECTION 5: EVERY KERNEL BOUND (THE KERNEL MAY TOUCH 0 AND 1)
-- ============================================================================
/- Missed sums are distinct targets, so they cannot all sit where Λ is small.  Charge each
   miss by a staircase under Λ: thresholds 0 ≤ θ_0 ≤ θ_1 ≤ … ≤ θ_{J−1} with weights
   w_0 = θ_0, w_j = θ_j − θ_{j−1}, so that Σ_j w_j 1[θ_j ≤ λ] ≤ λ.  Summing over targets,
       D·S + Σ_j w_j ((M − S) − N_j) + μ (M − S) ≤ K,
   where N_j = #{s : λ_s < θ_j} and μ ≤ D − λ_s (μ = 0 allowed).  In the limit N_j/n² is at most
   the measure ν_j of {Λ < θ_j}, which is small for small θ_j because a non-constant
   trigonometric kernel vanishes only at finitely many points. -/

theorem sumInt_zero (M : Nat) : sumInt (fun _ => (0 : Int)) M = 0 := by
  rw [sumInt_const]; simp

theorem sumInt_comm (f : Nat -> Nat -> Int) (M J : Nat) :
    sumInt (fun s => sumInt (fun j => f s j) J) M =
      sumInt (fun j => sumInt (fun s => f s j) M) J := by
  induction M with
  | zero => simp only [sumInt]; rw [sumInt_zero]
  | succ k ih =>
    simp only [sumInt]
    rw [ih, ← sumInt_add]

/-- Staircase weights: w 0 = θ 0, w (j+1) = θ (j+1) − θ j. -/
def stairW (θ : Nat -> Int) : Nat -> Int
  | 0 => θ 0
  | k + 1 => θ (k + 1) - θ k

def geInd (t x : Int) : Int := if t <= x then 1 else 0

def ltInd (x t : Int) : Int := if x < t then 1 else 0

theorem stairW_nonneg (θ : Nat -> Int) (J : Nat) (h0 : 0 <= θ 0)
    (hsort : ∀ j, j + 1 < J -> θ j <= θ (j + 1)) : ∀ j, j < J -> 0 <= stairW θ j := by
  intro j hj
  cases j with
  | zero => simp [stairW]; exact h0
  | succ k => simp only [stairW]; have := hsort k hj; omega

/-- **The staircase lies under the identity:** Σ_{j<J} w_j 1[θ_j ≤ x] ≤ x for x ≥ 0, with equality
    θ_{J−1} when θ_{J−1} ≤ x. -/
theorem stair_le (θ : Nat -> Int) (x : Int) (hx : 0 <= x) : ∀ J : Nat,
    (∀ j, j + 1 < J -> θ j <= θ (j + 1)) ->
    sumInt (fun j => stairW θ j * geInd (θ j) x) J <= x ∧
      (∀ k, J = k + 1 -> θ k <= x -> sumInt (fun j => stairW θ j * geInd (θ j) x) J = θ k) := by
  intro J
  induction J with
  | zero =>
    intro _
    refine ⟨by simp [sumInt]; exact hx, ?_⟩
    intro k hk; omega
  | succ k ih =>
    intro hsort
    have ih' := ih (fun j hj => hsort j (by omega))
    cases k with
    | zero =>
      simp only [sumInt, stairW, geInd]
      by_cases h : θ 0 <= x
      · simp only [h, ite_true]
        refine ⟨by omega, ?_⟩
        intro k hk _
        have : k = 0 := by omega
        subst this; omega
      · simp only [h, ite_false]
        refine ⟨by omega, ?_⟩
        intro k hk hk2
        have : k = 0 := by omega
        subst this; omega
    | succ k' =>
      have hstep : sumInt (fun j => stairW θ j * geInd (θ j) x) (k' + 1 + 1) =
          sumInt (fun j => stairW θ j * geInd (θ j) x) (k' + 1) +
            (θ (k' + 1) - θ k') * geInd (θ (k' + 1)) x := by
        simp only [sumInt, stairW]
      rw [hstep]
      unfold geInd
      by_cases h : θ (k' + 1) <= x
      · have hprev : θ k' <= x := by have := hsort k' (by omega); omega
        have heq := ih'.2 k' rfl hprev
        unfold geInd at heq
        simp only [h, ite_true, Int.mul_one]
        rw [heq]
        refine ⟨by omega, ?_⟩
        intro k hk _
        have : k = k' + 1 := by omega
        subst this; omega
      · simp only [h, ite_false, Int.mul_zero, Int.add_zero]
        have hle := ih'.1
        unfold geInd at hle
        refine ⟨hle, ?_⟩
        intro k hk hk2
        have : k = k' + 1 := by omega
        subst this; exact absurd hk2 h

/-- **Pointwise charge for any kernel.**  With 0 ≤ λ ≤ D − μ and a staircase of thresholds:
    D·1[r ≥ 1] + Σ_j w_j (1[r = 0] − 1[λ < θ_j]) + μ (|r − 1| − 1[r = 0]) ≤ λ + (D − λ) r. -/
theorem pointwise_stair_slack (D lam mu : Int) (r : Nat) (θ : Nat -> Int) (J : Nat)
    (h0 : 0 <= θ 0) (hsort : ∀ j, j + 1 < J -> θ j <= θ (j + 1))
    (hlam0 : 0 <= lam) (hhi : lam <= D - mu) :
    D * indPos r + sumInt (fun j => stairW θ j * ((1 - indPos r) - ltInd lam (θ j))) J
      + mu * (absInt ((r : Int) - 1) - (1 - indPos r)) <= lam + (D - lam) * (r : Int) := by
  by_cases h : 1 <= r
  · -- r ≥ 1: no miss; the staircase term is ≤ 0, and repeats are charged μ each
    have hind : indPos r = 1 := by simp [indPos, h]
    have hnn : 0 <= (r : Int) - 1 := by omega
    have habs : absInt ((r : Int) - 1) = (r : Int) - 1 := by unfold absInt; split <;> omega
    rw [hind, habs]
    have hneg : sumInt (fun j => stairW θ j * ((1 - 1) - ltInd lam (θ j))) J <= 0 := by
      have := sumInt_le (fun j => stairW θ j * ((1 - 1) - ltInd lam (θ j))) (fun _ => 0) J
        (fun j hj => by
          have hw := stairW_nonneg θ J h0 hsort j hj
          have hl : 0 <= ltInd lam (θ j) := by unfold ltInd; split <;> omega
          have : stairW θ j * ((1 - 1) - ltInd lam (θ j)) = -(stairW θ j * ltInd lam (θ j)) := by grind
          rw [this]
          have := Int.mul_nonneg hw hl
          omega)
      rw [sumInt_zero] at this; exact this
    have hm : mu * ((r : Int) - 1) <= (D - lam) * ((r : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hnn
    have hexp : (D - lam) * ((r : Int) - 1) = (D - lam) * (r : Int) - (D - lam) := by grind
    have hz : mu * ((r : Int) - 1 - (1 - 1)) = mu * ((r : Int) - 1) := by simp
    rw [hz]
    omega
  · -- r = 0: a miss; the staircase gives at most λ
    have hr0 : r = 0 := by omega
    subst hr0
    have hind : indPos 0 = 0 := by simp [indPos]
    have habs : absInt (((0 : Nat) : Int) - 1) = 1 := by simp [absInt]
    rw [hind, habs]
    have hcongr : sumInt (fun j => stairW θ j * ((1 - 0) - ltInd lam (θ j))) J =
        sumInt (fun j => stairW θ j * geInd (θ j) lam) J := by
      apply sumInt_congr
      intro j _
      unfold ltInd geInd
      by_cases hl : lam < θ j
      · have : ¬ θ j <= lam := by omega
        simp [hl, this]
      · have : θ j <= lam := by omega
        simp [hl, this]
    rw [hcongr]
    have hst := (stair_le θ lam hlam0 J hsort).1
    simp
    omega

/-- **The staircase kernel bound (finite n, exact, any kernel).**  With S = #{s : r(s) ≥ 1},
    N_j = #{s : λ_s < θ_j} and K the kernel functional:
      D·S + Σ_j w_j ((M − S) − N_j) + μ (M − S) ≤ K. -/
theorem stair_kernel_bound (r : Nat -> Nat) (lam : Nat -> Int) (M : Nat) (D mu : Int)
    (θ : Nat -> Int) (J : Nat)
    (hsum : sumInt (fun s => (r s : Int)) M = (M : Int))
    (h0 : 0 <= θ 0) (hsort : ∀ j, j + 1 < J -> θ j <= θ (j + 1))
    (hlam0 : ∀ s, s < M -> 0 <= lam s) (hhi : ∀ s, s < M -> lam s <= D - mu) :
    D * sumInt (fun s => indPos (r s)) M
      + sumInt (fun j => stairW θ j *
          (((M : Int) - sumInt (fun s => indPos (r s)) M) - sumInt (fun s => ltInd (lam s) (θ j)) M)) J
      + mu * ((M : Int) - sumInt (fun s => indPos (r s)) M)
      <= sumInt (fun s => lam s + (D - lam s) * (r s : Int)) M := by
  have hpw := sumInt_le _ _ M (fun s hs =>
    pointwise_stair_slack D (lam s) mu (r s) θ J h0 hsort (hlam0 s hs) (hhi s hs))
  rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left] at hpw
  -- exchange the double sum and evaluate the inner sums
  rw [sumInt_comm (fun s j => stairW θ j * ((1 - indPos (r s)) - ltInd (lam s) (θ j))) M J] at hpw
  have hinner : sumInt (fun j => sumInt (fun s => stairW θ j * ((1 - indPos (r s)) - ltInd (lam s) (θ j))) M) J =
      sumInt (fun j => stairW θ j *
          (((M : Int) - sumInt (fun s => indPos (r s)) M) - sumInt (fun s => ltInd (lam s) (θ j)) M)) J := by
    apply sumInt_congr
    intro j _
    rw [sumInt_mul_left, sumInt_sub, sumInt_sub, sumInt_const]
    simp
  rw [hinner] at hpw
  have hL1 := exact_L1_identity r M hsum
  have hrep : sumInt (fun s => absInt ((r s : Int) - 1) - (1 - indPos (r s))) M =
      (M : Int) - sumInt (fun s => indPos (r s)) M := by
    rw [sumInt_sub, sumInt_sub, sumInt_const, ← hL1]; omega
  rw [hrep] at hpw
  exact hpw

end Erdos34Strict

#print axioms Erdos34Strict.kernelB_strict_margin
#print axioms Erdos34Strict.strict_kernel_bound
#print axioms Erdos34Strict.strict_improvement
#print axioms Erdos34Strict.theoremB_strict
#print axioms Erdos34Strict.theoremB_strict_value
#print axioms Erdos34Strict.stair_le
#print axioms Erdos34Strict.pointwise_stair_slack
#print axioms Erdos34Strict.stair_kernel_bound

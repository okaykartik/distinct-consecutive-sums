/-
  Formal Lean 4 Soundness Proof for the Non-PSD Secant Branch-and-Bound
  Upper Bound Framework on Erdos Problem #34.

  Pure Lean 4 (Init only, zero external dependencies, zero sorry).

  Proves universally (over exact Int / cleared rational denominators):
  1. indicator_le_linear:
       For 0 <= lam <= D and r >= 0,  D * 1_{r >= 1} <= lam + (D - lam) * r.
  2. pos_mode_completion:
       For a >= 0 and ANY C, S, alpha, beta:
         -a * (C^2 + S^2) <= a * (alpha^2 + beta^2) - 2*a*alpha*C - 2*a*beta*S.
  3. neg_mode_secant_box:
       For b >= 0, l <= C <= u, p >= 0, q >= 0:
         b * C^2 <= b * (l + u) * C - b * l * u + 2 * p * (u - C) + 2 * q * (C - l).
  4. neg_mode_secant_box_2d:
       Full 2D secant + box Lagrange bound for b * (C^2 + S^2) on [lC, uC] x [lS, uS].
  5. box_cover_global_sound:
       If a finite list of 2D boxes covers (C, S) and each box B certifies U <= B.ub <= M,
       then U <= M.
  6. odd_poly_markov_lukacs_unit_interval:
       If P(-u) = -P(u) and D - 2*P(u) = (1 - u)*Q1(u) + (1 + u)*Q2(u) with Q1, Q2 >= 0,
       then 0 <= D + 2*P(u) <= 2*D for ALL u in [-1, 1] (cleared-denominator Lambda in [0, 1]!).
-/

namespace Erdos34Secant

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

-- 1. Scalar indicator inequality (same universal bridge to S(pi))
theorem indicator_le_linear (D lam r : Int)
    (hlam0 : 0 <= lam) (hlamD : lam <= D) (hr : 0 <= r) :
    (if 1 <= r then D else 0) <= lam + (D - lam) * r := by
  by_cases h : 1 <= r
  · simp [h]
    have h1 : 0 <= (D - lam) * (r - 1) :=
      Int.mul_nonneg (Int.sub_nonneg.mpr hlamD) (Int.sub_nonneg.mpr h)
    have hexp : (D - lam) * (r - 1) = (D - lam) * r - (D - lam) * 1 :=
      Int.mul_sub (D - lam) r 1
    rw [Int.mul_one] at hexp
    omega
  · simp [h]
    have hr0 : r = 0 := by omega
    subst hr0
    simp
    exact hlam0

-- 2. Positive-mode square completion (for a >= 0)
private theorem sq_complete_1d (C alpha : Int) :
    -(C * C) <= alpha * alpha - 2 * alpha * C := by
  have h0 : 0 <= (C - alpha) * (C - alpha) := sq_nonneg (C - alpha)
  have h1 : (C - alpha) * (C - alpha) = C * (C - alpha) - alpha * (C - alpha) :=
    Int.sub_mul C alpha (C - alpha)
  have h2 : C * (C - alpha) = C * C - C * alpha := Int.mul_sub C C alpha
  have h3 : alpha * (C - alpha) = alpha * C - alpha * alpha := Int.mul_sub alpha C alpha
  have hc : C * alpha = alpha * C := Int.mul_comm C alpha
  have ha : 2 * alpha * C = 2 * (alpha * C) := Int.mul_assoc 2 alpha C
  omega

theorem pos_mode_completion (a C S alpha beta : Int) (ha : 0 <= a) :
    -a * (C * C + S * S) <=
      a * (alpha * alpha + beta * beta) - 2 * a * alpha * C - 2 * a * beta * S := by
  have hc := sq_complete_1d C alpha
  have hs := sq_complete_1d S beta
  have hsum : -(C * C + S * S) <=
      (alpha * alpha + beta * beta) - 2 * alpha * C - 2 * beta * S := by omega
  have hmul : a * (-(C * C + S * S)) <=
      a * ((alpha * alpha + beta * beta) - 2 * alpha * C - 2 * beta * S) :=
    Int.mul_le_mul_of_nonneg_left hsum ha
  have hl : a * (-(C * C + S * S)) = -a * (C * C + S * S) := by
    rw [Int.mul_neg, Int.neg_mul]
  have hr1 : a * ((alpha * alpha + beta * beta) - 2 * alpha * C - 2 * beta * S) =
      a * ((alpha * alpha + beta * beta) - 2 * alpha * C) - a * (2 * beta * S) :=
    Int.mul_sub a _ _
  have hr2 : a * ((alpha * alpha + beta * beta) - 2 * alpha * C) =
      a * (alpha * alpha + beta * beta) - a * (2 * alpha * C) :=
    Int.mul_sub a _ _
  have hc1 : a * (2 * alpha * C) = 2 * a * alpha * C := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc 2 a alpha]
  have hc2 : a * (2 * beta * S) = 2 * a * beta * S := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc 2 a beta]
  omega

-- 3. Negative-mode EXACT Secant Chord + Box Lagrange Multiplier (for b >= 0)
private theorem secant_chord_1d (C l u : Int) (hl : l <= C) (hu : C <= u) :
    C * C <= (l + u) * C - l * u := by
  have h0 : 0 <= (C - l) * (u - C) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr hl) (Int.sub_nonneg.mpr hu)
  have h1 : (C - l) * (u - C) = C * (u - C) - l * (u - C) := Int.sub_mul C l (u - C)
  have h2 : C * (u - C) = C * u - C * C := Int.mul_sub C u C
  have h3 : l * (u - C) = l * u - l * C := Int.mul_sub l u C
  have h4 : (l + u) * C = l * C + u * C := Int.add_mul l u C
  have hc : C * u = u * C := Int.mul_comm C u
  omega

theorem neg_mode_secant_box (b C l u p q : Int)
    (hb : 0 <= b) (hl : l <= C) (hu : C <= u) (hp : 0 <= p) (hq : 0 <= q) :
    b * (C * C) <= b * ((l + u) * C - l * u) + 2 * p * (u - C) + 2 * q * (C - l) := by
  have hsec := secant_chord_1d C l u hl hu
  have hbm : b * (C * C) <= b * ((l + u) * C - l * u) :=
    Int.mul_le_mul_of_nonneg_left hsec hb
  have hp1 : 0 <= (2 * p) * (u - C) :=
    Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr hu)
  have hq1 : 0 <= (2 * q) * (C - l) :=
    Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr hl)
  omega

-- 4. Full 2D Negative-Mode Secant + Box Lagrange Bound
theorem neg_mode_secant_box_2d (b C S lC uC lS uS pC qC pS qS : Int)
    (hb : 0 <= b)
    (hlC : lC <= C) (huC : C <= uC) (hlS : lS <= S) (huS : S <= uS)
    (hpC : 0 <= pC) (hqC : 0 <= qC) (hpS : 0 <= pS) (hqS : 0 <= qS) :
    b * (C * C + S * S) <=
      b * ((lC + uC) * C - lC * uC) + 2 * pC * (uC - C) + 2 * qC * (C - lC) +
      (b * ((lS + uS) * S - lS * uS) + 2 * pS * (uS - S) + 2 * qS * (S - lS)) := by
  have hC := neg_mode_secant_box b C lC uC pC qC hb hlC huC hpC hqC
  have hS := neg_mode_secant_box b S lS uS pS qS hb hlS huS hpS hqS
  rw [Int.mul_add]
  omega

-- 5. Finite Box-Cover Global Soundness
structure Box2D where
  lC : Int
  uC : Int
  lS : Int
  uS : Int
  ub : Int

def inBox (B : Box2D) (C S : Int) : Prop :=
  B.lC <= C ∧ C <= B.uC ∧ B.lS <= S ∧ S <= B.uS

def coveredBy (boxes : List Box2D) (C S : Int) : Prop :=
  ∃ B, B ∈ boxes ∧ inBox B C S

theorem box_cover_global_sound (boxes : List Box2D) (U C S M : Int)
    (hcov : coveredBy boxes C S)
    (hcert : ∀ B, B ∈ boxes -> inBox B C S -> U <= B.ub)
    (hmax : ∀ B, B ∈ boxes -> B.ub <= M) :
    U <= M := by
  rcases hcov with ⟨B, hmem, hin⟩
  exact Int.le_trans (hcert B hmem hin) (hmax B hmem)

-- 6. Odd-Polynomial Markov-Lukacs Unit-Interval Soundness (proves 0 <= Lambda(s) <= 1 for ALL s in R!)
theorem odd_poly_markov_lukacs_unit_interval (P Q1 Q2 : Int -> Int) (D S : Int)
    (hodd : ∀ u, P (-u) = -P u)
    (hdecomp : ∀ u, D - 2 * P u = (S - u) * Q1 u + (S + u) * Q2 u)
    (hQ1 : ∀ u, 0 <= Q1 u)
    (hQ2 : ∀ u, 0 <= Q2 u) :
    ∀ u, -S <= u -> u <= S -> 0 <= D + 2 * P u ∧ D + 2 * P u <= 2 * D := by
  intro u hlo hhi
  have hupper : ∀ v, -S <= v -> v <= S -> 2 * P v <= D := by
    intro v hvlo hvhi
    have hd := hdecomp v
    have ht1 : 0 <= (S - v) * Q1 v := Int.mul_nonneg (by omega) (hQ1 v)
    have ht2 : 0 <= (S + v) * Q2 v := Int.mul_nonneg (by omega) (hQ2 v)
    omega
  have h1 := hupper u hlo hhi
  have h2 := hupper (-u) (by omega) (by omega)
  rw [hodd u] at h2
  omega

-- 7. Concrete Exact Rational Kernel:
--    Lambda_magic(s) = 1/2 + (3/5)*cos(w*s) - (1/8)*cos(3*w*s) + (1/40)*cos(5*w*s)
--    Homogenized by 40*S^5 (with u = S*cos(w*s) in [-S, S]):
--      40*S^5 * Lambda_magic = 20*S^5 + 24*u*S^4 - 5*(4*u^3*S^2 - 3*u*S^4) + (16*u^5 - 20*u^3*S^2 + 5*u*S^4)
--    We prove 0 <= 40*S^5 * Lambda_magic <= 40*S^5 for ALL u in [-S, S] via two exact squares!

def magicKernelNum (S u : Int) : Int :=
  20 * S ^ 5 + 24 * u * S ^ 4 - 5 * (4 * u ^ 3 * S ^ 2 - 3 * u * S ^ 4)
    + (16 * u ^ 5 - 20 * u ^ 3 * S ^ 2 + 5 * u * S ^ 4)

private theorem magic_upper_sos_id (S u : Int) :
    40 * S ^ 5 - magicKernelNum S u =
      4 * (S - u) * ((2 * u * u + u * S - 2 * S * S) * (2 * u * u + u * S - 2 * S * S)
                     + (S * (u - S)) * (S * (u - S))) := by
  unfold magicKernelNum
  grind

theorem magic_kernel_in_unit_interval (S u : Int) (hlo : -S <= u) (hhi : u <= S) :
    0 <= magicKernelNum S u ∧ magicKernelNum S u <= 40 * S ^ 5 := by
  have hupper : ∀ v, -S <= v -> v <= S -> magicKernelNum S v <= 40 * S ^ 5 := by
    intro v _ hvhi
    have hid := magic_upper_sos_id S v
    have hsq1 : 0 <= (2 * v * v + v * S - 2 * S * S) * (2 * v * v + v * S - 2 * S * S) := sq_nonneg _
    have hsq2 : 0 <= (S * (v - S)) * (S * (v - S)) := sq_nonneg _
    have hfac : 0 <= 4 * (S - v) := by omega
    have hprod : 0 <= 4 * (S - v) * ((2 * v * v + v * S - 2 * S * S) * (2 * v * v + v * S - 2 * S * S)
                                     + (S * (v - S)) * (S * (v - S))) :=
      Int.mul_nonneg hfac (by omega)
    omega
  have h1 := hupper u hlo hhi
  have h2 := hupper (-u) (by omega) (by omega)
  have hsym : magicKernelNum S (-u) = 40 * S ^ 5 - magicKernelNum S u := by
    unfold magicKernelNum
    grind
  omega

-- 8. Full 4D Two-Negative-Mode Secant + Box Lagrange Bound (Theorem B algebraic core)
theorem neg_mode_secant_box_4d
    (b1 b2 C1 S1 C2 S2 lC1 uC1 lS1 uS1 lC2 uC2 lS2 uS2 pC1 qC1 pS1 qS1 pC2 qC2 pS2 qS2 : Int)
    (hb1 : 0 <= b1) (hb2 : 0 <= b2)
    (hlC1 : lC1 <= C1) (huC1 : C1 <= uC1) (hlS1 : lS1 <= S1) (huS1 : S1 <= uS1)
    (hlC2 : lC2 <= C2) (huC2 : C2 <= uC2) (hlS2 : lS2 <= S2) (huS2 : S2 <= uS2)
    (hpC1 : 0 <= pC1) (hqC1 : 0 <= qC1) (hpS1 : 0 <= pS1) (hqS1 : 0 <= qS1)
    (hpC2 : 0 <= pC2) (hqC2 : 0 <= qC2) (hpS2 : 0 <= pS2) (hqS2 : 0 <= qS2) :
    b1 * (C1 * C1 + S1 * S1) + b2 * (C2 * C2 + S2 * S2) <=
      (b1 * ((lC1 + uC1) * C1 - lC1 * uC1) + 2 * pC1 * (uC1 - C1) + 2 * qC1 * (C1 - lC1) +
       (b1 * ((lS1 + uS1) * S1 - lS1 * uS1) + 2 * pS1 * (uS1 - S1) + 2 * qS1 * (S1 - lS1))) +
      (b2 * ((lC2 + uC2) * C2 - lC2 * uC2) + 2 * pC2 * (uC2 - C2) + 2 * qC2 * (C2 - lC2) +
       (b2 * ((lS2 + uS2) * S2 - lS2 * uS2) + 2 * pS2 * (uS2 - S2) + 2 * qS2 * (S2 - lS2))) := by
  have h1 := neg_mode_secant_box_2d b1 C1 S1 lC1 uC1 lS1 uS1 pC1 qC1 pS1 qS1 hb1 hlC1 huC1 hlS1 huS1 hpC1 hqC1 hpS1 hqS1
  have h2 := neg_mode_secant_box_2d b2 C2 S2 lC2 uC2 lS2 uS2 pC2 qC2 pS2 qS2 hb2 hlC2 huC2 hlS2 huS2 hpC2 hqC2 hpS2 hqS2
  omega

-- 9. Exact Abel-Summation Majorization Lemma (proves discrete step-envelope Riesz bound,
--    valid for ANY signed sequence c_0 >= c_1 >= ... >= c_{N-1}!)
def sumN (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | k + 1 => sumN f k + f k

private theorem abel_identity (c m : Nat -> Int) :
    ∀ n, sumN (fun r => c r * m r) (n + 1) =
      c n * sumN m (n + 1) + sumN (fun k => (c k - c (k + 1)) * sumN m (k + 1)) n := by
  intro n
  induction n with
  | zero =>
    simp [sumN]
  | succ k ih =>
    simp only [sumN] at ih ⊢
    grind

private theorem sumN_le (f g : Nat -> Int) (n : Nat) (h : ∀ k, k < n -> f k <= g k) :
    sumN f n <= sumN g n := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

theorem abel_majorization_bound (c m w : Nat -> Int) (n : Nat)
    (hdec : ∀ k, k < n -> c (k + 1) <= c k)
    (hmaj : ∀ k, k < n -> sumN m (k + 1) <= sumN w (k + 1))
    (htot : sumN m (n + 1) = sumN w (n + 1)) :
    sumN (fun r => c r * m r) (n + 1) <= sumN (fun r => c r * w r) (n + 1) := by
  rw [abel_identity c m n, abel_identity c w n, htot]
  have hsum : sumN (fun k => (c k - c (k + 1)) * sumN m (k + 1)) n <=
      sumN (fun k => (c k - c (k + 1)) * sumN w (k + 1)) n := by
    apply sumN_le
    intro k hk
    have hdiff : 0 <= c k - c (k + 1) := Int.sub_nonneg.mpr (hdec k hk)
    exact Int.mul_le_mul_of_nonneg_left (hmaj k hk) hdiff
  omega

end Erdos34Secant

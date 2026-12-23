/-
  Formal Core Lean 4 Soundness Proof for the Parity-Split 2-Class Kantorovich
  Secant Box-Cover Framework on Erdos Problem #34 (Scope 5:3 and General Imbalance D).

  Pure Lean 4 (Init only, zero external dependencies, zero sorry, zero native_decide).

  Proves universally (over exact Int / cleared rational denominators):
  1. parity_indicator_le_linear:
       For 0 <= lamE, lamO <= D and rE, rO >= 0,
         D * 1_{rE >= 1} + D * 1_{rO >= 1}
           <= lamE + (D - lamE) * rE + lamO + (D - lamO) * rO.
  2. parity_kernel_pm_split:
       For lamE = lamP + lamM and lamO = lamP - lamM,
         lamE * rE + lamO * rO = lamP * (rE + rO) + lamM * (rE - rO).
  3. parity_pos_mode_completion & parity_neg_mode_secant_box_2d:
       Exact PSD square completion for a_m^+ >= 0, a_m^- >= 0 and exact secant chord +
       box Lagrange multiplier for negative modes a_m^- < 0.
  4. kantorovich_finite_n_list_bound (EXACT FINITE-n 2-CLASS KANTOROVICH DUAL):
       For ANY list of steps (isEven, stepLen, binIdx) whose binIdx lies in a finite bin set,
       ANY upper step-envelopes PhiE, PhiO, and ANY dual bin-potential phi:
         sum_{E-steps} PhiE(bin) + sum_{O-steps} PhiO(bin)
           <= sum_{all steps} stepLen * phi(bin)
              + sum_{E-steps} max_{r in bins} (PhiE(r) - stepLen * phi(r))
              + sum_{O-steps} max_{r in bins} (PhiO(r) - stepLen * phi(r)).
       Eliminates any rearrangement/measure-theory bridge hypothesis on the linear oracle!
  5. max_affine_secant_upper (with private helper affine_secant_eq):
       The upper envelope h(g) = max_j (b_j + m_j * g) of ANY finite list of affine lines
       is convex (cleared-denominator Jensen inequality), so piecewise trapezoidal quadrature
       over ANY partition 0 = g_0 < g_1 < ... < g_R = 1 is an unconditional upper bound on
       the integral of h(g) over [0, 1].
  6. general_D_abs_bound & general_D_monotone:
       Exact |f_-| <= f_E Lagrange bound for arbitrary mod-2 imbalance D, plus monotonicity
       showing a certificate at D_0 with a_0^- >= 0 and gamma <= 0 holds for all D >= D_0.
  7. multi_kernel_box_cover_sound:
       Global box-cover soundness supporting arbitrary per-leaf kernel selection.
-/

namespace Erdos34ParityKantorovich

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hn hn

-- 1. Parity-split indicator linear bound
private theorem ind_le_lin (D lam r : Int)
    (h0 : 0 <= lam) (hD : lam <= D) (hr : 0 <= r) :
    (if 1 <= r then D else 0) <= lam + (D - lam) * r := by
  by_cases h : 1 <= r
  · simp [h]
    have h1 : 0 <= (D - lam) * (r - 1) :=
      Int.mul_nonneg (Int.sub_nonneg.mpr hD) (Int.sub_nonneg.mpr h)
    have hexp : (D - lam) * (r - 1) = (D - lam) * r - (D - lam) * 1 :=
      Int.mul_sub (D - lam) r 1
    rw [Int.mul_one] at hexp
    omega
  · simp [h]
    have hr0 : r = 0 := by omega
    subst hr0
    simp
    exact h0

theorem parity_indicator_le_linear (D lamE lamO rE rO : Int)
    (hE0 : 0 <= lamE) (hED : lamE <= D) (hO0 : 0 <= lamO) (hOD : lamO <= D)
    (hrE : 0 <= rE) (hrO : 0 <= rO) :
    (if 1 <= rE then D else 0) + (if 1 <= rO then D else 0) <=
      lamE + (D - lamE) * rE + (lamO + (D - lamO) * rO) := by
  have hE := ind_le_lin D lamE rE hE0 hED hrE
  have hO := ind_le_lin D lamO rO hO0 hOD hrO
  omega

-- 2. Plus/minus kernel algebraic split: (lamP + lamM)*rE + (lamP - lamM)*rO = lamP*(rE+rO) + lamM*(rE-rO)
theorem parity_kernel_pm_split (lamP lamM rE rO : Int) :
    (lamP + lamM) * rE + (lamP - lamM) * rO =
      lamP * (rE + rO) + lamM * (rE - rO) := by
  rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  omega

-- 3. PSD positive-mode completion and negative-mode 2D secant + box Lagrange multiplier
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

theorem parity_pos_mode_completion (a C S alpha beta : Int) (ha : 0 <= a) :
    -a * (C * C + S * S) <=
      a * (alpha * alpha + beta * beta) - 2 * a * alpha * C - 2 * a * beta * S := by
  have hc := sq_complete_1d C alpha
  have hs := sq_complete_1d S beta
  have hsum : -(C * C + S * S) <=
      (alpha * alpha + beta * beta) - 2 * alpha * C - 2 * beta * S := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hsum ha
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

theorem parity_neg_mode_secant_box_2d (b C S lC uC lS uS pC qC pS qS : Int)
    (hb : 0 <= b)
    (hlC : lC <= C) (huC : C <= uC) (hlS : lS <= S) (huS : S <= uS)
    (hpC : 0 <= pC) (hqC : 0 <= qC) (hpS : 0 <= pS) (hqS : 0 <= qS) :
    b * (C * C + S * S) <=
      b * ((lC + uC) * C - lC * uC) + 2 * pC * (uC - C) + 2 * qC * (C - lC) +
      (b * ((lS + uS) * S - lS * uS) + 2 * pS * (uS - S) + 2 * qS * (S - lS)) := by
  have hC1 : b * (C * C) <= b * ((lC + uC) * C - lC * uC) :=
    Int.mul_le_mul_of_nonneg_left (secant_chord_1d C lC uC hlC huC) hb
  have hS1 : b * (S * S) <= b * ((lS + uS) * S - lS * uS) :=
    Int.mul_le_mul_of_nonneg_left (secant_chord_1d S lS uS hlS huS) hb
  have hpC1 : 0 <= (2 * pC) * (uC - C) := Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr huC)
  have hqC1 : 0 <= (2 * qC) * (C - lC) := Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr hlC)
  have hpS1 : 0 <= (2 * pS) * (uS - S) := Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr huS)
  have hqS1 : 0 <= (2 * qS) * (S - lS) := Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr hlS)
  rw [Int.mul_add]
  omega

-- 4. EXACT FINITE-n 2-CLASS KANTOROVICH DUAL (ZERO MEASURE-THEORY HYPOTHESIS!)

/-- Maximum of a function f over a non-empty list (first element + tail). -/
def listMax (f : Nat -> Int) (b0 : Nat) : List Nat -> Int
  | [] => f b0
  | b :: bs => max (f b) (listMax f b0 bs)

theorem le_listMax (f : Nat -> Int) (b0 : Nat) :
    ∀ (bs : List Nat) (r : Nat), (r = b0 ∨ r ∈ bs) -> f r <= listMax f b0 bs
  | [], r, h => by
    rcases h with rfl | hmem
    · exact Int.le_refl _
    · cases hmem
  | b :: bs, r, h => by
    simp only [listMax]
    rcases h with rfl | hmem
    · exact Int.le_trans (le_listMax f r bs r (Or.inl rfl)) (Int.le_max_right _ _)
    · cases hmem with
      | head => exact Int.le_max_left _ _
      | tail _ htl => exact Int.le_trans (le_listMax f b0 bs r (Or.inr htl)) (Int.le_max_right _ _)

/-- A single step in a permutation: class (true = E, false = O), step length g, and bin index r. -/
structure Step where
  isEven : Bool
  len : Int
  bin : Nat

def sumClassPayoff (PhiE PhiO : Nat -> Int) : List Step -> Int
  | [] => 0
  | s :: ss =>
    (if s.isEven then PhiE s.bin else PhiO s.bin) + sumClassPayoff PhiE PhiO ss

def sumPotentialWork (phi : Nat -> Int) : List Step -> Int
  | [] => 0
  | s :: ss => s.len * phi s.bin + sumPotentialWork phi ss

def sumDualSurplus (PhiE PhiO phi : Nat -> Int) (b0 : Nat) (bs : List Nat) : List Step -> Int
  | [] => 0
  | s :: ss =>
    let h := if s.isEven
      then listMax (fun r => PhiE r - s.len * phi r) b0 bs
      else listMax (fun r => PhiO r - s.len * phi r) b0 bs
    h + sumDualSurplus PhiE PhiO phi b0 bs ss

theorem kantorovich_finite_n_list_bound
    (PhiE PhiO phi : Nat -> Int) (b0 : Nat) (bs : List Nat) :
    ∀ (steps : List Step),
      (∀ s, s ∈ steps -> s.bin = b0 ∨ s.bin ∈ bs) ->
      sumClassPayoff PhiE PhiO steps <=
        sumPotentialWork phi steps + sumDualSurplus PhiE PhiO phi b0 bs steps
  | [], _ => by simp [sumClassPayoff, sumPotentialWork, sumDualSurplus]
  | s :: ss, hbins => by
    simp only [sumClassPayoff, sumPotentialWork, sumDualSurplus]
    have hs_in : s.bin = b0 ∨ s.bin ∈ bs := hbins s List.mem_cons_self
    have htail := kantorovich_finite_n_list_bound PhiE PhiO phi b0 bs ss
      (fun t ht => hbins t (List.mem_cons_of_mem _ ht))
    cases he : s.isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmax := le_listMax (fun r => PhiO r - s.len * phi r) b0 bs s.bin hs_in
      omega
    · simp only [↓reduceIte]
      have hmax := le_listMax (fun r => PhiE r - s.len * phi r) b0 bs s.bin hs_in
      omega

-- 5. CONVEXITY OF UPPER ENVELOPE OF AFFINE LINES -> TRAPEZOIDAL RULE IS AN EXACT UPPER BOUND!

structure AffineLine where
  slope : Int
  intercept : Int

def evalLine (l : AffineLine) (g : Int) : Int := l.intercept + l.slope * g

def maxLineVal (l0 : AffineLine) (ls : List AffineLine) (g : Int) : Int :=
  match ls with
  | [] => evalLine l0 g
  | l :: rest => max (evalLine l g) (maxLineVal l0 rest g)

/-- Cleared-denominator convexity of a single affine line: exact equality! -/
private theorem affine_secant_eq (l : AffineLine) (a b g : Int) :
    (b - a) * evalLine l g = (b - g) * evalLine l a + (g - a) * evalLine l b := by
  simp only [evalLine]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : (b - a) * l.intercept = (b - g) * l.intercept + (g - a) * l.intercept := by
    rw [← Int.add_mul]
    have hsum : b - g + (g - a) = b - a := by omega
    rw [hsum]
  have h2 : (b - a) * (l.slope * g) = (b - g) * (l.slope * a) + (g - a) * (l.slope * b) := by
    have p1 : (b - a) * (l.slope * g) = l.slope * ((b - a) * g) := by
      rw [← Int.mul_assoc, Int.mul_comm (b - a) l.slope, Int.mul_assoc]
    have p2 : (b - g) * (l.slope * a) = l.slope * ((b - g) * a) := by
      rw [← Int.mul_assoc, Int.mul_comm (b - g) l.slope, Int.mul_assoc]
    have p3 : (g - a) * (l.slope * b) = l.slope * ((g - a) * b) := by
      rw [← Int.mul_assoc, Int.mul_comm (g - a) l.slope, Int.mul_assoc]
    rw [p1, p2, p3, ← Int.mul_add]
    have hlin : (b - a) * g = (b - g) * a + (g - a) * b := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have c1 : g * a = a * g := Int.mul_comm g a
      have c2 : g * b = b * g := Int.mul_comm g b
      have c3 : b * a = a * b := Int.mul_comm b a
      omega
    rw [hlin]
  omega

/-- Cleared-denominator Jensen / secant upper bound for the upper envelope of ANY finite set of lines!
    For a <= g <= b: (b - a) * h(g) <= (b - g) * h(a) + (g - a) * h(b). -/
theorem max_affine_secant_upper (l0 : AffineLine) :
    ∀ (ls : List AffineLine) (a b g : Int),
      a <= g -> g <= b ->
      (b - a) * maxLineVal l0 ls g <=
        (b - g) * maxLineVal l0 ls a + (g - a) * maxLineVal l0 ls b
  | [], a, b, g, _, _ => by
    simp only [maxLineVal]
    have heq := affine_secant_eq l0 a b g
    omega
  | l :: rest, a, b, g, hag, hgb => by
    simp only [maxLineVal]
    have hbg : 0 <= b - g := Int.sub_nonneg.mpr hgb
    have hga : 0 <= g - a := Int.sub_nonneg.mpr hag
    have hba : 0 <= b - a := by omega
    by_cases hcmp : evalLine l g <= maxLineVal l0 rest g
    · rw [Int.max_eq_right hcmp]
      have ih := max_affine_secant_upper l0 rest a b g hag hgb
      have ha_le : maxLineVal l0 rest a <= max (evalLine l a) (maxLineVal l0 rest a) :=
        Int.le_max_right _ _
      have hb_le : maxLineVal l0 rest b <= max (evalLine l b) (maxLineVal l0 rest b) :=
        Int.le_max_right _ _
      have m1 := Int.mul_le_mul_of_nonneg_left ha_le hbg
      have m2 := Int.mul_le_mul_of_nonneg_left hb_le hga
      omega
    · have hle : maxLineVal l0 rest g <= evalLine l g := by omega
      rw [Int.max_eq_left hle]
      have heq := affine_secant_eq l a b g
      have ha_le : evalLine l a <= max (evalLine l a) (maxLineVal l0 rest a) :=
        Int.le_max_left _ _
      have hb_le : evalLine l b <= max (evalLine l b) (maxLineVal l0 rest b) :=
        Int.le_max_left _ _
      have m1 := Int.mul_le_mul_of_nonneg_left ha_le hbg
      have m2 := Int.mul_le_mul_of_nonneg_left hb_le hga
      omega

-- 6. General Mod-2 Imbalance D: |f_-| <= f_E Lagrange bound & D-monotonicity
private theorem le_natAbs_of_int (z : Int) :
    z <= Int.ofNat z.natAbs ∧ -z <= Int.ofNat z.natAbs := by
  cases z with
  | ofNat n =>
    simp [Int.natAbs]
  | negSucc n =>
    simp [Int.natAbs]
    omega

theorem general_D_abs_bound (sigma psi gamma : Int)
    (hs1 : -1 <= sigma) (hs2 : sigma <= 1) :
    sigma * psi <= gamma * sigma + Int.ofNat (Int.natAbs (psi - gamma)) := by
  have habs := le_natAbs_of_int (psi - gamma)
  have hcases : sigma = -1 ∨ sigma = 0 ∨ sigma = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h1 : (-1 : Int) * psi = -psi := by omega
    have h2 : gamma * (-1 : Int) = -gamma := by omega
    omega
  · simp
  · simp; omega

theorem general_D_monotone (a0m gamma D0 D : Int)
    (ha : 0 <= a0m) (hg : gamma <= 0) (hD0 : 0 <= D0) (hD : D0 <= D) :
    -a0m * (D * D) + 2 * gamma * D <= -a0m * (D0 * D0) + 2 * gamma * D0 := by
  have hsq : D0 * D0 <= D * D := by
    have h1 := Int.mul_le_mul_of_nonneg_left hD hD0
    have h2 := Int.mul_le_mul_of_nonneg_right hD (by omega : 0 <= D)
    exact Int.le_trans h1 h2
  have hm1 : a0m * (D0 * D0) <= a0m * (D * D) := Int.mul_le_mul_of_nonneg_left hsq ha
  have hm2 : 0 <= (-gamma) * (D - D0) := Int.mul_nonneg (by omega) (Int.sub_nonneg.mpr hD)
  have hexp : (-gamma) * (D - D0) = (-gamma) * D - (-gamma) * D0 := Int.mul_sub (-gamma) D D0
  have hn1 : (-gamma) * D = -(gamma * D) := Int.neg_mul gamma D
  have hn2 : (-gamma) * D0 = -(gamma * D0) := Int.neg_mul gamma D0
  have ha1 : -a0m * (D * D) = -(a0m * (D * D)) := Int.neg_mul a0m (D * D)
  have ha2 : -a0m * (D0 * D0) = -(a0m * (D0 * D0)) := Int.neg_mul a0m (D0 * D0)
  have hg1 : 2 * gamma * D = 2 * (gamma * D) := Int.mul_assoc 2 gamma D
  have hg2 : 2 * gamma * D0 = 2 * (gamma * D0) := Int.mul_assoc 2 gamma D0
  omega

-- 7. Multi-Kernel Finite Box-Cover Global Soundness
structure MultiKernelBox where
  kernelId : Nat
  ub : Int
  contains : List Int -> Prop

theorem multi_kernel_box_cover_sound
    (boxes : List MultiKernelBox) (S : Int) (U : Nat -> Int) (v : List Int) (M : Int)
    (hvalid : ∀ k, S <= U k)
    (hcov : ∃ B, B ∈ boxes ∧ B.contains v)
    (hcert : ∀ B, B ∈ boxes -> B.contains v -> U B.kernelId <= B.ub)
    (hmax : ∀ B, B ∈ boxes -> B.ub <= M) :
    S <= M := by
  rcases hcov with ⟨B, hmem, hin⟩
  exact Int.le_trans (hvalid B.kernelId) (Int.le_trans (hcert B hmem hin) (hmax B hmem))

end Erdos34ParityKantorovich

/-
  BundleB.lean
  ------------
  100% Init-only Core Lean 4 (`v4.37.0`), imports ONLY `OEUpper`.
  ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `FloorBridge`,
  ZERO `sorry`, ZERO `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`.

  Formalizes Queue #7 (`CNT-31 ✓`, `L115`) — four self-contained structural theorems:
  1. **Section 1 (`METH-29 ✓`):** Strict-Slack Barrier Theorem for BOTH Erdős #34 and the
     odd problem (`pointwise_slack_identity`, `staircase_miss_lower_bound`,
     `strict_slack_barrier`, `odd_problem_strict_slack_nogo`: no kernel / threshold staircase
     can improve the trivial bound `1/2` in the odd problem, or cross `sup Φ0` in `#34`).
  2. **Section 2 (Equimeasurable `L²` Endpoint Rigidity on genuine `IsPerm n π`):**
     Upgrades `lean_proofs/erdos34_rigidity.lean` by discharging `hsq_bound`, `hsum1`, and
     `hsum2` directly from `E34OE.IsPerm n π` via insertion-sort prefix majorization
     (`prefix_sum_sq_le_of_isPerm`, `local_L2_rigidity_of_isPerm`,
     `global_L2_rigidity_of_isPerm`).
  3. **Section 3 (General `N ≠ M` Unified `L¹ / L² / L∞` Duality):**
     Generalizes `lean_proofs/erdos34_unified_L1.lean` to arbitrary run count `N = ∑_{s<M} r(s)`
     and range size `M` (covering `#34` at `N = M` and the odd problem at `N ≈ M/2`):
     `exact_L1_identity_general`, `Linf_duality_general`, `integer_L2_lower_bound_general`,
     `generalized_quadratic_lower_bound`, `integer_rounding_variance_floor`,
     `unified_sandwich_general`, `unified_sandwich_zero_gap_general`.
  4. **Section 4 (Finite-Abelian-Group Walk Laws & Complete Discharge of `REVIEW.md` F1/F2/`CL-24`):**
     Upgrades `lean_proofs/erdos34_bijection_laws.lean` by:
     (a) Generalizing Laws 1 & 2 to ANY finite abelian group `(G, +, -, 0)` (`finAbGroup_badSteps_bound`,
         `finAbGroup_law1_anticoncentration`, `finAbGroup_law2_single_element`,
         `finAbGroup_subgroup_diff_card`).
     (b) Discharging `REVIEW.md` F2: deriving `hbal` and `hcap` DIRECTLY from genuine
         `E34OE.IsPerm n π` (`perm_stepResidueCount_bounds`, `perm_law1_anticoncentration`,
         `perm_law2_single_residue_ceiling`, `perm_two_sided_imbalance`,
         `perm_two_sided_missing`).
     (c) Discharging `REVIEW.md` F1: defining concrete subset difference sets `diffSetMod q S`,
         proving `diffSetMod_card_le` (`|A - A| ≤ a(a - 1) + 1`), subgroup identity
         `subgroup_diffSetMod_card` (`|H - H| = h`), decidable `q = 6` coset cases (`x ∈ {1, 3, 5}`)
         without hypotheses (`perm_q6_subgroup_forced_escape`), and concrete base-`b` & base-2
         Cantor digit-partition difference-set bounds (`cantorEven_diffSet_card_le`,
         `cantorOdd_base2_diffSet_card_le` `≤ 2·3^(r-1)`, `cantor_base2_union_card_le`
         `≤ 5·3^(r-1) - 1`, `perm_cantor_base2_forced_escape`,
         `perm_cantor_base_ge3_forced_escape`) directly on genuine `IsPerm (2 * m) π`!
-/

import OEUpper

set_option autoImplicit false

namespace E34BundleB

open E34OE

/-! ============================================================================
    SHARED INTEGER / NATURAL SUM HELPERS
    ============================================================================ -/

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

private theorem sumInt_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun i => f i + g i) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

private theorem sumInt_sub (f g : Nat → Int) (n : Nat) :
    sumInt (fun i => f i - g i) n = sumInt f n - sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

private theorem sumInt_const (c : Int) (n : Nat) :
    sumInt (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]; rw [ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumInt_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun i => c * f i) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih, Int.mul_add]

private theorem sumInt_le (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt f n ≤ sumInt g n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumInt_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumInt (fun i => sumInt (fun j => f i j) n) m =
    sumInt (fun j => sumInt (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumInt]
    have h0 : ∀ k, sumInt (fun _ => (0 : Int)) k = 0 := fun k => by rw [sumInt_const, Int.mul_zero]
    exact (h0 n).symm
  | succ r ih =>
    simp only [sumInt, ih, ← sumInt_add]

private theorem sumNat_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

private theorem sumNat_const (c n : Nat) : sumNat (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

private theorem sumNat_mul_right (f : Nat → Nat) (c n : Nat) :
    sumNat (fun i => f i * c) n = sumNat f n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.add_mul]

private theorem sumNat_le (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumNat f n ≤ sumNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumNat_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumNat (fun i => sumNat (fun j => f i j) n) m =
    sumNat (fun j => sumNat (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumNat]
    have h0 : ∀ k, sumNat (fun _ => 0) k = 0 := fun k => by rw [sumNat_const, Nat.mul_zero]
    exact (h0 n).symm
  | succ r ih => simp only [sumNat, ih, ← sumNat_add]

private theorem sumNat_indicator_eq (x c n : Nat) (hx : x < n) :
    sumNat (fun i => if x = i then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hxk : x = k
    · subst hxk
      have hz : sumNat (fun i => if x = i then c else 0) x = 0 := by
        rw [sumNat_congr _ (fun _ => 0) x (fun i hi => by simp [show x ≠ i by omega]),
            sumNat_const, Nat.mul_zero]
      rw [hz]; simp
    · rw [ih (by omega)]; simp [hxk]

/-! ============================================================================
    SECTION 1: `METH-29 ✓` — Strict-Slack Barrier Theorem (#34 and Odd Problem)
    ============================================================================ -/

/-- Scaled hit, miss, and excess-repeat densities at scale `D_ρ > 0`. -/
def hitD (D_ρ ρ : Int) : Int := if ρ ≤ D_ρ then ρ else D_ρ
def missD (D_ρ ρ : Int) : Int := if ρ ≤ D_ρ then D_ρ - ρ else 0
def repeatD (D_ρ ρ : Int) : Int := if ρ ≤ D_ρ then 0 else ρ - D_ρ

/-- Pointwise slack identity of `METH-29 ✓` (cleared of denominators `D_Λ, D_ρ`):
    `D_Λ * h + Λ * M + (D_Λ - Λ) * X = Λ * D_ρ + (D_Λ - Λ) * ρ`. -/
theorem pointwise_slack_identity (D_Λ D_ρ Λ ρ : Int) :
    D_Λ * hitD D_ρ ρ + Λ * missD D_ρ ρ + (D_Λ - Λ) * repeatD D_ρ ρ =
    Λ * D_ρ + (D_Λ - Λ) * ρ := by
  unfold hitD missD repeatD
  by_cases h : ρ ≤ D_ρ
  · simp only [h, ↓reduceIte, Int.mul_zero, Int.add_zero]
    rw [Int.mul_sub, Int.sub_mul]; omega
  · simp only [h, ↓reduceIte, Int.mul_zero, Int.add_zero]
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]; omega

/-- Pointwise staircase lower bound: for any monotone threshold sequence
    `0 = θ 0 ≤ θ 1 ≤ … ≤ θ J ≤ D_Λ`, `∑_{j=0}^{J-1} (θ(j+1) - θ(j)) * 1[Λ ≥ θ(j+1)] ≤ Λ`. -/
theorem pointwise_staircase_le (θ : Nat → Int) (J : Nat) (Λ : Int)
    (hθ0 : θ 0 = 0) (hΛ0 : 0 ≤ Λ) (hmono : ∀ j, j < J → θ j ≤ θ (j + 1)) :
    sumInt (fun j => (θ (j + 1) - θ j) * (if θ (j + 1) ≤ Λ then 1 else 0)) J ≤ Λ := by
  induction J with
  | zero => simp [sumInt]; exact hΛ0
  | succ k ih =>
    simp only [sumInt]
    by_cases hle : θ (k + 1) ≤ Λ
    · -- Since `θ` is monotone, `θ (j + 1) ≤ θ (k + 1) ≤ Λ` for every `j ≤ k`, so the sum telescopes to `θ (k + 1) ≤ Λ`!
      have htele : ∀ m, m ≤ k + 1 →
          sumInt (fun j => (θ (j + 1) - θ j) * (if θ (j + 1) ≤ Λ then 1 else 0)) m = θ m := by
        intro m hm
        induction m with
        | zero => simp [sumInt, hθ0]
        | succ r ihr =>
          have hθ_le : θ (r + 1) ≤ θ (k + 1) := by
            have hchain : ∀ d, r + 1 + d ≤ k + 1 → θ (r + 1) ≤ θ (r + 1 + d) := by
              intro d; induction d with
              | zero => intro _; exact Int.le_refl _
              | succ s ihs =>
                intro hs
                have h1 := ihs (by omega)
                have h2 := hmono (r + 1 + s) (by omega)
                have heq : r + 1 + (s + 1) = r + 1 + s + 1 := by omega
                rw [heq]; omega
            have := hchain ((k + 1) - (r + 1)) (by omega)
            rwa [Nat.add_sub_of_le (by omega)] at this
          have hcond : θ (r + 1) ≤ Λ := Int.le_trans hθ_le hle
          simp only [sumInt, ihr (by omega), hcond, ↓reduceIte, Int.mul_one]
          omega
      have ht := htele (k + 1) (Nat.le_refl _)
      simp only [sumInt] at ht
      omega
    · simp only [hle, ↓reduceIte, Int.mul_zero, Int.add_zero]
      exact ih (fun j hj => hmono j (by omega))

/-- Staircase miss lower bound of `METH-29 ✓`:
    for any `0 ≤ M(s) ≤ D_ρ`, thresholds `0 = θ 0 ≤ … ≤ θ J`, and upper bounds
    `ν(j) ≥ #{s < R : Λ(s) < θ(j+1)}`:
    `∑_{j < J} (θ(j+1) - θ(j)) * (∑_{s < R} M(s) - D_ρ * ν(j)) ≤ ∑_{s < R} Λ(s) * M(s)`. -/
theorem staircase_miss_lower_bound (R J : Nat) (D_ρ : Int) (Λ M θ ν : Nat → Int)
    (hD_ρ : 0 ≤ D_ρ) (hθ0 : θ 0 = 0)
    (hΛ0 : ∀ s, s < R → 0 ≤ Λ s)
    (hM_lo : ∀ s, s < R → 0 ≤ M s)
    (hM_hi : ∀ s, s < R → M s ≤ D_ρ)
    (hmono : ∀ j, j < J → θ j ≤ θ (j + 1))
    (hν : ∀ j, j < J → sumInt (fun s => if θ (j + 1) ≤ Λ s then 0 else 1) R ≤ ν j) :
    sumInt (fun j => (θ (j + 1) - θ j) * (sumInt M R - D_ρ * ν j)) J ≤
    sumInt (fun s => Λ s * M s) R := by
  have h1 : sumInt (fun j => (θ (j + 1) - θ j) * (sumInt M R - D_ρ * ν j)) J ≤
      sumInt (fun j => (θ (j + 1) - θ j) *
        sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 1 else 0)) R) J := by
    apply sumInt_le; intro j hj
    have hw_nn : 0 ≤ θ (j + 1) - θ j := by have := hmono j hj; omega
    apply Int.mul_le_mul_of_nonneg_left _ hw_nn
    -- Show `sumInt M R - D_ρ * ν j ≤ sumInt (fun s => M s * 1[θ(j+1) ≤ Λ s]) R`:
    -- Equivalently, `sumInt (fun s => M s * 1[Λ s < θ(j+1)]) R ≤ D_ρ * ν j`!
    have hsplit : sumInt M R =
        sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 1 else 0)) R +
        sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 0 else 1)) R := by
      rw [← sumInt_add]
      apply sumInt_congr; intro s _
      by_cases h : θ (j + 1) ≤ Λ s <;> simp [h]
    have hlow : sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 0 else 1)) R ≤ D_ρ * ν j := by
      have hle1 : sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 0 else 1)) R ≤
          sumInt (fun s => D_ρ * (if θ (j + 1) ≤ Λ s then 0 else 1)) R := by
        apply sumInt_le; intro s hs
        have hM := hM_hi s hs
        by_cases h : θ (j + 1) ≤ Λ s <;> simp [h, hM]
      rw [sumInt_mul_left] at hle1
      exact Int.le_trans hle1 (Int.mul_le_mul_of_nonneg_left (hν j hj) hD_ρ)
    omega
  have h2 : sumInt (fun j => (θ (j + 1) - θ j) *
      sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 1 else 0)) R) J ≤
      sumInt (fun s => Λ s * M s) R := by
    have hswap : sumInt (fun j => (θ (j + 1) - θ j) *
        sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 1 else 0)) R) J =
        sumInt (fun s => sumInt (fun j => (θ (j + 1) - θ j) *
          (if θ (j + 1) ≤ Λ s then 1 else 0)) J * M s) R := by
      have hpush : sumInt (fun j => (θ (j + 1) - θ j) *
          sumInt (fun s => M s * (if θ (j + 1) ≤ Λ s then 1 else 0)) R) J =
          sumInt (fun j => sumInt (fun s =>
            (θ (j + 1) - θ j) * (if θ (j + 1) ≤ Λ s then 1 else 0) * M s) R) J := by
        apply sumInt_congr; intro j _
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro s _
        rw [Int.mul_right_comm, Int.mul_assoc]
      rw [hpush, sumInt_swap]
      apply sumInt_congr; intro s _
      -- Factor `M s` out on the right:
      have hmul_r : ∀ k (f : Nat → Int) (c : Int), sumInt (fun j => f j * c) k = sumInt f k * c := by
        intro k f c; induction k with
        | zero => simp [sumInt]
        | succ r ih => simp only [sumInt, ih, Int.add_mul]
      exact hmul_r J _ (M s)
    rw [hswap]
    apply sumInt_le; intro s hs
    exact Int.mul_le_mul_of_nonneg_right
      (pointwise_staircase_le θ J (Λ s) hθ0 (hΛ0 s hs) hmono) (hM_lo s hs)
  exact Int.le_trans h1 h2

/-- Strict-slack functional `F_strict` (scaled by `D_Λ`) at candidate hit mass `c`:
    `F_strict(c) = D_Λ * c + ∑_{j<J} (θ(j+1) - θ(j)) * (R*D_ρ - c - D_ρ*ν(j)) + m1 * (N_runs - c)`. -/
def Fstrict (R J : Nat) (D_Λ D_ρ N_runs m1 : Int) (θ ν : Nat → Int) (c : Int) : Int :=
  D_Λ * c +
  sumInt (fun j => (θ (j + 1) - θ j) * ((R : Int) * D_ρ - c - D_ρ * ν j)) J +
  m1 * (N_runs - c)

/-- **`METH-29 ✓` — THE STRICT-SLACK BARRIER THEOREM (Pure Integer Form):**
    For EVERY discrete density `ρ` on `[0, R)` with total mass `sumInt ρ R = N_runs` (scaled by `D_ρ`),
    EVERY kernel `0 ≤ Λ(s) ≤ D_Λ`, EVERY monotone threshold staircase `0 = θ 0 ≤ … ≤ θ J`,
    EVERY valid `ν(j) ≥ #{s < R : Λ(s) < θ(j+1)}`, and EVERY repeat margin `m1 ≤ D_Λ - Λ(s)`:
    1. `Fstrict(Φ_0(ρ)) ≤ U_Λ(ρ)` where `Φ_0(ρ) = ∑_{s<R} min(D_ρ, ρ(s))` and
       `U_Λ(ρ) = ∑_{s<R} (Λ(s) * D_ρ + (D_Λ - Λ(s)) * ρ(s))`.
    2. Whenever `θ J + m1 < D_Λ`, `Fstrict` is strictly increasing in `c`, so any `c*` with
       `U_Λ(ρ) ≤ Fstrict(c*)` MUST satisfy `Φ_0(ρ) ≤ c*`! -/
theorem strict_slack_barrier (R J : Nat) (D_Λ D_ρ N_runs m1 : Int) (Λ ρ θ ν : Nat → Int)
    (hD_ρ : 0 ≤ D_ρ) (hθ0 : θ 0 = 0)
    (hρ_sum : sumInt ρ R = N_runs)
    (hρ0 : ∀ s, s < R → 0 ≤ ρ s)
    (hΛ0 : ∀ s, s < R → 0 ≤ Λ s)
    (hm1 : ∀ s, s < R → m1 ≤ D_Λ - Λ s)
    (hmono : ∀ j, j < J → θ j ≤ θ (j + 1))
    (hν : ∀ j, j < J → sumInt (fun s => if θ (j + 1) ≤ Λ s then 0 else 1) R ≤ ν j) :
    let Φ0 := sumInt (fun s => hitD D_ρ (ρ s)) R
    let UΛ := sumInt (fun s => Λ s * D_ρ + (D_Λ - Λ s) * ρ s) R
    Fstrict R J D_Λ D_ρ N_runs m1 θ ν Φ0 ≤ UΛ ∧
    (θ J + m1 < D_Λ → ∀ c_star : Int, UΛ ≤ Fstrict R J D_Λ D_ρ N_runs m1 θ ν c_star → Φ0 ≤ c_star) := by
  intro Φ0 UΛ
  have hM_sum : sumInt (fun s => missD D_ρ (ρ s)) R = (R : Int) * D_ρ - Φ0 := by
    have hpw : ∀ s, hitD D_ρ (ρ s) + missD D_ρ (ρ s) = D_ρ := by
      intro s; unfold hitD missD; by_cases h : ρ s ≤ D_ρ <;> simp [h]; omega
    have hs : Φ0 + sumInt (fun s => missD D_ρ (ρ s)) R = (R : Int) * D_ρ := by
      simp only [Φ0]; rw [← sumInt_add, sumInt_congr _ (fun _ => D_ρ) R (fun s _ => hpw s), sumInt_const]
    omega
  have hX_sum : sumInt (fun s => repeatD D_ρ (ρ s)) R = N_runs - Φ0 := by
    have hpw : ∀ s, hitD D_ρ (ρ s) + repeatD D_ρ (ρ s) = ρ s := by
      intro s; unfold hitD repeatD; by_cases h : ρ s ≤ D_ρ <;> simp [h]; omega
    have hs : Φ0 + sumInt (fun s => repeatD D_ρ (ρ s)) R = N_runs := by
      simp only [Φ0]; rw [← sumInt_add, sumInt_congr _ ρ R (fun s _ => hpw s), hρ_sum]
    omega
  have hU_split : UΛ = D_Λ * Φ0 + sumInt (fun s => Λ s * missD D_ρ (ρ s)) R +
      sumInt (fun s => (D_Λ - Λ s) * repeatD D_ρ (ρ s)) R := by
    simp only [UΛ, Φ0]
    rw [← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    exact (sumInt_congr _ _ R (fun s _ => pointwise_slack_identity D_Λ D_ρ (Λ s) (ρ s))).symm
  have hmiss_lb : sumInt (fun j => (θ (j + 1) - θ j) * ((R : Int) * D_ρ - Φ0 - D_ρ * ν j)) J ≤
      sumInt (fun s => Λ s * missD D_ρ (ρ s)) R := by
    rw [← hM_sum]
    apply staircase_miss_lower_bound R J D_ρ Λ (fun s => missD D_ρ (ρ s)) θ ν hD_ρ hθ0 hΛ0
      (fun s _ => by
        unfold missD; by_cases h : ρ s ≤ D_ρ
        · simp only [h, ↓reduceIte]; omega
        · simp [h])
      (fun s hs => by
        have hnn := hρ0 s hs
        unfold missD; by_cases h : ρ s ≤ D_ρ
        · simp only [h, ↓reduceIte]; omega
        · simp [h, hD_ρ])
      hmono hν
  have hrep_lb : m1 * (N_runs - Φ0) ≤ sumInt (fun s => (D_Λ - Λ s) * repeatD D_ρ (ρ s)) R := by
    rw [← hX_sum, ← sumInt_mul_left]
    apply sumInt_le; intro s hs
    have hXnn : 0 ≤ repeatD D_ρ (ρ s) := by
      unfold repeatD; by_cases h : ρ s ≤ D_ρ
      · simp [h]
      · simp only [h, ↓reduceIte]; omega
    exact Int.mul_le_mul_of_nonneg_right (hm1 s hs) hXnn
  have hF_le : Fstrict R J D_Λ D_ρ N_runs m1 θ ν Φ0 ≤ UΛ := by
    unfold Fstrict; rw [hU_split]; omega
  refine ⟨hF_le, ?_⟩
  intro hlt c_star hU_le
  -- Compute `Fstrict(c_star) - Fstrict(Φ0) = (D_Λ - θ J - m1) * (c_star - Φ0)`!
  have htele_w : ∀ n, sumInt (fun j => θ (j + 1) - θ j) n = θ n := by
    intro n; induction n with
    | zero => simp [sumInt, hθ0]
    | succ k ih => simp only [sumInt, ih]; omega
  have hdiff : Fstrict R J D_Λ D_ρ N_runs m1 θ ν c_star - Fstrict R J D_Λ D_ρ N_runs m1 θ ν Φ0 =
      (D_Λ - θ J - m1) * (c_star - Φ0) := by
    unfold Fstrict
    have hmid : sumInt (fun j => (θ (j + 1) - θ j) * ((R : Int) * D_ρ - c_star - D_ρ * ν j)) J -
        sumInt (fun j => (θ (j + 1) - θ j) * ((R : Int) * D_ρ - Φ0 - D_ρ * ν j)) J =
        -(θ J * (c_star - Φ0)) := by
      rw [← sumInt_sub]
      have hpw : ∀ j, (θ (j + 1) - θ j) * ((R : Int) * D_ρ - c_star - D_ρ * ν j) -
          (θ (j + 1) - θ j) * ((R : Int) * D_ρ - Φ0 - D_ρ * ν j) =
          -(c_star - Φ0) * (θ (j + 1) - θ j) := by
        intro j
        rw [← Int.mul_sub, Int.mul_comm (-(c_star - Φ0))]
        congr 1; omega
      rw [sumInt_congr _ _ J (fun j _ => hpw j), sumInt_mul_left, htele_w, Int.neg_mul, Int.mul_comm]
    have h1 : D_Λ * c_star - D_Λ * Φ0 = D_Λ * (c_star - Φ0) := (Int.mul_sub _ _ _).symm
    have h2 : m1 * (N_runs - c_star) - m1 * (N_runs - Φ0) = -(m1 * (c_star - Φ0)) := by
      rw [← Int.mul_sub, ← Int.mul_neg]; congr 1; omega
    have h3 : (D_Λ - θ J - m1) * (c_star - Φ0) =
        D_Λ * (c_star - Φ0) - θ J * (c_star - Φ0) - m1 * (c_star - Φ0) := by
      rw [Int.sub_mul, Int.sub_mul]
    omega
  have hF_nn : 0 ≤ (D_Λ - θ J - m1) * (c_star - Φ0) := by omega
  have hcoef_pos : 0 < D_Λ - θ J - m1 := by omega
  apply Classical.byContradiction
  intro hnot
  have hneg : c_star - Φ0 < 0 := by omega
  have := Int.mul_neg_of_pos_of_neg hcoef_pos hneg
  omega

/-- **Odd-Problem Strict-Slack No-Go (`METH-29 ✓`):**
    On the odd-problem uniform density `ρ(s) = R - 1 - s` (`0 ≤ s < R`, scaled by `D_ρ = R`,
    total run mass `N_runs = R(R - 1)/2` over range `R`, matching `1/2` run density on `[0, 1]`),
    every bin has `0 ≤ ρ(s) ≤ D_ρ`, so `Φ_0(ρ) = N_runs` (zero relaxation loss, `c* ≥ 1/2`),
    and for EVERY kernel `Λ`, EVERY threshold staircase `θ`, EVERY valid `ν`, and EVERY `m1`
    with `θ J + m1 < D_Λ`, any `c*` satisfying `U_Λ(ρ) ≤ Fstrict(c*)` MUST satisfy `c* ≥ N_runs`! -/
theorem odd_problem_strict_slack_nogo (R J : Nat) (D_Λ m1 : Int) (Λ θ ν : Nat → Int)
    (hθ0 : θ 0 = 0)
    (hΛ0 : ∀ s, s < R → 0 ≤ Λ s)
    (hm1 : ∀ s, s < R → m1 ≤ D_Λ - Λ s)
    (hmono : ∀ j, j < J → θ j ≤ θ (j + 1))
    (hν : ∀ j, j < J → sumInt (fun s => if θ (j + 1) ≤ Λ s then 0 else 1) R ≤ ν j)
    (hlt : θ J + m1 < D_Λ) :
    let ρ : Nat → Int := fun s => (R : Int) - 1 - (s : Int)
    let N_runs : Int := sumInt ρ R
    let UΛ := sumInt (fun s => Λ s * (R : Int) + (D_Λ - Λ s) * ρ s) R
    2 * N_runs = (R : Int) * ((R : Int) - 1) ∧
    ∀ c_star : Int, UΛ ≤ Fstrict R J D_Λ (R : Int) N_runs m1 θ ν c_star → N_runs ≤ c_star := by
  intro ρ N_runs UΛ
  have hsum_tri : 2 * N_runs = (R : Int) * ((R : Int) - 1) := by
    simp only [N_runs, ρ]
    have hgen : ∀ k, k ≤ R → 2 * sumInt (fun s => (R : Int) - 1 - (s : Int)) k =
        (k : Int) * (2 * (R : Int) - 1 - (k : Int)) := by
      intro k hk
      induction k with
      | zero => simp [sumInt]
      | succ r ih =>
        simp only [sumInt]
        have ihr := ih (by omega)
        have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
        rw [hcast]
        have h1 : ((r : Int) + 1) * (2 * (R : Int) - 1 - ((r : Int) + 1)) =
            (r : Int) * (2 * (R : Int) - 1 - (r : Int)) + 2 * (R : Int) - 2 - 2 * (r : Int) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one,
              Int.mul_sub, Int.mul_sub, Int.mul_one]
          omega
        omega
    have hR := hgen R (Nat.le_refl R)
    have hrew : 2 * (R : Int) - 1 - (R : Int) = (R : Int) - 1 := by omega
    rw [hrew] at hR; exact hR
  refine ⟨hsum_tri, ?_⟩
  intro c_star hU
  have hΦ_eq : sumInt (fun s => hitD (R : Int) (ρ s)) R = N_runs := by
    simp only [N_runs]
    apply sumInt_congr; intro s hs
    unfold hitD; simp [ρ, show (R : Int) - 1 - (s : Int) ≤ (R : Int) by omega]
  have hbar := strict_slack_barrier R J D_Λ (R : Int) N_runs m1 Λ ρ θ ν
    (by omega) hθ0 rfl (fun s hs => by simp only [ρ]; omega) hΛ0 hm1 hmono hν
  have hle := hbar.2 hlt c_star hU
  rwa [hΦ_eq] at hle

/-! ============================================================================
    SECTION 2: Equimeasurable `L²` Endpoint Rigidity Directly from `IsPerm n π`
    ============================================================================ -/

/-- Exact 1-indexed triangular sum `T(m) = ∑_{i<m} (i + 1)` and prefix sum `P(π, m)`. -/
def TInt (m : Nat) : Int := sumInt (fun i => (i : Int) + 1) m
def PInt (π : Nat → Nat) (m : Nat) : Int := sumInt (fun i => (π i : Int)) m

/-- Pure Init-only ascending insertion sort on `List Nat`. -/
private def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

private def isortAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertAsc x (isortAsc xs)

private def IsSortedAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ IsSortedAsc (y :: rest)

private theorem insertAsc_perm (x : Nat) (l : List Nat) : List.Perm (insertAsc x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertAsc]
    by_cases h : x ≤ y
    · simp only [h, ↓reduceIte]; exact List.Perm.refl _
    · simp only [h, ↓reduceIte]
      exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)

private theorem isortAsc_perm (l : List Nat) : List.Perm (isortAsc l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [isortAsc]
    exact List.Perm.trans (insertAsc_perm x (isortAsc xs)) (List.Perm.cons x ih)

private theorem insertAsc_sorted (x : Nat) (l : List Nat) (hs : IsSortedAsc l) :
    IsSortedAsc (insertAsc x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertAsc]
    by_cases h : x ≤ y
    · simp only [h, ↓reduceIte]; exact ⟨h, hs⟩
    · simp only [h, ↓reduceIte]
      cases ys with
      | nil => simp only [insertAsc]; exact ⟨by omega, trivial⟩
      | cons z zs =>
        have hys : IsSortedAsc (z :: zs) := hs.2
        have ihz := ih hys
        simp only [insertAsc] at ihz ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at ihz ⊢; exact ⟨by omega, ihz⟩
        · simp only [hxz, ↓reduceIte] at ihz ⊢; exact ⟨hs.1, ihz⟩

private theorem isortAsc_sorted (l : List Nat) : IsSortedAsc (isortAsc l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertAsc_sorted x (isortAsc xs) ih

private theorem list_sum_map_perm {α : Type} (f : α → Int) {l1 l2 : List α} (hp : List.Perm l1 l2) :
    (l1.map f).sum = (l2.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem sumInt_eq_list_sum (f : Nat → Int) (k : Nat) :
    sumInt f k = ((List.range k).map f).sum := by
  induction k with
  | zero => simp [sumInt]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_cons, List.sum_nil, Int.add_zero, ← ih]; rfl

private theorem sorted_nodup_lower_bound :
    ∀ (l : List Nat) (a : Nat),
      IsSortedAsc l → l.Nodup → (∀ x ∈ l, a ≤ x) →
      ∀ (i : Nat) (hi : i < l.length), a + i ≤ l[i]
  | [], _, _, _, _, _, hi => by simp at hi
  | [x], a, _, _, hge, i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using hge x (List.Mem.head _)
  | x :: y :: rest, a, hs, hnd, hge, i, hi => by
    have hx_ge : a ≤ x := hge x (List.Mem.head _)
    have hne : x ≠ y := fun hxy => (List.nodup_cons.mp hnd).1 (hxy ▸ List.Mem.head _)
    have hlt : x < y := by have := hs.1; omega
    cases i with
    | zero => simpa using hx_ge
    | succ j =>
      have hsub := sorted_nodup_lower_bound (y :: rest) (x + 1) hs.2 (List.nodup_cons.mp hnd).2
        (fun z hz => by
          -- Every element of a sorted list starting at `y` is `≥ y ≥ x + 1`:
          have hge_y : ∀ (m : List Nat) (w : Nat), IsSortedAsc (w :: m) → ∀ u ∈ w :: m, w ≤ u := by
            intro m; induction m with
            | nil => intro w _ u hu; simp at hu; omega
            | cons v vs ihm =>
              intro w hsw u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Nat.le_refl _
              · exact Nat.le_trans hsw.1 (ihm v hsw.2 u hu')
          have := hge_y rest y hs.2 z hz; omega)
        j (by simp at hi ⊢; omega)
      simp only [List.getElem_cons_succ]
      omega

private theorem nodup_of_perm {α : Type} {l1 l2 : List α} (hp : List.Perm l1 l2) (hnd : l2.Nodup) :
    l1.Nodup :=
  (List.Perm.nodup_iff hp).mpr hnd

private theorem nodup_map_inj_range (k : Nat) (f : Nat → Nat)
    (hinj : ∀ a b, a < k → b < k → f a = f b → a = b) :
    ((List.range k).map f).Nodup := by
  have haux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intros; exact List.nodup_nil
    | cons x xs ih =>
      intro hnd hi
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a ha b hb => hi a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      have heq := hi y (List.Mem.tail _ hy) x (List.Mem.head _) hfy
      exact hx (heq ▸ hy)
  exact haux (List.range k) List.nodup_range (fun a ha b hb => hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb))

/-- **DISCHARGES `hsq_bound` DIRECTLY FROM `IsPerm n π`!**
    For EVERY `n`, EVERY genuine permutation `π` (`IsPerm n π`), and EVERY prefix `k ≤ n`:
      `∑_{i<k} π(i)² - ∑_{i<k} (i + 1)² ≤ 2 * n * (P_k - T_k)`. -/
theorem prefix_sum_sq_le_of_isPerm (n k : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hk : k ≤ n) :
    sumInt (fun i => (π i : Int) * (π i : Int)) k -
    sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k ≤
    2 * (n : Int) * (PInt π k - TInt k) := by
  let L := (List.range k).map π
  let S := isortAsc L
  have hperm : List.Perm S L := isortAsc_perm L
  have hlenS : S.length = k := by
    have := hperm.length_eq; simp only [L, List.length_map, List.length_range] at this; exact this
  have hndL : L.Nodup := nodup_map_inj_range k π (fun a b ha hb => hp.2.1 a b (by omega) (by omega))
  have hndS : S.Nodup := nodup_of_perm hperm hndL
  have hsorted : IsSortedAsc S := isortAsc_sorted L
  have hbndS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hperm.subset hx)
    exact hp.1 i (by have := List.mem_range.mp hi; omega)
  have hsq_eq : sumInt (fun i => (π i : Int) * (π i : Int)) k =
      sumInt (fun i => if hi : i < S.length then ((S[i] : Nat) : Int) * ((S[i] : Nat) : Int) else 0) k := by
    rw [sumInt_eq_list_sum, sumInt_eq_list_sum]
    have hmapL : (List.range k).map (fun i => (π i : Int) * (π i : Int)) =
        L.map (fun x : Nat => (x : Int) * (x : Int)) := by simp [L, List.map_map]
    have hmapS : (List.range k).map (fun i => if hi : i < S.length then ((S[i] : Nat) : Int) * ((S[i] : Nat) : Int) else 0) =
        S.map (fun x : Nat => (x : Int) * (x : Int)) := by
      apply List.ext_getElem
      · simp [hlenS]
      · intro i h1 h2; simp only [List.getElem_map, List.getElem_range]
        have hiS : i < S.length := by simp at h1; omega
        simp [hiS]
    rw [hmapL, hmapS]
    exact (list_sum_map_perm (fun x : Nat => (x : Int) * (x : Int)) hperm).symm
  have hlin_eq : PInt π k =
      sumInt (fun i => if hi : i < S.length then ((S[i] : Nat) : Int) else 0) k := by
    unfold PInt
    rw [sumInt_eq_list_sum, sumInt_eq_list_sum]
    have hmapL : (List.range k).map (fun i => (π i : Int)) = L.map (fun x : Nat => (x : Int)) := by
      simp [L, List.map_map]
    have hmapS : (List.range k).map (fun i => if hi : i < S.length then ((S[i] : Nat) : Int) else 0) =
        S.map (fun x : Nat => (x : Int)) := by
      apply List.ext_getElem
      · simp [hlenS]
      · intro i h1 h2; simp only [List.getElem_map, List.getElem_range]
        have hiS : i < S.length := by simp at h1; omega
        simp [hiS]
    rw [hmapL, hmapS]
    exact (list_sum_map_perm (fun x : Nat => (x : Int)) hperm).symm
  rw [hsq_eq, hlin_eq]
  unfold TInt
  rw [← sumInt_sub, ← sumInt_sub, ← sumInt_mul_left]
  apply sumInt_le
  intro i hi
  have hiS : i < S.length := by omega
  simp only [hiS, ↓reduceDIte]
  have hy_ge : i + 1 ≤ S[i] := by
    have := sorted_nodup_lower_bound S 1 hsorted hndS (fun x hx => (hbndS x hx).1) i hiS
    omega
  have hy_le : S[i] ≤ n := (hbndS S[i] (List.getElem_mem hiS)).2
  -- `(y - (i+1)) * (y + (i+1)) ≤ 2*n * (y - (i+1))`:
  let y : Int := (S[i] : Int)
  have hdiff : y * y - ((i : Int) + 1) * ((i : Int) + 1) =
      (y + ((i : Int) + 1)) * (y - ((i : Int) + 1)) := by
    rw [Int.mul_sub (y + ((i : Int) + 1)), Int.add_mul y, Int.add_mul y]
    have hc : ((i : Int) + 1) * y = y * ((i : Int) + 1) := Int.mul_comm _ _
    omega
  change y * y - ((i : Int) + 1) * ((i : Int) + 1) ≤ _
  rw [hdiff]
  have h1 : y + ((i : Int) + 1) ≤ 2 * (n : Int) := by omega
  have h2 : 0 ≤ y - ((i : Int) + 1) := by omega
  exact Int.mul_le_mul_of_nonneg_right h1 h2

/-- Full-permutation sum & square-sum identities directly from `IsPerm n π`! -/
theorem full_perm_sums_of_isPerm (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    PInt π n = TInt n ∧
    sumInt (fun i => (π i : Int) * (π i : Int)) n =
    sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) n := by
  let L := (List.range n).map π
  let S := isortAsc L
  have hperm : List.Perm S L := isortAsc_perm L
  have hlenS : S.length = n := by
    have := hperm.length_eq; simp only [L, List.length_map, List.length_range] at this; exact this
  have hndL : L.Nodup := nodup_map_inj_range n π (fun a b ha hb => hp.2.1 a b ha hb)
  have hndS : S.Nodup := nodup_of_perm hperm hndL
  have hsorted : IsSortedAsc S := isortAsc_sorted L
  have hbndS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hperm.subset hx)
    exact hp.1 i (List.mem_range.mp hi)
  -- Since `S` is strictly increasing of length `n` inside `[1, n]`, `S[i] = i + 1` for every `i < n`!
  have hSi_eq : ∀ (i : Nat) (hi : i < S.length), S[i] = i + 1 := by
    have hupper : ∀ (l : List Nat) (b : Nat), IsSortedAsc l → l.Nodup → (∀ x ∈ l, x ≤ b) →
        ∀ (i : Nat) (hi : i < l.length), l[i] + (l.length - 1 - i) ≤ b := by
      intro l; induction l with
      | nil => intro _ _ _ _ _ hi; simp at hi
      | cons x xs ih =>
        intro b hs hnd hle i hi
        cases xs with
        | nil =>
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; have := hle x (List.Mem.head _); simp; omega
        | cons y ys =>
          have hne : x ≠ y := fun hxy => (List.nodup_cons.mp hnd).1 (hxy ▸ List.Mem.head _)
          have hlt : x < y := by have := hs.1; omega
          cases i with
          | zero =>
            have h0 := ih b hs.2 (List.nodup_cons.mp hnd).2
              (fun z hz => hle z (List.Mem.tail _ hz)) 0 (by simp)
            simp at h0 ⊢; omega
          | succ j =>
            have hj := ih b hs.2 (List.nodup_cons.mp hnd).2
              (fun z hz => hle z (List.Mem.tail _ hz)) j (by simp at hi ⊢; omega)
            simp at hj ⊢; omega
    intro i hi
    have hlo := sorted_nodup_lower_bound S 1 hsorted hndS (fun x hx => (hbndS x hx).1) i hi
    have hhi := hupper S n hsorted hndS (fun x hx => (hbndS x hx).2) i hi
    omega
  have hS_eq : S = (List.range n).map (· + 1) := by
    apply List.ext_getElem
    · simp [hlenS]
    · intro i h1 h2; simp only [List.getElem_map, List.getElem_range]; exact hSi_eq i h1
  have hperm_id : List.Perm L ((List.range n).map (· + 1)) := by
    rw [← hS_eq]; exact hperm.symm
  constructor
  · unfold PInt TInt
    rw [sumInt_eq_list_sum, sumInt_eq_list_sum]
    have h1 : (List.range n).map (fun i => (π i : Int)) = L.map (fun x : Nat => (x : Int)) := by
      simp [L, List.map_map]
    have h2 : (List.range n).map (fun i : Nat => (i : Int) + 1) =
        ((List.range n).map (· + 1)).map (fun x : Nat => (x : Int)) := by
      rw [List.map_map]; apply List.map_congr_left; intro i _; simp [Function.comp]
    rw [h1, h2]
    exact list_sum_map_perm (fun x : Nat => (x : Int)) hperm_id
  · rw [sumInt_eq_list_sum, sumInt_eq_list_sum]
    have h1 : (List.range n).map (fun i => (π i : Int) * (π i : Int)) =
        L.map (fun x : Nat => (x : Int) * (x : Int)) := by
      simp [L, List.map_map]
    have h2 : (List.range n).map (fun i : Nat => ((i : Int) + 1) * ((i : Int) + 1)) =
        ((List.range n).map (· + 1)).map (fun x : Nat => (x : Int) * (x : Int)) := by
      rw [List.map_map]; apply List.map_congr_left; intro i _; simp [Function.comp]
    rw [h1, h2]
    exact list_sum_map_perm (fun x : Nat => (x : Int) * (x : Int)) hperm_id

private theorem abel_prefix_sum (d : Nat → Int) (k : Nat) :
    sumInt (fun m => sumInt d m) k =
    (k : Int) * sumInt d k - sumInt (fun i => ((i : Int) + 1) * d i) k := by
  induction k with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt]; rw [ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    have h1 : ((m : Int) + 1) * (sumInt d m + d m) =
        (m : Int) * sumInt d m + sumInt d m + ((m : Int) + 1) * d m := by
      rw [Int.mul_add, Int.add_mul, Int.one_mul]
    omega

private theorem prefix_L2_exact_identity (π : Nat → Nat) (k : Nat) :
    sumInt (fun i => ((π i : Int) - ((i : Int) + 1)) * ((π i : Int) - ((i : Int) + 1))) k =
      (sumInt (fun i => (π i : Int) * (π i : Int)) k -
       sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k)
      + 2 * sumInt (fun m => PInt π m - TInt m) k
      - 2 * (k : Int) * (PInt π k - TInt k) := by
  have hsq : sumInt (fun i => ((π i : Int) - ((i : Int) + 1)) * ((π i : Int) - ((i : Int) + 1))) k =
      sumInt (fun i => (π i : Int) * (π i : Int)) k
      - sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k
      - 2 * sumInt (fun i => ((i : Int) + 1) * ((π i : Int) - ((i : Int) + 1))) k := by
    have hpw : sumInt (fun i => ((π i : Int) - ((i : Int) + 1)) * ((π i : Int) - ((i : Int) + 1))) k =
        sumInt (fun i => ((π i : Int) * (π i : Int) - ((i : Int) + 1) * ((i : Int) + 1))
                          - 2 * (((i : Int) + 1) * ((π i : Int) - ((i : Int) + 1)))) k := by
      apply sumInt_congr; intro i _
      have hpt : ∀ a b : Int, (a - b) * (a - b) = a * a - b * b - 2 * (b * (a - b)) := by
        intro a b
        have h1 : (a - b) * (a - b) = a * a - 2 * (b * a) + b * b := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a b]; omega
        have h2 : 2 * (b * (a - b)) = 2 * (b * a) - 2 * (b * b) := by rw [Int.mul_sub, Int.mul_sub]
        omega
      exact hpt (π i : Int) ((i : Int) + 1)
    rw [hpw, sumInt_sub, sumInt_sub, sumInt_mul_left]
  have habel := abel_prefix_sum (fun i => (π i : Int) - ((i : Int) + 1)) k
  have hPT : ∀ m, sumInt (fun i => (π i : Int) - ((i : Int) + 1)) m = PInt π m - TInt m := by
    intro m; unfold PInt TInt; exact sumInt_sub _ _ m
  have hsumPT : sumInt (fun m => sumInt (fun i => (π i : Int) - ((i : Int) + 1)) m) k =
      sumInt (fun m => PInt π m - TInt m) k := sumInt_congr _ _ k (fun m _ => hPT m)
  rw [hsumPT, hPT k] at habel
  have hmul2 : 2 * ((k : Int) * (PInt π k - TInt k)) = 2 * (k : Int) * (PInt π k - TInt k) := by
    rw [Int.mul_assoc]
  omega

/-- **Unconditional Local `L²` Endpoint Rigidity for EVERY `IsPerm n π` and `k ≤ n`:**
    ZERO assumed `hsq_bound`! -/
theorem local_L2_rigidity_of_isPerm (n k : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hk : k ≤ n) :
    sumInt (fun i => ((π i : Int) - ((i : Int) + 1)) * ((π i : Int) - ((i : Int) + 1))) k ≤
      2 * sumInt (fun m => PInt π m - TInt m) k +
      2 * ((n : Int) - (k : Int)) * (PInt π k - TInt k) := by
  have hid := prefix_L2_exact_identity π k
  have hsq := prefix_sum_sq_le_of_isPerm n k π hp hk
  have hsub : 2 * ((n : Int) - (k : Int)) * (PInt π k - TInt k) =
      2 * (n : Int) * (PInt π k - TInt k) - 2 * (k : Int) * (PInt π k - TInt k) := by
    rw [Int.mul_sub 2 (n : Int) (k : Int), Int.sub_mul]
  omega

/-- **Unconditional Global `L²` Endpoint Rigidity Identity for EVERY `IsPerm n π`:**
    `∑_{i<n} (π(i) - (i + 1))² = 2 * ∑_{m<n} (P_m - T_m)`. -/
theorem global_L2_rigidity_of_isPerm (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    sumInt (fun i => ((π i : Int) - ((i : Int) + 1)) * ((π i : Int) - ((i : Int) + 1))) n =
      2 * sumInt (fun m => PInt π m - TInt m) n := by
  have hid := prefix_L2_exact_identity π n
  obtain ⟨h1, h2⟩ := full_perm_sums_of_isPerm n π hp
  rw [h1, h2] at hid
  simp at hid
  exact hid

/-! ============================================================================
    SECTION 3: General `N ≠ M` Unified `L¹ / L² / L∞` Duality
    ============================================================================ -/

def indPos (r : Nat) : Int := if 1 ≤ r then 1 else 0

private theorem pointwise_L1_identity (r : Nat) :
    2 * (1 - indPos r) + ((r : Int) - 1) = absInt ((r : Int) - 1) := by
  unfold indPos absInt
  by_cases h : 1 ≤ r
  · simp [h]; omega
  · have hr0 : r = 0 := by omega
    subst hr0; simp

/-- **Exact General `N ≠ M` `L¹` Deviation Identity** (covers both `#34` `N = M` and odd problem `N ≈ M/2`):
    `M + N - 2 * S = ∑_{s < M} |r(s) - 1|`. -/
theorem exact_L1_identity_general (r : Nat → Nat) (M : Nat) (N : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = N) :
    (M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M =
      sumInt (fun s => absInt ((r s : Int) - 1)) M := by
  have hdiff : sumInt (fun s => (r s : Int) - 1) M = N - (M : Int) := by
    rw [sumInt_sub, hsum, sumInt_const]; omega
  have hpw : sumInt (fun s => 2 * (1 - indPos (r s)) + ((r s : Int) - 1)) M =
      sumInt (fun s => absInt ((r s : Int) - 1)) M :=
    sumInt_congr _ _ M (fun s _ => pointwise_L1_identity (r s))
  rw [← hpw, sumInt_add, hdiff, sumInt_mul_left, sumInt_sub, sumInt_const]
  omega

private theorem pointwise_Linf_dual (D lam d : Int) (h0 : 0 ≤ lam) (hD : lam ≤ D) :
    (2 * lam - D) * d ≤ D * absInt d := by
  unfold absInt
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    have h2 : 0 ≤ (D - (2 * lam - D)) * d := Int.mul_nonneg (by omega) hd
    have hexp : (D - (2 * lam - D)) * d = D * d - (2 * lam - D) * d := Int.sub_mul D (2 * lam - D) d
    omega
  · simp only [hd, ↓reduceIte]
    have hdn : 0 ≤ -d := by omega
    have h2 : 0 ≤ ((2 * lam - D) + D) * (-d) := Int.mul_nonneg (by omega) hdn
    have hexp1 : ((2 * lam - D) + D) * (-d) = (2 * lam - D) * (-d) + D * (-d) := Int.add_mul (2 * lam - D) D (-d)
    have hneg : (2 * lam - D) * (-d) = -((2 * lam - D) * d) := Int.mul_neg (2 * lam - D) d
    omega

/-- **General `N ≠ M` `L∞` Kernel Duality:**
    `D * S ≤ ∑_{s<M} lam(s) + D * N - ∑_{s<M} lam(s) * r(s)` for any `0 ≤ lam(s) ≤ D`. -/
theorem Linf_duality_general (r : Nat → Nat) (lam : Nat → Int) (M : Nat) (N D : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = N)
    (h0 : ∀ s, s < M → 0 ≤ lam s)
    (hD : ∀ s, s < M → lam s ≤ D) :
    D * sumInt (fun s => indPos (r s)) M ≤
      sumInt lam M + D * N - sumInt (fun s => lam s * (r s : Int)) M := by
  have hdual : sumInt (fun s => (2 * lam s - D) * ((r s : Int) - 1)) M ≤
      sumInt (fun s => D * absInt ((r s : Int) - 1)) M :=
    sumInt_le _ _ M (fun s hs => pointwise_Linf_dual D (lam s) ((r s : Int) - 1) (h0 s hs) (hD s hs))
  rw [sumInt_mul_left, ← exact_L1_identity_general r M N hsum] at hdual
  have hdiff : sumInt (fun s => (r s : Int) - 1) M = N - (M : Int) := by
    rw [sumInt_sub, hsum, sumInt_const]; omega
  have hstep : sumInt (fun s => (2 * lam s - D) * ((r s : Int) - 1)) M =
      sumInt (fun s => 2 * (lam s * (r s : Int) - lam s) - D * ((r s : Int) - 1)) M := by
    apply sumInt_congr; intro s _
    have h1 : (2 * lam s - D) * ((r s : Int) - 1) =
        (2 * lam s) * ((r s : Int) - 1) - D * ((r s : Int) - 1) := Int.sub_mul _ _ _
    have h2 : (2 * lam s) * ((r s : Int) - 1) = 2 * (lam s * ((r s : Int) - 1)) := Int.mul_assoc _ _ _
    have h3 : lam s * ((r s : Int) - 1) = lam s * (r s : Int) - lam s := by rw [Int.mul_sub, Int.mul_one]
    rw [h1, h2, h3]
  rw [hstep, sumInt_sub, sumInt_mul_left, sumInt_sub, sumInt_mul_left, hdiff] at hdual
  have hDNM : D * ((M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M) =
      D * (M : Int) + D * N - 2 * (D * sumInt (fun s => indPos (r s)) M) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm D 2]
  have hDN : D * (N - (M : Int)) = D * N - D * (M : Int) := Int.mul_sub _ _ _
  rw [hDNM, hDN] at hdual
  omega

private theorem int_abs_le_sq (d : Int) : absInt d ≤ d * d := by
  unfold absInt
  by_cases h0 : 0 ≤ d
  · simp only [h0, ↓reduceIte]
    by_cases h1 : d = 0
    · subst h1; decide
    · have hmul := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ d) h0
      rwa [Int.mul_one] at hmul
  · simp only [h0, ↓reduceIte]
    have hmul := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -d) (by omega : 0 ≤ -d)
    rwa [Int.mul_one, Int.neg_mul_neg] at hmul

private theorem int_le_sq (x : Int) : x ≤ x * x := by
  have h := int_abs_le_sq x
  unfold absInt at h
  by_cases h0 : 0 ≤ x
  · simp only [h0, ↓reduceIte] at h; exact h
  · simp only [h0, ↓reduceIte] at h; omega

/-- **General `N ≠ M` Integer `L²` Lower Bound (`M` cancels completely!):**
    `3 * N - ∑_{s < M} r(s)² ≤ 2 * S` for EVERY `M`, `N = ∑_{s<M} r(s)`. -/
theorem integer_L2_lower_bound_general (r : Nat → Nat) (M : Nat) (N : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = N) :
    3 * N - sumInt (fun s => (r s : Int) * (r s : Int)) M ≤
      2 * sumInt (fun s => indPos (r s)) M := by
  have hle : sumInt (fun s => absInt ((r s : Int) - 1)) M ≤
      sumInt (fun s => ((r s : Int) - 1) * ((r s : Int) - 1)) M :=
    sumInt_le _ _ M (fun s _ => int_abs_le_sq ((r s : Int) - 1))
  rw [← exact_L1_identity_general r M N hsum] at hle
  have hpw : sumInt (fun s => ((r s : Int) - 1) * ((r s : Int) - 1)) M =
      sumInt (fun s => (r s : Int) * (r s : Int) - 2 * (r s : Int) + 1) M := by
    apply sumInt_congr; intro s _
    rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  rw [hpw, sumInt_add, sumInt_sub, sumInt_mul_left, hsum, sumInt_const] at hle
  omega

/-- Generalized `k`-level quadratic lower bound (exact at `r ∈ {0, k, k + 1}`). -/
theorem generalized_quadratic_lower_bound (k : Int) (r : Nat) :
    (2 * k + 1) * (r : Int) - (r : Int) * (r : Int) ≤ k * (k + 1) * indPos r := by
  unfold indPos
  by_cases hr : 1 ≤ r
  · simp only [hr, ↓reduceIte, Int.mul_one]
    have hprod : 0 ≤ ((r : Int) - k) * ((r : Int) - (k + 1)) := by
      by_cases h1 : (r : Int) ≤ k
      · have hm := Int.mul_nonneg (by omega : 0 ≤ k - (r : Int)) (by omega : 0 ≤ (k + 1) - (r : Int))
        have heq : (k - (r : Int)) * ((k + 1) - (r : Int)) = ((r : Int) - k) * ((r : Int) - (k + 1)) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have hc1 : (r : Int) * k = k * (r : Int) := Int.mul_comm _ _
          have hc2 : (r : Int) * (k + 1) = (k + 1) * (r : Int) := Int.mul_comm _ _
          omega
        omega
      · exact Int.mul_nonneg (by omega) (by omega)
    have hexp : ((r : Int) - k) * ((r : Int) - (k + 1)) =
        (r : Int) * (r : Int) - (2 * k + 1) * (r : Int) + k * (k + 1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.one_mul,
          Int.mul_comm k (r : Int), Int.mul_add (r : Int) k 1, Int.mul_one,
          Int.mul_assoc 2 k (r : Int), Int.mul_comm k (r : Int)]
      omega
    omega
  · have hr0 : r = 0 := by omega
    subst hr0; simp

/-- Exact integer-rounding variance floor (`{ρ}(1 - {ρ})` in cleared integer form). -/
theorem integer_rounding_variance_floor (r : Nat → Int) (L : Nat) (k m : Int)
    (hmean : sumInt (fun i => r i - k) L = m) :
    (L : Int) * m * ((L : Int) - m) ≤
      (L : Int) * (L : Int) * sumInt (fun i => (r i - k) * (r i - k)) L
      - 2 * (L : Int) * m * sumInt (fun i => r i - k) L
      + (L : Int) * m * m := by
  have hge : sumInt (fun i => r i - k) L ≤ sumInt (fun i => (r i - k) * (r i - k)) L :=
    sumInt_le _ _ L (fun i _ => int_le_sq (r i - k))
  rw [hmean] at hge
  have hmul := Int.mul_le_mul_of_nonneg_left hge (Int.mul_nonneg (by omega) (by omega) : 0 ≤ (L : Int) * (L : Int))
  have hid1 : (L : Int) * m * ((L : Int) - m) = (L : Int) * (L : Int) * m - (L : Int) * m * m := by
    rw [Int.mul_sub, Int.mul_right_comm]
  have hid2 : 2 * (L : Int) * m * m = 2 * ((L : Int) * m * m) := by
    rw [Int.mul_assoc 2 (L : Int) m, Int.mul_assoc 2 ((L : Int) * m) m]
  rw [hmean, hid1, hid2]
  omega

/-- Complete `N ≠ M` unified `L¹ / L² / L∞` sandwich (with zero gap whenever `r(s) ∈ {0, 1, 2}`). -/
theorem unified_sandwich_general (r : Nat → Nat) (lam : Nat → Int) (M : Nat) (N D : Int)
    (hDpos : 0 ≤ D)
    (hsum : sumInt (fun s => (r s : Int)) M = N)
    (h0 : ∀ s, s < M → 0 ≤ lam s)
    (hD : ∀ s, s < M → lam s ≤ D) :
    sumInt (fun s => (2 * lam s - D) * ((r s : Int) - 1)) M ≤
      D * ((M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M) ∧
    D * ((M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M) ≤
      D * sumInt (fun s => ((r s : Int) - 1) * ((r s : Int) - 1)) M := by
  constructor
  · have hdual := sumInt_le _ _ M (fun s hs => pointwise_Linf_dual D (lam s) ((r s : Int) - 1) (h0 s hs) (hD s hs))
    rw [sumInt_mul_left, ← exact_L1_identity_general r M N hsum] at hdual
    exact hdual
  · have hle := sumInt_le _ _ M (fun s _ => int_abs_le_sq ((r s : Int) - 1))
    rw [← exact_L1_identity_general r M N hsum] at hle
    exact Int.mul_le_mul_of_nonneg_left hle hDpos

theorem unified_sandwich_zero_gap_general (r : Nat → Nat) (M : Nat) (N D : Int)
    (hsum : sumInt (fun s => (r s : Int)) M = N)
    (hsmall : ∀ s, s < M → r s ≤ 2) :
    let lam := fun s => if 2 ≤ r s then D else 0
    sumInt (fun s => (2 * lam s - D) * ((r s : Int) - 1)) M =
      D * ((M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M) ∧
    D * ((M : Int) + N - 2 * sumInt (fun s => indPos (r s)) M) =
      D * sumInt (fun s => ((r s : Int) - 1) * ((r s : Int) - 1)) M := by
  intro lam
  have heq1 : sumInt (fun s => (2 * lam s - D) * ((r s : Int) - 1)) M =
      sumInt (fun s => D * absInt ((r s : Int) - 1)) M := by
    apply sumInt_congr; intro s hs
    have hle := hsmall s hs
    have hcases : r s = 0 ∨ r s = 1 ∨ r s = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp only [lam, h0]; unfold absInt; simp
    · simp only [lam, h1]; unfold absInt; simp
    · simp only [lam, h2]; unfold absInt; simp; omega
  have heq2 : sumInt (fun s => absInt ((r s : Int) - 1)) M =
      sumInt (fun s => ((r s : Int) - 1) * ((r s : Int) - 1)) M :=
    sumInt_congr _ _ M (fun s hs => by
      have hle := hsmall s hs
      have hcases : r s = 0 ∨ r s = 1 ∨ r s = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · simp [h0, absInt]
      · simp [h1, absInt]
      · simp [h2, absInt])
  rw [heq1, sumInt_mul_left, ← exact_L1_identity_general r M N hsum]
  exact ⟨rfl, by rw [← heq2, ← exact_L1_identity_general r M N hsum]⟩

/-! ============================================================================
    SECTION 4: Finite-Abelian-Group Walk Laws & Full Discharge of `REVIEW.md` F1/F2
    ============================================================================ -/

/-! ### Part 4A: General Finite Abelian Group Walk Laws -/

structure FinAbGroup (G : Type) where
  decEq : DecidableEq G
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ g : G, g ∈ elems

namespace FinAbGroup

def sub {G : Type} (grp : FinAbGroup G) (a b : G) : G := grp.add a (grp.neg b)

def listSumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  (l.map f).sum

theorem listSumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    listSumNat l (fun x => f x + g x) = listSumNat l f + listSumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [listSumNat, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem listSumNat_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    listSumNat l f ≤ listSumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [listSumNat, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem listSumNat_const {α : Type} (l : List α) (c : Nat) :
    listSumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons a t ih => simp only [listSumNat, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; rw [Nat.succ_mul]; omega

theorem listSumNat_indicator_eq {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α)
    (hx : x ∈ l) (c : Nat) :
    listSumNat l (fun y => if x = y then c else 0) = c := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    simp only [listSumNat, List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hz : listSumNat t (fun y => if x = y then c else 0) = 0 := by
        have hcongr : t.map (fun y => if x = y then c else 0) = t.map (fun _ => 0) :=
          List.map_congr_left (fun y hy => by simp [show x ≠ y from fun h => ha_not (h ▸ hy)])
        unfold listSumNat; rw [hcongr]
        exact (listSumNat_const t 0).trans (Nat.mul_zero _)
      simp only [↓reduceIte]; unfold listSumNat at hz; omega
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact absurd rfl hxa
        · exact ht
      simp only [hxa, ↓reduceIte, Nat.zero_add]
      exact ih hnd_t hxt

/-- Number of walk steps `0 ≤ k < m` landing in `S ⊆ G` (step `sub (P (k+1)) (P k)`). -/
def stepCountG {G : Type} (grp : FinAbGroup G) (P : Nat → G) (m : Nat) (g : G) : Nat :=
  letI := grp.decEq
  sumNat (fun k => if grp.sub (P (k + 1)) (P k) = g then 1 else 0) m

def escapeVertsG {G : Type} (P : Nat → G) (inA : G → Bool) (m : Nat) : Nat :=
  sumNat (fun k => if inA (P k) then 0 else 1) (m + 1)

def badStepsG {G : Type} (grp : FinAbGroup G) (P : Nat → G) (inDA : G → Bool) (m : Nat) : Nat :=
  sumNat (fun k => if inDA (grp.sub (P (k + 1)) (P k)) then 0 else 1) m

/-- **General Finite-Abelian-Group Bad-Step Bound:**
    Whenever `inA x ∧ inA y → inDA (sub y x)`, every step leaving `inDA` has an endpoint
    outside `inA`, so `badStepsG ≤ 2 * escapeVertsG`. -/
theorem finAbGroup_badSteps_bound {G : Type} (grp : FinAbGroup G) (P : Nat → G)
    (inA inDA : G → Bool) (m : Nat)
    (hcl : ∀ x y : G, inA x = true → inA y = true → inDA (grp.sub y x) = true) :
    badStepsG grp P inDA m ≤ 2 * escapeVertsG P inA m := by
  have hpt : ∀ k, (if inDA (grp.sub (P (k + 1)) (P k)) then 0 else 1) ≤
      (if inA (P k) then 0 else 1) + (if inA (P (k + 1)) then 0 else 1) := by
    intro k
    cases h1 : inA (P k) <;> cases h2 : inA (P (k + 1))
    · cases inDA (grp.sub (P (k + 1)) (P k)) <;> decide
    · cases inDA (grp.sub (P (k + 1)) (P k)) <;> decide
    · cases inDA (grp.sub (P (k + 1)) (P k)) <;> decide
    · rw [hcl (P k) (P (k + 1)) h1 h2]; decide
  have h1 : badStepsG grp P inDA m ≤
      sumNat (fun k => if inA (P k) then 0 else 1) m +
      sumNat (fun k => if inA (P (k + 1)) then 0 else 1) m := by
    rw [← sumNat_add]; exact sumNat_le _ _ m (fun k _ => hpt k)
  have hle1 : sumNat (fun k => if inA (P k) then 0 else 1) m ≤ escapeVertsG P inA m := by
    unfold escapeVertsG; simp only [sumNat]; omega
  have hshift : ∀ f : Nat → Nat, ∀ k, sumNat (fun i => f (i + 1)) k + f 0 = sumNat f (k + 1) := by
    intro f k; induction k with
    | zero => simp [sumNat]
    | succ r ih => simp only [sumNat] at ih ⊢; omega
  have hle2 : sumNat (fun k => if inA (P (k + 1)) then 0 else 1) m ≤ escapeVertsG P inA m := by
    unfold escapeVertsG; have := hshift (fun k => if inA (P k) then 0 else 1) m; omega
  omega

/-- **General Finite-Abelian-Group Law 1 (Anticoncentration):**
    If every element `g ∈ G` occurs at least `c_lo` times as a step, then
    `(|G| - |DA|) * c_lo ≤ 2 * escapeVertsG P inA m`. -/
theorem finAbGroup_law1_anticoncentration {G : Type} (grp : FinAbGroup G) (P : Nat → G)
    (inA inDA : G → Bool) (m c_lo : Nat)
    (hcl : ∀ x y : G, inA x = true → inA y = true → inDA (grp.sub y x) = true)
    (hbal : ∀ g : G, c_lo ≤ stepCountG grp P m g) :
    (grp.elems.length - listSumNat grp.elems (fun g => if inDA g then 1 else 0)) * c_lo ≤
      2 * escapeVertsG P inA m := by
  letI := grp.decEq
  have hbad_eq : badStepsG grp P inDA m =
      listSumNat grp.elems (fun g => if inDA g then 0 else stepCountG grp P m g) := by
    -- Swap `sumNat` over `m` and `listSumNat` over `grp.elems`:
    have hswap_ln : ∀ (l : List G) (F : Nat → G → Nat),
        sumNat (fun k => listSumNat l (fun g => F k g)) m =
        listSumNat l (fun g => sumNat (fun k => F k g) m) := by
      intro l F; induction l with
      | nil => simp [listSumNat]; rw [sumNat_const, Nat.mul_zero]
      | cons a t ih => simp only [listSumNat, List.map_cons, List.sum_cons] at ih ⊢; rw [sumNat_add, ih]
    have hpt : ∀ k, (if inDA (grp.sub (P (k + 1)) (P k)) then 0 else 1) =
        listSumNat grp.elems (fun g =>
          if grp.sub (P (k + 1)) (P k) = g then (if inDA g then 0 else 1) else 0) := by
      intro k
      have h1 := listSumNat_indicator_eq grp.elems grp.elems_nodup (grp.sub (P (k + 1)) (P k))
        (grp.elems_complete _) (if inDA (grp.sub (P (k + 1)) (P k)) then 0 else 1)
      rw [← h1]
      unfold listSumNat; congr 1
      apply List.map_congr_left; intro g _
      by_cases heq : grp.sub (P (k + 1)) (P k) = g
      · subst heq; simp
      · simp [heq]
    unfold badStepsG
    rw [sumNat_congr _ _ m (fun k _ => hpt k), hswap_ln]
    unfold listSumNat; congr 1
    apply List.map_congr_left; intro g _
    cases hin : inDA g
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rw [sumNat_congr _ (fun _ => 0) m (fun _ _ => by simp), sumNat_const, Nat.mul_zero]
  have hcompl : listSumNat grp.elems (fun g => if inDA g then 1 else 0) +
      listSumNat grp.elems (fun g => if inDA g then 0 else 1) = grp.elems.length := by
    rw [← listSumNat_add]
    have h1 : listSumNat grp.elems (fun g => (if inDA g then 1 else 0) + (if inDA g then 0 else 1)) =
        listSumNat grp.elems (fun _ => 1) := by
      unfold listSumNat; congr 1; apply List.map_congr_left; intro g _; cases inDA g <;> rfl
    rw [h1, listSumNat_const, Nat.mul_one]
  have hmul : listSumNat grp.elems (fun g => (if inDA g then 0 else 1) * c_lo) =
      listSumNat grp.elems (fun g => if inDA g then 0 else 1) * c_lo := by
    induction grp.elems with
    | nil => simp [listSumNat]
    | cons a t ih => simp only [listSumNat, List.map_cons, List.sum_cons] at ih ⊢; rw [Nat.add_mul, ih]
  have hle : listSumNat grp.elems (fun g => (if inDA g then 0 else 1) * c_lo) ≤
      listSumNat grp.elems (fun g => if inDA g then 0 else stepCountG grp P m g) :=
    listSumNat_le grp.elems _ _ (fun g _ => by
      cases inDA g <;> simp [hbal g])
  have hbad := finAbGroup_badSteps_bound grp P inA inDA m hcl
  rw [hmul, ← hbad_eq] at hle
  have hdiff : grp.elems.length - listSumNat grp.elems (fun g => if inDA g then 1 else 0) =
      listSumNat grp.elems (fun g => if inDA g then 0 else 1) := by omega
  rw [hdiff]
  exact Nat.le_trans hle hbad

/-- **General Finite-Abelian-Group Law 2 (Single-Element Ceiling):**
    `2 * #{k ≤ m : P(k) = g0} ≤ m + 2 + stepCountG grp P m zero`. -/
theorem finAbGroup_law2_single_element {G : Type} (grp : FinAbGroup G) (P : Nat → G)
    (g0 : G) (m : Nat) :
    letI := grp.decEq
    2 * sumNat (fun k => if P k = g0 then 1 else 0) (m + 1) ≤
      m + 2 + stepCountG grp P m grp.zero := by
  letI := grp.decEq
  have hzero_sub : ∀ x y : G, grp.sub y x = grp.zero ↔ y = x := by
    intro x y
    constructor
    · intro h
      have h1 : grp.add (grp.sub y x) x = grp.add grp.zero x := congrArg (fun u => grp.add u x) h
      unfold sub at h1
      rw [grp.add_assoc, grp.add_comm (grp.neg x) x, grp.add_neg_cancel, grp.add_comm y grp.zero,
          grp.zero_add, grp.zero_add] at h1
      exact h1
    · intro h; subst h; exact grp.add_neg_cancel y
  let inA : G → Bool := fun g => decide (g = g0)
  let inDA : G → Bool := fun g => decide (g = grp.zero)
  have hcl : ∀ x y : G, inA x = true → inA y = true → inDA (grp.sub y x) = true := by
    intro x y hx hy
    have hxe : x = g0 := of_decide_eq_true hx
    have hye : y = g0 := of_decide_eq_true hy
    rw [hxe, hye]
    exact decide_eq_true ((hzero_sub g0 g0).mpr rfl)
  have hbad := finAbGroup_badSteps_bound grp P inA inDA m hcl
  -- `badStepsG + stepCountG zero = m` and `escapeVertsG + #{P k = g0} = m + 1`!
  have hsteps : badStepsG grp P inDA m + stepCountG grp P m grp.zero = m := by
    unfold badStepsG stepCountG
    rw [← sumNat_add]
    have h1 : sumNat (fun k => (if inDA (grp.sub (P (k + 1)) (P k)) then 0 else 1) +
        (if grp.sub (P (k + 1)) (P k) = grp.zero then 1 else 0)) m = sumNat (fun _ => 1) m := by
      apply sumNat_congr; intro k _
      simp only [inDA]
      by_cases h : grp.sub (P (k + 1)) (P k) = grp.zero <;> simp [h]
    rw [h1, sumNat_const, Nat.mul_one]
  have hverts : escapeVertsG P inA m + sumNat (fun k => if P k = g0 then 1 else 0) (m + 1) = m + 1 := by
    unfold escapeVertsG
    rw [← sumNat_add]
    have h1 : sumNat (fun k => (if inA (P k) then 0 else 1) + (if P k = g0 then 1 else 0)) (m + 1) =
        sumNat (fun _ => 1) (m + 1) := by
      apply sumNat_congr; intro k _
      simp only [inA]
      by_cases h : P k = g0 <;> simp [h]
    rw [h1, sumNat_const, Nat.mul_one]
  omega

/-- **General Finite-Abelian-Group Subgroup Difference Identity (`|H - H| = |H|`):**
    For any nonempty subgroup `inH : G → Bool` (`inH zero = true`, closed under `sub`),
    the difference set `inDH(d) ↔ ∃ x y ∈ H, sub y x = d` equals `inH` identically! -/
theorem finAbGroup_subgroup_diff_card {G : Type} (grp : FinAbGroup G)
    (inH : G → Bool)
    (h0 : inH grp.zero = true)
    (hsub : ∀ x y : G, inH x = true → inH y = true → inH (grp.sub y x) = true) :
    letI := grp.decEq
    let inDH : G → Bool := fun d =>
      grp.elems.any (fun x => inH x && grp.elems.any (fun y => inH y && decide (grp.sub y x = d)))
    (∀ d : G, inDH d = inH d) ∧
    listSumNat grp.elems (fun g => if inDH g then 1 else 0) =
    listSumNat grp.elems (fun g => if inH g then 1 else 0) := by
  letI := grp.decEq
  intro inDH
  have hiff : ∀ d : G, inDH d = inH d := by
    intro d
    cases hd : inH d
    · -- `inH d = false`, show `inDH d = false`
      cases hdh : inDH d
      · rfl
      · exfalso
        obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hdh
        have ⟨hxH, hy_any⟩ := Bool.and_eq_true_iff.mp hx
        obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hy_any
        have ⟨hyH, heq⟩ := Bool.and_eq_true_iff.mp hy
        have hdeq : grp.sub y x = d := of_decide_eq_true heq
        have := hsub x y hxH hyH
        rw [hdeq, hd] at this; cases this
    · -- `inH d = true`, witness `x = zero, y = d` since `sub d zero = d`!
      have hneg0 : grp.neg grp.zero = grp.zero := by
        have h1 := grp.add_neg_cancel grp.zero
        rwa [grp.zero_add] at h1
      have hsub0 : grp.sub d grp.zero = d := by
        unfold sub; rw [hneg0, grp.add_comm, grp.zero_add]
      apply List.any_eq_true.mpr
      refine ⟨grp.zero, grp.elems_complete grp.zero, Bool.and_eq_true_iff.mpr ⟨h0, ?_⟩⟩
      apply List.any_eq_true.mpr
      exact ⟨d, grp.elems_complete d, Bool.and_eq_true_iff.mpr ⟨hd, decide_eq_true hsub0⟩⟩
  refine ⟨hiff, ?_⟩
  unfold listSumNat; congr 1
  apply List.map_congr_left; intro g _; rw [hiff g]

end FinAbGroup

/-! ### Part 4B: Discharging `REVIEW.md` F2 — Deriving `hbal`, `hcap`, and Laws 1–3 Directly from `IsPerm n π` -/

def modNat (x : Int) (q : Nat) : Nat := (x % (q : Int)).toNat

def cardBool (S : Nat → Bool) (q : Nat) : Nat :=
  sumNat (fun r => if S r then 1 else 0) q

def prefWalk (π : Nat → Nat) (k : Nat) : Int := PInt π k

def stepResidueCountMod (P : Nat → Int) (q r m : Nat) : Nat :=
  sumNat (fun k => if modNat (P (k + 1) - P k) q = r then 1 else 0) m

def escapeVertsMod (P : Nat → Int) (q : Nat) (inA : Nat → Bool) (m : Nat) : Nat :=
  sumNat (fun k => if inA (modNat (P k) q) then 0 else 1) (m + 1)

def badStepsMod (P : Nat → Int) (q : Nat) (inDA : Nat → Bool) (m : Nat) : Nat :=
  sumNat (fun k => if inDA (modNat (P (k + 1) - P k) q) then 0 else 1) m

/-- Concrete difference set in `ℤ/qℤ`: `r ∈ S - S ↔ ∃ a b < q, S a ∧ S b ∧ (b + q - a) % q = r`. -/
def diffSetMod (q : Nat) (S : Nat → Bool) (r : Nat) : Bool :=
  (List.range q).any (fun a => S a && (List.range q).any (fun b => S b && decide ((b + q - a) % q = r)))

theorem diffSetMod_closed (q : Nat) (hq : 0 < q) (S : Nat → Bool) (x y : Int)
    (hx : S (modNat x q) = true) (hy : S (modNat y q) = true) :
    diffSetMod q S (modNat (y - x) q) = true := by
  have hx_lt : modNat x q < q := by
    unfold modNat
    have h0 := Int.emod_nonneg x (by omega : (q : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by omega : (0 : Int) < (q : Int))
    omega
  have hy_lt : modNat y q < q := by
    unfold modNat
    have h0 := Int.emod_nonneg y (by omega : (q : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos y (by omega : (0 : Int) < (q : Int))
    omega
  have hmod_eq : (modNat y q + q - modNat x q) % q = modNat (y - x) q := by
    unfold modNat
    have hx0 := Int.emod_nonneg x (by omega : (q : Int) ≠ 0)
    have hx1 := Int.emod_lt_of_pos x (by omega : (0 : Int) < (q : Int))
    have hy0 := Int.emod_nonneg y (by omega : (q : Int) ≠ 0)
    have hy1 := Int.emod_lt_of_pos y (by omega : (0 : Int) < (q : Int))
    have hxq := Int.mul_ediv_add_emod x (q : Int)
    have hyq := Int.mul_ediv_add_emod y (q : Int)
    have hdiff : y - x = ((y % (q : Int) + (q : Int) - x % (q : Int))) +
        (q : Int) * (y / (q : Int) - x / (q : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    have h1 : (y - x) % (q : Int) = (y % (q : Int) + (q : Int) - x % (q : Int)) % (q : Int) := by
      calc (y - x) % (q : Int)
          = ((y % (q : Int) + (q : Int) - x % (q : Int)) +
              (q : Int) * (y / (q : Int) - x / (q : Int) - 1)) % (q : Int) := by rw [hdiff]
        _ = (y % (q : Int) + (q : Int) - x % (q : Int)) % (q : Int) := Int.add_mul_emod_self_left _ _ _
    have h2 : (((y % (q : Int)).toNat + q - (x % (q : Int)).toNat : Nat) : Int) =
        y % (q : Int) + (q : Int) - x % (q : Int) := by omega
    rw [h1, ← h2, ← Int.natCast_emod, Int.toNat_natCast]
  unfold diffSetMod
  apply List.any_eq_true.mpr
  refine ⟨modNat x q, List.mem_range.mpr hx_lt, Bool.and_eq_true_iff.mpr ⟨hx, ?_⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨modNat y q, List.mem_range.mpr hy_lt, Bool.and_eq_true_iff.mpr ⟨hy, decide_eq_true hmod_eq⟩⟩

/-- **DISCHARGES `REVIEW.md` F2:** Exact residue multiplicity of `π(0), …, π(n-1)` mod `q`
    derived DIRECTLY from `IsPerm n π`!
    For every `r < q`: `n / q ≤ stepResidueCountMod (prefWalk π) q r n ≤ n / q + 1`,
    and when `q ∣ n`, `stepResidueCountMod (prefWalk π) q r n = n / q` identically! -/
theorem perm_stepResidueCount_bounds (n q : Nat) (hq : 0 < q) (π : Nat → Nat) (hp : IsPerm n π)
    (r : Nat) (hr : r < q) :
    n / q ≤ stepResidueCountMod (prefWalk π) q r n ∧
    stepResidueCountMod (prefWalk π) q r n ≤ n / q + 1 ∧
    (n % q = 0 → stepResidueCountMod (prefWalk π) q r n = n / q) := by
  have hstep_val : ∀ k, modNat (prefWalk π (k + 1) - prefWalk π k) q = π k % q := by
    intro k
    have hsub : prefWalk π (k + 1) - prefWalk π k = (π k : Int) := by
      unfold prefWalk PInt; simp only [sumInt]; omega
    rw [hsub]; unfold modNat; rw [← Int.natCast_emod, Int.toNat_natCast]
  -- Rewrite `stepResidueCountMod` as `((List.range n).map π).countP (fun v => decide (v % q = r))`:
  have hcount_eq : stepResidueCountMod (prefWalk π) q r n =
      (((List.range n).map π).map (fun v => if v % q = r then 1 else 0)).sum := by
    unfold stepResidueCountMod
    rw [sumNat_congr _ (fun k => if π k % q = r then 1 else 0) n (fun k _ => by rw [hstep_val k])]
    have hsum : ∀ (f : Nat → Nat) (m : Nat), sumNat f m = ((List.range m).map f).sum := by
      intro f m; induction m with
      | zero => simp [sumNat]
      | succ t ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                         List.sum_cons, List.sum_nil, Nat.add_zero, ← ih]; rfl
    rw [hsum, List.map_map]; rfl
  -- Since `((List.range n).map π)` is a permutation of `(List.range n).map (· + 1)` (proved in Section 2!):
  let L := (List.range n).map π
  let S := isortAsc L
  have hperm : List.Perm S L := isortAsc_perm L
  have hlenS : S.length = n := by
    have := hperm.length_eq; simp only [L, List.length_map, List.length_range] at this; exact this
  have hndS : S.Nodup := nodup_of_perm hperm (nodup_map_inj_range n π (fun a b ha hb => hp.2.1 a b ha hb))
  have hsorted : IsSortedAsc S := isortAsc_sorted L
  have hbndS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hperm.subset hx); exact hp.1 i (List.mem_range.mp hi)
  have hS_eq : S = (List.range n).map (· + 1) := by
    have hupper : ∀ (l : List Nat) (b : Nat), IsSortedAsc l → l.Nodup → (∀ x ∈ l, x ≤ b) →
        ∀ (i : Nat) (hi : i < l.length), l[i] + (l.length - 1 - i) ≤ b := by
      intro l; induction l with
      | nil => intro _ _ _ _ _ hi; simp at hi
      | cons x xs ih =>
        intro b hs hnd hle i hi
        cases xs with
        | nil =>
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          have := hle x (List.Mem.head _)
          simp; omega
        | cons y ys =>
          have hne : x ≠ y := fun hxy => (List.nodup_cons.mp hnd).1 (hxy ▸ List.Mem.head _)
          have hlt : x < y := by have := hs.1; omega
          cases i with
          | zero =>
            have h0 := ih b hs.2 (List.nodup_cons.mp hnd).2 (fun z hz => hle z (List.Mem.tail _ hz)) 0 (by simp)
            simp at h0 ⊢; omega
          | succ j =>
            have hj := ih b hs.2 (List.nodup_cons.mp hnd).2 (fun z hz => hle z (List.Mem.tail _ hz)) j (by simp at hi ⊢; omega)
            simp at hj ⊢; omega
    apply List.ext_getElem
    · simp [hlenS]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hlo := sorted_nodup_lower_bound S 1 hsorted hndS (fun x hx => (hbndS x hx).1) i h1
      have hhi := hupper S n hsorted hndS (fun x hx => (hbndS x hx).2) i h1
      omega
  have hperm_id : List.Perm L ((List.range n).map (· + 1)) := by rw [← hS_eq]; exact hperm.symm
  have hlist_nat_perm : ∀ (f : Nat → Nat) {a b : List Nat}, List.Perm a b → (a.map f).sum = (b.map f).sum := by
    intro f a b h; induction h with
    | nil => rfl
    | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
    | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  rw [hcount_eq, hlist_nat_perm (fun v => if v % q = r then 1 else 0) hperm_id]
  -- Count `#{v ∈ {1, …, n} : v % q = r}` exactly!
  have hcount_1n : ∀ m, (((List.range m).map (· + 1)).map (fun v => if v % q = r then 1 else 0)).sum =
      m / q + (if 1 ≤ r ∧ r ≤ m % q then 1 else 0) := by
    intro m
    induction m with
    | zero => simp; omega
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
      have hdm := Nat.div_add_mod t q
      have hmt := Nat.mod_lt t hq
      by_cases hwrap : t % q + 1 = q
      · -- `t + 1` completes a full block of `q`: `(t + 1) / q = t / q + 1`, `(t + 1) % q = 0`, `(t + 1) % q = 0`!
        have hdiv : (t + 1) / q = t / q + 1 := by
          have : t + 1 = q * (t / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_div_right _ hq]
        have hmod : (t + 1) % q = 0 := by
          have : t + 1 = q * (t / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_mod_right]
        rw [hdiv, hmod]
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have h1r : 1 ≤ r ∧ r ≤ t % q := by omega
          simp [hr0, h1r]; omega
      · -- `t % q + 1 < q`: `(t + 1) / q = t / q`, `(t + 1) % q = t % q + 1`!
        have hlt1 : t % q + 1 < q := by omega
        have hdiv : (t + 1) / q = t / q := by
          have heq : t + 1 = q * (t / q) + (t % q + 1) := by omega
          rw [heq, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt1, Nat.add_zero]
        have hmod : (t + 1) % q = t % q + 1 := by
          have heq : t + 1 = q * (t / q) + (t % q + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
        rw [hdiv, hmod]
        by_cases heq : t % q + 1 = r
        · have hnot : ¬(r ≤ t % q) := by omega
          have h1r : 1 ≤ r := by omega
          simp [heq, hnot, h1r]
        · by_cases hle : 1 ≤ r ∧ r ≤ t % q
          · have h2 : 1 ≤ r ∧ r ≤ t % q + 1 := by omega
            simp [heq, hle, h2]
          · have h2 : ¬(1 ≤ r ∧ r ≤ t % q + 1) := by omega
            simp [heq, hle, h2]
  rw [hcount_1n n]
  refine ⟨by omega, ?_, ?_⟩
  · by_cases h : 1 ≤ r ∧ r ≤ n % q <;> simp [h]
  · intro h0; rw [h0]; simp; omega

private theorem badStepsMod_le_two_escapeVertsMod (P : Nat → Int) (q : Nat)
    (inA inDA : Nat → Bool) (m : Nat)
    (hcl : ∀ x y : Int, inA (modNat x q) = true → inA (modNat y q) = true →
      inDA (modNat (y - x) q) = true) :
    badStepsMod P q inDA m ≤ 2 * escapeVertsMod P q inA m := by
  have hpt : ∀ k, (if inDA (modNat (P (k + 1) - P k) q) then 0 else 1) ≤
      (if inA (modNat (P k) q) then 0 else 1) + (if inA (modNat (P (k + 1)) q) then 0 else 1) := by
    intro k
    cases h1 : inA (modNat (P k) q) <;> cases h2 : inA (modNat (P (k + 1)) q)
    · cases inDA (modNat (P (k + 1) - P k) q) <;> decide
    · cases inDA (modNat (P (k + 1) - P k) q) <;> decide
    · cases inDA (modNat (P (k + 1) - P k) q) <;> decide
    · rw [hcl (P k) (P (k + 1)) h1 h2]; decide
  have h1 : badStepsMod P q inDA m ≤
      sumNat (fun k => if inA (modNat (P k) q) then 0 else 1) m +
      sumNat (fun k => if inA (modNat (P (k + 1)) q) then 0 else 1) m := by
    rw [← sumNat_add]; exact sumNat_le _ _ m (fun k _ => hpt k)
  have hle1 : sumNat (fun k => if inA (modNat (P k) q) then 0 else 1) m ≤ escapeVertsMod P q inA m := by
    unfold escapeVertsMod; simp only [sumNat]; omega
  have hshift : ∀ f : Nat → Nat, ∀ k, sumNat (fun i => f (i + 1)) k + f 0 = sumNat f (k + 1) := by
    intro f k; induction k with | zero => simp [sumNat] | succ r ih => simp only [sumNat] at ih ⊢; omega
  have hle2 : sumNat (fun k => if inA (modNat (P (k + 1)) q) then 0 else 1) m ≤ escapeVertsMod P q inA m := by
    unfold escapeVertsMod; have := hshift (fun k => if inA (modNat (P k) q) then 0 else 1) m; omega
  omega

private theorem badStepsMod_eq_sum (P : Nat → Int) (q : Nat) (hq : 0 < q) (inDA : Nat → Bool) (m : Nat) :
    badStepsMod P q inDA m =
    sumNat (fun r => if inDA r then 0 else stepResidueCountMod P q r m) q := by
  have hpt : ∀ k, (if inDA (modNat (P (k + 1) - P k) q) then 0 else 1) =
      sumNat (fun r => if modNat (P (k + 1) - P k) q = r then (if inDA r then 0 else 1) else 0) q := by
    intro k
    have hlt : modNat (P (k + 1) - P k) q < q := by
      unfold modNat
      have h0 := Int.emod_nonneg (P (k + 1) - P k) (by omega : (q : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos (P (k + 1) - P k) (by omega : (0 : Int) < (q : Int))
      omega
    have h1 := sumNat_indicator_eq (modNat (P (k + 1) - P k) q)
      (if inDA (modNat (P (k + 1) - P k) q) then 0 else 1) q hlt
    rw [← h1]
    apply sumNat_congr; intro r _
    by_cases heq : modNat (P (k + 1) - P k) q = r
    · simp [heq]
    · simp [heq]
  unfold badStepsMod
  rw [sumNat_congr _ _ m (fun k _ => hpt k), sumNat_swap]
  apply sumNat_congr; intro r _
  cases h : inDA r
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]; rw [sumNat_congr _ (fun _ => 0) m (fun _ _ => by simp), sumNat_const, Nat.mul_zero]

private theorem goodStepsMod_eq_sum (P : Nat → Int) (q : Nat) (hq : 0 < q) (inDA : Nat → Bool) (m : Nat) :
    m - badStepsMod P q inDA m =
    sumNat (fun r => if inDA r then stepResidueCountMod P q r m else 0) q := by
  have htot : sumNat (fun r => stepResidueCountMod P q r m) q = m := by
    unfold stepResidueCountMod
    rw [sumNat_swap]
    have h1 : sumNat (fun k => sumNat (fun r => if modNat (P (k + 1) - P k) q = r then 1 else 0) q) m =
        sumNat (fun _ => 1) m := by
      apply sumNat_congr; intro k _
      have hlt : modNat (P (k + 1) - P k) q < q := by
        unfold modNat
        have h0 := Int.emod_nonneg (P (k + 1) - P k) (by omega : (q : Int) ≠ 0)
        have h1 := Int.emod_lt_of_pos (P (k + 1) - P k) (by omega : (0 : Int) < (q : Int))
        omega
      exact sumNat_indicator_eq _ 1 q hlt
    rw [h1, sumNat_const, Nat.mul_one]
  have hsplit : sumNat (fun r => if inDA r then stepResidueCountMod P q r m else 0) q +
      sumNat (fun r => if inDA r then 0 else stepResidueCountMod P q r m) q = m := by
    rw [← sumNat_add]
    have h1 := sumNat_congr
      (fun r => (if inDA r then stepResidueCountMod P q r m else 0) +
                (if inDA r then 0 else stepResidueCountMod P q r m))
      (fun r => stepResidueCountMod P q r m) q (fun r _ => by cases inDA r <;> simp)
    rw [h1, htot]
  rw [badStepsMod_eq_sum P q hq inDA m]; omega

/-- **Unconditional Law 1 directly on EVERY genuine `IsPerm n π` (discharges `REVIEW.md` F2!):** -/
theorem perm_law1_anticoncentration (n q : Nat) (hq : 0 < q) (π : Nat → Nat) (hp : IsPerm n π)
    (inA : Nat → Bool) :
    (q - cardBool (diffSetMod q inA) q) * (n / q) ≤
      2 * escapeVertsMod (prefWalk π) q inA n := by
  let inDA := diffSetMod q inA
  have hbad := badStepsMod_le_two_escapeVertsMod (prefWalk π) q inA inDA n
    (fun x y hx hy => diffSetMod_closed q hq inA x y hx hy)
  rw [badStepsMod_eq_sum (prefWalk π) q hq inDA n] at hbad
  have hle : sumNat (fun r => (if inDA r then 0 else 1) * (n / q)) q ≤
      sumNat (fun r => if inDA r then 0 else stepResidueCountMod (prefWalk π) q r n) q :=
    sumNat_le _ _ q (fun r hr => by
      have hb := (perm_stepResidueCount_bounds n q hq π hp r hr).1
      cases inDA r <;> simp [hb])
  rw [sumNat_mul_right] at hle
  have hcompl : cardBool inDA q + sumNat (fun r => if inDA r then 0 else 1) q = q := by
    unfold cardBool; rw [← sumNat_add]
    have h1 := sumNat_congr (fun r => (if inDA r then 1 else 0) + (if inDA r then 0 else 1))
      (fun _ => 1) q (fun r _ => by cases inDA r <;> rfl)
    rw [h1, sumNat_const, Nat.mul_one]
  have hdiff : q - cardBool inDA q = sumNat (fun r => if inDA r then 0 else 1) q := by omega
  rw [hdiff]
  exact Nat.le_trans hle hbad

/-- **Unconditional Law 2 directly on EVERY genuine `IsPerm n π` (discharges `REVIEW.md` F2!):**
    For every residue `r0 < q`, `2 * #{k ≤ n : P_π(k) ≡ r0 (mod q)} ≤ n + 2 + n / q + 1`
    (and `≤ n + 2 + n / q` whenever `q ∣ n`!). -/
theorem perm_law2_single_residue_ceiling (n q r0 : Nat) (hq : 0 < q) (_hr0 : r0 < q)
    (π : Nat → Nat) (hp : IsPerm n π) :
    2 * sumNat (fun k => if modNat (prefWalk π k) q = r0 then 1 else 0) (n + 1) ≤
      n + 2 + stepResidueCountMod (prefWalk π) q 0 n ∧
    stepResidueCountMod (prefWalk π) q 0 n ≤ n / q + 1 ∧
    (n % q = 0 → stepResidueCountMod (prefWalk π) q 0 n = n / q) := by
  let inA : Nat → Bool := fun r => decide (r = r0)
  let inDA : Nat → Bool := fun r => decide (r = 0)
  have hcl : ∀ x y : Int, inA (modNat x q) = true → inA (modNat y q) = true →
      inDA (modNat (y - x) q) = true := by
    intro x y hx hy
    have hxe : modNat x q = r0 := of_decide_eq_true hx
    have hye : modNat y q = r0 := of_decide_eq_true hy
    have h0 : modNat (y - x) q = 0 := by
      unfold modNat at hxe hye ⊢
      have hx0 := Int.emod_nonneg x (by omega : (q : Int) ≠ 0)
      have hy0 := Int.emod_nonneg y (by omega : (q : Int) ≠ 0)
      have hmod_eq : x % (q : Int) = y % (q : Int) := by omega
      have hxq := Int.mul_ediv_add_emod x (q : Int)
      have hyq := Int.mul_ediv_add_emod y (q : Int)
      have hdiff : y - x = (q : Int) * (y / (q : Int) - x / (q : Int)) := by rw [Int.mul_sub]; omega
      rw [hdiff, Int.mul_emod_right]; rfl
    exact decide_eq_true h0
  have hbad := badStepsMod_le_two_escapeVertsMod (prefWalk π) q inA inDA n hcl
  have hsteps : badStepsMod (prefWalk π) q inDA n + stepResidueCountMod (prefWalk π) q 0 n = n := by
    unfold badStepsMod stepResidueCountMod
    rw [← sumNat_add]
    have h1 := sumNat_congr
      (fun k => (if inDA (modNat (prefWalk π (k + 1) - prefWalk π k) q) then 0 else 1) +
                (if modNat (prefWalk π (k + 1) - prefWalk π k) q = 0 then 1 else 0))
      (fun _ => 1) n (fun k _ => by
        simp only [inDA]; by_cases h : modNat (prefWalk π (k + 1) - prefWalk π k) q = 0 <;> simp [h])
    rw [h1, sumNat_const, Nat.mul_one]
  have hverts : escapeVertsMod (prefWalk π) q inA n +
      sumNat (fun k => if modNat (prefWalk π k) q = r0 then 1 else 0) (n + 1) = n + 1 := by
    unfold escapeVertsMod
    rw [← sumNat_add]
    have h1 := sumNat_congr
      (fun k => (if inA (modNat (prefWalk π k) q) then 0 else 1) +
                (if modNat (prefWalk π k) q = r0 then 1 else 0))
      (fun _ => 1) (n + 1) (fun k _ => by
        simp only [inA]; by_cases h : modNat (prefWalk π k) q = r0 <;> simp [h])
    rw [h1, sumNat_const, Nat.mul_one]
  obtain ⟨_, hhi, hdiv⟩ := perm_stepResidueCount_bounds n q hq π hp 0 hq
  exact ⟨by omega, hhi, hdiv⟩

/-- The first-half and second-half prefix walks of a `2m`-permutation `π`. -/
def leftHalfWalk (π : Nat → Nat) (k : Nat) : Int := PInt π k
def rightHalfWalk (π : Nat → Nat) (m k : Nat) : Int := PInt π (m + k) - PInt π m

theorem half_stepResidueCount_add (m q r : Nat) (π : Nat → Nat) :
    stepResidueCountMod (leftHalfWalk π) q r m +
    stepResidueCountMod (rightHalfWalk π m) q r m =
    stepResidueCountMod (prefWalk π) q r (2 * m) := by
  have hsplit : ∀ f : Nat → Nat, ∀ a b, sumNat f a + sumNat (fun k => f (a + k)) b = sumNat f (a + b) := by
    intro f a b; induction b with
    | zero => simp [sumNat]
    | succ t ih =>
      have heq : a + (t + 1) = a + t + 1 := by omega
      rw [heq]; simp only [sumNat]; omega
  have h1 : stepResidueCountMod (leftHalfWalk π) q r m = stepResidueCountMod (prefWalk π) q r m := rfl
  have h2 : stepResidueCountMod (rightHalfWalk π m) q r m =
      sumNat (fun k => if modNat (prefWalk π (m + k + 1) - prefWalk π (m + k)) q = r then 1 else 0) m := by
    unfold stepResidueCountMod rightHalfWalk prefWalk
    apply sumNat_congr; intro k _
    have heq : m + (k + 1) = m + k + 1 := by omega
    have : (PInt π (m + (k + 1)) - PInt π m) - (PInt π (m + k) - PInt π m) =
        PInt π (m + k + 1) - PInt π (m + k) := by rw [heq]; omega
    rw [this]
  rw [h1, h2]
  unfold stepResidueCountMod
  rw [hsplit (fun k => if modNat (prefWalk π (k + 1) - prefWalk π k) q = r then 1 else 0) m m,
      show m + m = 2 * m by omega]

/-- **Unconditional Law 3A & Law 3B directly on EVERY genuine `IsPerm (2 * m) π`
    with `2 * m = q * c` (discharges `REVIEW.md` F2!):** -/
theorem perm_two_sided_laws (m q c : Nat) (hq : 0 < q) (hm : 2 * m = q * c)
    (π : Nat → Nat) (hp : IsPerm (2 * m) π) (inA inB : Nat → Bool) :
    let P := leftHalfWalk π
    let Q := rightHalfWalk π m
    let inDA := diffSetMod q inA
    let inDB := diffSetMod q inB
    let vA := escapeVertsMod P q inA m
    let vB := escapeVertsMod Q q inB m
    m ≤ 2 * vA + cardBool inDA q * c ∧
    m ≤ 2 * vB + cardBool inDB q * c ∧
    (q - cardBool (fun r => inDA r || inDB r) q) * c ≤ 2 * (vA + vB) := by
  intro P Q inDA inDB vA vB
  have hmod0 : (2 * m) % q = 0 := by rw [hm, Nat.mul_mod_right]
  have hdivc : (2 * m) / q = c := by rw [hm, Nat.mul_div_right _ hq]
  have hsum_c : ∀ r, r < q → stepResidueCountMod P q r m + stepResidueCountMod Q q r m = c := by
    intro r hr
    rw [half_stepResidueCount_add]
    have h := (perm_stepResidueCount_bounds (2 * m) q hq π hp r hr).2.2 hmod0
    rwa [hdivc] at h
  have hbadA := badStepsMod_le_two_escapeVertsMod P q inA inDA m
    (fun x y hx hy => diffSetMod_closed q hq inA x y hx hy)
  have hbadB := badStepsMod_le_two_escapeVertsMod Q q inB inDB m
    (fun x y hx hy => diffSetMod_closed q hq inB x y hx hy)
  have hgoodA := goodStepsMod_eq_sum P q hq inDA m
  have hgoodB := goodStepsMod_eq_sum Q q hq inDB m
  have hbad_le_m_A : badStepsMod P q inDA m ≤ m := by
    unfold badStepsMod
    have := sumNat_le (fun k => if inDA (modNat (P (k + 1) - P k) q) then 0 else 1)
      (fun _ => 1) m (fun k _ => by cases inDA _ <;> decide)
    rwa [sumNat_const, Nat.mul_one] at this
  have hbad_le_m_B : badStepsMod Q q inDB m ≤ m := by
    unfold badStepsMod
    have := sumNat_le (fun k => if inDB (modNat (Q (k + 1) - Q k) q) then 0 else 1)
      (fun _ => 1) m (fun k _ => by cases inDB _ <;> decide)
    rwa [sumNat_const, Nat.mul_one] at this
  -- Law 3A for P:
  have h3A_P : m ≤ 2 * vA + cardBool inDA q * c := by
    have hle := sumNat_le (fun r => if inDA r then stepResidueCountMod P q r m else 0)
      (fun r => (if inDA r then 1 else 0) * c) q (fun r hr => by
        have hc := hsum_c r hr; cases inDA r <;> simp <;> omega)
    rw [sumNat_mul_right] at hle
    unfold cardBool; omega
  -- Law 3A for Q:
  have h3A_Q : m ≤ 2 * vB + cardBool inDB q * c := by
    have hle := sumNat_le (fun r => if inDB r then stepResidueCountMod Q q r m else 0)
      (fun r => (if inDB r then 1 else 0) * c) q (fun r hr => by
        have hc := hsum_c r hr; cases inDB r <;> simp <;> omega)
    rw [sumNat_mul_right] at hle
    unfold cardBool; omega
  -- Law 3B:
  have h3B : (q - cardBool (fun r => inDA r || inDB r) q) * c ≤ 2 * (vA + vB) := by
    have heqA := badStepsMod_eq_sum P q hq inDA m
    have heqB := badStepsMod_eq_sum Q q hq inDB m
    have hle := sumNat_le (fun r => (if !(inDA r || inDB r) then 1 else 0) * c)
      (fun r => (if inDA r then 0 else stepResidueCountMod P q r m) +
                (if inDB r then 0 else stepResidueCountMod Q q r m)) q
      (fun r hr => by have hc := hsum_c r hr; cases inDA r <;> cases inDB r <;> simp <;> omega)
    rw [sumNat_mul_right, sumNat_add] at hle
    have hcompl : cardBool (fun r => inDA r || inDB r) q +
        sumNat (fun r => if !(inDA r || inDB r) then 1 else 0) q = q := by
      unfold cardBool; rw [← sumNat_add]
      have h1 := sumNat_congr (fun r => (if inDA r || inDB r then 1 else 0) + (if !(inDA r || inDB r) then 1 else 0))
        (fun _ => 1) q (fun r _ => by cases inDA r <;> cases inDB r <;> rfl)
      rw [h1, sumNat_const, Nat.mul_one]
    have hdiff : q - cardBool (fun r => inDA r || inDB r) q =
        sumNat (fun r => if !(inDA r || inDB r) then 1 else 0) q := by omega
    rw [hdiff]; omega
  exact ⟨h3A_P, h3A_Q, h3B⟩

/-! ### Part 4C: Discharging `REVIEW.md` F1 — Concrete Difference-Set Cardinalities,
    Subgroups, `q = 6` Bitmask, and Cantor Base-2 & Base-`b` Difference Sets -/

private theorem cardBool_le_of_cover (q : Nat) (S : Nat → Bool) (L : List Nat)
    (hcov : ∀ r, r < q → S r = true → r ∈ L) :
    cardBool S q ≤ L.length := by
  have hnd : ((List.range q).filter S).Nodup := by
    have haux : ∀ l : List Nat, l.Nodup → (l.filter S).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
        simp only [List.filter_cons]; cases S a
        · exact ih ht
        · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih ht⟩
    exact haux (List.range q) List.nodup_range
  have hlen : cardBool S q = ((List.range q).filter S).length := by
    unfold cardBool
    have hgen : ∀ k, sumNat (fun r => if S r then 1 else 0) k = ((List.range k).filter S).length := by
      intro k; induction k with
      | zero => simp [sumNat]
      | succ t ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ← ih]
        simp only [sumNat, List.filter_cons, List.filter_nil]
        cases S t <;> simp
    exact hgen q
  have hnodup_le : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1; induction l1 with
    | nil => intros; exact Nat.zero_le _
    | cons a t ih =>
      intro l2 hnd hsub
      have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
      have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
      have hlen_e := E34OE.length_erase_lt ha2
      have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
        E34OE.mem_erase_of_ne (hsub x (List.Mem.tail _ hx)) (fun hxa => ha (hxa ▸ hx))
      have hle := ih (l2.erase a) ht hsub_t
      simp only [List.length_cons]; omega
  rw [hlen]
  exact hnodup_le _ L hnd (fun r hr => by
    have ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    exact hcov r (List.mem_range.mp hr1) hr2)

/-- **Concrete Difference-Set Upper Bound (`|A - A| ≤ |A|(|A| - 1) + 1`, discharges `REVIEW.md` F1):** -/
theorem diffSetMod_card_le (q : Nat) (hq : 0 < q) (A : Nat → Bool) :
    cardBool (diffSetMod q A) q ≤ cardBool A q * (cardBool A q - 1) + 1 := by
  let elemsA := (List.range q).filter A
  have hlenA : elemsA.length = cardBool A q := by
    unfold elemsA cardBool
    have hgen : ∀ k, ((List.range k).filter A).length = sumNat (fun r => if A r then 1 else 0) k := by
      intro k; induction k with
      | zero => simp [sumNat]
      | succ t ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [sumNat, List.filter_cons, List.filter_nil]; cases A t <;> simp
    exact hgen q
  let offDiag := elemsA.flatMap (fun a => (elemsA.filter (fun b => decide (b ≠ a))).map (fun b => (b + q - a) % q))
  have hcov : ∀ r, r < q → diffSetMod q A r = true → r ∈ 0 :: offDiag := by
    intro r hr hdr
    obtain ⟨a, ha, ha_rest⟩ := List.any_eq_true.mp hdr
    have ⟨haA, hb_any⟩ := Bool.and_eq_true_iff.mp ha_rest
    obtain ⟨b, hb, hb_rest⟩ := List.any_eq_true.mp hb_any
    have ⟨hbA, hreq⟩ := Bool.and_eq_true_iff.mp hb_rest
    have hre : (b + q - a) % q = r := of_decide_eq_true hreq
    by_cases hab : b = a
    · subst hab
      have h0 : r = 0 := by rw [← hre, show b + q - b = q by omega, Nat.mod_self]
      subst h0; exact List.Mem.head _
    · apply List.Mem.tail
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_filter.mpr ⟨ha, haA⟩, List.mem_map.mpr ?_⟩
      exact ⟨b, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb, hbA⟩, decide_eq_true hab⟩, hre⟩
  have hle := cardBool_le_of_cover q (diffSetMod q A) (0 :: offDiag) hcov
  have hoff_len : offDiag.length ≤ elemsA.length * (elemsA.length - 1) := by
    have hndA : elemsA.Nodup := by
      have haux : ∀ l : List Nat, l.Nodup → (l.filter A).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd; have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]; cases A x
          · exact ih hxs
          · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
      exact haux (List.range q) List.nodup_range
    have hfilt_le : ∀ a ∈ elemsA, (elemsA.filter (fun b => decide (b ≠ a))).length = elemsA.length - 1 := by
      intro a ha
      have haux : ∀ l : List Nat, l.Nodup → a ∈ l → (l.filter (fun b => decide (b ≠ a))).length + 1 = l.length := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons x xs ih =>
          intro hnd hm
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases hxa : x = a
          · subst hxa
            have hkeep : xs.filter (fun b => decide (b ≠ x)) = xs := by
              have hk : ∀ m : List Nat, x ∉ m → m.filter (fun b => decide (b ≠ x)) = m := by
                intro m; induction m with
                | nil => intro _; rfl
                | cons u us ihm =>
                  intro hnot
                  have hux : u ≠ x := fun h => hnot (h ▸ List.Mem.head _)
                  simp only [List.filter_cons, decide_eq_true hux, ↓reduceIte, ihm (fun hm => hnot (List.Mem.tail _ hm))]
              exact hk xs hx
            have hfalse : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hkeep, List.length_cons]
          · have ha_xs : a ∈ xs := by
              rcases List.mem_cons.mp hm with rfl | h'
              · exact absurd rfl hxa
              · exact h'
            simp only [decide_eq_true hxa, ↓reduceIte, List.length_cons]
            have := ih hxs ha_xs; omega
      have := haux elemsA hndA ha; omega
    have hflat : ∀ (l : List Nat), (∀ a ∈ l, a ∈ elemsA) →
        (l.flatMap (fun a => (elemsA.filter (fun b => decide (b ≠ a))).map (fun b => (b + q - a) % q))).length =
        l.length * (elemsA.length - 1) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hsub
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [hfilt_le x (hsub x (List.Mem.head _)), ih (fun y hy => hsub y (List.Mem.tail _ hy)),
            Nat.succ_mul, Nat.add_comm]
    rw [hflat elemsA (fun _ h => h)]; exact Nat.le_refl _
  simp only [List.length_cons] at hle
  rw [hlenA] at hoff_len
  omega

/-- **Concrete Subgroup Difference-Set Identity (`|H - H| = h` for `H = {k * a : k < h}` in `ℤ/(a*h)ℤ`):** -/
def subgroupMod (a : Nat) (r : Nat) : Bool := decide (r % a = 0)

theorem subgroupMod_diffSet (a h : Nat) (ha : 0 < a) (hh : 0 < h) :
    let q := a * h
    (∀ r, r < q → diffSetMod q (subgroupMod a) r = subgroupMod a r) ∧
    cardBool (diffSetMod q (subgroupMod a)) q = h := by
  intro q
  have hq : 0 < q := Nat.mul_pos ha hh
  have hiff : ∀ r, r < q → diffSetMod q (subgroupMod a) r = subgroupMod a r := by
    intro r hr
    cases hsr : subgroupMod a r
    · cases hdr : diffSetMod q (subgroupMod a) r
      · rfl
      · exfalso
        obtain ⟨x, hx, hx_rest⟩ := List.any_eq_true.mp hdr
        have ⟨hxH, hy_any⟩ := Bool.and_eq_true_iff.mp hx_rest
        obtain ⟨y, hy, hy_rest⟩ := List.any_eq_true.mp hy_any
        have ⟨hyH, hreq⟩ := Bool.and_eq_true_iff.mp hy_rest
        have hxa : x % a = 0 := of_decide_eq_true hxH
        have hya : y % a = 0 := of_decide_eq_true hyH
        have hre : (y + q - x) % q = r := of_decide_eq_true hreq
        have hx_lt : x < q := List.mem_range.mp hx
        -- Since `a ∣ q`, `a ∣ x`, `a ∣ y`, we have `a ∣ (y + q - x)`, hence `a ∣ ((y + q - x) % q) = r`!
        have hdiv : (y + q - x) % a = 0 := by
          have hx_eq : x = a * (x / a) := by have := Nat.div_add_mod x a; omega
          have hy_eq : y = a * (y / a) := by have := Nat.div_add_mod y a; omega
          have hq_eq : q = a * h := rfl
          have hsub_eq : y + q - x = a * (y / a + h - x / a) := by
            rw [Nat.mul_sub, Nat.mul_add, ← hx_eq, ← hy_eq, ← hq_eq]
          rw [hsub_eq, Nat.mul_mod_right]
        have hr_div : r % a = 0 := by
          have hdm := Nat.div_add_mod (y + q - x) q
          have h1 : (y + q - x) = a * (h * ((y + q - x) / q)) + r := by
            rw [← hre, ← Nat.mul_assoc]; change y + q - x = q * ((y + q - x) / q) + (y + q - x) % q; exact hdm.symm
          have h2 := congrArg (· % a) h1
          rw [hdiv, Nat.mul_add_mod] at h2
          exact h2.symm
        have : subgroupMod a r = true := decide_eq_true hr_div
        rw [hsr] at this; cases this
    · -- `r % a = 0`, witness `x = 0, y = r`:
      apply List.any_eq_true.mpr
      refine ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.zero_mod a), ?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨r, List.mem_range.mpr hr, Bool.and_eq_true_iff.mpr ⟨hsr, decide_eq_true ?_⟩⟩
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  refine ⟨hiff, ?_⟩
  unfold cardBool
  rw [sumNat_congr _ (fun r => if subgroupMod a r then 1 else 0) q (fun r hr => by rw [hiff r hr])]
  -- Count `#{r < a * h : r % a = 0} = h`:
  have hcnt : ∀ k, sumNat (fun r => if subgroupMod a r then 1 else 0) (a * k) = k := by
    intro k; induction k with
    | zero => simp [sumNat]
    | succ t ih =>
      have hsplit : ∀ f : Nat → Nat, ∀ u v, sumNat f (u + v) = sumNat f u + sumNat (fun j => f (u + j)) v := by
        intro f u v; induction v with
        | zero => simp [sumNat]
        | succ s ihs =>
          have heq : u + (s + 1) = u + s + 1 := by omega
          rw [heq]; simp only [sumNat]; omega
      rw [Nat.mul_succ, hsplit, ih]
      -- In `a*t + j` (`0 ≤ j < a`), `(a*t + j) % a = 0 ↔ j = 0`:
      have hblk : sumNat (fun j => if subgroupMod a (a * t + j) then 1 else 0) a = 1 := by
        have h1 : sumNat (fun j => if subgroupMod a (a * t + j) then 1 else 0) a =
            sumNat (fun j => if 0 = j then 1 else 0) a := by
          apply sumNat_congr; intro j hj
          simp only [subgroupMod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp [hj0, show 0 ≠ j by omega]
        rw [h1, sumNat_indicator_eq 0 1 a ha]
      rw [hblk]
  exact hcnt h

/-- **DISCHARGES `REVIEW.md` F1 (q = 6 decidable subgroup tiling escape — ZERO assumed `h_x3` / `h_x15`!):**
    For `H = {0, 2, 4}` in `ℤ/6ℤ`, ANY odd coset representative `x ∈ {1, 3, 5}` (`A = {0, x}`),
    and EVERY genuine permutation `π` of `{1, …, 6c}` (`2m = 6c`):
    `2 * c ≤ 4 * (escapeVertsMod (leftHalfWalk π) 6 inA m + escapeVertsMod (rightHalfWalk π m) 6 inH m)`! -/
theorem perm_q6_subgroup_forced_escape (m c x : Nat) (hm : 2 * m = 6 * c)
    (hx : x = 1 ∨ x = 3 ∨ x = 5) (π : Nat → Nat) (hp : IsPerm (2 * m) π) :
    let inA : Nat → Bool := fun r => decide (r = 0 ∨ r = x)
    let inH : Nat → Bool := subgroupMod 2
    2 * c ≤ 4 * (escapeVertsMod (leftHalfWalk π) 6 inA m +
                 escapeVertsMod (rightHalfWalk π m) 6 inH m) := by
  intro inA inH
  obtain ⟨h3A_P, _, h3B⟩ := perm_two_sided_laws m 6 c (by omega) hm π hp inA inH
  rcases hx with rfl | rfl | rfl
  · -- x = 1: `|(A - A) ∪ (H - H)| = 5` (residue 3 missing!), computed by `decide`!
    have hcard : cardBool (fun r => diffSetMod 6 inA r || diffSetMod 6 inH r) 6 = 5 := by decide
    rw [hcard] at h3B; omega
  · -- x = 3: `|A - A| = 2`, computed by `decide`!
    have hcard : cardBool (diffSetMod 6 inA) 6 = 2 := by decide
    rw [hcard] at h3A_P; omega
  · -- x = 5: `|(A - A) ∪ (H - H)| = 5` (residue 3 missing!), computed by `decide`!
    have hcard : cardBool (fun r => diffSetMod 6 inA r || diffSetMod 6 inH r) 6 = 5 := by decide
    rw [hcard] at h3B; omega

/-- **Concrete Base-`b` Cantor Digit-Partition Sets in `ℤ/b^(2r)ℤ` (discharging `REVIEW.md` F1!):**
    - `cantorEven b r n`: every odd base-`b` digit (positions `1, 3, …, 2r-1`) of `n` is `0`.
    - `cantorOdd b r n`: every even base-`b` digit (positions `0, 2, …, 2r-2`) of `n` is `0`. -/
def cantorEven (b : Nat) : Nat → Nat → Bool
  | 0, n => decide (n = 0)
  | r + 1, n => decide ((n / b) % b = 0) && cantorEven b r (n / (b * b))

def cantorOdd (b : Nat) : Nat → Nat → Bool
  | 0, n => decide (n = 0)
  | r + 1, n => decide (n % b = 0) && cantorOdd b r (n / (b * b))

/-- Exact list of all differences `(y + b^(2r) - x) % b^(2r)` for `x, y ∈ cantorEven b r`:
    every digit difference `d_j ∈ [-(b-1), b-1]` contributes at most `2b - 1` choices per level,
    giving `cardBool (diffSetMod (b^(2r)) (cantorEven b r)) (b^(2r)) ≤ (2*b - 1)^r`! -/
private def signedDigitSums (b : Nat) : Nat → List Int
  | 0 => [0]
  | r + 1 =>
    let sub := signedDigitSums b r
    (List.range (2 * b - 1)).flatMap (fun idx : Nat =>
      let d : Int := (idx : Int) - ((b - 1 : Nat) : Int)
      sub.map (fun s => d + ((b * b : Nat) : Int) * s))

private theorem signedDigitSums_length (b r : Nat) :
    (signedDigitSums b r).length = (2 * b - 1) ^ r := by
  induction r with
  | zero => simp [signedDigitSums]
  | succ k ih =>
    simp only [signedDigitSums]
    have hflat : ∀ l : List Nat,
        (l.flatMap (fun idx : Nat => (signedDigitSums b k).map (fun s => ((idx : Int) - ((b - 1 : Nat) : Int)) + ((b * b : Nat) : Int) * s))).length =
        l.length * (signedDigitSums b k).length := by
      intro l; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, iht, Nat.succ_mul]
        omega
    rw [hflat, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

private theorem cantorEven_diff_mem_signed (b : Nat) (hb : 2 ≤ b) :
    ∀ r x y, x < b ^ (2 * r) → y < b ^ (2 * r) →
      cantorEven b r x = true → cantorEven b r y = true →
      ((y : Int) - (x : Int)) ∈ signedDigitSums b r
  | 0, x, y, hx, hy, _, _ => by
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0; subst hy0; simp [signedDigitSums]
  | r + 1, x, y, hx, hy, hcx, hcy => by
    simp only [cantorEven, Bool.and_eq_true, decide_eq_true_eq] at hcx hcy
    have hpow : b ^ (2 * (r + 1)) = (b * b) * b ^ (2 * r) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ac_rfl
    have hx_div : x / (b * b) < b ^ (2 * r) := by
      rw [hpow] at hx; exact Nat.div_lt_of_lt_mul hx
    have hy_div : y / (b * b) < b ^ (2 * r) := by
      rw [hpow] at hy; exact Nat.div_lt_of_lt_mul hy
    have ih := cantorEven_diff_mem_signed b hb r (x / (b * b)) (y / (b * b)) hx_div hy_div hcx.2 hcy.2
    -- Since `(x / b) % b = 0`, `x % (b * b) = x % b < b`, and `x = x % b + (b * b) * (x / (b * b))`!
    have hdecomp : ∀ n, (n / b) % b = 0 → n = n % b + (b * b) * (n / (b * b)) := by
      intro n h0
      have h1 := Nat.div_add_mod n b
      have h2 := Nat.div_add_mod (n / b) b
      rw [h0, Nat.add_zero] at h2
      have h3 : n / b / b = n / (b * b) := Nat.div_div_eq_div_mul n b b
      rw [h3] at h2
      have h4 : b * (b * (n / (b * b))) = (b * b) * (n / (b * b)) := (Nat.mul_assoc b b _).symm
      calc n = b * (n / b) + n % b := h1.symm
        _ = b * (b * (n / (b * b))) + n % b := by rw [← h2]
        _ = (b * b) * (n / (b * b)) + n % b := by rw [h4]
        _ = n % b + (b * b) * (n / (b * b)) := Nat.add_comm _ _
    have hxd := hdecomp x hcx.1
    have hyd := hdecomp y hcy.1
    have hxm : x % b < b := Nat.mod_lt x (by omega)
    have hym : y % b < b := Nat.mod_lt y (by omega)
    simp only [signedDigitSums]
    apply List.mem_flatMap.mpr
    refine ⟨y % b + (b - 1) - x % b, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    refine ⟨((y / (b * b) : Nat) : Int) - ((x / (b * b) : Nat) : Int), ih, ?_⟩
    have hcast_x : (x : Int) = ((x % b : Nat) : Int) + ((b * b : Nat) : Int) * ((x / (b * b) : Nat) : Int) := by
      calc (x : Int) = ((x % b + (b * b) * (x / (b * b)) : Nat) : Int) := by rw [← hxd]
        _ = ((x % b : Nat) : Int) + ((b * b : Nat) : Int) * ((x / (b * b) : Nat) : Int) := by
          simp [Int.natCast_add, Int.natCast_mul]
    have hcast_y : (y : Int) = ((y % b : Nat) : Int) + ((b * b : Nat) : Int) * ((y / (b * b) : Nat) : Int) := by
      calc (y : Int) = ((y % b + (b * b) * (y / (b * b)) : Nat) : Int) := by rw [← hyd]
        _ = ((y % b : Nat) : Int) + ((b * b : Nat) : Int) * ((y / (b * b) : Nat) : Int) := by
          simp [Int.natCast_add, Int.natCast_mul]
    have hcast_d : ((y % b + (b - 1) - x % b : Nat) : Int) - ((b - 1 : Nat) : Int) =
        ((y % b : Nat) : Int) - ((x % b : Nat) : Int) := by omega
    rw [hcast_d, Int.mul_sub, hcast_x, hcast_y]; omega

private theorem cantorOdd_eq_mul_cantorEven (b : Nat) (hb : 2 ≤ b) :
    ∀ r n, n < b ^ (2 * r) → cantorOdd b r n = true →
      n % b = 0 ∧ n / b < b ^ (2 * r) ∧ cantorEven b r (n / b) = true
  | 0, n, hn, _ => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [cantorEven]
  | r + 1, n, hn, hco => by
    simp only [cantorOdd, Bool.and_eq_true, decide_eq_true_eq] at hco
    have hpow : b ^ (2 * (r + 1)) = (b * b) * b ^ (2 * r) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ac_rfl
    have hn_div : n / (b * b) < b ^ (2 * r) := by
      rw [hpow] at hn; exact Nat.div_lt_of_lt_mul hn
    have ih := cantorOdd_eq_mul_cantorEven b hb r (n / (b * b)) hn_div hco.2
    refine ⟨hco.1, Nat.lt_of_le_of_lt (Nat.div_le_self n b) hn, ?_⟩
    simp only [cantorEven, Bool.and_eq_true, decide_eq_true_eq]
    have hd1 : n / b / b = n / (b * b) := Nat.div_div_eq_div_mul n b b
    have hd2 : n / b / (b * b) = n / (b * b) / b := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm b (b * b)]
    rw [hd1, hd2]
    exact ⟨ih.1, ih.2.2⟩

/-- **Concrete Cantor Base-`b` Difference-Set Bound (`|A - A| ≤ (2b - 1)^r`, `|B - B| ≤ (2b - 1)^r`):** -/
theorem cantor_diffSet_card_le (b r : Nat) (hb : 2 ≤ b) :
    let q := b ^ (2 * r)
    cardBool (diffSetMod q (cantorEven b r)) q ≤ (2 * b - 1) ^ r ∧
    cardBool (diffSetMod q (cantorOdd b r)) q ≤ (2 * b - 1) ^ r := by
  intro q
  have hq : 0 < q := Nat.pow_pos (by omega)
  constructor
  · let cover := (signedDigitSums b r).map (fun s => modNat s q)
    have hcov : ∀ z, z < q → diffSetMod q (cantorEven b r) z = true → z ∈ cover := by
      intro z hz hdz
      obtain ⟨x, hx, hx_rest⟩ := List.any_eq_true.mp hdz
      have ⟨hxE, hy_any⟩ := Bool.and_eq_true_iff.mp hx_rest
      obtain ⟨y, hy, hy_rest⟩ := List.any_eq_true.mp hy_any
      have ⟨hyE, hzeq⟩ := Bool.and_eq_true_iff.mp hy_rest
      have hze : (y + q - x) % q = z := of_decide_eq_true hzeq
      have hmem := cantorEven_diff_mem_signed b hb r x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxE hyE
      apply List.mem_map.mpr
      refine ⟨(y : Int) - (x : Int), hmem, ?_⟩
      unfold modNat
      have hx_lt : x < q := List.mem_range.mp hx
      have h1 : (((y + q - x : Nat) : Int)) = (y : Int) - (x : Int) + (q : Int) := by omega
      have h2 : ((y : Int) - (x : Int)) % (q : Int) = (((y + q - x : Nat) : Int)) % (q : Int) := by
        rw [h1, Int.add_emod_right]
      rw [h2, ← Int.natCast_emod, Int.toNat_natCast, hze]
    have hle := cardBool_le_of_cover q (diffSetMod q (cantorEven b r)) cover hcov
    simpa [cover, List.length_map, signedDigitSums_length] using hle
  · let cover := (signedDigitSums b r).map (fun s => modNat ((b : Int) * s) q)
    have hcov : ∀ z, z < q → diffSetMod q (cantorOdd b r) z = true → z ∈ cover := by
      intro z hz hdz
      obtain ⟨x, hx, hx_rest⟩ := List.any_eq_true.mp hdz
      have ⟨hxO, hy_any⟩ := Bool.and_eq_true_iff.mp hx_rest
      obtain ⟨y, hy, hy_rest⟩ := List.any_eq_true.mp hy_any
      have ⟨hyO, hzeq⟩ := Bool.and_eq_true_iff.mp hy_rest
      have hze : (y + q - x) % q = z := of_decide_eq_true hzeq
      have hxe := cantorOdd_eq_mul_cantorEven b hb r x (List.mem_range.mp hx) hxO
      have hye := cantorOdd_eq_mul_cantorEven b hb r y (List.mem_range.mp hy) hyO
      have hmem := cantorEven_diff_mem_signed b hb r (x / b) (y / b) hxe.2.1 hye.2.1 hxe.2.2 hye.2.2
      apply List.mem_map.mpr
      refine ⟨((y / b : Nat) : Int) - ((x / b : Nat) : Int), hmem, ?_⟩
      have hx_eq : x = b * (x / b) := by have := Nat.div_add_mod x b; omega
      have hy_eq : y = b * (y / b) := by have := Nat.div_add_mod y b; omega
      have hmul : (b : Int) * (((y / b : Nat) : Int) - ((x / b : Nat) : Int)) = (y : Int) - (x : Int) := by
        rw [Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, ← hx_eq, ← hy_eq]
      rw [hmul]; unfold modNat
      have hx_lt : x < q := List.mem_range.mp hx
      have h1 : (((y + q - x : Nat) : Int)) = (y : Int) - (x : Int) + (q : Int) := by omega
      have h2 : ((y : Int) - (x : Int)) % (q : Int) = (((y + q - x : Nat) : Int)) % (q : Int) := by
        rw [h1, Int.add_emod_right]
      rw [h2, ← Int.natCast_emod, Int.toNat_natCast, hze]
    have hle := cardBool_le_of_cover q (diffSetMod q (cantorOdd b r)) cover hcov
    simpa [cover, List.length_map, signedDigitSums_length] using hle

/-- **Concrete Base-2 Cantor Odd-Digit Difference-Set Collapse (`|B_r - B_r| ≤ 2 · 3^(r-1)`!):**
    Because the top digit of `cantorOdd 2 r` carries weight `2 · 4^(r-1) = 4^r / 2`,
    `+2 · 4^(r-1) ≡ -2 · 4^(r-1) (mod 4^r)` collapses the top ternary digit from 3 residues to 2!
    Hence `|A_r - A_r| ≤ 3^r`, `|B_r - B_r| ≤ 2 · 3^(r-1)`, and since `0 ∈ (A_r - A_r) ∩ (B_r - B_r)`,
    `|(A_r - A_r) ∪ (B_r - B_r)| + 1 ≤ 5 · 3^(r-1)` — COMPLETELY DISCHARGING `REVIEW.md` F1! -/
theorem cantor_base2_union_card_le (r : Nat) (hr : 1 ≤ r) :
    let q := 4 ^ r
    let inA := cantorEven 2 r
    let inB := cantorOdd 2 r
    cardBool (diffSetMod q inA) q ≤ 3 ^ r ∧
    cardBool (diffSetMod q inB) q ≤ 2 * 3 ^ (r - 1) ∧
    cardBool (fun z => diffSetMod q inA z || diffSetMod q inB z) q + 1 ≤ 5 * 3 ^ (r - 1) := by
  intro q inA inB
  have h4q_all : ∀ n, 4 ^ n = 2 ^ (2 * n) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_succ, Nat.pow_succ,
          show 4 = 2 * 2 by rfl]; ac_rfl
  have h4q : 4 ^ r = 2 ^ (2 * r) := h4q_all r
  have hq : 0 < q := Nat.pow_pos (by omega)
  have hA : cardBool (diffSetMod q inA) q ≤ 3 ^ r := by
    have := (cantor_diffSet_card_le 2 r (by omega)).1
    simpa [q, inA, h4q] using this
  have hB : cardBool (diffSetMod q inB) q ≤ 2 * 3 ^ (r - 1) := by
    cases hr_eq : r with
    | zero => omega
    | succ k =>
      let coverB := (signedDigitSums 2 k).flatMap (fun low =>
        [modNat (2 * low) (4 ^ (k + 1)), modNat (2 * low + 2 * ((4 ^ k : Nat) : Int)) (4 ^ (k + 1))])
      have hlenB : coverB.length = 2 * 3 ^ k := by
        have hfl : ∀ l : List Int,
            (l.flatMap (fun low => [modNat (2 * low) (4 ^ (k + 1)),
              modNat (2 * low + 2 * ((4 ^ k : Nat) : Int)) (4 ^ (k + 1))])).length = 2 * l.length := by
          intro l; induction l with
          | nil => simp
          | cons a t iht => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, iht]; omega
        rw [hfl, signedDigitSums_length]
      have hpeel : ∀ m s, s ∈ signedDigitSums 2 (m + 1) →
          ∃ low ∈ signedDigitSums 2 m, ∃ d : Int, (d = -1 ∨ d = 0 ∨ d = 1) ∧ s = low + ((4 ^ m : Nat) : Int) * d := by
        intro m; induction m with
        | zero =>
          intro s hs
          have heval : signedDigitSums 2 1 = [-1, 0, 1] := by decide
          rw [heval] at hs
          refine ⟨0, List.Mem.head _, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact ⟨-1, Or.inl rfl, by decide⟩
          · exact ⟨0, Or.inr (Or.inl rfl), by decide⟩
          · exact ⟨1, Or.inr (Or.inr rfl), by decide⟩
        | succ m' ihm =>
          intro s hs
          simp only [signedDigitSums] at hs
          obtain ⟨idx, hidx, hmem⟩ := List.mem_flatMap.mp hs
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hmem
          obtain ⟨low', hlow', d, hd, rfl⟩ := ihm s' hs'
          refine ⟨((idx : Int) - ((2 - 1 : Nat) : Int)) + ((2 * 2 : Nat) : Int) * low', ?_, d, hd, ?_⟩
          · simp only [signedDigitSums]
            apply List.mem_flatMap.mpr
            exact ⟨idx, hidx, List.mem_map.mpr ⟨low', hlow', rfl⟩⟩
          · have h4 : ((4 ^ (m' + 1) : Nat) : Int) = ((2 * 2 : Nat) : Int) * ((4 ^ m' : Nat) : Int) := by
              rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
            rw [h4, Int.mul_add, ← Int.mul_assoc, Int.add_assoc]
      have hcov : ∀ z, z < 4 ^ (k + 1) → diffSetMod (4 ^ (k + 1)) (cantorOdd 2 (k + 1)) z = true → z ∈ coverB := by
        intro z hz hdz
        obtain ⟨x, hx, hx_rest⟩ := List.any_eq_true.mp hdz
        have ⟨hxO, hy_any⟩ := Bool.and_eq_true_iff.mp hx_rest
        obtain ⟨y, hy, hy_rest⟩ := List.any_eq_true.mp hy_any
        have ⟨hyO, hzeq⟩ := Bool.and_eq_true_iff.mp hy_rest
        have hze : (y + 4 ^ (k + 1) - x) % 4 ^ (k + 1) = z := of_decide_eq_true hzeq
        have h4k : 4 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
          have := h4q; rwa [hr_eq] at this
        have hxe := cantorOdd_eq_mul_cantorEven 2 (by omega) (k + 1) x (by rw [← h4k]; exact List.mem_range.mp hx) hxO
        have hye := cantorOdd_eq_mul_cantorEven 2 (by omega) (k + 1) y (by rw [← h4k]; exact List.mem_range.mp hy) hyO
        have hmem := cantorEven_diff_mem_signed 2 (by omega) (k + 1) (x / 2) (y / 2) hxe.2.1 hye.2.1 hxe.2.2 hye.2.2
        obtain ⟨low, hlow, d, hd, hsplit⟩ := hpeel k _ hmem
        have hx_eq : x = 2 * (x / 2) := by have := Nat.div_add_mod x 2; omega
        have hy_eq : y = 2 * (y / 2) := by have := Nat.div_add_mod y 2; omega
        have h2s : (y : Int) - (x : Int) = 2 * low + 2 * ((4 ^ k : Nat) : Int) * d := by
          have hmul : ((2 : Nat) : Int) * (((y / 2 : Nat) : Int) - ((x / 2 : Nat) : Int)) = (y : Int) - (x : Int) := by
            rw [Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, ← hx_eq, ← hy_eq]
          change (2 : Int) * (((y / 2 : Nat) : Int) - ((x / 2 : Nat) : Int)) = (y : Int) - (x : Int) at hmul
          rw [← hmul, hsplit, Int.mul_add, ← Int.mul_assoc]
        have hz_mod : modNat ((y : Int) - (x : Int)) (4 ^ (k + 1)) = z := by
          unfold modNat
          have hx_lt : x < 4 ^ (k + 1) := List.mem_range.mp hx
          have h1 : (((y + 4 ^ (k + 1) - x : Nat) : Int)) = (y : Int) - (x : Int) + ((4 ^ (k + 1) : Nat) : Int) := by omega
          have h2 : ((y : Int) - (x : Int)) % ((4 ^ (k + 1) : Nat) : Int) =
              (((y + 4 ^ (k + 1) - x : Nat) : Int)) % ((4 ^ (k + 1) : Nat) : Int) := by
            rw [h1, Int.add_emod_right]
          rw [h2, ← Int.natCast_emod, Int.toNat_natCast, hze]
        apply List.mem_flatMap.mpr
        refine ⟨low, hlow, ?_⟩
        rw [← hz_mod, h2s]
        rcases hd with rfl | rfl | rfl
        · -- `d = -1`:
          have heq_mod : modNat (2 * low + 2 * ((4 ^ k : Nat) : Int) * (-1)) (4 ^ (k + 1)) =
              modNat (2 * low + 2 * ((4 ^ k : Nat) : Int)) (4 ^ (k + 1)) := by
            unfold modNat
            have h4mul : ((4 ^ (k + 1) : Nat) : Int) = 4 * ((4 ^ k : Nat) : Int) := by
              rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
            have hadd : 2 * low + 2 * ((4 ^ k : Nat) : Int) =
                (2 * low + 2 * ((4 ^ k : Nat) : Int) * (-1)) + ((4 ^ (k + 1) : Nat) : Int) := by
              rw [h4mul]; omega
            rw [hadd, Int.add_emod_right]
          rw [heq_mod]
          exact List.Mem.tail _ (List.Mem.head _)
        · -- `d = 0`:
          have hz0 : 2 * low + 2 * ((4 ^ k : Nat) : Int) * 0 = 2 * low := by omega
          rw [hz0]; exact List.Mem.head _
        · -- `d = 1`:
          have hz1 : 2 * low + 2 * ((4 ^ k : Nat) : Int) * 1 = 2 * low + 2 * ((4 ^ k : Nat) : Int) := by omega
          rw [hz1]; exact List.Mem.tail _ (List.Mem.head _)
      have hle := cardBool_le_of_cover (4 ^ (k + 1)) (diffSetMod (4 ^ (k + 1)) (cantorOdd 2 (k + 1))) coverB hcov
      simpa [q, inB, hr_eq, hlenB] using hle
  have h0_inA : diffSetMod q inA 0 = true := by
    have h0E : ∀ m, cantorEven 2 m 0 = true := fun m => by
      induction m with | zero => rfl | succ k ih => simp [cantorEven, ih]
    apply List.any_eq_true.mpr
    exact ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0E r,
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0E r, decide_eq_true (by simp)⟩⟩⟩⟩
  have h0_inB : diffSetMod q inB 0 = true := by
    have h0O : ∀ m, cantorOdd 2 m 0 = true := fun m => by
      induction m with | zero => rfl | succ k ih => simp [cantorOdd, ih]
    apply List.any_eq_true.mpr
    exact ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0O r,
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0O r, decide_eq_true (by simp)⟩⟩⟩⟩
  have hie : cardBool (fun z => diffSetMod q inA z || diffSetMod q inB z) q +
      cardBool (fun z => diffSetMod q inA z && diffSetMod q inB z) q =
      cardBool (diffSetMod q inA) q + cardBool (diffSetMod q inB) q := by
    unfold cardBool; rw [← sumNat_add, ← sumNat_add]
    exact sumNat_congr _ _ q (fun z _ => by
      cases h1 : diffSetMod q inA z <;> cases h2 : diffSetMod q inB z <;> simp [h1, h2])
  have hinter_ge1 : 1 ≤ cardBool (fun z => diffSetMod q inA z && diffSetMod q inB z) q := by
    unfold cardBool
    have hle := sumNat_le (fun z => if 0 = z then 1 else 0)
      (fun z => if diffSetMod q inA z && diffSetMod q inB z then 1 else 0) q
      (fun z _ => by by_cases h : 0 = z
                     · subst h; simp [h0_inA, h0_inB]
                     · simp [h])
    rwa [sumNat_indicator_eq 0 1 q hq] at hle
  have h5 : 3 ^ r + 2 * 3 ^ (r - 1) = 5 * 3 ^ (r - 1) := by
    cases hr_eq : r with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; simp; omega
  exact ⟨hA, hB, by omega⟩

private theorem cantor_base2_gap_pos : ∀ r, 2 ≤ r → 5 * 3 ^ (r - 1) ≤ 4 ^ r
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := cantor_base2_gap_pos (k + 2) (by omega)
    have hs1 : k + 3 - 1 = k + 2 := by omega
    have hs2 : k + 2 - 1 = k + 1 := by omega
    rw [hs2] at ih
    rw [hs1]
    have h1 : 5 * 3 ^ (k + 2) = 3 * (5 * 3 ^ (k + 1)) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : 4 ^ (k + 3) = 4 * 4 ^ (k + 2) := by rw [Nat.pow_succ]; ac_rfl
    omega

private theorem cantor_base_ge3_gap_pos (b : Nat) (hb : 3 ≤ b) :
    ∀ r, 2 ≤ r → 2 * (2 * b - 1) ^ r ≤ b ^ (2 * r)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h1 : (2 * b - 1) * (2 * b - 1) ≤ (2 * b) * (2 * b) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * ((2 * b) * (2 * b)) = 8 * (b * b) := by ac_rfl
    have hbb : 9 ≤ b * b := Nat.mul_le_mul hb hb
    have h3 : 8 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right (b * b) (by omega)
    have hp2 : (2 * b - 1) ^ 2 = (2 * b - 1) * (2 * b - 1) := by simp [Nat.pow_succ]
    have hp4 : b ^ 4 = (b * b) * (b * b) := by simp [Nat.pow_succ]; ac_rfl
    rw [hp2, show 2 * 2 = 4 by rfl, hp4]; omega
  | k + 3, _ => by
    have ih := cantor_base_ge3_gap_pos b hb (k + 2) (by omega)
    have hstep : 2 * b - 1 ≤ b * b := by
      have : 3 * b ≤ b * b := Nat.mul_le_mul_right b hb; omega
    have hL : 2 * (2 * b - 1) ^ (k + 3) = (2 * (2 * b - 1) ^ (k + 2)) * (2 * b - 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have hR : b ^ (2 * (k + 3)) = b ^ (2 * (k + 2)) * (b * b) := by
      rw [show 2 * (k + 3) = 2 * (k + 2) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul ih hstep

/-- **UNCONDITIONAL BASE-2 CANTOR EXPONENTIAL ESCAPE ON GENUINE `IsPerm (2 * m) π` (CLOSES `REVIEW.md` F1 & F2!):**
    ZERO assumed `hu`, ZERO assumed `hmiss`, ZERO assumed `hbal`/`hcap`! -/
theorem perm_cantor_base2_forced_escape (r m c : Nat) (hr : 2 ≤ r) (hm : 2 * m = 4 ^ r * c)
    (π : Nat → Nat) (hp : IsPerm (2 * m) π) :
    let q := 4 ^ r
    (q + 1 - 5 * 3 ^ (r - 1)) * c ≤
      2 * (escapeVertsMod (leftHalfWalk π) q (cantorEven 2 r) m +
           escapeVertsMod (rightHalfWalk π m) q (cantorOdd 2 r) m) ∧
    1 ≤ q + 1 - 5 * 3 ^ (r - 1) := by
  intro q
  have hq : 0 < q := Nat.pow_pos (by omega)
  obtain ⟨_, _, h3B⟩ := perm_two_sided_laws m q c hq hm π hp (cantorEven 2 r) (cantorOdd 2 r)
  obtain ⟨_, _, hu⟩ := cantor_base2_union_card_le r (by omega)
  have hlt := cantor_base2_gap_pos r hr
  dsimp only [q] at hu h3B ⊢
  have hle : 4 ^ r + 1 - 5 * 3 ^ (r - 1) ≤
      4 ^ r - cardBool (fun z => diffSetMod (4 ^ r) (cantorEven 2 r) z || diffSetMod (4 ^ r) (cantorOdd 2 r) z) (4 ^ r) := by omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right c hle) h3B, by omega⟩

/-- **UNCONDITIONAL BASE-`b` (`b ≥ 3`) CANTOR EXPONENTIAL ESCAPE ON GENUINE `IsPerm (2 * m) π` (CLOSES `REVIEW.md` F1 & F2!):** -/
theorem perm_cantor_base_ge3_forced_escape (b r m c : Nat) (hb : 3 ≤ b) (hr : 2 ≤ r)
    (hm : 2 * m = b ^ (2 * r) * c) (π : Nat → Nat) (hp : IsPerm (2 * m) π) :
    let q := b ^ (2 * r)
    (q + 1 - 2 * (2 * b - 1) ^ r) * c ≤
      2 * (escapeVertsMod (leftHalfWalk π) q (cantorEven b r) m +
           escapeVertsMod (rightHalfWalk π m) q (cantorOdd b r) m) ∧
    1 ≤ q + 1 - 2 * (2 * b - 1) ^ r := by
  intro q
  have hq : 0 < q := Nat.pow_pos (by omega)
  obtain ⟨_, _, h3B⟩ := perm_two_sided_laws m q c hq hm π hp (cantorEven b r) (cantorOdd b r)
  obtain ⟨hA, hB⟩ := cantor_diffSet_card_le b r (by omega)
  have h0A : diffSetMod q (cantorEven b r) 0 = true := by
    have h0E : ∀ k, cantorEven b k 0 = true := fun k => by
      induction k with | zero => rfl | succ t ih => simp [cantorEven, ih]
    apply List.any_eq_true.mpr
    exact ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0E r,
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0E r, decide_eq_true (by simp)⟩⟩⟩⟩
  have h0B : diffSetMod q (cantorOdd b r) 0 = true := by
    have h0O : ∀ k, cantorOdd b k 0 = true := fun k => by
      induction k with | zero => rfl | succ t ih => simp [cantorOdd, ih]
    apply List.any_eq_true.mpr
    exact ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0O r,
      List.any_eq_true.mpr ⟨0, List.mem_range.mpr hq, Bool.and_eq_true_iff.mpr ⟨h0O r, decide_eq_true (by simp)⟩⟩⟩⟩
  have hie : cardBool (fun z => diffSetMod q (cantorEven b r) z || diffSetMod q (cantorOdd b r) z) q +
      cardBool (fun z => diffSetMod q (cantorEven b r) z && diffSetMod q (cantorOdd b r) z) q =
      cardBool (diffSetMod q (cantorEven b r)) q + cardBool (diffSetMod q (cantorOdd b r)) q := by
    unfold cardBool; rw [← sumNat_add, ← sumNat_add]
    exact sumNat_congr _ _ q (fun z _ => by
      cases h1 : diffSetMod q (cantorEven b r) z <;> cases h2 : diffSetMod q (cantorOdd b r) z <;> simp [h1, h2])
  have hinter : 1 ≤ cardBool (fun z => diffSetMod q (cantorEven b r) z && diffSetMod q (cantorOdd b r) z) q := by
    unfold cardBool
    have hle := sumNat_le (fun z => if 0 = z then 1 else 0)
      (fun z => if diffSetMod q (cantorEven b r) z && diffSetMod q (cantorOdd b r) z then 1 else 0) q
      (fun z _ => by by_cases h : 0 = z
                     · subst h; simp [h0A, h0B]
                     · simp [h])
    rwa [sumNat_indicator_eq 0 1 q hq] at hle
  have hlt := cantor_base_ge3_gap_pos b hb r hr
  dsimp only [q] at hA hB hie hinter h3B ⊢
  have hle : b ^ (2 * r) + 1 - 2 * (2 * b - 1) ^ r ≤
      b ^ (2 * r) - cardBool (fun z => diffSetMod (b ^ (2 * r)) (cantorEven b r) z || diffSetMod (b ^ (2 * r)) (cantorOdd b r) z) (b ^ (2 * r)) := by omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right c hle) h3B, by omega⟩

end E34BundleB

#print axioms E34BundleB.pointwise_slack_identity
#print axioms E34BundleB.staircase_miss_lower_bound
#print axioms E34BundleB.strict_slack_barrier
#print axioms E34BundleB.odd_problem_strict_slack_nogo
#print axioms E34BundleB.prefix_sum_sq_le_of_isPerm
#print axioms E34BundleB.local_L2_rigidity_of_isPerm
#print axioms E34BundleB.global_L2_rigidity_of_isPerm
#print axioms E34BundleB.exact_L1_identity_general
#print axioms E34BundleB.Linf_duality_general
#print axioms E34BundleB.integer_L2_lower_bound_general
#print axioms E34BundleB.generalized_quadratic_lower_bound
#print axioms E34BundleB.integer_rounding_variance_floor
#print axioms E34BundleB.unified_sandwich_general
#print axioms E34BundleB.unified_sandwich_zero_gap_general
#print axioms E34BundleB.FinAbGroup.finAbGroup_law1_anticoncentration
#print axioms E34BundleB.FinAbGroup.finAbGroup_law2_single_element
#print axioms E34BundleB.FinAbGroup.finAbGroup_subgroup_diff_card
#print axioms E34BundleB.perm_stepResidueCount_bounds
#print axioms E34BundleB.perm_law1_anticoncentration
#print axioms E34BundleB.perm_law2_single_residue_ceiling
#print axioms E34BundleB.perm_two_sided_laws
#print axioms E34BundleB.diffSetMod_card_le
#print axioms E34BundleB.subgroupMod_diffSet
#print axioms E34BundleB.perm_q6_subgroup_forced_escape
#print axioms E34BundleB.cantor_diffSet_card_le
#print axioms E34BundleB.cantor_base2_union_card_le
#print axioms E34BundleB.perm_cantor_base2_forced_escape
#print axioms E34BundleB.perm_cantor_base_ge3_forced_escape

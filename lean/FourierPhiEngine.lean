/-
  FourierPhiEngine.lean — Ultra-Fast Pure-Nat `PhiTree` + `FlatRow` Kantorovich Dual Engine.

  Pure Core Lean 4 (Init-only, imports `FourierKantorovich` and `FourierCertEngine`;
  ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`,
  ZERO custom axioms!).

  Eliminates `phiPairs` and all `Int` / `HullTree` overhead from the inner bin loop:
    §1. Pure-`Nat` literal `PhiTree`, exact continuity/dual validator `checkPhiAux`,
        and pointwise Legendre-Fubini inequality `phiTree_pointwise` (zero sorting,
        zero `sqrt`, zero monotonicity needed!).
    §2. Exact completing-the-square permutation sum bounds (`sum_pieceDual_all`,
        `sum_pieceDual_evens`, `sum_pieceDual_odds`) directly on `IsPerm n π`.
    §3. Pre-shifted pure-`Nat` `FlatRow` (`r5`, `r12`, `gen`) verified ONCE against
        `Tab.rows` (`checkStridedNatRows`), pure-`Nat` unrolled bin summers
        `sumBinsAllPhi` / `sumBins53Phi`, and master theorems `kantorovich_phi_all`
        and `kantorovich_phi_53` directly on `E34FK.zetaPhase`.
-/
import FourierKantorovich
import FourierCertEngine

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34Phi

open E34OE E34MomentChirality E34FK E34FK.QC E34Cert

/-! ## Section 1: Pure-`Nat` `PhiTree` & Exact Pointwise Duality -/

def SSL : Nat := 1000000
def YSHIFT : Nat := 64
def TWO_SC : Nat := 2 * SC
def PHI_SENTINEL : Nat := 10000000000000000000000

theorem SSL_pos : 0 < SSL := by decide
theorem SSL_SF_pos : 0 < SSL * SF := by decide

def ceilDivNat (a b : Nat) : Nat := (a + b - 1) / b

def maxN (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a

theorem maxN_le_left (a b : Nat) : a ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.le_of_ble_eq_true h

private theorem nat_ble_eq_true : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => nat_ble_eq_true a b (by omega)

private theorem nat_ble_eq_false : ∀ (a b : Nat), b < a → Nat.ble a b = false
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_ble_eq_false a b (by omega)

private theorem nat_lt_of_ble_false : ∀ (a b : Nat), Nat.ble a b = false → b < a
  | 0, _, h => by cases h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (nat_lt_of_ble_false a b h)

theorem maxN_le_right (a b : Nat) : b ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b
  · simp only; have := nat_lt_of_ble_false a b h; omega
  · exact Nat.le_refl b

theorem ceilDivNat_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ b * ceilDivNat a b := by
  unfold ceilDivNat
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

/-- Balanced binary decision tree for piecewise-linear convex `Φ : Nat → Nat` on `[t0, tMax]`.
    `tLo`, `tMid` at scale `SF = 10^9` (shifted by `+ YSHIFT * SF`);
    `slope` at scale `SSL = 10^6`; `phiLo` and outputs at scale `SSL * SF = 10^15`. -/
inductive PhiTree where
  | leaf (tLo phiLo slope : Nat)
  | node (tMid : Nat) (l r : PhiTree)

def evalPhi : PhiTree → Nat → Nat
  | .leaf tLo phiLo slope, y => phiLo + slope * (y - tLo)
  | .node tMid l r, y =>
    match Nat.ble y tMid with
    | true => evalPhi l y
    | false => evalPhi r y

def evalPhiFull (t0 tMax : Nat) (pt : PhiTree) (y : Nat) : Nat :=
  match Nat.ble y t0 with
  | true => 0
  | false =>
    match Nat.ble y tMax with
    | true => evalPhi pt y
    | false => PHI_SENTINEL

/-- Exact per-piece dual constant at scale `SF`:
    - `divFac = 2` (`ALL`): `dt * (if s < SSL then (2*SSL - s)/(2*SSL) else SSL/(2*s))`
    - `divFac = 4` (`5:3`): `dt * (if s < SSL then (2*SSL - s)/(4*SSL) else SSL/(4*s))`. -/
def dualStepSF (divFac dt s : Nat) : Nat :=
  if s < SSL then ceilDivNat (dt * (2 * SSL - s)) (divFac * SSL)
  else ceilDivNat (dt * SSL) (divFac * s)

/-- Linear-time validator for a literal `PhiTree` on `[lo, hi]`.
    Returns `some (phiHi, sHi, dualEnd)` iff strictly increasing contiguous partition,
    positive non-decreasing slopes `minS ≤ s`, and exact continuity `phiLo = curPhi`. -/
def checkPhiAux (divFac lo hi curPhi minS dualAcc : Nat) : PhiTree → Option (Nat × Nat × Nat)
  | .leaf tLo phiLo s =>
    if lo == tLo && lo < hi && curPhi == phiLo && minS ≤ s then
      let dt := hi - lo
      some (curPhi + s * dt, s, dualAcc + dualStepSF divFac dt s)
    else none
  | .node tMid l r =>
    if lo < tMid && tMid < hi then
      match checkPhiAux divFac lo tMid curPhi minS dualAcc l with
      | some (midPhi, midS, midDual) => checkPhiAux divFac tMid hi midPhi midS midDual r
      | none => none
    else none

/-- Positive part `max(0, x)` on `Q` (decidable via `0 ≤ x.p` since `x.q > 0`). -/
def qPosPart (x : Q) : Q := if 0 ≤ x.p then x else Q.zero

theorem qPosPart_nonneg (x : Q) : Q.zero ≤q qPosPart x := by
  unfold qPosPart
  by_cases h : 0 ≤ x.p
  · simp only [h, ↓reduceIte, Q.le, Q.zero, Q.ofInt, Int.zero_mul, Int.mul_one]; omega
  · simp only [h, ↓reduceIte]; exact Q.le_refl Q.zero

theorem le_qPosPart (x : Q) : x ≤q qPosPart x := by
  unfold qPosPart
  by_cases h : 0 ≤ x.p
  · simp only [h, ↓reduceIte]; exact Q.le_refl x
  · simp only [h, ↓reduceIte, Q.le, Q.zero, Q.ofInt, Int.zero_mul, Int.mul_one]; omega

theorem qPosPart_eq_of_nonneg (x : Q) (hx : Q.zero ≤q x) : qPosPart x = x := by
  unfold qPosPart
  have h : 0 ≤ x.p := by simp only [Q.le, Q.zero, Q.ofInt, Int.zero_mul, Int.mul_one] at hx; omega
  simp only [h, ↓reduceIte]

theorem qPosPart_eq_zero_of_le (x : Q) (hx : x ≤q Q.zero) : qPosPart x ≈ Q.zero := by
  unfold qPosPart
  by_cases h : 0 ≤ x.p
  · simp only [h, ↓reduceIte]
    simp only [Q.le, Q.eq, Q.zero, Q.ofInt, Int.zero_mul, Int.mul_one] at hx ⊢; omega
  · simp only [h, ↓reduceIte]; exact Q.eq_refl Q.zero

/-- Piecewise dual function `∑_k (dt_k / SF) * max(0, 1 - (s_k / SSL) * x)`. -/
def pieceDual (lo hi : Nat) : PhiTree → Q → Q
  | .leaf _ _ s, x =>
    qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
      qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos * x)
  | .node tMid l r, x => pieceDual lo tMid l x + pieceDual tMid hi r x

theorem pieceDual_nonneg (x : Q) : ∀ (lo hi : Nat) (pt : PhiTree), Q.zero ≤q pieceDual lo hi pt x
  | lo, hi, .leaf _ _ s => by
    simp only [pieceDual]
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm
      (Q.mul_le_mul_of_nonneg_right (qPosPart_nonneg _)
        (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega))
  | lo, hi, .node tMid l r => by
    simp only [pieceDual]
    exact Q.le_of_eq_of_le (Q.add_zero Q.zero).symm
      (Q.add_le_add (pieceDual_nonneg x lo tMid l) (pieceDual_nonneg x tMid hi r))

theorem checkPhiAux_props (divFac : Nat) :
    ∀ (pt : PhiTree) (lo hi curPhi minS dualAcc phiHi sHi dualEnd : Nat),
      checkPhiAux divFac lo hi curPhi minS dualAcc pt = some (phiHi, sHi, dualEnd) →
      lo < hi ∧ minS ≤ sHi ∧ curPhi ≤ phiHi ∧ dualAcc ≤ dualEnd ∧
      evalPhi pt hi = phiHi
  | .leaf tLo phiLo s, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hlt⟩, rfl⟩, hms⟩ := hc
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hlt, hms, by omega, by omega, rfl⟩
    · simp at h
  | .node tMid l r, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hl : checkPhiAux divFac lo tMid curPhi minS dualAcc l with
      | none => rw [hl] at h; simp at h
      | some resL =>
        rw [hl] at h
        rcases resL with ⟨midPhi, midS, midDual⟩
        have pL := checkPhiAux_props divFac l lo tMid curPhi minS dualAcc midPhi midS midDual hl
        have pR := checkPhiAux_props divFac r tMid hi midPhi midS midDual phiHi sHi dualEnd h
        have hble : Nat.ble hi tMid = false := nat_ble_eq_false hi tMid (by omega)
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        simp only [evalPhi, hble]; exact pR.2.2.2.2
    · simp at h

theorem evalPhiFull_lt_sentinel_le_tMax (t0 tMax : Nat) (hlt : t0 < tMax) (pt : PhiTree) (y : Nat)
    (h : evalPhiFull t0 tMax pt y < PHI_SENTINEL) : y ≤ tMax := by
  unfold evalPhiFull at h
  cases h1 : Nat.ble y t0
  · rw [h1] at h
    cases h2 : Nat.ble y tMax
    · rw [h2] at h; simp only at h; omega
    · exact Nat.le_of_ble_eq_true h2
  · have := Nat.le_of_ble_eq_true h1; omega

/-- Core pointwise induction on `PhiTree` for `lo ≤ y ≤ hi`. -/
theorem phiTree_pointwise_aux (divFac : Nat) :
    ∀ (pt : PhiTree) (lo hi curPhi minS dualAcc phiHi sHi dualEnd : Nat),
      checkPhiAux divFac lo hi curPhi minS dualAcc pt = some (phiHi, sHi, dualEnd) →
      ∀ (y : Nat) (x : Q), lo ≤ y → y ≤ hi → Q.zero ≤q x →
        curPhi ≤ evalPhi pt y ∧
        qOfScaled ((y - lo : Nat) : Int) SF SF_pos -
          qOfScaled ((evalPhi pt y - curPhi : Nat) : Int) (SSL * SF) SSL_SF_pos * x ≤q
          pieceDual lo hi pt x
  | .leaf tLo phiLo s, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, h, y, x, hlo, hhi, hx => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hlt⟩, rfl⟩, _⟩ := hc
      simp only [evalPhi, pieceDual]
      refine ⟨by omega, ?_⟩
      have hsub : curPhi + s * (y - lo) - curPhi = s * (y - lo) := by omega
      rw [hsub]
      have hfac : qOfScaled ((y - lo : Nat) : Int) SF SF_pos -
          qOfScaled ((s * (y - lo) : Nat) : Int) (SSL * SF) SSL_SF_pos * x ≈
          qOfScaled ((y - lo : Nat) : Int) SF SF_pos *
            (Q.one - qOfScaled (s : Int) SSL SSL_pos * x) := by
        simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.one, Q.ofInt,
          Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
        push_cast; grind
      have h1 : qOfScaled ((y - lo : Nat) : Int) SF SF_pos *
          (Q.one - qOfScaled (s : Int) SSL SSL_pos * x) ≤q
          qOfScaled ((y - lo : Nat) : Int) SF SF_pos *
            qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos * x) :=
        Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) (le_qPosPart _)
      have h2 : qOfScaled ((y - lo : Nat) : Int) SF SF_pos *
          qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos * x) ≤q
          qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
            qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos * x) :=
        Q.mul_le_mul_of_nonneg_right (qPosPart_nonneg _)
          (by simp only [qOfScaled, Q.le]; have : ((y - lo : Nat) : Int) ≤ ((hi - lo : Nat) : Int) := by omega
              exact Int.mul_le_mul_of_nonneg_right this (by decide : (0 : Int) ≤ SF))
      exact Q.le_of_eq_of_le hfac (Q.le_trans h1 h2)
    · simp at h
  | .node tMid l r, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, h, y, x, hlo, hhi, hx => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hl : checkPhiAux divFac lo tMid curPhi minS dualAcc l with
      | none => rw [hl] at h; simp at h
      | some resL =>
        rw [hl] at h
        rcases resL with ⟨midPhi, midS, midDual⟩
        have pL := checkPhiAux_props divFac l lo tMid curPhi minS dualAcc midPhi midS midDual hl
        simp only [evalPhi, pieceDual]
        cases hble : Nat.ble y tMid
        · have hgt : tMid < y := nat_lt_of_ble_false y tMid hble
          have ihL := phiTree_pointwise_aux divFac l lo tMid curPhi minS dualAcc midPhi midS midDual hl tMid x (by omega) (Nat.le_refl _) hx
          have ihR := phiTree_pointwise_aux divFac r tMid hi midPhi midS midDual phiHi sHi dualEnd h y x (by omega) hhi hx
          rw [pL.2.2.2.2] at ihL
          refine ⟨Nat.le_trans pL.2.2.1 ihR.1, ?_⟩
          have hadd := Q.add_le_add ihL.2 ihR.2
          have hL_eq : qOfScaled ((y - lo : Nat) : Int) SF SF_pos -
              qOfScaled ((evalPhi r y - curPhi : Nat) : Int) (SSL * SF) SSL_SF_pos * x ≈
              (qOfScaled ((tMid - lo : Nat) : Int) SF SF_pos -
                qOfScaled ((midPhi - curPhi : Nat) : Int) (SSL * SF) SSL_SF_pos * x) +
              (qOfScaled ((y - tMid : Nat) : Int) SF SF_pos -
                qOfScaled ((evalPhi r y - midPhi : Nat) : Int) (SSL * SF) SSL_SF_pos * x) := by
            have hy_sp : y - lo = (tMid - lo) + (y - tMid) := by omega
            have hp_sp : evalPhi r y - curPhi = (midPhi - curPhi) + (evalPhi r y - midPhi) := by
              have := pL.2.2.1; have := ihR.1; omega
            rw [hy_sp, hp_sp]
            simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
            push_cast; grind
          exact Q.le_of_eq_of_le hL_eq hadd
        · have hle : y ≤ tMid := Nat.le_of_ble_eq_true hble
          have ihL := phiTree_pointwise_aux divFac l lo tMid curPhi minS dualAcc midPhi midS midDual hl y x hlo hle hx
          refine ⟨ihL.1, Q.le_trans ihL.2 ?_⟩
          exact Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (pieceDual_nonneg x tMid hi r))
    · simp at h

/-- **Pointwise `PhiTree` Legendre-Fubini Bound (`∀ y ≤ tMax, x ≥ 0`):**
    `y/SF ≤ (evalPhiFull t0 tMax pt y)/(SSL*SF) * x + t0/SF + pieceDual t0 tMax pt x`. -/
theorem phiTree_pointwise (divFac t0 tMax phiHi sHi dualEnd : Nat) (pt : PhiTree)
    (hpt : checkPhiAux divFac t0 tMax 0 1 0 pt = some (phiHi, sHi, dualEnd))
    (y : Nat) (hy : y ≤ tMax) (x : Q) (hx : Q.zero ≤q x) :
    qOfScaled (y : Int) SF SF_pos ≤q
      x * qOfScaled (evalPhiFull t0 tMax pt y : Int) (SSL * SF) SSL_SF_pos +
      qOfScaled (t0 : Int) SF SF_pos + pieceDual t0 tMax pt x := by
  unfold evalPhiFull
  cases h1 : Nat.ble y t0
  · have hgt : t0 < y := nat_lt_of_ble_false y t0 h1
    have h2 : Nat.ble y tMax = true := nat_ble_eq_true y tMax hy
    simp only [h2]
    have haux := (phiTree_pointwise_aux divFac pt t0 tMax 0 1 0 phiHi sHi dualEnd hpt y x (by omega) hy hx).2
    simp only [Nat.sub_zero] at haux
    have hadd := Q.add_le_add (Q.le_refl (x * qOfScaled (evalPhi pt y : Int) (SSL * SF) SSL_SF_pos + qOfScaled (t0 : Int) SF SF_pos)) haux
    have hL : qOfScaled (y : Int) SF SF_pos ≈
        (x * qOfScaled (evalPhi pt y : Int) (SSL * SF) SSL_SF_pos + qOfScaled (t0 : Int) SF SF_pos) +
        (qOfScaled ((y - t0 : Nat) : Int) SF SF_pos - qOfScaled (evalPhi pt y : Int) (SSL * SF) SSL_SF_pos * x) := by
      have hy_eq : (y : Int) = (t0 : Int) + ((y - t0 : Nat) : Int) := by omega
      rw [hy_eq]
      simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    exact Q.le_of_eq_of_le hL hadd
  · have hle : y ≤ t0 := Nat.le_of_ble_eq_true h1
    have h1' : qOfScaled (y : Int) SF SF_pos ≤q qOfScaled (t0 : Int) SF SF_pos := by
      simp only [qOfScaled, Q.le]
      exact Int.mul_le_mul_of_nonneg_right (by omega : (y : Int) ≤ (t0 : Int)) (by decide : (0 : Int) ≤ SF)
    have h0 : x * qOfScaled (0 : Int) (SSL * SF) SSL_SF_pos + qOfScaled (t0 : Int) SF SF_pos ≈
        qOfScaled (t0 : Int) SF SF_pos := by
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    have hnn := pieceDual_nonneg x t0 tMax pt
    exact Q.le_trans h1' (Q.le_of_eq_of_le (Q.eq_trans h0.symm (Q.add_zero _).symm) (Q.add_le_add (Q.le_refl _) hnn))

/-! ## Section 2: Completing-the-Square Permutation Sum Bounds -/

private theorem sumRange_arith_1 (k : Nat) :
    Q.sumRange (fun r => Q.ofNat (r + 1)) k ≈ Q.divPos (Q.ofNat (k * (k + 1))) (Q.ofInt 2) (by decide) := by
  induction k with
  | zero => simp only [Q.sumRange, Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.zero, Q.mul, Q.eq]; decide
  | succ k ih =>
    simp only [Q.sumRange]
    refine Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_
    simp only [Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]
    push_cast; grind

private theorem sumRange_arith_odd (k : Nat) :
    Q.sumRange (fun r => Q.ofNat (2 * r + 1)) k ≈ Q.ofNat (k * k) := by
  induction k with
  | zero => simp only [Q.sumRange, Q.ofNat, Q.zero, Q.ofInt, Q.eq]; decide
  | succ k ih =>
    simp only [Q.sumRange]
    refine Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_
    simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind

private theorem sumRange_arith_even (k : Nat) :
    Q.sumRange (fun r => Q.ofNat (2 * k + 2 - 2 * (k - r))) k ≈ Q.ofNat (k * (k + 1)) := by
  -- Helper not needed; prove directly for `2 * r + 2`!
  have h : Q.sumRange (fun r => Q.ofNat (2 * r + 2)) k ≈ Q.ofNat (k * (k + 1)) := by
    induction k with
    | zero => simp only [Q.sumRange, Q.ofNat, Q.zero, Q.ofInt, Q.eq]; decide
    | succ k ih =>
      simp only [Q.sumRange]
      refine Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_
      simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
  exact Q.eq_trans (Q.sumRange_eq _ _ k fun r hr => by
    have : 2 * k + 2 - 2 * (k - r) = 2 * r + 2 := by omega
    rw [this]; exact Q.eq_refl _) h

private theorem sumRange_2r_plus_2 (k : Nat) :
    Q.sumRange (fun r => Q.ofNat (2 * r + 2)) k ≈ Q.ofNat (k * (k + 1)) := by
  induction k with
  | zero => simp only [Q.sumRange, Q.ofNat, Q.zero, Q.ofInt, Q.eq]; decide
  | succ k ih =>
    simp only [Q.sumRange]
    refine Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_
    simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind

private theorem sq_int_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have : 0 ≤ -a := by omega
    have e : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← e]; exact Int.mul_nonneg this this

/-- **ALL completing-the-square bound (`divFac = 2`, ZERO `O(1)` error!):** -/
theorem sum_max_one_sub_all (s : Nat) (hs : 0 < s) (n : Nat) (hn : 0 < n) :
    Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
      Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
      Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (2 * SSL) (by decide)
                   else qOfScaled (SSL : Int) (2 * s) (by omega)) := by
  split
  · rename_i hlt
    have hnn : ∀ r, r < n → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
        Q.zero, Q.one, Q.ofInt, Q.ofNat, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
      have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hnt]
      have h1 : (s : Int) * ((r : Int) + 1) ≤ (SSL : Int) * (n : Int) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      grind
    have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≈
        Q.sumRange (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n :=
      Q.sumRange_eq _ _ n fun r hr => by rw [qPosPart_eq_of_nonneg _ (hnn r hr)]; exact Q.eq_refl _
    have heq2 : Q.sumRange (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n ≈
        Q.ofNat n - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.divPos (Q.ofNat (n * (n + 1))) (Q.ofInt 2) (by decide)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
      have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n
      have h1 : Q.sumRange (fun _ => Q.one) n ≈ Q.ofNat n :=
        Q.eq_trans (Q.sumRange_const Q.one n) (Q.mul_one _)
      have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n ≈
          qOfScaled (s : Int) SSL SSL_pos * Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) n) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
        have ha := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
          (fun r => Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n
        have hb : Q.sumRange (fun r => Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) n ≈
            Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) n) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have hc := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (r + 1)) n
          exact Q.eq_trans (Q.sumRange_eq _ _ n fun r _ => Q.mul_comm _ _) (Q.eq_trans hc (Q.mul_comm _ _))
        exact Q.eq_trans ha (Q.mul_eq_mul (Q.eq_refl _) hb)
      have h3 : qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) n) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
          qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.divPos (Q.ofNat (n * (n + 1))) (Q.ofInt 2) (by decide)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
        Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_arith_1 n) (Q.eq_refl _))
      exact Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3))
    refine Q.le_of_eq_of_le (Q.eq_trans heq1 heq2) ?_
    simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
      Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    have h2s : ((2 * SSL - s : Nat) : Int) = 2 * (SSL : Int) - (s : Int) := by omega
    push_cast; rw [hnt, h2s]
    have hnn_s : (0 : Int) ≤ (s : Int) * (SSL : Int) * (n : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    grind
  · rename_i hge
    -- Prove for ALL `k : Nat`, `sumRange ... k ≤ n * (SSL / (2*s))` by induction on `k`!
    suffices hall : ∀ k : Nat,
        Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) k ≤q
          Q.ofNat n * qOfScaled (SSL : Int) (2 * s) (by omega) from hall n
    intro k
    induction k with
    | zero =>
      simp only [Q.sumRange, qOfScaled, Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, Q.mul, Q.le]
      have : (0 : Int) ≤ (n : Int) * (SSL : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    | succ k ih =>
      rcases Q.le_total Q.zero (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) with hpos | hneg
      · -- Every `r < k + 1` has `r + 1 ≤ k + 1`, so `1 - s/SSL * (r+1)/n ≥ 0`!
        have hpos_all : ∀ r, r < k + 1 → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
          have hrle : Q.ofNat (r + 1) ≤q Q.ofNat (k + 1) := by simp only [Q.ofNat, Q.le]; omega
          have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; omega
          have hdiv_le : Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≤q
              Q.divPos (Q.ofNat (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_le_mul_of_nonneg_right hinv_nn hrle
          have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega : Q.zero ≤q qOfScaled (s : Int) SSL SSL_pos) hdiv_le
          exact Q.le_trans hpos (Q.add_le_add (Q.le_refl Q.one) (Q.neg_le_neg hmul))
        have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (k + 1) ≈
            Q.ofNat (k + 1) - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.divPos (Q.ofNat ((k + 1) * (k + 2))) (Q.ofInt 2) (by decide)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have ha := Q.sumRange_eq
            (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
            (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            (fun r hr => by rw [qPosPart_eq_of_nonneg _ (hpos_all r hr)]; exact Q.eq_refl _)
          have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
          have h1 : Q.sumRange (fun _ => Q.one) (k + 1) ≈ Q.ofNat (k + 1) :=
            Q.eq_trans (Q.sumRange_const Q.one (k + 1)) (Q.mul_one _)
          have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            have hb := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
              (fun r => Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            have hc : Q.sumRange (fun r => Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
                Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
              have hd := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (r + 1)) (k + 1)
              exact Q.eq_trans (Q.sumRange_eq _ _ (k + 1) fun r _ => Q.mul_comm _ _) (Q.eq_trans hd (Q.mul_comm _ _))
            exact Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hc)
          have h3 : qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.divPos (Q.ofNat ((k + 1) * (k + 2))) (Q.ofInt 2) (by decide)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_arith_1 (k + 1)) (Q.eq_refl _))
          exact Q.eq_trans ha (Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3)))
        refine Q.le_of_eq_of_le heq1 ?_
        simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
          Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
        have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hnt]
        have hsq := sq_int_nonneg ((n : Int) * (SSL : Int) - (s : Int) * ((k : Int) + 1))
        have hterm : (0 : Int) ≤ (s : Int) * (s : Int) * ((k : Int) + 1) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        grind
      · simp only [Q.sumRange]
        have h0 := qPosPart_eq_zero_of_le _ hneg
        exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h0) (Q.add_zero _)) ih

/-- **5:3 EVEN completing-the-square bound (`divFac = 4`, ZERO `O(1)` error!):** -/
theorem sum_max_one_sub_evens (s : Nat) (hs : 0 < s) (n : Nat) (hn : 0 < n) :
    Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
      Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≤q
      Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                   else qOfScaled (SSL : Int) (4 * s) (by omega)) := by
  split
  · rename_i hlt
    have hnn : ∀ r, r < n / 2 → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
        Q.zero, Q.one, Q.ofInt, Q.ofNat, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
      have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hnt]
      have h1 : (s : Int) * (2 * (r : Int) + 2) ≤ (SSL : Int) * (n : Int) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      grind
    have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≈
        Q.ofNat (n / 2) - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat ((n / 2) * (n / 2 + 1))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
      have ha := Q.sumRange_eq
        (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
        (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (n / 2)
        (fun r hr => by rw [qPosPart_eq_of_nonneg _ (hnn r hr)]; exact Q.eq_refl _)
      have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (n / 2)
      have h1 : Q.sumRange (fun _ => Q.one) (n / 2) ≈ Q.ofNat (n / 2) :=
        Q.eq_trans (Q.sumRange_const Q.one (n / 2)) (Q.mul_one _)
      have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (n / 2) ≈
          qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (n / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
        have hb := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
          (fun r => Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (n / 2)
        have hc : Q.sumRange (fun r => Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (n / 2) ≈
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (n / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have hd := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (2 * r + 2)) (n / 2)
          exact Q.eq_trans (Q.sumRange_eq _ _ (n / 2) fun r _ => Q.mul_comm _ _) (Q.eq_trans hd (Q.mul_comm _ _))
        exact Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hc)
      have h3 : qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (n / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
          qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat ((n / 2) * (n / 2 + 1))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
        Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_2r_plus_2 (n / 2)) (Q.eq_refl _))
      exact Q.eq_trans ha (Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3)))
    refine Q.le_of_eq_of_le heq1 ?_
    simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
      Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hr : n = 2 * (n / 2) + n % 2 ∧ (n % 2 = 0 ∨ n % 2 = 1) := ⟨by omega, by omega⟩
    generalize h_eq : n / 2 = h at *
    have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    have h2s : ((2 * SSL - s : Nat) : Int) = 2 * (SSL : Int) - (s : Int) := by omega
    push_cast; rw [hnt, h2s]
    rcases hr with ⟨hn_eq, hr0 | hr1⟩
    · have hni : (n : Int) = 2 * (h : Int) := by omega
      rw [hni]
      have hdiff : (0 : Int) ≤ 4 * (SSL : Int) * (s : Int) * (h : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      grind
    · have hni : (n : Int) = 2 * (h : Int) + 1 := by omega
      rw [hni]
      have hdiff : (0 : Int) ≤ (SSL : Int) * (((SSL : Int) - (s : Int)) + (SSL : Int) * (4 * (h : Int) + 1)) := by
        have h1 : (0 : Int) ≤ (SSL : Int) - (s : Int) := by omega
        have h2 : (0 : Int) ≤ (SSL : Int) * (4 * (h : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_nonneg (by omega) (by omega)
      grind
  · rename_i hge
    suffices hall : ∀ k : Nat,
        Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) k ≤q
          Q.ofNat n * qOfScaled (SSL : Int) (4 * s) (by omega) from hall (n / 2)
    intro k
    induction k with
    | zero =>
      simp only [Q.sumRange, qOfScaled, Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, Q.mul, Q.le]
      have : (0 : Int) ≤ (n : Int) * (SSL : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    | succ k ih =>
      rcases Q.le_total Q.zero (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * k + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) with hpos | hneg
      · have hpos_all : ∀ r, r < k + 1 → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
          have hrle : Q.ofNat (2 * r + 2) ≤q Q.ofNat (2 * k + 2) := by simp only [Q.ofNat, Q.le]; omega
          have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; omega
          have hdiv_le : Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≤q
              Q.divPos (Q.ofNat (2 * k + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_le_mul_of_nonneg_right hinv_nn hrle
          have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega : Q.zero ≤q qOfScaled (s : Int) SSL SSL_pos) hdiv_le
          exact Q.le_trans hpos (Q.add_le_add (Q.le_refl Q.one) (Q.neg_le_neg hmul))
        have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (k + 1) ≈
            Q.ofNat (k + 1) - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat ((k + 1) * (k + 2))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have ha := Q.sumRange_eq
            (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
            (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            (fun r hr => by rw [qPosPart_eq_of_nonneg _ (hpos_all r hr)]; exact Q.eq_refl _)
          have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
          have h1 : Q.sumRange (fun _ => Q.one) (k + 1) ≈ Q.ofNat (k + 1) :=
            Q.eq_trans (Q.sumRange_const Q.one (k + 1)) (Q.mul_one _)
          have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            have hb := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
              (fun r => Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            have hc : Q.sumRange (fun r => Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
              have hd := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (2 * r + 2)) (k + 1)
              exact Q.eq_trans (Q.sumRange_eq _ _ (k + 1) fun r _ => Q.mul_comm _ _) (Q.eq_trans hd (Q.mul_comm _ _))
            exact Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hc)
          have h3 : qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 2)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.ofNat ((k + 1) * (k + 2))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_2r_plus_2 (k + 1)) (Q.eq_refl _))
          exact Q.eq_trans ha (Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3)))
        refine Q.le_of_eq_of_le heq1 ?_
        simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
          Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
        have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hnt]
        have hsq := sq_int_nonneg ((n : Int) * (SSL : Int) - 2 * (s : Int) * ((k : Int) + 1))
        have hterm : (0 : Int) ≤ (s : Int) * (s : Int) * ((k : Int) + 1) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        grind
      · simp only [Q.sumRange]
        have h0 := qPosPart_eq_zero_of_le _ hneg
        exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h0) (Q.add_zero _)) ih

/-- **5:3 ODD completing-the-square bound (`divFac = 4`, at most `+ 1` for odd `n` when `s < SSL`):** -/
theorem sum_max_one_sub_odds (s : Nat) (hs : 0 < s) (n : Nat) (hn : 0 < n) :
    Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
      Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≤q
      Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                   else qOfScaled (SSL : Int) (4 * s) (by omega)) + Q.one := by
  split
  · rename_i hlt
    have hnn : ∀ r, r < (n + 1) / 2 → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
        Q.zero, Q.one, Q.ofInt, Q.ofNat, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
      have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hnt]
      have h1 : (s : Int) * (2 * (r : Int) + 1) ≤ (SSL : Int) * (n : Int) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      grind
    have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≈
        Q.ofNat ((n + 1) / 2) - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (((n + 1) / 2) * ((n + 1) / 2))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
      have ha := Q.sumRange_eq
        (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
        (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) ((n + 1) / 2)
        (fun r hr => by rw [qPosPart_eq_of_nonneg _ (hnn r hr)]; exact Q.eq_refl _)
      have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
        Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) ((n + 1) / 2)
      have h1 : Q.sumRange (fun _ => Q.one) ((n + 1) / 2) ≈ Q.ofNat ((n + 1) / 2) :=
        Q.eq_trans (Q.sumRange_const Q.one ((n + 1) / 2)) (Q.mul_one _)
      have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) ((n + 1) / 2) ≈
          qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) ((n + 1) / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
        have hb := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
          (fun r => Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) ((n + 1) / 2)
        have hc : Q.sumRange (fun r => Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) ((n + 1) / 2) ≈
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) ((n + 1) / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have hd := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (2 * r + 1)) ((n + 1) / 2)
          exact Q.eq_trans (Q.sumRange_eq _ _ ((n + 1) / 2) fun r _ => Q.mul_comm _ _) (Q.eq_trans hd (Q.mul_comm _ _))
        exact Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hc)
      have h3 : qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) ((n + 1) / 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
          qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (((n + 1) / 2) * ((n + 1) / 2))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
        Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_arith_odd ((n + 1) / 2)) (Q.eq_refl _))
      exact Q.eq_trans ha (Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3)))
    refine Q.le_of_eq_of_le heq1 ?_
    simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
      Q.one, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hr : (n = 2 * ((n + 1) / 2) ∨ (n = 2 * ((n + 1) / 2) - 1 ∧ 1 ≤ (n + 1) / 2)) := by omega
    generalize hm_eq : (n + 1) / 2 = m at *
    have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    have h2s : ((2 * SSL - s : Nat) : Int) = 2 * (SSL : Int) - (s : Int) := by omega
    push_cast; rw [hnt, h2s]
    rcases hr with hr0 | ⟨hr1, hm1⟩
    · have hni : (n : Int) = 2 * (m : Int) := by omega
      rw [hni]
      have hdiff : (0 : Int) ≤ 8 * (SSL : Int) * (SSL : Int) * (m : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      grind
    · have hni : (n : Int) = 2 * (m : Int) - 1 := by omega
      rw [hni]
      have hdiff : (0 : Int) ≤ (SSL : Int) * (2 * (SSL : Int) * (2 * (m : Int) - 1) + (s : Int) * (4 * (m : Int) - 1)) := by
        have h1 : (0 : Int) ≤ 2 * (SSL : Int) * (2 * (m : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
        have h2 : (0 : Int) ≤ (s : Int) * (4 * (m : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_nonneg (by omega) (by omega)
      grind
  · rename_i hge
    suffices hall : ∀ k : Nat,
        Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) k ≤q
          Q.ofNat n * qOfScaled (SSL : Int) (4 * s) (by omega) by
      exact Q.le_trans (hall ((n + 1) / 2))
        (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; decide)))
    intro k
    induction k with
    | zero =>
      simp only [Q.sumRange, qOfScaled, Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, Q.mul, Q.le]
      have : (0 : Int) ≤ (n : Int) * (SSL : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    | succ k ih =>
      rcases Q.le_total Q.zero (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) with hpos | hneg
      · have hpos_all : ∀ r, r < k + 1 → Q.zero ≤q Q.one - qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := fun r hr => by
          have hrle : Q.ofNat (2 * r + 1) ≤q Q.ofNat (2 * k + 1) := by simp only [Q.ofNat, Q.le]; omega
          have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; omega
          have hdiv_le : Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≤q
              Q.divPos (Q.ofNat (2 * k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_le_mul_of_nonneg_right hinv_nn hrle
          have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega : Q.zero ≤q qOfScaled (s : Int) SSL SSL_pos) hdiv_le
          exact Q.le_trans hpos (Q.add_le_add (Q.le_refl Q.one) (Q.neg_le_neg hmul))
        have heq1 : Q.sumRange (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (k + 1) ≈
            Q.ofNat (k + 1) - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat ((k + 1) * (k + 1))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
          have ha := Q.sumRange_eq
            (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
            (fun r => Q.one - qOfScaled (s : Int) SSL SSL_pos *
              Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            (fun r hr => by rw [qPosPart_eq_of_nonneg _ (hpos_all r hr)]; exact Q.eq_refl _)
          have hsp := Q.sumRange_sub (fun _ => Q.one) (fun r => qOfScaled (s : Int) SSL SSL_pos *
            Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
          have h1 : Q.sumRange (fun _ => Q.one) (k + 1) ≈ Q.ofNat (k + 1) :=
            Q.eq_trans (Q.sumRange_const Q.one (k + 1)) (Q.mul_one _)
          have h2 : Q.sumRange (fun r => qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
            have hb := Q.sumRange_mul_left (qOfScaled (s : Int) SSL SSL_pos)
              (fun r => Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1)
            have hc : Q.sumRange (fun r => Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (k + 1) ≈
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) := by
              have hd := Q.sumRange_mul_left (Q.invPos (Q.ofNat n) (by simp only [Q.ofNat]; omega)) (fun r => Q.ofNat (2 * r + 1)) (k + 1)
              exact Q.eq_trans (Q.sumRange_eq _ _ (k + 1) fun r _ => Q.mul_comm _ _) (Q.eq_trans hd (Q.mul_comm _ _))
            exact Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hc)
          have h3 : qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.sumRange (fun r => Q.ofNat (2 * r + 1)) (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega) ≈
              qOfScaled (s : Int) SSL SSL_pos *
                Q.divPos (Q.ofNat ((k + 1) * (k + 1))) (Q.ofNat n) (by simp only [Q.ofNat]; omega) :=
            Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (sumRange_arith_odd (k + 1)) (Q.eq_refl _))
          exact Q.eq_trans ha (Q.eq_trans hsp (Q.sub_eq_sub h1 (Q.eq_trans h2 h3)))
        refine Q.le_of_eq_of_le heq1 ?_
        simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
          Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
        have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hnt]
        have hsq := sq_int_nonneg ((n : Int) * (SSL : Int) - 2 * (s : Int) * ((k : Int) + 1))
        grind
      · simp only [Q.sumRange]
        have h0 := qPosPart_eq_zero_of_le _ hneg
        exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h0) (Q.add_zero _)) ih

private theorem dualStepSF_bound (divFac : Nat) (hdiv : 0 < divFac) (dt s : Nat) (hs : 0 < s) :
    qOfScaled (dt : Int) SF SF_pos *
      (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (divFac * SSL) (Nat.mul_pos hdiv SSL_pos)
       else qOfScaled (SSL : Int) (divFac * s) (Nat.mul_pos hdiv hs)) ≤q
    qOfScaled (dualStepSF divFac dt s : Int) SF SF_pos := by
  unfold dualStepSF
  split
  · rename_i hlt
    have hc := ceilDivNat_mul_ge (dt * (2 * SSL - s)) (divFac * SSL) (Nat.mul_pos hdiv SSL_pos)
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]
    have hsf : (0 : Int) ≤ (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (dt : Int) * ((2 * SSL - s : Nat) : Int) ≤
        ((divFac * SSL : Nat) : Int) * (ceilDivNat (dt * (2 * SSL - s)) (divFac * SSL) : Int)) hsf
    push_cast at hm ⊢; grind
  · rename_i hge
    have hc := ceilDivNat_mul_ge (dt * SSL) (divFac * s) (Nat.mul_pos hdiv hs)
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]
    have hsf : (0 : Int) ≤ (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (dt : Int) * (SSL : Int) ≤
        ((divFac * s : Nat) : Int) * (ceilDivNat (dt * SSL) (divFac * s) : Int)) hsf
    push_cast at hm ⊢; grind

/-- Sum of `pieceDual` over ALL `g = 1..n` (`divFac = 2`). -/
theorem sum_pieceDual_all (n : Nat) (hn : 0 < n) :
    ∀ (pt : PhiTree) (lo hi curPhi minS dualAcc phiHi sHi dualEnd : Nat),
      1 ≤ minS →
      checkPhiAux 2 lo hi curPhi minS dualAcc pt = some (phiHi, sHi, dualEnd) →
      Q.sumRange (fun r => pieceDual lo hi pt (Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
        Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos
  | .leaf tLo phiLo s, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hlt⟩, rfl⟩, hms⟩ := hc
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hs : 0 < s := by omega
      have hsub : dualAcc + dualStepSF 2 (hi - lo) s - dualAcc = dualStepSF 2 (hi - lo) s := by omega
      rw [hsub]
      simp only [pieceDual]
      have hpull := Q.sumRange_mul_left (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos)
        (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
      have hsm := sum_max_one_sub_all s hs n hn
      have hm1 := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega :
          Q.zero ≤q qOfScaled ((hi - lo : Nat) : Int) SF SF_pos) hsm
      have hdb := dualStepSF_bound 2 (by decide) (hi - lo) s hs
      have hm2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hdb
      have hsw : qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
          (Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (2 * SSL) (by decide)
                        else qOfScaled (SSL : Int) (2 * s) (by omega))) ≈
          Q.ofNat n * (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
            (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (2 * SSL) (by decide)
             else qOfScaled (SSL : Int) (2 * s) (by omega))) := by
        simp only [Q.mul_def, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le hpull (Q.le_trans hm1 (Q.le_of_eq_of_le hsw hm2))
    · simp at h
  | .node tMid l r, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · cases hl : checkPhiAux 2 lo tMid curPhi minS dualAcc l with
      | none => rw [hl] at h; simp at h
      | some resL =>
        rw [hl] at h
        rcases resL with ⟨midPhi, midS, midDual⟩
        have pL := checkPhiAux_props 2 l lo tMid curPhi minS dualAcc midPhi midS midDual hl
        have pR := checkPhiAux_props 2 r tMid hi midPhi midS midDual phiHi sHi dualEnd h
        have ihL := sum_pieceDual_all n hn l lo tMid curPhi minS dualAcc midPhi midS midDual hmin hl
        have ihR := sum_pieceDual_all n hn r tMid hi midPhi midS midDual phiHi sHi dualEnd (by omega) h
        simp only [pieceDual]
        have hsp := Q.sumRange_add
          (fun k => pieceDual lo tMid l (Q.divPos (Q.ofNat (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
          (fun k => pieceDual tMid hi r (Q.divPos (Q.ofNat (k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
        have hadd := Q.add_le_add ihL ihR
        have hR : Q.ofNat n * qOfScaled ((midDual - dualAcc : Nat) : Int) SF SF_pos +
            Q.ofNat n * qOfScaled ((dualEnd - midDual : Nat) : Int) SF SF_pos ≈
            Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos := by
          have hd : dualEnd - dualAcc = (midDual - dualAcc) + (dualEnd - midDual) := by
            have := pL.2.2.2.1; have := pR.2.2.2.1; omega
          rw [hd]; simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hsp (Q.le_of_le_of_eq hadd hR)
    · simp at h

/-- Sum of `pieceDual` over EVEN entries `2, 4, ..., 2*(n/2)` (`divFac = 4`). -/
theorem sum_pieceDual_evens (n : Nat) (hn : 0 < n) :
    ∀ (pt : PhiTree) (lo hi curPhi minS dualAcc phiHi sHi dualEnd : Nat),
      1 ≤ minS →
      checkPhiAux 4 lo hi curPhi minS dualAcc pt = some (phiHi, sHi, dualEnd) →
      Q.sumRange (fun r => pieceDual lo hi pt (Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≤q
        Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos
  | .leaf tLo phiLo s, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hlt⟩, rfl⟩, hms⟩ := hc
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hs : 0 < s := by omega
      have hsub : dualAcc + dualStepSF 4 (hi - lo) s - dualAcc = dualStepSF 4 (hi - lo) s := by omega
      rw [hsub]
      simp only [pieceDual]
      have hpull := Q.sumRange_mul_left (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos)
        (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)
      have hsm := sum_max_one_sub_evens s hs n hn
      have hm1 := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega :
          Q.zero ≤q qOfScaled ((hi - lo : Nat) : Int) SF SF_pos) hsm
      have hdb := dualStepSF_bound 4 (by decide) (hi - lo) s hs
      have hm2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hdb
      have hsw : qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
          (Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                        else qOfScaled (SSL : Int) (4 * s) (by omega))) ≈
          Q.ofNat n * (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
            (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
             else qOfScaled (SSL : Int) (4 * s) (by omega))) := by
        simp only [Q.mul_def, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le hpull (Q.le_trans hm1 (Q.le_of_eq_of_le hsw hm2))
    · simp at h
  | .node tMid l r, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · cases hl : checkPhiAux 4 lo tMid curPhi minS dualAcc l with
      | none => rw [hl] at h; simp at h
      | some resL =>
        rw [hl] at h
        rcases resL with ⟨midPhi, midS, midDual⟩
        have pL := checkPhiAux_props 4 l lo tMid curPhi minS dualAcc midPhi midS midDual hl
        have pR := checkPhiAux_props 4 r tMid hi midPhi midS midDual phiHi sHi dualEnd h
        have ihL := sum_pieceDual_evens n hn l lo tMid curPhi minS dualAcc midPhi midS midDual hmin hl
        have ihR := sum_pieceDual_evens n hn r tMid hi midPhi midS midDual phiHi sHi dualEnd (by omega) h
        simp only [pieceDual]
        have hsp := Q.sumRange_add
          (fun k => pieceDual lo tMid l (Q.divPos (Q.ofNat (2 * k + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
          (fun k => pieceDual tMid hi r (Q.divPos (Q.ofNat (2 * k + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)
        have hadd := Q.add_le_add ihL ihR
        have hR : Q.ofNat n * qOfScaled ((midDual - dualAcc : Nat) : Int) SF SF_pos +
            Q.ofNat n * qOfScaled ((dualEnd - midDual : Nat) : Int) SF SF_pos ≈
            Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos := by
          have hd : dualEnd - dualAcc = (midDual - dualAcc) + (dualEnd - midDual) := by
            have := pL.2.2.2.1; have := pR.2.2.2.1; omega
          rw [hd]; simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hsp (Q.le_of_le_of_eq hadd hR)
    · simp at h

/-- Sum of `pieceDual` over ODD entries `1, 3, ..., 2*((n+1)/2)-1` (`divFac = 4`, at most `+ (hi - lo)/SF`). -/
theorem sum_pieceDual_odds (n : Nat) (hn : 0 < n) :
    ∀ (pt : PhiTree) (lo hi curPhi minS dualAcc phiHi sHi dualEnd : Nat),
      1 ≤ minS →
      checkPhiAux 4 lo hi curPhi minS dualAcc pt = some (phiHi, sHi, dualEnd) →
      Q.sumRange (fun r => pieceDual lo hi pt (Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≤q
        Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos +
        qOfScaled ((hi - lo : Nat) : Int) SF SF_pos
  | .leaf tLo phiLo s, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hlt⟩, rfl⟩, hms⟩ := hc
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hs : 0 < s := by omega
      have hsub : dualAcc + dualStepSF 4 (hi - lo) s - dualAcc = dualStepSF 4 (hi - lo) s := by omega
      rw [hsub]
      simp only [pieceDual]
      have hpull := Q.sumRange_mul_left (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos)
        (fun r => qPosPart (Q.one - qOfScaled (s : Int) SSL SSL_pos *
          Q.divPos (Q.ofNat (2 * r + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)
      have hsm := sum_max_one_sub_odds s hs n hn
      have hm1 := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega :
          Q.zero ≤q qOfScaled ((hi - lo : Nat) : Int) SF SF_pos) hsm
      have hdb := dualStepSF_bound 4 (by decide) (hi - lo) s hs
      have hm2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hdb
      have hdist : qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
          (Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                        else qOfScaled (SSL : Int) (4 * s) (by omega)) + Q.one) ≈
          Q.ofNat n * (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
            (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
             else qOfScaled (SSL : Int) (4 * s) (by omega))) +
          qOfScaled ((hi - lo : Nat) : Int) SF SF_pos := by
        have hd := Q.left_distrib (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos)
          (Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                        else qOfScaled (SSL : Int) (4 * s) (by omega))) Q.one
        have hsw : qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
            (Q.ofNat n * (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
                          else qOfScaled (SSL : Int) (4 * s) (by omega))) ≈
            Q.ofNat n * (qOfScaled ((hi - lo : Nat) : Int) SF SF_pos *
              (if s < SSL then qOfScaled ((2 * SSL - s : Nat) : Int) (4 * SSL) (by decide)
               else qOfScaled (SSL : Int) (4 * s) (by omega))) := by
          simp only [Q.mul_def, Q.mul, Q.eq]; grind
        exact Q.eq_trans hd (Q.add_eq_add hsw (Q.mul_one _))
      exact Q.le_of_eq_of_le hpull (Q.le_trans hm1 (Q.le_of_eq_of_le hdist (Q.add_le_add hm2 (Q.le_refl _))))
    · simp at h
  | .node tMid l r, lo, hi, curPhi, minS, dualAcc, phiHi, sHi, dualEnd, hmin, h => by
    simp only [checkPhiAux] at h
    split at h
    · rename_i hlt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      cases hl : checkPhiAux 4 lo tMid curPhi minS dualAcc l with
      | none => rw [hl] at h; simp at h
      | some resL =>
        rw [hl] at h
        rcases resL with ⟨midPhi, midS, midDual⟩
        have pL := checkPhiAux_props 4 l lo tMid curPhi minS dualAcc midPhi midS midDual hl
        have pR := checkPhiAux_props 4 r tMid hi midPhi midS midDual phiHi sHi dualEnd h
        have ihL := sum_pieceDual_odds n hn l lo tMid curPhi minS dualAcc midPhi midS midDual hmin hl
        have ihR := sum_pieceDual_odds n hn r tMid hi midPhi midS midDual phiHi sHi dualEnd (by omega) h
        simp only [pieceDual]
        have hsp := Q.sumRange_add
          (fun k => pieceDual lo tMid l (Q.divPos (Q.ofNat (2 * k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
          (fun k => pieceDual tMid hi r (Q.divPos (Q.ofNat (2 * k + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)
        have hadd := Q.add_le_add ihL ihR
        have hR : (Q.ofNat n * qOfScaled ((midDual - dualAcc : Nat) : Int) SF SF_pos + qOfScaled ((tMid - lo : Nat) : Int) SF SF_pos) +
            (Q.ofNat n * qOfScaled ((dualEnd - midDual : Nat) : Int) SF SF_pos + qOfScaled ((hi - tMid : Nat) : Int) SF SF_pos) ≈
            Q.ofNat n * qOfScaled ((dualEnd - dualAcc : Nat) : Int) SF SF_pos + qOfScaled ((hi - lo : Nat) : Int) SF SF_pos := by
          have hd : dualEnd - dualAcc = (midDual - dualAcc) + (dualEnd - midDual) := by
            have := pL.2.2.2.1; have := pR.2.2.2.1; omega
          have ht : hi - lo = (tMid - lo) + (hi - tMid) := by omega
          rw [hd, ht]; simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hsp (Q.le_of_le_of_eq hadd hR)
    · simp at h

/-! ## Section 3: Pre-Shifted Pure-`Nat` `FlatRow` & Unrolled Bin Evaluators -/

/-- Flat pre-shifted trig row (`c_nat = c + 2*SC`, `s_nat = s + 2*SC`, all `≤ 4*SC`).
    `r5` and `r12` eliminate `List.cons`/`Prod.mk` overhead in Lean 4's kernel; `gen` covers any `K`. -/
inductive FlatRow where
  | r5 (c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 : Nat)
  | r12 (c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 : Nat)
  | gen (xs : List (Nat × Nat))

def FlatRow.toList : FlatRow → List (Nat × Nat)
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 =>
    [(c1, s1), (c2, s2), (c3, s3), (c4, s4), (c5, s5)]
  | .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 =>
    [(c1, s1), (c2, s2), (c3, s3), (c4, s4), (c5, s5), (c6, s6),
     (c7, s7), (c8, s8), (c9, s9), (c10, s10), (c11, s11), (c12, s12)]
  | .gen xs => xs

def checkShiftPairs : List (Int × Int) → List (Nat × Nat) → Bool
  | [], [] => true
  | (c, s) :: is, (cn, sn) :: ns =>
    (c + (TWO_SC : Int) == (cn : Int)) && (s + (TWO_SC : Int) == (sn : Int)) &&
    Nat.ble cn (4 * SC) && Nat.ble sn (4 * SC) && checkShiftPairs is ns
  | _, _ => false

def checkShiftRows : List (List (Int × Int)) → List FlatRow → Bool
  | [], [] => true
  | ir :: irs, fr :: frs => checkShiftPairs ir fr.toList && checkShiftRows irs frs
  | _, _ => false

/-- Checked ONCE in `checkHeaderCore`: verifies that `natRowsLvls[lvl]` matches `strideList (2^lvl) irows`. -/
def checkStridedNatRowsGo (irows : List (List (Int × Int))) (lvl : Nat) : List (List FlatRow) → Bool
  | [] => true
  | frows :: rest =>
    checkShiftRows (strideList (2 ^ lvl) irows) frows && checkStridedNatRowsGo irows (lvl + 1) rest

theorem checkShiftPairs_sound :
    ∀ (is : List (Int × Int)) (ns : List (Nat × Nat)),
      checkShiftPairs is ns = true →
      is.length = ns.length ∧
      ∀ i, i < is.length →
        (is.getD i (0, 0)).1 + (TWO_SC : Int) = ((ns.getD i (0, 0)).1 : Int) ∧
        (is.getD i (0, 0)).2 + (TWO_SC : Int) = ((ns.getD i (0, 0)).2 : Int) ∧
        (ns.getD i (0, 0)).1 ≤ 4 * SC ∧ (ns.getD i (0, 0)).2 ≤ 4 * SC
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | (c, s) :: is, (cn, sn) :: ns, h => by
    simp only [checkShiftPairs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hc, hs⟩, hcb⟩, hsb⟩, hrest⟩ := h
    have ih := checkShiftPairs_sound is ns hrest
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨hc, hs, Nat.le_of_ble_eq_true hcb, Nat.le_of_ble_eq_true hsb⟩
    | succ i' => exact ih.2 i' (by simp at hi; omega)
  | [], _ :: _, h => by simp [checkShiftPairs] at h
  | _ :: _, [], h => by simp [checkShiftPairs] at h

theorem checkShiftRows_sound :
    ∀ (irs : List (List (Int × Int))) (frs : List FlatRow),
      checkShiftRows irs frs = true →
      irs.length = frs.length ∧
      ∀ j, j < irs.length → checkShiftPairs (irs.getD j []) (frs.getD j (.gen [])).toList = true
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | ir :: irs, fr :: frs, h => by
    simp only [checkShiftRows, Bool.and_eq_true] at h
    have ih := checkShiftRows_sound irs frs h.2
    refine ⟨by simp [ih.1], fun j hj => ?_⟩
    cases j with
    | zero => exact h.1
    | succ j' => exact ih.2 j' (by simp at hj; omega)
  | [], _ :: _, h => by simp [checkShiftRows] at h
  | _ :: _, [], h => by simp [checkShiftRows] at h

theorem checkStridedNatRowsGo_sound (irows : List (List (Int × Int))) :
    ∀ (lvl : Nat) (lvls : List (List FlatRow)),
      checkStridedNatRowsGo irows lvl lvls = true →
      ∀ j, j < lvls.length → checkShiftRows (strideList (2 ^ (lvl + j)) irows) (lvls.getD j []) = true
  | _, [], _ => fun _ h => by simp at h
  | lvl, frows :: rest, h => by
    simp only [checkStridedNatRowsGo, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have ih := checkStridedNatRowsGo_sound irows (lvl + 1) rest h.2 j' (by simp at hj; omega)
      simp only [List.getD_cons_succ]
      simpa only [show lvl + 1 + j' = lvl + (j' + 1) by omega] using ih

/-- Pure-`Nat` split-coefficient record (`kc_i = kcp_i - kcn_i`, `ks_i = ksp_i - ksn_i`). -/
structure SplitCoeffs where
  kcp   : List Nat
  kcn   : List Nat
  ksp   : List Nat
  ksn   : List Nat
  biasP : Nat
  biasN : Nat

def checkSplitGo : List Int → List Int → List Nat → List Nat → List Nat → List Nat → Nat → Int → Int → Option (Nat × Int × Int)
  | [], [], [], [], [], [], l1, sP, sN => some (l1, sP, sN)
  | c :: cs, s :: ss', cp :: cps, cn :: cns, sp :: sps, sn :: sns, l1, sP, sN =>
    if c == (cp : Int) - (cn : Int) && s == (sp : Int) - (sn : Int) then
      checkSplitGo cs ss' cps cns sps sns (l1 + cp + cn + sp + sn) (sP + c + s) (sN + c - s)
    else none
  | _, _, _, _, _, _, _, _, _ => none

def checkSplitCoeffs (K : Nat) (kc ks : List Int) (sc : SplitCoeffs) : Bool :=
  if kc.isEmpty && ks.isEmpty then
    sc.kcp.isEmpty && sc.kcn.isEmpty && sc.ksp.isEmpty && sc.ksn.isEmpty &&
    (sc.biasP == YSHIFT * SF * SC) && (sc.biasN == YSHIFT * SF * SC)
  else
    (kc.length == K) && (ks.length == K) &&
    match checkSplitGo kc ks sc.kcp sc.kcn sc.ksp sc.ksn 0 0 0 with
    | none => false
    | some (l1, sP, sN) =>
      Nat.ble (2 * l1) (YSHIFT * SF) &&
      ((sc.biasP : Int) == ((YSHIFT * SF : Int) - 2 * sP) * (SC : Int)) &&
      ((sc.biasN : Int) == ((YSHIFT * SF : Int) - 2 * sN) * (SC : Int))

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_shift (f : Nat → Nat) :
    ∀ m : Nat, sumNat f (m + 1) = f 0 + sumNat (fun k => f (k + 1)) m
  | 0 => by simp [sumNat]
  | m + 1 => by
    change sumNat f (m + 1) + f (m + 1) = f 0 + (sumNat (fun k => f (k + 1)) m + f (m + 1))
    rw [sumNat_shift f m]; omega

private theorem checkSplitGo_sound :
    ∀ (kc ks : List Int) (kcp kcn ksp ksn : List Nat) (l1 : Nat) (sP sN : Int) (l1' : Nat) (sP' sN' : Int),
      checkSplitGo kc ks kcp kcn ksp ksn l1 sP sN = some (l1', sP', sN') →
      kc.length = ks.length ∧ kcp.length = kc.length ∧ kcn.length = kc.length ∧
      ksp.length = kc.length ∧ ksn.length = kc.length ∧
      l1' = l1 + sumNat (fun i => kcp.getD i 0 + kcn.getD i 0 + ksp.getD i 0 + ksn.getD i 0) kc.length ∧
      sP' = sP + sumInt (fun i => kc.getD i 0 + ks.getD i 0) kc.length ∧
      sN' = sN + sumInt (fun i => kc.getD i 0 - ks.getD i 0) kc.length ∧
      ∀ i, i < kc.length →
        kc.getD i 0 = (kcp.getD i 0 : Int) - (kcn.getD i 0 : Int) ∧
        ks.getD i 0 = (ksp.getD i 0 : Int) - (ksn.getD i 0 : Int)
  | [], [], [], [], [], [], l1, sP, sN, l1', sP', sN', h => by
    simp only [checkSplitGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [sumNat], by simp [sumInt], by simp [sumInt], fun _ hi => by simp at hi⟩
  | c :: cs, s :: ss', cp :: cps, cn :: cns, sp :: sps, sn :: sns, l1, sP, sN, l1', sP', sN', h => by
    simp only [checkSplitGo] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have ih := checkSplitGo_sound cs ss' cps cns sps sns (l1 + cp + cn + sp + sn) (sP + c + s) (sN + c - s) l1' sP' sN' h
      obtain ⟨h1, h2, h3, h4, h5, hl1, hsP, hsN, hall⟩ := ih
      refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; rw [sumNat_shift]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
      · simp only [List.length_cons]; rw [sumInt_shift]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
      · simp only [List.length_cons]; rw [sumInt_shift]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
      · intro i hi; cases i with
        | zero => exact hc
        | succ i' => exact hall i' (by simp at hi; omega)
    · simp at h
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h => by simp [checkSplitGo] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, h => by simp [checkSplitGo] at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp [checkSplitGo] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h => by simp [checkSplitGo] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h => by simp [checkSplitGo] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, h => by simp [checkSplitGo] at h

/-- Generic pure-`Nat` dot product `(ep, en, op, on_)`. -/
def dotNatGen : List Nat → List Nat → List Nat → List Nat → List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | cp :: cps, cn :: cns, sp :: sps, sn :: sns, (rc, rs) :: rrest, ep, en, op, on_ =>
    dotNatGen cps cns sps sns rrest (ep + cp * rc) (en + cn * rc) (op + sp * rs) (on_ + sn * rs)
  | _, _, _, _, _, ep, en, op, on_ => (ep, en, op, on_)

/-- Fast-path unrolled pure-`Nat` dot product dispatching on `FlatRow` (`r5`, `r12`, `gen`). -/
def evalFlatDot (sc : SplitCoeffs) (fr : FlatRow) : Nat × Nat :=
  match sc.kcp, sc.kcn, sc.ksp, sc.ksn, fr with
  | [], [], [], [], _ => (YSHIFT * SF, YSHIFT * SF)
  | [cp1, cp2, cp3, cp4, cp5], [cn1, cn2, cn3, cn4, cn5],
    [sp1, sp2, sp3, sp4, sp5], [sn1, sn2, sn3, sn4, sn5],
    .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 =>
    let ep := cp1*c1 + cp2*c2 + cp3*c3 + cp4*c4 + cp5*c5
    let en := cn1*c1 + cn2*c2 + cn3*c3 + cn4*c4 + cn5*c5
    let op := sp1*s1 + sp2*s2 + sp3*s3 + sp4*s4 + sp5*s5
    let on_ := sn1*s1 + sn2*s2 + sn3*s3 + sn4*s4 + sn5*s5
    ((sc.biasP + ep + op - (en + on_) + SC - 1) / SC,
     (sc.biasN + ep + on_ - (en + op) + SC - 1) / SC)
  | [cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12],
    [cn1, cn2, cn3, cn4, cn5, cn6, cn7, cn8, cn9, cn10, cn11, cn12],
    [sp1, sp2, sp3, sp4, sp5, sp6, sp7, sp8, sp9, sp10, sp11, sp12],
    [sn1, sn2, sn3, sn4, sn5, sn6, sn7, sn8, sn9, sn10, sn11, sn12],
    .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 =>
    let ep := cp1*c1 + cp2*c2 + cp3*c3 + cp4*c4 + cp5*c5 + cp6*c6 + cp7*c7 + cp8*c8 + cp9*c9 + cp10*c10 + cp11*c11 + cp12*c12
    let en := cn1*c1 + cn2*c2 + cn3*c3 + cn4*c4 + cn5*c5 + cn6*c6 + cn7*c7 + cn8*c8 + cn9*c9 + cn10*c10 + cn11*c11 + cn12*c12
    let op := sp1*s1 + sp2*s2 + sp3*s3 + sp4*s4 + sp5*s5 + sp6*s6 + sp7*s7 + sp8*s8 + sp9*s9 + sp10*s10 + sp11*s11 + sp12*s12
    let on_ := sn1*s1 + sn2*s2 + sn3*s3 + sn4*s4 + sn5*s5 + sn6*s6 + sn7*s7 + sn8*s8 + sn9*s9 + sn10*s10 + sn11*s11 + sn12*s12
    ((sc.biasP + ep + op - (en + on_) + SC - 1) / SC,
     (sc.biasN + ep + on_ - (en + op) + SC - 1) / SC)
  | kcp, kcn, ksp, ksn, fr =>
    match dotNatGen kcp kcn ksp ksn fr.toList 0 0 0 0 with
    | (ep, en, op, on_) =>
      ((sc.biasP + ep + op - (en + on_) + SC - 1) / SC,
       (sc.biasN + ep + on_ - (en + op) + SC - 1) / SC)

private theorem dotNatGen_eq :
    ∀ (kcp kcn ksp ksn : List Nat) (ns : List (Nat × Nat)) (ep en op on_ : Nat),
      kcp.length = ns.length → kcn.length = ns.length →
      ksp.length = ns.length → ksn.length = ns.length →
      dotNatGen kcp kcn ksp ksn ns ep en op on_ =
        (ep + sumNat (fun i => kcp.getD i 0 * (ns.getD i (0, 0)).1) ns.length,
         en + sumNat (fun i => kcn.getD i 0 * (ns.getD i (0, 0)).1) ns.length,
         op + sumNat (fun i => ksp.getD i 0 * (ns.getD i (0, 0)).2) ns.length,
         on_ + sumNat (fun i => ksn.getD i 0 * (ns.getD i (0, 0)).2) ns.length)
  | [], [], [], [], [], ep, en, op, on_, _, _, _, _ => by simp [dotNatGen, sumNat]
  | cp :: cps, cn :: cns, sp :: sps, sn :: sns, (rc, rs) :: rrest, ep, en, op, on_, h1, h2, h3, h4 => by
    simp only [List.length_cons] at h1 h2 h3 h4
    have ih := dotNatGen_eq cps cns sps sns rrest (ep + cp * rc) (en + cn * rc) (op + sp * rs) (on_ + sn * rs)
      (by omega) (by omega) (by omega) (by omega)
    simp only [dotNatGen, List.length_cons, ih, sumNat_shift, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  | [], _, _, _, _ :: _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _ :: _, _, _, _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _ :: _, _, _, _, _, _, _, h3, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, [], _ :: _, _, _, _, _, _, _, _, h4 => by simp at h4
  | _ :: _, _, _, _, [], _, _, _, _, h1, _, _, _ => by simp at h1

private theorem list_len_5 {α : Type} : ∀ (l : List α), l.length = 5 →
    ∃ a1 a2 a3 a4 a5, l = [a1, a2, a3, a4, a5]
  | [a1, a2, a3, a4, a5], _ => ⟨a1, a2, a3, a4, a5, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

private theorem list_len_12 {α : Type} : ∀ (l : List α), l.length = 12 →
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, l = [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  | [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12], _ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

theorem evalFlatDot_eq_gen (sc : SplitCoeffs) (fr : FlatRow)
    (h1 : sc.kcp.length = fr.toList.length ∨ (sc.kcp = [] ∧ sc.kcn = [] ∧ sc.ksp = [] ∧ sc.ksn = []))
    (h2 : sc.kcn.length = sc.kcp.length) (h3 : sc.ksp.length = sc.kcp.length) (h4 : sc.ksn.length = sc.kcp.length) :
    evalFlatDot sc fr =
      if sc.kcp = [] then (YSHIFT * SF, YSHIFT * SF)
      else
        match dotNatGen sc.kcp sc.kcn sc.ksp sc.ksn fr.toList 0 0 0 0 with
        | (ep, en, op, on_) =>
          ((sc.biasP + ep + op - (en + on_) + SC - 1) / SC,
           (sc.biasN + ep + on_ - (en + op) + SC - 1) / SC) := by
  rcases sc with ⟨kcp, kcn, ksp, ksn, bP, bN⟩
  dsimp only at h1 h2 h3 h4 ⊢
  cases kcp with
  | nil =>
    have hcn : kcn = [] := List.eq_nil_of_length_eq_zero (by simpa using h2)
    have hsp : ksp = [] := List.eq_nil_of_length_eq_zero (by simpa using h3)
    have hsn : ksn = [] := List.eq_nil_of_length_eq_zero (by simpa using h4)
    subst hcn hsp hsn; simp [evalFlatDot]
  | cons cp1 cps =>
    simp only [reduceCtorEq, ↓reduceIte]
    cases fr with
    | gen xs =>
      cases cps <;> simp only [evalFlatDot, FlatRow.toList]
      all_goals (try cases kcn <;> simp only [evalFlatDot])
      all_goals (try cases ksp <;> simp only [evalFlatDot])
      all_goals (try cases ksn <;> simp only [evalFlatDot])
      all_goals rfl
    | r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 =>
      have hlen : (cp1 :: cps).length = 5 := by
        rcases h1 with h1 | h1
        · simpa [FlatRow.toList] using h1
        · simp at h1
      rcases list_len_5 (cp1 :: cps) hlen with ⟨a1, a2, a3, a4, a5, hcp⟩
      rcases list_len_5 kcn (by omega) with ⟨b1, b2, b3, b4, b5, hcn⟩
      rcases list_len_5 ksp (by omega) with ⟨d1, d2, d3, d4, d5, hsp⟩
      rcases list_len_5 ksn (by omega) with ⟨e1, e2, e3, e4, e5, hsn⟩
      rw [hcp, hcn, hsp, hsn]
      simp only [evalFlatDot, dotNatGen, FlatRow.toList, Nat.zero_add]
    | r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 =>
      have hlen : (cp1 :: cps).length = 12 := by
        rcases h1 with h1 | h1
        · simpa [FlatRow.toList] using h1
        · simp at h1
      rcases list_len_12 (cp1 :: cps) hlen with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hcp⟩
      rcases list_len_12 kcn (by omega) with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hcn⟩
      rcases list_len_12 ksp (by omega) with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hsp⟩
      rcases list_len_12 ksn (by omega) with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, hsn⟩
      rw [hcp, hcn, hsp, hsn]
      simp only [evalFlatDot, dotNatGen, FlatRow.toList, Nat.zero_add]

/-- Soundness of `evalFlatDot`: exact upper bound on `∑ (kc_i cos_i ± ks_i sin_i) + YSHIFT`! -/
theorem evalFlatDot_bounds (K : Nat) (kc ks : List Int) (sc : SplitCoeffs)
    (irow : List (Int × Int)) (fr : FlatRow)
    (hrow_len : irow.length = K)
    (hshift : checkShiftPairs irow fr.toList = true)
    (hsp : checkSplitCoeffs K kc ks sc = true) :
    let (yHi, yLo) := evalFlatDot sc fr
    Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re +
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K +
      Q.ofNat YSHIFT ≤q qOfScaled (yHi : Int) SF SF_pos ∧
    Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re -
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K +
      Q.ofNat YSHIFT ≤q qOfScaled (yLo : Int) SF SF_pos := by
  have ⟨hslen, hsall⟩ := checkShiftPairs_sound irow fr.toList hshift
  unfold checkSplitCoeffs at hsp
  split at hsp
  · rename_i hemp
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hemp hsp
    obtain ⟨hkc, hks⟩ := hemp
    obtain ⟨⟨⟨⟨⟨hcp, hcn⟩, hsp'⟩, hsn⟩, _⟩, _⟩ := hsp
    subst hkc hks
    have hev : evalFlatDot sc fr = (YSHIFT * SF, YSHIFT * SF) := by
      have := evalFlatDot_eq_gen sc fr (Or.inr ⟨hcp, hcn, hsp', hsn⟩) (by simp [hcp, hcn]) (by simp [hcp, hsp']) (by simp [hcp, hsn])
      simpa [hcp] using this
    rw [hev]; dsimp only
    have h0a : Q.sumRange (fun i =>
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re +
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K ≈ Q.zero := by
      refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) K fun _ _ => ?_)
        (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
      simp only [List.getD_nil, qOfScaled, qcOfInt, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
    have h0b : Q.sumRange (fun i =>
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re -
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K ≈ Q.zero := by
      refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) K fun _ _ => ?_)
        (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
      simp only [List.getD_nil, qOfScaled, qcOfInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    have hy : Q.zero + Q.ofNat YSHIFT ≤q qOfScaled ((YSHIFT * SF : Nat) : Int) SF SF_pos := by
      simp only [qOfScaled, Q.add_def, Q.zero, Q.ofInt, Q.ofNat, Q.add, Q.le]; decide
    exact ⟨Q.le_of_eq_of_le (Q.add_eq_add h0a (Q.eq_refl _)) hy,
           Q.le_of_eq_of_le (Q.add_eq_add h0b (Q.eq_refl _)) hy⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    obtain ⟨⟨hkcK, hksK⟩, hmatch⟩ := hsp
    cases hgo : checkSplitGo kc ks sc.kcp sc.kcn sc.ksp sc.ksn 0 0 0 with
    | none => rw [hgo] at hmatch; simp at hmatch
    | some res =>
      rw [hgo] at hmatch
      rcases res with ⟨l1, sP, sN⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨hl1_le, hbP⟩, hbN⟩ := hmatch
      have hl1_le' : 2 * l1 ≤ YSHIFT * SF := Nat.le_of_ble_eq_true hl1_le
      have ⟨_, hcpL, hcnL, hspL, hsnL, hl1_eq, hsP_eq, hsN_eq, hall⟩ :=
        checkSplitGo_sound kc ks sc.kcp sc.kcn sc.ksp sc.ksn 0 0 0 l1 sP sN hgo
      simp only [Nat.zero_add, Int.zero_add] at hl1_eq hsP_eq hsN_eq
      rw [hkcK] at hcpL hcnL hspL hsnL hl1_eq hsP_eq hsN_eq hall
      have hfl : fr.toList.length = K := by omega
      have hdot := dotNatGen_eq sc.kcp sc.kcn sc.ksp sc.ksn fr.toList 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.zero_add, hfl] at hdot
      have hev := evalFlatDot_eq_gen sc fr (Or.inl (by omega)) (by omega) (by omega) (by omega)
      rw [hev]
      by_cases hK0 : K = 0
      · subst hK0
        have hcp0 : sc.kcp = [] := List.eq_nil_of_length_eq_zero hcpL
        simp only [hcp0, ↓reduceIte, Q.sumRange]
        have hy : Q.zero + Q.ofNat YSHIFT ≤q qOfScaled ((YSHIFT * SF : Nat) : Int) SF SF_pos := by
          simp only [qOfScaled, Q.add_def, Q.zero, Q.ofInt, Q.ofNat, Q.add, Q.le]; decide
        exact ⟨hy, hy⟩
      · have hne : sc.kcp ≠ [] := by intro h; simp [h] at hcpL; omega
        simp only [hne, ↓reduceIte]
        rw [hdot]; dsimp only
        -- Exact integer identities for `ep, en, op, on_` vs `∑ kc_i c_i ± ks_i s_i`!
        let ep := sumNat (fun i => sc.kcp.getD i 0 * (fr.toList.getD i (0, 0)).1) K
        let en := sumNat (fun i => sc.kcn.getD i 0 * (fr.toList.getD i (0, 0)).1) K
        let op := sumNat (fun i => sc.ksp.getD i 0 * (fr.toList.getD i (0, 0)).2) K
        let on_ := sumNat (fun i => sc.ksn.getD i 0 * (fr.toList.getD i (0, 0)).2) K
        let sCC := sumInt (fun i => kc.getD i 0 * (irow.getD i (0, 0)).1) K
        let sSS := sumInt (fun i => ks.getD i 0 * (irow.getD i (0, 0)).2) K
        -- Prove exact sum identities and |sCC ± sSS| <= 2 * SC * l1 by induction on K!
        have hid : ∀ m, m ≤ K →
            ((sumNat (fun i => sc.kcp.getD i 0 * (fr.toList.getD i (0, 0)).1) m : Nat) : Int) -
            ((sumNat (fun i => sc.kcn.getD i 0 * (fr.toList.getD i (0, 0)).1) m : Nat) : Int) =
            sumInt (fun i => kc.getD i 0 * (irow.getD i (0, 0)).1) m +
            (TWO_SC : Int) * sumInt (fun i => kc.getD i 0) m ∧
            ((sumNat (fun i => sc.ksp.getD i 0 * (fr.toList.getD i (0, 0)).2) m : Nat) : Int) -
            ((sumNat (fun i => sc.ksn.getD i 0 * (fr.toList.getD i (0, 0)).2) m : Nat) : Int) =
            sumInt (fun i => ks.getD i 0 * (irow.getD i (0, 0)).2) m +
            (TWO_SC : Int) * sumInt (fun i => ks.getD i 0) m ∧
            -(2 * (SC : Int) * (sumNat (fun i => sc.kcp.getD i 0 + sc.kcn.getD i 0 + sc.ksp.getD i 0 + sc.ksn.getD i 0) m : Int)) ≤
              sumInt (fun i => kc.getD i 0 * (irow.getD i (0, 0)).1) m + sumInt (fun i => ks.getD i 0 * (irow.getD i (0, 0)).2) m ∧
            -(2 * (SC : Int) * (sumNat (fun i => sc.kcp.getD i 0 + sc.kcn.getD i 0 + sc.ksp.getD i 0 + sc.ksn.getD i 0) m : Int)) ≤
              sumInt (fun i => kc.getD i 0 * (irow.getD i (0, 0)).1) m - sumInt (fun i => ks.getD i 0 * (irow.getD i (0, 0)).2) m := by
          intro m hm
          induction m with
          | zero => simp [sumNat, sumInt]
          | succ m ih =>
            have ⟨h1, h2, h3, h4⟩ := ih (by omega)
            have ⟨hc_m, hs_m⟩ := hall m (by omega)
            have ⟨hrc, hrs, hrc_le, hrs_le⟩ := hsall m (by omega)
            simp only [sumNat, sumInt]; push_cast
            have htw : (TWO_SC : Int) = 2 * (SC : Int) := by unfold TWO_SC; push_cast; omega
            have hbd_c : -(2 * (SC : Int) * ((sc.kcp.getD m 0 : Int) + (sc.kcn.getD m 0 : Int))) ≤
                kc.getD m 0 * (irow.getD m (0, 0)).1 := by
              have hci : -(2 * (SC : Int)) ≤ (irow.getD m (0, 0)).1 ∧ (irow.getD m (0, 0)).1 ≤ 2 * (SC : Int) := by omega
              rw [hc_m]
              have ha : -(2 * (SC : Int) * (sc.kcp.getD m 0 : Int)) ≤ (sc.kcp.getD m 0 : Int) * (irow.getD m (0, 0)).1 := by
                have := Int.mul_le_mul_of_nonneg_left hci.1 (Int.natCast_nonneg (sc.kcp.getD m 0)); grind
              have hb : -(2 * (SC : Int) * (sc.kcn.getD m 0 : Int)) ≤ -((sc.kcn.getD m 0 : Int) * (irow.getD m (0, 0)).1) := by
                have := Int.mul_le_mul_of_nonneg_left hci.2 (Int.natCast_nonneg (sc.kcn.getD m 0)); grind
              grind
            have hbd_s1 : -(2 * (SC : Int) * ((sc.ksp.getD m 0 : Int) + (sc.ksn.getD m 0 : Int))) ≤
                ks.getD m 0 * (irow.getD m (0, 0)).2 := by
              have hsi : -(2 * (SC : Int)) ≤ (irow.getD m (0, 0)).2 ∧ (irow.getD m (0, 0)).2 ≤ 2 * (SC : Int) := by omega
              rw [hs_m]
              have ha : -(2 * (SC : Int) * (sc.ksp.getD m 0 : Int)) ≤ (sc.ksp.getD m 0 : Int) * (irow.getD m (0, 0)).2 := by
                have := Int.mul_le_mul_of_nonneg_left hsi.1 (Int.natCast_nonneg (sc.ksp.getD m 0)); grind
              have hb : -(2 * (SC : Int) * (sc.ksn.getD m 0 : Int)) ≤ -((sc.ksn.getD m 0 : Int) * (irow.getD m (0, 0)).2) := by
                have := Int.mul_le_mul_of_nonneg_left hsi.2 (Int.natCast_nonneg (sc.ksn.getD m 0)); grind
              grind
            have hbd_s2 : -(2 * (SC : Int) * ((sc.ksp.getD m 0 : Int) + (sc.ksn.getD m 0 : Int))) ≤
                -(ks.getD m 0 * (irow.getD m (0, 0)).2) := by
              have hsi : -(2 * (SC : Int)) ≤ (irow.getD m (0, 0)).2 ∧ (irow.getD m (0, 0)).2 ≤ 2 * (SC : Int) := by omega
              rw [hs_m]
              have ha : -(2 * (SC : Int) * (sc.ksp.getD m 0 : Int)) ≤ -((sc.ksp.getD m 0 : Int) * (irow.getD m (0, 0)).2) := by
                have := Int.mul_le_mul_of_nonneg_left hsi.2 (Int.natCast_nonneg (sc.ksp.getD m 0)); grind
              have hb : -(2 * (SC : Int) * (sc.ksn.getD m 0 : Int)) ≤ (sc.ksn.getD m 0 : Int) * (irow.getD m (0, 0)).2 := by
                have := Int.mul_le_mul_of_nonneg_left hsi.1 (Int.natCast_nonneg (sc.ksn.getD m 0)); grind
              grind
            refine ⟨?_, ?_, by grind, by grind⟩
            · rw [hc_m, ← hrc]; grind
            · rw [hs_m, ← hrs]; grind
        have ⟨hCC, hSS, hgeP, hgeN⟩ := hid K (Nat.le_refl K)
        have hsum_add : ∀ (f g : Nat → Int) (m : Nat), sumInt (fun i => f i + g i) m = sumInt f m + sumInt g m := by
          intro f g m; induction m with | zero => rfl | succ m ih => simp [sumInt, ih]; omega
        have hsum_sub : ∀ (f g : Nat → Int) (m : Nat), sumInt (fun i => f i - g i) m = sumInt f m - sumInt g m := by
          intro f g m; induction m with | zero => rfl | succ m ih => simp [sumInt, ih]; omega
        rw [hsum_add] at hsP_eq; rw [hsum_sub] at hsN_eq
        have htw : (TWO_SC : Int) = 2 * (SC : Int) := by unfold TWO_SC; push_cast; omega
        have hnumP : ((sc.biasP + ep + op : Nat) : Int) - ((en + on_ : Nat) : Int) =
            ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC + sSS) := by
          push_cast; rw [hbP, hsP_eq]; dsimp only [ep, en, op, on_, sCC, sSS]; grind
        have hnumN : ((sc.biasN + ep + on_ : Nat) : Int) - ((en + op : Nat) : Int) =
            ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC - sSS) := by
          push_cast; rw [hbN, hsN_eq]; dsimp only [ep, en, op, on_, sCC, sSS]; grind
        have hnnP : en + on_ ≤ sc.biasP + ep + op := by
          have : (0 : Int) ≤ ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC + sSS) := by
            have hsc_nn : (0 : Int) ≤ (SC : Int) := by decide
            have h1 := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hl1_le' : 2 * (l1 : Int) ≤ ((YSHIFT * SF : Nat) : Int)) hsc_nn
            dsimp only [sCC, sSS]; rw [hl1_eq] at h1; grind
          omega
        have hnnN : en + op ≤ sc.biasN + ep + on_ := by
          have : (0 : Int) ≤ ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC - sSS) := by
            have hsc_nn : (0 : Int) ≤ (SC : Int) := by decide
            have h1 := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hl1_le' : 2 * (l1 : Int) ≤ ((YSHIFT * SF : Nat) : Int)) hsc_nn
            dsimp only [sCC, sSS]; rw [hl1_eq] at h1; grind
          omega
        have hceilP : ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC + sSS) ≤
            (SC : Int) * (((sc.biasP + ep + op - (en + on_) + SC - 1) / SC : Nat) : Int) := by
          have hc := ceilDivNat_mul_ge (sc.biasP + ep + op - (en + on_)) SC SC_pos
          unfold ceilDivNat at hc
          have hci : ((sc.biasP + ep + op - (en + on_) : Nat) : Int) ≤
              (SC : Int) * (((sc.biasP + ep + op - (en + on_) + SC - 1) / SC : Nat) : Int) := by exact_mod_cast hc
          have hsub_i : ((sc.biasP + ep + op - (en + on_) : Nat) : Int) =
              ((sc.biasP + ep + op : Nat) : Int) - ((en + on_ : Nat) : Int) := by omega
          rw [← hnumP, ← hsub_i]; exact hci
        have hceilN : ((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC - sSS) ≤
            (SC : Int) * (((sc.biasN + ep + on_ - (en + op) + SC - 1) / SC : Nat) : Int) := by
          have hc := ceilDivNat_mul_ge (sc.biasN + ep + on_ - (en + op)) SC SC_pos
          unfold ceilDivNat at hc
          have hci : ((sc.biasN + ep + on_ - (en + op) : Nat) : Int) ≤
              (SC : Int) * (((sc.biasN + ep + on_ - (en + op) + SC - 1) / SC : Nat) : Int) := by exact_mod_cast hc
          have hsub_i : ((sc.biasN + ep + on_ - (en + op) : Nat) : Int) =
              ((sc.biasN + ep + on_ : Nat) : Int) - ((en + op : Nat) : Int) := by omega
          rw [← hnumN, ← hsub_i]; exact hci
        -- Convert `Q.sumRange` to `qOfScaled (sCC ± sSS) (SF * SC)`
        have hqc : Q.sumRange (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re) K ≈
            qOfScaled sCC (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun _ _ => by simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        have hqs : Q.sumRange (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K ≈
            qOfScaled sSS (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun _ _ => by simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        constructor
        · have heq : Q.sumRange (fun i =>
              qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re +
              qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K + Q.ofNat YSHIFT ≈
              qOfScaled (((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC + sSS)) (SF * SC) SF_SC_pos := by
            have h1 := Q.sumRange_add
              (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re)
              (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K
            refine Q.eq_trans (Q.add_eq_add (Q.eq_trans h1 (Q.add_eq_add hqc hqs)) (Q.eq_refl _)) ?_
            simp only [qOfScaled, Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
          refine Q.le_of_eq_of_le heq ?_
          simp only [qOfScaled, Q.le]
          have hsf : (0 : Int) ≤ (SF : Int) := by decide
          have hm := Int.mul_le_mul_of_nonneg_right hceilP hsf
          push_cast; grind
        · have heq : Q.sumRange (fun i =>
              qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re -
              qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K + Q.ofNat YSHIFT ≈
              qOfScaled (((YSHIFT * SF : Nat) : Int) * (SC : Int) + (sCC - sSS)) (SF * SC) SF_SC_pos := by
            have h1 := Q.sumRange_sub
              (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).re)
              (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (irow.getD i (0, 0))).im) K
            refine Q.eq_trans (Q.add_eq_add (Q.eq_trans h1 (Q.sub_eq_sub hqc hqs)) (Q.eq_refl _)) ?_
            simp only [qOfScaled, Q.add_def, Q.sub_def, Q.neg_def, Q.ofNat, Q.add, Q.sub, Q.neg, Q.eq]; push_cast; grind
          refine Q.le_of_eq_of_le heq ?_
          simp only [qOfScaled, Q.le]
          have hsf : (0 : Int) ≤ (SF : Int) := by decide
          have hm := Int.mul_le_mul_of_nonneg_right hceilN hsf
          push_cast; grind

/-! ### Pure-`Nat` Unrolled Bin Potential Summers (`ALL` & `5:3`) -/

/-- Grid-point `ALL` potential `(evalPhiFull yHi, evalPhiFull yLo)`. -/
def phiGridAll (sc : SplitCoeffs) (t0 tMax : Nat) (pt : PhiTree) (fr : FlatRow) : Nat × Nat :=
  match evalFlatDot sc fr with
  | (yHi, yLo) => (evalPhiFull t0 tMax pt yHi, evalPhiFull t0 tMax pt yLo)

/-- Grid-point `5:3` potential `(max Φ_E(yHiE) Φ_O(yHiO), max Φ_E(yLoE) Φ_O(yLoO))`. -/
def phiGrid53 (scE scO : SplitCoeffs) (t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) (fr : FlatRow) : Nat × Nat :=
  match evalFlatDot scE fr, evalFlatDot scO fr with
  | (hE, lE), (hO, lO) =>
    (maxN (evalPhiFull t0E tME ptE hE) (evalPhiFull t0O tMO ptO hO),
     maxN (evalPhiFull t0E tME ptE lE) (evalPhiFull t0O tMO ptO lO))

/-- Pure-`Nat` single-pass bin potential summer for `ALL` (reference specification). -/
def sumBinsAllPhiGo (sc : SplitCoeffs) (t0 tMax : Nat) (pt : PhiTree)
    (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | r :: rs =>
    match evalFlatDot sc r with
    | (yHi, yLo) =>
      let pHC := evalPhiFull t0 tMax pt yHi
      let pLC := evalPhiFull t0 tMax pt yLo
      sumBinsAllPhiGo sc t0 tMax pt pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs

/-- Pure-`Nat` single-pass bin potential summer for `5:3` (reference specification). -/
def sumBins53PhiGo (scE scO : SplitCoeffs) (t0E tME t0O tMO : Nat) (ptE ptO : PhiTree)
    (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | r :: rs =>
    match evalFlatDot scE r, evalFlatDot scO r with
    | (hE, lE), (hO, lO) =>
      let pHC := maxN (evalPhiFull t0E tME ptE hE) (evalPhiFull t0O tMO ptO hO)
      let pLC := maxN (evalPhiFull t0E tME ptE lE) (evalPhiFull t0O tMO ptO lO)
      sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs

/-! ### Unpacked 1-Arg Kernel-Fast Evaluators (Zero `List` Matching Inside Bin Loops) -/

inductive List5 where
  | mk (a1 a2 a3 a4 a5 : Nat)

def unpack5 : List Nat → Option List5
  | [a1, a2, a3, a4, a5] => some (.mk a1 a2 a3 a4 a5)
  | _ => none

private theorem unpack5_sound : ∀ (l : List Nat) (p : List5), unpack5 l = some p →
    match p with | .mk a1 a2 a3 a4 a5 => l = [a1, a2, a3, a4, a5]
  | [a1, a2, a3, a4, a5], _, h => by simp only [unpack5, Option.some.injEq] at h; subst h; rfl
  | [], _, h => by simp [unpack5] at h
  | [_], _, h => by simp [unpack5] at h
  | [_, _], _, h => by simp [unpack5] at h
  | [_, _, _], _, h => by simp [unpack5] at h
  | [_, _, _, _], _, h => by simp [unpack5] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => by simp [unpack5] at h

inductive List12 where
  | mk (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat)

def unpack12 : List Nat → Option List12
  | [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =>
    some (.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
  | _ => none

private theorem unpack12_sound : ∀ (l : List Nat) (p : List12), unpack12 l = some p →
    match p with
    | .mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      l = [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  | [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12], _, h => by
    simp only [unpack12, Option.some.injEq] at h; subst h; rfl
  | [], _, h => by simp [unpack12] at h
  | [_], _, h => by simp [unpack12] at h
  | [_, _], _, h => by simp [unpack12] at h
  | [_, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _, _, _, _, _], _, h => by simp [unpack12] at h
  | [_, _, _, _, _, _, _, _, _, _, _], _, h => by simp [unpack12] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => by simp [unpack12] at h

/-- 1-arg unpacked 28-mul state for `ALL` (`K = 12`, modes `4, 9, 11` and fixed-sign slots zero). -/
inductive Pack9F where
  | mk (cp2 cp3 cp5 cp6 cp8 cp10 cp12
        cn1 cn6 cn7 cn10
        sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12
        sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
        biasP biasN t0 tMax : Nat) (pt : PhiTree)

/-- 1-arg unpacked 48-mul state for general `ALL` (`K = 12`). -/
inductive Pack12 where
  | mk (cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
        cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
        sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
        sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12
        biasP biasN t0 tMax : Nat) (pt : PhiTree)

def sumAll9FGo (p : Pack9F) (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | .r12 c1 s1 c2 s2 c3 s3 _ _ c5 s5 c6 s6 c7 s7 c8 s8 _ _ c10 s10 _ _ c12 s12 :: rs =>
    match p with
    | .mk cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
          sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12
          sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
          biasP biasN t0 tMax pt =>
      let ep := cp2*c2 + cp3*c3 + cp5*c5 + cp6*c6 + cp8*c8 + cp10*c10 + cp12*c12
      let en := cn1*c1 + cn6*c6 + cn7*c7 + cn10*c10
      let op := sp1*s1 + sp2*s2 + sp3*s3 + sp5*s5 + sp6*s6 + sp7*s7 + sp8*s8 + sp10*s10 + sp12*s12
      let on_ := sn1*s1 + sn2*s2 + sn5*s5 + sn6*s6 + sn7*s7 + sn8*s8 + sn10*s10 + sn12*s12
      let pHC := evalPhiFull t0 tMax pt ((biasP + ep + op - (en + on_) + SC - 1) / SC)
      let pLC := evalPhiFull t0 tMax pt ((biasN + ep + on_ - (en + op) + SC - 1) / SC)
      sumAll9FGo p pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs
  | _ :: _ => PHI_SENTINEL

def sumAll12Go (p : Pack12) (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 :: rs =>
    match p with
    | .mk cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
          cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
          sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
          sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12
          biasP biasN t0 tMax pt =>
      let ep := cp1*c1 + cp2*c2 + cp3*c3 + cp4*c4 + cp5*c5 + cp6*c6 + cp7*c7 + cp8*c8 + cp9*c9 + cp10*c10 + cp11*c11 + cp12*c12
      let en := cn1*c1 + cn2*c2 + cn3*c3 + cn4*c4 + cn5*c5 + cn6*c6 + cn7*c7 + cn8*c8 + cn9*c9 + cn10*c10 + cn11*c11 + cn12*c12
      let op := sp1*s1 + sp2*s2 + sp3*s3 + sp4*s4 + sp5*s5 + sp6*s6 + sp7*s7 + sp8*s8 + sp9*s9 + sp10*s10 + sp11*s11 + sp12*s12
      let on_ := sn1*s1 + sn2*s2 + sn3*s3 + sn4*s4 + sn5*s5 + sn6*s6 + sn7*s7 + sn8*s8 + sn9*s9 + sn10*s10 + sn11*s11 + sn12*s12
      let pHC := evalPhiFull t0 tMax pt ((biasP + ep + op - (en + on_) + SC - 1) / SC)
      let pLC := evalPhiFull t0 tMax pt ((biasN + ep + on_ - (en + op) + SC - 1) / SC)
      sumAll12Go p pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs
  | _ :: _ => PHI_SENTINEL

/-- 1-arg unpacked 28-mul state for `5:3` (`K = 5`, `scO` mode 3 & fixed-sign slots zero). -/
inductive Pack53F where
  | mk (cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 biasPE biasNE
        cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 biasPO biasNO
        t0E tME t0O tMO : Nat) (ptE ptO : PhiTree)

/-- 1-arg unpacked 40-mul state for general `5:3` (`K = 5`). -/
inductive Pack53 where
  | mk (cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
        cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 biasPO biasNO
        t0E tME t0O tMO : Nat) (ptE ptO : PhiTree)

/-- 1-arg unpacked 20-mul state for `5:3` root witnesses where `scO = scZero`. -/
inductive Pack53Zero where
  | mk (cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
        t0E tME pOConst : Nat) (ptE : PhiTree)

def sum53FGo (p : Pack53F) (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs =>
    match p with
    | .mk cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 biasPE biasNE
          cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 biasPO biasNO
          t0E tME t0O tMO ptE ptO =>
      let epE := cpE2*c2 + cpE3*c3 + cpE5*c5
      let enE := cnE1*c1 + cnE2*c2 + cnE3*c3 + cnE4*c4
      let opE := spE1*s1 + spE2*s2 + spE3*s3 + spE4*s4 + spE5*s5
      let onE := snE1*s1 + snE3*s3 + snE4*s4 + snE5*s5
      let epO := cpO2*c2 + cpO5*c5
      let enO := cnO1*c1 + cnO4*c4
      let opO := spO1*s1 + spO2*s2 + spO4*s4 + spO5*s5
      let onO := snO1*s1 + snO2*s2 + snO4*s4 + snO5*s5
      let pHC := maxN (evalPhiFull t0E tME ptE ((biasPE + epE + opE - (enE + onE) + SC - 1) / SC))
                      (evalPhiFull t0O tMO ptO ((biasPO + epO + opO - (enO + onO) + SC - 1) / SC))
      let pLC := maxN (evalPhiFull t0E tME ptE ((biasNE + epE + onE - (enE + opE) + SC - 1) / SC))
                      (evalPhiFull t0O tMO ptO ((biasNO + epO + onO - (enO + opO) + SC - 1) / SC))
      sum53FGo p pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs
  | _ :: _ => PHI_SENTINEL

def sum53Go (p : Pack53) (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs =>
    match p with
    | .mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
          cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 biasPO biasNO
          t0E tME t0O tMO ptE ptO =>
      let epE := cpE1*c1 + cpE2*c2 + cpE3*c3 + cpE4*c4 + cpE5*c5
      let enE := cnE1*c1 + cnE2*c2 + cnE3*c3 + cnE4*c4 + cnE5*c5
      let opE := spE1*s1 + spE2*s2 + spE3*s3 + spE4*s4 + spE5*s5
      let onE := snE1*s1 + snE2*s2 + snE3*s3 + snE4*s4 + snE5*s5
      let epO := cpO1*c1 + cpO2*c2 + cpO3*c3 + cpO4*c4 + cpO5*c5
      let enO := cnO1*c1 + cnO2*c2 + cnO3*c3 + cnO4*c4 + cnO5*c5
      let opO := spO1*s1 + spO2*s2 + spO3*s3 + spO4*s4 + spO5*s5
      let onO := snO1*s1 + snO2*s2 + snO3*s3 + snO4*s4 + snO5*s5
      let pHC := maxN (evalPhiFull t0E tME ptE ((biasPE + epE + opE - (enE + onE) + SC - 1) / SC))
                      (evalPhiFull t0O tMO ptO ((biasPO + epO + opO - (enO + onO) + SC - 1) / SC))
      let pLC := maxN (evalPhiFull t0E tME ptE ((biasNE + epE + onE - (enE + opE) + SC - 1) / SC))
                      (evalPhiFull t0O tMO ptO ((biasNO + epO + onO - (enO + opO) + SC - 1) / SC))
      sum53Go p pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs
  | _ :: _ => PHI_SENTINEL

def sum53ZeroGo (p : Pack53Zero) (pHP pLP acc : Nat) : List FlatRow → Nat
  | [] => acc
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs =>
    match p with
    | .mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
          t0E tME pOConst ptE =>
      let epE := cpE1*c1 + cpE2*c2 + cpE3*c3 + cpE4*c4 + cpE5*c5
      let enE := cnE1*c1 + cnE2*c2 + cnE3*c3 + cnE4*c4 + cnE5*c5
      let opE := spE1*s1 + spE2*s2 + spE3*s3 + spE4*s4 + spE5*s5
      let onE := snE1*s1 + snE2*s2 + snE3*s3 + snE4*s4 + snE5*s5
      let pHC := maxN (evalPhiFull t0E tME ptE ((biasPE + epE + opE - (enE + onE) + SC - 1) / SC)) pOConst
      let pLC := maxN (evalPhiFull t0E tME ptE ((biasNE + epE + onE - (enE + opE) + SC - 1) / SC)) pOConst
      sum53ZeroGo p pHC pLC (acc + maxN pHP pHC + maxN pLP pLC) rs
  | _ :: _ => PHI_SENTINEL

def sumBinsAllPhi (frows : List FlatRow) (sc : SplitCoeffs) (t0 tMax : Nat) (pt : PhiTree) : Option Nat :=
  match frows with
  | r0 :: r1 :: rs =>
    match unpack12 sc.kcp, unpack12 sc.kcn, unpack12 sc.ksp, unpack12 sc.ksn, r0 with
    | some (.mk cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12),
      some (.mk cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12),
      some (.mk sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12),
      some (.mk sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12),
      .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 =>
      let ep0 := cp1*c1 + cp2*c2 + cp3*c3 + cp4*c4 + cp5*c5 + cp6*c6 + cp7*c7 + cp8*c8 + cp9*c9 + cp10*c10 + cp11*c11 + cp12*c12
      let en0 := cn1*c1 + cn2*c2 + cn3*c3 + cn4*c4 + cn5*c5 + cn6*c6 + cn7*c7 + cn8*c8 + cn9*c9 + cn10*c10 + cn11*c11 + cn12*c12
      let op0 := sp1*s1 + sp2*s2 + sp3*s3 + sp4*s4 + sp5*s5 + sp6*s6 + sp7*s7 + sp8*s8 + sp9*s9 + sp10*s10 + sp11*s11 + sp12*s12
      let on0 := sn1*s1 + sn2*s2 + sn3*s3 + sn4*s4 + sn5*s5 + sn6*s6 + sn7*s7 + sn8*s8 + sn9*s9 + sn10*s10 + sn11*s11 + sn12*s12
      let pH0 := evalPhiFull t0 tMax pt ((sc.biasP + ep0 + op0 - (en0 + on0) + SC - 1) / SC)
      let pL0 := evalPhiFull t0 tMax pt ((sc.biasN + ep0 + on0 - (en0 + op0) + SC - 1) / SC)
      let tot :=
        if cp1 == 0 && cp4 == 0 && cp7 == 0 && cp9 == 0 && cp11 == 0 &&
           cn2 == 0 && cn3 == 0 && cn4 == 0 && cn5 == 0 && cn8 == 0 && cn9 == 0 && cn11 == 0 && cn12 == 0 &&
           sp4 == 0 && sp9 == 0 && sp11 == 0 &&
           sn3 == 0 && sn4 == 0 && sn9 == 0 && sn11 == 0 then
          sumAll9FGo
            (.mk cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
                 sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12
                 sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
                 sc.biasP sc.biasN t0 tMax pt)
            pH0 pL0 0 (r1 :: rs)
        else
          sumAll12Go
            (.mk cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
                 cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
                 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
                 sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12
                 sc.biasP sc.biasN t0 tMax pt)
            pH0 pL0 0 (r1 :: rs)
      if tot < PHI_SENTINEL then some tot else none
    | _, _, _, _, _ =>
      match evalFlatDot sc r0 with
      | (yH0, yL0) =>
        let tot := sumBinsAllPhiGo sc t0 tMax pt (evalPhiFull t0 tMax pt yH0) (evalPhiFull t0 tMax pt yL0) 0 (r1 :: rs)
        if tot < PHI_SENTINEL then some tot else none
  | _ => none

def sumBins53Phi (frows : List FlatRow) (scE scO : SplitCoeffs)
    (t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) : Option Nat :=
  match frows with
  | r0 :: r1 :: rs =>
    match unpack5 scE.kcp, unpack5 scE.kcn, unpack5 scE.ksp, unpack5 scE.ksn, r0 with
    | some (.mk cpE1 cpE2 cpE3 cpE4 cpE5),
      some (.mk cnE1 cnE2 cnE3 cnE4 cnE5),
      some (.mk spE1 spE2 spE3 spE4 spE5),
      some (.mk snE1 snE2 snE3 snE4 snE5),
      .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 =>
      let epE0 := cpE1*c1 + cpE2*c2 + cpE3*c3 + cpE4*c4 + cpE5*c5
      let enE0 := cnE1*c1 + cnE2*c2 + cnE3*c3 + cnE4*c4 + cnE5*c5
      let opE0 := spE1*s1 + spE2*s2 + spE3*s3 + spE4*s4 + spE5*s5
      let onE0 := snE1*s1 + snE2*s2 + snE3*s3 + snE4*s4 + snE5*s5
      let pHE0 := evalPhiFull t0E tME ptE ((scE.biasP + epE0 + opE0 - (enE0 + onE0) + SC - 1) / SC)
      let pLE0 := evalPhiFull t0E tME ptE ((scE.biasN + epE0 + onE0 - (enE0 + opE0) + SC - 1) / SC)
      match unpack5 scO.kcp, unpack5 scO.kcn, unpack5 scO.ksp, unpack5 scO.ksn with
      | some (.mk cpO1 cpO2 cpO3 cpO4 cpO5),
        some (.mk cnO1 cnO2 cnO3 cnO4 cnO5),
        some (.mk spO1 spO2 spO3 spO4 spO5),
        some (.mk snO1 snO2 snO3 snO4 snO5) =>
        let epO0 := cpO1*c1 + cpO2*c2 + cpO3*c3 + cpO4*c4 + cpO5*c5
        let enO0 := cnO1*c1 + cnO2*c2 + cnO3*c3 + cnO4*c4 + cnO5*c5
        let opO0 := spO1*s1 + spO2*s2 + spO3*s3 + spO4*s4 + spO5*s5
        let onO0 := snO1*s1 + snO2*s2 + snO3*s3 + snO4*s4 + snO5*s5
        let pH0 := maxN pHE0 (evalPhiFull t0O tMO ptO ((scO.biasP + epO0 + opO0 - (enO0 + onO0) + SC - 1) / SC))
        let pL0 := maxN pLE0 (evalPhiFull t0O tMO ptO ((scO.biasN + epO0 + onO0 - (enO0 + opO0) + SC - 1) / SC))
        let tot :=
          if cpE1 == 0 && snE2 == 0 && cpE4 == 0 && cnE5 == 0 &&
             cpO1 == 0 && cnO2 == 0 && cpO3 == 0 && cnO3 == 0 && spO3 == 0 && snO3 == 0 && cpO4 == 0 && cnO5 == 0 then
            sum53FGo
              (.mk cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 scE.biasP scE.biasN
                   cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 scO.biasP scO.biasN
                   t0E tME t0O tMO ptE ptO)
              pH0 pL0 0 (r1 :: rs)
          else
            sum53Go
              (.mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 scE.biasP scE.biasN
                   cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 scO.biasP scO.biasN
                   t0E tME t0O tMO ptE ptO)
              pH0 pL0 0 (r1 :: rs)
        if tot < PHI_SENTINEL then some tot else none
      | _, _, _, _ =>
        if scO.kcp.isEmpty && scO.kcn.isEmpty && scO.ksp.isEmpty && scO.ksn.isEmpty then
          let pOC := evalPhiFull t0O tMO ptO (YSHIFT * SF)
          let tot := sum53ZeroGo
            (.mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 scE.biasP scE.biasN
                 t0E tME pOC ptE)
            (maxN pHE0 pOC) (maxN pLE0 pOC) 0 (r1 :: rs)
          if tot < PHI_SENTINEL then some tot else none
        else
          match evalFlatDot scO r0 with
          | (hO0, lO0) =>
            let pH0 := maxN pHE0 (evalPhiFull t0O tMO ptO hO0)
            let pL0 := maxN pLE0 (evalPhiFull t0O tMO ptO lO0)
            let tot := sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pH0 pL0 0 (r1 :: rs)
            if tot < PHI_SENTINEL then some tot else none
    | _, _, _, _, _ =>
      match evalFlatDot scE r0, evalFlatDot scO r0 with
      | (hE0, lE0), (hO0, lO0) =>
        let pH0 := maxN (evalPhiFull t0E tME ptE hE0) (evalPhiFull t0O tMO ptO hO0)
        let pL0 := maxN (evalPhiFull t0E tME ptE lE0) (evalPhiFull t0O tMO ptO lO0)
        let tot := sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pH0 pL0 0 (r1 :: rs)
        if tot < PHI_SENTINEL then some tot else none
  | _ => none

private theorem sumAll9FGo_eq_go
    (cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
     sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12
     sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
     biasP biasN t0 tMax : Nat) (pt : PhiTree) :
    ∀ (rows : List FlatRow) (pHP pLP acc : Nat),
      let sc : SplitCoeffs := ⟨[0, cp2, cp3, 0, cp5, cp6, 0, cp8, 0, cp10, 0, cp12],
                               [cn1, 0, 0, 0, 0, cn6, cn7, 0, 0, cn10, 0, 0],
                               [sp1, sp2, sp3, 0, sp5, sp6, sp7, sp8, 0, sp10, 0, sp12],
                               [sn1, sn2, 0, 0, sn5, sn6, sn7, sn8, 0, sn10, 0, sn12], biasP, biasN⟩
      let p : Pack9F := .mk cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
                            sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12
                            sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12 biasP biasN t0 tMax pt
      sumAll9FGo p pHP pLP acc rows < PHI_SENTINEL →
      sumAll9FGo p pHP pLP acc rows = sumBinsAllPhiGo sc t0 tMax pt pHP pLP acc rows
  | [], _, _, _, _ => rfl
  | .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 :: rs, pHP, pLP, acc, hlt => by
    simp only [sumAll9FGo] at hlt ⊢
    simp only [sumBinsAllPhiGo, evalFlatDot, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact sumAll9FGo_eq_go cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
      sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12 sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
      biasP biasN t0 tMax pt rs _ _ _ hlt
  | .r5 _ _ _ _ _ _ _ _ _ _ :: _, _, _, _, hlt => by simp [sumAll9FGo] at hlt
  | .gen _ :: _, _, _, _, hlt => by simp [sumAll9FGo] at hlt

private theorem sumAll12Go_eq_go
    (cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
     cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
     sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
     sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12
     biasP biasN t0 tMax : Nat) (pt : PhiTree) :
    ∀ (rows : List FlatRow) (pHP pLP acc : Nat),
      let sc : SplitCoeffs := ⟨[cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12],
                               [cn1, cn2, cn3, cn4, cn5, cn6, cn7, cn8, cn9, cn10, cn11, cn12],
                               [sp1, sp2, sp3, sp4, sp5, sp6, sp7, sp8, sp9, sp10, sp11, sp12],
                               [sn1, sn2, sn3, sn4, sn5, sn6, sn7, sn8, sn9, sn10, sn11, sn12], biasP, biasN⟩
      let p : Pack12 := .mk cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
                            cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
                            sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
                            sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12 biasP biasN t0 tMax pt
      sumAll12Go p pHP pLP acc rows < PHI_SENTINEL →
      sumAll12Go p pHP pLP acc rows = sumBinsAllPhiGo sc t0 tMax pt pHP pLP acc rows
  | [], _, _, _, _ => rfl
  | .r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 :: rs, pHP, pLP, acc, hlt => by
    simp only [sumAll12Go] at hlt ⊢
    simp only [sumBinsAllPhiGo, evalFlatDot]
    exact sumAll12Go_eq_go cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
      cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
      sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
      sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12 biasP biasN t0 tMax pt rs _ _ _ hlt
  | .r5 _ _ _ _ _ _ _ _ _ _ :: _, _, _, _, hlt => by simp [sumAll12Go] at hlt
  | .gen _ :: _, _, _, _, hlt => by simp [sumAll12Go] at hlt

private theorem sum53FGo_eq_go
    (cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 biasPE biasNE
     cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 biasPO biasNO
     t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) :
    ∀ (rows : List FlatRow) (pHP pLP acc : Nat),
      let scE : SplitCoeffs := ⟨[0, cpE2, cpE3, 0, cpE5], [cnE1, cnE2, cnE3, cnE4, 0],
                                [spE1, spE2, spE3, spE4, spE5], [snE1, 0, snE3, snE4, snE5], biasPE, biasNE⟩
      let scO : SplitCoeffs := ⟨[0, cpO2, 0, 0, cpO5], [cnO1, 0, 0, cnO4, 0],
                                [spO1, spO2, 0, spO4, spO5], [snO1, snO2, 0, snO4, snO5], biasPO, biasNO⟩
      let p : Pack53F := .mk cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 biasPE biasNE
                             cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 biasPO biasNO
                             t0E tME t0O tMO ptE ptO
      sum53FGo p pHP pLP acc rows < PHI_SENTINEL →
      sum53FGo p pHP pLP acc rows = sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pHP pLP acc rows
  | [], _, _, _, _ => rfl
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs, pHP, pLP, acc, hlt => by
    simp only [sum53FGo] at hlt ⊢
    simp only [sumBins53PhiGo, evalFlatDot, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact sum53FGo_eq_go cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 biasPE biasNE
      cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 biasPO biasNO t0E tME t0O tMO ptE ptO rs _ _ _ hlt
  | .r12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :: _, _, _, _, hlt => by simp [sum53FGo] at hlt
  | .gen _ :: _, _, _, _, hlt => by simp [sum53FGo] at hlt

private theorem sum53Go_eq_go
    (cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
     cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 biasPO biasNO
     t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) :
    ∀ (rows : List FlatRow) (pHP pLP acc : Nat),
      let scE : SplitCoeffs := ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5],
                                [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], biasPE, biasNE⟩
      let scO : SplitCoeffs := ⟨[cpO1, cpO2, cpO3, cpO4, cpO5], [cnO1, cnO2, cnO3, cnO4, cnO5],
                                [spO1, spO2, spO3, spO4, spO5], [snO1, snO2, snO3, snO4, snO5], biasPO, biasNO⟩
      let p : Pack53 := .mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
                            cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 biasPO biasNO
                            t0E tME t0O tMO ptE ptO
      sum53Go p pHP pLP acc rows < PHI_SENTINEL →
      sum53Go p pHP pLP acc rows = sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pHP pLP acc rows
  | [], _, _, _, _ => rfl
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs, pHP, pLP, acc, hlt => by
    simp only [sum53Go] at hlt ⊢
    simp only [sumBins53PhiGo, evalFlatDot]
    exact sum53Go_eq_go cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
      cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 biasPO biasNO
      t0E tME t0O tMO ptE ptO rs _ _ _ hlt
  | .r12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :: _, _, _, _, hlt => by simp [sum53Go] at hlt
  | .gen _ :: _, _, _, _, hlt => by simp [sum53Go] at hlt

private theorem sum53ZeroGo_eq_go
    (cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
     biasPO biasNO t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) :
    ∀ (rows : List FlatRow) (pHP pLP acc : Nat),
      let scE : SplitCoeffs := ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5],
                                [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], biasPE, biasNE⟩
      let scO : SplitCoeffs := ⟨[], [], [], [], biasPO, biasNO⟩
      let p : Pack53Zero := .mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
                                t0E tME (evalPhiFull t0O tMO ptO (YSHIFT * SF)) ptE
      sum53ZeroGo p pHP pLP acc rows < PHI_SENTINEL →
      sum53ZeroGo p pHP pLP acc rows = sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO pHP pLP acc rows
  | [], _, _, _, _ => rfl
  | .r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 :: rs, pHP, pLP, acc, hlt => by
    simp only [sum53ZeroGo] at hlt ⊢
    simp only [sumBins53PhiGo, evalFlatDot]
    exact sum53ZeroGo_eq_go cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 biasPE biasNE
      biasPO biasNO t0E tME t0O tMO ptE ptO rs _ _ _ hlt
  | .r12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :: _, _, _, _, hlt => by simp [sum53ZeroGo] at hlt
  | .gen _ :: _, _, _, _, hlt => by simp [sum53ZeroGo] at hlt

private theorem sumBinsAllPhi_sound (frows : List FlatRow) (sc : SplitCoeffs) (t0 tMax : Nat) (pt : PhiTree) (phiSum : Nat)
    (h : sumBinsAllPhi frows sc t0 tMax pt = some phiSum) :
    ∃ r0 r1 rs, frows = r0 :: r1 :: rs ∧ phiSum < PHI_SENTINEL ∧
      phiSum = sumBinsAllPhiGo sc t0 tMax pt (phiGridAll sc t0 tMax pt r0).1 (phiGridAll sc t0 tMax pt r0).2 0 (r1 :: rs) := by
  cases frows with
  | nil => simp [sumBinsAllPhi] at h
  | cons r0 frest =>
    cases frest with
    | nil => simp [sumBinsAllPhi] at h
    | cons r1 rs =>
      refine ⟨r0, r1, rs, rfl, ?_⟩
      rcases sc with ⟨kcp, kcn, ksp, ksn, bP, bN⟩
      unfold sumBinsAllPhi at h; dsimp only at h
      have hfb : (match evalFlatDot ⟨kcp, kcn, ksp, ksn, bP, bN⟩ r0 with
          | (yH0, yL0) =>
            let tot := sumBinsAllPhiGo ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt (evalPhiFull t0 tMax pt yH0) (evalPhiFull t0 tMax pt yL0) 0 (r1 :: rs)
            if tot < PHI_SENTINEL then some tot else none) = some phiSum →
          phiSum < PHI_SENTINEL ∧
          phiSum = sumBinsAllPhiGo ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt
            (phiGridAll ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt r0).1
            (phiGridAll ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt r0).2 0 (r1 :: rs) := by
        intro hm
        have he0 : sumBinsAllPhiGo ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt
              (phiGridAll ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt r0).1
              (phiGridAll ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt r0).2 0 (r1 :: rs) =
            match evalFlatDot ⟨kcp, kcn, ksp, ksn, bP, bN⟩ r0 with
            | (yH0, yL0) => sumBinsAllPhiGo ⟨kcp, kcn, ksp, ksn, bP, bN⟩ t0 tMax pt (evalPhiFull t0 tMax pt yH0) (evalPhiFull t0 tMax pt yL0) 0 (r1 :: rs) := by
          unfold phiGridAll; cases evalFlatDot ⟨kcp, kcn, ksp, ksn, bP, bN⟩ r0; rfl
        rw [he0]; cases hev : evalFlatDot ⟨kcp, kcn, ksp, ksn, bP, bN⟩ r0 with
        | mk yH0 yL0 =>
          rw [hev] at hm; dsimp only at hm ⊢
          split at hm
          · rename_i hlt; simp only [Option.some.injEq] at hm; exact ⟨by omega, hm.symm⟩
          · simp at hm
      cases hcp : unpack12 kcp with
      | none => rw [hcp] at h; exact hfb h
      | some pcp =>
        cases hcn : unpack12 kcn with
        | none => rw [hcp, hcn] at h; exact hfb h
        | some pcn =>
          cases hsp : unpack12 ksp with
          | none => rw [hcp, hcn, hsp] at h; exact hfb h
          | some psp =>
            cases hsn : unpack12 ksn with
            | none => rw [hcp, hcn, hsp, hsn] at h; exact hfb h
            | some psn =>
              cases r0 with
              | r5 _ _ _ _ _ _ _ _ _ _ => rw [hcp, hcn, hsp, hsn] at h; exact hfb h
              | gen _ => rw [hcp, hcn, hsp, hsn] at h; exact hfb h
              | r12 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 c6 s6 c7 s7 c8 s8 c9 s9 c10 s10 c11 s11 c12 s12 =>
                rw [hcp, hcn, hsp, hsn] at h
                rcases pcp with ⟨cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cp12⟩
                rcases pcn with ⟨cn1, cn2, cn3, cn4, cn5, cn6, cn7, cn8, cn9, cn10, cn11, cn12⟩
                rcases psp with ⟨sp1, sp2, sp3, sp4, sp5, sp6, sp7, sp8, sp9, sp10, sp11, sp12⟩
                rcases psn with ⟨sn1, sn2, sn3, sn4, sn5, sn6, sn7, sn8, sn9, sn10, sn11, sn12⟩
                have hkcp := unpack12_sound kcp _ hcp
                have hkcn := unpack12_sound kcn _ hcn
                have hksp := unpack12_sound ksp _ hsp
                have hksn := unpack12_sound ksn _ hsn
                subst hkcp hkcn hksp hksn
                dsimp only at h ⊢
                split at h
                · rename_i hz
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
                  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
                  split at h
                  · rename_i hlt; simp only [Option.some.injEq] at h
                    refine ⟨by omega, ?_⟩
                    rw [← h]
                    exact sumAll9FGo_eq_go cp2 cp3 cp5 cp6 cp8 cp10 cp12 cn1 cn6 cn7 cn10
                      sp1 sp2 sp3 sp5 sp6 sp7 sp8 sp10 sp12 sn1 sn2 sn5 sn6 sn7 sn8 sn10 sn12
                      bP bN t0 tMax pt (r1 :: rs) _ _ 0 hlt
                  · simp at h
                · split at h
                  · rename_i hlt; simp only [Option.some.injEq] at h
                    refine ⟨by omega, ?_⟩
                    rw [← h]
                    exact sumAll12Go_eq_go cp1 cp2 cp3 cp4 cp5 cp6 cp7 cp8 cp9 cp10 cp11 cp12
                      cn1 cn2 cn3 cn4 cn5 cn6 cn7 cn8 cn9 cn10 cn11 cn12
                      sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12
                      sn1 sn2 sn3 sn4 sn5 sn6 sn7 sn8 sn9 sn10 sn11 sn12
                      bP bN t0 tMax pt (r1 :: rs) _ _ 0 hlt
                  · simp at h

private theorem sumBins53Phi_sound (frows : List FlatRow) (scE scO : SplitCoeffs)
    (t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) (phiSum : Nat)
    (h : sumBins53Phi frows scE scO t0E tME t0O tMO ptE ptO = some phiSum) :
    ∃ r0 r1 rs, frows = r0 :: r1 :: rs ∧ phiSum < PHI_SENTINEL ∧
      phiSum = sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO
        (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).1
        (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).2 0 (r1 :: rs) := by
  cases frows with
  | nil => simp [sumBins53Phi] at h
  | cons r0 frest =>
    cases frest with
    | nil => simp [sumBins53Phi] at h
    | cons r1 rs =>
      refine ⟨r0, r1, rs, rfl, ?_⟩
      rcases scE with ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩
      rcases scO with ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩
      unfold sumBins53Phi at h; dsimp only at h
      have hfb : (match evalFlatDot ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ r0, evalFlatDot ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ r0 with
          | (hE0, lE0), (hO0, lO0) =>
            let pH0 := maxN (evalPhiFull t0E tME ptE hE0) (evalPhiFull t0O tMO ptO hO0)
            let pL0 := maxN (evalPhiFull t0E tME ptE lE0) (evalPhiFull t0O tMO ptO lO0)
            let tot := sumBins53PhiGo ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO pH0 pL0 0 (r1 :: rs)
            if tot < PHI_SENTINEL then some tot else none) = some phiSum →
          phiSum < PHI_SENTINEL ∧
          phiSum = sumBins53PhiGo ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO
            (phiGrid53 ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO r0).1
            (phiGrid53 ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO r0).2 0 (r1 :: rs) := by
        intro hm
        have he0 : sumBins53PhiGo ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO
              (phiGrid53 ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO r0).1
              (phiGrid53 ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO r0).2 0 (r1 :: rs) =
            match evalFlatDot ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ r0, evalFlatDot ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ r0 with
            | (hE0, lE0), (hO0, lO0) =>
              sumBins53PhiGo ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO
                (maxN (evalPhiFull t0E tME ptE hE0) (evalPhiFull t0O tMO ptO hO0))
                (maxN (evalPhiFull t0E tME ptE lE0) (evalPhiFull t0O tMO ptO lO0)) 0 (r1 :: rs) := by
          unfold phiGrid53; cases evalFlatDot ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ r0; cases evalFlatDot ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ r0; rfl
        rw [he0]
        cases hevE : evalFlatDot ⟨kcpE, kcnE, kspE, ksnE, bPE, bNE⟩ r0 with
        | mk hE0 lE0 =>
          cases hevO : evalFlatDot ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ r0 with
          | mk hO0 lO0 =>
            rw [hevE, hevO] at hm; dsimp only at hm ⊢
            split at hm
            · rename_i hlt; simp only [Option.some.injEq] at hm; exact ⟨by omega, hm.symm⟩
            · simp at hm
      cases hcpE : unpack5 kcpE with
      | none => rw [hcpE] at h; exact hfb h
      | some pcpE =>
        cases hcnE : unpack5 kcnE with
        | none => rw [hcpE, hcnE] at h; exact hfb h
        | some pcnE =>
          cases hspE : unpack5 kspE with
          | none => rw [hcpE, hcnE, hspE] at h; exact hfb h
          | some pspE =>
            cases hsnE : unpack5 ksnE with
            | none => rw [hcpE, hcnE, hspE, hsnE] at h; exact hfb h
            | some psnE =>
              cases r0 with
              | r12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hcpE, hcnE, hspE, hsnE] at h; exact hfb h
              | gen _ => rw [hcpE, hcnE, hspE, hsnE] at h; exact hfb h
              | r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5 =>
                rw [hcpE, hcnE, hspE, hsnE] at h
                rcases pcpE with ⟨cpE1, cpE2, cpE3, cpE4, cpE5⟩
                rcases pcnE with ⟨cnE1, cnE2, cnE3, cnE4, cnE5⟩
                rcases pspE with ⟨spE1, spE2, spE3, spE4, spE5⟩
                rcases psnE with ⟨snE1, snE2, snE3, snE4, snE5⟩
                have hkcpE := unpack5_sound kcpE _ hcpE
                have hkcnE := unpack5_sound kcnE _ hcnE
                have hkspE := unpack5_sound kspE _ hspE
                have hksnE := unpack5_sound ksnE _ hsnE
                subst hkcpE hkcnE hkspE hksnE
                dsimp only at h ⊢
                have hfbO : (if kcpO.isEmpty && kcnO.isEmpty && kspO.isEmpty && ksnO.isEmpty then
                      let pOC := evalPhiFull t0O tMO ptO (YSHIFT * SF)
                      let tot := sum53ZeroGo
                        (.mk cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 bPE bNE t0E tME pOC ptE)
                        (maxN (evalPhiFull t0E tME ptE ((bPE + (cpE1*c1+cpE2*c2+cpE3*c3+cpE4*c4+cpE5*c5) + (spE1*s1+spE2*s2+spE3*s3+spE4*s4+spE5*s5) - ((cnE1*c1+cnE2*c2+cnE3*c3+cnE4*c4+cnE5*c5) + (snE1*s1+snE2*s2+snE3*s3+snE4*s4+snE5*s5)) + SC - 1) / SC)) pOC)
                        (maxN (evalPhiFull t0E tME ptE ((bNE + (cpE1*c1+cpE2*c2+cpE3*c3+cpE4*c4+cpE5*c5) + (snE1*s1+snE2*s2+snE3*s3+snE4*s4+snE5*s5) - ((cnE1*c1+cnE2*c2+cnE3*c3+cnE4*c4+cnE5*c5) + (spE1*s1+spE2*s2+spE3*s3+spE4*s4+spE5*s5)) + SC - 1) / SC)) pOC)
                        0 (r1 :: rs)
                      if tot < PHI_SENTINEL then some tot else none
                    else
                      match evalFlatDot ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ (.r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5) with
                      | (hO0, lO0) =>
                        let pH0 := maxN (evalPhiFull t0E tME ptE ((bPE + (cpE1*c1+cpE2*c2+cpE3*c3+cpE4*c4+cpE5*c5) + (spE1*s1+spE2*s2+spE3*s3+spE4*s4+spE5*s5) - ((cnE1*c1+cnE2*c2+cnE3*c3+cnE4*c4+cnE5*c5) + (snE1*s1+snE2*s2+snE3*s3+snE4*s4+snE5*s5)) + SC - 1) / SC)) (evalPhiFull t0O tMO ptO hO0)
                        let pL0 := maxN (evalPhiFull t0E tME ptE ((bNE + (cpE1*c1+cpE2*c2+cpE3*c3+cpE4*c4+cpE5*c5) + (snE1*s1+snE2*s2+snE3*s3+snE4*s4+snE5*s5) - ((cnE1*c1+cnE2*c2+cnE3*c3+cnE4*c4+cnE5*c5) + (spE1*s1+spE2*s2+spE3*s3+spE4*s4+spE5*s5)) + SC - 1) / SC)) (evalPhiFull t0O tMO ptO lO0)
                        let tot := sumBins53PhiGo ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5], [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO pH0 pL0 0 (r1 :: rs)
                        if tot < PHI_SENTINEL then some tot else none) = some phiSum →
                    phiSum < PHI_SENTINEL ∧
                    phiSum = sumBins53PhiGo ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5], [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO
                      (phiGrid53 ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5], [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO (.r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5)).1
                      (phiGrid53 ⟨[cpE1, cpE2, cpE3, cpE4, cpE5], [cnE1, cnE2, cnE3, cnE4, cnE5], [spE1, spE2, spE3, spE4, spE5], [snE1, snE2, snE3, snE4, snE5], bPE, bNE⟩ ⟨kcpO, kcnO, kspO, ksnO, bPO, bNO⟩ t0E tME t0O tMO ptE ptO (.r5 c1 s1 c2 s2 c3 s3 c4 s4 c5 s5)).2 0 (r1 :: rs) := by
                  intro hm
                  split at hm
                  · rename_i hemp
                    simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
                    rcases hemp with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                    subst h1 h2 h3 h4
                    dsimp only at hm
                    split at hm
                    · rename_i hlt; simp only [Option.some.injEq] at hm
                      refine ⟨by omega, ?_⟩
                      rw [← hm]
                      exact sum53ZeroGo_eq_go cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 bPE bNE bPO bNO t0E tME t0O tMO ptE ptO (r1 :: rs) _ _ 0 hlt
                    · simp at hm
                  · exact hfb hm
                cases hcpO : unpack5 kcpO with
                | none => rw [hcpO] at h; exact hfbO h
                | some pcpO =>
                  cases hcnO : unpack5 kcnO with
                  | none => rw [hcpO, hcnO] at h; exact hfbO h
                  | some pcnO =>
                    cases hspO : unpack5 kspO with
                    | none => rw [hcpO, hcnO, hspO] at h; exact hfbO h
                    | some pspO =>
                      cases hsnO : unpack5 ksnO with
                      | none => rw [hcpO, hcnO, hspO, hsnO] at h; exact hfbO h
                      | some psnO =>
                        rw [hcpO, hcnO, hspO, hsnO] at h
                        rcases pcpO with ⟨cpO1, cpO2, cpO3, cpO4, cpO5⟩
                        rcases pcnO with ⟨cnO1, cnO2, cnO3, cnO4, cnO5⟩
                        rcases pspO with ⟨spO1, spO2, spO3, spO4, spO5⟩
                        rcases psnO with ⟨snO1, snO2, snO3, snO4, snO5⟩
                        have hkcpO := unpack5_sound kcpO _ hcpO
                        have hkcnO := unpack5_sound kcnO _ hcnO
                        have hkspO := unpack5_sound kspO _ hspO
                        have hksnO := unpack5_sound ksnO _ hsnO
                        subst hkcpO hkcnO hkspO hksnO
                        dsimp only at h ⊢
                        split at h
                        · rename_i hz
                          simp only [Bool.and_eq_true, beq_iff_eq] at hz
                          rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
                          subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
                          split at h
                          · rename_i hlt; simp only [Option.some.injEq] at h
                            refine ⟨by omega, ?_⟩
                            rw [← h]
                            exact sum53FGo_eq_go cpE2 cpE3 cpE5 cnE1 cnE2 cnE3 cnE4 spE1 spE2 spE3 spE4 spE5 snE1 snE3 snE4 snE5 bPE bNE
                              cpO2 cpO5 cnO1 cnO4 spO1 spO2 spO4 spO5 snO1 snO2 snO4 snO5 bPO bNO t0E tME t0O tMO ptE ptO (r1 :: rs) _ _ 0 hlt
                          · simp at h
                        · split at h
                          · rename_i hlt; simp only [Option.some.injEq] at h
                            refine ⟨by omega, ?_⟩
                            rw [← h]
                            exact sum53Go_eq_go cpE1 cpE2 cpE3 cpE4 cpE5 cnE1 cnE2 cnE3 cnE4 cnE5 spE1 spE2 spE3 spE4 spE5 snE1 snE2 snE3 snE4 snE5 bPE bNE
                              cpO1 cpO2 cpO3 cpO4 cpO5 cnO1 cnO2 cnO3 cnO4 cnO5 spO1 spO2 spO3 spO4 spO5 snO1 snO2 snO3 snO4 snO5 bPO bNO t0E tME t0O tMO ptE ptO (r1 :: rs) _ _ 0 hlt
                          · simp at h

private theorem sumBinsAllPhiGo_eq (sc : SplitCoeffs) (t0 tMax : Nat) (pt : PhiTree) :
    ∀ (r0 : FlatRow) (rrest : List FlatRow) (acc : Nat),
      let p0 := phiGridAll sc t0 tMax pt r0
      sumBinsAllPhiGo sc t0 tMax pt p0.1 p0.2 acc rrest =
        acc + sumNat (fun j =>
          let pA := phiGridAll sc t0 tMax pt ((r0 :: rrest).getD j (.gen []))
          let pB := phiGridAll sc t0 tMax pt ((r0 :: rrest).getD (j + 1) (.gen []))
          maxN pA.1 pB.1 + maxN pA.2 pB.2) rrest.length
  | r0, [], acc => by simp [sumBinsAllPhiGo, sumNat]
  | r0, r1 :: rs, acc => by
    have ih := sumBinsAllPhiGo_eq sc t0 tMax pt r1 rs
      (acc + maxN (phiGridAll sc t0 tMax pt r0).1 (phiGridAll sc t0 tMax pt r1).1 +
             maxN (phiGridAll sc t0 tMax pt r0).2 (phiGridAll sc t0 tMax pt r1).2)
    have hstep : sumBinsAllPhiGo sc t0 tMax pt (phiGridAll sc t0 tMax pt r0).1 (phiGridAll sc t0 tMax pt r0).2 acc (r1 :: rs) =
        sumBinsAllPhiGo sc t0 tMax pt (phiGridAll sc t0 tMax pt r1).1 (phiGridAll sc t0 tMax pt r1).2
          (acc + maxN (phiGridAll sc t0 tMax pt r0).1 (phiGridAll sc t0 tMax pt r1).1 +
                 maxN (phiGridAll sc t0 tMax pt r0).2 (phiGridAll sc t0 tMax pt r1).2) rs := by
      simp only [sumBinsAllPhiGo, phiGridAll]
    dsimp only at ih ⊢
    rw [hstep, ih]
    simp only [List.length_cons]
    rw [sumNat_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

private theorem sumBins53PhiGo_eq (scE scO : SplitCoeffs) (t0E tME t0O tMO : Nat) (ptE ptO : PhiTree) :
    ∀ (r0 : FlatRow) (rrest : List FlatRow) (acc : Nat),
      let p0 := phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0
      sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO p0.1 p0.2 acc rrest =
        acc + sumNat (fun j =>
          let pA := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: rrest).getD j (.gen []))
          let pB := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: rrest).getD (j + 1) (.gen []))
          maxN pA.1 pB.1 + maxN pA.2 pB.2) rrest.length
  | r0, [], acc => by simp [sumBins53PhiGo, sumNat]
  | r0, r1 :: rs, acc => by
    have ih := sumBins53PhiGo_eq scE scO t0E tME t0O tMO ptE ptO r1 rs
      (acc + maxN (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).1 (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).1 +
             maxN (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).2 (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).2)
    have hstep : sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO
          (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).1
          (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).2 acc (r1 :: rs) =
        sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO
          (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).1
          (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).2
          (acc + maxN (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).1 (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).1 +
                 maxN (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).2 (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r1).2) rs := by
      simp only [sumBins53PhiGo, phiGrid53]
    dsimp only at ih ⊢
    rw [hstep, ih]
    simp only [List.length_cons]
    rw [sumNat_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

private theorem le_sumNat (f : Nat → Nat) : ∀ (m j : Nat), j < m → f j ≤ sumNat f m
  | 0, _, hj => by omega
  | m + 1, j, hj => by
    simp only [sumNat]
    by_cases hjm : j < m
    · have := le_sumNat f m j hjm; omega
    · have : j = m := by omega
      subst this; omega

private theorem sumNat_eq_sumRange_q (f : Nat → Nat) (S : Nat) (hS : 0 < S) :
    ∀ m : Nat, qOfScaled (sumNat f m : Int) S hS ≈ Q.sumRange (fun j => qOfScaled (f j : Int) S hS) m
  | 0 => by simp only [sumNat, Q.sumRange, qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
  | m + 1 => by
    simp only [sumNat, Q.sumRange]
    have hadd : qOfScaled ((sumNat f m + f m : Nat) : Int) S hS ≈
        qOfScaled (sumNat f m : Int) S hS + qOfScaled (f m : Int) S hS := by
      simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast; grind
    exact Q.eq_trans hadd (Q.add_eq_add (sumNat_eq_sumRange_q f S hS m) (Q.eq_refl _))

/-- Bin potential `φ_bin(r)` reconstructed directly from `phiGrid` values (scale `SSL * SF`). -/
def phiBinOfGrid (pGrid : Nat → Nat × Nat) (Nhalf : Nat) (r : Nat) : Q :=
  if Nhalf ≤ r then
    let j := r - Nhalf
    qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos
  else
    let j := Nhalf - 1 - r
    qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos

theorem sumRange_phiBinOfGrid (pGrid : Nat → Nat × Nat) (Nhalf : Nat) :
    Q.sumRange (phiBinOfGrid pGrid Nhalf) (2 * Nhalf) ≈
      qOfScaled (sumNat (fun j => maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2) Nhalf : Int)
        (SSL * SF) SSL_SF_pos := by
  have hsplit : Q.sumRange (phiBinOfGrid pGrid Nhalf) (2 * Nhalf) ≈
      Q.sumRange (phiBinOfGrid pGrid Nhalf) Nhalf +
      Q.sumRange (fun j => phiBinOfGrid pGrid Nhalf (Nhalf + j)) Nhalf := by
    have e : 2 * Nhalf = Nhalf + Nhalf := by omega
    rw [e]; exact Q.sumRange_split (phiBinOfGrid pGrid Nhalf) Nhalf Nhalf
  have hLo : Q.sumRange (phiBinOfGrid pGrid Nhalf) Nhalf ≈
      Q.sumRange (fun j => qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos) Nhalf := by
    have h1 : Q.sumRange (phiBinOfGrid pGrid Nhalf) Nhalf ≈
        Q.sumRange (fun r => qOfScaled (maxN (pGrid (Nhalf - 1 - r)).2 (pGrid (Nhalf - 1 - r + 1)).2 : Int) (SSL * SF) SSL_SF_pos) Nhalf := by
      apply Q.sumRange_eq; intro r hr
      simp only [phiBinOfGrid, show ¬(Nhalf ≤ r) by omega, ↓reduceIte]; exact Q.eq_refl _
    exact Q.eq_trans h1 (Q.sumRange_rev (fun j => qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos) Nhalf)
  have hHi : Q.sumRange (fun j => phiBinOfGrid pGrid Nhalf (Nhalf + j)) Nhalf ≈
      Q.sumRange (fun j => qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos) Nhalf := by
    apply Q.sumRange_eq; intro j _
    simp only [phiBinOfGrid, show Nhalf ≤ Nhalf + j by omega, ↓reduceIte, show Nhalf + j - Nhalf = j by omega]
    exact Q.eq_refl _
  have hcomb : Q.sumRange (fun j => qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos) Nhalf +
      Q.sumRange (fun j => qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos) Nhalf ≈
      Q.sumRange (fun j => qOfScaled ((maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2 : Nat) : Int)
        (SSL * SF) SSL_SF_pos) Nhalf := by
    refine Q.eq_trans (Q.sumRange_add _ _ Nhalf).symm (Q.sumRange_eq _ _ Nhalf fun j _ => ?_)
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast; grind
  exact Q.eq_trans hsplit (Q.eq_trans (Q.add_eq_add hLo hHi)
    (Q.eq_trans hcomb (sumNat_eq_sumRange_q _ (SSL * SF) SSL_SF_pos Nhalf).symm))

/-! ## Section 4: Master `PhiTree` Kantorovich Sum Theorems (`ALL` & `5:3`) -/

private theorem q_add_right_comm (a b c : Q) : (a + b) + c ≈ (a + c) + b := by
  simp only [Q.add_def, Q.add, Q.eq]; grind

private theorem q_add_cancel_neg (a b : Q) : (a + b) + -b ≈ a := by
  simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind

private theorem q_reassoc_yshift (a b c d y : Q) : ((a + b + c) + d) + y ≈ a + (b + y) + c + d := by
  simp only [Q.add_def, Q.add, Q.eq]; grind

private theorem q_reassoc_yshift2 (a b c d y : Q) : ((a + b + c) + d) + y ≈ a + ((b + y) + c + d) := by
  simp only [Q.add_def, Q.add, Q.eq]; grind

/-- **Master 1-Class (`ALL`) `PhiTree` Kantorovich Bound (ZERO `AnalyticBridge`):**
    Bounds `n * ∑_{i < n} F_exact(P(i))` directly by:
    `n² * (phiSum/(2 N_leaf SSL SF) + (t0 - YSHIFT*SF)/SF + dualEnd/SF + qErrSF/SF) + C_lin * n`. -/
theorem kantorovich_phi_all
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (lvl : Nat) (errW kc ks hyp : List Int) (qErrSF : Int)
    (sc : SplitCoeffs) (frows : List FlatRow)
    (t0 tMax phiHi sHi dualEnd phiSum : Nat) (pt : PhiTree)
    (herrW : checkErrWeightsRow Tab lvl errW = true)
    (hhq : checkHypAndQErr Tab.K kc ks hyp errW qErrSF = true)
    (hshift : checkShiftRows (strideList (2 ^ lvl) Tab.rows) frows = true)
    (hsp : checkSplitCoeffs Tab.K kc ks sc = true)
    (hpt : checkPhiAux 2 t0 tMax 0 1 0 pt = some (phiHi, sHi, dualEnd))
    (hbins : sumBinsAllPhi frows sc t0 tMax pt = some phiSum) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let N_leaf : Nat := Tab.N / 2 ^ lvl
    have hN_pos : 0 < N_leaf := by
      unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
      have hlvl := herrW.1.1
      have hpow : 2 ^ Tab.kN = 2 ^ lvl * 2 ^ (Tab.kN - lvl) := by rw [← Nat.pow_add]; congr 1; omega
      dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
      exact two_pow_pos _
    have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
    ∃ C_lin : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab Tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (Tab.S * Tab.N)
      have hB : 0 < B := (N0_tab_props Tab hok n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      Q.ofNat n * Q.sumRange (fun i =>
        Q.sumRange (fun m0 =>
          qOfScaled (kc.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
          qOfScaled (ks.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) Tab.K) n ≤q
        Q.ofNat (n * n) * (
          qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
          qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + qErrSF) SF SF_pos) +
        Q.ofNat (C_lin * n) := by
  intro hq tw_sub N_leaf hN_pos hD1
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, _, _, _, hrows_len, _, _⟩ := htab
  have hqerr := qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kc ks hyp qErrSF herrW hhq
  obtain ⟨hlvl, _, hhyp, C_th, hCth_nn, hqErr_bd⟩ := hqerr
  let step : Nat := 2 ^ lvl
  let Nhalf_leaf : Nat := Tab.Nhalf / step
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hstep_dvd_Nh : Nhalf_leaf * step = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_comm]
  have h2Nh : 2 * Nhalf_leaf = N_leaf := by
    dsimp [N_leaf, Nhalf_leaf, step]; unfold TrigTable.N TrigTable.Nhalf
    have hpow1 : 2 ^ Tab.kN = 2 ^ lvl * (2 * 2 ^ (Tab.kN - 1 - lvl)) := by
      have e : Tab.kN - lvl = (Tab.kN - 1 - lvl) + 1 := by omega
      have : 2 * 2 ^ (Tab.kN - 1 - lvl) = 2 ^ (Tab.kN - lvl) := by rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow1, hpow2, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
  have hsr_info := strideList_len_and_getD step Nhalf_leaf hstep_pos Tab.rows (by omega)
  have ⟨hf_len, hf_all⟩ := checkShiftRows_sound (strideList step Tab.rows) frows hshift
  have hNh_pos : 0 < Nhalf_leaf := by omega
  -- Extract `phiSum` and `< PHI_SENTINEL` from `sumBinsAllPhi`
  cases frows with
  | nil => simp [sumBinsAllPhi] at hbins
  | cons r0 frest =>
    cases frest with
    | nil => simp [sumBinsAllPhi] at hbins
    | cons r1 rs =>
      have ⟨r0', r1', rs', hfr_eq, hphi_lt, hphi_go⟩ := sumBinsAllPhi_sound (r0 :: r1 :: rs) sc t0 tMax pt phiSum hbins
      simp only [List.cons.injEq] at hfr_eq
      rcases hfr_eq with ⟨rfl, rfl, rfl⟩
      have htot_eq : sumBinsAllPhiGo sc t0 tMax pt (phiGridAll sc t0 tMax pt r0).1 (phiGridAll sc t0 tMax pt r0).2 0 (r1 :: rs) =
          sumNat (fun j =>
            let pA := phiGridAll sc t0 tMax pt ((r0 :: r1 :: rs).getD j (.gen []))
            let pB := phiGridAll sc t0 tMax pt ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
            maxN pA.1 pB.1 + maxN pA.2 pB.2) (r1 :: rs).length := by
        have h := sumBinsAllPhiGo_eq sc t0 tMax pt r0 (r1 :: rs) 0
        simpa only [Nat.zero_add] using h
      have htot_lt : phiSum < PHI_SENTINEL ∧
          phiSum = sumNat (fun j =>
            let pA := phiGridAll sc t0 tMax pt ((r0 :: r1 :: rs).getD j (.gen []))
            let pB := phiGridAll sc t0 tMax pt ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
            maxN pA.1 pB.1 + maxN pA.2 pB.2) Nhalf_leaf := by
        have hlen_rs : (r1 :: rs).length = Nhalf_leaf := by
          have hsr_l := hsr_info.1
          simp only [List.length_cons] at hf_len ⊢; omega
        exact ⟨hphi_lt, by rw [hphi_go, htot_eq, hlen_rs]⟩
      have hp_props := checkPhiAux_props 2 pt t0 tMax 0 1 0 phiHi sHi dualEnd hpt
      let pGrid : Nat → Nat × Nat := fun j => phiGridAll sc t0 tMax pt ((r0 :: r1 :: rs).getD j (.gen []))
      let φ : Nat → Q := phiBinOfGrid pGrid Nhalf_leaf
      have hφ_sum : Q.sumRange φ N_leaf ≈ qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos := by
        rw [← h2Nh, htot_lt.2]; exact sumRange_phiBinOfGrid pGrid Nhalf_leaf
      have hφ_nn : ∀ r, r < N_leaf → Q.zero ≤q φ r := fun r _ => by
        dsimp only [φ, phiBinOfGrid]; split <;> (simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      -- Every grid point `j ≤ Nhalf_leaf` has `yHi_j ≤ tMax` and `yLo_j ≤ tMax`!
      have hy_le_tMax : ∀ j, j ≤ Nhalf_leaf →
          (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).1 ≤ tMax ∧
          (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).2 ≤ tMax := fun j hj => by
        have hlt_grid : (pGrid j).1 < PHI_SENTINEL ∧ (pGrid j).2 < PHI_SENTINEL := by
          have htot1 := htot_lt.1
          have htot2 : phiSum = sumNat (fun j => maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2) Nhalf_leaf := htot_lt.2
          by_cases hjm : j < Nhalf_leaf
          · have hle := le_sumNat (fun j => maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2) Nhalf_leaf j hjm
            have h1 := maxN_le_left (pGrid j).1 (pGrid (j + 1)).1
            have h2 := maxN_le_left (pGrid j).2 (pGrid (j + 1)).2
            omega
          · have hj_eq : j = Nhalf_leaf := by omega
            have hle := le_sumNat (fun k => maxN (pGrid k).1 (pGrid (k + 1)).1 + maxN (pGrid k).2 (pGrid (k + 1)).2) Nhalf_leaf (Nhalf_leaf - 1) (by omega)
            have h1 := maxN_le_right (pGrid (Nhalf_leaf - 1)).1 (pGrid (Nhalf_leaf - 1 + 1)).1
            have h2 := maxN_le_right (pGrid (Nhalf_leaf - 1)).2 (pGrid (Nhalf_leaf - 1 + 1)).2
            rw [show Nhalf_leaf - 1 + 1 = j by omega] at hle h1 h2
            omega
        have h1 : (pGrid j).1 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).1 := rfl
        have h2 : (pGrid j).2 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).2 := rfl
        exact ⟨evalPhiFull_lt_sentinel_le_tMax t0 tMax hp_props.1 pt _ (h1 ▸ hlt_grid.1),
               evalPhiFull_lt_sentinel_le_tMax t0 tMax hp_props.1 pt _ (h2 ▸ hlt_grid.2)⟩
      -- Uniform `O(n)` constant
      let C_q : Q :=
        Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
        Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) +
        totalVar φ N_leaf +
        C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)
      obtain ⟨C_lin, hClin⟩ := q_exists_nat_bound C_q
      refine ⟨C_lin, fun n π hp hn => ?_⟩
      intro T B hB zh
      have hn_pos : 0 < n := by unfold N0_tab at hn; omega
      have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
      obtain ⟨_, hB_lo, hB_hi, _, hB_ge, _⟩ := hprops
      let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
      have ht_nn : Q.zero ≤q t_half := by
        simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      let H_leaf : Nat := step * (Tab.S * B)
      have hH_pos : 0 < H_leaf := Nat.mul_pos hstep_pos (Nat.mul_pos (two_pow_pos Tab.kS) hB)
      have hNH_eq : N_leaf * H_leaf = Tab.S * Tab.N * B := by
        have h2N : 2 * Tab.Nhalf = Tab.N := by
          unfold TrigTable.N TrigTable.Nhalf
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
        have hstep_N : N_leaf * step = Tab.N := by
          calc N_leaf * step = (2 * Nhalf_leaf) * step := by rw [← h2Nh]
            _ = 2 * (Nhalf_leaf * step) := by rw [Nat.mul_assoc]
            _ = 2 * Tab.Nhalf := by rw [hstep_dvd_Nh]
            _ = Tab.N := h2N
        dsimp [H_leaf]; calc N_leaf * (step * (Tab.S * B)) = (N_leaf * step) * (Tab.S * B) := by rw [Nat.mul_assoc]
          _ = Tab.N * (Tab.S * B) := by rw [hstep_N]
          _ = Tab.S * Tab.N * B := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      let δ_grid : Nat → Q := fun m =>
        qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
        Q.ofNat (2 * m * Tab.S * Tab.N) * t_half
      let qErr_exact : Q := Q.sumRange (fun i =>
        let m := i + 1
        let hm := qOfScaled (hyp.getD i 0) SF SF_pos
        (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
         δ_grid m + Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
      let F_exact : Nat → Q := fun k => Q.sumRange (fun m0 =>
        qOfScaled (kc.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
        qOfScaled (ks.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
      have hbin := bin_c2_envelope Tab hok T B lvl hB hB_lo hB_hi hlvl kc ks hyp hhyp
      -- Pointwise bound for every `i < n`!
      have hpw : ∀ i, i < n →
          Q.ofNat n * F_exact (rangeSum π 0 i) ≤q
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            Q.ofNat n * pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) +
            Q.ofNat n * qErr_exact := by
        intro i hi
        have hkT : rangeSum π 0 i ≤ T := rangeSum_mono π 0 i n (by omega)
        let xi : Q := Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)
        have hxi0 : Q.zero ≤q xi := by
          simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
        have hb := hbin (rangeSum π 0 i) hkT
        let r := binOf H_leaf N_leaf (rangeSum π 0 i)
        have hr_lt : r < N_leaf := binOf_lt H_leaf N_leaf (rangeSum π 0 i) hN_pos
        -- Common step: given `j ≤ Nhalf_leaf`, `F_exact ≤ row + qErr_exact`, `row + YSHIFT ≤ y/SF`, `evalPhiFull y ≤ φ(r)`
        have hstep_pt : ∀ (y : Nat), y ≤ tMax →
            F_exact (rangeSum π 0 i) + Q.ofNat YSHIFT ≤q qOfScaled (y : Int) SF SF_pos + qErr_exact →
            qOfScaled (evalPhiFull t0 tMax pt y : Int) (SSL * SF) SSL_SF_pos ≤q φ r →
            F_exact (rangeSum π 0 i) ≤q
              xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
              pieceDual t0 tMax pt xi + qErr_exact := by
          intro y hy hFy hphi_le
          have hptw := phiTree_pointwise 2 t0 tMax phiHi sHi dualEnd pt hpt y hy xi hxi0
          have hphi_mul := Q.mul_le_mul_of_nonneg_left hxi0 hphi_le
          have h1 := Q.le_trans hptw (Q.add_le_add (Q.add_le_add hphi_mul (Q.le_refl _)) (Q.le_refl _))
          have h2 := Q.le_trans hFy (Q.add_le_add h1 (Q.le_refl _))
          have hsub_y := Q.add_le_add h2 (Q.le_refl (-Q.ofNat YSHIFT))
          have hL := q_add_cancel_neg (F_exact (rangeSum π 0 i)) (Q.ofNat YSHIFT)
          have hR : ((xi * φ r + qOfScaled (t0 : Int) SF SF_pos + pieceDual t0 tMax pt xi) + qErr_exact) + -Q.ofNat YSHIFT ≈
              xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos + pieceDual t0 tMax pt xi + qErr_exact := by
            have hy_eq : qOfScaled (t0 : Int) SF SF_pos + -Q.ofNat YSHIFT ≈ qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos := by
              simp only [qOfScaled, Q.add_def, Q.neg_def, Q.ofNat, Q.add, Q.neg, Q.eq]; push_cast; grind
            exact Q.eq_trans (q_reassoc_yshift _ _ _ _ _)
              (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add (Q.eq_refl _) hy_eq) (Q.eq_refl _)) (Q.eq_refl _))
          exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hsub_y hR)
        have hF_bd : F_exact (rangeSum π 0 i) ≤q
            xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            pieceDual t0 tMax pt xi + qErr_exact := by
          dsimp only at hb
          split at hb
          · rename_i hge
            let j := r - Nhalf_leaf
            have hj_lt : j < Nhalf_leaf := by omega
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos := by
              have hge' : Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_pos hge']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega)
              have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdotj := (evalFlatDot_bounds Tab.K kc ks sc (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hsp).1
              have hgrid : (pGrid j).1 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).1 := rfl
              refine hstep_pt _ (hy_le_tMax j (by omega)).1
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _))
                  (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdotj (Q.le_refl _)))) ?_
              rw [hφ_eq, ← hgrid]; simp only [qOfScaled, Q.le]
              have := maxN_le_left (pGrid j).1 (pGrid (j + 1)).1
              exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega)
              have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdotj := (evalFlatDot_bounds Tab.K kc ks sc (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hsp).1
              have hgrid : (pGrid (j + 1)).1 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1 := rfl
              refine hstep_pt _ (hy_le_tMax (j + 1) (by omega)).1
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _))
                  (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdotj (Q.le_refl _)))) ?_
              rw [hφ_eq, ← hgrid]; simp only [qOfScaled, Q.le]
              have := maxN_le_right (pGrid j).1 (pGrid (j + 1)).1
              exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
          · rename_i hlt_r
            let j := Nhalf_leaf - 1 - r
            have hj_lt : j < Nhalf_leaf := by omega
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos := by
              have hlt' : ¬(Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i)) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_neg hlt']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega)
              have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdotj := (evalFlatDot_bounds Tab.K kc ks sc (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hsp).2
              have hgrid : (pGrid j).2 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD j (.gen []))).2 := rfl
              refine hstep_pt _ (hy_le_tMax j (by omega)).2
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _))
                  (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdotj (Q.le_refl _)))) ?_
              rw [hφ_eq, ← hgrid]; simp only [qOfScaled, Q.le]
              have := maxN_le_left (pGrid j).2 (pGrid (j + 1)).2
              exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega)
              have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdotj := (evalFlatDot_bounds Tab.K kc ks sc (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hsp).2
              have hgrid : (pGrid (j + 1)).2 = evalPhiFull t0 tMax pt (evalFlatDot sc ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2 := rfl
              refine hstep_pt _ (hy_le_tMax (j + 1) (by omega)).2
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _))
                  (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdotj (Q.le_refl _)))) ?_
              rw [hφ_eq, ← hgrid]; simp only [qOfScaled, Q.le]
              have := maxN_le_right (pGrid j).2 (pGrid (j + 1)).2
              exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hF_bd
        have hnx : Q.ofNat n * (xi * φ r) ≈ Q.ofNat (π i) * φ r := by
          have h1 : Q.ofNat n * xi ≈ Q.ofNat (π i) := by
            simp only [xi, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
            have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
            push_cast; rw [hnt]; grind
          exact Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul h1 (Q.eq_refl _))
        have hR : Q.ofNat n * (xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
              pieceDual t0 tMax pt xi + qErr_exact) ≈
            Q.ofNat (π i) * φ r + Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            Q.ofNat n * pieceDual t0 tMax pt xi + Q.ofNat n * qErr_exact := by
          have d1 := Q.left_distrib (Q.ofNat n) (xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos + pieceDual t0 tMax pt xi) qErr_exact
          have d2 := Q.left_distrib (Q.ofNat n) (xi * φ r + qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos) (pieceDual t0 tMax pt xi)
          have d3 := Q.left_distrib (Q.ofNat n) (xi * φ r) (qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos)
          exact Q.eq_trans d1 (Q.add_eq_add (Q.eq_trans d2 (Q.add_eq_add (Q.eq_trans d3 (Q.add_eq_add hnx (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))
        exact Q.le_of_le_of_eq hm hR
      -- Sum over `i < n` and bound the 4 pieces!
      have hsum1 := Q.sumRange_add_le _ _ n hpw
      have hL_eq : Q.ofNat n * Q.sumRange (fun i => F_exact (rangeSum π 0 i)) n ≈
          Q.sumRange (fun i => Q.ofNat n * F_exact (rangeSum π 0 i)) n := (Q.sumRange_mul_left _ _ n).symm
      have hR_split : Q.sumRange (fun i =>
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            Q.ofNat n * pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) +
            Q.ofNat n * qErr_exact) n ≈
          Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n +
          Q.ofNat (n * n) * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
          Q.ofNat n * Q.sumRange (fun i => pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n +
          Q.ofNat (n * n) * qErr_exact := by
        have h1 := Q.sumRange_add (fun i =>
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            Q.ofNat n * pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
          (fun _ => Q.ofNat n * qErr_exact) n
        have h2 := Q.sumRange_add (fun i =>
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos)
          (fun i => Q.ofNat n * pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
        have h3 := Q.sumRange_add (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)))
          (fun _ => Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos) n
        have hc1 : Q.sumRange (fun _ => Q.ofNat n * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos) n ≈
            Q.ofNat (n * n) * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos :=
          Q.eq_trans (Q.sumRange_const _ n) (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
        have hc2 : Q.sumRange (fun _ => Q.ofNat n * qErr_exact) n ≈ Q.ofNat (n * n) * qErr_exact :=
          Q.eq_trans (Q.sumRange_const _ n) (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
        have hc3 := Q.sumRange_mul_left (Q.ofNat n) (fun i => pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
        exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_trans h2 (Q.add_eq_add (Q.eq_trans h3 (Q.add_eq_add (Q.eq_refl _) hc1)) hc3)) hc2)
      -- Piece 1: TV potential bound
      have htv := tv_potential_bound n H_leaf N_leaf π φ hH_pos hN_pos (fun i hi => (hp.1 i hi).2) (by rw [hNH_eq]; exact hB_lo)
      have hphi_nn : Q.zero ≤q qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos := by
        simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      have hpiece1 : Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n ≤q
          Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
        have hH_le : Q.ofNat H_leaf ≤q Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          have h2NH : 2 * N_leaf * H_leaf ≤ n * n + n := by
            have h2T := perm_total_eq n π hp
            have hnn1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
            have hNH_le : N_leaf * H_leaf ≤ T := by rw [hNH_eq]; exact hB_lo
            grind
          simp only [Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
          have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
          push_cast; rw [h2N]; grind
        have h1a : Q.ofNat H_leaf * Q.sumRange φ N_leaf ≤q
            Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          have hm1 := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hφ_sum) (Q.mul_le_mul_of_nonneg_right hphi_nn hH_le)
          have hEq : Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) * qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos ≈
              Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * Q.divPos (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
            simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]
            have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
            push_cast; rw [h2N]; grind
          have hEq2 : Q.divPos (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) ≈
              Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) :=
            Q.mul_eq_mul (Q.abs_of_nonneg hphi_nn).symm (Q.eq_refl _)
          exact Q.le_of_le_of_eq hm1 (Q.eq_trans hEq (Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) hEq2)))
        have h1b : Q.ofNat (T - N_leaf * H_leaf) * φ (N_leaf - 1) ≤q
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
          have hd_le : T - N_leaf * H_leaf ≤ Tab.S * Tab.N := by
            have h1 : T < Tab.S * Tab.N * (B + 1) := hB_hi
            have h2 : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
            rw [hNH_eq]; omega
          have hle1 : Q.ofNat (T - N_leaf * H_leaf) ≤q Q.ofNat (n * (Tab.S * Tab.N)) := by
            have hmul : 1 * (Tab.S * Tab.N) ≤ n * (Tab.S * Tab.N) := Nat.mul_le_mul_right _ hn_pos
            simp only [Q.ofNat, Q.le]; omega
          have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (T - N_leaf * H_leaf)) (Q.le_abs_self (φ (N_leaf - 1)))
          have h2 := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (φ (N_leaf - 1))) hle1
          exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
        have hcomb := Q.add_le_add (Q.add_le_add h1a h1b) (Q.le_refl (Q.ofNat n * totalVar φ N_leaf))
        have hre : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega)) +
              Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) + Q.ofNat n * totalVar φ N_leaf ≈
            Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
              Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact Q.le_trans htv (Q.le_of_le_of_eq hcomb hre)
      -- Piece 2: `pieceDual` permutation sum bound
      have hpiece2 : Q.ofNat n * Q.sumRange (fun i => pieceDual t0 tMax pt (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
          Q.ofNat (n * n) * qOfScaled (dualEnd : Int) SF SF_pos := by
        have hperm := perm_sum_all n π hp (fun g => pieceDual t0 tMax pt (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
        have hpd := sum_pieceDual_all n hn_pos pt t0 tMax 0 1 0 phiHi sHi dualEnd (Nat.le_refl 1) hpt
        simp only [Nat.sub_zero] at hpd
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n)
          (Q.le_of_eq_of_le hperm hpd)
        exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
      -- Piece 3: `qErr_exact` bound
      have hpiece3 : Q.ofNat (n * n) * qErr_exact ≤q
          Q.ofNat (n * n) * qOfScaled qErrSF SF SF_pos +
          Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        have hq1 := hqErr_bd t_half ht_nn
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hq1
        have hth : Q.ofNat (n * n) * (C_th * t_half) ≤q Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
          have hnt : Q.ofNat (n * n) * t_half ≤q Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
            have h1 : Q.ofNat (n * n) ≤q Q.ofNat (4 * Tab.S * Tab.N * B) := by simp only [Q.ofNat, Q.le]; grind
            have h2 := Q.mul_le_mul_of_nonneg_right ht_nn h1
            have h3 : Q.ofNat (4 * Tab.S * Tab.N * B) * t_half ≈ Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
              simp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
              have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
              push_cast; rw [hBn]; grind
            exact Q.le_of_le_of_eq h2 h3
          have htw_nn : Q.zero ≤q Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
            simp only [tw_sub, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le, Int.zero_mul, Int.mul_one]
            exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          have hct_nn : Q.zero ≤q C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) :=
            Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn hCth_nn)
          have h1 : Q.ofNat (n * n) * (C_th * t_half) ≤q C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) :=
            Q.le_of_eq_of_le (by simp only [Q.mul_def, Q.mul, Q.eq]; grind) (Q.mul_le_mul_of_nonneg_left hCth_nn hnt)
          have h2 : C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) ≤q Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) :=
            Q.le_of_eq_of_le (Q.one_mul _).symm (Q.mul_le_mul_of_nonneg_right hct_nn (by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega))
          exact Q.le_trans h1 h2
        exact Q.le_trans (Q.le_of_le_of_eq hm (Q.left_distrib _ _ _)) (Q.add_le_add (Q.le_refl _) hth)
      -- Combine!
      have hcomb := Q.add_le_add (Q.add_le_add (Q.add_le_add hpiece1
        (Q.le_refl (Q.ofNat (n * n) * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos))) hpiece2) hpiece3
      have hq3 : qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
          qOfScaled (dualEnd : Int) SF SF_pos + qOfScaled qErrSF SF SF_pos ≈
          qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + qErrSF) SF SF_pos := by
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hfin : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
              Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
            Q.ofNat (n * n) * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
            Q.ofNat (n * n) * qOfScaled (dualEnd : Int) SF SF_pos +
            (Q.ofNat (n * n) * qOfScaled qErrSF SF SF_pos + Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
          Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + qErrSF) SF SF_pos) + Q.ofNat n * C_q := by
        have h1 : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
                Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
              Q.ofNat (n * n) * qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
              Q.ofNat (n * n) * qOfScaled (dualEnd : Int) SF SF_pos +
              (Q.ofNat (n * n) * qOfScaled qErrSF SF SF_pos + Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
            Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              (qOfScaled ((t0 : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos +
               qOfScaled (dualEnd : Int) SF SF_pos + qOfScaled qErrSF SF SF_pos)) + Q.ofNat n * C_q := by
          dsimp only [C_q]; simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact Q.eq_trans h1 (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add (Q.eq_refl _) hq3)) (Q.eq_refl _))
      have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_lin * n) :=
        Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hClin)
          (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
      exact Q.le_trans (Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hsum1 hR_split))
        (Q.le_trans (Q.le_of_le_of_eq hcomb hfin) (Q.add_le_add (Q.le_refl _) hC_step))

/-- **Master 2-Class (`5:3`) `PhiTree` Kantorovich Bound (ZERO `AnalyticBridge`):**
    Bounds `n * ∑_{i < n} (if π i % 2 = 0 then FE else FO)` directly by:
    `n² * (phiSum/(2 N_leaf SSL SF) + (t0E + t0O - 2*YSHIFT*SF + 2*(dualE + dualO) + qErrE + qErrO)/(2 SF)) + C_lin * n`. -/
theorem kantorovich_phi_53
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (lvl : Nat) (errW kcE ksE hypE kcO ksO hypO : List Int) (qErrE_SF qErrO_SF : Int)
    (scE scO : SplitCoeffs) (frows : List FlatRow)
    (t0E tME phiHiE sHiE dualE t0O tMO phiHiO sHiO dualO phiSum : Nat) (ptE ptO : PhiTree)
    (herrW : checkErrWeightsRow Tab lvl errW = true)
    (hhqE : checkHypAndQErr Tab.K kcE ksE hypE errW qErrE_SF = true)
    (hhqO : checkHypAndQErr Tab.K kcO ksO hypO errW qErrO_SF = true)
    (hshift : checkShiftRows (strideList (2 ^ lvl) Tab.rows) frows = true)
    (hspE : checkSplitCoeffs Tab.K kcE ksE scE = true)
    (hspO : checkSplitCoeffs Tab.K kcO ksO scO = true)
    (hptE : checkPhiAux 4 t0E tME 0 1 0 ptE = some (phiHiE, sHiE, dualE))
    (hptO : checkPhiAux 4 t0O tMO 0 1 0 ptO = some (phiHiO, sHiO, dualO))
    (hbins : sumBins53Phi frows scE scO t0E tME t0O tMO ptE ptO = some phiSum) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let N_leaf : Nat := Tab.N / 2 ^ lvl
    have hN_pos : 0 < N_leaf := by
      unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
      have hlvl := herrW.1.1
      have hpow : 2 ^ Tab.kN = 2 ^ lvl * 2 ^ (Tab.kN - lvl) := by rw [← Nat.pow_add]; congr 1; omega
      dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
      exact two_pow_pos _
    have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
    have hD2 : 0 < 2 * SF := by decide
    ∃ C_lin : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab Tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (Tab.S * Tab.N)
      have hB : 0 < B := (N0_tab_props Tab hok n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      Q.ofNat n * Q.sumRange (fun i =>
        if π i % 2 = 0 then
          Q.sumRange (fun m0 =>
            qOfScaled (kcE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
            qOfScaled (ksE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) Tab.K
        else
          Q.sumRange (fun m0 =>
            qOfScaled (kcO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
            qOfScaled (ksO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) Tab.K) n ≤q
        Q.ofNat (n * n) * (
          qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
          qOfScaled ((t0E : Int) + (t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
            2 * ((dualE : Int) + (dualO : Int)) + qErrE_SF + qErrO_SF) (2 * SF) hD2) +
        Q.ofNat (C_lin * n) := by
  intro hq tw_sub N_leaf hN_pos hD1 hD2
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, _, _, _, hrows_len, _, _⟩ := htab
  obtain ⟨hlvl, _, hhypE, C_thE, hCthE_nn, hqErrE_bd⟩ := qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kcE ksE hypE qErrE_SF herrW hhqE
  obtain ⟨_, _, hhypO, C_thO, hCthO_nn, hqErrO_bd⟩ := qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kcO ksO hypO qErrO_SF herrW hhqO
  let step : Nat := 2 ^ lvl
  let Nhalf_leaf : Nat := Tab.Nhalf / step
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hstep_dvd_Nh : Nhalf_leaf * step = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_comm]
  have h2Nh : 2 * Nhalf_leaf = N_leaf := by
    dsimp [N_leaf, Nhalf_leaf, step]; unfold TrigTable.N TrigTable.Nhalf
    have hpow1 : 2 ^ Tab.kN = 2 ^ lvl * (2 * 2 ^ (Tab.kN - 1 - lvl)) := by
      have e : Tab.kN - lvl = (Tab.kN - 1 - lvl) + 1 := by omega
      have : 2 * 2 ^ (Tab.kN - 1 - lvl) = 2 ^ (Tab.kN - lvl) := by rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow1, hpow2, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
  have hsr_info := strideList_len_and_getD step Nhalf_leaf hstep_pos Tab.rows (by omega)
  have ⟨hf_len, hf_all⟩ := checkShiftRows_sound (strideList step Tab.rows) frows hshift
  have hNh_pos : 0 < Nhalf_leaf := by omega
  cases frows with
  | nil => simp [sumBins53Phi] at hbins
  | cons r0 frest =>
    cases frest with
    | nil => simp [sumBins53Phi] at hbins
    | cons r1 rs =>
      have ⟨r0', r1', rs', hfr_eq, hphi_lt, hphi_go⟩ :=
        sumBins53Phi_sound (r0 :: r1 :: rs) scE scO t0E tME t0O tMO ptE ptO phiSum hbins
      simp only [List.cons.injEq] at hfr_eq
      rcases hfr_eq with ⟨rfl, rfl, rfl⟩
      have htot_eq : sumBins53PhiGo scE scO t0E tME t0O tMO ptE ptO
            (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).1
            (phiGrid53 scE scO t0E tME t0O tMO ptE ptO r0).2 0 (r1 :: rs) =
          sumNat (fun j =>
            let pA := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: r1 :: rs).getD j (.gen []))
            let pB := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
            maxN pA.1 pB.1 + maxN pA.2 pB.2) (r1 :: rs).length := by
        have h := sumBins53PhiGo_eq scE scO t0E tME t0O tMO ptE ptO r0 (r1 :: rs) 0
        simpa only [Nat.zero_add] using h
      have htot_lt : phiSum < PHI_SENTINEL ∧
          phiSum = sumNat (fun j =>
            let pA := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: r1 :: rs).getD j (.gen []))
            let pB := phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
            maxN pA.1 pB.1 + maxN pA.2 pB.2) Nhalf_leaf := by
        have hlen_rs : (r1 :: rs).length = Nhalf_leaf := by
          have hsr_l := hsr_info.1
          simp only [List.length_cons] at hf_len ⊢; omega
        exact ⟨hphi_lt, by rw [hphi_go, htot_eq, hlen_rs]⟩
      have hpE := checkPhiAux_props 4 ptE t0E tME 0 1 0 phiHiE sHiE dualE hptE
      have hpO := checkPhiAux_props 4 ptO t0O tMO 0 1 0 phiHiO sHiO dualO hptO
      let pGrid : Nat → Nat × Nat := fun j => phiGrid53 scE scO t0E tME t0O tMO ptE ptO ((r0 :: r1 :: rs).getD j (.gen []))
      let φ : Nat → Q := phiBinOfGrid pGrid Nhalf_leaf
      have hφ_sum : Q.sumRange φ N_leaf ≈ qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos := by
        rw [← h2Nh, htot_lt.2]; exact sumRange_phiBinOfGrid pGrid Nhalf_leaf
      have hgrid_lt : ∀ j, j ≤ Nhalf_leaf → (pGrid j).1 < PHI_SENTINEL ∧ (pGrid j).2 < PHI_SENTINEL := fun j hj => by
        have htot1 := htot_lt.1
        have htot2 : phiSum = sumNat (fun j => maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2) Nhalf_leaf := htot_lt.2
        by_cases hjm : j < Nhalf_leaf
        · have hle := le_sumNat (fun j => maxN (pGrid j).1 (pGrid (j + 1)).1 + maxN (pGrid j).2 (pGrid (j + 1)).2) Nhalf_leaf j hjm
          have h1 := maxN_le_left (pGrid j).1 (pGrid (j + 1)).1
          have h2 := maxN_le_left (pGrid j).2 (pGrid (j + 1)).2
          omega
        · have hj_eq : j = Nhalf_leaf := by omega
          have hle := le_sumNat (fun k => maxN (pGrid k).1 (pGrid (k + 1)).1 + maxN (pGrid k).2 (pGrid (k + 1)).2) Nhalf_leaf (Nhalf_leaf - 1) (by omega)
          have h1 := maxN_le_right (pGrid (Nhalf_leaf - 1)).1 (pGrid (Nhalf_leaf - 1 + 1)).1
          have h2 := maxN_le_right (pGrid (Nhalf_leaf - 1)).2 (pGrid (Nhalf_leaf - 1 + 1)).2
          rw [show Nhalf_leaf - 1 + 1 = j by omega] at hle h1 h2
          omega
      have hy_le : ∀ j, j ≤ Nhalf_leaf →
          (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).1 ≤ tME ∧
          (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).2 ≤ tME ∧
          (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).1 ≤ tMO ∧
          (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).2 ≤ tMO := fun j hj => by
        have ⟨hlt1, hlt2⟩ := hgrid_lt j hj
        have h1 : (pGrid j).1 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).1)
                                     (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).1) := rfl
        have h2 : (pGrid j).2 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).2)
                                     (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).2) := rfl
        rw [h1] at hlt1; rw [h2] at hlt2
        refine ⟨evalPhiFull_lt_sentinel_le_tMax t0E tME hpE.1 ptE _ (Nat.lt_of_le_of_lt (maxN_le_left _ _) hlt1),
                evalPhiFull_lt_sentinel_le_tMax t0E tME hpE.1 ptE _ (Nat.lt_of_le_of_lt (maxN_le_left _ _) hlt2),
                evalPhiFull_lt_sentinel_le_tMax t0O tMO hpO.1 ptO _ (Nat.lt_of_le_of_lt (maxN_le_right _ _) hlt1),
                evalPhiFull_lt_sentinel_le_tMax t0O tMO hpO.1 ptO _ (Nat.lt_of_le_of_lt (maxN_le_right _ _) hlt2)⟩
      let t0E_q : Q := qOfScaled ((t0E : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos
      let t0O_q : Q := qOfScaled ((t0O : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos
      let C_q : Q :=
        Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
        Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) +
        totalVar φ N_leaf +
        Q.abs t0E_q + Q.abs t0O_q +
        qOfScaled ((tMO - t0O : Nat) : Int) SF SF_pos +
        Q.abs (qOfScaled qErrE_SF SF SF_pos) + Q.abs (qOfScaled qErrO_SF SF SF_pos) +
        (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)
      obtain ⟨C_lin, hClin⟩ := q_exists_nat_bound C_q
      refine ⟨C_lin, fun n π hp hn => ?_⟩
      intro T B hB zh
      have hn_pos : 0 < n := by unfold N0_tab at hn; omega
      have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
      obtain ⟨_, hB_lo, hB_hi, _, hB_ge, _⟩ := hprops
      let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
      have ht_nn : Q.zero ≤q t_half := by
        simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      let H_leaf : Nat := step * (Tab.S * B)
      have hH_pos : 0 < H_leaf := Nat.mul_pos hstep_pos (Nat.mul_pos (two_pow_pos Tab.kS) hB)
      have hNH_eq : N_leaf * H_leaf = Tab.S * Tab.N * B := by
        have h2N : 2 * Tab.Nhalf = Tab.N := by
          unfold TrigTable.N TrigTable.Nhalf
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
        have hstep_N : N_leaf * step = Tab.N := by
          calc N_leaf * step = (2 * Nhalf_leaf) * step := by rw [← h2Nh]
            _ = 2 * (Nhalf_leaf * step) := by rw [Nat.mul_assoc]
            _ = 2 * Tab.Nhalf := by rw [hstep_dvd_Nh]
            _ = Tab.N := h2N
        dsimp [H_leaf]; calc N_leaf * (step * (Tab.S * B)) = (N_leaf * step) * (Tab.S * B) := by rw [Nat.mul_assoc]
          _ = Tab.N * (Tab.S * B) := by rw [hstep_N]
          _ = Tab.S * Tab.N * B := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      let δ_grid : Nat → Q := fun m =>
        qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
        Q.ofNat (2 * m * Tab.S * Tab.N) * t_half
      let qErrE_ex : Q := Q.sumRange (fun i =>
        let m := i + 1; let hm := qOfScaled (hypE.getD i 0) SF SF_pos
        (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
         δ_grid m + Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
      let qErrO_ex : Q := Q.sumRange (fun i =>
        let m := i + 1; let hm := qOfScaled (hypO.getD i 0) SF SF_pos
        (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
         δ_grid m + Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
      let FE : Nat → Q := fun k => Q.sumRange (fun m0 =>
        qOfScaled (kcE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
        qOfScaled (ksE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
      let FO : Nat → Q := fun k => Q.sumRange (fun m0 =>
        qOfScaled (kcO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
        qOfScaled (ksO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
      have hbinE := bin_c2_envelope Tab hok T B lvl hB hB_lo hB_hi hlvl kcE ksE hypE hhypE
      have hbinO := bin_c2_envelope Tab hok T B lvl hB hB_lo hB_hi hlvl kcO ksO hypO hhypO
      -- Pointwise bound per `i < n` (E or O)
      have hpw : ∀ i, i < n →
          Q.ofNat n * (if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i)) ≤q
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            (if π i % 2 = 0 then Q.ofNat n * (t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
             else Q.ofNat n * (t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)) := by
        intro i hi
        have hkT : rangeSum π 0 i ≤ T := rangeSum_mono π 0 i n (by omega)
        let xi : Q := Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)
        have hxi0 : Q.zero ≤q xi := by simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
        let r := binOf H_leaf N_leaf (rangeSum π 0 i)
        have hr_lt : r < N_leaf := binOf_lt H_leaf N_leaf (rangeSum π 0 i) hN_pos
        have hnx : Q.ofNat n * (xi * φ r) ≈ Q.ofNat (π i) * φ r := by
          have h1 : Q.ofNat n * xi ≈ Q.ofNat (π i) := by
            simp only [xi, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
            have hnt : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
            push_cast; rw [hnt]; grind
          exact Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul h1 (Q.eq_refl _))
        have hstep_gen : ∀ (t0C tMC phiHiC sHiC dualC : Nat) (ptC : PhiTree)
            (hptC : checkPhiAux 4 t0C tMC 0 1 0 ptC = some (phiHiC, sHiC, dualC))
            (Fval qErrC : Q) (y : Nat), y ≤ tMC →
            Fval + Q.ofNat YSHIFT ≤q qOfScaled (y : Int) SF SF_pos + qErrC →
            qOfScaled (evalPhiFull t0C tMC ptC y : Int) (SSL * SF) SSL_SF_pos ≤q φ r →
            Q.ofNat n * Fval ≤q
              Q.ofNat (π i) * φ r +
              Q.ofNat n * (qOfScaled ((t0C : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos + pieceDual t0C tMC ptC xi + qErrC) := by
          intro t0C tMC phiHiC sHiC dualC ptC hptC Fval qErrC y hy hFy hple
          have hptw := phiTree_pointwise 4 t0C tMC phiHiC sHiC dualC ptC hptC y hy xi hxi0
          have h1 := Q.le_trans hptw (Q.add_le_add (Q.add_le_add (Q.mul_le_mul_of_nonneg_left hxi0 hple) (Q.le_refl _)) (Q.le_refl _))
          have h2 := Q.add_le_add (Q.le_trans hFy (Q.add_le_add h1 (Q.le_refl _))) (Q.le_refl (-Q.ofNat YSHIFT))
          have hF : Fval ≤q xi * φ r + (qOfScaled ((t0C : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos + pieceDual t0C tMC ptC xi + qErrC) := by
            have hL := q_add_cancel_neg Fval (Q.ofNat YSHIFT)
            have hy_eq : qOfScaled (t0C : Int) SF SF_pos + -Q.ofNat YSHIFT ≈ qOfScaled ((t0C : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos := by
              simp only [qOfScaled, Q.add_def, Q.neg_def, Q.ofNat, Q.add, Q.neg, Q.eq]; push_cast; grind
            have hR : ((xi * φ r + qOfScaled (t0C : Int) SF SF_pos + pieceDual t0C tMC ptC xi) + qErrC) + -Q.ofNat YSHIFT ≈
                xi * φ r + (qOfScaled ((t0C : Int) - ((YSHIFT * SF : Nat) : Int)) SF SF_pos + pieceDual t0C tMC ptC xi + qErrC) :=
              Q.eq_trans (q_reassoc_yshift2 _ _ _ _ _)
                (Q.add_eq_add (Q.eq_refl _) (Q.add_eq_add (Q.add_eq_add hy_eq (Q.eq_refl _)) (Q.eq_refl _)))
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h2 hR)
          have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hF
          exact Q.le_of_le_of_eq hm (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add hnx (Q.eq_refl _)))
        -- Helper to show `evalPhiFull` of E or O at grid point `j` (or `j+1`) ≤ `φ r`
        split
        · -- EVEN entry `π i % 2 = 0`
          have hb := hbinE (rangeSum π 0 i) hkT
          dsimp only at hb
          split at hb
          · rename_i hge
            let j := r - Nhalf_leaf
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos := by
              have hge' : Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_pos hge']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega); have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcE ksE scE (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hspE).1
              have hle_g : evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).1 ≤ maxN (pGrid j).1 (pGrid (j + 1)).1 := by
                have hg : (pGrid j).1 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).1)
                                             (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).1) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_left _ _) (maxN_le_left _ _)
              refine hstep_gen t0E tME phiHiE sHiE dualE ptE hptE _ _ _ (hy_le j (by omega)).1
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega); have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcE ksE scE (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hspE).1
              have hle_g : evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1 ≤ maxN (pGrid j).1 (pGrid (j + 1)).1 := by
                have hg : (pGrid (j + 1)).1 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1)
                                                   (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_left _ _) (maxN_le_right _ _)
              refine hstep_gen t0E tME phiHiE sHiE dualE ptE hptE _ _ _ (hy_le (j + 1) (by omega)).1
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
          · rename_i hlt_r
            let j := Nhalf_leaf - 1 - r
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos := by
              have hlt' : ¬(Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i)) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_neg hlt']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega); have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcE ksE scE (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hspE).2
              have hle_g : evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).2 ≤ maxN (pGrid j).2 (pGrid (j + 1)).2 := by
                have hg : (pGrid j).2 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).2)
                                             (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).2) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_left _ _) (maxN_le_left _ _)
              refine hstep_gen t0E tME phiHiE sHiE dualE ptE hptE _ _ _ (hy_le j (by omega)).2.1
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega); have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcE ksE scE (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hspE).2
              have hle_g : evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2 ≤ maxN (pGrid j).2 (pGrid (j + 1)).2 := by
                have hg : (pGrid (j + 1)).2 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2)
                                                   (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_left _ _) (maxN_le_right _ _)
              refine hstep_gen t0E tME phiHiE sHiE dualE ptE hptE _ _ _ (hy_le (j + 1) (by omega)).2.1
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
        · -- ODD entry `π i % 2 ≠ 0`
          have hb := hbinO (rangeSum π 0 i) hkT
          dsimp only at hb
          split at hb
          · rename_i hge
            let j := r - Nhalf_leaf
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).1 (pGrid (j + 1)).1 : Int) (SSL * SF) SSL_SF_pos := by
              have hge' : Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_pos hge']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega); have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcO ksO scO (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hspO).1
              have hle_g : evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).1 ≤ maxN (pGrid j).1 (pGrid (j + 1)).1 := by
                have hg : (pGrid j).1 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).1)
                                             (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).1) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_right _ _) (maxN_le_left _ _)
              refine hstep_gen t0O tMO phiHiO sHiO dualO ptO hptO _ _ _ (hy_le j (by omega)).2.2.1
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega); have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcO ksO scO (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hspO).1
              have hle_g : evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1 ≤ maxN (pGrid j).1 (pGrid (j + 1)).1 := by
                have hg : (pGrid (j + 1)).1 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1)
                                                   (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).1) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_right _ _) (maxN_le_right _ _)
              refine hstep_gen t0O tMO phiHiO sHiO dualO ptO hptO _ _ _ (hy_le (j + 1) (by omega)).2.2.1
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
          · rename_i hlt_r
            let j := Nhalf_leaf - 1 - r
            have hφ_eq : φ r = qOfScaled (maxN (pGrid j).2 (pGrid (j + 1)).2 : Int) (SSL * SF) SSL_SF_pos := by
              have hlt' : ¬(Nhalf_leaf ≤ binOf H_leaf N_leaf (rangeSum π 0 i)) := by omega
              dsimp only [φ, phiBinOfGrid, r, j]; rw [if_neg hlt']
            rcases hb with hb0 | hb1
            · have hsrj := hsr_info.2 j (by omega); have hshj := hf_all j (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcO ksO scO (Tab.rows.getD (j * step) []) ((r0 :: r1 :: rs).getD j (.gen []))
                (trigTable_row_len Tab hok (j * step) (by have := Nat.mul_le_mul_right step (show j ≤ Nhalf_leaf by omega); omega)) hshj hspO).2
              have hle_g : evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).2 ≤ maxN (pGrid j).2 (pGrid (j + 1)).2 := by
                have hg : (pGrid j).2 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD j (.gen []))).2)
                                             (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD j (.gen []))).2) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_right _ _) (maxN_le_left _ _)
              refine hstep_gen t0O tMO phiHiO sHiO dualO ptO hptO _ _ _ (hy_le j (by omega)).2.2.2
                (Q.le_trans (Q.add_le_add hb0 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
            · have hsrj := hsr_info.2 (j + 1) (by omega); have hshj := hf_all (j + 1) (by omega); rw [hsrj] at hshj
              have hdot := (evalFlatDot_bounds Tab.K kcO ksO scO (Tab.rows.getD ((j + 1) * step) []) ((r0 :: r1 :: rs).getD (j + 1) (.gen []))
                (trigTable_row_len Tab hok ((j + 1) * step) (by have := Nat.mul_le_mul_right step (show j + 1 ≤ Nhalf_leaf by omega); omega)) hshj hspO).2
              have hle_g : evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2 ≤ maxN (pGrid j).2 (pGrid (j + 1)).2 := by
                have hg : (pGrid (j + 1)).2 = maxN (evalPhiFull t0E tME ptE (evalFlatDot scE ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2)
                                                   (evalPhiFull t0O tMO ptO (evalFlatDot scO ((r0 :: r1 :: rs).getD (j + 1) (.gen []))).2) := rfl
                exact Nat.le_trans (hg ▸ maxN_le_right _ _) (maxN_le_right _ _)
              refine hstep_gen t0O tMO phiHiO sHiO dualO ptO hptO _ _ _ (hy_le (j + 1) (by omega)).2.2.2
                (Q.le_trans (Q.add_le_add hb1 (Q.le_refl _)) (Q.le_of_eq_of_le (q_add_right_comm _ _ _) (Q.add_le_add hdot (Q.le_refl _)))) ?_
              rw [hφ_eq]; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SSL * SF : Nat))
      -- Sum over `i < n` and split E vs O!
      have hsum1 := Q.sumRange_add_le _ _ n hpw
      have hL_eq : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i)) n ≈
          Q.sumRange (fun i => Q.ofNat n * (if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i))) n :=
        (Q.sumRange_mul_left _ _ n).symm
      -- Split RHS into TV piece + E sum + O sum
      have hR_split : Q.sumRange (fun i =>
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
            (if π i % 2 = 0 then Q.ofNat n * (t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
             else Q.ofNat n * (t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex))) n ≈
          Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n +
          Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex else Q.zero) n +
          Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex) n := by
        have h1 := Q.sumRange_add
          (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)))
          (fun i => if π i % 2 = 0 then Q.ofNat n * (t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
                    else Q.ofNat n * (t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)) n
        have h2 : Q.sumRange (fun i => if π i % 2 = 0 then Q.ofNat n * (t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
                    else Q.ofNat n * (t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)) n ≈
            Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex else Q.zero) n +
            Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex) n := by
          have ha : Q.sumRange (fun i => if π i % 2 = 0 then Q.ofNat n * (t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
                      else Q.ofNat n * (t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)) n ≈
              Q.sumRange (fun i =>
                Q.ofNat n * (if π i % 2 = 0 then t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex else Q.zero) +
                Q.ofNat n * (if π i % 2 = 0 then Q.zero else t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)) n := by
            apply Q.sumRange_eq; intro i _; split
            · exact (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero _)) (Q.add_zero _)).symm
            · exact (Q.eq_trans (Q.add_eq_add (Q.mul_zero _) (Q.eq_refl _)) (Q.zero_add _)).symm
          exact Q.eq_trans ha (Q.eq_trans (Q.sumRange_add _ _ n) (Q.add_eq_add (Q.sumRange_mul_left _ _ n) (Q.sumRange_mul_left _ _ n)))
        exact Q.eq_trans h1 (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h2) (Q.add_assoc _ _ _).symm)
      -- Piece 1: TV bound (identical to `kantorovich_phi_all`)
      have htv := tv_potential_bound n H_leaf N_leaf π φ hH_pos hN_pos (fun i hi => (hp.1 i hi).2) (by rw [hNH_eq]; exact hB_lo)
      have hphi_nn : Q.zero ≤q qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      have hpiece1 : Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n ≤q
          Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
        have hH_le : Q.ofNat H_leaf ≤q Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          have h2NH : 2 * N_leaf * H_leaf ≤ n * n + n := by
            have h2T := perm_total_eq n π hp
            have hnn1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
            have hNH_le : N_leaf * H_leaf ≤ T := by rw [hNH_eq]; exact hB_lo
            grind
          simp only [Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
          have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
          push_cast; rw [h2N]; grind
        have h1a : Q.ofNat H_leaf * Q.sumRange φ N_leaf ≤q
            Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          have hm1 := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hφ_sum) (Q.mul_le_mul_of_nonneg_right hphi_nn hH_le)
          have hEq : Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) * qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos ≈
              Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * Q.divPos (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
            simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]
            have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
            push_cast; rw [h2N]; grind
          have hEq2 : Q.divPos (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) ≈
              Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) :=
            Q.mul_eq_mul (Q.abs_of_nonneg hphi_nn).symm (Q.eq_refl _)
          exact Q.le_of_le_of_eq hm1 (Q.eq_trans hEq (Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) hEq2)))
        have h1b : Q.ofNat (T - N_leaf * H_leaf) * φ (N_leaf - 1) ≤q
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
          have hd_le : T - N_leaf * H_leaf ≤ Tab.S * Tab.N := by
            have h1 : T < Tab.S * Tab.N * (B + 1) := hB_hi
            have h2 : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
            rw [hNH_eq]; omega
          have hle1 : Q.ofNat (T - N_leaf * H_leaf) ≤q Q.ofNat (n * (Tab.S * Tab.N)) := by
            have hmul : 1 * (Tab.S * Tab.N) ≤ n * (Tab.S * Tab.N) := Nat.mul_le_mul_right _ hn_pos
            simp only [Q.ofNat, Q.le]; omega
          have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (T - N_leaf * H_leaf)) (Q.le_abs_self (φ (N_leaf - 1)))
          have h2 := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (φ (N_leaf - 1))) hle1
          exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
        have hcomb := Q.add_le_add (Q.add_le_add h1a h1b) (Q.le_refl (Q.ofNat n * totalVar φ N_leaf))
        have hre : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega)) +
              Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) + Q.ofNat n * totalVar φ N_leaf ≈
            Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
              Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact Q.le_trans htv (Q.le_of_le_of_eq hcomb hre)
      -- Helper for `m * x ≤ (n/2) * x + |x|` when `2m ∈ {n - 1, n, n + 1}`!
      have hhalf_mul : ∀ (m : Nat) (x : Q), 2 * m ≤ n + 1 → n ≤ 2 * m + 1 →
          Q.ofNat n * (Q.ofNat m * x) ≤q Q.ofNat (n * n) * Q.divPos x (Q.ofInt 2) (by decide) + Q.ofNat n * Q.abs x := by
        intro m x h1 h2
        have hdiff : Q.ofNat m * x - Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x ≤q Q.abs x := by
          have heq : Q.ofNat m * x - Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x ≈
              (Q.ofNat m - Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide)) * x := by
            simp only [Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
          have habs_c : Q.abs (Q.ofNat m - Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide)) ≤q Q.one := by
            simp only [Q.abs, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.one, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
            have h2t : Int.toNat 2 = 2 := rfl
            rw [h2t]; push_cast
            have hof : Int.ofNat ((m : Int) * 2 + -((n : Int) * 1) * 1).natAbs =
                (((m : Int) * 2 + -((n : Int) * 1) * 1).natAbs : Int) := rfl
            rw [hof]; omega
          have hstep1 := Q.le_trans (Q.le_abs_self _) (Q.le_of_eq_of_le (Q.abs_mul _ _)
            (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg x) habs_c) (Q.one_mul _)))
          exact Q.le_of_eq_of_le heq hstep1
        have h3 : Q.ofNat m * x ≤q Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x + Q.abs x := by
          have ha := Q.add_le_add (Q.le_refl (Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x)) hdiff
          have hL : Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x + (Q.ofNat m * x - Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x) ≈ Q.ofNat m * x := by
            simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
          exact Q.le_of_eq_of_le hL.symm ha
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) h3
        have hR : Q.ofNat n * (Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) * x + Q.abs x) ≈
            Q.ofNat (n * n) * Q.divPos x (Q.ofInt 2) (by decide) + Q.ofNat n * Q.abs x := by
          refine Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add ?_ (Q.eq_refl _))
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_le_of_eq hm hR
      -- Helper for `C_th * t_half` bound (`n * m * (C_th * t_half) ≤ n * (C_th * 4 S N tw_sub)`)
      have hth_bd : ∀ (m : Nat) (Cth : Q), m ≤ n → Q.zero ≤q Cth →
          Q.ofNat n * (Q.ofNat m * (Cth * t_half)) ≤q Q.ofNat n * (Cth * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        intro m Cth hm_n hCnn
        have hnt : Q.ofNat m * t_half ≤q Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
          have h1 : Q.ofNat m ≤q Q.ofNat (4 * Tab.S * Tab.N * B) := by
            have : m ≤ n * n := Nat.le_trans hm_n (Nat.le_mul_self n)
            simp only [Q.ofNat, Q.le]; grind
          have h2 := Q.mul_le_mul_of_nonneg_right ht_nn h1
          have h3 : Q.ofNat (4 * Tab.S * Tab.N * B) * t_half ≈ Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
            simp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
            have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
            push_cast; rw [hBn]; grind
          exact Q.le_of_le_of_eq h2 h3
        have h1 : Q.ofNat m * (Cth * t_half) ≤q Cth * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) :=
          Q.le_of_eq_of_le (by simp only [Q.mul_def, Q.mul, Q.eq]; grind) (Q.mul_le_mul_of_nonneg_left hCnn hnt)
        exact Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) h1
      -- Piece 2: EVEN class sum
      have hpieceE : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex else Q.zero) n ≤q
          Q.ofNat (n * n) * (Q.divPos t0E_q (Q.ofInt 2) (by decide) + qOfScaled (dualE : Int) SF SF_pos + Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
          Q.ofNat n * (Q.abs t0E_q + Q.abs (qOfScaled qErrE_SF SF SF_pos) + C_thE * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        have hperm := perm_sum_evens n π hp (fun g => t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex)
        have hsp : Q.sumRange (fun j => t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrE_ex) (n / 2) ≈
            Q.ofNat (n / 2) * t0E_q +
            Q.sumRange (fun j => pieceDual t0E tME ptE (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) +
            Q.ofNat (n / 2) * qErrE_ex := by
          have ha := Q.sumRange_add (fun j => t0E_q + pieceDual t0E tME ptE (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (fun _ => qErrE_ex) (n / 2)
          have hb := Q.sumRange_add (fun _ => t0E_q) (fun j => pieceDual t0E tME ptE (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)
          exact Q.eq_trans ha (Q.add_eq_add (Q.eq_trans hb (Q.add_eq_add (Q.sumRange_const _ _) (Q.eq_refl _))) (Q.sumRange_const _ _))
        have hmul := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.eq_trans hperm hsp))
          (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.left_distrib _ _ _) (Q.eq_refl _)))
        have hb1 := hhalf_mul (n / 2) t0E_q (by omega) (by omega)
        have hpd := sum_pieceDual_evens n hn_pos ptE t0E tME 0 1 0 phiHiE sHiE dualE (Nat.le_refl 1) hptE
        simp only [Nat.sub_zero] at hpd
        have hb2 : Q.ofNat n * Q.sumRange (fun j => pieceDual t0E tME ptE (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≤q
            Q.ofNat (n * n) * qOfScaled (dualE : Int) SF SF_pos :=
          Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hpd)
            (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
        have hqE := hqErrE_bd t_half ht_nn
        have hb3 : Q.ofNat n * (Q.ofNat (n / 2) * qErrE_ex) ≤q
            Q.ofNat (n * n) * Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide) +
            Q.ofNat n * (Q.abs (qOfScaled qErrE_SF SF SF_pos) + C_thE * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
          have hm1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n)
            (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n / 2)) hqE)
          have hdist := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.left_distrib (Q.ofNat (n / 2)) (qOfScaled qErrE_SF SF SF_pos) (C_thE * t_half)))
            (Q.left_distrib _ _ _)
          have hadd := Q.add_le_add (hhalf_mul (n / 2) (qOfScaled qErrE_SF SF SF_pos) (by omega) (by omega)) (hth_bd (n / 2) C_thE (by omega) hCthE_nn)
          refine Q.le_trans (Q.le_of_le_of_eq hm1 hdist) (Q.le_of_le_of_eq hadd ?_)
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        refine Q.le_of_eq_of_le hmul (Q.le_of_le_of_eq (Q.add_le_add (Q.add_le_add hb1 hb2) hb3) ?_)
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      -- Piece 3: ODD class sum
      have hpieceO : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex) n ≤q
          Q.ofNat (n * n) * (Q.divPos t0O_q (Q.ofInt 2) (by decide) + qOfScaled (dualO : Int) SF SF_pos + Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
          Q.ofNat n * (Q.abs t0O_q + qOfScaled ((tMO - t0O : Nat) : Int) SF SF_pos + Q.abs (qOfScaled qErrO_SF SF SF_pos) + C_thO * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        have hperm := perm_sum_odds n π hp (fun g => t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex)
        have hsp : Q.sumRange (fun j => t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) + qErrO_ex) ((n + 1) / 2) ≈
            Q.ofNat ((n + 1) / 2) * t0O_q +
            Q.sumRange (fun j => pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) +
            Q.ofNat ((n + 1) / 2) * qErrO_ex := by
          have ha := Q.sumRange_add (fun j => t0O_q + pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (fun _ => qErrO_ex) ((n + 1) / 2)
          have hb := Q.sumRange_add (fun _ => t0O_q) (fun j => pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)
          exact Q.eq_trans ha (Q.add_eq_add (Q.eq_trans hb (Q.add_eq_add (Q.sumRange_const _ _) (Q.eq_refl _))) (Q.sumRange_const _ _))
        have hmul := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.eq_trans hperm hsp))
          (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.left_distrib _ _ _) (Q.eq_refl _)))
        have hb1 := hhalf_mul ((n + 1) / 2) t0O_q (by omega) (by omega)
        have hpd := sum_pieceDual_odds n hn_pos ptO t0O tMO 0 1 0 phiHiO sHiO dualO (Nat.le_refl 1) hptO
        simp only [Nat.sub_zero] at hpd
        have hb2 : Q.ofNat n * Q.sumRange (fun j => pieceDual t0O tMO ptO (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≤q
            Q.ofNat (n * n) * qOfScaled (dualO : Int) SF SF_pos + Q.ofNat n * qOfScaled ((tMO - t0O : Nat) : Int) SF SF_pos :=
          Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hpd)
            (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind) (Q.eq_refl _)))
        have hqO := hqErrO_bd t_half ht_nn
        have hb3 : Q.ofNat n * (Q.ofNat ((n + 1) / 2) * qErrO_ex) ≤q
            Q.ofNat (n * n) * Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide) +
            Q.ofNat n * (Q.abs (qOfScaled qErrO_SF SF SF_pos) + C_thO * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
          have hm1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n)
            (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat ((n + 1) / 2)) hqO)
          have hdist := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.left_distrib (Q.ofNat ((n + 1) / 2)) (qOfScaled qErrO_SF SF SF_pos) (C_thO * t_half)))
            (Q.left_distrib _ _ _)
          have hadd := Q.add_le_add (hhalf_mul ((n + 1) / 2) (qOfScaled qErrO_SF SF SF_pos) (by omega) (by omega)) (hth_bd ((n + 1) / 2) C_thO (by omega) hCthO_nn)
          refine Q.le_trans (Q.le_of_le_of_eq hm1 hdist) (Q.le_of_le_of_eq hadd ?_)
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        refine Q.le_of_eq_of_le hmul (Q.le_of_le_of_eq (Q.add_le_add (Q.add_le_add hb1 hb2) hb3) ?_)
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      -- Combine pieces 1 + E + O!
      have hcomb := Q.add_le_add (Q.add_le_add hpiece1 hpieceE) hpieceO
      have hq_comb : (Q.divPos t0E_q (Q.ofInt 2) (by decide) + qOfScaled (dualE : Int) SF SF_pos + Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
          (Q.divPos t0O_q (Q.ofInt 2) (by decide) + qOfScaled (dualO : Int) SF SF_pos + Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide)) ≈
          qOfScaled ((t0E : Int) + (t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) + 2 * ((dualE : Int) + (dualO : Int)) + qErrE_SF + qErrO_SF) (2 * SF) hD2 := by
        dsimp only [t0E_q, t0O_q]
        simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]
        push_cast; grind
      have hfin : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
              Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
            (Q.ofNat (n * n) * (Q.divPos t0E_q (Q.ofInt 2) (by decide) + qOfScaled (dualE : Int) SF SF_pos + Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
              Q.ofNat n * (Q.abs t0E_q + Q.abs (qOfScaled qErrE_SF SF SF_pos) + C_thE * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) +
            (Q.ofNat (n * n) * (Q.divPos t0O_q (Q.ofInt 2) (by decide) + qOfScaled (dualO : Int) SF SF_pos + Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
              Q.ofNat n * (Q.abs t0O_q + qOfScaled ((tMO - t0O : Nat) : Int) SF SF_pos + Q.abs (qOfScaled qErrO_SF SF SF_pos) + C_thO * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
          Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
            qOfScaled ((t0E : Int) + (t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) + 2 * ((dualE : Int) + (dualO : Int)) + qErrE_SF + qErrO_SF) (2 * SF) hD2) +
          Q.ofNat n * C_q := by
        have h1 : (Q.ofNat (n * n) * qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              Q.ofNat n * (Q.divPos (Q.abs (qOfScaled (phiSum : Int) (SSL * SF) SSL_SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
                Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
              (Q.ofNat (n * n) * (Q.divPos t0E_q (Q.ofInt 2) (by decide) + qOfScaled (dualE : Int) SF SF_pos + Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
                Q.ofNat n * (Q.abs t0E_q + Q.abs (qOfScaled qErrE_SF SF SF_pos) + C_thE * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) +
              (Q.ofNat (n * n) * (Q.divPos t0O_q (Q.ofInt 2) (by decide) + qOfScaled (dualO : Int) SF SF_pos + Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
                Q.ofNat n * (Q.abs t0O_q + qOfScaled ((tMO - t0O : Nat) : Int) SF SF_pos + Q.abs (qOfScaled qErrO_SF SF SF_pos) + C_thO * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
            Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 +
              ((Q.divPos t0E_q (Q.ofInt 2) (by decide) + qOfScaled (dualE : Int) SF SF_pos + Q.divPos (qOfScaled qErrE_SF SF SF_pos) (Q.ofInt 2) (by decide)) +
               (Q.divPos t0O_q (Q.ofInt 2) (by decide) + qOfScaled (dualO : Int) SF SF_pos + Q.divPos (qOfScaled qErrO_SF SF SF_pos) (Q.ofInt 2) (by decide)))) +
            Q.ofNat n * C_q := by
          dsimp only [C_q]; simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact Q.eq_trans h1 (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add (Q.eq_refl _) hq_comb)) (Q.eq_refl _))
      have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_lin * n) :=
        Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hClin)
          (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
      exact Q.le_trans (Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hsum1 hR_split))
        (Q.le_trans (Q.le_of_le_of_eq hcomb hfin) (Q.add_le_add (Q.le_refl _) hC_step))

#print axioms kantorovich_phi_all
#print axioms kantorovich_phi_53

end E34Phi

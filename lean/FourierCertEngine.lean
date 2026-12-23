/-
  FourierCertEngine.lean — Decidable Zero-AnalyticBridge Certificate Engine for Erdős #34.

  Pure Core Lean 4 (Init-only, imports `FourierKantorovich`; ZERO Mathlib, ZERO `Real`,
  ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms!).

  Provides fast `decide +kernel` checkers and end-to-end soundness theorems directly on
  `E34OE.distinctSumCount n π` for BOTH:
    * `ALL` (`all_end_to_end`) — arbitrary permutations `E34OE.IsPerm n π`
    * `5:3` (`five_three_end_to_end`) — fixed-parity permutations (`FixedParity`)

  Architecture:
    §1. Exact integer convex hulls (`checkHullPts`, `toQHull`) and balanced `HullTree`
        O(log M) line-dominance verifier (`hullDom`, `hullDom_sound`).
    §2. Lockstep symmetric adaptive-stride bin verifiers (`checkBinsAll`, `checkBins53`)
        combining `bin_c2_envelope`, `hullDom_sound`, `tv_potential_bound`, `perm_sum_*`,
        and `QHull.sum_*_le`.
    §3. Header (`CertHeader`), pre-checked `errWeights` & `I_m` bounds, and strict root
        box enclosure verifiers (`checkRootsAll`, `checkRoots53`).
    §4. Exact dyadic box-cover tree (`DyadicTree`) and per-leaf / chunk verifiers
        (`checkLeafAll`, `checkLeaf53`, `checkChunkAll`, `checkChunk53`).
    §5. Master end-to-end theorems (`all_end_to_end`, `five_three_end_to_end`).
-/
import FourierKantorovich

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34Cert

open E34OE E34MomentChirality E34FK E34FK.QC

/-! ## Section 1: Exact Integer Convex Hulls & Balanced `HullTree` Verifier -/

theorem SX_SF_pos : 0 < SX * SF := by decide
theorem SF_SC_pos : 0 < SF * SC := by decide

/-- Sum of `f 0 + ... + f (n - 1)` in `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_eq_sumRange (f : Nat → Int) (S : Nat) (hS : 0 < S) :
    ∀ n : Nat, qOfScaled (sumInt f n) S hS ≈ Q.sumRange (fun k => qOfScaled (f k) S hS) n
  | 0 => by simp only [sumInt, Q.sumRange, qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
  | n + 1 => by
    simp only [sumInt, Q.sumRange]
    have hadd : qOfScaled (sumInt f n + f n) S hS ≈ qOfScaled (sumInt f n) S hS + qOfScaled (f n) S hS := by
      simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
    exact Q.eq_trans hadd (Q.add_eq_add (sumInt_eq_sumRange f S hS n) (Q.eq_refl _))

theorem sumInt_shift (f : Nat → Int) :
    ∀ m : Nat, sumInt f (m + 1) = f 0 + sumInt (fun k => f (k + 1)) m
  | 0 => by simp [sumInt]
  | m + 1 => by
    change sumInt f (m + 1) + f (m + 1) = f 0 + (sumInt (fun k => f (k + 1)) m + f (m + 1))
    rw [sumInt_shift f m]; omega

theorem rangeSum_mono (π : Nat → Nat) (a : Nat) :
    ∀ b c, b ≤ c → rangeSum π a b ≤ rangeSum π a c
  | b, 0, h => by
    have hb0 : b = 0 := by omega
    subst hb0; exact Nat.le_refl _
  | b, c + 1, h => by
    by_cases hbc : b ≤ c
    · have ih := rangeSum_mono π a b c hbc
      simp only [rangeSum]; omega
    · have : b = c + 1 := by omega
      subst this; exact Nat.le_refl _

/-- Single-pass exact integer checker for a piecewise-linear non-increasing convex hull
    `pts : List (Int × Int)` with `x` at scale `SX = 10^6`, `y` at scale `SF = 10^9`.
    Returns `some twoAreaInt` (exact `2 * Area` at scale `SX * SF`) iff valid. -/
def checkHullStep (xp yp xc yc acc : Int) : List (Int × Int) → Option Int
  | [] => if xc == (SX : Int) then some acc else none
  | (xn, yn) :: rs =>
    if xc < xn && yn ≤ yc && (yc - yp) * (xn - xc) ≤ (yn - yc) * (xc - xp) then
      checkHullStep xc yc xn yn (acc + (yc + yn) * (xn - xc)) rs
    else none

def checkHullPts : List (Int × Int) → Option Int
  | (x0, y0) :: (x1, y1) :: rs =>
    if x0 == 0 && x0 < x1 && y1 ≤ y0 then
      checkHullStep x0 y0 x1 y1 ((y0 + y1) * (x1 - x0)) rs
    else none
  | _ => none

private theorem getD_cons_succ {α : Type} (a : α) (as : List α) (k : Nat) (d : α) :
    (a :: as).getD (k + 1) d = as.getD k d := rfl

private theorem getD_cons_zero {α : Type} (a : α) (as : List α) (d : α) :
    (a :: as).getD 0 d = a := rfl

theorem checkHullStep_sound :
    ∀ (rs : List (Int × Int)) (xp yp xc yc acc a : Int),
      checkHullStep xp yp xc yc acc rs = some a →
      let L : List (Int × Int) := (xp, yp) :: (xc, yc) :: rs
      (L.getD (rs.length + 1) (0, 0)).1 = (SX : Int) ∧
      (∀ k, 1 ≤ k → k < rs.length + 1 →
        (L.getD k (0, 0)).1 < (L.getD (k + 1) (0, 0)).1 ∧
        (L.getD (k + 1) (0, 0)).2 ≤ (L.getD k (0, 0)).2) ∧
      (∀ k, k < rs.length →
        ((L.getD (k + 1) (0, 0)).2 - (L.getD k (0, 0)).2) *
          ((L.getD (k + 2) (0, 0)).1 - (L.getD (k + 1) (0, 0)).1) ≤
        ((L.getD (k + 2) (0, 0)).2 - (L.getD (k + 1) (0, 0)).2) *
          ((L.getD (k + 1) (0, 0)).1 - (L.getD k (0, 0)).1)) ∧
      a = acc + sumInt (fun k =>
        ((L.getD (k + 1) (0, 0)).2 + (L.getD (k + 2) (0, 0)).2) *
          ((L.getD (k + 2) (0, 0)).1 - (L.getD (k + 1) (0, 0)).1)) rs.length
  | [], xp, yp, xc, yc, acc, a, h => by
    simp only [checkHullStep] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      simp only [beq_iff_eq] at heq
      refine ⟨heq, fun k hk1 hk2 => by simp at hk2; omega, fun k hk => by simp at hk, ?_⟩
      simp only [List.length_nil, sumInt]; omega
    · simp at h
  | (xn, yn) :: rs', xp, yp, xc, yc, acc, a, h => by
    simp only [checkHullStep] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hinc1, hdec1⟩, hconv1⟩ := hcond
      have ih := checkHullStep_sound rs' xc yc xn yn (acc + (yc + yn) * (xn - xc)) a h
      obtain ⟨hend, hstep, hcv, harea⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [List.length_cons, getD_cons_succ] using hend
      · intro k hk1 hk2
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => exact ⟨hinc1, hdec1⟩
          | succ k'' =>
            have hs := hstep (k'' + 1) (by omega) (by simp at hk2; omega)
            simpa only [getD_cons_succ] using hs
      · intro k hk
        cases k with
        | zero => exact hconv1
        | succ k' =>
          have hc := hcv k' (by simp at hk; omega)
          simpa only [getD_cons_succ] using hc
      · simp only [List.length_cons]
        rw [sumInt_shift]
        have hrest : sumInt (fun k =>
            ((((xp, yp) :: (xc, yc) :: (xn, yn) :: rs').getD (k + 1 + 1) (0, 0)).2 +
             (((xp, yp) :: (xc, yc) :: (xn, yn) :: rs').getD (k + 1 + 2) (0, 0)).2) *
            ((((xp, yp) :: (xc, yc) :: (xn, yn) :: rs').getD (k + 1 + 2) (0, 0)).1 -
             (((xp, yp) :: (xc, yc) :: (xn, yn) :: rs').getD (k + 1 + 1) (0, 0)).1)) rs'.length =
            sumInt (fun k =>
            ((((xc, yc) :: (xn, yn) :: rs').getD (k + 1) (0, 0)).2 +
             (((xc, yc) :: (xn, yn) :: rs').getD (k + 2) (0, 0)).2) *
            ((((xc, yc) :: (xn, yn) :: rs').getD (k + 2) (0, 0)).1 -
             (((xc, yc) :: (xn, yn) :: rs').getD (k + 1) (0, 0)).1)) rs'.length := rfl
        rw [hrest]
        change a = acc + ((yc + yn) * (xn - xc) + _)
        omega
    · simp at h

theorem checkHullPts_sound (pts : List (Int × Int)) (a : Int) (h : checkHullPts pts = some a) :
    2 ≤ pts.length ∧
    (pts.getD 0 (0, 0)).1 = 0 ∧
    (pts.getD (pts.length - 1) (0, 0)).1 = (SX : Int) ∧
    (∀ k, k < pts.length - 1 →
      (pts.getD k (0, 0)).1 < (pts.getD (k + 1) (0, 0)).1 ∧
      (pts.getD (k + 1) (0, 0)).2 ≤ (pts.getD k (0, 0)).2) ∧
    (∀ k, k + 1 < pts.length - 1 →
      ((pts.getD (k + 1) (0, 0)).2 - (pts.getD k (0, 0)).2) *
        ((pts.getD (k + 2) (0, 0)).1 - (pts.getD (k + 1) (0, 0)).1) ≤
      ((pts.getD (k + 2) (0, 0)).2 - (pts.getD (k + 1) (0, 0)).2) *
        ((pts.getD (k + 1) (0, 0)).1 - (pts.getD k (0, 0)).1)) ∧
    a = sumInt (fun k =>
      ((pts.getD k (0, 0)).2 + (pts.getD (k + 1) (0, 0)).2) *
        ((pts.getD (k + 1) (0, 0)).1 - (pts.getD k (0, 0)).1)) (pts.length - 1) := by
  cases pts with
  | nil => simp [checkHullPts] at h
  | cons p0 rest1 =>
    cases rest1 with
    | nil => simp [checkHullPts] at h
    | cons p1 rs =>
      rcases p0 with ⟨x0, y0⟩; rcases p1 with ⟨x1, y1⟩
      simp only [checkHullPts] at h
      split at h
      · rename_i h0
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
        obtain ⟨⟨hx0, hinc0⟩, hdec0⟩ := h0
        have hs := checkHullStep_sound rs x0 y0 x1 y1 ((y0 + y1) * (x1 - x0)) a h
        obtain ⟨hend, hstep, hcv, harea⟩ := hs
        have hlen : ((x0, y0) :: (x1, y1) :: rs).length = rs.length + 2 := by simp
        refine ⟨by omega, hx0, ?_, ?_, ?_, ?_⟩
        · simpa only [hlen, show rs.length + 2 - 1 = rs.length + 1 by omega] using hend
        · intro k hk
          cases k with
          | zero => exact ⟨hinc0, hdec0⟩
          | succ k' => exact hstep (k' + 1) (by omega) (by omega)
        · intro k hk
          exact hcv k (by omega)
        · rw [hlen, show rs.length + 2 - 1 = rs.length + 1 by omega, sumInt_shift]
          exact harea
      · simp at h

/-- Construct a verified `QHull` from `checkHullPts pts = some a`. -/
def toQHull (pts : List (Int × Int)) (a : Int) (h : checkHullPts pts = some a) : QHull where
  xs k := qOfScaled (pts.getD k (0, 0)).1 SX SX_pos
  ys k := qOfScaled (pts.getD k (0, 0)).2 SF SF_pos
  M := pts.length - 1
  hM := by have := (checkHullPts_sound pts a h).1; omega
  hx0 := by
    have h0 := (checkHullPts_sound pts a h).2.1
    simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; rw [h0]; omega
  hxM := by
    have hM := (checkHullPts_sound pts a h).2.2.1
    simp only [qOfScaled, Q.one, Q.ofInt, Q.eq]; rw [hM]; omega
  hinc := by
    intro k hk
    have h1 := ((checkHullPts_sound pts a h).2.2.2.1 k hk).1
    simp only [qOfScaled, Q.lt]
    exact Int.mul_lt_mul_of_pos_right h1 (by decide : (0 : Int) < SX)
  hdec := by
    intro k hk
    have h1 := ((checkHullPts_sound pts a h).2.2.2.1 k hk).2
    simp only [qOfScaled, Q.le]
    exact Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ SF)
  hconv := by
    intro k hk
    have h1 := (checkHullPts_sound pts a h).2.2.2.2.1 k hk
    simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hfac : (0 : Int) ≤ ((SF : Int) * (SF : Int) * (SF : Int)) * ((SX : Int) * (SX : Int) * (SX : Int)) := by
      decide
    have hm := Int.mul_le_mul_of_nonneg_right h1 hfac
    push_cast at hm ⊢; grind

theorem toQHull_twoArea (pts : List (Int × Int)) (a : Int) (h : checkHullPts pts = some a) :
    (toQHull pts a h).twoArea ≈ qOfScaled a (SX * SF) SX_SF_pos := by
  have ha := (checkHullPts_sound pts a h).2.2.2.2.2
  unfold QHull.twoArea toQHull
  dsimp only
  have hterm : Q.sumRange (fun k =>
      (qOfScaled (pts.getD k (0, 0)).2 SF SF_pos + qOfScaled (pts.getD (k + 1) (0, 0)).2 SF SF_pos) *
      (qOfScaled (pts.getD (k + 1) (0, 0)).1 SX SX_pos - qOfScaled (pts.getD k (0, 0)).1 SX SX_pos)) (pts.length - 1) ≈
      Q.sumRange (fun k => qOfScaled
        (((pts.getD k (0, 0)).2 + (pts.getD (k + 1) (0, 0)).2) *
         ((pts.getD (k + 1) (0, 0)).1 - (pts.getD k (0, 0)).1)) (SX * SF) SX_SF_pos) (pts.length - 1) := by
    apply Q.sumRange_eq; intro k _
    simp only [qOfScaled, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq]
    push_cast; grind
  exact Q.eq_trans hterm (Q.eq_trans (sumInt_eq_sumRange _ (SX * SF) SX_SF_pos (pts.length - 1)).symm (by rw [← ha]; exact Q.eq_refl _))

/-- Vertex record for `O(log M)` balanced binary tree supporting-vertex lookup. -/
structure HullVert where
  v    : Nat
  x    : Int
  y    : Int
  hasL : Bool
  dxL  : Int   -- x_v - x_{v-1}
  dyL  : Int   -- y_{v-1} - y_v
  hasR : Bool
  dxR  : Int   -- x_{v+1} - x_v
  dyR  : Int   -- y_v - y_{v+1}

inductive HullTree where
  | leaf (hv : HullVert)
  | node (dxS dyS : Int) (left right : HullTree)

def defaultVert : HullVert := ⟨0, 0, 0, false, 0, 0, false, 0, 0⟩

def extractVertsAux (v : Nat) (hasL : Bool) (xP yP : Int) : List (Int × Int) → List HullVert
  | [] => []
  | [(x, y)] =>
    [{ v := v, x := x, y := y, hasL := hasL,
       dxL := if hasL then x - xP else 0, dyL := if hasL then yP - y else 0,
       hasR := false, dxR := 0, dyR := 0 }]
  | (x, y) :: (xn, yn) :: rs =>
    { v := v, x := x, y := y, hasL := hasL,
      dxL := if hasL then x - xP else 0, dyL := if hasL then yP - y else 0,
      hasR := true, dxR := xn - x, dyR := y - yn } ::
    extractVertsAux (v + 1) true x y ((xn, yn) :: rs)

def buildHullTreeAux : Nat → List HullVert → HullTree
  | 0, vs => HullTree.leaf (vs.headD defaultVert)
  | fuel + 1, vs =>
    if vs.length ≤ 1 then HullTree.leaf (vs.headD defaultVert)
    else
      let mid := vs.length / 2
      let L := vs.take mid
      let R := vs.drop mid
      let hvm := R.headD defaultVert
      HullTree.node hvm.dxL hvm.dyL (buildHullTreeAux fuel L) (buildHullTreeAux fuel R)

def buildHullTree (pts : List (Int × Int)) : HullTree :=
  buildHullTreeAux pts.length (extractVertsAux 0 false 0 0 pts)

/-- O(log M) exact integer line-dominance test:
    checks whether `b/SF - (phi/SF) * x ≤ H.eval x` for ALL `x ∈ [0, 1]`. -/
def hullDom (t : HullTree) (b phi : Int) : Bool :=
  match t with
  | .leaf hv =>
    (!hv.hasL || phi * hv.dxL ≤ hv.dyL * (SX : Int)) &&
    (!hv.hasR || hv.dyR * (SX : Int) ≤ phi * hv.dxR) &&
    (b * (SX : Int) ≤ hv.y * (SX : Int) + phi * hv.x)
  | .node dxS dyS l r =>
    if dyS * (SX : Int) ≤ phi * dxS then hullDom l b phi else hullDom r b phi

def vertValid (pts : List (Int × Int)) (hv : HullVert) : Prop :=
  hv.v < pts.length ∧
  pts.getD hv.v (0, 0) = (hv.x, hv.y) ∧
  (0 < hv.v → hv.hasL = true ∧
    hv.dxL = hv.x - (pts.getD (hv.v - 1) (0, 0)).1 ∧
    hv.dyL = (pts.getD (hv.v - 1) (0, 0)).2 - hv.y) ∧
  (hv.v + 1 < pts.length → hv.hasR = true ∧
    hv.dxR = (pts.getD (hv.v + 1) (0, 0)).1 - hv.x ∧
    hv.dyR = hv.y - (pts.getD (hv.v + 1) (0, 0)).2)

def hullTreeValid (pts : List (Int × Int)) : HullTree → Prop
  | .leaf hv => vertValid pts hv
  | .node _ _ l r => hullTreeValid pts l ∧ hullTreeValid pts r

private theorem getD_drop {α : Type} (l : List α) (v k : Nat) (d : α) :
    (l.drop v).getD k d = l.getD (v + k) d := by
  simp only [List.getD, List.getElem?_drop]

theorem extractVertsAux_valid (pts : List (Int × Int)) :
    ∀ (suf : List (Int × Int)) (v : Nat) (hasL : Bool) (xP yP : Int),
      suf = pts.drop v →
      (hasL = true → 0 < v ∧ pts.getD (v - 1) (0, 0) = (xP, yP)) →
      (hasL = false → v = 0) →
      ∀ hv ∈ extractVertsAux v hasL xP yP suf, vertValid pts hv
  | [], _, _, _, _, _, _, _, _, hmem => by simp [extractVertsAux] at hmem
  | [(x, y)], v, hasL, xP, yP, hsuf, hT, hF, hv, hmem => by
    simp only [extractVertsAux, List.mem_singleton] at hmem
    subst hmem
    have hlen : 1 = pts.length - v := by
      have := congrArg List.length hsuf; simp at this; exact this
    have hget0 : pts.getD v (0, 0) = (x, y) := by
      have := getD_drop pts v 0 (0, 0); rw [← hsuf, Nat.add_zero] at this; exact this.symm
    dsimp only [vertValid]
    refine ⟨by omega, hget0, ?_, fun h => by omega⟩
    intro hv0
    cases hasL with
    | false => have := hF rfl; omega
    | true =>
      have ⟨_, hp⟩ := hT rfl
      refine ⟨rfl, ?_, ?_⟩ <;> (rw [hp]; rfl)
  | (x, y) :: (xn, yn) :: rs, v, hasL, xP, yP, hsuf, hT, hF, hv, hmem => by
    simp only [extractVertsAux, List.mem_cons] at hmem
    have hlen : rs.length + 2 = pts.length - v := by
      have := congrArg List.length hsuf; simp at this; omega
    have hget0 : pts.getD v (0, 0) = (x, y) := by
      have := getD_drop pts v 0 (0, 0); rw [← hsuf, Nat.add_zero] at this; exact this.symm
    have hget1 : pts.getD (v + 1) (0, 0) = (xn, yn) := by
      have := getD_drop pts v 1 (0, 0); rw [← hsuf] at this; exact this.symm
    rcases hmem with rfl | hmem'
    · dsimp only [vertValid]
      refine ⟨by omega, hget0, ?_, fun _ => ⟨rfl, by rw [hget1], by rw [hget1]⟩⟩
      intro hv0
      cases hasL with
      | false => have := hF rfl; omega
      | true =>
        have ⟨_, hp⟩ := hT rfl
        refine ⟨rfl, ?_, ?_⟩ <;> (rw [hp]; rfl)
    · have hsuf' : (xn, yn) :: rs = pts.drop (v + 1) := by
        rw [← List.drop_drop, ← hsuf]; rfl
      exact extractVertsAux_valid pts ((xn, yn) :: rs) (v + 1) true x y hsuf'
        (fun _ => ⟨by omega, by simpa using hget0⟩) (fun h => by simp at h) hv hmem'

theorem buildHullTreeAux_valid (pts : List (Int × Int)) :
    ∀ (fuel : Nat) (vs : List HullVert),
      vs ≠ [] → (∀ hv ∈ vs, vertValid pts hv) →
      hullTreeValid pts (buildHullTreeAux fuel vs)
  | 0, vs, hne, hall => by
    cases vs with
    | nil => exact absurd rfl hne
    | cons hv _ => exact hall hv List.mem_cons_self
  | fuel + 1, vs, hne, hall => by
    simp only [buildHullTreeAux]
    split
    · cases vs with
      | nil => exact absurd rfl hne
      | cons hv _ => exact hall hv List.mem_cons_self
    · rename_i hgt
      have hlen : 2 ≤ vs.length := by omega
      have hLne : vs.take (vs.length / 2) ≠ [] := by
        intro h; have h1 := congrArg List.length h
        simp only [List.length_take, List.length_nil] at h1; omega
      have hRne : vs.drop (vs.length / 2) ≠ [] := by
        intro h; have h1 := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at h1; omega
      exact ⟨buildHullTreeAux_valid pts fuel _ hLne (fun hv hm => hall hv (List.mem_of_mem_take hm)),
             buildHullTreeAux_valid pts fuel _ hRne (fun hv hm => hall hv (List.mem_of_mem_drop hm))⟩

theorem buildHullTree_valid (pts : List (Int × Int)) (a : Int) (h : checkHullPts pts = some a) :
    hullTreeValid pts (buildHullTree pts) := by
  have hlen := (checkHullPts_sound pts a h).1
  have hne : extractVertsAux 0 false 0 0 pts ≠ [] := by
    cases pts with
    | nil => simp at hlen
    | cons p0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons p1 rs => simp [extractVertsAux]
  exact buildHullTreeAux_valid pts pts.length _ hne
    (extractVertsAux_valid pts pts 0 false 0 0 (by simp) (fun h => by simp at h) (fun _ => rfl))

private theorem hullDom_exists_vert (pts : List (Int × Int)) (b phi : Int) :
    ∀ (t : HullTree), hullTreeValid pts t → hullDom t b phi = true →
      ∃ hv, vertValid pts hv ∧
        (!hv.hasL || phi * hv.dxL ≤ hv.dyL * (SX : Int)) = true ∧
        (!hv.hasR || hv.dyR * (SX : Int) ≤ phi * hv.dxR) = true ∧
        b * (SX : Int) ≤ hv.y * (SX : Int) + phi * hv.x
  | .leaf hv, hval, hdom => by
    simp only [hullDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hv, hval, hdom.1.1, hdom.1.2, hdom.2⟩
  | .node dxS dyS l r, ⟨hl, hr⟩, hdom => by
    simp only [hullDom] at hdom
    split at hdom
    · exact hullDom_exists_vert pts b phi l hl hdom
    · exact hullDom_exists_vert pts b phi r hr hdom

/-- **Soundness of `hullDom`:** if `hullDom (buildHullTree pts) b phi = true`, then
    `b/SF - (phi/SF) * x ≤ (toQHull pts a h).eval x` for EVERY `x ∈ [0, 1]`! -/
theorem hullDom_sound (pts : List (Int × Int)) (a : Int) (h : checkHullPts pts = some a)
    (b phi : Int) (hdom : hullDom (buildHullTree pts) b phi = true) :
    ∀ x : Q, Q.zero ≤q x → x ≤q Q.one →
      qOfScaled b SF SF_pos + (-qOfScaled phi SF SF_pos) * x ≤q (toQHull pts a h).eval x := by
  have hval := buildHullTree_valid pts a h
  obtain ⟨hv, ⟨hv_lt, hv_pt, hv_L, hv_R⟩, hL_ok, hR_ok, hpt_ok⟩ :=
    hullDom_exists_vert pts b phi (buildHullTree pts) hval hdom
  let H := toQHull pts a h
  have hvM : hv.v ≤ H.M := by dsimp [H, toQHull]; omega
  refine H.dominates_line (qOfScaled b SF SF_pos) (-qOfScaled phi SF SF_pos) hv.v hvM ?_ ?_ ?_
  · intro hv0
    have ⟨hhasL, hdxL, hdyL⟩ := hv_L hv0
    simp only [hhasL, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hL_ok
    dsimp only [H, toQHull]
    rw [hv_pt]
    simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hfac : (0 : Int) ≤ (SF : Int) * (SF : Int) * (SX : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hL_ok hfac
    rw [hdxL, hdyL] at hm; grind
  · intro hvlt
    have ⟨hhasR, hdxR, hdyR⟩ := hv_R (by dsimp [H, toQHull] at hvlt; omega)
    simp only [hhasR, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hR_ok
    dsimp only [H, toQHull]
    rw [hv_pt]
    simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le]
    have hfac : (0 : Int) ≤ (SF : Int) * (SF : Int) * (SX : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hR_ok hfac
    rw [hdxR, hdyR] at hm; grind
  · dsimp only [H, toQHull]
    rw [hv_pt]
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.neg_def, Q.add, Q.mul, Q.neg, Q.le]
    have hfac : (0 : Int) ≤ (SF : Int) * (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hpt_ok hfac
    grind

/-! ## Section 2: Lockstep Adaptive-Stride Bin Verifiers (`ALL` & `5:3`) -/

/-- Exact integer ceiling division by `SC = 10^15`: `z ≤ SC * ceilDivSC z` for ALL `z : Int`. -/
def ceilDivSC (z : Int) : Int := (z + (SC : Int) - 1) / (SC : Int)

theorem le_ceilDivSC (z : Int) : z ≤ (SC : Int) * ceilDivSC z := by
  unfold ceilDivSC SC; omega

theorem qOfScaled_le_ceilDivSC (z : Int) :
    qOfScaled z (SF * SC) SF_SC_pos ≤q qOfScaled (ceilDivSC z) SF SF_pos := by
  have h := le_ceilDivSC z
  simp only [qOfScaled, Q.le]
  have hsf : (0 : Int) ≤ (SF : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right h hsf
  push_cast; grind

/-- Extract every `step`-th row from `rows`: `[rows[0], rows[step], rows[2*step], ...]`. -/
def strideList (step : Nat) (rows : List (List (Int × Int))) : List (List (Int × Int)) :=
  if step == 0 then [] else go rows.length rows
where
  go : Nat → List (List (Int × Int)) → List (List (Int × Int))
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, r :: rs => r :: go fuel (rs.drop (step - 1))

theorem strideList_go_len (step : Nat) (hstep : 0 < step) :
    ∀ (fuel : Nat) (rows : List (List (Int × Int))),
      rows.length ≤ fuel →
      ∀ (m : Nat), rows.length = m * step + 1 →
      (strideList.go step fuel rows).length = m + 1
  | 0, [], _, m, hlen => by simp at hlen
  | 0, _ :: _, hfuel, _, _ => by simp at hfuel
  | _ + 1, [], _, m, hlen => by simp at hlen
  | fuel + 1, r :: rs, hfuel, 0, hlen => by
    simp only [Nat.zero_mul, Nat.zero_add, List.length_cons] at hlen
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hrs]
    cases fuel <;> simp [strideList.go]
  | fuel + 1, r :: rs, hfuel, m + 1, hlen => by
    simp only [strideList.go, List.length_cons]
    have hdrop_len : (rs.drop (step - 1)).length = m * step + 1 := by
      simp only [List.length_drop]; simp only [List.length_cons] at hlen
      have : (m + 1) * step = m * step + step := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdrop_fuel : (rs.drop (step - 1)).length ≤ fuel := by
      simp only [List.length_drop]; simp only [List.length_cons] at hfuel; omega
    have hih := strideList_go_len step hstep fuel (rs.drop (step - 1)) hdrop_fuel m hdrop_len
    omega

theorem strideList_go_getD (step : Nat) (hstep : 0 < step) :
    ∀ (fuel : Nat) (rows : List (List (Int × Int))) (j : Nat),
      rows.length ≤ fuel → j * step < rows.length →
      (strideList.go step fuel rows).getD j [] = rows.getD (j * step) []
  | 0, rows, j, hfuel, hj => by omega
  | _ + 1, [], j, _, hj => by simp at hj
  | fuel + 1, r :: rs, 0, _, _ => by simp [strideList.go]
  | fuel + 1, r :: rs, j + 1, hfuel, hj => by
    simp only [strideList.go, getD_cons_succ]
    have hdrop_lt : j * step < (rs.drop (step - 1)).length := by
      simp only [List.length_drop]; simp only [List.length_cons] at hj
      have : (j + 1) * step = j * step + step := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdrop_fuel : (rs.drop (step - 1)).length ≤ fuel := by
      simp only [List.length_drop]; simp only [List.length_cons] at hfuel; omega
    have hih := strideList_go_getD step hstep fuel (rs.drop (step - 1)) j hdrop_fuel hdrop_lt
    rw [hih, getD_drop]
    have he : step - 1 + j * step + 1 = (j + 1) * step := by
      have : (j + 1) * step = j * step + step := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h1 : (r :: rs).getD ((j + 1) * step) [] = rs.getD ((j + 1) * step - 1) [] := by
      cases h : (j + 1) * step with
      | zero => omega
      | succ k => simp [getD_cons_succ]
    rw [h1, show (j + 1) * step - 1 = step - 1 + j * step by omega]

theorem strideList_len_and_getD (step m : Nat) (hstep : 0 < step)
    (rows : List (List (Int × Int))) (hlen : rows.length = m * step + 1) :
    (strideList step rows).length = m + 1 ∧
    ∀ j, j ≤ m → (strideList step rows).getD j [] = rows.getD (j * step) [] := by
  have hne : (step == 0) = false := by
    cases step with | zero => omega | succ _ => rfl
  unfold strideList; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨strideList_go_len step hstep rows.length rows (Nat.le_refl _) m hlen, fun j hj => ?_⟩
  have hlt : j * step < rows.length := by
    have : j * step ≤ m * step := Nat.mul_le_mul_right step hj
    omega
  exact strideList_go_getD step hstep rows.length rows j (Nat.le_refl _) hlt

/-- Fast dot product `(∑ kc_i * rc_i, ∑ ks_i * rs_i)` in one pass over `(kc, ks, row)`. -/
def evalDotRowAux : List Int → List Int → List (Int × Int) → Int → Int → Int × Int
  | c :: cs, s :: ss', (rc, rs) :: rrest, ac, as' =>
    evalDotRowAux cs ss' rrest (ac + c * rc) (as' + s * rs)
  | _, _, _, ac, as' => (ac, as')

def evalDotRow (kc ks : List Int) (row : List (Int × Int)) : Int × Int :=
  if kc.isEmpty && ks.isEmpty then (0, 0) else evalDotRowAux kc ks row 0 0

private theorem evalDotRowAux_eq :
    ∀ (kc ks : List Int) (row : List (Int × Int)) (ac as' : Int),
      kc.length = ks.length → kc.length = row.length →
      evalDotRowAux kc ks row ac as' =
        (ac + sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) kc.length,
         as' + sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) kc.length)
  | [], [], [], ac, as', _, _ => by simp [evalDotRowAux, sumInt]
  | c :: cs, s :: ss', (rc, rs) :: rrest, ac, as', h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have ih := evalDotRowAux_eq cs ss' rrest (ac + c * rc) (as' + s * rs) (by omega) (by omega)
    simp only [evalDotRowAux, List.length_cons]
    rw [ih, sumInt_shift, sumInt_shift]
    simp only [getD_cons_zero, getD_cons_succ]
    exact Prod.ext (by omega) (by omega)
  | [], _ :: _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, h1, _ => by simp at h1
  | [], [], _ :: _, _, _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, _, _, h2 => by simp at h2

theorem checkRows_row_len (wms : List (Int × Int)) :
    ∀ (rows : List (List (Int × Int))),
      checkRows wms rows = true →
      (rows.head?.map List.length = some wms.length) →
      ∀ j, j < rows.length → (rows.getD j []).length = wms.length
  | [], h, _, _, _ => by simp [checkRows] at h
  | [r0], _, hhd, j, hj => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhd
    cases j with
    | zero => exact hhd
    | succ _ => simp at hj
  | r1 :: r2 :: rs, h, hhd, j, hj => by
    simp only [checkRows, Bool.and_eq_true] at h
    have ⟨hl1, hl2, _⟩ := checkRowStep_getD r1 wms r2 h.1
    cases j with
    | zero => exact hl1
    | succ j' =>
      exact checkRows_row_len wms (r2 :: rs) h.2 (by simp [hl2]) j' (by simp at hj; omega)

theorem trigTable_row_len (Tab : TrigTable) (hok : checkTrigTable Tab = true) :
    ∀ j, j ≤ Tab.Nhalf → (Tab.rows.getD j []).length = Tab.K := by
  have hok' := hok
  unfold checkTrigTable at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  have hwms : Tab.wms.length = Tab.K := hok'.2.1.1.1.1.1.1
  have hrows_len : Tab.rows.length = Tab.Nhalf + 1 := hok'.2.1.1.2
  have hrows_hd : Tab.rows.head? = some (List.replicate Tab.K ((SC : Int), 0)) := hok'.2.1.2
  have hrows_ok : checkRows Tab.wms Tab.rows = true := hok'.2.2
  intro j hj
  have h := checkRows_row_len Tab.wms Tab.rows hrows_ok
    (by rw [hrows_hd]; simp [hwms]) j (by omega)
  omega

theorem evalDotRow_bounds (K : Nat) (kc ks : List Int) (row : List (Int × Int))
    (hrow : row.length = K)
    (hlen : (kc = [] ∧ ks = []) ∨ (kc.length = K ∧ ks.length = K)) :
    let (sc, ss) := evalDotRow kc ks row
    Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re +
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≤q
      qOfScaled (ceilDivSC (sc + ss)) SF SF_pos ∧
    Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re -
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≤q
      qOfScaled (ceilDivSC (sc - ss)) SF SF_pos := by
  rcases hlen with ⟨rfl, rfl⟩ | ⟨hkc, hks⟩
  · simp only [evalDotRow, List.isEmpty_nil, Bool.and_self, ↓reduceIte]
    have h0 : Q.sumRange (fun i =>
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re +
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈ Q.zero := by
      have hpw := Q.sumRange_eq (fun i =>
          qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re +
          qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im)
        (fun _ => Q.zero) K (fun _ _ => by
          simp only [List.getD_nil, qOfScaled, qcOfInt, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; grind)
      exact Q.eq_trans hpw (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
    have h0' : Q.sumRange (fun i =>
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re -
        qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈ Q.zero := by
      have hpw := Q.sumRange_eq (fun i =>
          qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re -
          qOfScaled (([] : List Int).getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im)
        (fun _ => Q.zero) K (fun _ _ => by
          simp only [List.getD_nil, qOfScaled, qcOfInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind)
      exact Q.eq_trans hpw (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
    have hcz : Q.zero ≤q qOfScaled (ceilDivSC (0 + 0)) SF SF_pos := by
      simp only [ceilDivSC, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide
    exact ⟨Q.le_of_eq_of_le h0 hcz, Q.le_of_eq_of_le h0' hcz⟩
  · have hev : evalDotRow kc ks row =
        (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K,
         sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) := by
      unfold evalDotRow
      split
      · rename_i hemp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        rw [hemp.1] at hkc ⊢; rw [hemp.2] at hks ⊢
        have hK0 : K = 0 := by simpa using hkc.symm
        subst hK0; simp [sumInt]
      · have h := evalDotRowAux_eq kc ks row 0 0 (by omega) (by omega)
        rw [hkc] at h; simpa only [Int.zero_add] using h
    rw [hev]; dsimp only
    constructor
    · have heq : Q.sumRange (fun i =>
          qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈
          qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K +
                     sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos := by
        have h1 := Q.sumRange_add
          (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re)
          (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K
        have hc : Q.sumRange (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re) K ≈
            qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K) (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun i _ => by
            simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        have hs : Q.sumRange (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈
            qOfScaled (sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun i _ => by
            simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        have hadd : qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K) (SF * SC) SF_SC_pos +
            qOfScaled (sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos ≈
            qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K +
                       sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos := by
          simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.add_eq_add hc hs) hadd)
      exact Q.le_of_eq_of_le heq (qOfScaled_le_ceilDivSC _)
    · have heq : Q.sumRange (fun i =>
          qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re -
          qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈
          qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K -
                     sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos := by
        have h1 := Q.sumRange_sub
          (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re)
          (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K
        have hc : Q.sumRange (fun i => qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).re) K ≈
            qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K) (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun i _ => by
            simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        have hs : Q.sumRange (fun i => qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt (row.getD i (0, 0))).im) K ≈
            qOfScaled (sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos :=
          Q.eq_trans (Q.sumRange_eq _ _ K fun i _ => by
            simp only [qOfScaled, qcOfInt, Q.mul_def, Q.mul, Q.eq])
            (sumInt_eq_sumRange _ (SF * SC) SF_SC_pos K).symm
        have hsub : qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K) (SF * SC) SF_SC_pos -
            qOfScaled (sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos ≈
            qOfScaled (sumInt (fun i => kc.getD i 0 * (row.getD i (0, 0)).1) K -
                       sumInt (fun i => ks.getD i 0 * (row.getD i (0, 0)).2) K) (SF * SC) SF_SC_pos := by
          simp only [qOfScaled, Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.sub_eq_sub hc hs) hsub)
      exact Q.le_of_eq_of_le heq (qOfScaled_le_ceilDivSC _)

/-- Symmetric bin potential `φ(r)` from `phiPairs : List (Int × Int)` (length `Nhalf_leaf`):
    `phiPairs[j] = (φ(Nhalf_leaf + j), φ(Nhalf_leaf - 1 - j))`. -/
def phiFromPairs (phiPairs : List (Int × Int)) (Nhalf : Nat) (r : Nat) : Q :=
  if Nhalf ≤ r then
    qOfScaled (phiPairs.getD (r - Nhalf) (0, 0)).1 SF SF_pos
  else
    qOfScaled (phiPairs.getD (Nhalf - 1 - r) (0, 0)).2 SF SF_pos

theorem sumRange_phiFromPairs (phiPairs : List (Int × Int)) (Nhalf : Nat) :
    Q.sumRange (phiFromPairs phiPairs Nhalf) (2 * Nhalf) ≈
      qOfScaled (sumInt (fun j => (phiPairs.getD j (0, 0)).1 + (phiPairs.getD j (0, 0)).2) Nhalf) SF SF_pos := by
  have hsplit : Q.sumRange (phiFromPairs phiPairs Nhalf) (2 * Nhalf) ≈
      Q.sumRange (phiFromPairs phiPairs Nhalf) Nhalf +
      Q.sumRange (fun j => phiFromPairs phiPairs Nhalf (Nhalf + j)) Nhalf := by
    have e : 2 * Nhalf = Nhalf + Nhalf := by omega
    rw [e]; exact Q.sumRange_split (phiFromPairs phiPairs Nhalf) Nhalf Nhalf
  have hLo : Q.sumRange (phiFromPairs phiPairs Nhalf) Nhalf ≈
      Q.sumRange (fun j => qOfScaled (phiPairs.getD j (0, 0)).2 SF SF_pos) Nhalf := by
    have h1 : Q.sumRange (phiFromPairs phiPairs Nhalf) Nhalf ≈
        Q.sumRange (fun r => qOfScaled (phiPairs.getD (Nhalf - 1 - r) (0, 0)).2 SF SF_pos) Nhalf := by
      apply Q.sumRange_eq; intro r hr
      simp only [phiFromPairs, show ¬(Nhalf ≤ r) by omega, ↓reduceIte]; exact Q.eq_refl _
    exact Q.eq_trans h1 (Q.sumRange_rev (fun j => qOfScaled (phiPairs.getD j (0, 0)).2 SF SF_pos) Nhalf)
  have hHi : Q.sumRange (fun j => phiFromPairs phiPairs Nhalf (Nhalf + j)) Nhalf ≈
      Q.sumRange (fun j => qOfScaled (phiPairs.getD j (0, 0)).1 SF SF_pos) Nhalf := by
    apply Q.sumRange_eq; intro j _
    simp only [phiFromPairs, show Nhalf ≤ Nhalf + j by omega, ↓reduceIte, show Nhalf + j - Nhalf = j by omega]
    exact Q.eq_refl _
  have hcomb : Q.sumRange (fun j => qOfScaled (phiPairs.getD j (0, 0)).2 SF SF_pos) Nhalf +
      Q.sumRange (fun j => qOfScaled (phiPairs.getD j (0, 0)).1 SF SF_pos) Nhalf ≈
      Q.sumRange (fun j => qOfScaled ((phiPairs.getD j (0, 0)).1 + (phiPairs.getD j (0, 0)).2) SF SF_pos) Nhalf := by
    refine Q.eq_trans (Q.sumRange_add _ _ Nhalf).symm (Q.sumRange_eq _ _ Nhalf fun j _ => ?_)
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
  exact Q.eq_trans hsplit (Q.eq_trans (Q.add_eq_add hLo hHi) (Q.eq_trans hcomb (sumInt_eq_sumRange _ SF SF_pos Nhalf).symm))

def maxInt (a b : Int) : Int := if b ≤ a then a else b

/-- Lockstep 1-class (`ALL`) symmetric bin verifier. -/
def checkBinsAllGo (kc ks : List Int) (tAll : HullTree)
    (hiPrev loPrev phiAcc : Int) :
    List (List (Int × Int)) → List (Int × Int) → Option Int
  | [], [] => some phiAcc
  | row :: rrest, (phiHi, phiLo) :: prest =>
    let ev := evalDotRow kc ks row
    let hiCur := ceilDivSC (ev.1 + ev.2)
    let loCur := ceilDivSC (ev.1 - ev.2)
    let bHi := maxInt hiPrev hiCur
    let bLo := maxInt loPrev loCur
    if 0 ≤ phiHi && 0 ≤ phiLo && hullDom tAll bHi phiHi && hullDom tAll bLo phiLo then
      checkBinsAllGo kc ks tAll hiCur loCur (phiAcc + phiHi + phiLo) rrest prest
    else none
  | _, _ => none

def checkBinsAll (srows : List (List (Int × Int))) (kc ks : List Int)
    (tAll : HullTree) (phiPairs : List (Int × Int)) : Option Int :=
  match srows with
  | [] => none
  | r0 :: rrest =>
    let ev0 := evalDotRow kc ks r0
    checkBinsAllGo kc ks tAll (ceilDivSC (ev0.1 + ev0.2)) (ceilDivSC (ev0.1 - ev0.2)) 0 rrest phiPairs

theorem checkBinsAllGo_sound (kc ks : List Int) (tAll : HullTree) :
    ∀ (r0 : List (Int × Int)) (rrest : List (List (Int × Int))) (phiPairs : List (Int × Int))
      (phiAcc phiSum : Int),
      let ev0 := evalDotRow kc ks r0
      checkBinsAllGo kc ks tAll (ceilDivSC (ev0.1 + ev0.2)) (ceilDivSC (ev0.1 - ev0.2)) phiAcc rrest phiPairs = some phiSum →
      rrest.length = phiPairs.length ∧
      phiSum = phiAcc + sumInt (fun j => (phiPairs.getD j (0, 0)).1 + (phiPairs.getD j (0, 0)).2) phiPairs.length ∧
      ∀ j, j < phiPairs.length →
        let evA := evalDotRow kc ks ((r0 :: rrest).getD j [])
        let evB := evalDotRow kc ks ((r0 :: rrest).getD (j + 1) [])
        let hiA := ceilDivSC (evA.1 + evA.2); let hiB := ceilDivSC (evB.1 + evB.2)
        let loA := ceilDivSC (evA.1 - evA.2); let loB := ceilDivSC (evB.1 - evB.2)
        let p := phiPairs.getD j (0, 0)
        0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        hullDom tAll (maxInt hiA hiB) p.1 = true ∧
        hullDom tAll (maxInt loA loB) p.2 = true
  | r0, [], [], phiAcc, phiSum, h => by
    simp only [checkBinsAllGo, Option.some.injEq] at h
    exact ⟨rfl, by simp [sumInt]; omega, fun j hj => by simp at hj⟩
  | r0, r1 :: rrest, (pHi, pLo) :: prest, phiAcc, phiSum, h => by
    unfold checkBinsAllGo at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hp1, hp2⟩, hdHi⟩, hdLo⟩ := hcond
      have ih := checkBinsAllGo_sound kc ks tAll r1 rrest prest (phiAcc + pHi + pLo) phiSum h
      obtain ⟨hlen, hsum, hall⟩ := ih
      refine ⟨by simp [hlen], ?_, ?_⟩
      · simp only [List.length_cons]; rw [sumInt_shift]; simp only [getD_cons_zero, getD_cons_succ]; omega
      · intro j hj
        cases j with
        | zero => exact ⟨hp1, hp2, hdHi, hdLo⟩
        | succ j' => exact hall j' (by simp at hj; omega)
    · simp at h
  | _, [], _ :: _, _, _, h => by simp [checkBinsAllGo] at h
  | _, _ :: _, [], _, _, h => by simp [checkBinsAllGo] at h

/-- Lockstep 2-class (`5:3`) symmetric bin verifier. -/
def checkBins53Go (kcE ksE kcO ksO : List Int) (tE tO : HullTree)
    (hiEP loEP hiOP loOP phiAcc : Int) :
    List (List (Int × Int)) → List (Int × Int) → Option Int
  | [], [] => some phiAcc
  | row :: rrest, (phiHi, phiLo) :: prest =>
    let evE := evalDotRow kcE ksE row
    let hiEC := ceilDivSC (evE.1 + evE.2)
    let loEC := ceilDivSC (evE.1 - evE.2)
    let evO := evalDotRow kcO ksO row
    let hiOC := ceilDivSC (evO.1 + evO.2)
    let loOC := ceilDivSC (evO.1 - evO.2)
    let bHiE := maxInt hiEP hiEC
    let bLoE := maxInt loEP loEC
    let bHiO := maxInt hiOP hiOC
    let bLoO := maxInt loOP loOC
    if 0 ≤ phiHi && 0 ≤ phiLo &&
       hullDom tE bHiE phiHi && hullDom tE bLoE phiLo &&
       hullDom tO bHiO phiHi && hullDom tO bLoO phiLo then
      checkBins53Go kcE ksE kcO ksO tE tO hiEC loEC hiOC loOC (phiAcc + phiHi + phiLo) rrest prest
    else none
  | _, _ => none

def checkBins53 (srows : List (List (Int × Int))) (kcE ksE kcO ksO : List Int)
    (tE tO : HullTree) (phiPairs : List (Int × Int)) : Option Int :=
  match srows with
  | [] => none
  | r0 :: rrest =>
    let evE0 := evalDotRow kcE ksE r0
    let evO0 := evalDotRow kcO ksO r0
    checkBins53Go kcE ksE kcO ksO tE tO
      (ceilDivSC (evE0.1 + evE0.2)) (ceilDivSC (evE0.1 - evE0.2))
      (ceilDivSC (evO0.1 + evO0.2)) (ceilDivSC (evO0.1 - evO0.2)) 0 rrest phiPairs

theorem checkBins53Go_sound (kcE ksE kcO ksO : List Int) (tE tO : HullTree) :
    ∀ (r0 : List (Int × Int)) (rrest : List (List (Int × Int))) (phiPairs : List (Int × Int))
      (phiAcc phiSum : Int),
      let evE0 := evalDotRow kcE ksE r0
      let evO0 := evalDotRow kcO ksO r0
      checkBins53Go kcE ksE kcO ksO tE tO
        (ceilDivSC (evE0.1 + evE0.2)) (ceilDivSC (evE0.1 - evE0.2))
        (ceilDivSC (evO0.1 + evO0.2)) (ceilDivSC (evO0.1 - evO0.2)) phiAcc rrest phiPairs = some phiSum →
      rrest.length = phiPairs.length ∧
      phiSum = phiAcc + sumInt (fun j => (phiPairs.getD j (0, 0)).1 + (phiPairs.getD j (0, 0)).2) phiPairs.length ∧
      ∀ j, j < phiPairs.length →
        let evEA := evalDotRow kcE ksE ((r0 :: rrest).getD j [])
        let evEB := evalDotRow kcE ksE ((r0 :: rrest).getD (j + 1) [])
        let evOA := evalDotRow kcO ksO ((r0 :: rrest).getD j [])
        let evOB := evalDotRow kcO ksO ((r0 :: rrest).getD (j + 1) [])
        let hiEA := ceilDivSC (evEA.1 + evEA.2); let hiEB := ceilDivSC (evEB.1 + evEB.2)
        let loEA := ceilDivSC (evEA.1 - evEA.2); let loEB := ceilDivSC (evEB.1 - evEB.2)
        let hiOA := ceilDivSC (evOA.1 + evOA.2); let hiOB := ceilDivSC (evOB.1 + evOB.2)
        let loOA := ceilDivSC (evOA.1 - evOA.2); let loOB := ceilDivSC (evOB.1 - evOB.2)
        let p := phiPairs.getD j (0, 0)
        0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        hullDom tE (maxInt hiEA hiEB) p.1 = true ∧
        hullDom tE (maxInt loEA loEB) p.2 = true ∧
        hullDom tO (maxInt hiOA hiOB) p.1 = true ∧
        hullDom tO (maxInt loOA loOB) p.2 = true
  | r0, [], [], phiAcc, phiSum, h => by
    simp only [checkBins53Go, Option.some.injEq] at h
    exact ⟨rfl, by simp [sumInt]; omega, fun j hj => by simp at hj⟩
  | r0, r1 :: rrest, (pHi, pLo) :: prest, phiAcc, phiSum, h => by
    unfold checkBins53Go at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hdHiE⟩, hdLoE⟩, hdHiO⟩, hdLoO⟩ := hcond
      have ih := checkBins53Go_sound kcE ksE kcO ksO tE tO r1 rrest prest (phiAcc + pHi + pLo) phiSum h
      obtain ⟨hlen, hsum, hall⟩ := ih
      refine ⟨by simp [hlen], ?_, ?_⟩
      · simp only [List.length_cons]; rw [sumInt_shift]; simp only [getD_cons_zero, getD_cons_succ]; omega
      · intro j hj
        cases j with
        | zero => exact ⟨hp1, hp2, hdHiE, hdLoE, hdHiO, hdLoO⟩
        | succ j' => exact hall j' (by simp at hj; omega)
    · simp at h
  | _, [], _ :: _, _, _, h => by simp [checkBins53Go] at h
  | _, _ :: _, [], _, _, h => by simp [checkBins53Go] at h

/-- Useful helper: ANY rational `x : Q` is bounded by `Q.ofNat C` for some `C : Nat`. -/
theorem q_exists_nat_bound (x : Q) : ∃ C : Nat, x ≤q Q.ofNat C := by
  refine ⟨x.p.natAbs, ?_⟩
  simp only [Q.ofNat, Q.le]
  have hq : (1 : Int) ≤ (x.q : Int) := by have := x.hq; omega
  have h1 : x.p ≤ (x.p.natAbs : Int) := by omega
  have h2 : (x.p.natAbs : Int) * 1 ≤ (x.p.natAbs : Int) * (x.q : Int) :=
    Int.mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg _)
  omega

/-- Helper: if `x ≤q qOfScaled (maxInt a b) SF SF_pos` and `hullDom ...` holds,
    then for `k ≤ T` we get pointwise dominance by `H.eval x + (φ_bin) * x + qErr_exact`. -/
theorem pointwise_envelope_from_bins
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (T B lvl : Nat) (hB : 0 < B) (hB_lo : Tab.S * Tab.N * B ≤ T) (hB_hi : T < Tab.S * Tab.N * (B + 1))
    (hlvl : lvl ≤ Tab.kN - 1)
    (kc ks hyp : List Int)
    (hlen : (kc = [] ∧ ks = []) ∨ (kc.length = Tab.K ∧ ks.length = Tab.K))
    (hhyp : ∀ i, i < Tab.K → 0 ≤ hyp.getD i 0 ∧
      (kc.getD i 0) * (kc.getD i 0) + (ks.getD i 0) * (ks.getD i 0) ≤ (hyp.getD i 0) * (hyp.getD i 0))
    (pts : List (Int × Int)) (a : Int) (hpts : checkHullPts pts = some a)
    (phiPairs : List (Int × Int)) (hplen : phiPairs.length = Tab.Nhalf / 2 ^ lvl)
    (hbins : ∀ j, j < Tab.Nhalf / 2 ^ lvl →
      let srows := strideList (2 ^ lvl) Tab.rows
      let evA := evalDotRow kc ks (srows.getD j [])
      let evB := evalDotRow kc ks (srows.getD (j + 1) [])
      let hiA := ceilDivSC (evA.1 + evA.2); let hiB := ceilDivSC (evB.1 + evB.2)
      let loA := ceilDivSC (evA.1 - evA.2); let loB := ceilDivSC (evB.1 - evB.2)
      let p := phiPairs.getD j (0, 0)
      hullDom (buildHullTree pts) (maxInt hiA hiB) p.1 = true ∧
      hullDom (buildHullTree pts) (maxInt loA loB) p.2 = true) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let step : Nat := 2 ^ lvl
    let N_leaf : Nat := Tab.N / step
    let Nhalf_leaf : Nat := Tab.Nhalf / step
    let H_leaf : Nat := step * (Tab.S * B)
    let δ_grid : Nat → Q := fun m =>
      qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
      Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
      Q.ofNat (2 * m * Tab.S * Tab.N) * t_half
    let qErr_exact : Q := Q.sumRange (fun i =>
      let m := i + 1
      let hm := qOfScaled (hyp.getD i 0) SF SF_pos
      (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
       δ_grid m + Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
    let F_exact : Nat → Q := fun k => Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) k).re +
      qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) k).im) Tab.K
    ∀ (k : Nat), k ≤ T → ∀ (x : Q), Q.zero ≤q x → x ≤q Q.one →
      F_exact k ≤q
        x * phiFromPairs phiPairs Nhalf_leaf (binOf H_leaf N_leaf k) +
        (toQHull pts a hpts).eval x + qErr_exact := by
  intro hq tw_sub t_half zh step N_leaf Nhalf_leaf H_leaf δ_grid qErr_exact F_exact k hkT x hx0 hx1
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, hkN1, _, _, hrows_len, _, _⟩ := htab
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hstep_dvd_Nh : Nhalf_leaf * step = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_comm]
  have h2Nh : 2 * Nhalf_leaf = N_leaf := by
    dsimp [N_leaf, Nhalf_leaf]; unfold TrigTable.N TrigTable.Nhalf
    have hpow1 : 2 ^ Tab.kN = 2 ^ lvl * (2 * 2 ^ (Tab.kN - 1 - lvl)) := by
      have : 2 * 2 ^ (Tab.kN - 1 - lvl) = 2 ^ (Tab.kN - lvl) := by
        have e : Tab.kN - lvl = (Tab.kN - 1 - lvl) + 1 := by omega
        rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow1, hpow2, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
  have hNh_pos : 0 < Nhalf_leaf := by
    have hpos : 0 < Tab.Nhalf := two_pow_pos (Tab.kN - 1)
    by_cases h : 0 < Nhalf_leaf
    · exact h
    · have : Nhalf_leaf = 0 := by omega
      rw [this, Nat.zero_mul] at hstep_dvd_Nh; omega
  have hN_pos : 0 < N_leaf := by omega
  have hstr := strideList_len_and_getD step Nhalf_leaf hstep_pos Tab.rows (by rw [hrows_len, hstep_dvd_Nh])
  have hrow_len := trigTable_row_len Tab hok
  have henv := bin_c2_envelope Tab hok T B lvl hB hB_lo hB_hi hlvl kc ks hyp hhyp k hkT
  have hr_lt : binOf H_leaf N_leaf k < N_leaf := binOf_lt H_leaf N_leaf k hN_pos
  have hmax_le : ∀ (u v : Int),
      qOfScaled u SF SF_pos ≤q qOfScaled (maxInt u v) SF SF_pos ∧
      qOfScaled v SF SF_pos ≤q qOfScaled (maxInt u v) SF SF_pos := fun u v => by
    unfold maxInt; split
    · rename_i hvu; refine ⟨Q.le_refl _, ?_⟩; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right hvu (by decide)
    · rename_i hlt; refine ⟨?_, Q.le_refl _⟩; simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have hrearr : ∀ (bInt phiInt : Int) (rowVal : Q),
      rowVal ≤q qOfScaled bInt SF SF_pos →
      hullDom (buildHullTree pts) bInt phiInt = true →
      F_exact k ≤q rowVal + qErr_exact →
      F_exact k ≤q x * qOfScaled phiInt SF SF_pos + (toQHull pts a hpts).eval x + qErr_exact := by
    intro bInt phiInt rowVal hrow hdom hFk
    have hd := hullDom_sound pts a hpts bInt phiInt hdom x hx0 hx1
    have h1 : qOfScaled bInt SF SF_pos ≤q x * qOfScaled phiInt SF SF_pos + (toQHull pts a hpts).eval x := by
      have hadd := Q.add_le_add (Q.le_refl (x * qOfScaled phiInt SF SF_pos)) hd
      have hL : qOfScaled bInt SF SF_pos ≈
          x * qOfScaled phiInt SF SF_pos + (qOfScaled bInt SF SF_pos + (-qOfScaled phiInt SF SF_pos) * x) := by
        simp only [Q.add_def, Q.mul_def, Q.neg_def, Q.add, Q.mul, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hL hadd
    exact Q.le_trans hFk (Q.add_le_add (Q.le_trans hrow h1) (Q.le_refl qErr_exact))
  by_cases hge : Nhalf_leaf ≤ binOf H_leaf N_leaf k
  · have hge' : Tab.Nhalf / 2 ^ lvl ≤ binOf (2 ^ lvl * (Tab.S * B)) (Tab.N / 2 ^ lvl) k := hge
    simp only [hge', ↓reduceIte] at henv
    simp only [phiFromPairs, hge, ↓reduceIte]
    let j := binOf H_leaf N_leaf k - Nhalf_leaf
    have hj : j < Nhalf_leaf := by omega
    have hdm := (hbins j hj).1
    have hsA := hstr.2 j (by omega)
    have hsB := hstr.2 (j + 1) (by omega)
    have hbdA := (evalDotRow_bounds Tab.K kc ks (Tab.rows.getD (j * step) [])
      (hrow_len (j * step) (by have := Nat.mul_le_mul_right step (by omega : j ≤ Nhalf_leaf); omega)) hlen).1
    have hbdB := (evalDotRow_bounds Tab.K kc ks (Tab.rows.getD ((j + 1) * step) [])
      (hrow_len ((j + 1) * step) (by have := Nat.mul_le_mul_right step (by omega : j + 1 ≤ Nhalf_leaf); omega)) hlen).1
    rw [hsA, hsB] at hdm
    rcases henv with hL | hR
    · exact hrearr _ _ _ (Q.le_trans hbdA (hmax_le _ _).1) hdm hL
    · exact hrearr _ _ _ (Q.le_trans hbdB (hmax_le _ _).2) hdm hR
  · have hge' : ¬(Tab.Nhalf / 2 ^ lvl ≤ binOf (2 ^ lvl * (Tab.S * B)) (Tab.N / 2 ^ lvl) k) := hge
    simp only [hge', ↓reduceIte] at henv
    simp only [phiFromPairs, hge, ↓reduceIte]
    let j := Nhalf_leaf - 1 - binOf H_leaf N_leaf k
    have hj : j < Nhalf_leaf := by omega
    have hdm := (hbins j hj).2
    have hsA := hstr.2 j (by omega)
    have hsB := hstr.2 (j + 1) (by omega)
    have hbdA := (evalDotRow_bounds Tab.K kc ks (Tab.rows.getD (j * step) [])
      (hrow_len (j * step) (by have := Nat.mul_le_mul_right step (by omega : j ≤ Nhalf_leaf); omega)) hlen).2
    have hbdB := (evalDotRow_bounds Tab.K kc ks (Tab.rows.getD ((j + 1) * step) [])
      (hrow_len ((j + 1) * step) (by have := Nat.mul_le_mul_right step (by omega : j + 1 ≤ Nhalf_leaf); omega)) hlen).2
    rw [hsA, hsB] at hdm
    rcases henv with hL | hR
    · exact hrearr _ _ _ (Q.le_trans hbdA (hmax_le _ _).1) hdm hL
    · exact hrearr _ _ _ (Q.le_trans hbdB (hmax_le _ _).2) hdm hR

/-! ### 2.2 Master Finite-`n` Kantorovich Linear Oracle Bounds (`ALL` & `5:3`) -/

/-- Threshold `N0_tab Tab` guaranteeing `B = T / (S * N) ≥ 1`, `20 * K * tw_p ≤ B * tw_q`,
    and `n^2 * t_half ≤ 4 * S * N * tw_sub` for every `n ≥ N0_tab Tab`. -/
def N0_tab (Tab : TrigTable) : Nat :=
  2 * Tab.S * Tab.N * (20 * Tab.K * Tab.tw_p + 1) + 2

theorem N0_tab_props (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (n T : Nat) (hn : N0_tab Tab ≤ n) (h2T : 2 * T = n * (n + 1)) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let B := T / (Tab.S * Tab.N)
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    0 < B ∧
    Tab.S * Tab.N * B ≤ T ∧
    T < Tab.S * Tab.N * (B + 1) ∧
    (∀ m, m ≤ Tab.K → 20 * m * Tab.tw_p ≤ B * Tab.tw_q) ∧
    n * n ≤ 4 * Tab.S * Tab.N * B ∧
    T ≤ 2 * Tab.S * Tab.N * B := by
  intro hq B tw_sub
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨hK1, hkN1, htwp, htwle, _, _, _⟩ := htab
  have hS_pos : 0 < Tab.S := two_pow_pos Tab.kS
  have hN_pos : 0 < Tab.N := two_pow_pos Tab.kN
  have hSN_pos : 0 < Tab.S * Tab.N := Nat.mul_pos hS_pos hN_pos
  have hT_ge : Tab.S * Tab.N * (20 * Tab.K * Tab.tw_p + 1) ≤ T := by
    unfold N0_tab at hn
    have h1 : 2 * (Tab.S * Tab.N * (20 * Tab.K * Tab.tw_p + 1)) ≤ n := by grind
    have h2 : n * 1 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have hB_ge : 20 * Tab.K * Tab.tw_p + 1 ≤ B := by
    dsimp [B]
    have := Nat.div_le_div_right (c := Tab.S * Tab.N) hT_ge
    rwa [Nat.mul_div_cancel_left _ hSN_pos] at this
  have hB_pos : 0 < B := by omega
  have hB_lo : Tab.S * Tab.N * B ≤ T := by
    dsimp [B]; have := Nat.div_add_mod T (Tab.S * Tab.N); omega
  have hB_hi : T < Tab.S * Tab.N * (B + 1) := by
    dsimp [B]; have := Nat.div_add_mod T (Tab.S * Tab.N); have := Nat.mod_lt T hSN_pos
    have : Tab.S * Tab.N * (T / (Tab.S * Tab.N) + 1) = Tab.S * Tab.N * (T / (Tab.S * Tab.N)) + Tab.S * Tab.N := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsmall : ∀ m, m ≤ Tab.K → 20 * m * Tab.tw_p ≤ B * Tab.tw_q := by
    intro m hm
    have h1 : 20 * m * Tab.tw_p ≤ 20 * Tab.K * Tab.tw_p := by
      have := Nat.mul_le_mul_right Tab.tw_p (Nat.mul_le_mul_left 20 hm); grind
    have h2 : B * 1 ≤ B * Tab.tw_q := Nat.mul_le_mul_left B (by omega)
    omega
  have hT_le : T ≤ 2 * Tab.S * Tab.N * B := by
    have : B + 1 ≤ 2 * B := by omega
    have h1 : Tab.S * Tab.N * (B + 1) ≤ Tab.S * Tab.N * (2 * B) := Nat.mul_le_mul_left _ this
    grind
  have hnn : n * n ≤ 4 * Tab.S * Tab.N * B := by
    have : n * n ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    grind
  exact ⟨hB_pos, hB_lo, hB_hi, hsmall, hnn, hT_le⟩

/-- Check pre-computed B-free error weights `errW` (length `K`, scale `SC`) for stride level `lvl`:
    `2 * (2^lvl * S * m)^2 * tw_sub^2 + errRow(m, Nhalf) / SC + 2 * m * N * S * tw_sub^3 ≤ errW[m-1] / SC`. -/
def checkErrWeightsRowGo (Tab : TrigTable) (step : Nat) (i : Nat) : List Int → Bool
  | [] => i == Tab.K
  | w :: ws =>
    let m := i + 1
    let tp : Int := (Tab.tw_p : Int)
    let tq : Int := (Tab.tw_q : Int)
    let sc : Int := (SC : Int)
    let c1 : Int := 2 * ((step * Tab.S * m : Nat) : Int) * ((step * Tab.S * m : Nat) : Int) * sc * tp * tp * tq
    let c2 : Int := (Tab.errRow m Tab.Nhalf : Int) * tq * tq * tq
    let c3 : Int := 2 * ((m * Tab.N * Tab.S : Nat) : Int) * sc * tp * tp * tp
    (0 ≤ w) && (c1 + c2 + c3 ≤ w * (tq * tq * tq)) &&
    checkErrWeightsRowGo Tab step (i + 1) ws

def checkErrWeightsRow (Tab : TrigTable) (lvl : Nat) (errW : List Int) : Bool :=
  (lvl ≤ Tab.kN - 1) && (errW.length == Tab.K) && checkErrWeightsRowGo Tab (2 ^ lvl) 0 errW

theorem checkErrWeightsRowGo_sound (Tab : TrigTable) (step : Nat) (hq : 0 < Tab.tw_q) :
    ∀ (i : Nat) (ws : List Int),
      checkErrWeightsRowGo Tab step i ws = true →
      let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
      ∀ k, k < ws.length →
        let m := i + k + 1
        Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
        (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
         Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub))) ≤q
        qOfScaled (ws.getD k 0) SC SC_pos
  | i, [], h => fun _ hk => by simp at hk
  | i, w :: ws, h => by
    simp only [checkErrWeightsRowGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw0, hle⟩, hrest⟩ := h
    intro tw_sub k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, getD_cons_zero]
      simp only [tw_sub, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have hsc : (0 : Int) < (SC : Int) := by decide
      have htq : (0 : Int) < (Tab.tw_q : Int) := by omega
      have hfac : (0 : Int) ≤ (SC : Int) * (Tab.tw_q : Int) * (Tab.tw_q : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hm := Int.mul_le_mul_of_nonneg_right hle hfac
      push_cast at hm ⊢; grind
    | succ k' =>
      have ih := checkErrWeightsRowGo_sound Tab step hq (i + 1) ws hrest k' (by simp at hk; omega)
      simpa only [show i + 1 + k' + 1 = i + (k' + 1) + 1 by omega, getD_cons_succ] using ih

/-- Check `0 ≤ hyp[i]`, `kc[i]^2 + ks[i]^2 ≤ hyp[i]^2`, and `∑ hyp[i] * errW[i] ≤ qErrSF * SC`. -/
def checkHypQErrGo : List Int → List Int → List Int → List Int → Int → Option Int
  | [], [], [], [], acc => some acc
  | c :: cs, s :: ss', h :: hs, w :: ws, acc =>
    if 0 ≤ h && c * c + s * s ≤ h * h then
      checkHypQErrGo cs ss' hs ws (acc + h * w)
    else none
  | _, _, _, _, _ => none

def checkHypAndQErr (K : Nat) (kc ks hyp errW : List Int) (qErrSF : Int) : Bool :=
  if kc.isEmpty && ks.isEmpty && hyp.isEmpty then 0 ≤ qErrSF
  else
    (kc.length == K) && (ks.length == K) && (hyp.length == K) && (errW.length == K) &&
    match checkHypQErrGo kc ks hyp errW 0 with
    | none => false
    | some acc => acc ≤ qErrSF * (SC : Int)

theorem checkHypQErrGo_sound :
    ∀ (kc ks hyp errW : List Int) (acc tot : Int),
      checkHypQErrGo kc ks hyp errW acc = some tot →
      kc.length = ks.length ∧ kc.length = hyp.length ∧ kc.length = errW.length ∧
      tot = acc + sumInt (fun i => hyp.getD i 0 * errW.getD i 0) kc.length ∧
      ∀ i, i < kc.length →
        0 ≤ hyp.getD i 0 ∧
        kc.getD i 0 * kc.getD i 0 + ks.getD i 0 * ks.getD i 0 ≤ hyp.getD i 0 * hyp.getD i 0
  | [], [], [], [], acc, tot, h => by
    simp only [checkHypQErrGo, Option.some.injEq] at h
    exact ⟨rfl, rfl, rfl, by simp [sumInt]; omega, fun _ hi => by simp at hi⟩
  | c :: cs, s :: ss', h :: hs, w :: ws, acc, tot, hok => by
    simp only [checkHypQErrGo] at hok
    split at hok
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have ih := checkHypQErrGo_sound cs ss' hs ws (acc + h * w) tot hok
      obtain ⟨h1, h2, h3, hsum, hall⟩ := ih
      refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_, ?_⟩
      · simp only [List.length_cons]; rw [sumInt_shift]; simp only [getD_cons_zero, getD_cons_succ]; omega
      · intro i hi
        cases i with
        | zero => exact hc
        | succ i' => exact hall i' (by simp at hi; omega)
    · simp at hok
  | [], _ :: _, _, _, _, _, h => by simp [checkHypQErrGo] at h
  | _ :: _, [], _, _, _, _, h => by simp [checkHypQErrGo] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [checkHypQErrGo] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [checkHypQErrGo] at h

/-- **qErr split theorem:** decomposes `qErr_exact` from `bin_c2_envelope` into `qErrSF / SF + O(t_half)`. -/
theorem qErr_exact_le_qErrSF_plus_thalf
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (lvl : Nat) (errW kc ks hyp : List Int) (qErrSF : Int)
    (herrW : checkErrWeightsRow Tab lvl errW = true)
    (hhq : checkHypAndQErr Tab.K kc ks hyp errW qErrSF = true) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let step : Nat := 2 ^ lvl
    (lvl ≤ Tab.kN - 1) ∧
    ((kc = [] ∧ ks = []) ∨ (kc.length = Tab.K ∧ ks.length = Tab.K)) ∧
    (∀ i, i < Tab.K → 0 ≤ hyp.getD i 0 ∧
      kc.getD i 0 * kc.getD i 0 + ks.getD i 0 * ks.getD i 0 ≤ hyp.getD i 0 * hyp.getD i 0) ∧
    ∃ C_th : Q, Q.zero ≤q C_th ∧
    ∀ (t_half : Q), Q.zero ≤q t_half →
      Q.sumRange (fun i =>
        let m := i + 1
        let hm := qOfScaled (hyp.getD i 0) SF SF_pos
        (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
         (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
          Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
          Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
         Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K ≤q
        qOfScaled qErrSF SF SF_pos + C_th * t_half := by
  intro hq tw_sub step
  unfold checkErrWeightsRow at herrW
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at herrW
  obtain ⟨⟨hlvl, hew_len⟩, hew_go⟩ := herrW
  have hew_bd := checkErrWeightsRowGo_sound Tab step hq 0 errW hew_go
  let C_th : Q := Q.sumRange (fun i => Q.ofNat (6 * (i + 1) * Tab.S * Tab.N) * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
  have hCth_nn : (∀ i, i < Tab.K → 0 ≤ hyp.getD i 0) → Q.zero ≤q C_th := fun hnn => by
    have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
    refine Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
    have := hnn i hi
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
      (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  unfold checkHypAndQErr at hhq
  split at hhq
  · rename_i hemp
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
    obtain ⟨⟨hkc, hks⟩, hhyp_nil⟩ := hemp
    simp only [decide_eq_true_eq] at hhq
    subst hkc hks hhyp_nil
    refine ⟨hlvl, Or.inl ⟨rfl, rfl⟩, fun i _ => by simp only [List.getD_nil]; exact ⟨by decide, by decide⟩,
      Q.zero, Q.le_refl Q.zero, fun t_half _ => ?_⟩
    have h0 : Q.sumRange (fun i =>
        let m := i + 1
        let hm := qOfScaled (([] : List Int).getD i 0) SF SF_pos
        (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
         (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
          Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
          Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
         Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K ≈ Q.zero := by
      refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) Tab.K fun i _ => ?_)
        (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _))
      have h0i : qOfScaled (([] : List Int).getD i 0) SF SF_pos ≈ Q.zero := by
        simp only [List.getD_nil, qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
      exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) h0i) (Q.mul_zero _)
    have hR : qOfScaled qErrSF SF SF_pos + Q.zero * t_half ≈ qOfScaled qErrSF SF SF_pos :=
      Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.zero_mul _)) (Q.add_zero _)
    exact Q.le_of_eq_of_le h0 (Q.le_of_le_of_eq (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) hR.symm)
  · simp only [Bool.and_eq_true, beq_iff_eq] at hhq
    obtain ⟨⟨⟨⟨hkc, hks⟩, hhy⟩, _⟩, hmatch⟩ := hhq
    cases hgo : checkHypQErrGo kc ks hyp errW 0 with
    | none => rw [hgo] at hmatch; simp at hmatch
    | some acc =>
      rw [hgo] at hmatch; simp only [decide_eq_true_eq] at hmatch
      have ⟨_, _, _, hacc_eq, hall⟩ := checkHypQErrGo_sound kc ks hyp errW 0 acc hgo
      rw [hkc] at hacc_eq hall
      refine ⟨hlvl, Or.inr ⟨hkc, hks⟩, hall, C_th, hCth_nn (fun i hi => (hall i hi).1), fun t_half _ => ?_⟩
      have hsplit : Q.sumRange (fun i =>
          let m := i + 1
          let hm := qOfScaled (hyp.getD i 0) SF SF_pos
          (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
           (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
            Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
            Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
           Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K ≈
          Q.sumRange (fun i =>
            let m := i + 1
            (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
             (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
              Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)))) *
            qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K +
          C_th * t_half := by
        have hct : C_th * t_half ≈ Q.sumRange (fun i =>
            Q.ofNat (6 * (i + 1) * Tab.S * Tab.N) * qOfScaled (hyp.getD i 0) SF SF_pos * t_half) Tab.K := by
          have h1 := Q.sumRange_mul_left t_half (fun i => Q.ofNat (6 * (i + 1) * Tab.S * Tab.N) * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
          exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans h1.symm (Q.sumRange_eq _ _ Tab.K fun i _ => Q.mul_comm _ _))
        refine Q.eq_trans (Q.sumRange_eq _ _ Tab.K fun i _ => ?_)
          (Q.eq_trans (Q.sumRange_add _ _ Tab.K) (Q.add_eq_add (Q.eq_refl _) hct.symm))
        simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
      have hmain : Q.sumRange (fun i =>
            let m := i + 1
            (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
             (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
              Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)))) *
            qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K ≤q qOfScaled qErrSF SF SF_pos := by
        have h1 : Q.sumRange (fun i =>
              let m := i + 1
              (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
               (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
                Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)))) *
              qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K ≤q
            Q.sumRange (fun i => qOfScaled (hyp.getD i 0 * errW.getD i 0) (SF * SC) SF_SC_pos) Tab.K := by
          apply Q.sumRange_add_le; intro i hi
          have hw := hew_bd i (by omega)
          simp only [Nat.zero_add] at hw
          have hnn : Q.zero ≤q qOfScaled (hyp.getD i 0) SF SF_pos := by
            have := (hall i hi).1; simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
          have hmul := Q.mul_le_mul_of_nonneg_right hnn hw
          have heq : qOfScaled (errW.getD i 0) SC SC_pos * qOfScaled (hyp.getD i 0) SF SF_pos ≈
              qOfScaled (hyp.getD i 0 * errW.getD i 0) (SF * SC) SF_SC_pos := by
            simp only [qOfScaled, Q.mul_def, Q.mul, Q.eq]; push_cast; grind
          exact Q.le_of_le_of_eq hmul heq
        have h2 := (sumInt_eq_sumRange (fun i => hyp.getD i 0 * errW.getD i 0) (SF * SC) SF_SC_pos Tab.K).symm
        have h3 : qOfScaled acc (SF * SC) SF_SC_pos ≤q qOfScaled qErrSF SF SF_pos := by
          simp only [qOfScaled, Q.le]
          have hsf : (0 : Int) ≤ (SF : Int) := by decide
          have hm := Int.mul_le_mul_of_nonneg_right hmatch hsf
          push_cast; grind
        exact Q.le_trans (Q.le_of_le_of_eq h1 h2) (by rw [Int.zero_add] at hacc_eq; rw [← hacc_eq]; exact h3)
      exact Q.le_of_eq_of_le hsplit (Q.add_le_add hmain (Q.le_refl _))

/-- **Master 1-Class (`ALL`) Kantorovich Sum Bound (ZERO `AnalyticBridge`):**
    Bounds `n * ∑_{i < n} F_exact(P(i))` directly by `n² * (phiSum/(2 N_leaf SF) + twoArea/(2 SX SF) + qErrSF/SF) + C * n`! -/
theorem kantorovich_sum_all
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (lvl : Nat) (errW kc ks hyp : List Int) (qErrSF : Int)
    (pts : List (Int × Int)) (twoAreaInt : Int) (phiPairs : List (Int × Int)) (phiSum : Int)
    (herrW : checkErrWeightsRow Tab lvl errW = true)
    (hhq : checkHypAndQErr Tab.K kc ks hyp errW qErrSF = true)
    (hpts : checkHullPts pts = some twoAreaInt)
    (hbins : checkBinsAll (strideList (2 ^ lvl) Tab.rows) kc ks (buildHullTree pts) phiPairs = some phiSum) :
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
    have hD1 : 0 < 2 * N_leaf * SF := Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SF_pos
    have hD2 : 0 < 2 * SX * SF := by decide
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
          qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          qOfScaled twoAreaInt (2 * SX * SF) hD2 +
          qOfScaled qErrSF SF SF_pos) +
        Q.ofNat (C_lin * n) := by
  intro hq tw_sub N_leaf hN_pos hD1 hD2
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨hK1, hkN1, _, _, hrows_len, _, _⟩ := htab
  have ⟨hlvl, hlen, hhyp, C_th, hCth_nn, hqErr_bd⟩ :=
    qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kc ks hyp qErrSF herrW hhq
  let step : Nat := 2 ^ lvl
  let Nhalf_leaf : Nat := Tab.Nhalf / step
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hstep_dvd_Nh : Nhalf_leaf * step = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_comm]
  have h2Nh : 2 * Nhalf_leaf = N_leaf := by
    dsimp [N_leaf, Nhalf_leaf]; unfold TrigTable.N TrigTable.Nhalf
    have hpow1 : 2 ^ Tab.kN = 2 ^ lvl * (2 * 2 ^ (Tab.kN - 1 - lvl)) := by
      have : 2 * 2 ^ (Tab.kN - 1 - lvl) = 2 ^ (Tab.kN - lvl) := by
        have e : Tab.kN - lvl = (Tab.kN - 1 - lvl) + 1 := by omega
        rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow1, hpow2, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
  have hstr := strideList_len_and_getD step Nhalf_leaf hstep_pos Tab.rows (by rw [hrows_len, hstep_dvd_Nh])
  -- Extract checkBinsAll soundness
  cases hs : strideList step Tab.rows with
  | nil => rw [hs] at hstr; simp at hstr
  | cons r0 rrest =>
    rw [hs] at hbins hstr
    simp only [checkBinsAll] at hbins
    have ⟨hrlen, hphiSum_eq, hbins_all⟩ := checkBinsAllGo_sound kc ks (buildHullTree pts) r0 rrest phiPairs 0 phiSum hbins
    have hplen : phiPairs.length = Nhalf_leaf := by simp only [List.length_cons] at hstr; omega
    let φ : Nat → Q := phiFromPairs phiPairs Nhalf_leaf
    have hφ_sum : Q.sumRange φ N_leaf ≈ qOfScaled phiSum SF SF_pos := by
      rw [Int.zero_add] at hphiSum_eq
      rw [← h2Nh, hphiSum_eq, hplen]
      exact sumRange_phiFromPairs phiPairs Nhalf_leaf
    have hφ_nn : ∀ r, r < N_leaf → Q.zero ≤q φ r := by
      intro r hr; dsimp [φ, phiFromPairs]
      split
      · rename_i hge
        have h1 := (hbins_all (r - Nhalf_leaf) (by omega)).1
        simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      · rename_i hlt
        have h1 := (hbins_all (Nhalf_leaf - 1 - r) (by omega)).2.1
        simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    -- Compute finite uniform linear constant C_lin independent of n and π!
    let C_q : Q :=
      Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
      Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) +
      totalVar φ N_leaf +
      C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)
    obtain ⟨C_lin, hClin⟩ := q_exists_nat_bound C_q
    refine ⟨C_lin, fun n π hp hn => ?_⟩
    intro T B hB zh
    have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
    obtain ⟨_, hB_lo, hB_hi, _, hnn_le, _⟩ := hprops
    have hn_pos : 0 < n := by unfold N0_tab at hn; omega
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    have ht_nn : Q.zero ≤q t_half := by
      simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
    let H_leaf : Nat := step * (Tab.S * B)
    have hH_pos : 0 < H_leaf := Nat.mul_pos hstep_pos (Nat.mul_pos (two_pow_pos Tab.kS) hB)
    have hNH_eq : N_leaf * H_leaf = Tab.S * Tab.N * B := by
      have hstep_dvd_N : N_leaf * step = Tab.N := by
        have h2N : 2 * Tab.Nhalf = Tab.N := by
          unfold TrigTable.Nhalf TrigTable.N
          have e : Tab.kN = (Tab.kN - 1) + 1 := by omega
          conv => rhs; rw [e]; rw [Nat.pow_succ, Nat.mul_comm]
        grind
      dsimp [H_leaf]; have : N_leaf * (step * (Tab.S * B)) = Tab.S * (N_leaf * step) * B := by grind
      rw [this, hstep_dvd_N]
    let H := toQHull pts twoAreaInt hpts
    let qErr_exact : Q := Q.sumRange (fun i =>
      let m := i + 1
      let hm := qOfScaled (hyp.getD i 0) SF SF_pos
      (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
       (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
        Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
       Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
    let F_exact : Nat → Q := fun k => Q.sumRange (fun m0 =>
      qOfScaled (kc.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
      qOfScaled (ks.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
    -- Pointwise bound for every i < n, multiplied by n:
    have hpw : ∀ i, i < n →
        Q.ofNat n * F_exact (rangeSum π 0 i) ≤q
          Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) +
          Q.ofNat n * qErr_exact := by
      intro i hi
      have hPi_le : rangeSum π 0 i ≤ T := rangeSum_mono π 0 i n (by omega)
      have hπ_bd := hp.1 i hi
      let xi : Q := Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)
      have hx0 : Q.zero ≤q xi := by simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have hx1 : xi ≤q Q.one := by
        simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have hpt := pointwise_envelope_from_bins Tab hok T B lvl hB hB_lo hB_hi hlvl kc ks hyp hlen hhyp
        pts twoAreaInt hpts phiPairs hplen (fun j hj => by
          rw [hs]; have hb := hbins_all j (by rw [hplen]; exact hj); exact ⟨hb.2.2.1, hb.2.2.2⟩)
        (rangeSum π 0 i) hPi_le xi hx0 hx1
      have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hpt
      have hnx : Q.ofNat n * xi ≈ Q.ofNat (π i) := by
        simp only [xi, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hR : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + H.eval xi + qErr_exact) ≈
          Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + Q.ofNat n * H.eval xi + Q.ofNat n * qErr_exact := by
        have h1 : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) ≈
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) :=
          Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul hnx (Q.eq_refl _))
        have h2 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + H.eval xi) qErr_exact
        have h3 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) (H.eval xi)
        exact Q.eq_trans h2 (Q.add_eq_add (Q.eq_trans h3 (Q.add_eq_add h1 (Q.eq_refl _))) (Q.eq_refl _))
      exact Q.le_of_le_of_eq hm hR
    -- Sum over i < n:
    have hsum1 := Q.sumRange_add_le _ _ n hpw
    have hL_eq : Q.ofNat n * Q.sumRange (fun i => F_exact (rangeSum π 0 i)) n ≈
        Q.sumRange (fun i => Q.ofNat n * F_exact (rangeSum π 0 i)) n := (Q.sumRange_mul_left _ _ n).symm
    have hR_split : Q.sumRange (fun i =>
          Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) +
          Q.ofNat n * qErr_exact) n ≈
        Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n +
        Q.ofNat n * Q.sumRange (fun i => H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n +
        Q.ofNat (n * n) * qErr_exact := by
      have ha := Q.sumRange_add
        (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
        (fun _ => Q.ofNat n * qErr_exact) n
      have hb := Q.sumRange_add
        (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)))
        (fun i => Q.ofNat n * H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
      have hc := Q.sumRange_mul_left (Q.ofNat n)
        (fun i => H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
      have hd : Q.sumRange (fun _ => Q.ofNat n * qErr_exact) n ≈ Q.ofNat (n * n) * qErr_exact := by
        refine Q.eq_trans (Q.sumRange_const _ n) ?_
        simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
      exact Q.eq_trans ha (Q.add_eq_add (Q.eq_trans hb (Q.add_eq_add (Q.eq_refl _) hc)) hd)
    -- Bound each of the 3 pieces!
    -- Piece 1: TV potential bound
    have htv := tv_potential_bound n H_leaf N_leaf π φ hH_pos hN_pos (fun i hi => (hp.1 i hi).2) (by rw [hNH_eq]; exact hB_lo)
    have hphi_nn_sum : Q.zero ≤q qOfScaled phiSum SF SF_pos := by
      have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) N_leaf := (Q.eq_trans (Q.sumRange_const Q.zero N_leaf) (Q.mul_zero _)).symm
      exact Q.le_of_eq_of_le h0 (Q.le_of_le_of_eq (Q.sumRange_add_le _ _ N_leaf hφ_nn) hφ_sum)
    have hpiece1 : Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n ≤q
        Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
        Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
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
          Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
        have hm1 := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hφ_sum) (Q.mul_le_mul_of_nonneg_right hphi_nn_sum hH_le)
        have hEq : Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) * qOfScaled phiSum SF SF_pos ≈
            Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
            Q.ofNat n * Q.divPos (qOfScaled phiSum SF SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]
          have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
          push_cast; rw [h2N]; grind
        have hEq2 : Q.divPos (qOfScaled phiSum SF SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) ≈
            Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) :=
          Q.mul_eq_mul (Q.abs_of_nonneg hphi_nn_sum).symm (Q.eq_refl _)
        exact Q.le_of_le_of_eq hm1 (Q.eq_trans hEq (Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) hEq2)))
      have h1b : Q.ofNat (T - N_leaf * H_leaf) * φ (N_leaf - 1) ≤q
          Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
        have hd_le : T - N_leaf * H_leaf ≤ Tab.S * Tab.N := by
          have hB_hi' : T < Tab.S * Tab.N * (B + 1) := hB_hi
          have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
          rw [hNH_eq]; omega
        have hle1 : Q.ofNat (T - N_leaf * H_leaf) ≤q Q.ofNat (n * (Tab.S * Tab.N)) := by
          have hmul : 1 * (Tab.S * Tab.N) ≤ n * (Tab.S * Tab.N) := Nat.mul_le_mul_right _ hn_pos
          have hle_nat : T - N_leaf * H_leaf ≤ n * (Tab.S * Tab.N) := by omega
          simp only [Q.ofNat, Q.le]; omega
        have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (T - N_leaf * H_leaf)) (Q.le_abs_self (φ (N_leaf - 1)))
        have h2 := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (φ (N_leaf - 1))) hle1
        have h3 : Q.ofNat (n * (Tab.S * Tab.N)) * Q.abs (φ (N_leaf - 1)) ≈
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
          simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
      have hcomb := Q.add_le_add (Q.add_le_add h1a h1b) (Q.le_refl (Q.ofNat n * totalVar φ N_leaf))
      have hre : (Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
            Q.ofNat n * Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega)) +
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) + Q.ofNat n * totalVar φ N_leaf ≈
          Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      exact Q.le_trans htv (Q.le_of_le_of_eq hcomb hre)
    -- Piece 2: Hull Riemann sum bound (ZERO O(n) error!)
    have hpiece2 : Q.ofNat n * Q.sumRange (fun i => H.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
        Q.ofNat (n * n) * qOfScaled twoAreaInt (2 * SX * SF) hD2 := by
      have hperm := perm_sum_all n π hp (fun g => H.eval (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
      have hsum_h := H.sum_all_le n hn_pos
      have h2a := toQHull_twoArea pts twoAreaInt hpts
      have h1 : Q.ofInt 2 * (Q.ofNat n * Q.sumRange (fun g => H.eval (Q.divPos (Q.ofNat (g + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n) ≤q
          Q.ofInt 2 * (Q.ofNat (n * n) * qOfScaled twoAreaInt (2 * SX * SF) hD2) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hsum_h
        have hL : Q.ofInt 2 * (Q.ofNat n * Q.sumRange (fun g => H.eval (Q.divPos (Q.ofNat (g + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n) ≈
            Q.ofNat n * (Q.ofInt 2 * Q.sumRange (fun g => H.eval (Q.divPos (Q.ofNat (g + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n) := by
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        have hR : Q.ofNat n * (Q.ofNat n * H.twoArea) ≈ Q.ofInt 2 * (Q.ofNat (n * n) * qOfScaled twoAreaInt (2 * SX * SF) hD2) := by
          have h1' := Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) h2a)
          refine Q.eq_trans h1' ?_
          simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hm hR)
      have h2 : Q.ofNat n * Q.sumRange (fun g => H.eval (Q.divPos (Q.ofNat (g + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
          Q.ofNat (n * n) * qOfScaled twoAreaInt (2 * SX * SF) hD2 := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.le] at h1 ⊢; grind
      exact Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hperm) h2
    -- Piece 3: qErr_exact bound (t_half term is O(1) ≤ O(n)!)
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
          simp only [tw_sub, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
          have : (0 : Int) ≤ ((4 * Tab.S * Tab.N : Nat) : Int) * (Tab.tw_p : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega
        have hct_nn : Q.zero ≤q C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn hCth_nn)
        have h1 : Q.ofNat (n * n) * (C_th * t_half) ≤q C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) := by
          have hsw : Q.ofNat (n * n) * (C_th * t_half) ≈ C_th * (Q.ofNat (n * n) * t_half) := by
            simp only [Q.mul_def, Q.mul, Q.eq]; grind
          exact Q.le_of_eq_of_le hsw (Q.mul_le_mul_of_nonneg_left hCth_nn hnt)
        have h2 : C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) ≤q
            Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
          have hn1 : Q.one ≤q Q.ofNat n := by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega
          exact Q.le_of_eq_of_le (Q.one_mul _).symm (Q.mul_le_mul_of_nonneg_right hct_nn hn1)
        exact Q.le_trans h1 h2
      have hdist := Q.left_distrib (Q.ofNat (n * n)) (qOfScaled qErrSF SF SF_pos) (C_th * t_half)
      exact Q.le_trans (Q.le_of_le_of_eq hm hdist) (Q.add_le_add (Q.le_refl _) hth)
    -- Combine pieces 1, 2, 3 + C_lin!
    have hcomb := Q.add_le_add (Q.add_le_add hpiece1 hpiece2) hpiece3
    have hfin : (Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
          Q.ofNat (n * n) * qOfScaled twoAreaInt (2 * SX * SF) hD2 +
          (Q.ofNat (n * n) * qOfScaled qErrSF SF SF_pos +
            Q.ofNat n * (C_th * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
        Q.ofNat (n * n) * (qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          qOfScaled twoAreaInt (2 * SX * SF) hD2 + qOfScaled qErrSF SF SF_pos) + Q.ofNat n * C_q := by
      dsimp only [C_q]; simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_lin * n) := by
      have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hClin
      exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
    exact Q.le_trans (Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hsum1 hR_split))
      (Q.le_trans (Q.le_of_le_of_eq hcomb hfin) (Q.add_le_add (Q.le_refl _) hC_step))

/-- **Master 2-Class (`5:3`) Kantorovich Sum Bound (ZERO `AnalyticBridge`):**
    Bounds `n * ∑_{i < n} (if π i % 2 = 0 then FE else FO)` directly by
    `n² * (phiSum/(2 N_leaf SF) + (twoAreaE + twoAreaO)/(4 SX SF) + (qErrE + qErrO)/(2 SF)) + C * n`! -/
theorem kantorovich_sum_53
    (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (lvl : Nat) (errW kcE ksE hypE kcO ksO hypO : List Int) (qErrE_SF qErrO_SF : Int)
    (ptsE ptsO : List (Int × Int)) (twoAreaE twoAreaO : Int)
    (phiPairs : List (Int × Int)) (phiSum : Int)
    (herrW : checkErrWeightsRow Tab lvl errW = true)
    (hhqE : checkHypAndQErr Tab.K kcE ksE hypE errW qErrE_SF = true)
    (hhqO : checkHypAndQErr Tab.K kcO ksO hypO errW qErrO_SF = true)
    (hptsE : checkHullPts ptsE = some twoAreaE)
    (hptsO : checkHullPts ptsO = some twoAreaO)
    (hbins : checkBins53 (strideList (2 ^ lvl) Tab.rows) kcE ksE kcO ksO
               (buildHullTree ptsE) (buildHullTree ptsO) phiPairs = some phiSum) :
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
    have hD1 : 0 < 2 * N_leaf * SF := Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SF_pos
    have hD2 : 0 < 4 * SX * SF := by decide
    have hD3 : 0 < 2 * SF := by decide
    ∃ C_lin : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab Tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (Tab.S * Tab.N)
      have hB : 0 < B := (N0_tab_props Tab hok n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let FE : Nat → Q := fun k => Q.sumRange (fun m0 =>
        qOfScaled (kcE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
        qOfScaled (ksE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
      let FO : Nat → Q := fun k => Q.sumRange (fun m0 =>
        qOfScaled (kcO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).re +
        qOfScaled (ksO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) k).im) Tab.K
      Q.ofNat n * Q.sumRange (fun i =>
        if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i)) n ≤q
        Q.ofNat (n * n) * (
          qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          qOfScaled (twoAreaE + twoAreaO) (4 * SX * SF) hD2 +
          qOfScaled (qErrE_SF + qErrO_SF) (2 * SF) hD3) +
        Q.ofNat (C_lin * n) := by
  intro hq tw_sub N_leaf hN_pos hD1 hD2 hD3
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨hK1, hkN1, _, _, hrows_len, _, _⟩ := htab
  have ⟨hlvl, hlenE, hhypE, C_thE, hCthE_nn, hqErrE_bd⟩ :=
    qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kcE ksE hypE qErrE_SF herrW hhqE
  have ⟨_, hlenO, hhypO, C_thO, hCthO_nn, hqErrO_bd⟩ :=
    qErr_exact_le_qErrSF_plus_thalf Tab hok lvl errW kcO ksO hypO qErrO_SF herrW hhqO
  let step : Nat := 2 ^ lvl
  let Nhalf_leaf : Nat := Tab.Nhalf / step
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hstep_dvd_Nh : Nhalf_leaf * step = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_comm]
  have h2Nh : 2 * Nhalf_leaf = N_leaf := by
    dsimp [N_leaf, Nhalf_leaf]; unfold TrigTable.N TrigTable.Nhalf
    have hpow1 : 2 ^ Tab.kN = 2 ^ lvl * (2 * 2 ^ (Tab.kN - 1 - lvl)) := by
      have : 2 * 2 ^ (Tab.kN - 1 - lvl) = 2 ^ (Tab.kN - lvl) := by
        have e : Tab.kN - lvl = (Tab.kN - 1 - lvl) + 1 := by omega
        rw [e, Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow1, hpow2, Nat.mul_div_cancel_left _ (two_pow_pos lvl), Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
  have hstr := strideList_len_and_getD step Nhalf_leaf hstep_pos Tab.rows (by rw [hrows_len, hstep_dvd_Nh])
  cases hs : strideList step Tab.rows with
  | nil => rw [hs] at hstr; simp at hstr
  | cons r0 rrest =>
    rw [hs] at hbins hstr
    simp only [checkBins53] at hbins
    have ⟨hrlen, hphiSum_eq, hbins_all⟩ :=
      checkBins53Go_sound kcE ksE kcO ksO (buildHullTree ptsE) (buildHullTree ptsO) r0 rrest phiPairs 0 phiSum hbins
    have hplen : phiPairs.length = Nhalf_leaf := by simp only [List.length_cons] at hstr; omega
    let φ : Nat → Q := phiFromPairs phiPairs Nhalf_leaf
    have hφ_sum : Q.sumRange φ N_leaf ≈ qOfScaled phiSum SF SF_pos := by
      rw [Int.zero_add] at hphiSum_eq
      rw [← h2Nh, hphiSum_eq, hplen]
      exact sumRange_phiFromPairs phiPairs Nhalf_leaf
    have hφ_nn : ∀ r, r < N_leaf → Q.zero ≤q φ r := by
      intro r hr; dsimp [φ, phiFromPairs]
      split
      · rename_i hge
        have h1 := (hbins_all (r - Nhalf_leaf) (by omega)).1
        simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      · rename_i hlt
        have h1 := (hbins_all (Nhalf_leaf - 1 - r) (by omega)).2.1
        simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    let HE := toQHull ptsE twoAreaE hptsE
    let HO := toQHull ptsO twoAreaO hptsO
    let C_q : Q :=
      Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
      Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) +
      totalVar φ N_leaf +
      Q.abs (HE.ys HE.M) + Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M) +
      Q.abs (qOfScaled qErrO_SF SF SF_pos) +
      (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)
    obtain ⟨C_lin, hClin⟩ := q_exists_nat_bound C_q
    refine ⟨C_lin, fun n π hp hn => ?_⟩
    intro T B hB zh FE FO
    have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
    obtain ⟨_, hB_lo, hB_hi, _, hnn_le, _⟩ := hprops
    have hn_pos : 0 < n := by unfold N0_tab at hn; omega
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    have ht_nn : Q.zero ≤q t_half := by
      simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
    let H_leaf : Nat := step * (Tab.S * B)
    have hH_pos : 0 < H_leaf := Nat.mul_pos hstep_pos (Nat.mul_pos (two_pow_pos Tab.kS) hB)
    have hNH_eq : N_leaf * H_leaf = Tab.S * Tab.N * B := by
      have hstep_dvd_N : N_leaf * step = Tab.N := by
        have h2N : 2 * Tab.Nhalf = Tab.N := by
          unfold TrigTable.Nhalf TrigTable.N
          have e : Tab.kN = (Tab.kN - 1) + 1 := by omega
          conv => rhs; rw [e]; rw [Nat.pow_succ, Nat.mul_comm]
        grind
      dsimp [H_leaf]; have : N_leaf * (step * (Tab.S * B)) = Tab.S * (N_leaf * step) * B := by grind
      rw [this, hstep_dvd_N]
    let qErrE_ex : Q := Q.sumRange (fun i =>
      let m := i + 1
      let hm := qOfScaled (hypE.getD i 0) SF SF_pos
      (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
       (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
        Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
       Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
    let qErrO_ex : Q := Q.sumRange (fun i =>
      let m := i + 1
      let hm := qOfScaled (hypO.getD i 0) SF SF_pos
      (Q.ofNat (2 * (step * Tab.S * m) * (step * Tab.S * m)) * (tw_sub * tw_sub) +
       (qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
        Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) +
       Q.ofNat (4 * m * Tab.S * Tab.N) * t_half) * hm) Tab.K
    have hpw : ∀ i, i < n →
        Q.ofNat n * (if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i)) ≤q
          Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * (if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) +
          Q.ofNat n * (if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) +
          Q.ofNat n * (if π i % 2 = 0 then qErrE_ex else qErrO_ex) := by
      intro i hi
      have hPi_le : rangeSum π 0 i ≤ T := rangeSum_mono π 0 i n (by omega)
      have hπ_bd := hp.1 i hi
      let xi : Q := Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)
      have hx0 : Q.zero ≤q xi := by simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have hx1 : xi ≤q Q.one := by
        simp only [xi, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have hnx : Q.ofNat n * xi ≈ Q.ofNat (π i) := by
        simp only [xi, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      split
      · have hpt := pointwise_envelope_from_bins Tab hok T B lvl hB hB_lo hB_hi hlvl kcE ksE hypE hlenE hhypE
          ptsE twoAreaE hptsE phiPairs hplen (fun j hj => by
            rw [hs]; have hb := hbins_all j (by rw [hplen]; exact hj); exact ⟨hb.2.2.1, hb.2.2.2.1⟩)
          (rangeSum π 0 i) hPi_le xi hx0 hx1
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hpt
        have hR : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + HE.eval xi + qErrE_ex) ≈
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + Q.ofNat n * HE.eval xi + Q.ofNat n * Q.zero + Q.ofNat n * qErrE_ex := by
          have h1 : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) ≈ Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) :=
            Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul hnx (Q.eq_refl _))
          have hz : Q.ofNat n * Q.zero ≈ Q.zero := Q.mul_zero _
          have hd1 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + HE.eval xi) qErrE_ex
          have hd2 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) (HE.eval xi)
          refine Q.eq_trans hd1 (Q.add_eq_add (Q.eq_trans (Q.eq_trans hd2 (Q.add_eq_add h1 (Q.eq_refl _))) ?_) (Q.eq_refl _))
          exact Q.eq_trans (Q.add_zero _).symm (Q.add_eq_add (Q.eq_refl _) hz.symm)
        exact Q.le_of_le_of_eq hm hR
      · have hpt := pointwise_envelope_from_bins Tab hok T B lvl hB hB_lo hB_hi hlvl kcO ksO hypO hlenO hhypO
          ptsO twoAreaO hptsO phiPairs hplen (fun j hj => by
            rw [hs]; have hb := hbins_all j (by rw [hplen]; exact hj); exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
          (rangeSum π 0 i) hPi_le xi hx0 hx1
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hpt
        have hR : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + HO.eval xi + qErrO_ex) ≈
            Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + Q.ofNat n * Q.zero + Q.ofNat n * HO.eval xi + Q.ofNat n * qErrO_ex := by
          have h1 : Q.ofNat n * (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) ≈ Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) :=
            Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul hnx (Q.eq_refl _))
          have hz : Q.ofNat n * Q.zero ≈ Q.zero := Q.mul_zero _
          have hd1 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) + HO.eval xi) qErrO_ex
          have hd2 := Q.left_distrib (Q.ofNat n) (xi * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) (HO.eval xi)
          refine Q.eq_trans hd1 (Q.add_eq_add (Q.eq_trans (Q.eq_trans hd2 (Q.add_eq_add h1 (Q.eq_refl _))) ?_) (Q.eq_refl _))
          exact Q.add_eq_add (Q.eq_trans (Q.add_zero _).symm (Q.add_eq_add (Q.eq_refl _) hz.symm)) (Q.eq_refl _)
        exact Q.le_of_le_of_eq hm hR
    -- Sum over i < n and split into 4 pieces
    have hsum1 := Q.sumRange_add_le _ _ n hpw
    have hL_eq : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i)) n ≈
        Q.sumRange (fun i => Q.ofNat n * (if π i % 2 = 0 then FE (rangeSum π 0 i) else FO (rangeSum π 0 i))) n :=
      (Q.sumRange_mul_left _ _ n).symm
    have hR_split : Q.sumRange (fun i =>
          Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * (if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) +
          Q.ofNat n * (if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) +
          Q.ofNat n * (if π i % 2 = 0 then qErrE_ex else qErrO_ex)) n ≈
        Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n +
        Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) n +
        Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n +
        Q.ofNat n * (Q.ofNat (n / 2) * qErrE_ex + Q.ofNat ((n + 1) / 2) * qErrO_ex) := by
      have ha := Q.sumRange_add
        (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * (if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) +
          Q.ofNat n * (if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))))
        (fun i => Q.ofNat n * (if π i % 2 = 0 then qErrE_ex else qErrO_ex)) n
      have hb := Q.sumRange_add
        (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)) +
          Q.ofNat n * (if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero))
        (fun i => Q.ofNat n * (if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))) n
      have hc := Q.sumRange_add
        (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i)))
        (fun i => Q.ofNat n * (if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero)) n
      have hE_m := Q.sumRange_mul_left (Q.ofNat n) (fun i => if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) n
      have hO_m := Q.sumRange_mul_left (Q.ofNat n) (fun i => if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n
      have hQ_m := Q.sumRange_mul_left (Q.ofNat n) (fun i => if π i % 2 = 0 then qErrE_ex else qErrO_ex) n
      have hQ_cnt : Q.sumRange (fun i => if π i % 2 = 0 then qErrE_ex else qErrO_ex) n ≈
          Q.ofNat (n / 2) * qErrE_ex + Q.ofNat ((n + 1) / 2) * qErrO_ex := by
        have hsp : Q.sumRange (fun i => if π i % 2 = 0 then qErrE_ex else qErrO_ex) n ≈
            Q.sumRange (fun i => if π i % 2 = 0 then qErrE_ex else Q.zero) n +
            Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else qErrO_ex) n :=
          Q.eq_trans (Q.sumRange_eq _ _ n fun i _ => by
            split
            · exact (Q.add_zero _).symm
            · exact (Q.zero_add _).symm)
            (Q.sumRange_add _ _ n)
        have hpe := Q.eq_trans (perm_sum_evens n π hp (fun _ => qErrE_ex)) (Q.sumRange_const qErrE_ex (n / 2))
        have hpo := Q.eq_trans (perm_sum_odds n π hp (fun _ => qErrO_ex)) (Q.sumRange_const qErrO_ex ((n + 1) / 2))
        exact Q.eq_trans hsp (Q.add_eq_add hpe hpo)
      exact Q.eq_trans ha (Q.add_eq_add
        (Q.eq_trans hb (Q.add_eq_add (Q.eq_trans hc (Q.add_eq_add (Q.eq_refl _) hE_m)) hO_m))
        (Q.eq_trans hQ_m (Q.mul_eq_mul (Q.eq_refl _) hQ_cnt)))
    -- Piece 1: TV potential bound (same as ALL)
    have htv := tv_potential_bound n H_leaf N_leaf π φ hH_pos hN_pos (fun i hi => (hp.1 i hi).2) (by rw [hNH_eq]; exact hB_lo)
    have hphi_nn_sum : Q.zero ≤q qOfScaled phiSum SF SF_pos := by
      have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) N_leaf := (Q.eq_trans (Q.sumRange_const Q.zero N_leaf) (Q.mul_zero _)).symm
      exact Q.le_of_eq_of_le h0 (Q.le_of_le_of_eq (Q.sumRange_add_le _ _ N_leaf hφ_nn) hφ_sum)
    have hpiece1 : Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H_leaf N_leaf (rangeSum π 0 i))) n ≤q
        Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
        Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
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
          Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
        have hm1 := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hφ_sum) (Q.mul_le_mul_of_nonneg_right hphi_nn_sum hH_le)
        have hEq : Q.divPos (Q.ofNat (n * n + n)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) * qOfScaled phiSum SF SF_pos ≈
            Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
            Q.ofNat n * Q.divPos (qOfScaled phiSum SF SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) := by
          simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]
          have h2N : ((2 * N_leaf : Int).toNat : Int) = (2 * N_leaf : Int) := Int.toNat_of_nonneg (by omega)
          push_cast; rw [h2N]; grind
        have hEq2 : Q.divPos (qOfScaled phiSum SF SF_pos) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) ≈
            Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) :=
          Q.mul_eq_mul (Q.abs_of_nonneg hphi_nn_sum).symm (Q.eq_refl _)
        exact Q.le_of_le_of_eq hm1 (Q.eq_trans hEq (Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) hEq2)))
      have h1b : Q.ofNat (T - N_leaf * H_leaf) * φ (N_leaf - 1) ≤q
          Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
        have hd_le : T - N_leaf * H_leaf ≤ Tab.S * Tab.N := by
          have hB_hi' : T < Tab.S * Tab.N * (B + 1) := hB_hi
          have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
          rw [hNH_eq]; omega
        have hle1 : Q.ofNat (T - N_leaf * H_leaf) ≤q Q.ofNat (n * (Tab.S * Tab.N)) := by
          have hmul : 1 * (Tab.S * Tab.N) ≤ n * (Tab.S * Tab.N) := Nat.mul_le_mul_right _ hn_pos
          have hle_nat : T - N_leaf * H_leaf ≤ n * (Tab.S * Tab.N) := by omega
          simp only [Q.ofNat, Q.le]; omega
        have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (T - N_leaf * H_leaf)) (Q.le_abs_self (φ (N_leaf - 1)))
        have h2 := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (φ (N_leaf - 1))) hle1
        have h3 : Q.ofNat (n * (Tab.S * Tab.N)) * Q.abs (φ (N_leaf - 1)) ≈
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) := by
          simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
      have hcomb := Q.add_le_add (Q.add_le_add h1a h1b) (Q.le_refl (Q.ofNat n * totalVar φ N_leaf))
      have hre : (Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
            Q.ofNat n * Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega)) +
            Q.ofNat n * (Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1))) + Q.ofNat n * totalVar φ N_leaf ≈
          Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf) := by
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      exact Q.le_trans htv (Q.le_of_le_of_eq hcomb hre)
    -- Piece 2E & 2O: Even and odd hull bounds
    have hpiece2E : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then HE.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega)) else Q.zero) n ≤q
        Q.ofNat (n * n) * qOfScaled twoAreaE (4 * SX * SF) hD2 + Q.ofNat n * Q.abs (HE.ys HE.M) := by
      have hperm := perm_sum_evens n π hp (fun g => HE.eval (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
      have hsum_h := HE.sum_evens_le n hn_pos
      have h2a := toQHull_twoArea ptsE twoAreaE hptsE
      have h1 : Q.ofInt 4 * (Q.ofNat n * Q.sumRange (fun j => HE.eval (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)) ≤q
          Q.ofInt 4 * (Q.ofNat (n * n) * qOfScaled twoAreaE (4 * SX * SF) hD2 + Q.ofNat n * Q.abs (HE.ys HE.M)) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hsum_h
        have hL : Q.ofInt 4 * (Q.ofNat n * Q.sumRange (fun j => HE.eval (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)) ≈
            Q.ofNat n * (Q.ofInt 4 * Q.sumRange (fun j => HE.eval (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2)) := by
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        have hR1 : Q.ofNat n * (Q.ofNat n * HE.twoArea + Q.ofInt 2 * Q.abs (HE.ys HE.M)) ≤q
            Q.ofNat n * (Q.ofNat n * qOfScaled twoAreaE (SX * SF) SX_SF_pos + Q.ofInt 4 * Q.abs (HE.ys HE.M)) := by
          apply Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
          apply Q.add_le_add (Q.le_of_eq (Q.mul_eq_mul (Q.eq_refl _) h2a))
          exact Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) (by simp only [Q.ofInt, Q.le]; decide)
        have hR2 : Q.ofNat n * (Q.ofNat n * qOfScaled twoAreaE (SX * SF) SX_SF_pos + Q.ofInt 4 * Q.abs (HE.ys HE.M)) ≈
            Q.ofInt 4 * (Q.ofNat (n * n) * qOfScaled twoAreaE (4 * SX * SF) hD2 + Q.ofNat n * Q.abs (HE.ys HE.M)) := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq (Q.le_trans hm hR1) hR2)
      have h2 : Q.ofNat n * Q.sumRange (fun j => HE.eval (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≤q
          Q.ofNat (n * n) * qOfScaled twoAreaE (4 * SX * SF) hD2 + Q.ofNat n * Q.abs (HE.ys HE.M) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.le] at h1 ⊢; grind
      exact Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hperm) h2
    have hpiece2O : Q.ofNat n * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else HO.eval (Q.divPos (Q.ofNat (π i)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
        Q.ofNat (n * n) * qOfScaled twoAreaO (4 * SX * SF) hD2 + Q.ofNat n * (Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M)) := by
      have hperm := perm_sum_odds n π hp (fun g => HO.eval (Q.divPos (Q.ofNat g) (Q.ofNat n) (by simp only [Q.ofNat]; omega)))
      have hsum_h := HO.sum_odds_le n hn_pos
      have h2a := toQHull_twoArea ptsO twoAreaO hptsO
      have h1 : Q.ofInt 4 * (Q.ofNat n * Q.sumRange (fun j => HO.eval (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)) ≤q
          Q.ofInt 4 * (Q.ofNat (n * n) * qOfScaled twoAreaO (4 * SX * SF) hD2 + Q.ofNat n * (Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M))) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hsum_h
        have hL : Q.ofInt 4 * (Q.ofNat n * Q.sumRange (fun j => HO.eval (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)) ≈
            Q.ofNat n * (Q.ofInt 4 * Q.sumRange (fun j => HO.eval (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2)) := by
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        have hR : Q.ofNat n * (Q.ofNat n * HO.twoArea + Q.ofInt 4 * Q.abs (HO.ys 0) + Q.ofInt 4 * Q.abs (HO.ys HO.M)) ≈
            Q.ofInt 4 * (Q.ofNat (n * n) * qOfScaled twoAreaO (4 * SX * SF) hD2 + Q.ofNat n * (Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M))) := by
          refine Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.add_eq_add (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) h2a) (Q.eq_refl _)) (Q.eq_refl _))) ?_
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hm hR)
      have h2 : Q.ofNat n * Q.sumRange (fun j => HO.eval (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≤q
          Q.ofNat (n * n) * qOfScaled twoAreaO (4 * SX * SF) hD2 + Q.ofNat n * (Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M)) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.le] at h1 ⊢; grind
      exact Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hperm) h2
    -- Piece 3: qErrE_ex and qErrO_ex!
    have hqE_nn : Q.zero ≤q qOfScaled qErrE_SF SF SF_pos := by
      have h0 : Q.zero ≤q qErrE_ex := by
        have hz : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
        refine Q.le_of_eq_of_le hz (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
        have hnn := (hhypE i hi).1
        have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
        have htw2 : Q.zero ≤q tw_sub * tw_sub := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)
        have htw3 : Q.zero ≤q tw_sub * (tw_sub * tw_sub) := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 htw_nn)
        have hA : Q.zero ≤q Q.ofNat (2 * (step * Tab.S * (i + 1)) * (step * Tab.S * (i + 1))) * (tw_sub * tw_sub) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB1 : Q.zero ≤q qOfScaled (Tab.errRow (i + 1) Tab.Nhalf : Int) SC SC_pos := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
        have hB2 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB3 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.S * Tab.N) * t_half :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hC : Q.zero ≤q Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hsum_nn : Q.zero ≤q
            Q.ofNat (2 * (step * Tab.S * (i + 1)) * (step * Tab.S * (i + 1))) * (tw_sub * tw_sub) +
            (qOfScaled (Tab.errRow (i + 1) Tab.Nhalf : Int) SC SC_pos +
             Q.ofNat (2 * (i + 1) * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
             Q.ofNat (2 * (i + 1) * Tab.S * Tab.N) * t_half) +
            Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half :=
          Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
            (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hA
              (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
                (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hB1 hB2)) hB3)))) hC)
        exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) hsum_nn)
      have h0' := hqErrE_bd Q.zero (Q.le_refl Q.zero)
      have h0'' : Q.zero ≤q qOfScaled qErrE_SF SF SF_pos + C_thE * Q.zero := by
        have hz : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
        refine Q.le_trans (Q.le_of_eq_of_le hz (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)) h0'
        have hnn := (hhypE i hi).1
        have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
        have htw2 : Q.zero ≤q tw_sub * tw_sub := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)
        have htw3 : Q.zero ≤q tw_sub * (tw_sub * tw_sub) := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 htw_nn)
        have hA : Q.zero ≤q Q.ofNat (2 * (step * Tab.S * (i + 1)) * (step * Tab.S * (i + 1))) * (tw_sub * tw_sub) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB1 : Q.zero ≤q qOfScaled (Tab.errRow (i + 1) Tab.Nhalf : Int) SC SC_pos := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
        have hB2 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB3 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.S * Tab.N) * Q.zero := Q.le_of_eq (Q.mul_zero _).symm
        have hC : Q.zero ≤q Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * Q.zero := Q.le_of_eq (Q.mul_zero _).symm
        have hsum_nn := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
            (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hA
              (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
                (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hB1 hB2)) hB3)))) hC)
        exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) hsum_nn)
      exact Q.le_of_le_of_eq h0'' (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero _)) (Q.add_zero _))
    have hqO_nn : Q.zero ≤q qOfScaled qErrO_SF SF SF_pos := by
      have h0' := hqErrO_bd Q.zero (Q.le_refl Q.zero)
      have h0'' : Q.zero ≤q qOfScaled qErrO_SF SF SF_pos + C_thO * Q.zero := by
        have hz : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
        refine Q.le_trans (Q.le_of_eq_of_le hz (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)) h0'
        have hnn := (hhypO i hi).1
        have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
        have htw2 : Q.zero ≤q tw_sub * tw_sub := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)
        have htw3 : Q.zero ≤q tw_sub * (tw_sub * tw_sub) := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 htw_nn)
        have hA : Q.zero ≤q Q.ofNat (2 * (step * Tab.S * (i + 1)) * (step * Tab.S * (i + 1))) * (tw_sub * tw_sub) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB1 : Q.zero ≤q qOfScaled (Tab.errRow (i + 1) Tab.Nhalf : Int) SC SC_pos := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
        have hB2 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
        have hB3 : Q.zero ≤q Q.ofNat (2 * (i + 1) * Tab.S * Tab.N) * Q.zero := Q.le_of_eq (Q.mul_zero _).symm
        have hC : Q.zero ≤q Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * Q.zero := Q.le_of_eq (Q.mul_zero _).symm
        have hsum_nn := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
            (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hA
              (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
                (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hB1 hB2)) hB3)))) hC)
        exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) hsum_nn)
      exact Q.le_of_le_of_eq h0'' (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero _)) (Q.add_zero _))
    have hpiece3 : Q.ofNat n * (Q.ofNat (n / 2) * qErrE_ex + Q.ofNat ((n + 1) / 2) * qErrO_ex) ≤q
        Q.ofNat (n * n) * qOfScaled (qErrE_SF + qErrO_SF) (2 * SF) hD3 +
        Q.ofNat n * (Q.abs (qOfScaled qErrO_SF SF SF_pos) + (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
      have hnt : Q.ofNat (n * n) * t_half ≤q Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
        have h1 : Q.ofNat (n * n) ≤q Q.ofNat (4 * Tab.S * Tab.N * B) := by simp only [Q.ofNat, Q.le]; grind
        have h2 := Q.mul_le_mul_of_nonneg_right ht_nn h1
        have h3 : Q.ofNat (4 * Tab.S * Tab.N * B) * t_half ≈ Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
          simp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
          have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
          push_cast; rw [hBn]; grind
        exact Q.le_of_le_of_eq h2 h3
      have hqE := hqErrE_bd t_half ht_nn
      have hqO := hqErrO_bd t_half ht_nn
      have h1 : Q.ofNat n * (Q.ofNat (n / 2) * qErrE_ex + Q.ofNat ((n + 1) / 2) * qErrO_ex) ≤q
          Q.ofNat (n * (n / 2)) * qOfScaled qErrE_SF SF SF_pos + Q.ofNat (n * ((n + 1) / 2)) * qOfScaled qErrO_SF SF SF_pos +
          (C_thE + C_thO) * (Q.ofNat (n * n) * t_half) := by
        have hE1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n / 2)) hqE
        have hO1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat ((n + 1) / 2)) hqO
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) (Q.add_le_add hE1 hO1)
        have hne_le : Q.ofNat (n * (n / 2)) ≤q Q.ofNat (n * n) := by
          have : n * (n / 2) ≤ n * n := Nat.mul_le_mul_left n (by omega)
          simp only [Q.ofNat, Q.le]; grind
        have hno_le : Q.ofNat (n * ((n + 1) / 2)) ≤q Q.ofNat (n * n) := by
          have : n * ((n + 1) / 2) ≤ n * n := Nat.mul_le_mul_left n (by omega)
          simp only [Q.ofNat, Q.le]; grind
        have hthE := Q.mul_le_mul_of_nonneg_right (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn hCthE_nn)) hne_le
        have hthO := Q.mul_le_mul_of_nonneg_right (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn hCthO_nn)) hno_le
        have hR1 : Q.ofNat n * (Q.ofNat (n / 2) * (qOfScaled qErrE_SF SF SF_pos + C_thE * t_half) +
            Q.ofNat ((n + 1) / 2) * (qOfScaled qErrO_SF SF SF_pos + C_thO * t_half)) ≈
            (Q.ofNat (n * (n / 2)) * qOfScaled qErrE_SF SF SF_pos + Q.ofNat (n * ((n + 1) / 2)) * qOfScaled qErrO_SF SF SF_pos) +
            (Q.ofNat (n * (n / 2)) * (C_thE * t_half) + Q.ofNat (n * ((n + 1) / 2)) * (C_thO * t_half)) := by
          simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        have hR2 : Q.ofNat (n * n) * (C_thE * t_half) + Q.ofNat (n * n) * (C_thO * t_half) ≈
            (C_thE + C_thO) * (Q.ofNat (n * n) * t_half) := by
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact Q.le_trans (Q.le_of_le_of_eq hm hR1) (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eq (Q.add_le_add hthE hthO) hR2))
      have h2a : Q.ofNat (n * (n / 2)) * qOfScaled qErrE_SF SF SF_pos ≤q Q.ofNat (n * n) * qOfScaled qErrE_SF (2 * SF) hD3 := by
        have hle : Q.ofNat (2 * (n * (n / 2))) ≤q Q.ofNat (n * n) := by
          have : 2 * (n / 2) ≤ n := by omega
          have := Nat.mul_le_mul_left n this
          simp only [Q.ofNat, Q.le]; grind
        have hmul := Q.mul_le_mul_of_nonneg_right hqE_nn hle
        have h1' : Q.ofNat (n * (n / 2)) * qOfScaled qErrE_SF SF SF_pos ≈ Q.ofNat (2 * (n * (n / 2))) * qOfScaled qErrE_SF (2 * SF) hD3 := by
          simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
        have h2' : Q.ofNat (2 * (n * (n / 2))) * qOfScaled qErrE_SF (2 * SF) hD3 ≤q Q.ofNat (n * n) * qOfScaled qErrE_SF (2 * SF) hD3 := by
          have hqE2 : Q.zero ≤q qOfScaled qErrE_SF (2 * SF) hD3 := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le] at hqE_nn ⊢; omega
          exact Q.mul_le_mul_of_nonneg_right hqE2 hle
        exact Q.le_of_eq_of_le h1' h2'
      have h2b : Q.ofNat (n * ((n + 1) / 2)) * qOfScaled qErrO_SF SF SF_pos ≤q
          Q.ofNat (n * n) * qOfScaled qErrO_SF (2 * SF) hD3 + Q.ofNat n * Q.abs (qOfScaled qErrO_SF SF SF_pos) := by
        have hle : Q.ofNat (2 * (n * ((n + 1) / 2))) ≤q Q.ofNat (n * n + 2 * n) := by
          have : 2 * ((n + 1) / 2) ≤ n + 2 := by omega
          have := Nat.mul_le_mul_left n this
          simp only [Q.ofNat, Q.le]; grind
        have hqO2 : Q.zero ≤q qOfScaled qErrO_SF (2 * SF) hD3 := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le] at hqO_nn ⊢; omega
        have h1' : Q.ofNat (n * ((n + 1) / 2)) * qOfScaled qErrO_SF SF SF_pos ≈ Q.ofNat (2 * (n * ((n + 1) / 2))) * qOfScaled qErrO_SF (2 * SF) hD3 := by
          simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
        have h2' := Q.mul_le_mul_of_nonneg_right hqO2 hle
        have h3' : Q.ofNat (n * n + 2 * n) * qOfScaled qErrO_SF (2 * SF) hD3 ≈
            Q.ofNat (n * n) * qOfScaled qErrO_SF (2 * SF) hD3 + Q.ofNat n * qOfScaled qErrO_SF SF SF_pos := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.le_trans (Q.le_of_eq_of_le h1' (Q.le_of_le_of_eq h2' h3'))
          (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) (Q.le_abs_self _)))
      have h2c : (C_thE + C_thO) * (Q.ofNat (n * n) * t_half) ≤q
          Q.ofNat n * ((C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        have hC_nn : Q.zero ≤q C_thE + C_thO := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hCthE_nn hCthO_nn)
        have htw_nn : Q.zero ≤q Q.ofNat (4 * Tab.S * Tab.N) * tw_sub := by
          simp only [tw_sub, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
          have : (0 : Int) ≤ ((4 * Tab.S * Tab.N : Nat) : Int) * (Tab.tw_p : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega
        have hct_nn : Q.zero ≤q (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub) :=
          Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn hC_nn)
        have hn1 : Q.one ≤q Q.ofNat n := by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hC_nn hnt)
          (Q.le_of_eq_of_le (Q.one_mul _).symm (Q.mul_le_mul_of_nonneg_right hct_nn hn1))
      have hsum_q : (Q.ofNat (n * n) * qOfScaled qErrE_SF (2 * SF) hD3 +
            (Q.ofNat (n * n) * qOfScaled qErrO_SF (2 * SF) hD3 + Q.ofNat n * Q.abs (qOfScaled qErrO_SF SF SF_pos))) +
            Q.ofNat n * ((C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) ≈
          Q.ofNat (n * n) * qOfScaled (qErrE_SF + qErrO_SF) (2 * SF) hD3 +
          Q.ofNat n * (Q.abs (qOfScaled qErrO_SF SF SF_pos) + (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub)) := by
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      exact Q.le_trans h1 (Q.le_of_le_of_eq (Q.add_le_add (Q.add_le_add h2a h2b) h2c) hsum_q)
    -- Combine all 4 pieces + C_lin!
    have hcomb := Q.add_le_add (Q.add_le_add (Q.add_le_add hpiece1 hpiece2E) hpiece2O) hpiece3
    have hfin : (Q.ofNat (n * n) * qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          Q.ofNat n * (Q.divPos (Q.abs (qOfScaled phiSum SF SF_pos)) (Q.ofNat (2 * N_leaf)) (by simp only [Q.ofNat]; omega) +
            Q.ofNat (Tab.S * Tab.N) * Q.abs (φ (N_leaf - 1)) + totalVar φ N_leaf)) +
          (Q.ofNat (n * n) * qOfScaled twoAreaE (4 * SX * SF) hD2 + Q.ofNat n * Q.abs (HE.ys HE.M)) +
          (Q.ofNat (n * n) * qOfScaled twoAreaO (4 * SX * SF) hD2 + Q.ofNat n * (Q.abs (HO.ys 0) + Q.abs (HO.ys HO.M))) +
          (Q.ofNat (n * n) * qOfScaled (qErrE_SF + qErrO_SF) (2 * SF) hD3 +
            Q.ofNat n * (Q.abs (qOfScaled qErrO_SF SF SF_pos) + (C_thE + C_thO) * (Q.ofNat (4 * Tab.S * Tab.N) * tw_sub))) ≈
        Q.ofNat (n * n) * (qOfScaled phiSum (2 * N_leaf * SF) hD1 +
          qOfScaled (twoAreaE + twoAreaO) (4 * SX * SF) hD2 + qOfScaled (qErrE_SF + qErrO_SF) (2 * SF) hD3) +
        Q.ofNat n * C_q := by
      dsimp only [C_q]; simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_lin * n) := by
      have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hClin
      exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
    exact Q.le_trans (Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hsum1 hR_split))
      (Q.le_trans (Q.le_of_le_of_eq hcomb hfin) (Q.add_le_add (Q.le_refl _) hC_step))

end E34Cert


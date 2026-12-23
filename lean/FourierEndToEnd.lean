import FourierCertEngine
import FourierPhiEngine

/-!
# End-to-End Ironclad Core Lean 4 Certificate Verifier (`ALL` and `5:3`)

Zero-shortcut end-to-end verification directly on `E34OE.distinctSumCount` (no `AnalyticBridge`,
no `Real`, no Mathlib, no `sorry`, no `native_decide`, no custom axioms).

Pipeline verified by this module:
1. `CertHeader` + `checkHeaderAll` / `checkHeader53`:
   - Symbolic Bernstein kernel certification `0 ≤ Λ(z, s) ≤ 1` (`checkKernelCerts_sound`).
   - Pythagorean subdivided trig table `checkTrigTable_sound`.
   - Exact `B`-free `C²` error weights `errW_lvls` for adaptive dyadic strides `lvl`.
   - Pre-shifted pure-`Nat` unrolled trig rows `natRows` (`checkStridedNatRowsGo_sound`).
   - Exact geometric-sum integral bounds `integTermsSF` and base constant `baseSF`.
2. `kernel_to_fourier_all` & `kernel_to_fourier_53`:
   - Reduces `E34OE.distinctSumCount n π` directly to the exact finite-`n` Fourier quadratic form
     in `G_m^+(π)` (for `ALL`) and `(G_m^+(π), G_m^-(π))` (for `5:3`), absorbing all `O(n)` and
     `t_half` errors into `+ C_ker * n`.
3. `RootWitAll` / `RootWit53` & `roots_enclose_all` / `roots_enclose_53`:
   - Strict pure-`Nat` `PhiTree` Kantorovich linear-oracle witnesses proving
     `inBoxScaled n H.root_lo H.root_hi coords` for all `n ≥ N_root` (modulo exact reversal
     symmetry `s_{m_0} ≥ 0`).
4. `DyadicTree`, `treeMatchesBoxes`, `LeafAll` / `Leaf53`, `checkChunkAll` / `checkChunk53`:
   - Gap-free dyadic partition cover of `[root_lo, root_hi]` + exact per-leaf PSD/secant
     linearization, rounding error accounting (`2 K / SF`), and `PhiTree` Kantorovich dual check.
5. Master End-to-End Theorems:
   - `all_end_to_end` (`ALL` permutations in `S_n`),
   - `five_three_end_to_end` (`5:3` `FixedParity` permutations in `S_n`).
-/

set_option maxHeartbeats 2000000
set_option autoImplicit false

namespace E34EndToEnd

open E34OE E34MomentChirality E34FK E34FK.QC E34Cert E34Phi

/-! ## Section 1: Scales, Algebraic Helpers, and Fourier-Mode Utilities -/

def SA : Nat := 1000000
def SB : Nat := 65536000
def SU : Nat := 10000000

theorem SA_pos : 0 < SA := by decide
theorem SB_pos : 0 < SB := by decide
theorem SU_pos : 0 < SU := by decide

private theorem getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_succ {α : Type} (x : α) (xs : List α) (n : Nat) (d : α) :
    (x :: xs).getD (n + 1) d = xs.getD n d := rfl

theorem Q.le_total (a b : Q) : a ≤q b ∨ b ≤q a := by
  simp only [Q.le]; omega

theorem Q.le_of_mul_le_mul_left_pos {c a b : Q} (hc : 0 < c.p) (h : c * a ≤q c * b) : a ≤q b := by
  simp only [Q.mul_def, Q.mul, Q.le] at h ⊢
  have hcq : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hfac : (0 : Int) < c.p * (c.q : Int) := Int.mul_pos hc hcq
  have hd : 0 ≤ (c.p * (c.q : Int)) * (b.p * (a.q : Int) - a.p * (b.q : Int)) := by grind
  by_cases hlt : b.p * (a.q : Int) - a.p * (b.q : Int) < 0
  · have := Int.mul_neg_of_pos_of_neg hfac hlt; omega
  · omega

theorem Q.divPos_le_divPos_of_le {a b c : Q} (hc : 0 < c.p) (h : a ≤q b) :
    Q.divPos a c hc ≤q Q.divPos b c hc :=
  Q.mul_le_mul_of_nonneg_right (by
    simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]
    have hq := Q.q_pos_int c; omega) h

theorem Q.divPos_nonneg {a c : Q} (hc : 0 < c.p) (ha : Q.zero ≤q a) :
    Q.zero ≤q Q.divPos a c hc :=
  Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.divPos_le_divPos_of_le hc ha)

theorem Q.abs_neg (a : Q) : Q.abs (-a) ≈ Q.abs a := by
  simp only [Q.abs, Q.neg_def, Q.neg, Q.eq, Int.natAbs_neg]

theorem q_cancel_1 (t a s1 s2 : Q) : t + (a + s1) - (a + s2) ≈ t + (s1 - s2) := by
  simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind

theorem q_cancel_2 (t a m1 s1 m2 s2 : Q) :
    t + ((a + m1) + s1) - ((a + m2) + s2) ≈ t + (m1 - m2) + (s1 - s2) := by
  have h1 : t + ((a + m1) + s1) - ((a + m2) + s2) ≈ (t + (a + m1) - (a + m2)) + (s1 - s2) := by
    have ha : ∀ x y z w : Q, (x + y) - (z + w) ≈ (x - z) + (y - w) := fun x y z w => by
      simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have hb := Q.add_assoc t (a + m1) s1
    exact Q.eq_trans (Q.sub_eq_sub hb.symm (Q.eq_refl _)) (ha (t + (a + m1)) s1 (a + m2) s2)
  exact Q.eq_trans h1 (Q.add_eq_add (q_cancel_1 t a m1 m2) (Q.eq_refl _))

theorem q_rearr_all (n2 n h1 h2 q c1 c2 : Q) :
    (n2 * h1 + n * c1) + (n2 * h2 + q + n * c2) ≈ n2 * (h1 + h2) + q + n * (c1 + c2) := by
  have h1' : (n2 * h1 + n * c1) + (n2 * h2 + q + n * c2) ≈
      ((n2 * h1 + n2 * h2) + q) + (n * c1 + n * c2) := by
    have ha : ∀ a b c d e : Q, (a + b) + (c + d + e) ≈ (a + c + d) + (b + e) := fun a b c d e => by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact ha _ _ _ _ _
  exact Q.eq_trans h1' (Q.add_eq_add (Q.add_eq_add (Q.left_distrib n2 h1 h2).symm (Q.eq_refl q)) (Q.left_distrib n c1 c2).symm)

theorem q_rearr_53 (n2 n h1 h2 h3 q c1 c2 c3 : Q) :
    ((n2 * h1 + n * c1) + (n2 * h2 + n * c2)) + (n2 * h3 + q + n * c3) ≈
      n2 * (h1 + h2 + h3) + q + n * (c1 + c2 + c3) := by
  have h12 : (n2 * h1 + n * c1) + (n2 * h2 + n * c2) ≈ n2 * (h1 + h2) + n * (c1 + c2) := by
    have ha : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.left_distrib n2 h1 h2).symm (Q.left_distrib n c1 c2).symm)
  exact Q.eq_trans (Q.add_eq_add h12 (Q.eq_refl _)) (q_rearr_all n2 n (h1 + h2) h3 q (c1 + c2) c3)

theorem q_mode_L (ap sp am sa hp2 qp hm2 qm nn : Q) :
    (ap * sp + am * sa) - (hp2 * (qp - nn) + hm2 * (qm - nn)) ≈
      (ap * sp + hp2 * nn) + (am * sa + hm2 * nn) + (-hp2 * qp + -hm2 * qm) := by
  have h1 : ∀ a b c : Q, a * (b - c) ≈ a * b - a * c := fun a b c => by
    simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
  have h2 : ∀ x y p1 r1 p2 r2 : Q,
      (x + y) - ((p1 - r1) + (p2 - r2)) ≈ (x + r1) + (y + r2) + (-p1 + -p2) := fun x y p1 r1 p2 r2 => by
    have ha : (x + y) - ((p1 - r1) + (p2 - r2)) ≈ (x - (p1 - r1)) + (y - (p2 - r2)) := by
      simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have hb : ∀ u v w : Q, u - (v - w) ≈ (u + w) + -v := fun u v w => by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have hc : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact Q.eq_trans ha (Q.eq_trans (Q.add_eq_add (hb x p1 r1) (hb y p2 r2)) (hc (x + r1) (-p1) (y + r2) (-p2)))
  have hneg : ∀ a b : Q, -(a * b) ≈ -a * b := fun a b => by
    simp only [Q.neg_def, Q.mul_def, Q.neg, Q.mul, Q.eq]; grind
  exact Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) (Q.add_eq_add (h1 hp2 qp nn) (h1 hm2 qm nn)))
    (Q.eq_trans (h2 _ _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) (Q.add_eq_add (hneg hp2 qp) (hneg hm2 qm))))

theorem q_mode_R (n2 it n ap c1 am q : Q) :
    ((n2 * it + n * (ap * c1)) + n * (ap * Q.one)) + (n * (am * Q.ofInt 2) + n * (am * Q.one)) + q ≈
      n2 * it + q + n * (ap * (c1 + Q.one) + am * Q.ofInt 3) := by
  have h1 : (n2 * it + n * (ap * c1)) + n * (ap * Q.one) ≈ n2 * it + n * (ap * (c1 + Q.one)) :=
    Q.eq_trans (Q.add_assoc _ _ _)
      (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.left_distrib n _ _).symm (Q.mul_eq_mul (Q.eq_refl n) (Q.left_distrib ap c1 Q.one).symm)))
  have h2 : n * (am * Q.ofInt 2) + n * (am * Q.one) ≈ n * (am * Q.ofInt 3) := by
    have h23 : Q.ofInt 2 + Q.one ≈ Q.ofInt 3 := by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide
    exact Q.eq_trans (Q.left_distrib n _ _).symm
      (Q.mul_eq_mul (Q.eq_refl n) (Q.eq_trans (Q.left_distrib am _ _).symm (Q.mul_eq_mul (Q.eq_refl am) h23)))
  have h3 : (n2 * it + n * (ap * (c1 + Q.one))) + n * (am * Q.ofInt 3) + q ≈
      n2 * it + q + (n * (ap * (c1 + Q.one)) + n * (am * Q.ofInt 3)) := by
    have ha : ∀ a b c d : Q, (a + b) + c + d ≈ a + d + (b + c) := fun a b c d => by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact ha _ _ _ _
  exact Q.eq_trans (Q.add_eq_add (Q.add_eq_add h1 h2) (Q.eq_refl q))
    (Q.eq_trans h3 (Q.add_eq_add (Q.eq_refl _) (Q.left_distrib n _ _).symm))

theorem q_part1_L (a n2 I s : Q) : a * (n2 * I) + a * (s - n2 * I) ≈ a * s := by
  simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind

theorem q_part1_R (a aa n2 n I d c : Q) :
    a * (n2 * I) + aa * (n2 * d + n * c) ≈ n2 * (a * I + aa * d) + n * (aa * c) := by
  have h1 : aa * (n2 * d + n * c) ≈ n2 * (aa * d) + n * (aa * c) := by
    have ha := Q.left_distrib aa (n2 * d) (n * c)
    have hb : ∀ x y z : Q, x * (y * z) ≈ y * (x * z) := fun x y z => by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact Q.eq_trans ha (Q.add_eq_add (hb aa n2 d) (hb aa n c))
  have h2 : a * (n2 * I) ≈ n2 * (a * I) := by simp only [Q.mul_def, Q.mul, Q.eq]; grind
  exact Q.eq_trans (Q.add_eq_add h2 h1)
    (Q.eq_trans (Q.add_assoc _ _ _).symm (Q.add_eq_add (Q.left_distrib n2 _ _).symm (Q.eq_refl _)))

theorem q_all_mode_L (s hp2 qp nn : Q) :
    s - hp2 * (qp - nn) ≈ s + (-hp2 * qp) + hp2 * nn := by
  have h1 : hp2 * (qp - nn) ≈ hp2 * qp - hp2 * nn := by
    simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
  have h2 : ∀ a b c : Q, a - (b - c) ≈ a + -b + c := fun a b c => by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  have h3 : -(hp2 * qp) ≈ -hp2 * qp := by simp only [Q.neg_def, Q.mul_def, Q.neg, Q.mul, Q.eq]; grind
  exact Q.eq_trans (Q.sub_eq_sub (Q.eq_refl s) h1)
    (Q.eq_trans (h2 s (hp2 * qp) (hp2 * nn)) (Q.add_eq_add (Q.add_eq_add (Q.eq_refl s) h3) (Q.eq_refl _)))

theorem q_all_mode_R (n2 it n ap c1 q : Q) :
    n2 * it + n * (ap * c1) + q + n * (ap * Q.one) ≈ n2 * it + q + n * (ap * (c1 + Q.one)) := by
  have h1 : ∀ a b c d : Q, a + b + c + d ≈ a + c + (b + d) := fun a b c d => by
    simp only [Q.add_def, Q.add, Q.eq]; grind
  exact Q.eq_trans (h1 _ _ _ _)
    (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.left_distrib n _ _).symm (Q.mul_eq_mul (Q.eq_refl n) (Q.left_distrib ap c1 Q.one).symm)))

theorem Q.sumRange_shift (f : Nat → Q) :
    ∀ k : Nat, Q.sumRange f (k + 1) ≈ f 0 + Q.sumRange (fun i => f (i + 1)) k
  | 0 => by
    simp only [Q.sumRange]
    exact Q.eq_trans (Q.zero_add _) (Q.add_zero _).symm
  | k + 1 => by
    have ih := Q.sumRange_shift f k
    have h1 : Q.sumRange f (k + 1) + f (k + 1) ≈
        (f 0 + Q.sumRange (fun i => f (i + 1)) k) + f (k + 1) :=
      Q.add_eq_add ih (Q.eq_refl _)
    have h2 : (f 0 + Q.sumRange (fun i => f (i + 1)) k) + f (k + 1) ≈
        f 0 + (Q.sumRange (fun i => f (i + 1)) k + f (k + 1)) := Q.add_assoc _ _ _
    exact Q.eq_trans h1 h2

theorem Q.sumRange_sub_fn (f g : Nat → Q) :
    ∀ k : Nat, Q.sumRange (fun i => f i - g i) k ≈ Q.sumRange f k - Q.sumRange g k
  | 0 => by
    simp only [Q.sumRange, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; decide
  | k + 1 => by
    have ih := Q.sumRange_sub_fn f g k
    have h1 : Q.sumRange (fun i => f i - g i) k + (f k - g k) ≈
        (Q.sumRange f k - Q.sumRange g k) + (f k - g k) := Q.add_eq_add ih (Q.eq_refl _)
    have h2 : (Q.sumRange f k - Q.sumRange g k) + (f k - g k) ≈
        (Q.sumRange f k + f k) - (Q.sumRange g k + g k) := by
      simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    exact Q.eq_trans h1 h2

theorem Q.sumRange_swap (f : Nat → Nat → Q) :
    ∀ a b : Nat,
      Q.sumRange (fun i => Q.sumRange (fun j => f i j) b) a ≈
      Q.sumRange (fun j => Q.sumRange (fun i => f i j) a) b
  | 0, b => by
    simp only [Q.sumRange]
    exact (Q.eq_trans (Q.sumRange_const Q.zero b) (Q.mul_zero _)).symm
  | a + 1, b => by
    have ih := Q.sumRange_swap f a b
    have h1 : Q.sumRange (fun i => Q.sumRange (fun j => f i j) b) a + Q.sumRange (fun j => f a j) b ≈
        Q.sumRange (fun j => Q.sumRange (fun i => f i j) a) b + Q.sumRange (fun j => f a j) b :=
      Q.add_eq_add ih (Q.eq_refl _)
    exact Q.eq_trans h1 (Q.sumRange_add (fun j => Q.sumRange (fun i => f i j) a) (fun j => f a j) b).symm

/-- Strict rational gap absorbs ANY linear `C * n` term past a finite threshold `N_th`. -/
theorem strict_ineq_threshold (a b : Q) (hlt : a <q b) (C : Nat) :
    ∃ N_th : Nat, 1 ≤ N_th ∧ ∀ n, N_th ≤ n →
      Q.ofNat (n * n) * a + Q.ofNat (C * n) ≤q Q.ofNat (n * n) * b := by
  let d : Q := b - a
  have hdp : 0 < d.p := by
    simp only [Q.lt] at hlt
    simp only [d, Q.sub_def, Q.sub, Q.add, Q.neg]
    grind
  refine ⟨C * d.q + 1, by omega, fun n hn => ?_⟩
  have hCd : Q.ofNat C ≤q Q.ofNat n * d := by
    simp only [Q.mul_def, Q.ofNat, Q.mul, Q.le]
    have h1 : (C * d.q : Int) ≤ (n : Int) := by exact_mod_cast (by omega : C * d.q ≤ n)
    have h2 : (n : Int) * 1 ≤ (n : Int) * d.p := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
    push_cast at h1 ⊢; grind
  have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hCd
  have hL : Q.ofNat n * Q.ofNat C ≈ Q.ofNat (C * n) := by
    simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
  have hR : Q.ofNat n * (Q.ofNat n * d) ≈ Q.ofNat (n * n) * b - Q.ofNat (n * n) * a := by
    simp only [d, Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
    push_cast; grind
  have hsub := Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hm hR)
  have hadd := Q.add_le_add (Q.le_refl (Q.ofNat (n * n) * a)) hsub
  have hfin : Q.ofNat (n * n) * a + (Q.ofNat (n * n) * b - Q.ofNat (n * n) * a) ≈ Q.ofNat (n * n) * b := by
    simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  exact Q.le_of_le_of_eq hadd hfin

/-- Convert an asymptotic `Q` bound for `n ≥ N_th` into an unconditional `Nat` bound for ALL `n`. -/
theorem nat_bound_from_q_threshold (U_num N_th C_big : Nat)
    (P : Nat → (Nat → Nat) → Prop)
    (hbig : ∀ n π, IsPerm n π → P n π → N_th ≤ n →
      Q.ofNat (distinctSumCount n π) ≤q
        Q.ofNat (n * n) * qOfScaled (U_num : Int) SU SU_pos + Q.ofNat (C_big * n)) :
    ∃ C : Nat, ∀ n π, IsPerm n π → P n π →
      SU * distinctSumCount n π ≤ U_num * (n * n) + C * n := by
  refine ⟨max (SU * C_big) (SU * (N_th + 1)), fun n π hp hP => ?_⟩
  by_cases hn : N_th ≤ n
  · have hq := hbig n π hp hP hn
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hq
    have hnat : SU * distinctSumCount n π ≤ U_num * (n * n) + (SU * C_big) * n := by
      have : ((SU * distinctSumCount n π : Nat) : Int) ≤ ((U_num * (n * n) + (SU * C_big) * n : Nat) : Int) := by
        push_cast; grind
      exact_mod_cast this
    have hmax : SU * C_big ≤ max (SU * C_big) (SU * (N_th + 1)) := Nat.le_max_left _ _
    have hmn := Nat.mul_le_mul_right n hmax
    omega
  · have htot := distinctSumCount_le_total n π hp
    have h2T := perm_total_eq n π hp
    have hle1 : distinctSumCount n π ≤ n * (n + 1) := by omega
    have hle2 : n * (n + 1) ≤ (N_th + 1) * n := by
      have : n + 1 ≤ N_th + 1 := by omega
      have h1 := Nat.mul_le_mul_left n this
      rw [Nat.mul_comm n (N_th + 1)] at h1; exact h1
    have hle3 : SU * distinctSumCount n π ≤ (SU * (N_th + 1)) * n := by
      have := Nat.mul_le_mul_left SU (Nat.le_trans hle1 hle2)
      grind
    have hmax : SU * (N_th + 1) ≤ max (SU * C_big) (SU * (N_th + 1)) := Nat.le_max_right _ _
    have hmn := Nat.mul_le_mul_right n hmax
    omega

/-- Scaled PSD quadratic bound (NO division by `n`):
    `-(a / 2) * (Gr^2 + Gi^2) ≤ n^2 * (a / 2) * (al^2 + be^2) + n * ((-a*al)*Gr + (-a*be)*Gi)`. -/
theorem psd_scaled_bound (n : Nat) (a Gr Gi al be : Q) (ha : Q.zero ≤q a) :
    Q.ofInt 2 * (-(Q.divPos a (Q.ofInt 2) (by decide)) * (Gr * Gr + Gi * Gi)) ≤q
    Q.ofInt 2 * (Q.ofNat (n * n) * (Q.divPos a (Q.ofInt 2) (by decide) * (al * al + be * be)) +
      Q.ofNat n * ((-(a * al)) * Gr + (-(a * be)) * Gi)) := by
  have hsq : Q.zero ≤q a * ((Gr - Q.ofNat n * al) * (Gr - Q.ofNat n * al) +
                            (Gi - Q.ofNat n * be) * (Gi - Q.ofNat n * be)) := by
    have h1 : Q.zero ≤q (Gr - Q.ofNat n * al) * (Gr - Q.ofNat n * al) := Q.sq_nonneg _
    have h2 : Q.zero ≤q (Gi - Q.ofNat n * be) * (Gi - Q.ofNat n * be) := Q.sq_nonneg _
    have hsum : Q.zero ≤q (Gr - Q.ofNat n * al) * (Gr - Q.ofNat n * al) +
                          (Gi - Q.ofNat n * be) * (Gi - Q.ofNat n * be) :=
      Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add h1 h2)
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hsum ha)
  have hd : Q.ofInt 2 * (Q.ofNat (n * n) * (Q.divPos a (Q.ofInt 2) (by decide) * (al * al + be * be)) +
      Q.ofNat n * ((-(a * al)) * Gr + (-(a * be)) * Gi)) -
      Q.ofInt 2 * (-(Q.divPos a (Q.ofInt 2) (by decide)) * (Gr * Gr + Gi * Gi)) ≈
      a * ((Gr - Q.ofNat n * al) * (Gr - Q.ofNat n * al) +
           (Gi - Q.ofNat n * be) * (Gi - Q.ofNat n * be)) := by
    simp only [Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
    have h2 : Int.toNat 2 = 2 := rfl
    rw [h2]; push_cast; grind
  have h0 := Q.le_of_le_of_eq hsq hd.symm
  simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le] at h0 ⊢; grind

theorem psd_scaled_bound' (n : Nat) (a Gr Gi al be : Q) (ha : Q.zero ≤q a) :
    -(Q.divPos a (Q.ofInt 2) (by decide)) * (Gr * Gr + Gi * Gi) ≤q
    Q.ofNat (n * n) * (Q.divPos a (Q.ofInt 2) (by decide) * (al * al + be * be)) +
      Q.ofNat n * ((-(a * al)) * Gr + (-(a * be)) * Gi) :=
  Q.le_of_mul_le_mul_left_pos (c := Q.ofInt 2) (by decide) (psd_scaled_bound n a Gr Gi al be ha)

/-- Scaled 1D secant + box-multiplier bound (NO division by `n`):
    For `n * lo ≤ G ≤ n * hi`, `0 ≤ b`, and `lam : Int` (`lamQ = lam / SA`):
      `(b / 2) * G^2 ≤ n^2 * ((b / 2) * (-lo * hi) + (if 0 ≤ lam then lamQ * hi else lamQ * lo))
                       + n * ((b / 2) * (lo + hi) - lamQ) * G`. -/
theorem secant_scaled_bound (n : Nat) (b G lo hi : Q) (lam : Int)
    (hb : Q.zero ≤q b) (hlo : Q.ofNat n * lo ≤q G) (hhi : G ≤q Q.ofNat n * hi) :
    Q.divPos b (Q.ofInt 2) (by decide) * (G * G) ≤q
    Q.ofNat (n * n) * (Q.divPos b (Q.ofInt 2) (by decide) * (-(lo * hi)) +
      (if 0 ≤ lam then qOfScaled lam SA SA_pos * hi else qOfScaled lam SA SA_pos * lo)) +
    Q.ofNat n * ((Q.divPos b (Q.ofInt 2) (by decide) * (lo + hi) - qOfScaled lam SA SA_pos) * G) := by
  let lamQ := qOfScaled lam SA SA_pos
  have hquad : Q.divPos b (Q.ofInt 2) (by decide) * (G * G) ≤q
      Q.ofNat (n * n) * (Q.divPos b (Q.ofInt 2) (by decide) * (-(lo * hi))) +
      Q.ofNat n * ((Q.divPos b (Q.ofInt 2) (by decide) * (lo + hi)) * G) := by
    apply Q.le_of_mul_le_mul_left_pos (c := Q.ofInt 2) (by decide)
    have h1 : Q.zero ≤q G - Q.ofNat n * lo :=
      Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hlo (Q.le_refl _))
    have h2 : Q.zero ≤q Q.ofNat n * hi - G :=
      Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hhi (Q.le_refl _))
    have hprod : Q.zero ≤q b * ((G - Q.ofNat n * lo) * (Q.ofNat n * hi - G)) :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
        (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right h2 h1)) hb)
    have hd : Q.ofInt 2 * (Q.ofNat (n * n) * (Q.divPos b (Q.ofInt 2) (by decide) * (-(lo * hi))) +
        Q.ofNat n * ((Q.divPos b (Q.ofInt 2) (by decide) * (lo + hi)) * G)) -
        Q.ofInt 2 * (Q.divPos b (Q.ofInt 2) (by decide) * (G * G)) ≈
        b * ((G - Q.ofNat n * lo) * (Q.ofNat n * hi - G)) := by
      simp only [Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      have h2' : Int.toNat 2 = 2 := rfl
      rw [h2']; push_cast; grind
    have h0 := Q.le_of_le_of_eq hprod hd.symm
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le] at h0 ⊢; grind
  have hlam : Q.zero ≤q
      Q.ofNat (n * n) * (if 0 ≤ lam then lamQ * hi else lamQ * lo) - Q.ofNat n * (lamQ * G) := by
    by_cases hl : 0 ≤ lam
    · simp only [hl, ↓reduceIte]
      have hlnn : Q.zero ≤q lamQ := by simp only [lamQ, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      have hdiff : Q.zero ≤q Q.ofNat n * hi - G :=
        Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hhi (Q.le_refl _))
      have hm := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
        (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hdiff hlnn))
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n))
      have heq : Q.ofNat n * (lamQ * (Q.ofNat n * hi - G)) ≈
          Q.ofNat (n * n) * (lamQ * hi) - Q.ofNat n * (lamQ * G) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        push_cast; grind
      exact Q.le_of_le_of_eq hm heq
    · simp only [hl, ↓reduceIte]
      have hlnn : Q.zero ≤q -lamQ := by simp only [lamQ, qOfScaled, Q.neg_def, Q.neg, Q.zero, Q.ofInt, Q.le]; omega
      have hdiff : Q.zero ≤q G - Q.ofNat n * lo :=
        Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hlo (Q.le_refl _))
      have hm := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
        (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hdiff hlnn))
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n))
      have heq : Q.ofNat n * ((-lamQ) * (G - Q.ofNat n * lo)) ≈
          Q.ofNat (n * n) * (lamQ * lo) - Q.ofNat n * (lamQ * G) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        push_cast; grind
      exact Q.le_of_le_of_eq hm heq
  have hsum := Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add hquad hlam)
  have hre : (Q.ofNat (n * n) * (Q.divPos b (Q.ofInt 2) (by decide) * (-(lo * hi))) +
        Q.ofNat n * ((Q.divPos b (Q.ofInt 2) (by decide) * (lo + hi)) * G)) +
        (Q.ofNat (n * n) * (if 0 ≤ lam then lamQ * hi else lamQ * lo) - Q.ofNat n * (lamQ * G)) ≈
      Q.ofNat (n * n) * (Q.divPos b (Q.ofInt 2) (by decide) * (-(lo * hi)) +
        (if 0 ≤ lam then lamQ * hi else lamQ * lo)) +
      Q.ofNat n * ((Q.divPos b (Q.ofInt 2) (by decide) * (lo + hi) - lamQ) * G) := by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
  exact Q.le_of_le_of_eq hsum hre

/-- Scaled linear rounding error: if `|k_ex - k_r| ≤ 1/SF` and `|S| ≤ M`,
    then `k_ex * S ≤ k_r * S + (1 / SF) * M`. -/
theorem linear_round_bound (k_ex k_r S M : Q)
    (hdk : Q.abs (k_ex - k_r) ≤q qOfScaled 1 SF SF_pos) (hS : Q.abs S ≤q M) :
    k_ex * S ≤q k_r * S + qOfScaled 1 SF SF_pos * M := by
  have h1 : (k_ex - k_r) * S ≤q Q.abs ((k_ex - k_r) * S) := Q.le_abs_self _
  have h2 : Q.abs ((k_ex - k_r) * S) ≈ Q.abs (k_ex - k_r) * Q.abs S := Q.abs_mul _ _
  have h3 : Q.abs (k_ex - k_r) * Q.abs S ≤q qOfScaled 1 SF SF_pos * M :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg S) hdk)
      (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hS)
  have hdiff := Q.le_trans (Q.le_of_le_of_eq h1 h2) h3
  have hadd := Q.add_le_add (Q.le_refl (k_r * S)) hdiff
  have hL : k_r * S + (k_ex - k_r) * S ≈ k_ex * S := by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
  exact Q.le_of_eq_of_le hL.symm hadd

/-- Exact `|∑_{i < k} f i| ≤ ∑_{i < k} |f i|`. -/
theorem Q.abs_sumRange_le (f : Nat → Q) :
    ∀ k : Nat, Q.abs (Q.sumRange f k) ≤q Q.sumRange (fun i => Q.abs (f i)) k
  | 0 => by simp only [Q.sumRange, Q.abs, Q.zero, Q.ofInt, Q.le]; decide
  | k + 1 => by
    simp only [Q.sumRange]
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.abs_sumRange_le f k) (Q.le_refl _))

/-- Exact `|∑_{s=1}^T (-1)^s| ≤ 1`. -/
theorem abs_sumAltOne_le_one :
    ∀ T : Nat, Q.abs (Q.sumRange (fun s => paritySign (s + 1)) T) ≤q Q.one := by
  have hval : ∀ T : Nat,
      Q.sumRange (fun s => paritySign (s + 1)) T ≈ (if T % 2 = 0 then Q.zero else -Q.one) := by
    intro T
    induction T with
    | zero => simp only [Q.sumRange, show 0 % 2 = 0 by decide, ↓reduceIte]; exact Q.eq_refl _
    | succ T ih =>
      simp only [Q.sumRange]
      rcases Nat.mod_two_eq_zero_or_one T with hT | hT
      · have h1 : (T + 1) % 2 = 1 := by omega
        simp only [hT, ↓reduceIte] at ih
        simp only [h1, show 1 = 0 ↔ False by decide, ↓reduceIte, paritySign]
        exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) (Q.zero_add _)
      · have h1 : (T + 1) % 2 = 0 := by omega
        simp only [hT, show 1 = 0 ↔ False by decide, ↓reduceIte] at ih
        simp only [h1, ↓reduceIte, paritySign]
        refine Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_
        simp only [Q.add_def, Q.neg_def, Q.one, Q.zero, Q.ofInt, Q.add, Q.neg, Q.eq]; decide
  intro T
  refine Q.le_of_eq_of_le (Q.abs_eq_of_eq (hval T)) ?_
  split <;> (simp only [Q.abs, Q.neg_def, Q.zero, Q.one, Q.ofInt, Q.neg, Q.le]; decide)

/-- `pairSumQ n P (fun _ => Q.one) ≈ Q.ofNat T` when `2 * T = n * (n + 1)`. -/
theorem pairSumQ_const_one (n T : Nat) (P : Nat → Nat) (h2T : 2 * T = n * (n + 1)) :
    pairSumQ n P (fun _ => Q.one) ≈ Q.ofNat T := by
  have h1 : ∀ k, pairSumQ k P (fun _ => Q.one) ≈ Q.ofNat (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp only [pairSumQ, Q.sumRange, Nat.zero_mul, Nat.zero_div]; exact Q.eq_refl _
    | succ k ih =>
      unfold pairSumQ at ih ⊢
      have hstep : Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k + 1 - i)) (k + 1) ≈
          Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k - i)) k + Q.ofNat (k + 1) := by
        have ha : Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k + 1 - i)) (k + 1) ≈
            Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k - i) + Q.one) (k + 1) := by
          apply Q.sumRange_eq; intro i hi
          have he : k + 1 - i = (k - i) + 1 := by omega
          rw [he]; exact Q.eq_refl _
        have hb := Q.sumRange_add (fun i => Q.sumRange (fun _ => Q.one) (k - i)) (fun _ => Q.one) (k + 1)
        have hc : Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k - i)) (k + 1) ≈
            Q.sumRange (fun i => Q.sumRange (fun _ => Q.one) (k - i)) k := by
          simp only [Q.sumRange, Nat.sub_self]; exact Q.add_zero _
        have hd : Q.sumRange (fun _ => Q.one) (k + 1) ≈ Q.ofNat (k + 1) :=
          Q.eq_trans (Q.sumRange_const Q.one (k + 1)) (Q.mul_one _)
        exact Q.eq_trans ha (Q.eq_trans hb (Q.add_eq_add hc hd))
      have hnat : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by grind
        rw [h2]; omega
      refine Q.eq_trans hstep (Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) ?_)
      rw [← hnat]
      simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
  have hT : n * (n + 1) / 2 = T := by omega
  rw [← hT]; exact h1 n

/-- `sumRange (fun s => (pow z (m * (s + 1))).re) T ≈ (sumPow (pow z m) T).re`. -/
theorem sumRange_pow_re_eq_sumPow (z : QC) (m : Nat) :
    ∀ T : Nat, Q.sumRange (fun s => (pow z (m * (s + 1))).re) T ≈ (sumPow (pow z m) T).re
  | 0 => by simp only [Q.sumRange, sumPow, QC.zero]; exact Q.eq_refl _
  | T + 1 => by
    simp only [Q.sumRange, sumPow, QC.add_def, QC.add]
    have hp : pow z (m * (T + 1)) ≈c pow (pow z m) (T + 1) := pow_mul z m (T + 1)
    exact Q.add_eq_add (sumRange_pow_re_eq_sumPow z m T) hp.1

/-- `sumRange (fun s => paritySign (s + 1) * (pow z (m * (s + 1))).re) T ≈ (sumAltPow (pow z m) T).re`. -/
theorem sumRange_alt_pow_re_eq_sumAltPow (z : QC) (m : Nat) :
    ∀ T : Nat, Q.sumRange (fun s => paritySign (s + 1) * (pow z (m * (s + 1))).re) T ≈ (sumAltPow (pow z m) T).re
  | 0 => by simp only [Q.sumRange, sumAltPow, QC.zero]; exact Q.eq_refl _
  | T + 1 => by
    simp only [Q.sumRange, sumAltPow]
    have ih := sumRange_alt_pow_re_eq_sumAltPow z m T
    have hp : pow z (m * (T + 1)) ≈c pow (pow z m) (T + 1) := pow_mul z m (T + 1)
    unfold paritySign
    split
    · rename_i hev
      simp only [QC.add_def, QC.add]
      exact Q.add_eq_add ih (Q.eq_trans (Q.one_mul _) hp.1)
    · rename_i hodd
      simp only [QC.sub_def, QC.sub, Q.sub_def]
      have hneg : (-Q.one) * (pow z (m * (T + 1))).re ≈ -(pow (pow z m) (T + 1)).re := by
        have h1 : (-Q.one) * (pow z (m * (T + 1))).re ≈ -(pow z (m * (T + 1))).re := by
          simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; grind
        exact Q.eq_trans h1 (Q.neg_eq_neg hp.1)
      exact Q.add_eq_add ih hneg

/-! ## Section 2: `CertHeader`, Header Verification, and Fourier Reduction (`ALL` & `5:3`) -/

/-- Check strictly increasing list of modes in `1..K` (automatically implies `Nodup` and bounds). -/
def checkStrictInc (prev K : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => (prev < m) && (m ≤ K) && checkStrictInc m K ms

theorem checkStrictInc_sound :
    ∀ (prev K : Nat) (ms : List Nat), checkStrictInc prev K ms = true →
      (∀ m ∈ ms, prev < m ∧ m ≤ K) ∧ ms.Nodup
  | _, _, [], _ => ⟨fun _ h => by simp at h, List.nodup_nil⟩
  | prev, K, m :: ms, h => by
    simp only [checkStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpm, hmK⟩, hrest⟩ := h
    have ⟨hall, hnd⟩ := checkStrictInc_sound m K ms hrest
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => by have := (hall m hmem).1; omega, hnd⟩⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨hpm, hmK⟩
    · have := hall x hmem; exact ⟨by omega, this.2⟩

/-- Find index `ni` of mode `m` in `neg_ms`. -/
def findNegIdx : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, m, acc => if x == m then some acc else findNegIdx xs m (acc + 1)

theorem findNegIdx_some :
    ∀ (ms : List Nat) (m acc ni : Nat),
      findNegIdx ms m acc = some ni →
      acc ≤ ni ∧ ni - acc < ms.length ∧ ms.getD (ni - acc) 0 = m
  | [], _, _, _, h => by simp [findNegIdx] at h
  | x :: xs, m, acc, ni, h => by
    simp only [findNegIdx] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at h
      subst h heq
      exact ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self]⟩
    · have ih := findNegIdx_some xs m (acc + 1) ni h
      have hsub : ni - acc = (ni - (acc + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub]; exact ih.2.2

theorem findNegIdx_none :
    ∀ (ms : List Nat) (m acc : Nat), findNegIdx ms m acc = none → m ∉ ms
  | [], _, _, _ => by simp
  | x :: xs, m, acc, h => by
    simp only [findNegIdx] at h
    split at h
    · simp at h
    · rename_i hne
      simp only [beq_iff_eq] at hne
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hm'
      · exact hne rfl
      · exact findNegIdx_none xs m (acc + 1) h hm'

/-- Check `errW_lvls[lvl]` passes `checkErrWeightsRow Tab lvl` for every `lvl < errW_lvls.length`. -/
def checkErrWLvlsGo (Tab : TrigTable) (lvl : Nat) : List (List Int) → Bool
  | [] => true
  | ew :: ews => checkErrWeightsRow Tab lvl ew && checkErrWLvlsGo Tab (lvl + 1) ews

theorem checkErrWLvlsGo_sound (Tab : TrigTable) :
    ∀ (lvl : Nat) (ews : List (List Int)),
      checkErrWLvlsGo Tab lvl ews = true →
      ∀ j, j < ews.length → checkErrWeightsRow Tab (lvl + j) (ews.getD j []) = true
  | _, [], _ => fun _ hj => by simp at hj
  | lvl, ew :: ews, h => by
    simp only [checkErrWLvlsGo, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have ih := checkErrWLvlsGo_sound Tab (lvl + 1) ews h.2 j' (by simp at hj; omega)
      simpa only [show lvl + 1 + j' = lvl + (j' + 1) by omega, getD_cons_succ] using ih

/-- Pre-stride `Tab.rows` once per level `0 .. numLvls - 1` so chunk checking never recomputes `strideList`. -/
def makeStridedRows (rows : List (List (Int × Int))) : Nat → Nat → List (List (List (Int × Int)))
  | 0, _ => []
  | k + 1, step => strideList step rows :: makeStridedRows rows k (2 * step)

theorem makeStridedRows_getD (rows : List (List (Int × Int))) :
    ∀ (k step lvl : Nat), lvl < k →
      (makeStridedRows rows k step).getD lvl [] = strideList (step * 2 ^ lvl) rows
  | 0, _, _, hl => by omega
  | k + 1, step, 0, _ => by simp [makeStridedRows]
  | k + 1, step, lvl + 1, hl => by
    simp only [makeStridedRows, getD_cons_succ]
    rw [makeStridedRows_getD rows k (2 * step) lvl (by omega)]
    congr 1; rw [Nat.pow_succ]; grind

/-- Check `integTermsSF[m-1]` upper-bounds `(ap_m/a_den) * I_m + (|ap_m|/a_den) * δ_int(m)` for `m = 1..K`. -/
def checkIntegTermsGo (Tab : TrigTable) (a_den : Nat) (ap_nums : List Int) (i : Nat) : List Int → Bool
  | [] => i == Tab.K
  | it :: its =>
    let m := i + 1
    let ap_m := ap_nums.getD m 0
    let wN_im := ((Tab.wN_chains.getD i []).getD Tab.kN (0, 0)).2
    let tp : Int := (Tab.tw_p : Int)
    let tq : Int := (Tab.tw_q : Int)
    let sc : Int := (SC : Int)
    let ad : Int := (a_den : Int)
    let sn8m : Int := ((8 * m * Tab.S * Tab.N : Nat) : Int)
    let denom : Int := ad * sc * sn8m * tp * tq * tq
    let absAp : Int := (ap_m.natAbs : Int)
    let num : Int := ap_m * wN_im * tq * tq * tq +
      absAp * ((Tab.errWN m : Int) * tq * tq * tq + ((4 * m * Tab.N * Tab.S : Nat) : Int) * sc * tp * tp * tp)
    (num * (SF : Int) ≤ it * denom) && checkIntegTermsGo Tab a_den ap_nums (i + 1) its

theorem checkTrigTable_twq (Tab : TrigTable) (hok : checkTrigTable Tab = true) : 0 < Tab.tw_q := by
  have h := checkTrigTable_sound Tab hok
  omega

theorem checkIntegTermsGo_sound (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (a_den : Nat) (hden : 0 < a_den) (ap_nums : List Int) :
    let hq : 0 < Tab.tw_q := checkTrigTable_twq Tab hok
    let htwp : 0 < Tab.tw_p := (checkTrigTable_sound Tab hok).2.2.1
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    ∀ (i : Nat) (its : List Int),
      checkIntegTermsGo Tab a_den ap_nums i its = true →
      i + its.length = Tab.K ∧
      ∀ k, k < its.length →
        let m := i + k + 1
        let ap_m := ap_nums.getD m 0
        let wN_im := ((Tab.wN_chains.getD (m - 1) []).getD Tab.kN (0, 0)).2
        let den_m : Q := Q.ofNat (8 * m * Tab.S * Tab.N) * tw_sub
        have hdm_pos : 0 < den_m.p := by
          simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
          have h1 : 0 < 8 * m * Tab.S * Tab.N :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos Tab.kS)) (two_pow_pos Tab.kN)
          exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
        let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hdm_pos
        let δ_int_m : Q := Q.divPos
          (qOfScaled (Tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)))
          den_m hdm_pos
        qOfScaled ap_m a_den hden * I_m + Q.abs (qOfScaled ap_m a_den hden) * δ_int_m ≤q
          qOfScaled (its.getD k 0) SF SF_pos := by
  intro hq htwp tw_sub i its
  induction its generalizing i with
  | nil =>
    intro h; simp only [checkIntegTermsGo, beq_iff_eq] at h
    exact ⟨by omega, fun _ hk => by simp at hk⟩
  | cons it its ih =>
    intro h
    simp only [checkIntegTermsGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hle, hrest⟩ := h
    have ⟨hlen, hall⟩ := ih (i + 1) hrest
    refine ⟨by simp; omega, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero, getD_cons_zero, show i + 1 - 1 = i by omega]
      let m := i + 1
      let den_m : Q := Q.ofNat (8 * m * Tab.S * Tab.N) * tw_sub
      have hdm_pos : 0 < den_m.p := by
        simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
        have h1 : 0 < 8 * m * Tab.S * Tab.N :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos Tab.kS)) (two_pow_pos Tab.kN)
        exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
      have hdm_p_eq : ((den_m.p).toNat : Int) = den_m.p := Int.toNat_of_nonneg (by omega)
      simp only [den_m, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.abs,
        Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hdm_p_eq ⊢
      dsimp only [m] at hdm_p_eq ⊢
      have h8m : (0 : Int) < ((8 * (i + 1) * Tab.S * Tab.N : Nat) : Int) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos Tab.kS)) (two_pow_pos Tab.kN)
      have htp_pos : (0 : Int) < (Tab.tw_p : Int) := by omega
      have htq_pos : (0 : Int) < (Tab.tw_q : Int) := by omega
      have hsc_pos : (0 : Int) < (SC : Int) := by decide
      have had_pos : (0 : Int) < (a_den : Int) := by omega
      have hfac : (0 : Int) ≤
          ((8 * (i + 1) * Tab.S * Tab.N : Nat) : Int) * (Tab.tw_p : Int) * (Tab.tw_q : Int) *
          (SC : Int) * (a_den : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)) (by omega)
      have hm := Int.mul_le_mul_of_nonneg_right hle hfac
      push_cast at hm hdm_p_eq ⊢
      rw [hdm_p_eq]
      generalize (ap_nums.getD (i + 1) 0) = ap at hm ⊢
      generalize ((Tab.wN_chains.getD i []).getD Tab.kN (0, 0)).snd = wi at hm ⊢
      generalize (Tab.errWN (i + 1) : Int) = ew at hm ⊢
      generalize (4 * ((i : Int) + 1) * (Tab.N : Int) * (Tab.S : Int)) = c4 at hm ⊢
      generalize (8 * ((i : Int) + 1) * (Tab.S : Int) * (Tab.N : Int)) = sn at hm ⊢
      generalize (Tab.tw_p : Int) = tp at hm ⊢
      generalize (Tab.tw_q : Int) = tq at hm ⊢
      generalize (SC : Int) = sc at hm ⊢
      generalize (a_den : Int) = ad at hm ⊢
      generalize (SF : Int) = sf at hm ⊢
      have h1 : ap * (wi * (1 * tq)) * (ad * (sc * (1 * (tq * (tq * tq))) * (sn * tp))) =
          ap * wi * tq * tq * tq * (sn * tp * tq * sc * ad) := by
        simp only [Int.one_mul]; ac_rfl
      have h2 : Int.ofNat ap.natAbs * ((ew * (1 * (tq * (tq * tq))) + c4 * (tp * (tp * tp)) * sc) * (1 * tq)) *
            (ad * (sc * (sn * tp))) =
          Int.ofNat ap.natAbs * (ew * tq * tq * tq + c4 * sc * tp * tp * tp) * (sn * tp * tq * sc * ad) := by
        simp only [Int.one_mul]
        have ha : ew * (tq * (tq * tq)) = ew * tq * tq * tq := by ac_rfl
        have hb : c4 * (tp * (tp * tp)) * sc = c4 * sc * tp * tp * tp := by ac_rfl
        rw [ha, hb]; ac_rfl
      have hR : it * (ad * (sc * (sn * tp)) * (ad * (sc * (1 * (tq * (tq * tq))) * (sn * tp)))) =
          it * (ad * sc * sn * tp * tq * tq) * (sn * tp * tq * sc * ad) := by
        simp only [Int.one_mul]; ac_rfl
      rw [h1, h2, hR]
      have hL : (ap * wi * tq * tq * tq * (sn * tp * tq * sc * ad) +
            Int.ofNat ap.natAbs * (ew * tq * tq * tq + c4 * sc * tp * tp * tp) * (sn * tp * tq * sc * ad)) * sf =
          (ap * wi * tq * tq * tq + Int.ofNat ap.natAbs * (ew * tq * tq * tq + c4 * sc * tp * tp * tp)) * sf *
            (sn * tp * tq * sc * ad) := by
        rw [← Int.add_mul]; ac_rfl
      rw [hL]; exact hm
    | succ k' =>
      have h1 := hall k' (by simp at hk; omega)
      simpa only [show i + 1 + k' + 1 = i + (k' + 1) + 1 by omega, getD_cons_succ] using h1

/-- Check mode sign classification:
    - `is53 = false` (`ALL`): every `am_m = 0`; for `1 ≤ m ≤ K`, `ap_m < 0 ↔ m ∈ neg_ms`.
    - `is53 = true` (`5:3`): `0 ≤ am_0`; for `1 ≤ m ≤ K`, `0 ≤ ap_m` and `am_m < 0 ↔ m ∈ neg_ms`. -/
def checkModeSignsGo (is53 : Bool) (K : Nat) (ap_nums am_nums : List Int) (neg_ms : List Nat) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let m := i + 1
    let ap_m := ap_nums.getD m 0
    let am_m := am_nums.getD m 0
    let inNeg := (findNegIdx neg_ms m 0).isSome
    let ok :=
      if is53 then
        (0 ≤ ap_m) && (if inNeg then am_m < 0 else 0 ≤ am_m)
      else
        (am_m == 0) && (if inNeg then ap_m < 0 else 0 ≤ ap_m)
    ok && checkModeSignsGo is53 K ap_nums am_nums neg_ms (i + 1) rem

theorem checkModeSignsGo_sound (is53 : Bool) (K : Nat) (ap_nums am_nums : List Int) (neg_ms : List Nat) :
    ∀ (i rem : Nat),
      checkModeSignsGo is53 K ap_nums am_nums neg_ms i rem = true →
      ∀ j, j < rem →
        let m := i + j + 1
        let ap_m := ap_nums.getD m 0
        let am_m := am_nums.getD m 0
        if is53 then
          0 ≤ ap_m ∧ ((findNegIdx neg_ms m 0).isSome = true → am_m < 0) ∧
                     ((findNegIdx neg_ms m 0).isSome = false → 0 ≤ am_m)
        else
          am_m = 0 ∧ ((findNegIdx neg_ms m 0).isSome = true → ap_m < 0) ∧
                     ((findNegIdx neg_ms m 0).isSome = false → 0 ≤ ap_m)
  | _, 0, _ => fun _ hj => by omega
  | i, rem + 1, h => by
    simp only [checkModeSignsGo, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      have h0 := h.1
      cases is53 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0 ⊢
      · refine ⟨h0.1, ?_, ?_⟩
        · intro hs; rw [hs] at h0; simpa using h0.2
        · intro hf; rw [hf] at h0; simpa using h0.2
      · refine ⟨h0.1, ?_, ?_⟩
        · intro hs; rw [hs] at h0; simpa using h0.2
        · intro hf; rw [hf] at h0; simpa using h0.2
    | succ j' =>
      have ih := checkModeSignsGo_sound is53 K ap_nums am_nums neg_ms (i + 1) rem h.2 j' (by omega)
      simpa only [show i + 1 + j' + 1 = i + (j' + 1) + 1 by omega] using ih

/-- Certificate header shared by BOTH `ALL` and `5:3` end-to-end proofs. -/
structure CertHeader where
  tab : TrigTable
  a_den : Nat
  ap_nums : List Int
  am_nums : List Int
  bcE0 : BernCert
  bcE1 : BernCert
  bcO0 : BernCert
  bcO1 : BernCert
  neg_ms : List Nat
  root_lo : List Int
  root_hi : List Int
  errW_lvls : List (List Int)
  natRows : List (List FlatRow)
  integTermsSF : List Int
  baseSF : Int
  U_num : Nat

def checkHeaderCore (is53 : Bool) (H : CertHeader) : Bool :=
  let K := H.tab.K
  checkTrigTable H.tab &&
  (0 < H.a_den) &&
  (H.ap_nums.length == K + 1) &&
  (H.am_nums.length == K + 1) &&
  checkKernelCerts H.a_den H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 &&
  checkStrictInc 0 K H.neg_ms &&
  (H.root_lo.length == 2 * H.neg_ms.length) &&
  (H.root_hi.length == 2 * H.neg_ms.length) &&
  (0 < H.errW_lvls.length) &&
  checkErrWLvlsGo H.tab 0 H.errW_lvls &&
  (H.natRows.length == H.errW_lvls.length) &&
  checkStridedNatRowsGo H.tab.rows 0 H.natRows &&
  (H.integTermsSF.length == K) &&
  checkIntegTermsGo H.tab H.a_den H.ap_nums 0 H.integTermsSF &&
  (if is53 then 0 ≤ H.am_nums.getD 0 0 else H.am_nums.getD 0 0 == 0) &&
  checkModeSignsGo is53 K H.ap_nums H.am_nums H.neg_ms 0 K &&
  (let am0 := H.am_nums.getD 0 0
   let ad : Int := (H.a_den : Int)
   let itSum := sumInt (fun i => H.integTermsSF.getD i 0) K
   (4 * ad - am0) * (SF : Int) + 8 * ad * itSum ≤ 8 * ad * H.baseSF)

def checkHeaderAll (H : CertHeader) : Bool := checkHeaderCore false H
def checkHeader53 (H : CertHeader) : Bool := checkHeaderCore true H

structure HeaderFacts (is53 : Bool) (H : CertHeader) : Prop where
  htab : checkTrigTable H.tab = true
  hden : 0 < H.a_den
  hap_len : H.ap_nums.length = H.tab.K + 1
  ham_len : H.am_nums.length = H.tab.K + 1
  hker : checkKernelCerts H.a_den H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 = true
  hneg : checkStrictInc 0 H.tab.K H.neg_ms = true
  hlo_len : H.root_lo.length = 2 * H.neg_ms.length
  hhi_len : H.root_hi.length = 2 * H.neg_ms.length
  herr_pos : 0 < H.errW_lvls.length
  herr : checkErrWLvlsGo H.tab 0 H.errW_lvls = true
  hnat_len : H.natRows.length = H.errW_lvls.length
  hnat : checkStridedNatRowsGo H.tab.rows 0 H.natRows = true
  hit_len : H.integTermsSF.length = H.tab.K
  hint : checkIntegTermsGo H.tab H.a_den H.ap_nums 0 H.integTermsSF = true
  ham0 : (if is53 then decide (0 ≤ H.am_nums.getD 0 0) else (H.am_nums.getD 0 0 == 0)) = true
  hsigns : checkModeSignsGo is53 H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K = true
  hbase : (4 * (H.a_den : Int) - H.am_nums.getD 0 0) * (SF : Int) +
      8 * (H.a_den : Int) * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K ≤
      8 * (H.a_den : Int) * H.baseSF

theorem checkHeaderCore_facts (is53 : Bool) (H : CertHeader) (hH : checkHeaderCore is53 H = true) :
    HeaderFacts is53 H := by
  unfold checkHeaderCore at hH
  dsimp only at hH
  have p16 := (Bool.and_eq_true _ _).mp hH
  have p15 := (Bool.and_eq_true _ _).mp p16.1
  have p14 := (Bool.and_eq_true _ _).mp p15.1
  have p13 := (Bool.and_eq_true _ _).mp p14.1
  have p12 := (Bool.and_eq_true _ _).mp p13.1
  have p11 := (Bool.and_eq_true _ _).mp p12.1
  have p10 := (Bool.and_eq_true _ _).mp p11.1
  have p9 := (Bool.and_eq_true _ _).mp p10.1
  have p8 := (Bool.and_eq_true _ _).mp p9.1
  have p7 := (Bool.and_eq_true _ _).mp p8.1
  have p6 := (Bool.and_eq_true _ _).mp p7.1
  have p5 := (Bool.and_eq_true _ _).mp p6.1
  have p4 := (Bool.and_eq_true _ _).mp p5.1
  have p3 := (Bool.and_eq_true _ _).mp p4.1
  have p2 := (Bool.and_eq_true _ _).mp p3.1
  have p1 := (Bool.and_eq_true _ _).mp p2.1
  exact {
    htab := p1.1
    hden := decide_eq_true_eq.mp p1.2
    hap_len := beq_iff_eq.mp p2.2
    ham_len := beq_iff_eq.mp p3.2
    hker := p4.2
    hneg := p5.2
    hlo_len := beq_iff_eq.mp p6.2
    hhi_len := beq_iff_eq.mp p7.2
    herr_pos := decide_eq_true_eq.mp p8.2
    herr := p9.2
    hnat_len := beq_iff_eq.mp p10.2
    hnat := p11.2
    hit_len := beq_iff_eq.mp p12.2
    hint := p13.2
    ham0 := p14.2
    hsigns := p15.2
    hbase := decide_eq_true_eq.mp p16.2
  }

theorem checkHeaderCore_tab (is53 : Bool) (H : CertHeader) (hH : checkHeaderCore is53 H = true) :
    checkTrigTable H.tab = true := (checkHeaderCore_facts is53 H hH).htab

theorem checkHeaderCore_den (is53 : Bool) (H : CertHeader) (hH : checkHeaderCore is53 H = true) :
    0 < H.a_den := (checkHeaderCore_facts is53 H hH).hden

theorem checkHeaderCore_twq (is53 : Bool) (H : CertHeader) (hH : checkHeaderCore is53 H = true) :
    0 < H.tab.tw_q := checkTrigTable_twq H.tab (checkHeaderCore_tab is53 H hH)

/-- Master Fourier reduction for `ALL`: directly reduces `E34OE.distinctSumCount n π`
    to the exact finite-`n` Fourier quadratic form in `G_m^+(π)` (ZERO `AnalyticBridge`). -/
theorem kernel_to_fourier_all (H : CertHeader) (hH : checkHeaderAll H = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_ker : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      Q.ofNat (distinctSumCount n π) ≤q
        Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
        Q.ofNat (C_ker * n) := by
  intro hq hden tw_sub
  have hf := checkHeaderCore_facts false H hH
  have htab_ok := hf.htab
  have hap_len := hf.hap_len
  have ham_len := hf.ham_len
  have hker_ok := hf.hker
  have hint_ok := hf.hint
  have ham0 : H.am_nums.getD 0 0 = 0 := by have h := hf.ham0; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h
  have hsigns := hf.hsigns
  have hbase := hf.hbase
  have htab := checkTrigTable_sound H.tab htab_ok
  have htwp : 0 < H.tab.tw_p := htab.2.2.1
  have hker := checkKernelCerts_sound H.a_den hden H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hker_ok
  have hint := checkIntegTermsGo_sound H.tab htab_ok H.a_den hden H.ap_nums 0 H.integTermsSF hint_ok
  have hms := checkModeSignsGo_sound false H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hsigns
  -- Build uniform O(1) linear constant C_q independent of n and π
  let C_int_sum : Q := Q.sumRange (fun i =>
    let m := i + 1
    let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
    let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
    have hdm_pos : 0 < den_m.p := by
      simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
      have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
      exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
    let δ_int_m : Q := Q.divPos
      (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
      den_m hdm_pos
    let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
      Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
    Q.abs (qOfScaled (H.ap_nums.getD m 0) H.a_den hden) * (C_int_m + Q.one)) H.tab.K
  let C_q : Q := Q.one + C_int_sum
  obtain ⟨C_ker, hCker⟩ := q_exists_nat_bound C_q
  refine ⟨C_ker, fun n π hp hn => ?_⟩
  intro T B hB zh Gp_re Gp_im
  have h2T := perm_total_eq n π hp
  have hprops := N0_tab_props H.tab htab_ok n T hn h2T
  obtain ⟨_, hB_lo, hB_hi, hsmall, _, _⟩ := hprops
  have hn_pos : 0 < n := by unfold N0_tab at hn; omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu_zh hu_zh) (Q.one_mul _))
  let Λ : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
  have hΛ_bd := hker.2 (zh * zh) hu_zn
  have hind := indicator_to_kernel_bound n π hp Λ (fun s _ _ => (hΛ_bd s).1) (fun s _ _ => (hΛ_bd s).2)
  -- Since all am_m = 0, Λ(s) ≈ ∑_{m=0}^K (ap_m / a_den) * Re((zh*zh)^(m*s))!
  have hΛ_eq : ∀ s, Λ s ≈ Q.sumRange (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re) (H.tab.K + 1) := by
    intro s
    have hsp := parityKernel_eq_split H.a_den hden H.ap_nums H.am_nums hker.1 (zh * zh) s
    rw [hap_len] at hsp
    have ham_zero : Q.sumRange (fun m =>
        Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1) ≈ Q.zero := by
      refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) (H.tab.K + 1) fun m hm => ?_)
        (Q.eq_trans (Q.sumRange_const Q.zero (H.tab.K + 1)) (Q.mul_zero _))
      have hm0 : H.am_nums.getD m 0 = 0 := by
        cases m with
        | zero => exact ham0
        | succ i =>
          have := hms i (by omega); simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at this
          exact this.1
      rw [hm0]
      simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.ofNat, Q.zero, Q.mul, Q.eq, Int.zero_mul]
    have hfirst : Q.sumRange (fun m =>
        Q.divPos (Q.ofInt (H.ap_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1) ≈
        Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re) (H.tab.K + 1) := by
      apply Q.sumRange_eq; intro m _
      apply Q.mul_eq_mul _ (Q.eq_refl _)
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.ofNat, Q.mul, Q.eq]
      have ha_nat : ((H.a_den : Int).toNat : Int) = (H.a_den : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [ha_nat]; grind
    exact Q.eq_trans hsp (Q.eq_trans (Q.add_eq_add hfirst (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) ham_zero) (Q.mul_zero _))) (Q.add_zero _))
  -- Expand single sum and pair sum by mode m = 0 and m = 1..K (m = 0 cancels EXACTLY!)
  have hsingle : Q.sumRange (fun s => Λ (s + 1)) T ≈
      qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
      Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
        (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
    have h1 := Q.sumRange_eq (fun s => Λ (s + 1))
      (fun s => Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) (H.tab.K + 1))
      T (fun s _ => hΛ_eq (s + 1))
    have h2 := Q.sumRange_swap (fun s m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) T (H.tab.K + 1)
    have h3 := Q.sumRange_shift (fun m => Q.sumRange (fun s => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) T) H.tab.K
    have hm0 : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T := by
      have ha : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
          Q.sumRange (fun _ => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden) T := by
        apply Q.sumRange_eq; intro s _
        simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_one _
      exact Q.eq_trans ha (Q.eq_trans (Q.sumRange_const _ T) (Q.mul_comm _ _))
    have hrest : Q.sumRange (fun i => Q.sumRange (fun s => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re) T) H.tab.K ≈
        Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      exact Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl _) (sumRange_pow_re_eq_sumPow (zh * zh) (i + 1) T))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 (Q.add_eq_add hm0 hrest)))
  have hpair : pairSumQ n (rangeSum π 0) Λ ≈
      qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
      Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    unfold pairSumQ
    have h1 : Q.sumRange (fun i => Q.sumRange (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n ≈
        Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
      have ha : Q.sumRange (fun i => Q.sumRange (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n ≈
          Q.sumRange (fun i => Q.sumRange (fun m => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) (H.tab.K + 1)) n := by
        apply Q.sumRange_eq; intro i _
        have hinner := Q.sumRange_eq (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))
          (fun d => Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (H.tab.K + 1))
          (n - i) (fun d _ => hΛ_eq _)
        exact Q.eq_trans hinner (Q.sumRange_swap _ (n - i) (H.tab.K + 1))
      have hb := Q.sumRange_swap (fun i m => Q.sumRange (fun d =>
        qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
        (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) n (H.tab.K + 1)
      have hc : Q.sumRange (fun m => Q.sumRange (fun i => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) n) (H.tab.K + 1) ≈
          Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
        apply Q.sumRange_eq; intro m _
        have h2 := Q.sumRange_eq (fun i => Q.sumRange (fun d =>
              qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
              (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i))
            (fun i => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
              Q.sumRange (fun d => (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i))
            n (fun i _ => Q.sumRange_mul_left _ _ (n - i))
        exact Q.eq_trans h2 (Q.sumRange_mul_left _ _ n)
      exact Q.eq_trans ha (Q.eq_trans hb hc)
    have hsh := Q.sumRange_shift (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
      pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) H.tab.K
    have hm0 : qOfScaled (H.ap_nums.getD 0 0) H.a_den hden *
        pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T := by
      apply Q.mul_eq_mul (Q.eq_refl _)
      refine Q.eq_trans ?_ (pairSumQ_const_one n T (rangeSum π 0) h2T)
      unfold pairSumQ; apply Q.sumRange_eq; intro i _; apply Q.sumRange_eq; intro d _
      simp only [Nat.zero_mul, pow, QC.one]; exact Q.eq_refl _
    have hrest : Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re)) H.tab.K ≈
        Q.sumRange (fun i =>
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have hf := (fourier_pair_factor zh hu_zh T (i + 1) (rangeSum π 0) (rangeSum_mono π 0) (fun _ => Q.one) n).2
      have hps : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.sumRange (fun i0 => Q.sumRange (fun d =>
            Q.one * Q.one * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
        unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
        exact (Q.eq_trans (Q.mul_eq_mul (Q.one_mul Q.one) (Q.eq_refl _)) (Q.one_mul _)).symm
      have hC : Q.sumRange (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re) (n + 1) ≈ Gp_re (i + 1) :=
        Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.one_mul _)
      have hS : Q.sumRange (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im) (n + 1) ≈ Gp_im (i + 1) :=
        Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.one_mul _)
      have hdiag : Q.sumRange (fun _ => Q.one * Q.one) (n + 1) ≈ Q.ofNat (n + 1) :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.one) (n + 1) (fun _ _ => Q.one_mul Q.one))
          (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _))
      have h2p : Q.ofInt 2 * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1) :=
        Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps)
          (Q.eq_trans hf (Q.sub_eq_sub (Q.add_eq_add (Q.mul_eq_mul hC hC) (Q.mul_eq_mul hS hS)) hdiag))
      have ha2 : qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden ≈
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) * Q.ofInt 2 := by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl
        rw [h2']; grind
      exact Q.eq_trans (Q.mul_eq_mul ha2 (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2p))
    exact Q.eq_trans h1 (Q.eq_trans hsh (Q.add_eq_add hm0 hrest))
  -- Now bound each mode `i < K` using `geomSum_approx` + `checkIntegTermsGo_sound`!
  have hmodes : Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K ≤q
      Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
      Q.sumRange (fun i =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
      Q.ofNat n * C_int_sum := by
    have hpw : ∀ i, i < H.tab.K →
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) ≤q
        Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
        (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) +
        Q.ofNat n * (Q.abs (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) * (
          (let m := i + 1
           let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
           let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
           have hdm_pos : 0 < den_m.p := by
             simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
             have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
               Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
             exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
           let δ_int_m : Q := Q.divPos
             (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
             den_m hdm_pos
           Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
             Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos) + Q.one)) := by
      intro i hi
      let m := i + 1
      have hgeom := geomSum_approx H.tab htab_ok n T B m hn_pos h2T hB hB_lo hB_hi (by omega) (by omega) (hsmall m (by omega))
      have hit := hint.2 i (by omega)
      simp only [Nat.zero_add] at hit
      let apQ := qOfScaled (H.ap_nums.getD m 0) H.a_den hden
      let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
      let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
      have hdm_pos : 0 < den_m.p := by
        simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
        have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
        exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
      let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hdm_pos
      let δ_int_m : Q := Q.divPos
        (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
        den_m hdm_pos
      let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
        Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
      -- Bound apQ * (sumPow ...).re ≤ n^2 * (apQ * I_m + |apQ| * δ_int_m) + n * |apQ| * C_int_m
      have hpart1 : apQ * (sumPow (pow (zh * zh) m) T).re ≤q
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos + Q.ofNat n * (Q.abs apQ * C_int_m) := by
        have hdiff_le : apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m) ≤q
            Q.abs apQ * (Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m) := by
          have h1 := Q.le_of_le_of_eq (Q.le_abs_self (apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m))) (Q.abs_mul _ _)
          exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg apQ) hgeom)
        have hadd := Q.add_le_add (Q.le_refl (apQ * (Q.ofNat (n * n) * I_m))) hdiff_le
        have hL := q_part1_L apQ (Q.ofNat (n * n)) I_m (sumPow (pow (zh * zh) m) T).re
        have hR := q_part1_R apQ (Q.abs apQ) (Q.ofNat (n * n)) (Q.ofNat n) I_m δ_int_m C_int_m
        have hit_m := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hit
        exact Q.le_trans (Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)) (Q.add_le_add hit_m (Q.le_refl _))
      -- Bound (apQ / 2) * (n + 1) ≤ n * |apQ|
      have hpart2 : Q.divPos apQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * (Q.abs apQ * Q.one) := by
        have h1 : Q.divPos apQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q
            Q.divPos (Q.abs apQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) := by
          have ha1 := Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n + 1))
            (Q.divPos_le_divPos_of_le (c := Q.ofInt 2) (by decide) (Q.le_abs_self apQ))
          have ha2 := Q.mul_le_mul_of_nonneg_left
            (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) (Q.abs_nonneg apQ))
            (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
          exact Q.le_trans ha1 ha2
        have h2 : Q.divPos (Q.abs apQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * (Q.abs apQ * Q.one) := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl
          rw [h2']; push_cast; grind
        exact Q.le_of_le_of_eq h1 h2
      have hcomb := Q.add_le_add (Q.add_le_add hpart1 (Q.le_refl (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m)))) hpart2
      have hL := q_all_mode_L (apQ * (sumPow (pow (zh * zh) m) T).re) (Q.divPos apQ (Q.ofInt 2) (by decide))
        (Gp_re m * Gp_re m + Gp_im m * Gp_im m) (Q.ofNat (n + 1))
      have hR := q_all_mode_R (Q.ofNat (n * n)) (qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) (Q.ofNat n)
        (Q.abs apQ) C_int_m (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m))
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR)
    have hsum := Q.sumRange_add_le _ _ H.tab.K hpw
    have hR : Q.sumRange (fun i =>
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
          (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) +
          Q.ofNat n * (Q.abs (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) * (
            (let m := i + 1
             let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
             let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
             have hdm_pos : 0 < den_m.p := by
               simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
               have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
                 Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
               exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
             let δ_int_m : Q := Q.divPos
               (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
               den_m hdm_pos
             Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
               Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos) + Q.one))) H.tab.K ≈
        Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
        Q.ofNat n * C_int_sum := by
      exact Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
        (Q.add_eq_add (Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
          (Q.add_eq_add (Q.sumRange_mul_left _ _ H.tab.K) (Q.eq_refl _)))
          (Q.sumRange_mul_left _ _ H.tab.K))
    exact Q.le_of_le_of_eq hsum hR
  -- Combine T = n^2/2 + n/2 ≤ n^2 * (1/2) + n * 1, baseSF check, and C_ker!
  have hT_bd : Q.ofNat T ≤q Q.ofNat (n * n) * ⟨1, 2, by decide⟩ + Q.ofNat n * Q.one := by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.mul, Q.le]
    have hnn1 : 2 * T = n * n + n := by rw [h2T, Nat.mul_add, Nat.mul_one]
    have : ((2 * T : Nat) : Int) = ((n * n + n : Nat) : Int) := by exact_mod_cast hnn1
    push_cast at this ⊢; omega
  have hbase_q : ⟨1, 2, by decide⟩ + Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≤q
      qOfScaled H.baseSF SF SF_pos := by
    have hs := (sumInt_eq_sumRange (fun i => H.integTermsSF.getD i 0) SF SF_pos H.tab.K).symm
    refine Q.le_of_eq_of_le (Q.add_eq_add (Q.eq_refl _) hs) ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.le]
    rw [ham0] at hbase
    have had : (0 : Int) < (H.a_den : Int) := by omega
    have h4 : (4 * (H.a_den : Int)) * ((SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K) ≤
        (4 * (H.a_den : Int)) * (2 * H.baseSF) := by grind
    have hle2 : (SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K ≤ 2 * H.baseSF := by
      by_cases hlt : 2 * H.baseSF < (SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K
      · have := Int.mul_lt_mul_of_pos_left hlt (by omega : (0 : Int) < 4 * (H.a_den : Int)); omega
      · omega
    have hsf : (0 : Int) ≤ (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hle2 hsf
    push_cast at hm ⊢; grind
  have hbase_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbase_q
  have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_ker * n) := by
    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hCker
    exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
  -- Final assembly from hind, hsingle, hpair, hmodes, hT_bd, hbase_n2, hC_step!
  have hrhs_eq : Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ ≈
      Q.ofNat T + Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    have hsub := Q.sub_eq_sub (Q.add_eq_add (Q.eq_refl (Q.ofNat T)) hsingle) hpair
    have hcancel := q_cancel_1 (Q.ofNat T) (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T)
      (Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K)
      (Q.sumRange (fun i => Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K)
    exact Q.eq_trans hsub (Q.eq_trans hcancel (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_sub_fn _ _ H.tab.K).symm))
  have hstep1 := Q.le_trans (Q.le_of_le_of_eq hind hrhs_eq) (Q.add_le_add hT_bd hmodes)
  have hre := q_rearr_all (Q.ofNat (n * n)) (Q.ofNat n) ⟨1, 2, by decide⟩
    (Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K)
    (Q.sumRange (fun i => -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
      (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K)
    Q.one C_int_sum
  exact Q.le_trans (Q.le_of_le_of_eq hstep1 hre)
    (Q.add_le_add (Q.add_le_add hbase_n2 (Q.le_refl _)) hC_step)

/-- Master Fourier reduction for `5:3` (`FixedParity`): directly reduces `E34OE.distinctSumCount n π`
    to the exact finite-`n` Fourier quadratic form in `(G_m^+(π), G_m^-(π))` (ZERO `AnalyticBridge`). -/
theorem kernel_to_fourier_53 (H : CertHeader) (hH : checkHeader53 H = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let hden : 0 < H.a_den := checkHeaderCore_den true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_ker : Nat, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hc : c < 2)
      (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c)
      (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      Q.ofNat (distinctSumCount n π) ≤q
        Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
        Q.ofNat (C_ker * n) := by
  intro hq hden tw_sub
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  have hap_len := hf.hap_len
  have ham_len := hf.ham_len
  have hker_ok := hf.hker
  have hint_ok := hf.hint
  have ham0 : 0 ≤ H.am_nums.getD 0 0 := by have h := hf.ham0; simp only [↓reduceIte, decide_eq_true_eq] at h; exact h
  have hbase := hf.hbase
  have htab := checkTrigTable_sound H.tab htab_ok
  have htwp : 0 < H.tab.tw_p := htab.2.2.1
  have hker := checkKernelCerts_sound H.a_den hden H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hker_ok
  have hint := checkIntegTermsGo_sound H.tab htab_ok H.a_den hden H.ap_nums 0 H.integTermsSF hint_ok
  -- Uniform O(1) linear constant C_q independent of n, c, π
  let per_mode_C : Nat → Q := fun i =>
    let m := i + 1
    let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
    let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
    have hdm_pos : 0 < den_m.p := by
      simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
      have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
      exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
    let δ_int_m : Q := Q.divPos
      (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
      den_m hdm_pos
    let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
      Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
    Q.abs (qOfScaled (H.ap_nums.getD m 0) H.a_den hden) * (C_int_m + Q.one) +
    Q.abs (qOfScaled (H.am_nums.getD m 0) H.a_den hden) * Q.ofInt 3
  let C_int_sum : Q := Q.sumRange per_mode_C H.tab.K
  let C_q : Q := Q.one + Q.ofInt 4 * Q.abs (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) + C_int_sum
  obtain ⟨C_ker, hCker⟩ := q_exists_nat_bound C_q
  refine ⟨C_ker, fun n c π hp hc hfix hn => ?_⟩
  intro T B hB zh Gp_re Gp_im Gm_re Gm_im
  have h2T := perm_total_eq n π hp
  have hprops := N0_tab_props H.tab htab_ok n T hn h2T
  obtain ⟨_, hB_lo, hB_hi, hsmall, _, _⟩ := hprops
  have hn_pos : 0 < n := by unfold N0_tab at hn; omega
  have hn5 : 5 ≤ n := by
    unfold N0_tab at hn
    have h1 : 1 ≤ H.tab.S := two_pow_pos H.tab.kS
    have h2 : 1 ≤ H.tab.N := two_pow_pos H.tab.kN
    have h3 : 1 ≤ H.tab.K := htab.1
    have h4 : 1 ≤ H.tab.tw_p := htab.2.2.1
    have h5 : 2 ≤ 2 * H.tab.S * H.tab.N := by
      have hs : 2 ≤ 2 * H.tab.S := by omega
      have := Nat.mul_le_mul hs h2; omega
    have h6 : 21 ≤ 20 * H.tab.K * H.tab.tw_p + 1 := by
      have hk : 20 ≤ 20 * H.tab.K := by omega
      have := Nat.mul_le_mul hk h4; omega
    have h7 := Nat.mul_le_mul h5 h6
    omega
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu_zh hu_zh) (Q.one_mul _))
  let Λ : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
  have hΛ_bd := hker.2 (zh * zh) hu_zn
  have hind := indicator_to_kernel_bound n π hp Λ (fun s _ _ => (hΛ_bd s).1) (fun s _ _ => (hΛ_bd s).2)
  have hΛ_eq : ∀ s, Λ s ≈ Q.sumRange (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign s * (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
    intro s
    have hsp := parityKernel_eq_split H.a_den hden H.ap_nums H.am_nums hker.1 (zh * zh) s
    rw [hap_len] at hsp
    have hmul_ps := (Q.sumRange_mul_left (paritySign s)
      (fun m => Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1)).symm
    have hcomb := Q.sumRange_add
      (fun m => Q.divPos (Q.ofInt (H.ap_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re)
      (fun m => paritySign s * (Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re))
      (H.tab.K + 1)
    refine Q.eq_trans hsp (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hmul_ps) (Q.eq_trans hcomb.symm ?_))
    apply Q.sumRange_eq; intro m _
    have hdiv : ∀ v : Int, Q.divPos (Q.ofInt v) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) ≈ qOfScaled v H.a_den hden := fun v => by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.ofNat, Q.mul, Q.eq]
      have ha_nat : ((H.a_den : Int).toNat : Int) = (H.a_den : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [ha_nat]; grind
    have h1 := Q.mul_eq_mul (hdiv (H.ap_nums.getD m 0)) (Q.eq_refl ((pow (zh * zh) (m * s)).re))
    have h2 : paritySign s * (Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re) ≈
        qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign s * (pow (zh * zh) (m * s)).re) := by
      have ha := Q.mul_eq_mul (Q.eq_refl (paritySign s)) (Q.mul_eq_mul (hdiv (H.am_nums.getD m 0)) (Q.eq_refl ((pow (zh * zh) (m * s)).re)))
      refine Q.eq_trans ha ?_; simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact Q.add_eq_add h1 h2
  -- Expand single sum and pair sum by mode m = 0 and m = 1..K
  have hsingle : Q.sumRange (fun s => Λ (s + 1)) T ≈
      (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
       qOfScaled (H.am_nums.getD 0 0) H.a_den hden * Q.sumRange (fun s => paritySign (s + 1)) T) +
      Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
        qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
    have h1 := Q.sumRange_eq (fun s => Λ (s + 1)) _ T (fun s _ => hΛ_eq (s + 1))
    have h2 := Q.sumRange_swap (fun s m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) (m * (s + 1))).re)) T (H.tab.K + 1)
    have hm0 : Q.sumRange (fun s =>
          qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re +
          qOfScaled (H.am_nums.getD 0 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
        qOfScaled (H.am_nums.getD 0 0) H.a_den hden * Q.sumRange (fun s => paritySign (s + 1)) T := by
      have ha := Q.sumRange_add
        (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re)
        (fun s => qOfScaled (H.am_nums.getD 0 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T
      have hb : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
          qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden) T (fun _ _ => by simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_one _))
          (Q.eq_trans (Q.sumRange_const _ T) (Q.mul_comm _ _))
      have hc : Q.sumRange (fun s => qOfScaled (H.am_nums.getD 0 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T ≈
          qOfScaled (H.am_nums.getD 0 0) H.a_den hden * Q.sumRange (fun s => paritySign (s + 1)) T :=
        Q.eq_trans (Q.sumRange_eq _ (fun s => qOfScaled (H.am_nums.getD 0 0) H.a_den hden * paritySign (s + 1)) T
          (fun _ _ => by simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_eq_mul (Q.eq_refl _) (Q.mul_one _)))
          (Q.sumRange_mul_left _ _ T)
      exact Q.eq_trans ha (Q.add_eq_add hb hc)
    have hrest : Q.sumRange (fun i => Q.sumRange (fun s =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) ((i + 1) * (s + 1))).re)) T) H.tab.K ≈
        Q.sumRange (fun i =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have ha := Q.sumRange_add
        (fun s => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re)
        (fun s => qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) ((i + 1) * (s + 1))).re)) T
      have hb := Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden)) (sumRange_pow_re_eq_sumPow (zh * zh) (i + 1) T))
      have hc := Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden)) (sumRange_alt_pow_re_eq_sumAltPow (zh * zh) (i + 1) T))
      exact Q.eq_trans ha (Q.add_eq_add hb hc)
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.sumRange_shift _ H.tab.K) (Q.add_eq_add hm0 hrest)))
  -- Pair sum with `σ_m(j) = paritySign (1 - c) * paritySign (rangeSum π 0 j)`
  let σ : Nat → Q := fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)
  have hσ_sq : ∀ j, σ j * σ j ≈ Q.one := fun j => by
    dsimp [σ]
    have h1 : (paritySign (1 - c) * paritySign (rangeSum π 0 j)) * (paritySign (1 - c) * paritySign (rangeSum π 0 j)) ≈
        (paritySign (1 - c) * paritySign (1 - c)) * (paritySign (rangeSum π 0 j) * paritySign (rangeSum π 0 j)) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have hps2 : ∀ k, paritySign k * paritySign k ≈ Q.one := fun k => by
      unfold paritySign; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp only [hk, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
        (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul (hps2 _) (hps2 _)) (Q.one_mul _))
  have hσ_pair : ∀ i d, σ i * σ (i + d + 1) ≈ paritySign (rangeSum π 0 (i + d + 1) - rangeSum π 0 i) := fun i d => by
    dsimp [σ]
    have h1 : (paritySign (1 - c) * paritySign (rangeSum π 0 i)) * (paritySign (1 - c) * paritySign (rangeSum π 0 (i + d + 1))) ≈
        (paritySign (1 - c) * paritySign (1 - c)) * (paritySign (rangeSum π 0 i) * paritySign (rangeSum π 0 (i + d + 1))) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have hps2 : paritySign (1 - c) * paritySign (1 - c) ≈ Q.one := by
      unfold paritySign; rcases Nat.mod_two_eq_zero_or_one (1 - c) with hk | hk <;>
        simp only [hk, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
        (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
    have hsub := paritySign_sub (rangeSum π 0 i) (rangeSum π 0 (i + d + 1)) (rangeSum_mono π 0 i (i + d + 1) (by omega))
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul hps2 hsub) (Q.one_mul _))
  let G0_m : Q := Q.sumRange (fun j => σ j) (n + 1)
  have hpair : pairSumQ n (rangeSum π 0) Λ ≈
      (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
       Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1))) +
      Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
        Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    have hfactor_mode : ∀ (m : Nat) (am : Int) (wt : Nat → Q),
        (∀ j, wt j * wt j ≈ Q.one) →
        Q.ofInt 2 * Q.sumRange (fun i0 => Q.sumRange (fun d =>
          wt i0 * wt (i0 + d + 1) * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n ≈
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1) *
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1) +
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1) *
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1) - Q.ofNat (n + 1) := by
      intro m _ wt hwt
      have hf := (fourier_pair_factor zh hu_zh T m (rangeSum π 0) (rangeSum_mono π 0) wt n).2
      have hdiag : Q.sumRange (fun j => wt j * wt j) (n + 1) ≈ Q.ofNat (n + 1) :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.one) (n + 1) (fun j _ => hwt j))
          (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _))
      exact Q.eq_trans hf (Q.sub_eq_sub (Q.eq_refl _) hdiag)
    -- Swap sums over (i, d) and m
    unfold pairSumQ
    have h1 : Q.sumRange (fun i0 => Q.sumRange (fun d => Λ (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0)) (n - i0)) n ≈
        Q.sumRange (fun m =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re) +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
      have ha : Q.sumRange (fun i0 => Q.sumRange (fun d => Λ (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0)) (n - i0)) n ≈
          Q.sumRange (fun i0 => Q.sumRange (fun m => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
            qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
              (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0)) (H.tab.K + 1)) n := by
        apply Q.sumRange_eq; intro i0 _
        exact Q.eq_trans (Q.sumRange_eq _ _ (n - i0) (fun d _ => hΛ_eq _)) (Q.sumRange_swap _ (n - i0) (H.tab.K + 1))
      have hb := Q.sumRange_swap (fun i0 m => Q.sumRange (fun d =>
        qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
        qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
          (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0)) n (H.tab.K + 1)
      refine Q.eq_trans ha (Q.eq_trans hb (Q.sumRange_eq _ _ (H.tab.K + 1) fun m _ => ?_))
      have hsp1 := Q.sumRange_eq
        (fun i0 => Q.sumRange (fun d =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
            (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0))
        (fun i0 =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden * Q.sumRange (fun d => (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0) +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden * Q.sumRange (fun d => paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
            (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0))
        n (fun i0 _ => Q.eq_trans (Q.sumRange_add _ _ (n - i0))
          (Q.add_eq_add (Q.sumRange_mul_left _ _ (n - i0)) (Q.sumRange_mul_left _ _ (n - i0))))
      exact Q.eq_trans hsp1 (Q.eq_trans (Q.sumRange_add _ _ n)
        (Q.add_eq_add (Q.sumRange_mul_left _ _ n) (Q.sumRange_mul_left _ _ n)))
    have hsh := Q.sumRange_shift (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
        pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re) +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden *
        pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (m * s)).re)) H.tab.K
    have hm0 : qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) +
        qOfScaled (H.am_nums.getD 0 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
        Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) := by
      have hp0 : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) ≈ Q.ofNat T := by
        refine Q.eq_trans ?_ (pairSumQ_const_one n T (rangeSum π 0) h2T)
        unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
        simp only [Nat.zero_mul, pow, QC.one]; exact Q.eq_refl _
      have hm0' : qOfScaled (H.am_nums.getD 0 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
          Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              σ i0 * σ (i0 + d + 1) * (pow (zh * zh) (0 * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact Q.mul_eq_mul (hσ_pair i0 d).symm (Q.eq_refl _)
        have hf0 := hfactor_mode 0 0 σ hσ_sq
        have hre0 : Q.sumRange (fun j => σ j * (zetaPhase zh T 0 (rangeSum π 0 j)).re) (n + 1) ≈ G0_m :=
          Q.sumRange_eq _ _ (n + 1) (fun j _ => by unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.mul_one _)
        have him0 : Q.sumRange (fun j => σ j * (zetaPhase zh T 0 (rangeSum π 0 j)).im) (n + 1) ≈ Q.zero :=
          Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) (n + 1) (fun j _ => by
            unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.mul_zero _))
            (Q.eq_trans (Q.sumRange_const Q.zero (n + 1)) (Q.mul_zero _))
        have h2m : Q.ofInt 2 * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
            G0_m * G0_m - Q.ofNat (n + 1) := by
          refine Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps) (Q.eq_trans hf0 (Q.sub_eq_sub ?_ (Q.eq_refl _)))
          exact Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul hre0 hre0) (Q.eq_trans (Q.mul_eq_mul him0 him0) (Q.zero_mul _))) (Q.add_zero _)
        have ha2 : qOfScaled (H.am_nums.getD 0 0) H.a_den hden ≈
            Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 2) (by decide) * Q.ofInt 2 := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.mul_eq_mul ha2 (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2m))
      exact Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hp0) hm0'
    have hrest : Q.sumRange (fun i =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re)) H.tab.K ≈
        Q.sumRange (fun i =>
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
          Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have ha2 : ∀ v : Int, qOfScaled v H.a_den hden ≈ Q.divPos (qOfScaled v H.a_den hden) (Q.ofInt 2) (by decide) * Q.ofInt 2 := fun v => by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
      have hplus : qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              Q.one * Q.one * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact (Q.eq_trans (Q.mul_eq_mul (Q.one_mul Q.one) (Q.eq_refl _)) (Q.one_mul _)).symm
        have hf := hfactor_mode (i + 1) 0 (fun _ => Q.one) (fun _ => Q.one_mul Q.one)
        have hC := Q.sumRange_eq (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re)
          (fun j => (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re) (n + 1) (fun _ _ => Q.one_mul _)
        have hS := Q.sumRange_eq (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im)
          (fun j => (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im) (n + 1) (fun _ _ => Q.one_mul _)
        have h2p := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps)
          (Q.eq_trans hf (Q.sub_eq_sub (Q.add_eq_add (Q.mul_eq_mul hC hC) (Q.mul_eq_mul hS hS)) (Q.eq_refl _)))
        exact Q.eq_trans (Q.mul_eq_mul (ha2 _) (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2p))
      have hminus : qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              σ i0 * σ (i0 + d + 1) * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact Q.mul_eq_mul (hσ_pair i0 d).symm (Q.eq_refl _)
        have hf := hfactor_mode (i + 1) 0 σ hσ_sq
        have h2m := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps) hf
        exact Q.eq_trans (Q.mul_eq_mul (ha2 _) (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2m))
      exact Q.add_eq_add hplus hminus
    exact Q.eq_trans h1 (Q.eq_trans hsh (Q.add_eq_add hm0 hrest))
  -- Bound m = 0 am_0 contribution using fixed_parity_m0_cancel + perm_even_count!
  let am0Q := qOfScaled (H.am_nums.getD 0 0) H.a_den hden
  have ham0_nn : Q.zero ≤q am0Q := by simp only [am0Q, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
  have hm0_bd : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
      Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) ≤q
      Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by
    have hm0_c := fixed_parity_m0_cancel n c π hc hfix
    rw [perm_even_count n π hp] at hm0_c
    have hlo : Q.ofNat (n / 2) - Q.ofInt 2 ≤q G0_m := by
      have h1 := (Q.abs_le_iff.mp hm0_c).1
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.le] at h1 ⊢; grind
    have h2G : Q.ofNat (n - 5) ≤q Q.ofInt 2 * G0_m := by
      have h1 : Q.ofNat (n - 5) ≤q Q.ofInt 2 * (Q.ofNat (n / 2) - Q.ofInt 2) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
        omega
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide) hlo)
    have hG_sq : Q.ofNat (n * n) - Q.ofNat (10 * n) ≤q Q.ofInt 4 * (G0_m * G0_m) := by
      have hnn_n5 : Q.zero ≤q Q.ofNat (n - 5) := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
      have hsq1 : Q.ofNat (n - 5) * Q.ofNat (n - 5) ≤q (Q.ofInt 2 * G0_m) * (Q.ofInt 2 * G0_m) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn_n5 h2G)
          (Q.mul_le_mul_of_nonneg_left (Q.le_trans hnn_n5 h2G) h2G)
      have hsq2 : Q.ofNat (n * n) - Q.ofNat (10 * n) ≤q Q.ofNat (n - 5) * Q.ofNat (n - 5) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
        have hsub : ((n - 5 : Nat) : Int) = (n : Int) - 5 := by omega
        push_cast; rw [hsub]; grind
      have h4 : (Q.ofInt 2 * G0_m) * (Q.ofInt 2 * G0_m) ≈ Q.ofInt 4 * (G0_m * G0_m) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_trans hsq2 (Q.le_of_le_of_eq hsq1 h4)
    have h1 : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T ≤q Q.ofNat n * Q.abs am0Q := by
      have ha := Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg am0Q) (abs_sumAltOne_le_one T))
      have hb : Q.abs am0Q * Q.one ≤q Q.ofNat n * Q.abs am0Q :=
        Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg am0Q) (by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega))
      exact Q.le_trans ha hb
    have h2 : Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * Q.abs am0Q := by
      have ha := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) ham0_nn)
        (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
      have hb : Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * Q.abs am0Q := by
        have hab := Q.abs_of_nonneg ham0_nn
        refine Q.eq_trans ?_ (Q.mul_eq_mul (Q.eq_refl _) hab.symm)
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
      exact Q.le_of_le_of_eq ha hb
    have h3 : -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) ≤q
        Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) := by
      have hmul := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 8) (by decide) ham0_nn) hG_sq
      have hneg := Q.neg_le_neg hmul
      have hL : -(Q.divPos am0Q (Q.ofInt 8) (by decide) * (Q.ofInt 4 * (G0_m * G0_m))) ≈
          -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) := by
        simp only [Q.divPos, Q.invPos, Q.neg_def, Q.mul_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; have h8' : Int.toNat 8 = 8 := rfl
        rw [h2', h8']; grind
      have hR : -(Q.divPos am0Q (Q.ofInt 8) (by decide) * (Q.ofNat (n * n) - Q.ofNat (10 * n))) ≤q
          Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) := by
        have h10 : Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (10 * n) ≤q Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) := by
          have hab := Q.abs_of_nonneg ham0_nn
          refine Q.le_of_le_of_eq ?_ (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) hab.symm))
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.le]
          have h8' : Int.toNat 8 = 8 := rfl; rw [h8']; push_cast
          have h0p : 0 ≤ am0Q.p := by simp only [Q.zero, Q.ofInt, Q.le] at ham0_nn; omega
          have h0q : (0 : Int) ≤ (am0Q.q : Int) := Int.le_of_lt (Q.q_pos_int am0Q)
          have hpn : 0 ≤ am0Q.p * (n : Int) := Int.mul_nonneg h0p (Int.natCast_nonneg n)
          have h10_16 : 10 * (am0Q.p * (n : Int)) ≤ 16 * (am0Q.p * (n : Int)) := by omega
          have hmulq := Int.mul_le_mul_of_nonneg_right h10_16 h0q
          have hL' : am0Q.p * 1 * (10 * (n : Int)) * (1 * (1 * (am0Q.q : Int))) = 10 * (am0Q.p * (n : Int)) * (am0Q.q : Int) := by
            simp only [Int.one_mul, Int.mul_one]; ac_rfl
          have hR' : (n : Int) * (2 * am0Q.p) * ((am0Q.q : Int) * 8 * 1) = 16 * (am0Q.p * (n : Int)) * (am0Q.q : Int) := by
            simp only [Int.mul_one]
            have h16 : (16 : Int) = 2 * 8 := rfl
            rw [h16]; ac_rfl
          rw [hL', hR']; exact hmulq
        have hsp : -(Q.divPos am0Q (Q.ofInt 8) (by decide) * (Q.ofNat (n * n) - Q.ofNat (10 * n))) ≈
            Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (10 * n) :=
          (fun a x y => by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind)
            (Q.divPos am0Q (Q.ofInt 8) (by decide)) (Q.ofNat (n * n)) (Q.ofNat (10 * n))
        exact Q.le_of_eq_of_le hsp (Q.add_le_add (Q.le_refl _) h10)
      exact Q.le_of_eq_of_le hL.symm (Q.le_trans hneg hR)
    have hcomb := Q.add_le_add (Q.add_le_add h1 h2) h3
    have hL : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
        Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) ≈
        am0Q * Q.sumRange (fun s => paritySign (s + 1)) T +
        Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) +
        -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) :=
      (fun u a g v => by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind)
        (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T)
        (Q.divPos am0Q (Q.ofInt 2) (by decide)) (G0_m * G0_m) (Q.ofNat (n + 1))
    have hR' : Q.ofNat n * Q.abs am0Q + Q.ofNat n * Q.abs am0Q +
        (Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q)) ≈
        Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) + Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by
      have ha : Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) ≈ Q.ofInt 2 * (Q.ofNat n * Q.abs am0Q) := by
        simp only [Q.mul_def, Q.mul, Q.eq]; grind
      have hb : Q.ofInt 4 * (Q.ofNat n * Q.abs am0Q) ≈ Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by
        simp only [Q.mul_def, Q.mul, Q.eq]; grind
      have hc : ∀ x z : Q, x + x + (z + Q.ofInt 2 * x) ≈ z + Q.ofInt 4 * x := fun x z => by
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.add_eq_add (Q.eq_refl _) ha))
        (Q.eq_trans (hc _ _) (Q.add_eq_add (Q.eq_refl _) hb))
    exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR')
  -- Bound modes i < K (geomSum_approx for ap, altSum_approx for am)
  have hmodes : Q.sumRange (fun i =>
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)))) H.tab.K ≤q
      Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
      Q.sumRange (fun i =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
        -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
      Q.ofNat n * C_int_sum := by
    have hpw : ∀ i, i < H.tab.K →
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) ≤q
        Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
        (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
         -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) +
        Q.ofNat n * per_mode_C i := by
      intro i hi
      let m := i + 1
      have hgeom := geomSum_approx H.tab htab_ok n T B m hn_pos h2T hB hB_lo hB_hi (by omega) (by omega) (hsmall m (by omega))
      have hit := hint.2 i (by omega); simp only [Nat.zero_add] at hit
      have hmt : Q.ofNat (2 * m) * t_half ≤q ⟨1, 10, by decide⟩ := by
        simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hBn]
        have hs : ((20 * m * H.tab.tw_p : Nat) : Int) ≤ ((B * H.tab.tw_q : Nat) : Int) := by
          exact_mod_cast hsmall m (by omega)
        push_cast at hs; grind
      have halt := altSum_approx t_half ht_nn m T hmt
      let apQ := qOfScaled (H.ap_nums.getD m 0) H.a_den hden
      let amQ := qOfScaled (H.am_nums.getD m 0) H.a_den hden
      let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
      let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
      have hdm_pos : 0 < den_m.p := by
        simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
        have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
        exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
      let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hdm_pos
      let δ_int_m : Q := Q.divPos
        (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
        den_m hdm_pos
      let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
        Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
      have hpart1 : apQ * (sumPow (pow (zh * zh) m) T).re ≤q
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos + Q.ofNat n * (Q.abs apQ * C_int_m) := by
        have hdiff_le : apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m) ≤q
            Q.abs apQ * (Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m) := by
          have h1 := Q.le_of_le_of_eq (Q.le_abs_self (apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m))) (Q.abs_mul _ _)
          exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg apQ) hgeom)
        have hadd := Q.add_le_add (Q.le_refl (apQ * (Q.ofNat (n * n) * I_m))) hdiff_le
        have hL := q_part1_L apQ (Q.ofNat (n * n)) I_m (sumPow (pow (zh * zh) m) T).re
        have hR := q_part1_R apQ (Q.abs apQ) (Q.ofNat (n * n)) (Q.ofNat n) I_m δ_int_m C_int_m
        have hit_m := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hit
        exact Q.le_trans (Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)) (Q.add_le_add hit_m (Q.le_refl _))
      have hdiag_bd : ∀ aQ : Q, Q.divPos aQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * (Q.abs aQ * Q.one) := fun aQ => by
        have h1 := Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n + 1))
          (Q.divPos_le_divPos_of_le (c := Q.ofInt 2) (by decide) (Q.le_abs_self aQ))
        have h2 := Q.mul_le_mul_of_nonneg_left
          (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) (Q.abs_nonneg aQ))
          (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
        have h3 : Q.divPos (Q.abs aQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * (Q.abs aQ * Q.one) := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
      have halt_bd : amQ * (sumAltPow (pow (zh * zh) m) T).re ≤q Q.ofNat n * (Q.abs amQ * Q.ofInt 2) := by
        have h1 := Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
          (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg amQ) halt)
        have h2 : Q.abs amQ * Q.ofInt 2 ≤q Q.ofNat n * (Q.abs amQ * Q.ofInt 2) :=
          Q.le_of_eq_of_le (Q.one_mul _).symm (Q.mul_le_mul_of_nonneg_right
            (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.le]; decide) (Q.abs_nonneg amQ)))
            (by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega))
        exact Q.le_trans h1 h2
      have hcomb := Q.add_le_add (Q.add_le_add (Q.add_le_add hpart1 (hdiag_bd apQ)) (Q.add_le_add halt_bd (hdiag_bd amQ)))
        (Q.le_refl (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
                    -(Q.divPos amQ (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m)))
      have hL := q_mode_L apQ (sumPow (pow (zh * zh) m) T).re amQ (sumAltPow (pow (zh * zh) m) T).re
        (Q.divPos apQ (Q.ofInt 2) (by decide)) (Gp_re m * Gp_re m + Gp_im m * Gp_im m)
        (Q.divPos amQ (Q.ofInt 2) (by decide)) (Gm_re m * Gm_re m + Gm_im m * Gm_im m) (Q.ofNat (n + 1))
      have hR := q_mode_R (Q.ofNat (n * n)) (qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) (Q.ofNat n)
        (Q.abs apQ) C_int_m (Q.abs amQ)
        (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
         -(Q.divPos amQ (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m))
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR)
    have hsum := Q.sumRange_add_le _ _ H.tab.K hpw
    have hR : Q.sumRange (fun i =>
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
          (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
           -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) +
          Q.ofNat n * per_mode_C i) H.tab.K ≈
        Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
        Q.ofNat n * C_int_sum := by
      have ha := Q.sumRange_add
        (fun i => Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
          (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
           -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))))
        (fun i => Q.ofNat n * per_mode_C i) H.tab.K
      have hb := Q.sumRange_add
        (fun i => Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos)
        (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K
      have hc := Q.sumRange_mul_left (Q.ofNat (n * n)) (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K
      have hd := Q.sumRange_mul_left (Q.ofNat n) per_mode_C H.tab.K
      exact Q.eq_trans ha (Q.add_eq_add (Q.eq_trans hb (Q.add_eq_add hc (Q.eq_refl _))) hd)
    exact Q.le_of_le_of_eq hsum hR
  -- Combine T, m=0 am_0, modes, baseSF, and C_ker!
  have hT_bd : Q.ofNat T ≤q Q.ofNat (n * n) * ⟨1, 2, by decide⟩ + Q.ofNat n * Q.one := by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.mul, Q.le]
    have hnn1 : 2 * T = n * n + n := by rw [h2T, Nat.mul_add, Nat.mul_one]
    have : ((2 * T : Nat) : Int) = ((n * n + n : Nat) : Int) := by exact_mod_cast hnn1
    push_cast at this ⊢; omega
  have hbase_q : ⟨1, 2, by decide⟩ + (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) +
      Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≤q
      qOfScaled H.baseSF SF SF_pos := by
    have hs := (sumInt_eq_sumRange (fun i => H.integTermsSF.getD i 0) SF SF_pos H.tab.K).symm
    refine Q.le_of_eq_of_le (Q.add_eq_add (Q.eq_refl _) hs) ?_
    simp only [am0Q, qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.neg_def, Q.mul_def, Q.ofInt, Q.add, Q.neg, Q.mul, Q.le]
    have h8' : Int.toNat 8 = 8 := rfl; rw [h8']
    have hfac : (0 : Int) ≤ 2 * (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hbase hfac
    push_cast at hm ⊢; grind
  have hbase_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbase_q
  have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_ker * n) := by
    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hCker
    exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
  have hrhs_eq : Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ ≈
      Q.ofNat T + (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
        Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1))) +
      Q.sumRange (fun i =>
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)))) H.tab.K := by
    have hsub := Q.sub_eq_sub (Q.add_eq_add (Q.eq_refl (Q.ofNat T)) hsingle) hpair
    have hcancel := q_cancel_2 (Q.ofNat T) (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T)
      (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T)
      (Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
        qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K)
      (Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)))
      (Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
        Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K)
    exact Q.eq_trans hsub (Q.eq_trans hcancel (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_sub_fn _ _ H.tab.K).symm))
  have hstep1 := Q.le_trans (Q.le_of_le_of_eq hind hrhs_eq) (Q.add_le_add (Q.add_le_add hT_bd hm0_bd) hmodes)
  have hre := q_rearr_53 (Q.ofNat (n * n)) (Q.ofNat n) ⟨1, 2, by decide⟩
    (-(Q.divPos am0Q (Q.ofInt 8) (by decide)))
    (Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K)
    (Q.sumRange (fun i =>
      -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
      -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
        (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K)
    Q.one (Q.ofInt 4 * Q.abs am0Q) C_int_sum
  exact Q.le_trans (Q.le_of_le_of_eq hstep1 hre)
    (Q.add_le_add (Q.add_le_add hbase_n2 (Q.le_refl _)) hC_step)

/-! ## Section 3: Root-Box Witnesses & Enclosures (`ALL` & `5:3`) -/

def oneHotGo : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | rem + 1, 0, val => val :: List.replicate rem 0
  | rem + 1, idx + 1, val => 0 :: oneHotGo rem idx val

def oneHot (K idx : Nat) (val : Int) : List Int := oneHotGo K idx val

theorem replicate_zero_getD : ∀ (k j : Nat), (List.replicate k (0 : Int)).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, j + 1 => replicate_zero_getD k j

theorem oneHotGo_getD : ∀ (rem idx : Nat) (val : Int) (j : Nat),
    (oneHotGo rem idx val).getD j 0 = if j = idx ∧ j < rem then val else 0
  | 0, _, _, _ => by simp [oneHotGo]
  | rem + 1, 0, val, 0 => by simp [oneHotGo]
  | rem + 1, 0, val, j + 1 => by
    simp only [oneHotGo, getD_cons_succ, replicate_zero_getD]
    have : ¬ (j + 1 = 0 ∧ j + 1 < rem + 1) := by omega
    simp [this]
  | rem + 1, idx + 1, val, 0 => by
    simp only [oneHotGo, getD_cons_zero]
    have : ¬ (0 = idx + 1 ∧ 0 < rem + 1) := by omega
    simp [this]
  | rem + 1, idx + 1, val, j + 1 => by
    simp only [oneHotGo, getD_cons_succ, oneHotGo_getD rem idx val j]
    by_cases h : j = idx ∧ j < rem
    · have h' : j + 1 = idx + 1 ∧ j + 1 < rem + 1 := by omega
      simp [h, h']
    · have h' : ¬ (j + 1 = idx + 1 ∧ j + 1 < rem + 1) := by omega
      simp [h, h']

theorem oneHot_getD (K idx : Nat) (val : Int) (j : Nat) :
    (oneHot K idx val).getD j 0 = if j = idx ∧ j < K then val else 0 :=
  oneHotGo_getD K idx val j

theorem sumRange_single (f : Nat → Q) (idx : Nat) :
    ∀ K : Nat, idx < K → (∀ j, j < K → j ≠ idx → f j ≈ Q.zero) →
      Q.sumRange f K ≈ f idx
  | 0, hlt, _ => by omega
  | K + 1, hlt, hz => by
    simp only [Q.sumRange]
    by_cases he : idx = K
    · subst he
      have h0 : Q.sumRange f idx ≈ Q.zero :=
        Q.eq_trans (Q.sumRange_eq f (fun _ => Q.zero) idx (fun j hj => hz j (by omega) (by omega)))
          (Q.eq_trans (Q.sumRange_const Q.zero idx) (Q.mul_zero _))
      exact Q.eq_trans (Q.add_eq_add h0 (Q.eq_refl _)) (Q.zero_add _)
    · have ih := sumRange_single f idx K (by omega) (fun j hj hne => hz j (by omega) hne)
      have hK := hz K (by omega) (fun h => he h.symm)
      exact Q.eq_trans (Q.add_eq_add ih hK) (Q.add_zero _)

theorem sumRange_oneHot_re_im (K idx : Nat) (hidx : idx < K) (v_re v_im : Int) (f_re f_im : Nat → Q) :
    Q.sumRange (fun m0 =>
      qOfScaled ((oneHot K idx v_re).getD m0 0) SF SF_pos * f_re m0 +
      qOfScaled ((oneHot K idx v_im).getD m0 0) SF SF_pos * f_im m0) K ≈
    qOfScaled v_re SF SF_pos * f_re idx + qOfScaled v_im SF SF_pos * f_im idx := by
  have h0q : qOfScaled 0 SF SF_pos ≈ Q.zero := by
    simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
  have hs := sumRange_single
    (fun m0 => qOfScaled ((oneHot K idx v_re).getD m0 0) SF SF_pos * f_re m0 +
               qOfScaled ((oneHot K idx v_im).getD m0 0) SF SF_pos * f_im m0)
    idx K hidx (fun j hj hne => by
      have hne' : ¬ (j = idx ∧ j < K) := by omega
      simp only [oneHot_getD, hne', ↓reduceIte]
      have h1 := Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl (f_re j))) (Q.zero_mul _)
      have h2 := Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl (f_im j))) (Q.zero_mul _)
      exact Q.eq_trans (Q.add_eq_add h1 h2) (Q.add_zero _))
  refine Q.eq_trans hs ?_
  have heq : idx = idx ∧ idx < K := ⟨rfl, hidx⟩
  simp only [oneHot_getD, heq, ↓reduceIte]
  exact Q.eq_refl _

/-- Scaled box membership (NO division by `n`): `n * (lo[d]/SB) ≤ g d ≤ n * (hi[d]/SB)` for all `d < lo.length`. -/
def inBoxScaled (n : Nat) (lo hi : List Int) (g : Nat → Q) : Prop :=
  ∀ d, d < lo.length →
    Q.ofNat n * qOfScaled (lo.getD d 0) SB SB_pos ≤q g d ∧
    g d ≤q Q.ofNat n * qOfScaled (hi.getD d 0) SB SB_pos

theorem fixed_parity_odd_cancel_tab (Tab : TrigTable) (hok : checkTrigTable Tab = true) :
    let hq : 0 < Tab.tw_q := checkTrigTable_twq Tab hok
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    ∃ C_c : Nat, ∀ (m : Nat) (_hm : m ≤ Tab.K) (n c : Nat) (π : Nat → Nat)
      (_hp : IsPerm n π) (_hc : c < 2)
      (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c)
      (_hn : N0_tab Tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (Tab.S * Tab.N)
      have hB : 0 < B := (N0_tab_props Tab hok n T _hn (perm_total_eq n π _hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gm_re := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
      let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
      Q.abs (Gm_re - FE_re) ≤q Q.ofNat C_c ∧ Q.abs (Gm_im - FE_im) ≤q Q.ofNat C_c := by
  intro hq tw_sub
  have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
  let C_q : Q := Q.ofInt 2 + Q.ofNat (8 * Tab.K * Tab.S * Tab.N) * tw_sub
  obtain ⟨C_c, hCc⟩ := q_exists_nat_bound C_q
  refine ⟨C_c, fun m hm n c π hp hc hfix hn => ?_⟩
  intro T B hB zh Gm_re Gm_im FE_re FE_im
  have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
  have hT_le : T ≤ 2 * Tab.S * Tab.N * B := hprops.2.2.2.2.2
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := Q.divPos_nonneg (c := Q.ofNat B) (by simp only [Q.ofNat]; omega) htw_nn
  have hcan := fixed_parity_odd_cancel t_half ht_nn n c m π hc hfix
  have hstep : Q.ofInt 2 + Q.ofNat (4 * m * T) * t_half ≤q C_q := by
    apply Q.add_le_add (Q.le_refl _)
    have h4mT : 4 * m * T ≤ (8 * Tab.K * Tab.S * Tab.N) * B := by
      have h1 : 4 * m ≤ 4 * Tab.K := by omega
      have h2 := Nat.mul_le_mul h1 hT_le
      have h3 : 4 * Tab.K * (2 * Tab.S * Tab.N * B) = 8 * Tab.K * Tab.S * Tab.N * B := by grind
      omega
    have hq1 : Q.ofNat (4 * m * T) * t_half ≤q Q.ofNat ((8 * Tab.K * Tab.S * Tab.N) * B) * t_half :=
      Q.mul_le_mul_of_nonneg_right ht_nn (by
        simp only [Q.ofNat, Q.le]
        have : ((4 * m * T : Nat) : Int) ≤ (((8 * Tab.K * Tab.S * Tab.N) * B : Nat) : Int) := by exact_mod_cast h4mT
        omega)
    have hq2 : Q.ofNat ((8 * Tab.K * Tab.S * Tab.N) * B) * t_half ≈ Q.ofNat (8 * Tab.K * Tab.S * Tab.N) * tw_sub := by
      simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hBn]; grind
    exact Q.le_of_le_of_eq hq1 hq2
  exact ⟨Q.le_trans hcan.1 (Q.le_trans hstep hCc), Q.le_trans hcan.2 (Q.le_trans hstep hCc)⟩

private theorem q_root_lt_all (N_leaf : Nat) (hN : 0 < N_leaf) (phiSum shiftSum boundSB : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF)
    (hlt : (phiSum + shiftSum * (2 * (N_leaf : Int) * (SSL : Int))) * (SB : Int) <
           boundSB * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int))) :
    qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 +
    qOfScaled shiftSum SF SF_pos <q qOfScaled boundSB SB SB_pos := by
  simp only [qOfScaled, Q.add_def, Q.add, Q.lt]
  have hsf : (0 : Int) < (SF : Int) := by decide
  have hm := Int.mul_lt_mul_of_pos_right hlt hsf
  push_cast at hm ⊢
  generalize (N_leaf : Int) = nl at hm ⊢
  generalize (SSL : Int) = ss at hm ⊢
  generalize (SF : Int) = sf at hm ⊢
  generalize (SB : Int) = sb at hm ⊢
  have hL : (phiSum * sf + shiftSum * (2 * nl * ss * sf)) * sb =
      (phiSum + shiftSum * (2 * nl * ss)) * sb * sf := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : phiSum * sf * sb = phiSum * sb * sf := by ac_rfl
    have h2 : shiftSum * (2 * nl * ss * sf) * sb = shiftSum * (2 * nl * ss) * sb * sf := by ac_rfl
    rw [h1, h2]
  have hR : boundSB * (2 * nl * ss * sf * sf) = boundSB * (2 * nl * ss * sf) * sf := by ac_rfl
  rw [hL, hR]; exact hm

private theorem q_root_lt_53 (N_leaf : Nat) (hN : 0 < N_leaf) (phiSum shiftSum boundSB : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF) (hD2 : 0 < 2 * SF)
    (hlt : (phiSum + shiftSum * ((N_leaf : Int) * (SSL : Int))) * (SB : Int) <
           boundSB * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int))) :
    qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 +
    qOfScaled shiftSum (2 * SF) hD2 <q qOfScaled boundSB SB SB_pos := by
  simp only [qOfScaled, Q.add_def, Q.add, Q.lt]
  have h2sf : (0 : Int) < 2 * (SF : Int) := by decide
  have hm := Int.mul_lt_mul_of_pos_right hlt h2sf
  push_cast at hm ⊢
  generalize (N_leaf : Int) = nl at hm ⊢
  generalize (SSL : Int) = ss at hm ⊢
  generalize (SF : Int) = sf at hm ⊢
  generalize (SB : Int) = sb at hm ⊢
  have hL : (phiSum * (2 * sf) + shiftSum * (2 * nl * ss * sf)) * sb =
      (phiSum + shiftSum * (nl * ss)) * sb * (2 * sf) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : phiSum * (2 * sf) * sb = phiSum * sb * (2 * sf) := by ac_rfl
    have h2 : shiftSum * (2 * nl * ss * sf) * sb = shiftSum * (nl * ss) * sb * (2 * sf) := by ac_rfl
    rw [h1, h2]
  have hR : boundSB * (2 * nl * ss * sf * (2 * sf)) = boundSB * (2 * nl * ss * sf) * (2 * sf) := by ac_rfl
  rw [hL, hR]; exact hm

/-- Root-box witness for one direction (`+cos`, `-cos`, or `+sin`) of a negative mode in `ALL`. -/
structure RootWitAll where
  lvl : Nat
  qErrSF : Int
  sc : SplitCoeffs
  t0 : Nat
  tMax : Nat
  pt : PhiTree

def checkRootDirAll (H : CertHeader) (nrows : List (List FlatRow))
    (m dir : Nat) (boundSB : Int) (w : RootWitAll) : Bool :=
  if w.lvl < H.errW_lvls.length then
    let K := H.tab.K
    let errW := H.errW_lvls.getD w.lvl []
    let kc := oneHot K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)
    let ks := oneHot K (m - 1) (if dir == 2 then (SF : Int) else 0)
    let hyp := oneHot K (m - 1) (SF : Int)
    let fr := nrows.getD w.lvl []
    if checkHypAndQErr K kc ks hyp errW w.qErrSF && checkSplitCoeffs K kc ks w.sc then
      match checkPhiAux 2 w.t0 w.tMax 0 1 0 w.pt with
      | none => false
      | some (_, _, dualEnd) =>
        match sumBinsAllPhi fr w.sc w.t0 w.tMax w.pt with
        | none => false
        | some phiSum =>
          let N_leaf : Int := ((H.tab.N / 2 ^ w.lvl : Nat) : Int)
          let shiftSum : Int := (w.t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + w.qErrSF
          decide (((phiSum : Int) + shiftSum * (2 * N_leaf * (SSL : Int))) * (SB : Int) <
                  boundSB * (2 * N_leaf * (SSL : Int) * (SF : Int)))
    else false
  else false

def checkRootsAllGo (H : CertHeader) (nrows : List (List FlatRow)) (ni : Nat) :
    List Nat → List (RootWitAll × RootWitAll × RootWitAll) → Bool
  | [], [] => true
  | m :: ms, (w0, w1, w2) :: ws =>
    let loC := H.root_lo.getD (2 * ni) 0
    let hiC := H.root_hi.getD (2 * ni) 0
    let loS := H.root_lo.getD (2 * ni + 1) 0
    let hiS := H.root_hi.getD (2 * ni + 1) 0
    (if ni == 0 then loS == 0 else loS == -hiS) &&
    checkRootDirAll H nrows m 0 hiC w0 &&
    checkRootDirAll H nrows m 1 (-loC) w1 &&
    checkRootDirAll H nrows m 2 hiS w2 &&
    checkRootsAllGo H nrows (ni + 1) ms ws
  | _, _ => false

def checkRootsAll (H : CertHeader) (wits : List (RootWitAll × RootWitAll × RootWitAll)) : Bool :=
  checkRootsAllGo H H.natRows 0 H.neg_ms wits

private theorem checkRootDirAll_sound (H : CertHeader) (hH : checkHeaderAll H = true)
    (m dir : Nat) (hm1 : 1 ≤ m) (hmK : m ≤ H.tab.K) (hdir : dir < 3)
    (boundSB : Int) (w : RootWitAll)
    (hw : checkRootDirAll H H.natRows m dir boundSB w = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ N_th : Nat, ∃ hNth0 : N0_tab H.tab ≤ N_th, 1 ≤ N_th ∧ ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N_th ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T (Nat.le_trans hNth0 hn) (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re := Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im := Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      (if dir = 0 then Gp_re else if dir = 1 then -Gp_re else Gp_im) ≤q
        Q.ofNat n * qOfScaled boundSB SB SB_pos := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts false H hH
  have htab_ok := hf.htab
  unfold checkRootDirAll at hw
  by_cases hlvl_lt : w.lvl < H.errW_lvls.length
  · simp only [hlvl_lt, ↓reduceIte] at hw
    by_cases hhqsp : (checkHypAndQErr H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (SF : Int)) (H.errW_lvls.getD w.lvl []) w.qErrSF &&
      checkSplitCoeffs H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)) w.sc) = true
    · simp only [hhqsp, ↓reduceIte] at hw
      have ⟨hhq, hsp⟩ := (Bool.and_eq_true _ _).mp hhqsp
      cases hpt : checkPhiAux 2 w.t0 w.tMax 0 1 0 w.pt with
      | none => rw [hpt] at hw; simp at hw
      | some res =>
        rcases res with ⟨phiHi, sHi, dualEnd⟩
        rw [hpt] at hw
        cases hbins : sumBinsAllPhi (H.natRows.getD w.lvl []) w.sc w.t0 w.tMax w.pt with
        | none => rw [hbins] at hw; simp at hw
        | some phiSum =>
          rw [hbins] at hw
          have hlt_int := decide_eq_true_eq.mp hw
          have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr w.lvl hlvl_lt
          simp only [Nat.zero_add] at herrW
          have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat w.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
          simp only [Nat.zero_add] at hshift
          have hkant := kantorovich_phi_all H.tab htab_ok w.lvl (H.errW_lvls.getD w.lvl [])
            (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (SF : Int)) w.qErrSF w.sc (H.natRows.getD w.lvl [])
            w.t0 w.tMax phiHi sHi dualEnd phiSum w.pt
            herrW hhq hshift hsp hpt hbins
          obtain ⟨C_lin, hC_lin⟩ := hkant
          let N_leaf : Nat := H.tab.N / 2 ^ w.lvl
          have hN_pos : 0 < N_leaf := by
            unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
            have hlvl := herrW.1.1
            have hpow : 2 ^ H.tab.kN = 2 ^ w.lvl * 2 ^ (H.tab.kN - w.lvl) := by rw [← Nat.pow_add]; congr 1; omega
            dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos w.lvl)]
            exact two_pow_pos _
          have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
          let shiftSum : Int := (w.t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + w.qErrSF
          let B_wit : Q := qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos
          have hlt_q : B_wit <q qOfScaled boundSB SB SB_pos :=
            q_root_lt_all N_leaf hN_pos (phiSum : Int) shiftSum boundSB hD1 hlt_int
          obtain ⟨N_s, hNs1, hNs⟩ := strict_ineq_threshold B_wit (qOfScaled boundSB SB SB_pos) hlt_q (C_lin + 1)
          refine ⟨max (N0_tab H.tab) N_s, Nat.le_max_left _ _, by omega, fun n π hp hn => ?_⟩
          intro T B hB zh Gp_re Gp_im
          have hn0 : N0_tab H.tab ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
          have hns : N_s ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
          have hkb := hC_lin n π hp hn0
          have hu_zh : normSq zh ≈ Q.one := normSq_psi _
          have hu_zn : normSq (zetaPhase zh T m (rangeSum π 0 n)) ≈ Q.one := normSq_zetaPhase zh hu_zh T m _
          -- Relate the oneHot inner sum to Gp_re / -Gp_re / Gp_im minus the j = n endpoint term!
          have hsum_eq : Q.sumRange (fun i =>
              Q.sumRange (fun m0 =>
                qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)).getD m0 0) SF SF_pos *
                  (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)).getD m0 0) SF SF_pos *
                  (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n ≈
              Q.sumRange (fun i =>
                if dir = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re
                else if dir = 1 then -(zetaPhase zh T m (rangeSum π 0 i)).re
                else (zetaPhase zh T m (rangeSum π 0 i)).im) n := by
            apply Q.sumRange_eq; intro i _
            have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega)
              (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)
              (if dir == 2 then (SF : Int) else 0)
              (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
              (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
            refine Q.eq_trans hoh ?_
            have hm_eq : m - 1 + 1 = m := by omega
            rw [hm_eq]
            have hSF1 : qOfScaled (SF : Int) SF SF_pos ≈ Q.one := by simp only [qOfScaled, Q.one, Q.ofInt, Q.eq]; decide
            have hSFm1 : qOfScaled (-(SF : Int)) SF SF_pos ≈ -Q.one := by simp only [qOfScaled, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.eq]; decide
            have hSF0 : qOfScaled 0 SF SF_pos ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
            have hneg1 : ∀ x : Q, (-Q.one) * x ≈ -x := fun x => by simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; grind
            rcases (by omega : dir = 0 ∨ dir = 1 ∨ dir = 2) with rfl | rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte, show (0 == 2) = false by decide]
              exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))
                (Q.eq_trans (Q.mul_eq_mul hSF0 (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _)
            · simp only [show (1 == 0) = false by decide, beq_self_eq_true, show (1 == 2) = false by decide,
                show (1 = 0) ↔ False by decide, ↓reduceIte]
              exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSFm1 (Q.eq_refl _)) (hneg1 _))
                (Q.eq_trans (Q.mul_eq_mul hSF0 (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _)
            · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
                show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte]
              exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSF0 (Q.eq_refl _)) (Q.zero_mul _))
                (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))) (Q.zero_add _)
          have htail : (if dir = 0 then Gp_re else if dir = 1 then -Gp_re else Gp_im) ≤q
              Q.sumRange (fun i =>
                if dir = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re
                else if dir = 1 then -(zetaPhase zh T m (rangeSum π 0 i)).re
                else (zetaPhase zh T m (rangeSum π 0 i)).im) n + Q.one := by
            rcases (by omega : dir = 0 ∨ dir = 1 ∨ dir = 2) with rfl | rfl | rfl
            · simp only [↓reduceIte, Gp_re, Q.sumRange]
              exact Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_abs_self _) (unit_abs_re_le_one _ hu_zn))
            · simp only [show (1 = 0) ↔ False by decide, ↓reduceIte, Gp_re, Q.sumRange]
              have hneg_sum : ∀ (f : Nat → Q) (k : Nat), -Q.sumRange f k ≈ Q.sumRange (fun i => -f i) k := by
                intro f k; induction k with
                | zero => simp only [Q.sumRange, Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide
                | succ k ih =>
                  simp only [Q.sumRange]
                  have hna : ∀ a b : Q, -(a + b) ≈ -a + -b := fun a b => by
                    simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind
                  exact Q.eq_trans (hna _ _) (Q.add_eq_add ih (Q.eq_refl _))
              have hna : ∀ a b : Q, -(a + b) ≈ -a + -b := fun a b => by
                simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind
              have hle_end : -(zetaPhase zh T m (rangeSum π 0 n)).re ≤q Q.one :=
                Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_neg _)) (unit_abs_re_le_one _ hu_zn)
              exact Q.le_of_eq_of_le (Q.eq_trans (hna _ _) (Q.add_eq_add (hneg_sum _ n) (Q.eq_refl _)))
                (Q.add_le_add (Q.le_refl _) hle_end)
            · simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte, Gp_im, Q.sumRange]
              exact Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_abs_self _) (unit_abs_im_le_one _ hu_zn))
          have hmul_tail := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) htail
          have hL1 : Q.ofNat n * (if dir = 0 then Gp_re else if dir = 1 then -Gp_re else Gp_im) ≤q
              Q.ofNat n * Q.sumRange (fun i =>
                if dir = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re
                else if dir = 1 then -(zetaPhase zh T m (rangeSum π 0 i)).re
                else (zetaPhase zh T m (rangeSum π 0 i)).im) n + Q.ofNat n :=
            Q.le_of_le_of_eq hmul_tail (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.eq_refl _) (Q.mul_one _)))
          have hkb' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hsum_eq).symm hkb
          have hL2 : Q.ofNat n * (if dir = 0 then Gp_re else if dir = 1 then -Gp_re else Gp_im) ≤q
              Q.ofNat (n * n) * B_wit + Q.ofNat ((C_lin + 1) * n) := by
            have h1 := Q.le_trans hL1 (Q.add_le_add hkb' (Q.le_refl (Q.ofNat n)))
            have h2 : (Q.ofNat (n * n) * B_wit + Q.ofNat (C_lin * n)) + Q.ofNat n ≈
                Q.ofNat (n * n) * B_wit + Q.ofNat ((C_lin + 1) * n) := by
              refine Q.eq_trans (Q.add_assoc _ _ _) (Q.add_eq_add (Q.eq_refl _) ?_)
              simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
            exact Q.le_of_le_of_eq h1 h2
          have hL3 := Q.le_trans hL2 (hNs n hns)
          have hR_eq : Q.ofNat (n * n) * qOfScaled boundSB SB SB_pos ≈
              Q.ofNat n * (Q.ofNat n * qOfScaled boundSB SB SB_pos) := by
            simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
          exact Q.le_of_mul_le_mul_left_pos (c := Q.ofNat n) (by simp only [Q.ofNat]; omega)
            (Q.le_of_le_of_eq hL3 hR_eq)
    · simp only [hhqsp, ↓reduceIte] at hw; simp at hw
  · simp only [hlvl_lt, ↓reduceIte] at hw; simp at hw

/-- Soundness of `checkRootsAll`: for all `n ≥ N_root` and any permutation with `0 ≤ Gp_im(m_0)`,
    the scaled negative-mode Fourier coordinates lie inside `[H.root_lo, H.root_hi]`. -/
theorem roots_enclose_all (H : CertHeader) (wits : List (RootWitAll × RootWitAll × RootWitAll))
    (hH : checkHeaderAll H = true) (hR : checkRootsAll H wits = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ N_root : Nat, ∃ hNr : N0_tab H.tab ≤ N_root, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N_root ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T (Nat.le_trans hNr hn) (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      (0 < H.neg_ms.length → Q.zero ≤q Gp_im (H.neg_ms.getD 0 0)) →
      inBoxScaled n H.root_lo H.root_hi (fun d =>
        if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts false H hH
  have hstrict := checkStrictInc_sound 0 H.tab.K H.neg_ms hf.hneg
  have hgo : ∀ (ni : Nat) (ms : List Nat) (ws : List (RootWitAll × RootWitAll × RootWitAll)),
      (∀ m ∈ ms, 0 < m ∧ m ≤ H.tab.K) →
      checkRootsAllGo H H.natRows ni ms ws = true →
      ∃ N_r : Nat, ∃ hNra : N0_tab H.tab ≤ N_r, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N_r ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T (Nat.le_trans hNra hn) (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        (∀ k, k < ms.length →
          let dC := 2 * (ni + k)
          let dS := 2 * (ni + k) + 1
          let m := ms.getD k 0
          Q.ofNat n * qOfScaled (H.root_lo.getD dC 0) SB SB_pos ≤q Gp_re m ∧
          Gp_re m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dC 0) SB SB_pos ∧
          ((ni + k = 0 → H.root_lo.getD dS 0 = 0) ∧
           (0 < ni + k → Q.ofNat n * qOfScaled (H.root_lo.getD dS 0) SB SB_pos ≤q Gp_im m)) ∧
          Gp_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dS 0) SB SB_pos) := by
    intro ni ms ws
    induction ms generalizing ni ws with
    | nil =>
      intro _ h
      cases ws with
      | nil => exact ⟨N0_tab H.tab, Nat.le_refl _, fun _ _ _ _ k hk => by simp at hk⟩
      | cons _ _ => simp [checkRootsAllGo] at h
    | cons m ms ih =>
      intro hms h
      cases ws with
      | nil => simp [checkRootsAllGo] at h
      | cons w ws =>
        rcases w with ⟨w0, w1, w2⟩
        unfold checkRootsAllGo at h
        dsimp only at h
        have p4 := (Bool.and_eq_true _ _).mp h
        have p3 := (Bool.and_eq_true _ _).mp p4.1
        have p2 := (Bool.and_eq_true _ _).mp p3.1
        have p1 := (Bool.and_eq_true _ _).mp p2.1
        have hm_bd := hms m (List.mem_cons_self)
        obtain ⟨N0, hN0a, _, h0⟩ := checkRootDirAll_sound H hH m 0 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni) 0) w0 p1.2
        obtain ⟨N1, hN1a, _, h1⟩ := checkRootDirAll_sound H hH m 1 (by omega) hm_bd.2 (by omega) (-H.root_lo.getD (2 * ni) 0) w1 p2.2
        obtain ⟨N2, hN2a, _, h2⟩ := checkRootDirAll_sound H hH m 2 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni + 1) 0) w2 p3.2
        obtain ⟨Nr, hNra, hr⟩ := ih (ni + 1) ws (fun x hx => hms x (List.mem_cons_of_mem m hx)) p4.2
        refine ⟨max (max N0 N1) (max N2 Nr), by omega, fun n π hp hn => ?_⟩
        intro T B hB zh Gp_re Gp_im k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, getD_cons_zero]
          have hc_hi := h0 n π hp (by omega); simp only [↓reduceIte] at hc_hi
          have hc_lo_neg := h1 n π hp (by omega); simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hc_lo_neg
          have hc_lo : Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos ≤q Gp_re m := by
            have hn' := Q.neg_le_neg hc_lo_neg
            have hL : -(Q.ofNat n * qOfScaled (-H.root_lo.getD (2 * ni) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-Gp_re m) ≈ Gp_re m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hn' hR)
          have hs_hi := h2 n π hp (by omega); simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hs_hi
          refine ⟨hc_lo, hc_hi, ⟨?_, ?_⟩, hs_hi⟩
          · intro hni0; subst hni0
            have hsym := p1.1
            simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            exact hsym
          · intro hnip
            have hsym := p1.1
            have hne0 : (ni == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            have hrev := h2 n (revPerm n π) (E34FK.isPerm_rev n π hp) (by omega)
            simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hrev
            have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
            have hrev_im := (revPerm_fourier_plus zh n m π).2
            have hrev' : -Gp_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
              have hzh_eq : Q.sumRange (fun j => (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≤q
                  Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
                simpa only [hTrev] using hrev
              exact Q.le_of_eq_of_le hrev_im.symm hzh_eq
            have hn' := Q.neg_le_neg hrev'
            rw [hsym]
            have hL : -(Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (-H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-Gp_im m) ≈ Gp_im m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hn' hR)
        | succ k' =>
          have hsub := hr n π hp (by omega) k' (by simp at hk; omega)
          simpa only [show ni + 1 + k' = ni + (k' + 1) by omega, getD_cons_succ] using hsub
  obtain ⟨N_root, hNr, hall⟩ := hgo 0 H.neg_ms wits hstrict.1 hR
  refine ⟨N_root, hNr, fun n π hp hn hpos0 d hd => ?_⟩
  have hlo_len := hf.hlo_len
  have hdiv : d / 2 < H.neg_ms.length := by omega
  have hrow := hall n π hp hn (d / 2) hdiv
  simp only [Nat.zero_add] at hrow
  rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
  · have hd_eq : 2 * (d / 2) = d := by omega
    simp only [hmod, ↓reduceIte]
    rw [hd_eq] at hrow
    exact ⟨hrow.1, hrow.2.1⟩
  · have hd_eq : 2 * (d / 2) + 1 = d := by omega
    simp only [hmod, show (1 = 0) ↔ False by decide, ↓reduceIte]
    rw [hd_eq] at hrow
    refine ⟨?_, hrow.2.2.2⟩
    by_cases hd0 : d / 2 = 0
    · have h0 := hrow.2.2.1.1 hd0
      rw [h0, hd0]
      have hzero : Q.ofNat n * qOfScaled 0 SB SB_pos ≈ Q.zero := by
        simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le hzero (hpos0 (by omega))
    · exact hrow.2.2.1.2 (by omega)

/-- Root-box witness for one direction (`+cos`, `-cos`, or `+sin`) of a negative mode in `5:3`. -/
structure RootWit53 where
  lvl : Nat
  qErrE_SF : Int
  scE : SplitCoeffs
  t0E : Nat
  tME : Nat
  ptE : PhiTree

private def scZero : SplitCoeffs := ⟨[], [], [], [], YSHIFT * SF * SC, YSHIFT * SF * SC⟩
private def ptZero : PhiTree := .leaf (YSHIFT * SF) 0 1000000000

private theorem checkSplitCoeffs_scZero (K : Nat) : checkSplitCoeffs K [] [] scZero = true := by
  simp [checkSplitCoeffs, scZero]

private theorem checkPhiAux_ptZero :
    checkPhiAux 4 (YSHIFT * SF) (YSHIFT * SF + 1) 0 1 0 ptZero = some (1000000000, 1000000000, 1) := by
  decide

def checkRootDir53 (H : CertHeader) (nrows : List (List FlatRow))
    (m dir : Nat) (boundSB : Int) (w : RootWit53) : Bool :=
  if w.lvl < H.errW_lvls.length then
    let K := H.tab.K
    let errW := H.errW_lvls.getD w.lvl []
    let kcE := oneHot K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)
    let ksE := oneHot K (m - 1) (if dir == 2 then (SF : Int) else 0)
    let hypE := oneHot K (m - 1) (SF : Int)
    let fr := nrows.getD w.lvl []
    if checkHypAndQErr K kcE ksE hypE errW w.qErrE_SF && checkSplitCoeffs K kcE ksE w.scE then
      match checkPhiAux 4 w.t0E w.tME 0 1 0 w.ptE with
      | none => false
      | some (_, _, dualE) =>
        match sumBins53Phi fr w.scE scZero w.t0E w.tME (YSHIFT * SF) (YSHIFT * SF + 1) w.ptE ptZero with
        | none => false
        | some phiSum =>
          let N_leaf : Int := ((H.tab.N / 2 ^ w.lvl : Nat) : Int)
          let shiftSum : Int := (w.t0E : Int) + ((YSHIFT * SF : Nat) : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
            2 * ((dualE : Int) + (1 : Int)) + w.qErrE_SF + 0
          decide (((phiSum : Int) + shiftSum * (N_leaf * (SSL : Int))) * (SB : Int) <
                  boundSB * (2 * N_leaf * (SSL : Int) * (SF : Int)))
    else false
  else false

def checkRoots53Go (H : CertHeader) (nrows : List (List FlatRow)) (ni : Nat) :
    List Nat → List (RootWit53 × RootWit53 × RootWit53) → Bool
  | [], [] => true
  | m :: ms, (w0, w1, w2) :: ws =>
    let loC := H.root_lo.getD (2 * ni) 0
    let hiC := H.root_hi.getD (2 * ni) 0
    let loS := H.root_lo.getD (2 * ni + 1) 0
    let hiS := H.root_hi.getD (2 * ni + 1) 0
    (if ni == 0 then loS == 0 else loS == -hiS) &&
    checkRootDir53 H nrows m 0 hiC w0 &&
    checkRootDir53 H nrows m 1 (-loC) w1 &&
    checkRootDir53 H nrows m 2 hiS w2 &&
    checkRoots53Go H nrows (ni + 1) ms ws
  | _, _ => false

def checkRoots53 (H : CertHeader) (wits : List (RootWit53 × RootWit53 × RootWit53)) : Bool :=
  checkRoots53Go H H.natRows 0 H.neg_ms wits

private theorem checkRootDir53_sound (H : CertHeader) (hH : checkHeader53 H = true)
    (m dir : Nat) (hm1 : 1 ≤ m) (hmK : m ≤ H.tab.K) (hdir : dir < 3)
    (boundSB : Int) (w : RootWit53)
    (hw : checkRootDir53 H H.natRows m dir boundSB w = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ N_th : Nat, ∃ hNth0 : N0_tab H.tab ≤ N_th, 1 ≤ N_th ∧ ∀ (n c : Nat) (π : Nat → Nat)
      (hp : IsPerm n π) (hc : c < 2)
      (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) (hn : N_th ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T (Nat.le_trans hNth0 hn) (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gm_re := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      (if dir = 0 then Gm_re else if dir = 1 then -Gm_re else Gm_im) ≤q
        Q.ofNat n * qOfScaled boundSB SB SB_pos := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  unfold checkRootDir53 at hw
  by_cases hlvl_lt : w.lvl < H.errW_lvls.length
  · simp only [hlvl_lt, ↓reduceIte] at hw
    by_cases hhqspE : (checkHypAndQErr H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (SF : Int)) (H.errW_lvls.getD w.lvl []) w.qErrE_SF &&
      checkSplitCoeffs H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)) w.scE) = true
    · simp only [hhqspE, ↓reduceIte] at hw
      have ⟨hhqE, hspE⟩ := (Bool.and_eq_true _ _).mp hhqspE
      cases hptE : checkPhiAux 4 w.t0E w.tME 0 1 0 w.ptE with
      | none => rw [hptE] at hw; simp at hw
      | some resE =>
        rcases resE with ⟨phiHiE, sHiE, dualE⟩
        rw [hptE] at hw
        cases hbins : sumBins53Phi (H.natRows.getD w.lvl []) w.scE scZero w.t0E w.tME (YSHIFT * SF) (YSHIFT * SF + 1) w.ptE ptZero with
        | none => rw [hbins] at hw; simp at hw
        | some phiSum =>
          rw [hbins] at hw
          have hlt_int := decide_eq_true_eq.mp hw
          have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr w.lvl hlvl_lt
          simp only [Nat.zero_add] at herrW
          have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat w.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
          simp only [Nat.zero_add] at hshift
          have hhqO : checkHypAndQErr H.tab.K [] [] [] (H.errW_lvls.getD w.lvl []) 0 = true := by
            unfold checkHypAndQErr; simp
          have hkant := kantorovich_phi_53 H.tab htab_ok w.lvl (H.errW_lvls.getD w.lvl [])
            (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (SF : Int)) [] [] [] w.qErrE_SF 0
            w.scE scZero (H.natRows.getD w.lvl [])
            w.t0E w.tME phiHiE sHiE dualE (YSHIFT * SF) (YSHIFT * SF + 1) 1000000000 1000000000 1 phiSum w.ptE ptZero
            herrW hhqE hhqO hshift hspE (checkSplitCoeffs_scZero H.tab.K) hptE checkPhiAux_ptZero hbins
          obtain ⟨C_lin, hC_lin⟩ := hkant
          obtain ⟨C_c, hC_c⟩ := fixed_parity_odd_cancel_tab H.tab htab_ok
          let N_leaf : Nat := H.tab.N / 2 ^ w.lvl
          have hN_pos : 0 < N_leaf := by
            unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
            have hlvl := herrW.1.1
            have hpow : 2 ^ H.tab.kN = 2 ^ w.lvl * 2 ^ (H.tab.kN - w.lvl) := by rw [← Nat.pow_add]; congr 1; omega
            dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos w.lvl)]
            exact two_pow_pos _
          have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
          have hD2 : 0 < 2 * SF := by decide
          let shiftSum : Int := (w.t0E : Int) + ((YSHIFT * SF : Nat) : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
            2 * ((dualE : Int) + (1 : Int)) + w.qErrE_SF + 0
          let B_wit : Q := qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2
          have hlt_q : B_wit <q qOfScaled boundSB SB SB_pos :=
            q_root_lt_53 N_leaf hN_pos (phiSum : Int) shiftSum boundSB hD1 hD2 hlt_int
          obtain ⟨N_s, hNs1, hNs⟩ := strict_ineq_threshold B_wit (qOfScaled boundSB SB SB_pos) hlt_q (C_lin + C_c)
          refine ⟨max (N0_tab H.tab) N_s, Nat.le_max_left _ _, by omega, fun n c π hp hc hfix hn => ?_⟩
          intro T B hB zh Gm_re Gm_im
          have hn0 : N0_tab H.tab ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
          have hns : N_s ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
          have hkb := hC_lin n π hp hn0
          have hcan := hC_c m hmK n c π hp hc hfix hn0
          let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
          let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
          have hsum_eq : Q.sumRange (fun i =>
              if π i % 2 = 0 then
                Q.sumRange (fun m0 =>
                  qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)).getD m0 0) SF SF_pos *
                    (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                  qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)).getD m0 0) SF SF_pos *
                    (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K
              else
                Q.sumRange (fun m0 =>
                  qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                  qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n ≈
              (if dir = 0 then FE_re else if dir = 1 then -FE_re else FE_im) := by
            have h0q : qOfScaled 0 SF SF_pos ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
            have hFO0 : ∀ i, Q.sumRange (fun m0 =>
                qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K ≈ Q.zero := fun i => by
              refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) H.tab.K fun m0 _ => ?_)
                (Q.eq_trans (Q.sumRange_const Q.zero H.tab.K) (Q.mul_zero _))
              simp only [List.getD_nil]
              exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))
                (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _)
            have hneg_sum : ∀ (f : Nat → Q) (k : Nat), Q.sumRange (fun i => -f i) k ≈ -Q.sumRange f k := by
              intro f k; induction k with
              | zero => simp only [Q.sumRange, Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide
              | succ k ih =>
                simp only [Q.sumRange]
                have hna : ∀ a b : Q, -(a + b) ≈ -a + -b := fun a b => by
                  simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind
                exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) (hna _ _).symm
            have hSF1 : qOfScaled (SF : Int) SF SF_pos ≈ Q.one := by simp only [qOfScaled, Q.one, Q.ofInt, Q.eq]; decide
            have hSFm1 : qOfScaled (-(SF : Int)) SF SF_pos ≈ -Q.one := by simp only [qOfScaled, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.eq]; decide
            have hneg1 : ∀ x : Q, (-Q.one) * x ≈ -x := fun x => by simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; grind
            have hm_eq : m - 1 + 1 = m := by omega
            rcases (by omega : dir = 0 ∨ dir = 1 ∨ dir = 2) with rfl | rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte, show (0 == 2) = false by decide]
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) (SF : Int) 0
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))
                  (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _))
              · exact hFO0 i
            · simp only [show (1 == 0) = false by decide, beq_self_eq_true, show (1 == 2) = false by decide,
                show (1 = 0) ↔ False by decide, ↓reduceIte]
              refine Q.eq_trans ?_ (hneg_sum _ n)
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) (-(SF : Int)) 0
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSFm1 (Q.eq_refl _)) (hneg1 _))
                  (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _))
              · exact Q.eq_trans (hFO0 i) (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide)
            · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
                show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte]
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) 0 (SF : Int)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))
                  (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))) (Q.zero_add _))
              · exact hFO0 i
          have hdiff_le : (if dir = 0 then Gm_re else if dir = 1 then -Gm_re else Gm_im) ≤q
              (if dir = 0 then FE_re else if dir = 1 then -FE_re else FE_im) + Q.ofNat C_c := by
            have hadd_sub : ∀ a b c : Q, Q.abs (a - b) ≤q c → a ≤q b + c := fun a b c h => by
              have h1 := Q.le_trans (Q.le_abs_self (a - b)) h
              have h2 := Q.add_le_add (Q.le_refl b) h1
              have hL : b + (a - b) ≈ a := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
              exact Q.le_of_eq_of_le hL.symm h2
            rcases (by omega : dir = 0 ∨ dir = 1 ∨ dir = 2) with rfl | rfl | rfl
            · simp only [↓reduceIte]; exact hadd_sub _ _ _ hcan.1
            · simp only [show (1 = 0) ↔ False by decide, ↓reduceIte]
              apply hadd_sub
              have hne : -Gm_re - -FE_re ≈ -(Gm_re - FE_re) := by
                simp only [Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
              exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hne) (Q.abs_neg _)) hcan.1
            · simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte]
              exact hadd_sub _ _ _ hcan.2
          have hmul_d := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hdiff_le
          have hkb' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hsum_eq).symm hkb
          have hL1 : Q.ofNat n * (if dir = 0 then Gm_re else if dir = 1 then -Gm_re else Gm_im) ≤q
              Q.ofNat n * (if dir = 0 then FE_re else if dir = 1 then -FE_re else FE_im) + Q.ofNat (C_c * n) := by
            have hCeq : Q.ofNat n * Q.ofNat C_c ≈ Q.ofNat (C_c * n) := by
              simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
            exact Q.le_of_le_of_eq hmul_d (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.eq_refl _) hCeq))
          have hL2 : Q.ofNat n * (if dir = 0 then Gm_re else if dir = 1 then -Gm_re else Gm_im) ≤q
              Q.ofNat (n * n) * B_wit + Q.ofNat ((C_lin + C_c) * n) := by
            have h1 := Q.le_trans hL1 (Q.add_le_add hkb' (Q.le_refl (Q.ofNat (C_c * n))))
            have h2 : (Q.ofNat (n * n) * B_wit + Q.ofNat (C_lin * n)) + Q.ofNat (C_c * n) ≈
                Q.ofNat (n * n) * B_wit + Q.ofNat ((C_lin + C_c) * n) := by
              refine Q.eq_trans (Q.add_assoc _ _ _) (Q.add_eq_add (Q.eq_refl _) ?_)
              simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
            exact Q.le_of_le_of_eq h1 h2
          have hL3 := Q.le_trans hL2 (hNs n hns)
          have hR_eq : Q.ofNat (n * n) * qOfScaled boundSB SB SB_pos ≈
              Q.ofNat n * (Q.ofNat n * qOfScaled boundSB SB SB_pos) := by
            simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
          exact Q.le_of_mul_le_mul_left_pos (c := Q.ofNat n) (by simp only [Q.ofNat]; omega)
            (Q.le_of_le_of_eq hL3 hR_eq)
    · simp only [hhqspE, ↓reduceIte] at hw; simp at hw
  · simp only [hlvl_lt, ↓reduceIte] at hw; simp at hw

/-- Soundness of `checkRoots53`: for all `n ≥ N_root` and any `5:3` (`FixedParity`) permutation with
    `0 ≤ Gm_im(m_0)`, the scaled negative-mode Fourier coordinates lie inside `[H.root_lo, H.root_hi]`. -/
theorem roots_enclose_53 (H : CertHeader) (wits : List (RootWit53 × RootWit53 × RootWit53))
    (hH : checkHeader53 H = true) (hR : checkRoots53 H wits = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ N_root : Nat, ∃ hNr : N0_tab H.tab ≤ N_root, ∀ (n c : Nat) (π : Nat → Nat)
      (hp : IsPerm n π) (hc : c < 2)
      (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) (hn : N_root ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T (Nat.le_trans hNr hn) (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      (0 < H.neg_ms.length → Q.zero ≤q Gm_im (H.neg_ms.getD 0 0)) →
      inBoxScaled n H.root_lo H.root_hi (fun d =>
        if d % 2 = 0 then Gm_re (H.neg_ms.getD (d / 2) 0) else Gm_im (H.neg_ms.getD (d / 2) 0)) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts true H hH
  have hstrict := checkStrictInc_sound 0 H.tab.K H.neg_ms hf.hneg
  have hgo : ∀ (ni : Nat) (ms : List Nat) (ws : List (RootWit53 × RootWit53 × RootWit53)),
      (∀ m ∈ ms, 0 < m ∧ m ≤ H.tab.K) →
      checkRoots53Go H H.natRows ni ms ws = true →
      ∃ N_r : Nat, ∃ hNra : N0_tab H.tab ≤ N_r, ∀ (n c : Nat) (π : Nat → Nat)
        (hp : IsPerm n π) (hc : c < 2)
        (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) (hn : N_r ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T (Nat.le_trans hNra hn) (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        (∀ k, k < ms.length →
          let dC := 2 * (ni + k)
          let dS := 2 * (ni + k) + 1
          let m := ms.getD k 0
          Q.ofNat n * qOfScaled (H.root_lo.getD dC 0) SB SB_pos ≤q Gm_re m ∧
          Gm_re m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dC 0) SB SB_pos ∧
          ((ni + k = 0 → H.root_lo.getD dS 0 = 0) ∧
           (0 < ni + k → Q.ofNat n * qOfScaled (H.root_lo.getD dS 0) SB SB_pos ≤q Gm_im m)) ∧
          Gm_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dS 0) SB SB_pos) := by
    intro ni ms ws
    induction ms generalizing ni ws with
    | nil =>
      intro _ h
      cases ws with
      | nil => exact ⟨N0_tab H.tab, Nat.le_refl _, fun _ _ _ _ _ _ _ k hk => by simp at hk⟩
      | cons _ _ => simp [checkRoots53Go] at h
    | cons m ms ih =>
      intro hms h
      cases ws with
      | nil => simp [checkRoots53Go] at h
      | cons w ws =>
        rcases w with ⟨w0, w1, w2⟩
        unfold checkRoots53Go at h
        dsimp only at h
        have p4 := (Bool.and_eq_true _ _).mp h
        have p3 := (Bool.and_eq_true _ _).mp p4.1
        have p2 := (Bool.and_eq_true _ _).mp p3.1
        have p1 := (Bool.and_eq_true _ _).mp p2.1
        have hm_bd := hms m (List.mem_cons_self)
        obtain ⟨N0, hN0a, _, h0⟩ := checkRootDir53_sound H hH m 0 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni) 0) w0 p1.2
        obtain ⟨N1, hN1a, _, h1⟩ := checkRootDir53_sound H hH m 1 (by omega) hm_bd.2 (by omega) (-H.root_lo.getD (2 * ni) 0) w1 p2.2
        obtain ⟨N2, hN2a, _, h2⟩ := checkRootDir53_sound H hH m 2 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni + 1) 0) w2 p3.2
        obtain ⟨Nr, hNra, hr⟩ := ih (ni + 1) ws (fun x hx => hms x (List.mem_cons_of_mem m hx)) p4.2
        refine ⟨max (max N0 N1) (max N2 Nr), by omega, fun n c π hp hc hfix hn => ?_⟩
        intro T B hB zh Gm_re Gm_im k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, getD_cons_zero]
          have hc_hi := h0 n c π hp hc hfix (by omega); simp only [↓reduceIte] at hc_hi
          have hc_lo_neg := h1 n c π hp hc hfix (by omega); simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hc_lo_neg
          have hc_lo : Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos ≤q Gm_re m := by
            have hn' := Q.neg_le_neg hc_lo_neg
            have hL : -(Q.ofNat n * qOfScaled (-H.root_lo.getD (2 * ni) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-Gm_re m) ≈ Gm_re m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hn' hR)
          have hs_hi := h2 n c π hp hc hfix (by omega); simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hs_hi
          refine ⟨hc_lo, hc_hi, ⟨?_, ?_⟩, hs_hi⟩
          · intro hni0; subst hni0
            have hsym := p1.1
            simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            exact hsym
          · intro hnip
            have hsym := p1.1
            have hne0 : (ni == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            have hfp_rev := fixed_parity_rev n c π hc hfix
            have hrev := h2 n ((c + oddPos π n) % 2) (revPerm n π) (E34FK.isPerm_rev n π hp) hfp_rev.1 hfp_rev.2 (by omega)
            simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hrev
            have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
            have hrev_im := (revPerm_fourier_minus zh n c m π hc).2
            have hrev' : -Gm_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
              have hzh_eq : Q.sumRange (fun j => paritySign (1 - (c + oddPos π n) % 2) * paritySign (rangeSum (revPerm n π) 0 j) *
                  (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≤q
                  Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
                simpa only [hTrev] using hrev
              exact Q.le_of_eq_of_le hrev_im.symm hzh_eq
            have hn' := Q.neg_le_neg hrev'
            rw [hsym]
            have hL : -(Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (-H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-Gm_im m) ≈ Gm_im m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hn' hR)
        | succ k' =>
          have hsub := hr n c π hp hc hfix (by omega) k' (by simp at hk; omega)
          simpa only [show ni + 1 + k' = ni + (k' + 1) by omega, getD_cons_succ] using hsub
  obtain ⟨N_root, hNr, hall⟩ := hgo 0 H.neg_ms wits hstrict.1 hR
  refine ⟨N_root, hNr, fun n c π hp hc hfix hn hpos0 d hd => ?_⟩
  have hlo_len := hf.hlo_len
  have hdiv : d / 2 < H.neg_ms.length := by omega
  have hrow := hall n c π hp hc hfix hn (d / 2) hdiv
  simp only [Nat.zero_add] at hrow
  rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
  · have hd_eq : 2 * (d / 2) = d := by omega
    simp only [hmod, ↓reduceIte]
    rw [hd_eq] at hrow
    exact ⟨hrow.1, hrow.2.1⟩
  · have hd_eq : 2 * (d / 2) + 1 = d := by omega
    simp only [hmod, show (1 = 0) ↔ False by decide, ↓reduceIte]
    rw [hd_eq] at hrow
    refine ⟨?_, hrow.2.2.2⟩
    by_cases hd0 : d / 2 = 0
    · have h0 := hrow.2.2.1.1 hd0
      rw [h0, hd0]
      have hzero : Q.ofNat n * qOfScaled 0 SB SB_pos ≈ Q.zero := by
        simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le hzero (hpos0 (by omega))
    · exact hrow.2.2.1.2 (by omega)

/-! ## Section 4: Dyadic Tree Cover & Leaf Verifiers (`ALL` & `5:3`) -/

inductive DyadicTree
  | leaf (idx : Nat)
  | split (dim : Nat) (left right : DyadicTree)

def setAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, d + 1, v => x :: setAt xs d v

theorem setAt_length : ∀ (xs : List Int) (d : Nat) (v : Int), (setAt xs d v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, d + 1, v => by simp [setAt, setAt_length xs d v]

theorem setAt_getD : ∀ (xs : List Int) (d : Nat) (v : Int) (j : Nat),
    (setAt xs d v).getD j 0 = if j = d ∧ j < xs.length then v else xs.getD j 0
  | [], _, _, _ => by simp [setAt]
  | _ :: _, 0, v, 0 => by simp [setAt]
  | _ :: xs, 0, _, j + 1 => by
    simp only [setAt, getD_cons_succ]
    have : ¬ (j + 1 = 0 ∧ j + 1 < xs.length + 1) := by omega
    simp [this]
  | x :: xs, d + 1, _, 0 => by
    simp only [setAt, getD_cons_zero]
    have : ¬ (0 = d + 1 ∧ 0 < xs.length + 1) := by omega
    simp [this]
  | _ :: xs, d + 1, v, j + 1 => by
    simp only [setAt, getD_cons_succ, setAt_getD xs d v j, List.length_cons]
    by_cases h : j = d ∧ j < xs.length
    · have h' : j + 1 = d + 1 ∧ j + 1 < xs.length + 1 := by omega
      simp [h, h']
    · have h' : ¬ (j + 1 = d + 1 ∧ j + 1 < xs.length + 1) := by omega
      simp [h, h']

def treeMatchesBoxes :
    DyadicTree → List Int → List Int → List (List Int × List Int) → Option (List (List Int × List Int))
  | .leaf _, lo, hi, (blo, bhi) :: rest =>
      if (lo == blo) && (hi == bhi) then some rest else none
  | .leaf _, _, _, [] => none
  | .split d L R, lo, hi, boxes =>
      if d < lo.length && d < hi.length then
        let s := lo.getD d 0 + hi.getD d 0
        if s % 2 == 0 then
          let mid := s / 2
          match treeMatchesBoxes L lo (setAt hi d mid) boxes with
          | none => none
          | some rest1 => treeMatchesBoxes R (setAt lo d mid) hi rest1
        else none
      else none

theorem treeMatchesBoxes_suffix :
    ∀ (t : DyadicTree) (lo hi : List Int) (boxes rest : List (List Int × List Int)),
      treeMatchesBoxes t lo hi boxes = some rest → ∀ b ∈ rest, b ∈ boxes
  | .leaf _, lo, hi, [], _, h => by simp [treeMatchesBoxes] at h
  | .leaf _, lo, hi, b0 :: bs, rest, h => by
    simp only [treeMatchesBoxes] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro b hb; exact List.mem_cons_of_mem b0 hb
    · simp at h
  | .split d L R, lo, hi, boxes, rest, h => by
    simp only [treeMatchesBoxes] at h
    split at h
    · split at h
      · cases hL : treeMatchesBoxes L lo (setAt hi d ((lo.getD d 0 + hi.getD d 0) / 2)) boxes with
        | none => rw [hL] at h; simp at h
        | some rest1 =>
          rw [hL] at h
          intro b hb
          exact treeMatchesBoxes_suffix L lo _ boxes rest1 hL b
            (treeMatchesBoxes_suffix R _ hi rest1 rest h b hb)
      · simp at h
    · simp at h

theorem treeMatchesBoxes_sound :
    ∀ (t : DyadicTree) (lo hi : List Int) (boxes rest : List (List Int × List Int)),
      treeMatchesBoxes t lo hi boxes = some rest →
      ∀ (n : Nat) (g : Nat → Q), inBoxScaled n lo hi g →
        ∃ b ∈ boxes, inBoxScaled n b.1 b.2 g
  | .leaf _, lo, hi, [], _, h => by simp [treeMatchesBoxes] at h
  | .leaf _, lo, hi, (blo, bhi) :: bs, rest, h => by
    simp only [treeMatchesBoxes] at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      intro n g hin
      exact ⟨(lo, hi), List.mem_cons_self, hin⟩
    · simp at h
  | .split d L R, lo, hi, boxes, rest, h => by
    simp only [treeMatchesBoxes] at h
    split at h
    · rename_i hdl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdl
      split at h
      · cases hL : treeMatchesBoxes L lo (setAt hi d ((lo.getD d 0 + hi.getD d 0) / 2)) boxes with
        | none => rw [hL] at h; simp at h
        | some rest1 =>
          rw [hL] at h
          intro n g hin
          let mid := (lo.getD d 0 + hi.getD d 0) / 2
          rcases Q.le_total (g d) (Q.ofNat n * qOfScaled mid SB SB_pos) with hle | hge
          · have hinL : inBoxScaled n lo (setAt hi d mid) g := fun j hj => by
              have h0 := hin j hj
              rw [setAt_getD]
              by_cases hjd : j = d
              · subst hjd
                have hc : j = j ∧ j < hi.length := ⟨rfl, hdl.2⟩
                simp only [hc, ↓reduceIte]
                exact ⟨h0.1, hle⟩
              · have hc : ¬ (j = d ∧ j < hi.length) := by omega
                simp only [hc, ↓reduceIte]; exact h0
            exact treeMatchesBoxes_sound L lo (setAt hi d mid) boxes rest1 hL n g hinL
          · have hinR : inBoxScaled n (setAt lo d mid) hi g := fun j hj => by
              rw [setAt_length] at hj
              have h0 := hin j hj
              rw [setAt_getD]
              by_cases hjd : j = d
              · subst hjd
                have hc : j = j ∧ j < lo.length := ⟨rfl, hdl.1⟩
                simp only [hc, ↓reduceIte]
                exact ⟨hge, h0.2⟩
              · have hc : ¬ (j = d ∧ j < lo.length) := by omega
                simp only [hc, ↓reduceIte]; exact h0
            obtain ⟨b, hb1, hbin⟩ := treeMatchesBoxes_sound R (setAt lo d mid) hi rest1 rest h n g hinR
            exact ⟨b, treeMatchesBoxes_suffix L lo (setAt hi d mid) boxes rest1 hL b hb1, hbin⟩
      · simp at h
    · simp at h

/-! ### 4.1 Shared Scaled Rational Arithmetic Helpers for Leaf Checking -/

private theorem q_round_err_1 (num : Int) (d : Nat) (hd : 0 < d) (k : Int)
    (hlo : -(d : Int) ≤ num * (SF : Int) - k * (d : Int))
    (hhi : num * (SF : Int) - k * (d : Int) ≤ (d : Int)) :
    Q.abs (qOfScaled num d hd - qOfScaled k SF SF_pos) ≤q qOfScaled 1 SF SF_pos := by
  simp only [qOfScaled, Q.abs, Q.sub_def, Q.sub, Q.add, Q.neg, Q.le]
  have h1 : ((num * (SF : Int) + -k * (d : Int)).natAbs : Int) ≤ (d : Int) := by
    have heq : num * (SF : Int) + -k * (d : Int) = num * (SF : Int) - k * (d : Int) := by grind
    rw [heq]; omega
  have hsf : (0 : Int) ≤ (SF : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right h1 hsf
  push_cast at hm ⊢
  have hR : 1 * ((d : Int) * (SF : Int)) = (d : Int) * (SF : Int) := Int.one_mul _
  rw [hR]; exact hm

private theorem q_neg_mul_scaled (ap al : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled al SA SA_pos) ≈
    qOfScaled (-ap * al) (a_den * SA) (Nat.mul_pos hden SA_pos) := by
  simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.neg, Q.mul, Q.eq]; push_cast; grind

private theorem q_psd_const_scaled (ap al be : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled ap a_den hden) (Q.ofInt 2) (by decide) *
      (qOfScaled al SA SA_pos * qOfScaled al SA SA_pos + qOfScaled be SA SA_pos * qOfScaled be SA SA_pos) ≈
    qOfScaled (ap * (al * al + be * be)) (2 * a_den * SA * SA)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_secant_lin_scaled (b_m l u lam : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
      (qOfScaled l SB SB_pos + qOfScaled u SB SB_pos) - qOfScaled lam SA SA_pos ≈
    qOfScaled (b_m * (l + u) * (SA : Int) - 2 * (a_den : Int) * lam * (SB : Int)) (2 * a_den * SA * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_secant_const_scaled (b_m l u : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
      (-(qOfScaled l SB SB_pos * qOfScaled u SB SB_pos)) ≈
    qOfScaled (b_m * (-l * u)) (2 * a_den * SB * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.mul_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_lam_const_scaled (lam x : Int) :
    qOfScaled lam SA SA_pos * qOfScaled x SB SB_pos ≈
    qOfScaled (lam * x) (SA * SB) (Nat.mul_pos SA_pos SB_pos) := by
  simp only [qOfScaled, Q.mul_def, Q.mul, Q.eq]

private theorem q_53_pos_lin_scaled (ap alp am alm : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled alp SA SA_pos) +
      -(qOfScaled am a_den hden * qOfScaled alm SA SA_pos) ≈
    qOfScaled (-ap * alp - am * alm) (a_den * SA) (Nat.mul_pos hden SA_pos) := by
  simp only [qOfScaled, Q.add_def, Q.neg_def, Q.mul_def, Q.add, Q.neg, Q.mul, Q.eq]; push_cast; grind

private theorem q_53_neg_lin_scaled (ap alp b_m l u lam : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled alp SA SA_pos) +
      (Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
        (qOfScaled l SB SB_pos + qOfScaled u SB SB_pos) - qOfScaled lam SA SA_pos) ≈
    qOfScaled (-2 * ap * alp * (SB : Int) + b_m * (l + u) * (SA : Int) - 2 * (a_den : Int) * lam * (SB : Int))
      (2 * a_den * SA * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_cst_bound (a_den K : Nat) (hden : 0 < a_den) (sumPSD sumNegQ sumLam cstSF : Int)
    (hD1 : 0 < 2 * a_den * SA * SA) (hD2 : 0 < 2 * a_den * SB * SB) (hD3 : 0 < SA * SB)
    (hle : (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
            sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int))) * (SF : Int) ≤
           (cstSF - 2 * (K : Int)) * (2 * (a_den : Int) * (SA : Int) * (SA : Int) * (SB : Int) * (SB : Int))) :
    qOfScaled sumPSD (2 * a_den * SA * SA) hD1 +
    qOfScaled sumNegQ (2 * a_den * SB * SB) hD2 +
    qOfScaled sumLam (SA * SB) hD3 +
    qOfScaled (2 * (K : Int)) SF SF_pos ≤q qOfScaled cstSF SF SF_pos := by
  have hD_pos : 0 < 2 * a_den * SA * SA * SB * SB :=
    Nat.mul_pos (Nat.mul_pos hD1 SB_pos) SB_pos
  have hcomb : qOfScaled sumPSD (2 * a_den * SA * SA) hD1 +
      qOfScaled sumNegQ (2 * a_den * SB * SB) hD2 + qOfScaled sumLam (SA * SB) hD3 ≈
      qOfScaled (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
                 sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int)))
        (2 * a_den * SA * SA * SB * SB) hD_pos := by
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]
    push_cast
    generalize (a_den : Int) = ad; generalize (SA : Int) = sa; generalize (SB : Int) = sb
    have h1 : sumPSD * (2 * ad * sb * sb) * (sa * sb) * (2 * ad * sa * sa * sb * sb) =
        sumPSD * sb * sb * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    have h2 : sumNegQ * (2 * ad * sa * sa) * (sa * sb) * (2 * ad * sa * sa * sb * sb) =
        sumNegQ * sa * sa * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    have h3 : sumLam * (2 * ad * sa * sa * (2 * ad * sb * sb)) * (2 * ad * sa * sa * sb * sb) =
        sumLam * (2 * ad * sa * sb) * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    simp only [Int.add_mul, h1, h2, h3]
  refine Q.le_of_eq_of_le (Q.add_eq_add hcomb (Q.eq_refl _)) ?_
  have hstep : qOfScaled (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
                 sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int)))
        (2 * a_den * SA * SA * SB * SB) hD_pos ≤q qOfScaled (cstSF - 2 * (K : Int)) SF SF_pos := by
    simp only [qOfScaled, Q.le]; push_cast; exact hle
  have hadd := Q.add_le_add hstep (Q.le_refl (qOfScaled (2 * (K : Int)) SF SF_pos))
  have hfin : qOfScaled (cstSF - 2 * (K : Int)) SF SF_pos + qOfScaled (2 * (K : Int)) SF SF_pos ≈ qOfScaled cstSF SF SF_pos := by
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
  exact Q.le_of_le_of_eq hadd hfin

private theorem q_leaf_budget_all (N_leaf U_num : Nat) (hN : 0 < N_leaf) (baseSF cstSF phiSum shiftSum : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF)
    (hle : phiSum + (baseSF + cstSF + shiftSum) * (2 * (N_leaf : Int) * (SSL : Int)) ≤
           (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int))) :
    qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
    (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≤q
    qOfScaled (U_num : Int) SU SU_pos := by
  have hsum : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
      (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≈
      qOfScaled (phiSum + (baseSF + cstSF + shiftSum) * (2 * (N_leaf : Int) * (SSL : Int)))
        (2 * N_leaf * SSL * SF) hD1 := by
    have hbcq : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
        (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≈
        qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled (baseSF + cstSF + shiftSum) SF SF_pos := by
      have ha : ∀ a b c d : Q, a + b + (c + d) ≈ c + (a + b + d) := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      have hb : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos + qOfScaled shiftSum SF SF_pos ≈
          qOfScaled (baseSF + cstSF + shiftSum) SF SF_pos := by
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hb)
    refine Q.eq_trans hbcq ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast
    generalize (baseSF + cstSF + shiftSum) = bcs
    generalize (N_leaf : Int) = nl; generalize (SSL : Int) = ss; generalize (SF : Int) = sf
    have h1 : phiSum * sf * (2 * nl * ss * sf) = phiSum * (2 * nl * ss * sf * sf) := by ac_rfl
    have h2 : bcs * (2 * nl * ss * sf) * (2 * nl * ss * sf) = bcs * (2 * nl * ss) * (2 * nl * ss * sf * sf) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, h1, h2]
  refine Q.le_of_eq_of_le hsum ?_
  simp only [qOfScaled, Q.le]; push_cast
  have hsu : (0 : Int) ≤ (SU : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right hle hsu
  have h100 : (SF : Int) = 100 * (SU : Int) := by decide
  have h200 : (200 : Int) = 2 * 100 := rfl
  have hR : (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int)) * (SU : Int) =
      (U_num : Int) * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int)) := by
    rw [h100, h200]; ac_rfl
  rw [← hR]; exact hm

private theorem q_leaf_budget_53 (N_leaf U_num : Nat) (hN : 0 < N_leaf)
    (baseSF cstSF phiSum shiftSum : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF) (hD2 : 0 < 2 * SF)
    (hle : phiSum + (2 * (baseSF + cstSF) + shiftSum) * ((N_leaf : Int) * (SSL : Int)) ≤
           (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int))) :
    qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
    (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≤q
    qOfScaled (U_num : Int) SU SU_pos := by
  have hsum : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
      (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≈
      qOfScaled (phiSum + (2 * (baseSF + cstSF) + shiftSum) * ((N_leaf : Int) * (SSL : Int)))
        (2 * N_leaf * SSL * SF) hD1 := by
    have hbcq : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
        (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≈
        qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled (2 * (baseSF + cstSF) + shiftSum) (2 * SF) hD2 := by
      have ha : ∀ a b c d : Q, a + b + (c + d) ≈ c + (a + b + d) := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      have hb : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos + qOfScaled shiftSum (2 * SF) hD2 ≈
          qOfScaled (2 * (baseSF + cstSF) + shiftSum) (2 * SF) hD2 := by
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast; grind
      exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hb)
    refine Q.eq_trans hbcq ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast
    generalize (2 * (baseSF + cstSF) + shiftSum) = bcs
    generalize (N_leaf : Int) = nl; generalize (SSL : Int) = ss; generalize (SF : Int) = sf
    have h1 : phiSum * (2 * sf) * (2 * nl * ss * sf) = phiSum * (2 * nl * ss * sf * (2 * sf)) := by ac_rfl
    have h2 : bcs * (2 * nl * ss * sf) * (2 * nl * ss * sf) = bcs * (nl * ss) * (2 * nl * ss * sf * (2 * sf)) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, h1, h2]
  refine Q.le_of_eq_of_le hsum ?_
  simp only [qOfScaled, Q.le]; push_cast
  have hsu : (0 : Int) ≤ (SU : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right hle hsu
  have h100 : (SF : Int) = 100 * (SU : Int) := by decide
  have h200 : (200 : Int) = 2 * 100 := rfl
  have hR : (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int)) * (SU : Int) =
      (U_num : Int) * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int)) := by
    rw [h100, h200]; ac_rfl
  rw [← hR]; exact hm

private theorem ite_none_eq_some {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

/-! ### 4.2 `LeafAll`, `checkChunkAll`, and `leaf_all_sound` -/

structure LeafAll where
  al : List Int
  be : List Int
  lam : List Int
  kc : List Int
  ks : List Int
  hyp : List Int
  cstSF : Int
  lvl : Nat
  qErrSF : Int
  sc : SplitCoeffs
  t0 : Nat
  tMax : Nat
  pt : PhiTree

def checkLeafAllCoeffsGo (H : CertHeader) (lo hi : List Int) (lf : LeafAll) :
    Nat → Nat → Int → Int → Int → Option (Int × Int × Int)
  | _, 0, sPSD, sNeg, sLam => some (sPSD, sNeg, sLam)
  | i, rem + 1, sPSD, sNeg, sLam =>
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0
    let c_i := lf.kc.getD i 0
    let s_i := lf.ks.getD i 0
    match findNegIdx H.neg_ms m 0 with
    | none =>
      let al_i := lf.al.getD i 0
      let be_i := lf.be.getD i 0
      let d : Int := (H.a_den : Int) * (SA : Int)
      let eC := (-ap_m * al_i) * (SF : Int) - c_i * d
      let eS := (-ap_m * be_i) * (SF : Int) - s_i * d
      if (-d ≤ eC) && (eC ≤ d) && (-d ≤ eS) && (eS ≤ d) then
        checkLeafAllCoeffsGo H lo hi lf (i + 1) rem (sPSD + ap_m * (al_i * al_i + be_i * be_i)) sNeg sLam
      else none
    | some ni =>
      let b_m := -ap_m
      let dc := 2 * ni
      let ds := 2 * ni + 1
      let lC := lo.getD dc 0; let uC := hi.getD dc 0
      let lS := lo.getD ds 0; let uS := hi.getD ds 0
      let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
      let d : Int := 2 * (H.a_den : Int) * (SA : Int) * (SB : Int)
      let numC := b_m * (lC + uC) * (SA : Int) - 2 * (H.a_den : Int) * lamC * (SB : Int)
      let numS := b_m * (lS + uS) * (SA : Int) - 2 * (H.a_den : Int) * lamS * (SB : Int)
      let eC := numC * (SF : Int) - c_i * d
      let eS := numS * (SF : Int) - s_i * d
      if (-d ≤ eC) && (eC ≤ d) && (-d ≤ eS) && (eS ≤ d) then
        let lamTerm := (if 0 ≤ lamC then lamC * uC else lamC * lC) +
                       (if 0 ≤ lamS then lamS * uS else lamS * lS)
        checkLeafAllCoeffsGo H lo hi lf (i + 1) rem sPSD (sNeg + b_m * (-lC * uC - lS * uS)) (sLam + lamTerm)
      else none

def checkLeafAll (H : CertHeader) (nrows : List (List FlatRow))
    (lo hi : List Int) (lf : LeafAll) : Bool :=
  let K := H.tab.K
  if lf.lvl < H.errW_lvls.length && lo.length == 2 * H.neg_ms.length && hi.length == 2 * H.neg_ms.length then
    match checkLeafAllCoeffsGo H lo hi lf 0 K 0 0 0 with
    | none => false
    | some (sPSD, sNeg, sLam) =>
      let ad : Int := (H.a_den : Int)
      let sa : Int := (SA : Int); let sb : Int := (SB : Int); let sf : Int := (SF : Int)
      let denom_cst := 2 * ad * sa * sa * sb * sb
      let num_cst := (sPSD * sb * sb + sNeg * sa * sa + sLam * (2 * ad * sa * sb)) * sf
      if num_cst ≤ (lf.cstSF - 2 * (K : Int)) * denom_cst then
        let errW := H.errW_lvls.getD lf.lvl []
        let fr := nrows.getD lf.lvl []
        if checkHypAndQErr K lf.kc lf.ks lf.hyp errW lf.qErrSF && checkSplitCoeffs K lf.kc lf.ks lf.sc then
          match checkPhiAux 2 lf.t0 lf.tMax 0 1 0 lf.pt with
          | none => false
          | some (_, _, dualEnd) =>
            match sumBinsAllPhi fr lf.sc lf.t0 lf.tMax lf.pt with
            | none => false
            | some phiSum =>
              let N_leaf : Int := ((H.tab.N / 2 ^ lf.lvl : Nat) : Int)
              let shiftSum : Int := (lf.t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + lf.qErrSF
              decide ((phiSum : Int) + (H.baseSF + lf.cstSF + shiftSum) * (2 * N_leaf * (SSL : Int)) ≤
                      (H.U_num : Int) * (200 * N_leaf * (SSL : Int)))
        else false
      else false
  else false

def checkChunkAllGo (H : CertHeader) (nrows : List (List FlatRow)) :
    List (List Int × List Int × LeafAll) → Bool
  | [] => true
  | (lo, hi, lf) :: rest => checkLeafAll H nrows lo hi lf && checkChunkAllGo H nrows rest

def checkChunkAll (H : CertHeader) (chunk : List (List Int × List Int × LeafAll)) : Bool :=
  checkChunkAllGo H H.natRows chunk

private theorem checkLeafAllCoeffsGo_sound (H : CertHeader) (hH : checkHeaderAll H = true)
    (lo hi : List Int) (hlo : lo.length = 2 * H.neg_ms.length) (lf : LeafAll) :
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let hD1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
    let hD2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
    let hD3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
    ∀ (i rem : Nat) (sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 : Int),
      i + rem ≤ H.tab.K →
      checkLeafAllCoeffsGo H lo hi lf i rem sPSD0 sNeg0 sLam0 = some (sPSD1, sNeg1, sLam1) →
      ∀ (n : Nat) (zh : QC) (hu : normSq zh ≈ Q.one) (T : Nat) (P : Nat → Nat),
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).im) (n + 1)
        let Gp_re_n : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).re) n
        let Gp_im_n : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).im) n
        inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1))) rem ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * (rem : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
          qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) rem +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled 2 SF SF_pos +
          Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
          Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) rem := by
  intro hden hD1 hD2 hD3 i rem
  induction rem generalizing i with
  | zero =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 _ h n zh _ T P _ _ _ _ _
    simp only [checkLeafAllCoeffsGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Q.sumRange, Int.sub_self, Int.ofNat_zero, Int.mul_zero]
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.mul, Q.le]; grind
  | succ rem ih =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 hleK h n zh hu T P Gp_re Gp_im Gp_re_n Gp_im_n hin
    have hf := checkHeaderCore_facts false H hH
    have hms := checkModeSignsGo_sound false H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hf.hsigns i (by omega)
    simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at hms
    -- Extract step `i` and recursive call `i + 1, rem`
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0
    let c_i := lf.kc.getD i 0
    let s_i := lf.ks.getD i 0
    -- Helper: |Gp_re m| ≤ n + 1 and |Gp_im m| ≤ n + 1
    have hGp_re_bd : Q.abs (Gp_re m) ≤q Q.ofNat (n + 1) := by
      have h1 := Q.abs_sumRange_le (fun j => (zetaPhase zh T m (P j)).re) (n + 1)
      have h2 := Q.sumRange_add_le (fun j => Q.abs (zetaPhase zh T m (P j)).re) (fun _ => Q.one) (n + 1)
        (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m (P j)))
      exact Q.le_trans h1 (Q.le_of_le_of_eq h2 (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _)))
    have hGp_im_bd : Q.abs (Gp_im m) ≤q Q.ofNat (n + 1) := by
      have h1 := Q.abs_sumRange_le (fun j => (zetaPhase zh T m (P j)).im) (n + 1)
      have h2 := Q.sumRange_add_le (fun j => Q.abs (zetaPhase zh T m (P j)).im) (fun _ => Q.one) (n + 1)
        (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m (P j)))
      exact Q.le_trans h1 (Q.le_of_le_of_eq h2 (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _)))
    -- Helper: rounding + j = n endpoint split for ANY exact linear pair (kC_ex, kS_ex)
    have hlin_round : ∀ (kC_ex kS_ex : Q),
        Q.abs (kC_ex - qOfScaled c_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.abs (kS_ex - qOfScaled s_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.ofNat n * (kC_ex * Gp_re m + kS_ex * Gp_im m) ≤q
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
      intro kC_ex kS_ex hdC hdS
      have hC1 := linear_round_bound kC_ex (qOfScaled c_i SF SF_pos) (Gp_re m) (Q.ofNat (n + 1)) hdC hGp_re_bd
      have hS1 := linear_round_bound kS_ex (qOfScaled s_i SF SF_pos) (Gp_im m) (Q.ofNat (n + 1)) hdS hGp_im_bd
      have hC_end : qOfScaled c_i SF SF_pos * Gp_re m ≤q
          qOfScaled c_i SF SF_pos * Gp_re_n m + Q.abs (qOfScaled c_i SF SF_pos) := by
        have hsp : qOfScaled c_i SF SF_pos * Gp_re m ≈
            qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled c_i SF SF_pos * (zetaPhase zh T m (P n)).re :=
          Q.left_distrib _ _ _
        have he : qOfScaled c_i SF SF_pos * (zetaPhase zh T m (P n)).re ≤q Q.abs (qOfScaled c_i SF SF_pos) := by
          have ha := Q.le_of_le_of_eq (Q.le_abs_self (qOfScaled c_i SF SF_pos * (zetaPhase zh T m (P n)).re))
            (Q.abs_mul (qOfScaled c_i SF SF_pos) (zetaPhase zh T m (P n)).re)
          have hb := Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg (qOfScaled c_i SF SF_pos)) (unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m (P n)))
          exact Q.le_of_le_of_eq (Q.le_trans ha hb) (Q.mul_one _)
        exact Q.le_of_eq_of_le hsp (Q.add_le_add (Q.le_refl _) he)
      have hS_end : qOfScaled s_i SF SF_pos * Gp_im m ≤q
          qOfScaled s_i SF SF_pos * Gp_im_n m + Q.abs (qOfScaled s_i SF SF_pos) := by
        have hsp : qOfScaled s_i SF SF_pos * Gp_im m ≈
            qOfScaled s_i SF SF_pos * Gp_im_n m + qOfScaled s_i SF SF_pos * (zetaPhase zh T m (P n)).im :=
          Q.left_distrib _ _ _
        have he : qOfScaled s_i SF SF_pos * (zetaPhase zh T m (P n)).im ≤q Q.abs (qOfScaled s_i SF SF_pos) := by
          have ha := Q.le_of_le_of_eq (Q.le_abs_self (qOfScaled s_i SF SF_pos * (zetaPhase zh T m (P n)).im))
            (Q.abs_mul (qOfScaled s_i SF SF_pos) (zetaPhase zh T m (P n)).im)
          have hb := Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg (qOfScaled s_i SF SF_pos)) (unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m (P n)))
          exact Q.le_of_le_of_eq (Q.le_trans ha hb) (Q.mul_one _)
        exact Q.le_of_eq_of_le hsp (Q.add_le_add (Q.le_refl _) he)
      have hcomb := Q.add_le_add (Q.le_trans hC1 (Q.add_le_add hC_end (Q.le_refl _)))
                                 (Q.le_trans hS1 (Q.add_le_add hS_end (Q.le_refl _)))
      have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hcomb
      have hR_eq : Q.ofNat n * ((qOfScaled c_i SF SF_pos * Gp_re_n m + Q.abs (qOfScaled c_i SF SF_pos) +
            qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)) +
          (qOfScaled s_i SF SF_pos * Gp_im_n m + Q.abs (qOfScaled s_i SF SF_pos) +
            qOfScaled 1 SF SF_pos * Q.ofNat (n + 1))) ≈
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have h2n1 : Q.ofNat n * (qOfScaled 1 SF SF_pos * Q.ofNat (n + 1) + qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)) ≈
            Q.ofNat (n * n) * qOfScaled 2 SF SF_pos + Q.ofNat n * qOfScaled 2 SF SF_pos := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        have hpoly : ∀ nQ cG aC sG aS r : Q,
            nQ * ((cG + aC + r) + (sG + aS + r)) ≈ nQ * (r + r) + nQ * (cG + sG) + nQ * (aC + aS) := fun nQ cG aC sG aS r => by
          have h1 : (cG + aC + r) + (sG + aS + r) ≈ (r + r) + (cG + sG) + (aC + aS) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl nQ) h1)
            (Q.eq_trans (Q.left_distrib nQ _ _) (Q.add_eq_add (Q.left_distrib nQ _ _) (Q.eq_refl _)))
        have hpoly2 : ∀ a b c d e : Q, (a + b) + c + (d + e) ≈ a + c + (b + d + e) := fun a b c d e => by
          simp only [Q.add_def, Q.add, Q.eq]; grind
        have h3 := Q.eq_trans
          (hpoly (Q.ofNat n)
            (qOfScaled c_i SF SF_pos * Gp_re_n m) (Q.abs (qOfScaled c_i SF SF_pos))
            (qOfScaled s_i SF SF_pos * Gp_im_n m) (Q.abs (qOfScaled s_i SF SF_pos))
            (qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)))
          (Q.add_eq_add (Q.add_eq_add h2n1 (Q.eq_refl _)) (Q.left_distrib (Q.ofNat n) _ _))
        have h4 : ∀ nQ x y z : Q, nQ * x + nQ * y + nQ * z ≈ nQ * (x + y + z) := fun nQ x y z =>
          Q.eq_trans (Q.add_eq_add (Q.left_distrib nQ x y).symm (Q.eq_refl _)) (Q.left_distrib nQ (x + y) z).symm
        exact Q.eq_trans h3 (Q.eq_trans (hpoly2 _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) (h4 _ _ _ _)))
      exact Q.le_of_le_of_eq hmul hR_eq
    -- Prove the single-mode step (dPSD, dNeg, dLam) and merge with `ih`!
    have hmerge : ∀ (dPSD dNeg dLam : Int),
        checkLeafAllCoeffsGo H lo hi lf (i + 1) rem (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) = some (sPSD1, sNeg1, sLam1) →
        -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) ≤q
          Q.ofNat (n * n) * (
            qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 +
            qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
            qOfScaled dLam (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1))) (rem + 1) ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
          qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) (rem + 1) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled 2 SF SF_pos +
          Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
          Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) (rem + 1) := by
      intro dPSD dNeg dLam hrest hstep
      have hih := ih (i + 1) (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) sPSD1 sNeg1 sLam1 (by omega) hrest n zh hu T P hin
      have hshL := Q.sumRange_shift (fun j =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1))) rem
      have hsh1 := Q.sumRange_shift (fun j =>
        qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
        qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) rem
      have hsh2 := Q.sumRange_shift (fun j =>
        qOfScaled 2 SF SF_pos +
        Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
        Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) rem
      have hih' : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1))) rem ≤q
          Q.ofNat (n * n) * (
            qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 +
            qOfScaled (2 * (rem : Int)) SF SF_pos) +
          Q.ofNat n * Q.sumRange (fun j =>
            qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos * Gp_re_n (i + (j + 1) + 1) +
            qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos * Gp_im_n (i + (j + 1) + 1)) rem +
          Q.ofNat n * Q.sumRange (fun j =>
            qOfScaled 2 SF SF_pos +
            Q.abs (qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos)) rem := by
        simpa only [show ∀ j, i + 1 + j = i + (j + 1) by intro j; omega] using hih
      have hadd := Q.add_le_add hstep hih'
      have hcomb_q : ∀ (a1 b1 c1 a2 b2 c2 : Q), (a1 + b1 + c1) + (a2 + b2 + c2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) :=
        fun a1 b1 c1 a2 b2 c2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
      have hqadd : ∀ (x y : Int) (D : Nat) (hD : 0 < D), qOfScaled x D hD + qOfScaled y D hD ≈ qOfScaled (x + y) D hD :=
        fun x y D hD => by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hC1 : (qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 + qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled dLam (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
                 (qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
                  qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 + qOfScaled (2 * (rem : Int)) SF SF_pos) ≈
                 qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
                 qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
                 qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos := by
        have h4 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Q,
            (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) :=
          fun a1 b1 c1 d1 a2 b2 c2 d2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have e1 : dPSD + (sPSD1 - (sPSD0 + dPSD)) = sPSD1 - sPSD0 := by omega
        have e2 : dNeg + (sNeg1 - (sNeg0 + dNeg)) = sNeg1 - sNeg0 := by omega
        have e3 : dLam + (sLam1 - (sLam0 + dLam)) = sLam1 - sLam0 := by omega
        have e4 : (2 : Int) + 2 * (rem : Int) = 2 * ((rem + 1 : Nat) : Int) := by push_cast; omega
        refine Q.eq_trans (h4 _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add ?_ ?_) ?_) ?_)
        · rw [← e1]; exact hqadd _ _ _ _
        · rw [← e2]; exact hqadd _ _ _ _
        · rw [← e3]; exact hqadd _ _ _ _
        · rw [← e4]; exact hqadd _ _ _ _
      have hR1 : Q.ofNat (n * n) * _ + Q.ofNat (n * n) * _ ≈
          Q.ofNat (n * n) * (qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hC1)
      have hR2 : Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * Q.sumRange (fun j => qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos * Gp_re_n (i + (j + 1) + 1) +
            qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos * Gp_im_n (i + (j + 1) + 1)) rem ≈
          Q.ofNat n * Q.sumRange (fun j => qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
            qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [c_i, s_i, m, Nat.add_zero] using Q.eq_symm hsh1
      have hR3 : Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) +
          Q.ofNat n * Q.sumRange (fun j => qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos)) rem ≈
          Q.ofNat n * Q.sumRange (fun j => qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [c_i, s_i, m, Nat.add_zero] using Q.eq_symm hsh2
      have hL_eq : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1))) (rem + 1) ≈
          -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
          Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1))) rem := by
        simpa only [ap_m, m, Nat.add_zero] using hshL
      exact Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hadd (Q.eq_trans (hcomb_q _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add hR1 hR2) hR3)))
    -- Split on `findNegIdx H.neg_ms m 0`
    unfold checkLeafAllCoeffsGo at h
    dsimp only at h
    cases hfn : findNegIdx H.neg_ms m 0 with
    | none =>
      rw [hfn] at h
      have hap_nn : 0 ≤ ap_m := hms.2.2 (by change (findNegIdx H.neg_ms m 0).isSome = false; rw [hfn]; rfl)
      obtain ⟨hchk, h⟩ := ite_none_eq_some h
      have p3 := (Bool.and_eq_true _ _).mp hchk
      have p2 := (Bool.and_eq_true _ _).mp p3.1
      have p1 := (Bool.and_eq_true _ _).mp p2.1
      have hloC := decide_eq_true_eq.mp p1.1; have hhiC := decide_eq_true_eq.mp p1.2
      have hloS := decide_eq_true_eq.mp p2.2; have hhiS := decide_eq_true_eq.mp p3.2
      have hpsd := psd_scaled_bound' n (qOfScaled ap_m H.a_den hden) (Gp_re m) (Gp_im m)
        (qOfScaled (lf.al.getD i 0) SA SA_pos) (qOfScaled (lf.be.getD i 0) SA SA_pos)
        (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      have hconst_eq := q_psd_const_scaled ap_m (lf.al.getD i 0) (lf.be.getD i 0) H.a_den hden
      have hlinC := q_neg_mul_scaled ap_m (lf.al.getD i 0) H.a_den hden
      have hlinS := q_neg_mul_scaled ap_m (lf.be.getD i 0) H.a_den hden
      have hdC : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled (lf.al.getD i 0) SA SA_pos) - qOfScaled c_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinC (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * lf.al.getD i 0) (H.a_den * SA) (Nat.mul_pos hden SA_pos) c_i (by push_cast; exact hloC) (by push_cast; exact hhiC))
      have hdS : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled (lf.be.getD i 0) SA SA_pos) - qOfScaled s_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinS (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * lf.be.getD i 0) (H.a_den * SA) (Nat.mul_pos hden SA_pos) s_i (by push_cast; exact hloS) (by push_cast; exact hhiS))
      have hlr := hlin_round _ _ hdC hdS
      have hstep1 := Q.le_trans hpsd (Q.add_le_add (Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hconst_eq) (Q.le_refl _)) hlr)
      have h0eq : qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled 2 SF SF_pos ≈
          qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos := by
        have hz1 : qOfScaled 0 (2 * H.a_den * SB * SB) hD2 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have hz2 : qOfScaled 0 (SA * SB) hD3 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
        exact (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hz1) (Q.add_zero _)) hz2) (Q.add_zero _)) (Q.eq_refl _)).symm
      have hre : Q.ofNat (n * n) * qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
           Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos))) ≈
          Q.ofNat (n * n) * (qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have ha : ∀ a b c d : Q, a + (b + c + d) ≈ (a + b) + c + d := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add
          (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h0eq)) (Q.eq_refl _)) (Q.eq_refl _))
      exact hmerge (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) 0 0
        (by simpa only [Int.add_zero] using h) (Q.le_of_le_of_eq hstep1 hre)
    | some ni =>
      rw [hfn] at h
      have hap_neg : ap_m < 0 := hms.2.1 (by change (findNegIdx H.neg_ms m 0).isSome = true; rw [hfn]; rfl)
      have hni := findNegIdx_some H.neg_ms m 0 ni hfn
      simp only [Nat.sub_zero] at hni
      let b_m := -ap_m
      let dc := 2 * ni; let ds := 2 * ni + 1
      let lC := lo.getD dc 0; let uC := hi.getD dc 0
      let lS := lo.getD ds 0; let uS := hi.getD ds 0
      let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
      let d_int : Int := 2 * (H.a_den : Int) * (SA : Int) * (SB : Int)
      let numC := b_m * (lC + uC) * (SA : Int) - 2 * (H.a_den : Int) * lamC * (SB : Int)
      let numS := b_m * (lS + uS) * (SA : Int) - 2 * (H.a_den : Int) * lamS * (SB : Int)
      obtain ⟨hchk, h⟩ := ite_none_eq_some h
      have p3 := (Bool.and_eq_true _ _).mp hchk
      have p2 := (Bool.and_eq_true _ _).mp p3.1
      have p1 := (Bool.and_eq_true _ _).mp p2.1
      have hloC := decide_eq_true_eq.mp p1.1; have hhiC := decide_eq_true_eq.mp p1.2
      have hloS := decide_eq_true_eq.mp p2.2; have hhiS := decide_eq_true_eq.mp p3.2
      have hinC := hin dc (by omega)
      have hinS := hin ds (by omega)
      have hdc_mod : dc % 2 = 0 := by omega
      have hdc_div : dc / 2 = ni := by omega
      have hds_mod : ds % 2 = 1 := by omega
      have hds_div : ds / 2 = ni := by omega
      simp only [hdc_mod, hdc_div, ↓reduceIte, hni.2.2] at hinC
      simp only [hds_mod, hds_div, show (1 = 0) ↔ False by decide, ↓reduceIte, hni.2.2] at hinS
      have hbm_nn : Q.zero ≤q qOfScaled b_m H.a_den hden := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le, b_m]; omega
      have hsecC := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gp_re m)
        (qOfScaled lC SB SB_pos) (qOfScaled uC SB SB_pos) lamC hbm_nn hinC.1 hinC.2
      have hsecS := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gp_im m)
        (qOfScaled lS SB SB_pos) (qOfScaled uS SB SB_pos) lamS hbm_nn hinS.1 hinS.2
      have hquad_eq : -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) ≈
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gp_re m * Gp_re m) +
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gp_im m * Gp_im m) := by
        have hneg_ap : -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) ≈
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) := by
          simp only [b_m, qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.mul_eq_mul hneg_ap (Q.eq_refl _)) (Q.left_distrib _ _ _)
      have hlinC := q_secant_lin_scaled b_m lC uC lamC H.a_den hden
      have hlinS := q_secant_lin_scaled b_m lS uS lamS H.a_den hden
      have hD_lin : 0 < 2 * H.a_den * SA * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos
      have hdC : Q.abs ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
          (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) - qOfScaled c_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinC (Q.eq_refl _)))
          (q_round_err_1 numC (2 * H.a_den * SA * SB) hD_lin c_i (by push_cast; exact hloC) (by push_cast; exact hhiC))
      have hdS : Q.abs ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
          (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) - qOfScaled s_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinS (Q.eq_refl _)))
          (q_round_err_1 numS (2 * H.a_den * SA * SB) hD_lin s_i (by push_cast; exact hloS) (by push_cast; exact hhiS))
      have hlr := hlin_round _ _ hdC hdS
      have hcomb_sec := Q.add_le_add hsecC hsecS
      have hsec_re : (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gp_re m)) +
          (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gp_im m)) ≈
          Q.ofNat (n * n) * (
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gp_re m +
            (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gp_im m) := by
        have ha : ∀ n2 n1 a1 b1 c1 a2 b2 c2 : Q,
            (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈ n2 * ((a1 + a2) + (b1 + b2)) + n1 * (c1 + c2) := by
          intro n2 n1 a1 b1 c1 a2 b2 c2
          have h1 : (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈
              (n2 * (a1 + b1) + n2 * (a2 + b2)) + (n1 * c1 + n1 * c2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          have h2 : (a1 + b1) + (a2 + b2) ≈ (a1 + a2) + (b1 + b2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2))
            (Q.left_distrib n1 _ _).symm)
        have hq_eq : Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) ≈
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 := by
          refine Q.eq_trans (Q.add_eq_add (q_secant_const_scaled b_m lC uC H.a_den hden) (q_secant_const_scaled b_m lS uS H.a_den hden)) ?_
          simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        have hlam_eq : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 := by
          have h1 : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamC then lamC * uC else lamC * lC) (SA * SB) hD3 := by
            split <;> exact q_lam_const_scaled _ _
          have h2 : (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamS then lamS * uS else lamS * lS) (SA * SB) hD3 := by
            split <;> exact q_lam_const_scaled _ _
          refine Q.eq_trans (Q.add_eq_add h1 h2) ?_
          simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (ha _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add hq_eq hlam_eq)) (Q.eq_refl _))
      have hstep1 := Q.le_trans (Q.le_of_eq_of_le hquad_eq (Q.le_of_le_of_eq hcomb_sec hsec_re)) (Q.add_le_add (Q.le_refl _) hlr)
      have hre : Q.ofNat (n * n) * (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
           Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos))) ≈
          Q.ofNat (n * n) * (qOfScaled 0 (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have ha : ∀ a b c d : Q, a + (b + c + d) ≈ (a + b) + c + d := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have hz0 : qOfScaled 0 (2 * H.a_den * SA * SA) hD1 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have h0eq : (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
            qOfScaled 2 SF SF_pos ≈
            qOfScaled 0 (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos :=
          Q.add_eq_add (Q.add_eq_add (Q.eq_trans (Q.zero_add _).symm (Q.add_eq_add hz0.symm (Q.eq_refl _))) (Q.eq_refl _)) (Q.eq_refl _)
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add
          (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h0eq)) (Q.eq_refl _)) (Q.eq_refl _))
      exact hmerge 0 (b_m * (-lC * uC - lS * uS))
        ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS))
        (by simpa only [Int.add_zero] using h) (Q.le_of_le_of_eq hstep1 hre)

theorem leaf_all_sound (H : CertHeader) (hH : checkHeaderAll H = true)
    (lo hi : List Int) (lf : LeafAll)
    (hlf : checkLeafAll H H.natRows lo hi lf = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_lf : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_lf * n) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts false H hH
  have htab_ok := hf.htab
  have hden := hf.hden
  unfold checkLeafAll at hlf
  dsimp only at hlf
  by_cases hpre : (decide (lf.lvl < H.errW_lvls.length) && (lo.length == 2 * H.neg_ms.length) && (hi.length == 2 * H.neg_ms.length)) = true
  · simp only [hpre, ↓reduceIte] at hlf
    have pp2 := (Bool.and_eq_true _ _).mp hpre
    have pp1 := (Bool.and_eq_true _ _).mp pp2.1
    have hlvl_lt : lf.lvl < H.errW_lvls.length := decide_eq_true_eq.mp pp1.1
    have hlo_len : lo.length = 2 * H.neg_ms.length := beq_iff_eq.mp pp1.2
    cases hco : checkLeafAllCoeffsGo H lo hi lf 0 H.tab.K 0 0 0 with
    | none => rw [hco] at hlf; simp at hlf
    | some trip =>
      rcases trip with ⟨sPSD, sNeg, sLam⟩
      rw [hco] at hlf; dsimp only at hlf
      by_cases hcst : (sPSD * (SB : Int) * (SB : Int) + sNeg * (SA : Int) * (SA : Int) +
          sLam * (2 * (H.a_den : Int) * (SA : Int) * (SB : Int))) * (SF : Int) ≤
          (lf.cstSF - 2 * (H.tab.K : Int)) * (2 * (H.a_den : Int) * (SA : Int) * (SA : Int) * (SB : Int) * (SB : Int))
      · simp only [hcst, ↓reduceIte] at hlf
        by_cases hhqsp : (checkHypAndQErr H.tab.K lf.kc lf.ks lf.hyp (H.errW_lvls.getD lf.lvl []) lf.qErrSF &&
            checkSplitCoeffs H.tab.K lf.kc lf.ks lf.sc) = true
        · simp only [hhqsp, ↓reduceIte] at hlf
          have ⟨hhq, hsp⟩ := (Bool.and_eq_true _ _).mp hhqsp
          cases hpt : checkPhiAux 2 lf.t0 lf.tMax 0 1 0 lf.pt with
          | none => rw [hpt] at hlf; simp at hlf
          | some res =>
            rcases res with ⟨phiHi, sHi, dualEnd⟩
            rw [hpt] at hlf
            cases hbins : sumBinsAllPhi (H.natRows.getD lf.lvl []) lf.sc lf.t0 lf.tMax lf.pt with
            | none => rw [hbins] at hlf; simp at hlf
            | some phiSum =>
              rw [hbins] at hlf
              have hbud_int := decide_eq_true_eq.mp hlf
              have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr lf.lvl hlvl_lt
              simp only [Nat.zero_add] at herrW
              have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat lf.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
              simp only [Nat.zero_add] at hshift
              obtain ⟨C_ker, hC_ker⟩ := kernel_to_fourier_all H hH
              obtain ⟨C_lin, hC_lin⟩ := kantorovich_phi_all H.tab htab_ok lf.lvl (H.errW_lvls.getD lf.lvl [])
                lf.kc lf.ks lf.hyp lf.qErrSF lf.sc (H.natRows.getD lf.lvl [])
                lf.t0 lf.tMax phiHi sHi dualEnd phiSum lf.pt herrW hhq hshift hsp hpt hbins
              let C_rnd_q : Q := Q.sumRange (fun j =>
                qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD j 0) SF SF_pos) + Q.abs (qOfScaled (lf.ks.getD j 0) SF SF_pos)) H.tab.K
              obtain ⟨C_rnd, hC_rnd⟩ := q_exists_nat_bound C_rnd_q
              let N_leaf : Nat := H.tab.N / 2 ^ lf.lvl
              have hN_pos : 0 < N_leaf := by
                unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
                have hlvl := herrW.1.1
                have hpow : 2 ^ H.tab.kN = 2 ^ lf.lvl * 2 ^ (H.tab.kN - lf.lvl) := by rw [← Nat.pow_add]; congr 1; omega
                dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lf.lvl)]
                exact two_pow_pos _
              have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
              let shiftSum : Int := (lf.t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + lf.qErrSF
              have hbud_q := q_leaf_budget_all N_leaf H.U_num hN_pos H.baseSF lf.cstSF (phiSum : Int) shiftSum hD1 hbud_int
              have hD_c1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
              have hD_c2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
              have hD_c3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
              have hcst_q := q_cst_bound H.a_den H.tab.K hden sPSD sNeg sLam lf.cstSF hD_c1 hD_c2 hD_c3 hcst
              refine ⟨C_ker + C_lin + C_rnd, fun n π hp hn => ?_⟩
              intro T B hB zh Gp_re Gp_im hin
              have hf_ker := hC_ker n π hp hn
              have hf_kant := hC_lin n π hp hn
              have hf_co := checkLeafAllCoeffsGo_sound H hH lo hi hlo_len lf 0 H.tab.K 0 0 0 sPSD sNeg sLam (by omega) hco
                n zh (normSq_psi _) T (rangeSum π 0) hin
              simp only [Nat.zero_add, Int.sub_zero] at hf_co
              have hcst_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcst_q
              have hswap : Q.sumRange (fun j =>
                    qOfScaled (lf.kc.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                    qOfScaled (lf.ks.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K ≈
                  Q.sumRange (fun i => Q.sumRange (fun m0 =>
                    qOfScaled (lf.kc.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                    qOfScaled (lf.ks.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n := by
                have h1 : Q.sumRange (fun j =>
                      qOfScaled (lf.kc.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                      qOfScaled (lf.ks.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K ≈
                    Q.sumRange (fun j => Q.sumRange (fun i =>
                      qOfScaled (lf.kc.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                      qOfScaled (lf.ks.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K := by
                  apply Q.sumRange_eq; intro j _
                  exact Q.eq_trans (Q.add_eq_add (Q.sumRange_mul_left _ _ n).symm (Q.sumRange_mul_left _ _ n).symm)
                    (Q.sumRange_add _ _ n).symm
                exact Q.eq_trans h1 (Q.sumRange_swap _ H.tab.K n)
              have hkant' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hswap) hf_kant
              have hrnd_n : Q.ofNat n * C_rnd_q ≤q Q.ofNat (C_rnd * n) := by
                have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hC_rnd
                exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
              have hco_bd := Q.le_trans hf_co (Q.add_le_add (Q.add_le_add hcst_n2 hkant') hrnd_n)
              have htot := Q.le_trans hf_ker (Q.add_le_add (Q.add_le_add (Q.le_refl _) hco_bd) (Q.le_refl _))
              have hbud_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbud_q
              have hre : Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
                  (Q.ofNat (n * n) * qOfScaled lf.cstSF SF SF_pos +
                    (Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) +
                      Q.ofNat (C_lin * n)) + Q.ofNat (C_rnd * n)) + Q.ofNat (C_ker * n) ≈
                  Q.ofNat (n * n) * (qOfScaled H.baseSF SF SF_pos + qOfScaled lf.cstSF SF SF_pos +
                    (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos)) +
                  Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                have ha : ∀ n2 b c k l r ck : Q, n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ n2 * (b + c + k) + (ck + l + r) :=
                  fun n2 b c k l r ck => by
                    have h1 : n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ ((n2 * b + n2 * c) + n2 * k) + (ck + l + r) := by
                      simp only [Q.add_def, Q.add, Q.eq]; grind
                    exact Q.eq_trans h1 (Q.add_eq_add
                      (Q.eq_trans (Q.add_eq_add (Q.left_distrib n2 b c).symm (Q.eq_refl _)) (Q.left_distrib n2 (b + c) k).symm)
                      (Q.eq_refl _))
                have hCeq : Q.ofNat (C_ker * n) + Q.ofNat (C_lin * n) + Q.ofNat (C_rnd * n) ≈ Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                  simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
                exact Q.eq_trans (ha _ _ _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hCeq)
              exact Q.le_trans (Q.le_of_le_of_eq htot hre) (Q.add_le_add hbud_n2 (Q.le_refl _))
        · simp only [hhqsp] at hlf; simp at hlf
      · simp only [hcst, ↓reduceIte] at hlf; simp at hlf
  · simp only [hpre] at hlf; simp at hlf

/-! ### 4.3 `Leaf53`, `checkChunk53`, and `leaf_53_sound` -/

structure Leaf53 where
  alp : List Int
  bep : List Int
  alm : List Int
  bem : List Int
  lam : List Int
  kcE : List Int
  ksE : List Int
  hypE : List Int
  kcO : List Int
  ksO : List Int
  hypO : List Int
  cstSF : Int
  lvl : Nat
  qErrE_SF : Int
  qErrO_SF : Int
  scE : SplitCoeffs
  scO : SplitCoeffs
  t0E : Nat
  tME : Nat
  t0O : Nat
  tMO : Nat
  ptE : PhiTree
  ptO : PhiTree

def checkLeaf53CoeffsGo (H : CertHeader) (lo hi : List Int) (lf : Leaf53) :
    Nat → Nat → Int → Int → Int → Option (Int × Int × Int)
  | _, 0, sPSD, sNeg, sLam => some (sPSD, sNeg, sLam)
  | i, rem + 1, sPSD, sNeg, sLam =>
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0
    let am_m := H.am_nums.getD m 0
    let alp_i := lf.alp.getD i 0; let bep_i := lf.bep.getD i 0
    let cE_i := lf.kcE.getD i 0; let sE_i := lf.ksE.getD i 0
    let cO_i := lf.kcO.getD i 0; let sO_i := lf.ksO.getD i 0
    let dO : Int := (H.a_den : Int) * (SA : Int)
    let eCO := (-ap_m * alp_i) * (SF : Int) - cO_i * dO
    let eSO := (-ap_m * bep_i) * (SF : Int) - sO_i * dO
    if (-dO ≤ eCO) && (eCO ≤ dO) && (-dO ≤ eSO) && (eSO ≤ dO) then
      let sPSD_p := sPSD + ap_m * (alp_i * alp_i + bep_i * bep_i)
      match findNegIdx H.neg_ms m 0 with
      | none =>
        let alm_i := lf.alm.getD i 0; let bem_i := lf.bem.getD i 0
        let numCE := -ap_m * alp_i - am_m * alm_i
        let numSE := -ap_m * bep_i - am_m * bem_i
        let eCE := numCE * (SF : Int) - cE_i * dO
        let eSE := numSE * (SF : Int) - sE_i * dO
        if (-dO ≤ eCE) && (eCE ≤ dO) && (-dO ≤ eSE) && (eSE ≤ dO) then
          checkLeaf53CoeffsGo H lo hi lf (i + 1) rem (sPSD_p + am_m * (alm_i * alm_i + bem_i * bem_i)) sNeg sLam
        else none
      | some ni =>
        let b_m := -am_m
        let dc := 2 * ni; let ds := 2 * ni + 1
        let lC := lo.getD dc 0; let uC := hi.getD dc 0
        let lS := lo.getD ds 0; let uS := hi.getD ds 0
        let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
        let dE : Int := 2 * (H.a_den : Int) * (SA : Int) * (SB : Int)
        let numCE := -2 * ap_m * alp_i * (SB : Int) + b_m * (lC + uC) * (SA : Int) - 2 * (H.a_den : Int) * lamC * (SB : Int)
        let numSE := -2 * ap_m * bep_i * (SB : Int) + b_m * (lS + uS) * (SA : Int) - 2 * (H.a_den : Int) * lamS * (SB : Int)
        let eCE := numCE * (SF : Int) - cE_i * dE
        let eSE := numSE * (SF : Int) - sE_i * dE
        if (-dE ≤ eCE) && (eCE ≤ dE) && (-dE ≤ eSE) && (eSE ≤ dE) then
          let lamTerm := (if 0 ≤ lamC then lamC * uC else lamC * lC) +
                         (if 0 ≤ lamS then lamS * uS else lamS * lS)
          checkLeaf53CoeffsGo H lo hi lf (i + 1) rem sPSD_p (sNeg + b_m * (-lC * uC - lS * uS)) (sLam + lamTerm)
        else none
    else none

def checkLeaf53 (H : CertHeader) (nrows : List (List FlatRow))
    (lo hi : List Int) (lf : Leaf53) : Bool :=
  let K := H.tab.K
  if lf.lvl < H.errW_lvls.length && lo.length == 2 * H.neg_ms.length && hi.length == 2 * H.neg_ms.length then
    match checkLeaf53CoeffsGo H lo hi lf 0 K 0 0 0 with
    | none => false
    | some (sPSD, sNeg, sLam) =>
      let ad : Int := (H.a_den : Int)
      let sa : Int := (SA : Int); let sb : Int := (SB : Int); let sf : Int := (SF : Int)
      let denom_cst := 2 * ad * sa * sa * sb * sb
      let num_cst := (sPSD * sb * sb + sNeg * sa * sa + sLam * (2 * ad * sa * sb)) * sf
      if num_cst ≤ (lf.cstSF - 2 * (K : Int)) * denom_cst then
        let errW := H.errW_lvls.getD lf.lvl []
        let fr := nrows.getD lf.lvl []
        if checkHypAndQErr K lf.kcE lf.ksE lf.hypE errW lf.qErrE_SF &&
           checkHypAndQErr K lf.kcO lf.ksO lf.hypO errW lf.qErrO_SF &&
           checkSplitCoeffs K lf.kcE lf.ksE lf.scE &&
           checkSplitCoeffs K lf.kcO lf.ksO lf.scO then
          match checkPhiAux 4 lf.t0E lf.tME 0 1 0 lf.ptE, checkPhiAux 4 lf.t0O lf.tMO 0 1 0 lf.ptO with
          | some (_, _, dualE), some (_, _, dualO) =>
            match sumBins53Phi fr lf.scE lf.scO lf.t0E lf.tME lf.t0O lf.tMO lf.ptE lf.ptO with
            | none => false
            | some phiSum =>
              let N_leaf : Int := ((H.tab.N / 2 ^ lf.lvl : Nat) : Int)
              let shiftSum : Int := (lf.t0E : Int) + (lf.t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
                2 * ((dualE : Int) + (dualO : Int)) + lf.qErrE_SF + lf.qErrO_SF
              decide ((phiSum : Int) + (2 * (H.baseSF + lf.cstSF) + shiftSum) * (N_leaf * (SSL : Int)) ≤
                      (H.U_num : Int) * (200 * N_leaf * (SSL : Int)))
          | _, _ => false
        else false
      else false
  else false

def checkChunk53Go (H : CertHeader) (nrows : List (List FlatRow)) :
    List (List Int × List Int × Leaf53) → Bool
  | [] => true
  | (lo, hi, lf) :: rest => checkLeaf53 H nrows lo hi lf && checkChunk53Go H nrows rest

def checkChunk53 (H : CertHeader) (chunk : List (List Int × List Int × Leaf53)) : Bool :=
  checkChunk53Go H H.natRows chunk

private theorem fe_plus_fo_abs_le_n (π : Nat → Nat) (f : Nat → Q) (n : Nat)
    (hf : ∀ j, j < n → Q.abs (f j) ≤q Q.one) :
    Q.abs (Q.sumRange (fun j => if π j % 2 = 0 then f j else Q.zero) n) +
    Q.abs (Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else f j) n) ≤q Q.ofNat n := by
  have hE := Q.abs_sumRange_le (fun j => if π j % 2 = 0 then f j else Q.zero) n
  have hO := Q.abs_sumRange_le (fun j => if π j % 2 = 0 then Q.zero else f j) n
  have hsum := Q.add_le_add hE hO
  have hcomb := (Q.sumRange_add
    (fun j => Q.abs (if π j % 2 = 0 then f j else Q.zero))
    (fun j => Q.abs (if π j % 2 = 0 then Q.zero else f j)) n).symm
  have hpw := Q.sumRange_add_le
    (fun j => Q.abs (if π j % 2 = 0 then f j else Q.zero) + Q.abs (if π j % 2 = 0 then Q.zero else f j))
    (fun _ => Q.one) n (fun j hj => by
      split
      · exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) (Q.add_zero _)) (hf j hj)
      · exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide) (Q.eq_refl _)) (Q.zero_add _)) (hf j hj))
  exact Q.le_trans (Q.le_of_le_of_eq hsum hcomb)
    (Q.le_of_le_of_eq hpw (Q.eq_trans (Q.sumRange_const Q.one n) (Q.mul_one _)))

private theorem gp_eq_fe_fo_plus_end (π : Nat → Nat) (f : Nat → Q) (n : Nat) :
    Q.sumRange f (n + 1) ≈
    Q.sumRange (fun j => if π j % 2 = 0 then f j else Q.zero) n +
    Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else f j) n + f n := by
  simp only [Q.sumRange]
  apply Q.add_eq_add _ (Q.eq_refl _)
  refine Q.eq_trans (Q.sumRange_eq f
    (fun j => (if π j % 2 = 0 then f j else Q.zero) + (if π j % 2 = 0 then Q.zero else f j)) n
    (fun j _ => by
      split
      · exact (Q.add_zero _).symm
      · exact (Q.zero_add _).symm)) ?_
  exact Q.sumRange_add _ _ n

private theorem lin_53_coord_bound (n C_c : Nat) (kp km kE_r kO_r Gp Gm FE FO end_v : Q)
    (hGp : Gp ≈ FE + FO + end_v) (hend : Q.abs end_v ≤q Q.one)
    (hGm : Q.abs (Gm - FE) ≤q Q.ofNat C_c)
    (hdE : Q.abs ((kp + km) - kE_r) ≤q qOfScaled 1 SF SF_pos)
    (hdO : Q.abs (kp - kO_r) ≤q qOfScaled 1 SF SF_pos)
    (hFEFO : Q.abs FE + Q.abs FO ≤q Q.ofNat n) :
    kp * Gp + km * Gm ≤q
      (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * Q.ofNat n +
      ((qOfScaled 1 SF SF_pos + Q.abs kO_r) +
       (qOfScaled 2 SF SF_pos + Q.abs kE_r + Q.abs kO_r) * Q.ofNat C_c) := by
  -- 1. Bound |kp| ≤ 1/SF + |kO_r| and |km| ≤ 2/SF + |kE_r| + |kO_r|
  have hkp_bd : Q.abs kp ≤q qOfScaled 1 SF SF_pos + Q.abs kO_r := by
    have hsp : kp ≈ (kp - kO_r) + kO_r := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.abs_add_le _ _)) (Q.add_le_add hdO (Q.le_refl _))
  have hkm_bd : Q.abs km ≤q qOfScaled 2 SF SF_pos + Q.abs kE_r + Q.abs kO_r := by
    have hsp : km ≈ (((kp + km) - kE_r) + (-(kp - kO_r))) + (kE_r + -kO_r) := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have h1 := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.abs_add_le _ _))
      (Q.add_le_add (Q.abs_add_le _ _) (Q.abs_add_le _ _))
    have h2 : Q.abs ((kp + km) - kE_r) + Q.abs (-(kp - kO_r)) ≤q qOfScaled 2 SF SF_pos := by
      have ha := Q.add_le_add hdE (Q.le_of_eq_of_le (Q.abs_neg _) hdO)
      exact Q.le_of_le_of_eq ha (by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; decide)
    have h3 : Q.abs kE_r + Q.abs (-kO_r) ≈ Q.abs kE_r + Q.abs kO_r :=
      Q.add_eq_add (Q.eq_refl _) (Q.abs_neg _)
    exact Q.le_of_le_of_eq (Q.le_trans h1 (Q.add_le_add h2 (Q.le_of_eq_of_le h3 (Q.le_refl _))))
      (Q.add_assoc _ _ _).symm
  -- 2. Split kp * Gp and km * Gm into (kp + km) * FE + kp * FO + errors
  have h1 : kp * Gp ≤q kp * FE + kp * FO + Q.abs kp := by
    have heq : kp * Gp ≈ (kp * FE + kp * FO) + kp * end_v :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl kp) hGp)
        (Q.eq_trans (Q.left_distrib kp (FE + FO) end_v) (Q.add_eq_add (Q.left_distrib kp FE FO) (Q.eq_refl _)))
    have he : kp * end_v ≤q Q.abs kp :=
      Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg kp) hend)) (Q.mul_one _)
    exact Q.le_of_eq_of_le heq (Q.add_le_add (Q.le_refl _) he)
  have h2 : km * Gm ≤q km * FE + Q.abs km * Q.ofNat C_c := by
    have heq : km * Gm ≈ km * FE + km * (Gm - FE) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    have he : km * (Gm - FE) ≤q Q.abs km * Q.ofNat C_c :=
      Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg km) hGm)
    exact Q.le_of_eq_of_le heq (Q.add_le_add (Q.le_refl _) he)
  -- 3. Round (kp + km) -> kE_r and kp -> kO_r using linear_round_bound + |FE| + |FO| ≤ n
  have hE_rnd := linear_round_bound (kp + km) kE_r FE (Q.abs FE) hdE (Q.le_refl _)
  have hO_rnd := linear_round_bound kp kO_r FO (Q.abs FO) hdO (Q.le_refl _)
  have hEO_rnd : (kp + km) * FE + kp * FO ≤q (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * Q.ofNat n := by
    have ha := Q.add_le_add hE_rnd hO_rnd
    have hre : (kE_r * FE + qOfScaled 1 SF SF_pos * Q.abs FE) + (kO_r * FO + qOfScaled 1 SF SF_pos * Q.abs FO) ≈
        (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * (Q.abs FE + Q.abs FO) := by
      have h1' : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      exact Q.eq_trans (h1' _ _ _ _) (Q.add_eq_add (Q.eq_refl _) (Q.left_distrib _ _ _).symm)
    have hff := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide : Q.zero ≤q qOfScaled 1 SF SF_pos) hFEFO
    exact Q.le_trans (Q.le_of_le_of_eq ha hre) (Q.add_le_add (Q.le_refl _) hff)
  -- 4. Combine everything
  have hcomb := Q.add_le_add h1 h2
  have hre1 : (kp * FE + kp * FO + Q.abs kp) + (km * FE + Q.abs km * Q.ofNat C_c) ≈
      ((kp + km) * FE + kp * FO) + (Q.abs kp + Q.abs km * Q.ofNat C_c) := by
    have h1' : (kp * FE + kp * FO + Q.abs kp) + (km * FE + Q.abs km * Q.ofNat C_c) ≈
        ((kp * FE + km * FE) + kp * FO) + (Q.abs kp + Q.abs km * Q.ofNat C_c) := by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    have h2' : kp * FE + km * FE ≈ (kp + km) * FE := by
      simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    exact Q.eq_trans h1' (Q.add_eq_add (Q.add_eq_add h2' (Q.eq_refl _)) (Q.eq_refl _))
  have herr_bd : Q.abs kp + Q.abs km * Q.ofNat C_c ≤q
      (qOfScaled 1 SF SF_pos + Q.abs kO_r) + (qOfScaled 2 SF SF_pos + Q.abs kE_r + Q.abs kO_r) * Q.ofNat C_c :=
    Q.add_le_add hkp_bd (Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hkm_bd)
  exact Q.le_trans (Q.le_of_le_of_eq hcomb hre1) (Q.add_le_add hEO_rnd herr_bd)

private theorem checkLeaf53CoeffsGo_sound (H : CertHeader) (hH : checkHeader53 H = true)
    (lo hi : List Int) (hlo : lo.length = 2 * H.neg_ms.length) (lf : Leaf53) (C_c : Nat) :
    let hden : 0 < H.a_den := checkHeaderCore_den true H hH
    let hD1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
    let hD2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
    let hD3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
    ∀ (i rem : Nat) (sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 : Int),
      i + rem ≤ H.tab.K →
      checkLeaf53CoeffsGo H lo hi lf i rem sPSD0 sNeg0 sLam0 = some (sPSD1, sNeg1, sLam1) →
      ∀ (n c : Nat) (π : Nat → Nat) (zh : QC) (hu : normSq zh ≈ Q.one) (T : Nat),
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
        let FO_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).re) n
        let FO_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).im) n
        (∀ m, m ≤ H.tab.K → Q.abs (Gm_re m - FE_re m) ≤q Q.ofNat C_c ∧ Q.abs (Gm_im m - FE_im m) ≤q Q.ofNat C_c) →
        inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gm_re (H.neg_ms.getD (d / 2) 0) else Gm_im (H.neg_ms.getD (d / 2) 0)) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) rem ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * (rem : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
           qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
          (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
           qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) rem +
        Q.ofNat n * Q.sumRange (fun j =>
          ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) +
           (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c) +
          ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) +
           (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c)) rem := by
  intro hden hD1 hD2 hD3 i rem
  induction rem generalizing i with
  | zero =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 _ h n c π zh _ T _ _ _ _ _ _ _ _ _ _
    simp only [checkLeaf53CoeffsGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Q.sumRange, Int.sub_self, Int.ofNat_zero, Int.mul_zero]
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.mul, Q.le]; grind
  | succ rem ih =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 hleK h n c π zh hu T Gp_re Gp_im Gm_re Gm_im FE_re FE_im FO_re FO_im hcan hin
    have hf := checkHeaderCore_facts true H hH
    have hms := checkModeSignsGo_sound true H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hf.hsigns i (by omega)
    simp only [Nat.zero_add, ↓reduceIte] at hms
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0; let am_m := H.am_nums.getD m 0
    let alp_i := lf.alp.getD i 0; let bep_i := lf.bep.getD i 0
    let cE_i := lf.kcE.getD i 0; let sE_i := lf.ksE.getD i 0
    let cO_i := lf.kcO.getD i 0; let sO_i := lf.ksO.getD i 0
    let C_mode_i : Q :=
      ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) +
       (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled cE_i SF SF_pos) + Q.abs (qOfScaled cO_i SF SF_pos)) * Q.ofNat C_c) +
      ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) +
       (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled sE_i SF SF_pos) + Q.abs (qOfScaled sO_i SF SF_pos)) * Q.ofNat C_c)
    -- Reusable mode linear combination + rounding step
    have hlin53 : ∀ (kpC kpS kmC kmS : Q),
        Q.abs ((kpC + kmC) - qOfScaled cE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.abs (kpC - qOfScaled cO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.abs ((kpS + kmS) - qOfScaled sE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.abs (kpS - qOfScaled sO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m) ≤q
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode_i := by
      intro kpC kpS kmC kmS hdCE hdCO hdSE hdSO
      have hGp_re_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n
      have hGp_im_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n
      have hFEFO_re := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n
        (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _))
      have hFEFO_im := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n
        (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _))
      have hcan_m := hcan m (by omega)
      have hC := lin_53_coord_bound n C_c kpC kmC (qOfScaled cE_i SF SF_pos) (qOfScaled cO_i SF SF_pos)
        (Gp_re m) (Gm_re m) (FE_re m) (FO_re m) (zetaPhase zh T m (rangeSum π 0 n)).re
        hGp_re_eq (unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _)) hcan_m.1 hdCE hdCO hFEFO_re
      have hS := lin_53_coord_bound n C_c kpS kmS (qOfScaled sE_i SF SF_pos) (qOfScaled sO_i SF SF_pos)
        (Gp_im m) (Gm_im m) (FE_im m) (FO_im m) (zetaPhase zh T m (rangeSum π 0 n)).im
        hGp_im_eq (unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _)) hcan_m.2 hdSE hdSO hFEFO_im
      have hsum := Q.add_le_add hC hS
      have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hsum
      have hL_eq : Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m) ≈
          Q.ofNat n * ((kpC * Gp_re m + kmC * Gm_re m) + (kpS * Gp_im m + kmS * Gm_im m)) := by
        have h1 : (kpC * Gp_re m + kpS * Gp_im m) + (kmC * Gm_re m + kmS * Gm_im m) ≈
            (kpC * Gp_re m + kmC * Gm_re m) + (kpS * Gp_im m + kmS * Gm_im m) := by
          simp only [Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h1)
      have hR_eq : Q.ofNat n * (((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled cO_i SF SF_pos * FO_re m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n +
              ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) +
               (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled cE_i SF SF_pos) + Q.abs (qOfScaled cO_i SF SF_pos)) * Q.ofNat C_c)) +
            ((qOfScaled sE_i SF SF_pos * FE_im m + qOfScaled sO_i SF SF_pos * FO_im m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n +
              ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) +
               (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled sE_i SF SF_pos) + Q.abs (qOfScaled sO_i SF SF_pos)) * Q.ofNat C_c))) ≈
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode_i := by
        have hpoly : ∀ nQ cE cO r mC sE sO mS : Q,
            nQ * (((cE + cO) + r + mC) + ((sE + sO) + r + mS)) ≈
              nQ * (r + r) + nQ * ((cE + sE) + (cO + sO)) + nQ * (mC + mS) := fun nQ cE cO r mC sE sO mS => by
          have h1 : ((cE + cO) + r + mC) + ((sE + sO) + r + mS) ≈ (r + r) + ((cE + sE) + (cO + sO)) + (mC + mS) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl nQ) h1)
            (Q.eq_trans (Q.left_distrib nQ _ _) (Q.add_eq_add (Q.left_distrib nQ _ _) (Q.eq_refl _)))
        have h2n : Q.ofNat n * (qOfScaled 1 SF SF_pos * Q.ofNat n + qOfScaled 1 SF SF_pos * Q.ofNat n) ≈
            Q.ofNat (n * n) * qOfScaled 2 SF SF_pos := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.eq_trans (hpoly (Q.ofNat n) _ _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add h2n (Q.eq_refl _)) (Q.eq_refl _))
      exact Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hmul hR_eq)
    -- Merge step `i` with `ih`
    have hmerge : ∀ (dPSD dNeg dLam : Int),
        checkLeaf53CoeffsGo H lo hi lf (i + 1) rem (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) = some (sPSD1, sNeg1, sLam1) →
        -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
        -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m) ≤q
          Q.ofNat (n * n) * (
            qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 +
            qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
            qOfScaled dLam (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode_i →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) (rem + 1) ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
           qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
          (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
           qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) (rem + 1) +
        Q.ofNat n * Q.sumRange (fun j =>
          ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) +
           (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c) +
          ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) +
           (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c)) (rem + 1) := by
      intro dPSD dNeg dLam hrest hstep
      have hih := ih (i + 1) (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) sPSD1 sNeg1 sLam1 (by omega) hrest n c π zh hu T hcan hin
      have hshL := Q.sumRange_shift (fun j =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
        -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) rem
      have hsh1 := Q.sumRange_shift (fun j =>
        (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
         qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
        (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
         qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) rem
      have hsh2 := Q.sumRange_shift (fun j =>
        ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) +
         (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c) +
        ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) +
         (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c)) rem
      have hih' : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1)) +
            -(Q.divPos (qOfScaled (H.am_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gm_re (i + (j + 1) + 1) * Gm_re (i + (j + 1) + 1) + Gm_im (i + (j + 1) + 1) * Gm_im (i + (j + 1) + 1))) rem ≤q
          Q.ofNat (n * n) * (
            qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 +
            qOfScaled (2 * (rem : Int)) SF SF_pos) +
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + (j + 1)) 0) SF SF_pos * FE_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksE.getD (i + (j + 1)) 0) SF SF_pos * FE_im (i + (j + 1) + 1)) +
            (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos * FO_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos * FO_im (i + (j + 1) + 1))) rem +
          Q.ofNat n * Q.sumRange (fun j =>
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + (j + 1)) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos)) * Q.ofNat C_c) +
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + (j + 1)) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos)) * Q.ofNat C_c)) rem := by
        simpa only [show ∀ j, i + 1 + j = i + (j + 1) by intro j; omega] using hih
      have hadd := Q.add_le_add hstep hih'
      have hcomb_q : ∀ (a1 b1 c1 a2 b2 c2 : Q), (a1 + b1 + c1) + (a2 + b2 + c2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) :=
        fun a1 b1 c1 a2 b2 c2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
      have hqadd : ∀ (x y : Int) (D : Nat) (hD : 0 < D), qOfScaled x D hD + qOfScaled y D hD ≈ qOfScaled (x + y) D hD :=
        fun x y D hD => by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hC1 : (qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 + qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled dLam (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
                 (qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
                  qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 + qOfScaled (2 * (rem : Int)) SF SF_pos) ≈
                 qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
                 qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
                 qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos := by
        have h4 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Q,
            (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) :=
          fun a1 b1 c1 d1 a2 b2 c2 d2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have e1 : dPSD + (sPSD1 - (sPSD0 + dPSD)) = sPSD1 - sPSD0 := by omega
        have e2 : dNeg + (sNeg1 - (sNeg0 + dNeg)) = sNeg1 - sNeg0 := by omega
        have e3 : dLam + (sLam1 - (sLam0 + dLam)) = sLam1 - sLam0 := by omega
        have e4 : (2 : Int) + 2 * (rem : Int) = 2 * ((rem + 1 : Nat) : Int) := by push_cast; omega
        refine Q.eq_trans (h4 _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add ?_ ?_) ?_) ?_)
        · rw [← e1]; exact hqadd _ _ _ _
        · rw [← e2]; exact hqadd _ _ _ _
        · rw [← e3]; exact hqadd _ _ _ _
        · rw [← e4]; exact hqadd _ _ _ _
      have hR1 : Q.ofNat (n * n) * _ + Q.ofNat (n * n) * _ ≈
          Q.ofNat (n * n) * (qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hC1)
      have hR2 : Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
            (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + (j + 1)) 0) SF SF_pos * FE_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksE.getD (i + (j + 1)) 0) SF SF_pos * FE_im (i + (j + 1) + 1)) +
            (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos * FO_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos * FO_im (i + (j + 1) + 1))) rem ≈
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
             qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
            (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
             qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [cE_i, sE_i, cO_i, sO_i, m, Nat.add_zero] using Q.eq_symm hsh1
      have hR3 : Q.ofNat n * C_mode_i +
          Q.ofNat n * Q.sumRange (fun j =>
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + (j + 1)) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos)) * Q.ofNat C_c) +
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + (j + 1)) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos)) * Q.ofNat C_c)) rem ≈
          Q.ofNat n * Q.sumRange (fun j =>
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c) +
            ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) +
             (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos)) * Q.ofNat C_c)) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [C_mode_i, cE_i, sE_i, cO_i, sO_i, m, Nat.add_zero] using Q.eq_symm hsh2
      have hL_eq : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
            -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) (rem + 1) ≈
          (-(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
           -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m)) +
          Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1)) +
            -(Q.divPos (qOfScaled (H.am_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gm_re (i + (j + 1) + 1) * Gm_re (i + (j + 1) + 1) + Gm_im (i + (j + 1) + 1) * Gm_im (i + (j + 1) + 1))) rem := by
        simpa only [ap_m, am_m, m, Nat.add_zero] using hshL
      exact Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hadd (Q.eq_trans (hcomb_q _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add hR1 hR2) hR3)))
    -- Unfold `checkLeaf53CoeffsGo`
    unfold checkLeaf53CoeffsGo at h
    dsimp only at h
    let dO : Int := (H.a_den : Int) * (SA : Int)
    obtain ⟨hchkO, h⟩ := ite_none_eq_some h
    have po3 := (Bool.and_eq_true _ _).mp hchkO
    have po2 := (Bool.and_eq_true _ _).mp po3.1
    have po1 := (Bool.and_eq_true _ _).mp po2.1
    have hloCO := decide_eq_true_eq.mp po1.1; have hhiCO := decide_eq_true_eq.mp po1.2
    have hloSO := decide_eq_true_eq.mp po2.2; have hhiSO := decide_eq_true_eq.mp po3.2
    have hap_nn : 0 ≤ ap_m := hms.1
    have hpsd_p := psd_scaled_bound' n (qOfScaled ap_m H.a_den hden) (Gp_re m) (Gp_im m)
      (qOfScaled alp_i SA SA_pos) (qOfScaled bep_i SA SA_pos)
      (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
    have hconst_p := q_psd_const_scaled ap_m alp_i bep_i H.a_den hden
    have hdCO : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) - qOfScaled cO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
      Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_neg_mul_scaled ap_m alp_i H.a_den hden) (Q.eq_refl _)))
        (q_round_err_1 (-ap_m * alp_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) cO_i (by push_cast; exact hloCO) (by push_cast; exact hhiCO))
    have hdSO : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) - qOfScaled sO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
      Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_neg_mul_scaled ap_m bep_i H.a_den hden) (Q.eq_refl _)))
        (q_round_err_1 (-ap_m * bep_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) sO_i (by push_cast; exact hloSO) (by push_cast; exact hhiSO))
    cases hfn : findNegIdx H.neg_ms m 0 with
    | none =>
      rw [hfn] at h
      have ham_nn : 0 ≤ am_m := hms.2.2 (by change (findNegIdx H.neg_ms m 0).isSome = false; rw [hfn]; rfl)
      let alm_i := lf.alm.getD i 0; let bem_i := lf.bem.getD i 0
      let numCE := -ap_m * alp_i - am_m * alm_i
      let numSE := -ap_m * bep_i - am_m * bem_i
      obtain ⟨hchkE, h⟩ := ite_none_eq_some h
      have pe3 := (Bool.and_eq_true _ _).mp hchkE
      have pe2 := (Bool.and_eq_true _ _).mp pe3.1
      have pe1 := (Bool.and_eq_true _ _).mp pe2.1
      have hloCE := decide_eq_true_eq.mp pe1.1; have hhiCE := decide_eq_true_eq.mp pe1.2
      have hloSE := decide_eq_true_eq.mp pe2.2; have hhiSE := decide_eq_true_eq.mp pe3.2
      have hpsd_m := psd_scaled_bound' n (qOfScaled am_m H.a_den hden) (Gm_re m) (Gm_im m)
        (qOfScaled alm_i SA SA_pos) (qOfScaled bem_i SA SA_pos)
        (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      have hconst_m := q_psd_const_scaled am_m alm_i bem_i H.a_den hden
      have hdCE : Q.abs ((-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) +
          -(qOfScaled am_m H.a_den hden * qOfScaled alm_i SA SA_pos)) - qOfScaled cE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_pos_lin_scaled ap_m alp_i am_m alm_i H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 numCE (H.a_den * SA) (Nat.mul_pos hden SA_pos) cE_i (by push_cast; exact hloCE) (by push_cast; exact hhiCE))
      have hdSE : Q.abs ((-(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) +
          -(qOfScaled am_m H.a_den hden * qOfScaled bem_i SA SA_pos)) - qOfScaled sE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_pos_lin_scaled ap_m bep_i am_m bem_i H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 numSE (H.a_den * SA) (Nat.mul_pos hden SA_pos) sE_i (by push_cast; exact hloSE) (by push_cast; exact hhiSE))
      have hlr := hlin53 _ _ _ _ hdCE hdCO hdSE hdSO
      have hadd_pm := Q.add_le_add hpsd_p hpsd_m
      have hre_pm : (Q.ofNat (n * n) * (Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled alp_i SA SA_pos * qOfScaled alp_i SA SA_pos + qOfScaled bep_i SA SA_pos * qOfScaled bep_i SA SA_pos)) +
          Q.ofNat n * (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) * Gp_re m + -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) * Gp_im m)) +
          (Q.ofNat (n * n) * (Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled alm_i SA SA_pos * qOfScaled alm_i SA SA_pos + qOfScaled bem_i SA SA_pos * qOfScaled bem_i SA SA_pos)) +
          Q.ofNat n * (-(qOfScaled am_m H.a_den hden * qOfScaled alm_i SA SA_pos) * Gm_re m + -(qOfScaled am_m H.a_den hden * qOfScaled bem_i SA SA_pos) * Gm_im m)) ≈
          Q.ofNat (n * n) * qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat n * (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) * Gp_re m + -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) * Gp_im m) +
           Q.ofNat n * (-(qOfScaled am_m H.a_den hden * qOfScaled alm_i SA SA_pos) * Gm_re m + -(qOfScaled am_m H.a_den hden * qOfScaled bem_i SA SA_pos) * Gm_im m)) := by
        have ha : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have hcp : Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled alp_i SA SA_pos * qOfScaled alp_i SA SA_pos + qOfScaled bep_i SA SA_pos * qOfScaled bep_i SA SA_pos) +
            Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled alm_i SA SA_pos * qOfScaled alm_i SA SA_pos + qOfScaled bem_i SA SA_pos * qOfScaled bem_i SA SA_pos) ≈
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 :=
          Q.eq_trans (Q.add_eq_add hconst_p hconst_m) (by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind)
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hcp)) (Q.eq_refl _))
      have hstep1 := Q.le_trans (Q.le_of_le_of_eq hadd_pm hre_pm) (Q.add_le_add (Q.le_refl _) hlr)
      have hre2 : Q.ofNat (n * n) * qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                        (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
           Q.ofNat n * C_mode_i) ≈
          Q.ofNat (n * n) * (qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode_i := by
        have ha : ∀ a b c d : Q, a + (b + c + d) ≈ (a + b) + c + d := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have hz1 : qOfScaled 0 (2 * H.a_den * SB * SB) hD2 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have hz2 : qOfScaled 0 (SA * SB) hD3 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
        have h0eq : qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 + qOfScaled 2 SF SF_pos ≈
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos :=
          (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hz1) (Q.add_zero _)) hz2) (Q.add_zero _)) (Q.eq_refl _)).symm
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add
          (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h0eq)) (Q.eq_refl _)) (Q.eq_refl _))
      have hassoc : sPSD0 + ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i) =
          sPSD0 + (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) := Int.add_assoc _ _ _
      exact hmerge (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) 0 0
        (by rw [← hassoc]; simpa only [Int.add_zero] using h) (Q.le_of_le_of_eq hstep1 hre2)
    | some ni =>
      rw [hfn] at h
      have ham_neg : am_m < 0 := hms.2.1 (by change (findNegIdx H.neg_ms m 0).isSome = true; rw [hfn]; rfl)
      have hni := findNegIdx_some H.neg_ms m 0 ni hfn
      simp only [Nat.sub_zero] at hni
      let b_m := -am_m
      let dc := 2 * ni; let ds := 2 * ni + 1
      let lC := lo.getD dc 0; let uC := hi.getD dc 0
      let lS := lo.getD ds 0; let uS := hi.getD ds 0
      let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
      let dE : Int := 2 * (H.a_den : Int) * (SA : Int) * (SB : Int)
      let numCE := -2 * ap_m * alp_i * (SB : Int) + b_m * (lC + uC) * (SA : Int) - 2 * (H.a_den : Int) * lamC * (SB : Int)
      let numSE := -2 * ap_m * bep_i * (SB : Int) + b_m * (lS + uS) * (SA : Int) - 2 * (H.a_den : Int) * lamS * (SB : Int)
      obtain ⟨hchkE, h⟩ := ite_none_eq_some h
      have pe3 := (Bool.and_eq_true _ _).mp hchkE
      have pe2 := (Bool.and_eq_true _ _).mp pe3.1
      have pe1 := (Bool.and_eq_true _ _).mp pe2.1
      have hloCE := decide_eq_true_eq.mp pe1.1; have hhiCE := decide_eq_true_eq.mp pe1.2
      have hloSE := decide_eq_true_eq.mp pe2.2; have hhiSE := decide_eq_true_eq.mp pe3.2
      have hinC := hin dc (by omega)
      have hinS := hin ds (by omega)
      have hdc_mod : dc % 2 = 0 := by omega
      have hdc_div : dc / 2 = ni := by omega
      have hds_mod : ds % 2 = 1 := by omega
      have hds_div : ds / 2 = ni := by omega
      simp only [hdc_mod, hdc_div, ↓reduceIte, hni.2.2] at hinC
      simp only [hds_mod, hds_div, show (1 = 0) ↔ False by decide, ↓reduceIte, hni.2.2] at hinS
      have hbm_nn : Q.zero ≤q qOfScaled b_m H.a_den hden := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le, b_m]; omega
      have hsecC := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gm_re m)
        (qOfScaled lC SB SB_pos) (qOfScaled uC SB SB_pos) lamC hbm_nn hinC.1 hinC.2
      have hsecS := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gm_im m)
        (qOfScaled lS SB SB_pos) (qOfScaled uS SB SB_pos) lamS hbm_nn hinS.1 hinS.2
      have hquad_m : -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m) ≈
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gm_re m * Gm_re m) +
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gm_im m * Gm_im m) := by
        have hneg_am : -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) ≈
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) := by
          simp only [b_m, qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.mul_eq_mul hneg_am (Q.eq_refl _)) (Q.left_distrib _ _ _)
      have hD_lin : 0 < 2 * H.a_den * SA * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos
      have hdCE : Q.abs ((-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) +
          (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos)) - qOfScaled cE_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_neg_lin_scaled ap_m alp_i b_m lC uC lamC H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 numCE (2 * H.a_den * SA * SB) hD_lin cE_i (by push_cast; exact hloCE) (by push_cast; exact hhiCE))
      have hdSE : Q.abs ((-(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) +
          (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos)) - qOfScaled sE_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_neg_lin_scaled ap_m bep_i b_m lS uS lamS H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 numSE (2 * H.a_den * SA * SB) hD_lin sE_i (by push_cast; exact hloSE) (by push_cast; exact hhiSE))
      have hlr := hlin53 _ _ _ _ hdCE hdCO hdSE hdSO
      have hcomb_sec := Q.add_le_add hsecC hsecS
      have hsec_re : (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gm_re m)) +
          (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gm_im m)) ≈
          Q.ofNat (n * n) * (
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gm_re m +
            (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gm_im m) := by
        have ha : ∀ n2 n1 a1 b1 c1 a2 b2 c2 : Q,
            (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈ n2 * ((a1 + a2) + (b1 + b2)) + n1 * (c1 + c2) := by
          intro n2 n1 a1 b1 c1 a2 b2 c2
          have h1 : (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈
              (n2 * (a1 + b1) + n2 * (a2 + b2)) + (n1 * c1 + n1 * c2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          have h2 : (a1 + b1) + (a2 + b2) ≈ (a1 + a2) + (b1 + b2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2))
            (Q.left_distrib n1 _ _).symm)
        have hq_eq : Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) ≈
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 :=
          Q.eq_trans (Q.add_eq_add (q_secant_const_scaled b_m lC uC H.a_den hden) (q_secant_const_scaled b_m lS uS H.a_den hden))
            (by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind)
        have hlam_eq : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 := by
          have h1 : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamC then lamC * uC else lamC * lC) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          have h2 : (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamS then lamS * uS else lamS * lS) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          exact Q.eq_trans (Q.add_eq_add h1 h2) (by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind)
        exact Q.eq_trans (ha _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add hq_eq hlam_eq)) (Q.eq_refl _))
      have hsec_m := Q.le_of_eq_of_le hquad_m (Q.le_of_le_of_eq hcomb_sec hsec_re)
      have hadd_pm := Q.add_le_add (Q.le_of_le_of_eq hpsd_p (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hconst_p) (Q.eq_refl _))) hsec_m
      have hre_pm : (Q.ofNat (n * n) * qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            Q.ofNat n * (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) * Gp_re m + -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) * Gp_im m)) +
          (Q.ofNat (n * n) * (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
            Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gm_re m +
              (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gm_im m)) ≈
          Q.ofNat (n * n) * (qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          (Q.ofNat n * (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) * Gp_re m + -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) * Gp_im m) +
           Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gm_re m +
              (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gm_im m)) := by
        have ha : ∀ n2 a b c d e : Q, (n2 * a + d) + (n2 * (b + c) + e) ≈ n2 * (a + b + c) + (d + e) := by
          intro n2 a b c d e
          have h1 : (n2 * a + d) + (n2 * (b + c) + e) ≈ (n2 * a + n2 * (b + c)) + (d + e) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) (Q.add_assoc a b c).symm)) (Q.eq_refl _))
        exact ha _ _ _ _ _ _
      have hstep1 := Q.le_trans (Q.le_of_le_of_eq hadd_pm hre_pm) (Q.add_le_add (Q.le_refl _) hlr)
      have hre2 : Q.ofNat (n * n) * (qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                        (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
           Q.ofNat n * C_mode_i) ≈
          Q.ofNat (n * n) * (qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode_i := by
        have ha : ∀ n2 a b c d : Q, n2 * a + (n2 * b + c + d) ≈ n2 * (a + b) + c + d := fun n2 a b c d => by
          have h1 : n2 * a + (n2 * b + c + d) ≈ (n2 * a + n2 * b) + c + d := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.add_eq_add (Q.left_distrib n2 a b).symm (Q.eq_refl c)) (Q.eq_refl d))
        exact ha _ _ _ _ _
      exact hmerge (ap_m * (alp_i * alp_i + bep_i * bep_i)) (b_m * (-lC * uC - lS * uS))
        ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS))
        h (Q.le_of_le_of_eq hstep1 hre2)

theorem leaf_53_sound (H : CertHeader) (hH : checkHeader53 H = true)
    (lo hi : List Int) (lf : Leaf53)
    (hlf : checkLeaf53 H H.natRows lo hi lf = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_lf : Nat, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π) (_hc : c < 2)
      (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gm_re (H.neg_ms.getD (d / 2) 0) else Gm_im (H.neg_ms.getD (d / 2) 0)) →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_lf * n) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  have hden := hf.hden
  unfold checkLeaf53 at hlf
  dsimp only at hlf
  by_cases hpre : (decide (lf.lvl < H.errW_lvls.length) && (lo.length == 2 * H.neg_ms.length) && (hi.length == 2 * H.neg_ms.length)) = true
  · simp only [hpre, ↓reduceIte] at hlf
    have pp2 := (Bool.and_eq_true _ _).mp hpre
    have pp1 := (Bool.and_eq_true _ _).mp pp2.1
    have hlvl_lt : lf.lvl < H.errW_lvls.length := decide_eq_true_eq.mp pp1.1
    have hlo_len : lo.length = 2 * H.neg_ms.length := beq_iff_eq.mp pp1.2
    cases hco : checkLeaf53CoeffsGo H lo hi lf 0 H.tab.K 0 0 0 with
    | none => rw [hco] at hlf; simp at hlf
    | some trip =>
      rcases trip with ⟨sPSD, sNeg, sLam⟩
      rw [hco] at hlf; dsimp only at hlf
      by_cases hcst : (sPSD * (SB : Int) * (SB : Int) + sNeg * (SA : Int) * (SA : Int) +
          sLam * (2 * (H.a_den : Int) * (SA : Int) * (SB : Int))) * (SF : Int) ≤
          (lf.cstSF - 2 * (H.tab.K : Int)) * (2 * (H.a_den : Int) * (SA : Int) * (SA : Int) * (SB : Int) * (SB : Int))
      · simp only [hcst, ↓reduceIte] at hlf
        by_cases hhq : (checkHypAndQErr H.tab.K lf.kcE lf.ksE lf.hypE (H.errW_lvls.getD lf.lvl []) lf.qErrE_SF &&
            checkHypAndQErr H.tab.K lf.kcO lf.ksO lf.hypO (H.errW_lvls.getD lf.lvl []) lf.qErrO_SF &&
            checkSplitCoeffs H.tab.K lf.kcE lf.ksE lf.scE &&
            checkSplitCoeffs H.tab.K lf.kcO lf.ksO lf.scO) = true
        · simp only [hhq, ↓reduceIte] at hlf
          have h3 := (Bool.and_eq_true _ _).mp hhq
          have h2 := (Bool.and_eq_true _ _).mp h3.1
          have h1 := (Bool.and_eq_true _ _).mp h2.1
          have hhqE := h1.1; have hhqO := h1.2; have hspE := h2.2; have hspO := h3.2
          cases hptE : checkPhiAux 4 lf.t0E lf.tME 0 1 0 lf.ptE with
          | none => rw [hptE] at hlf; simp at hlf
          | some resE =>
            rcases resE with ⟨phiHiE, sHiE, dualE⟩
            rw [hptE] at hlf
            cases hptO : checkPhiAux 4 lf.t0O lf.tMO 0 1 0 lf.ptO with
            | none => rw [hptO] at hlf; simp at hlf
            | some resO =>
              rcases resO with ⟨phiHiO, sHiO, dualO⟩
              rw [hptO] at hlf
              cases hbins : sumBins53Phi (H.natRows.getD lf.lvl []) lf.scE lf.scO lf.t0E lf.tME lf.t0O lf.tMO lf.ptE lf.ptO with
              | none => rw [hbins] at hlf; simp at hlf
              | some phiSum =>
                rw [hbins] at hlf
                have hbud_int := decide_eq_true_eq.mp hlf
                have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr lf.lvl hlvl_lt
                simp only [Nat.zero_add] at herrW
                have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat lf.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
                simp only [Nat.zero_add] at hshift
                obtain ⟨C_ker, hC_ker⟩ := kernel_to_fourier_53 H hH
                obtain ⟨C_lin, hC_lin⟩ := kantorovich_phi_53 H.tab htab_ok lf.lvl (H.errW_lvls.getD lf.lvl [])
                  lf.kcE lf.ksE lf.hypE lf.kcO lf.ksO lf.hypO lf.qErrE_SF lf.qErrO_SF
                  lf.scE lf.scO (H.natRows.getD lf.lvl [])
                  lf.t0E lf.tME phiHiE sHiE dualE lf.t0O lf.tMO phiHiO sHiO dualO phiSum lf.ptE lf.ptO
                  herrW hhqE hhqO hshift hspE hspO hptE hptO hbins
                obtain ⟨C_c, hC_c⟩ := fixed_parity_odd_cancel_tab H.tab htab_ok
                let C_rnd_q : Q := Q.sumRange (fun j =>
                  ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.kcO.getD j 0) SF SF_pos)) +
                   (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kcE.getD j 0) SF SF_pos) + Q.abs (qOfScaled (lf.kcO.getD j 0) SF SF_pos)) * Q.ofNat C_c) +
                  ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled (lf.ksO.getD j 0) SF SF_pos)) +
                   (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.ksE.getD j 0) SF SF_pos) + Q.abs (qOfScaled (lf.ksO.getD j 0) SF SF_pos)) * Q.ofNat C_c)) H.tab.K
                obtain ⟨C_rnd, hC_rnd⟩ := q_exists_nat_bound C_rnd_q
                let N_leaf : Nat := H.tab.N / 2 ^ lf.lvl
                have hN_pos : 0 < N_leaf := by
                  unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
                  have hlvl := herrW.1.1
                  have hpow : 2 ^ H.tab.kN = 2 ^ lf.lvl * 2 ^ (H.tab.kN - lf.lvl) := by rw [← Nat.pow_add]; congr 1; omega
                  dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lf.lvl)]
                  exact two_pow_pos _
                have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
                have hD2 : 0 < 2 * SF := by decide
                let shiftSum : Int := (lf.t0E : Int) + (lf.t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
                  2 * ((dualE : Int) + (dualO : Int)) + lf.qErrE_SF + lf.qErrO_SF
                have hbud_q := q_leaf_budget_53 N_leaf H.U_num hN_pos H.baseSF lf.cstSF (phiSum : Int) shiftSum hD1 hD2 hbud_int
                have hD_c1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
                have hD_c2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
                have hD_c3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
                have hcst_q := q_cst_bound H.a_den H.tab.K hden sPSD sNeg sLam lf.cstSF hD_c1 hD_c2 hD_c3 hcst
                refine ⟨C_ker + C_lin + C_rnd, fun n c π hp hc hfix hn => ?_⟩
                intro T B hB zh Gm_re Gm_im hin
                have hf_ker := hC_ker n c π hp hc hfix hn
                have hf_kant := hC_lin n π hp hn
                have hf_co := checkLeaf53CoeffsGo_sound H hH lo hi hlo_len lf C_c 0 H.tab.K 0 0 0 sPSD sNeg sLam (by omega) hco
                  n c π zh (normSq_psi _) T (fun m hm => hC_c m hm n c π hp hc hfix hn) hin
                simp only [Nat.zero_add, Int.sub_zero] at hf_co
                have hcst_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcst_q
                have hswap : Q.sumRange (fun j =>
                      (qOfScaled (lf.kcE.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re else Q.zero) n +
                       qOfScaled (lf.ksE.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im else Q.zero) n) +
                      (qOfScaled (lf.kcO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                       qOfScaled (lf.ksO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n)) H.tab.K ≈
                    Q.sumRange (fun i =>
                      if π i % 2 = 0 then
                        Q.sumRange (fun m0 => qOfScaled (lf.kcE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                          qOfScaled (lf.ksE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K
                      else
                        Q.sumRange (fun m0 => qOfScaled (lf.kcO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                          qOfScaled (lf.ksO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n := by
                  have h1 : Q.sumRange (fun j =>
                        (qOfScaled (lf.kcE.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re else Q.zero) n +
                         qOfScaled (lf.ksE.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im else Q.zero) n) +
                        (qOfScaled (lf.kcO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                         qOfScaled (lf.ksO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n)) H.tab.K ≈
                      Q.sumRange (fun j => Q.sumRange (fun i =>
                        if π i % 2 = 0 then
                          qOfScaled (lf.kcE.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                          qOfScaled (lf.ksE.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im
                        else
                          qOfScaled (lf.kcO.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                          qOfScaled (lf.ksO.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K := by
                    apply Q.sumRange_eq; intro j _
                    have hE := Q.eq_trans
                      (Q.add_eq_add
                        (Q.sumRange_mul_left (qOfScaled (lf.kcE.getD j 0) SF SF_pos) (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re else Q.zero) n).symm
                        (Q.sumRange_mul_left (qOfScaled (lf.ksE.getD j 0) SF SF_pos) (fun i => if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im else Q.zero) n).symm)
                      (Q.sumRange_add _ _ n).symm
                    have hO := Q.eq_trans
                      (Q.add_eq_add
                        (Q.sumRange_mul_left (qOfScaled (lf.kcO.getD j 0) SF SF_pos) (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n).symm
                        (Q.sumRange_mul_left (qOfScaled (lf.ksO.getD j 0) SF SF_pos) (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n).symm)
                      (Q.sumRange_add _ _ n).symm
                    refine Q.eq_trans (Q.eq_trans (Q.add_eq_add hE hO) (Q.sumRange_add _ _ n).symm) ?_
                    apply Q.sumRange_eq; intro i _; split
                    · exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.add_eq_add (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _))) (Q.add_zero _)
                    · exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _)) (Q.eq_refl _)) (Q.zero_add _)
                  refine Q.eq_trans h1 (Q.eq_trans (Q.sumRange_swap _ H.tab.K n) ?_)
                  apply Q.sumRange_eq; intro i _; split <;> exact Q.eq_refl _
                have hkant' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hswap) hf_kant
                have hrnd_n : Q.ofNat n * C_rnd_q ≤q Q.ofNat (C_rnd * n) := by
                  have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hC_rnd
                  exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
                have hco_bd := Q.le_trans hf_co (Q.add_le_add (Q.add_le_add hcst_n2 hkant') hrnd_n)
                have htot := Q.le_trans hf_ker (Q.add_le_add (Q.add_le_add (Q.le_refl _) hco_bd) (Q.le_refl _))
                have hbud_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbud_q
                have hre : Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
                    (Q.ofNat (n * n) * qOfScaled lf.cstSF SF SF_pos +
                      (Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) +
                        Q.ofNat (C_lin * n)) + Q.ofNat (C_rnd * n)) + Q.ofNat (C_ker * n) ≈
                    Q.ofNat (n * n) * (qOfScaled H.baseSF SF SF_pos + qOfScaled lf.cstSF SF SF_pos +
                      (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2)) +
                    Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                  have ha : ∀ n2 b c k l r ck : Q, n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ n2 * (b + c + k) + (ck + l + r) :=
                    fun n2 b c k l r ck => by
                      have h1 : n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ ((n2 * b + n2 * c) + n2 * k) + (ck + l + r) := by
                        simp only [Q.add_def, Q.add, Q.eq]; grind
                      exact Q.eq_trans h1 (Q.add_eq_add
                        (Q.eq_trans (Q.add_eq_add (Q.left_distrib n2 b c).symm (Q.eq_refl _)) (Q.left_distrib n2 (b + c) k).symm)
                        (Q.eq_refl _))
                  have hCeq : Q.ofNat (C_ker * n) + Q.ofNat (C_lin * n) + Q.ofNat (C_rnd * n) ≈ Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                    simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
                  exact Q.eq_trans (ha _ _ _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hCeq)
                exact Q.le_trans (Q.le_of_le_of_eq htot hre) (Q.add_le_add hbud_n2 (Q.le_refl _))
        · simp only [hhq] at hlf; simp at hlf
      · simp only [hcst, ↓reduceIte] at hlf; simp at hlf
  · simp only [hpre] at hlf; simp at hlf

/-! ## Section 5: Master End-to-End Theorems (`all_end_to_end` & `five_three_end_to_end`) -/

private theorem checkChunkAllGo_mem (H : CertHeader) (nrows : List (List FlatRow)) :
    ∀ (ch : List (List Int × List Int × LeafAll)), checkChunkAllGo H nrows ch = true →
      ∀ item ∈ ch, checkLeafAll H nrows item.1 item.2.1 item.2.2 = true
  | [], _ => fun _ h => by simp at h
  | (lo, hi, lf) :: rest, h => by
    simp only [checkChunkAllGo, Bool.and_eq_true] at h
    intro item hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact h.1
    · exact checkChunkAllGo_mem H nrows rest h.2 item hr

private theorem checkChunk53Go_mem (H : CertHeader) (nrows : List (List FlatRow)) :
    ∀ (ch : List (List Int × List Int × Leaf53)), checkChunk53Go H nrows ch = true →
      ∀ item ∈ ch, checkLeaf53 H nrows item.1 item.2.1 item.2.2 = true
  | [], _ => fun _ h => by simp at h
  | (lo, hi, lf) :: rest, h => by
    simp only [checkChunk53Go, Bool.and_eq_true] at h
    intro item hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact h.1
    · exact checkChunk53Go_mem H nrows rest h.2 item hr

/-- **Master End-to-End Theorem for `ALL` (`S_n`)** — ZERO `AnalyticBridge`, ZERO `Real`, ZERO Mathlib,
    ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms. -/
theorem all_end_to_end (H : CertHeader) (roots : List (RootWitAll × RootWitAll × RootWitAll))
    (tree : DyadicTree) (chunks : List (List (List Int × List Int × LeafAll)))
    (hH : checkHeaderAll H = true)
    (hR : checkRootsAll H roots = true)
    (hCov : treeMatchesBoxes tree H.root_lo H.root_hi (chunks.flatten.map fun x => (x.1, x.2.1)) = some [])
    (hCh : ∀ ch ∈ chunks, checkChunkAll H ch = true) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ H.U_num * (n * n) + C * n := by
  have hall_items : ∀ item ∈ chunks.flatten, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    exact checkChunkAllGo_mem H H.natRows ch (hCh ch hch_mem) item hitem_ch
  -- Uniform linear constant `C_all` over all leaves in `chunks.flatten`
  have hunif : ∀ (items : List (List Int × List Int × LeafAll)),
      (∀ item ∈ items, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true) →
      let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
      let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
      ∃ C_u : Nat, ∀ item ∈ items, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        inBoxScaled n item.1 item.2.1 (fun d => if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_u * n) := by
    intro items
    induction items with
    | nil => intro _ ; exact ⟨0, fun _ h => by simp at h⟩
    | cons it rest ih =>
      intro hok
      obtain ⟨C1, hC1⟩ := leaf_all_sound H hH it.1 it.2.1 it.2.2 (hok it List.mem_cons_self)
      obtain ⟨C2, hC2⟩ := ih (fun x hx => hok x (List.mem_cons_of_mem it hx))
      refine ⟨max C1 C2, fun x hx n π hp hn hin => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · have hb := hC1 n π hp hn hin
        have hmax : Q.ofNat (C1 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have hle := Nat.mul_le_mul_right n (Nat.le_max_left C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
      · have hb := hC2 x hr n π hp hn hin
        have hmax : Q.ofNat (C2 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have hle := Nat.mul_le_mul_right n (Nat.le_max_right C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
  obtain ⟨N_root, hNr, hroots⟩ := roots_enclose_all H roots hH hR
  obtain ⟨C_all, hC_all⟩ := hunif chunks.flatten hall_items
  -- Convert `n ≥ N_root` bound into ALL `n` via `nat_bound_from_q_threshold`
  have hbig : ∀ n π, IsPerm n π → True → N_root ≤ n →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_all * n) := by
    intro n π hp _ hn
    have hn0 : N0_tab H.tab ≤ n := Nat.le_trans hNr hn
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (H.tab.S * H.tab.N)
    have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn0 (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    -- Use reversal symmetry so `0 ≤ Gp_im(m_0)`!
    have hsolve : ∀ (π' : Nat → Nat) (hp' : IsPerm n π'),
        distinctSumCount n π' = distinctSumCount n π →
        (let T' := rangeSum π' 0 n
         let B' := T' / (H.tab.S * H.tab.N)
         have hB' : 0 < B' := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T' hn0 (perm_total_eq n π' hp')).1
         let zh' : QC := psi (Q.divPos tw_sub (Q.ofNat B') (by simp only [Q.ofNat]; omega))
         0 < H.neg_ms.length →
           Q.zero ≤q Q.sumRange (fun j => (zetaPhase zh' T' (H.neg_ms.getD 0 0) (rangeSum π' 0 j)).im) (n + 1)) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_all * n) := by
      intro π' hp' hcnt hpos0
      rw [← hcnt]
      have hinRoot := hroots n π' hp' hn hpos0
      obtain ⟨b, hb_mem, hbin⟩ := treeMatchesBoxes_sound tree H.root_lo H.root_hi
        (chunks.flatten.map fun x => (x.1, x.2.1)) [] hCov n _ hinRoot
      obtain ⟨item, hitem_mem, hitem_eq⟩ := List.mem_map.mp hb_mem
      rw [← hitem_eq] at hbin
      exact hC_all item hitem_mem n π' hp' hn0 hbin
    rcases Q.le_total Q.zero (Q.sumRange (fun j => (zetaPhase zh T (H.neg_ms.getD 0 0) (rangeSum π 0 j)).im) (n + 1)) with hge | hle
    · exact hsolve π hp rfl (fun _ => hge)
    · refine hsolve (revPerm n π) (E34FK.isPerm_rev n π hp) (distinctSumCount_rev n π) (fun _ => ?_)
      have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
      have hrev := (revPerm_fourier_plus zh n (H.neg_ms.getD 0 0) π).2
      have hneg_ge : Q.zero ≤q -Q.sumRange (fun j => (zetaPhase zh T (H.neg_ms.getD 0 0) (rangeSum π 0 j)).im) (n + 1) := by
        have h1 := Q.neg_le_neg hle
        exact Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide) h1
      have hzh_eq : Q.zero ≤q Q.sumRange (fun j => (zetaPhase zh (rangeSum (revPerm n π) 0 n) (H.neg_ms.getD 0 0) (rangeSum (revPerm n π) 0 j)).im) (n + 1) :=
        Q.le_of_le_of_eq hneg_ge hrev.symm
      simpa only [hTrev] using hzh_eq
  obtain ⟨C, hC⟩ := nat_bound_from_q_threshold H.U_num N_root C_all (fun _ _ => True) hbig
  exact ⟨C, fun n π hp => hC n π hp trivial⟩

/-- **Master End-to-End Theorem for `5:3` (`FixedParity`)** — ZERO `AnalyticBridge`, ZERO `Real`, ZERO Mathlib,
    ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms. -/
theorem five_three_end_to_end (H : CertHeader) (roots : List (RootWit53 × RootWit53 × RootWit53))
    (tree : DyadicTree) (chunks : List (List (List Int × List Int × Leaf53)))
    (hH : checkHeader53 H = true)
    (hR : checkRoots53 H roots = true)
    (hCov : treeMatchesBoxes tree H.root_lo H.root_hi (chunks.flatten.map fun x => (x.1, x.2.1)) = some [])
    (hCh : ∀ ch ∈ chunks, checkChunk53 H ch = true) :
    ∃ C : Nat, ∀ (n c : Nat) (π : Nat → Nat),
      IsPerm n π → c < 2 → (∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) →
      10000000 * distinctSumCount n π ≤ H.U_num * (n * n) + C * n := by
  have hall_items : ∀ item ∈ chunks.flatten, checkLeaf53 H H.natRows item.1 item.2.1 item.2.2 = true := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    exact checkChunk53Go_mem H H.natRows ch (hCh ch hch_mem) item hitem_ch
  have hunif : ∀ (items : List (List Int × List Int × Leaf53)),
      (∀ item ∈ items, checkLeaf53 H H.natRows item.1 item.2.1 item.2.2 = true) →
      let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
      let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
      ∃ C_u : Nat, ∀ item ∈ items, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hc : c < 2)
        (_hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) (hn : N0_tab H.tab ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        inBoxScaled n item.1 item.2.1 (fun d => if d % 2 = 0 then Gm_re (H.neg_ms.getD (d / 2) 0) else Gm_im (H.neg_ms.getD (d / 2) 0)) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_u * n) := by
    intro items
    induction items with
    | nil => intro _ ; exact ⟨0, fun _ h => by simp at h⟩
    | cons it rest ih =>
      intro hok
      obtain ⟨C1, hC1⟩ := leaf_53_sound H hH it.1 it.2.1 it.2.2 (hok it List.mem_cons_self)
      obtain ⟨C2, hC2⟩ := ih (fun x hx => hok x (List.mem_cons_of_mem it hx))
      refine ⟨max C1 C2, fun x hx n c π hp hc hfix hn hin => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · have hb := hC1 n c π hp hc hfix hn hin
        have hmax : Q.ofNat (C1 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have hle := Nat.mul_le_mul_right n (Nat.le_max_left C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
      · have hb := hC2 x hr n c π hp hc hfix hn hin
        have hmax : Q.ofNat (C2 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have hle := Nat.mul_le_mul_right n (Nat.le_max_right C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
  obtain ⟨N_root, hNr, hroots⟩ := roots_enclose_53 H roots hH hR
  obtain ⟨C_all, hC_all⟩ := hunif chunks.flatten hall_items
  have hbig : ∀ n π, IsPerm n π →
      (∃ c : Nat, c < 2 ∧ ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) →
      N_root ≤ n →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_all * n) := by
    intro n π hp ⟨c, hc, hfix⟩ hn
    have hn0 : N0_tab H.tab ≤ n := Nat.le_trans hNr hn
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (H.tab.S * H.tab.N)
    have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn0 (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    have hsolve : ∀ (c' : Nat) (π' : Nat → Nat) (hp' : IsPerm n π') (hc' : c' < 2)
        (_hfix' : ∀ i, i < n → π' i % 2 = 0 → oddPos π' i % 2 = 1 - c'),
        distinctSumCount n π' = distinctSumCount n π →
        (let T' := rangeSum π' 0 n
         let B' := T' / (H.tab.S * H.tab.N)
         have hB' : 0 < B' := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T' hn0 (perm_total_eq n π' hp')).1
         let zh' : QC := psi (Q.divPos tw_sub (Q.ofNat B') (by simp only [Q.ofNat]; omega))
         0 < H.neg_ms.length →
           Q.zero ≤q Q.sumRange (fun j => paritySign (1 - c') * paritySign (rangeSum π' 0 j) *
             (zetaPhase zh' T' (H.neg_ms.getD 0 0) (rangeSum π' 0 j)).im) (n + 1)) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_all * n) := by
      intro c' π' hp' hc' hfix' hcnt hpos0
      rw [← hcnt]
      have hinRoot := hroots n c' π' hp' hc' hfix' hn hpos0
      obtain ⟨b, hb_mem, hbin⟩ := treeMatchesBoxes_sound tree H.root_lo H.root_hi
        (chunks.flatten.map fun x => (x.1, x.2.1)) [] hCov n _ hinRoot
      obtain ⟨item, hitem_mem, hitem_eq⟩ := List.mem_map.mp hb_mem
      rw [← hitem_eq] at hbin
      exact hC_all item hitem_mem n c' π' hp' hc' hfix' hn0 hbin
    rcases Q.le_total Q.zero (Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
        (zetaPhase zh T (H.neg_ms.getD 0 0) (rangeSum π 0 j)).im) (n + 1)) with hge | hle
    · exact hsolve c π hp hc hfix rfl (fun _ => hge)
    · have hfp_rev := fixed_parity_rev n c π hc hfix
      refine hsolve ((c + oddPos π n) % 2) (revPerm n π) (E34FK.isPerm_rev n π hp) hfp_rev.1 hfp_rev.2 (distinctSumCount_rev n π) (fun _ => ?_)
      have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
      have hrev := (revPerm_fourier_minus zh n c (H.neg_ms.getD 0 0) π hc).2
      have hneg_ge : Q.zero ≤q -Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
          (zetaPhase zh T (H.neg_ms.getD 0 0) (rangeSum π 0 j)).im) (n + 1) := by
        have h1 := Q.neg_le_neg hle
        exact Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide) h1
      have hzh_eq : Q.zero ≤q Q.sumRange (fun j => paritySign (1 - (c + oddPos π n) % 2) * paritySign (rangeSum (revPerm n π) 0 j) *
          (zetaPhase zh (rangeSum (revPerm n π) 0 n) (H.neg_ms.getD 0 0) (rangeSum (revPerm n π) 0 j)).im) (n + 1) :=
        Q.le_of_le_of_eq hneg_ge hrev.symm
      simpa only [hTrev] using hzh_eq
  obtain ⟨C, hC⟩ := nat_bound_from_q_threshold H.U_num N_root C_all
    (fun n π => ∃ c : Nat, c < 2 ∧ ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) hbig
  exact ⟨C, fun n c π hp hc hfix => hC n π hp ⟨c, hc, hfix⟩⟩

#print axioms all_end_to_end
#print axioms five_three_end_to_end

end E34EndToEnd

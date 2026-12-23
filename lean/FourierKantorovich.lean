/-
  FourierKantorovich.lean — Zero-AnalyticBridge End-to-End Core Lean 4 Engine for Erdős #34.

  Pure Core Lean 4 (Init-only, imports OEUpper/Layouts/FixedParity/MomentChirality;
  ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`,
  ZERO custom axioms!).

  Proves finite-n Fourier + 1-class (`ALL`) and 2-class (`5:3` `FixedParity`) Kantorovich
  secant box-cover upper bounds DIRECTLY on `E34OE.distinctSumCount n π` for EVERY `n : Nat`
  and EVERY permutation `π : Nat → Nat` (`E34OE.IsPerm n π`).

  Key mathematical mechanism (100% elementary algebra over exact rationals Q[i]):
    1. Exact Pythagorean unit-circle rotations `ψ(t) = ((1 - t²)/(1 + t²), 2t/(1 + t²)) ∈ Q[i]`
       with `|ψ(t)|² = 1` identically.
    2. Exact half-step centering `ζ_m(k) = z_half^(m*(2k - T))` where `z_half = ψ(t_w / (2B))`
       and `B = ⌊T / N⌋`, giving:
         - EXACT pair-difference factorization `Re(ζ_m(P_j) · conj(ζ_m(P_i))) = Re(z_n^(m*(P_j - P_i)))`;
         - EXACT reversal symmetry `C_m(rev π) = C_m(π)`, `S_m(rev π) = -S_m(π)` (zero error!);
         - EXACT Chebyshev identity `Re(z_n^(m*s)) = T_m(Re(z_n^s))` with `-1 ≤ Re(z_n^s) ≤ 1`;
         - EXACT tangent-addition B-th root error `|z_n^(m*r*B) - w^(m*r)| ≤ 2 m r t_w³`;
         - EXACT closed-form geometric sum `∑_{s=1}^T Re(z_n^(m*s))` & alternating bound `|∑ (-1)^s| ≤ 2`.
    3. Exact discrete 2nd-difference step-envelope bound `F(k) ≤ max(F(a), F(b)) + ((b-a)²/8) M_2`
       via discrete convexity (zero calculus!).
    4. Exact finite-n 1-class and 2-class Kantorovich dual with exact total-variation telescoping
       `∑ π(i) φ(b(P_i)) ≤ B ∑ φ(r) + n · V(φ)` and exact supporting-breakpoint convex-hull
       summation over `{1, ..., n}` (or evens/odds in `5:3`), plus exact odd-pair cancellation
       in `FixedParity` for ALL `n` and BOTH `c ∈ {0, 1}`.
-/
import OEUpper
import Layouts
import FixedParity
import MomentChirality

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34FK

/-! ## Section 1: Exact Unreduced Rationals `Q` (Zero `gcd` Overhead) -/

structure Q where
  p : Int
  q : Nat
  hq : 0 < q

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def zero : Q := ofInt 0
def one : Q := ofInt 1

def eq (a b : Q) : Prop := a.p * (b.q : Int) = b.p * (a.q : Int)
def le (a b : Q) : Prop := a.p * (b.q : Int) ≤ b.p * (a.q : Int)
def lt (a b : Q) : Prop := a.p * (b.q : Int) < b.p * (a.q : Int)

infix:50 " ≈ " => Q.eq
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

def neg (a : Q) : Q := ⟨-a.p, a.q, a.hq⟩
def add (a b : Q) : Q := ⟨a.p * (b.q : Int) + b.p * (a.q : Int), a.q * b.q, Nat.mul_pos a.hq b.hq⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.p * b.p, a.q * b.q, Nat.mul_pos a.hq b.hq⟩
def abs (a : Q) : Q := ⟨Int.ofNat a.p.natAbs, a.q, a.hq⟩
def invPos (a : Q) (hp : 0 < a.p) : Q := ⟨(a.q : Int), a.p.toNat, by omega⟩
def divPos (a b : Q) (hp : 0 < b.p) : Q := mul a (invPos b hp)

instance : Add Q := ⟨Q.add⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Neg Q := ⟨Q.neg⟩

@[simp] theorem add_def (a b : Q) : a + b = Q.add a b := rfl
@[simp] theorem sub_def (a b : Q) : a - b = Q.sub a b := rfl
@[simp] theorem mul_def (a b : Q) : a * b = Q.mul a b := rfl
@[simp] theorem neg_def (a : Q) : -a = Q.neg a := rfl

theorem q_pos_int (a : Q) : (0 : Int) < (a.q : Int) := by
  have := a.hq; omega

theorem eq_refl (a : Q) : a ≈ a := rfl
theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c := by
  unfold eq at *
  have hb : (0 : Int) < (b.q : Int) := q_pos_int b
  have hmul : a.p * (c.q : Int) * (b.q : Int) = c.p * (a.q : Int) * (b.q : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : a ≈ b) : a ≤q b := by
  unfold eq le at *; omega

theorem le_antisymm {a b : Q} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈ b := by
  unfold eq le at *; omega

theorem le_trans {a b c : Q} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  unfold le at *
  have ha := q_pos_int a; have hb := q_pos_int b; have hc := q_pos_int c
  have m1 : a.p * (b.q : Int) * (c.q : Int) ≤ b.p * (a.q : Int) * (c.q : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.p * (c.q : Int) * (a.q : Int) ≤ c.p * (b.q : Int) * (a.q : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h3 : a.p * (c.q : Int) * (b.q : Int) ≤ c.p * (a.q : Int) * (b.q : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_of_eq_of_le {a b c : Q} (h1 : a ≈ b) (h2 : b ≤q c) : a ≤q c :=
  le_trans (le_of_eq h1) h2

theorem le_of_le_of_eq {a b c : Q} (h1 : a ≤q b) (h2 : b ≈ c) : a ≤q c :=
  le_trans h1 (le_of_eq h2)

theorem le_total (a b : Q) : a ≤q b ∨ b ≤q a := by
  unfold le; omega

theorem nonneg_iff (a : Q) : zero ≤q a ↔ 0 ≤ a.p := by
  unfold zero ofInt le; simp

theorem pos_iff (a : Q) : zero <q a ↔ 0 < a.p := by
  unfold zero ofInt lt; simp

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  show (a.p * b.q + b.p * a.q) * (b.q * a.q : Nat) = (b.p * a.q + a.p * b.q) * (a.q * b.q : Nat)
  grind

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  show ((a.p * b.q + b.p * a.q) * c.q + c.p * (a.q * b.q : Nat)) * (a.q * (b.q * c.q) : Nat) =
       (a.p * (b.q * c.q : Nat) + (b.p * c.q + c.p * b.q) * a.q) * ((a.q * b.q) * c.q : Nat)
  grind

theorem add_zero (a : Q) : a + zero ≈ a := by
  show (a.p * (1 : Nat) + 0 * a.q) * a.q = a.p * (a.q * 1 : Nat)
  grind

theorem zero_add (a : Q) : zero + a ≈ a := eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_self (a : Q) : a + (-a) ≈ zero := by
  show (a.p * a.q + (-a.p) * a.q) * (1 : Nat) = 0 * (a.q * a.q : Nat)
  grind

theorem sub_self (a : Q) : a - a ≈ zero := add_neg_self a

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  show (a.p * b.p) * (b.q * a.q : Nat) = (b.p * a.p) * (a.q * b.q : Nat)
  grind

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  show ((a.p * b.p) * c.p) * (a.q * (b.q * c.q) : Nat) = (a.p * (b.p * c.p)) * ((a.q * b.q) * c.q : Nat)
  grind

theorem mul_one (a : Q) : a * one ≈ a := by
  show (a.p * 1) * a.q = a.p * (a.q * 1 : Nat)
  grind

theorem one_mul (a : Q) : one * a ≈ a := eq_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : a * zero ≈ zero := by
  show (a.p * 0) * (1 : Nat) = 0 * (a.q * 1 : Nat)
  grind

theorem zero_mul (a : Q) : zero * a ≈ zero := eq_trans (mul_comm zero a) (mul_zero a)

theorem left_distrib (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  show (a.p * (b.p * c.q + c.p * b.q)) * ((a.q * b.q) * (a.q * c.q) : Nat) =
       ((a.p * b.p) * (a.q * c.q : Nat) + (a.p * c.p) * (a.q * b.q : Nat)) * (a.q * (b.q * c.q) : Nat)
  grind

theorem right_distrib (a b c : Q) : (a + b) * c ≈ a * c + b * c := by
  show ((a.p * b.q + b.p * a.q) * c.p) * ((a.q * c.q) * (b.q * c.q) : Nat) =
       ((a.p * c.p) * (b.q * c.q : Nat) + (b.p * c.p) * (a.q * c.q : Nat)) * ((a.q * b.q) * c.q : Nat)
  grind

theorem neg_neg (a : Q) : -(-a) ≈ a := by
  show (-(-a.p)) * a.q = a.p * a.q; grind

theorem neg_mul (a b : Q) : (-a) * b ≈ -(a * b) := by
  show ((-a.p) * b.p) * (a.q * b.q : Nat) = (-(a.p * b.p)) * (a.q * b.q : Nat); grind

theorem mul_neg (a b : Q) : a * (-b) ≈ -(a * b) := by
  show (a.p * (-b.p)) * (a.q * b.q : Nat) = (-(a.p * b.p)) * (a.q * b.q : Nat); grind

theorem mul_invPos (a : Q) (hp : 0 < a.p) : a * invPos a hp ≈ one := by
  show (a.p * a.q) * (1 : Nat) = 1 * (a.q * a.p.toNat : Nat)
  have h1 : (a.p.toNat : Int) = a.p := Int.toNat_of_nonneg (by omega)
  grind

theorem add_le_add {a b c d : Q} (h1 : a ≤q b) (h2 : c ≤q d) : a + c ≤q b + d := by
  unfold le at *
  show (a.p * c.q + c.p * a.q) * (b.q * d.q : Nat) ≤ (b.p * d.q + d.p * b.q) * (a.q * c.q : Nat)
  have ha := q_pos_int a; have hb := q_pos_int b; have hc := q_pos_int c; have hd := q_pos_int d
  have m1 : a.p * b.q * (c.q * d.q) ≤ b.p * a.q * (c.q * d.q) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
  have m2 : c.p * d.q * (a.q * b.q) ≤ d.p * c.q * (a.q * b.q) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
  grind

theorem neg_le_neg {a b : Q} (h : a ≤q b) : -b ≤q -a := by
  unfold le at *; show (-b.p) * a.q ≤ (-a.p) * b.q; grind

theorem sub_le_sub {a b c d : Q} (h1 : a ≤q b) (h2 : d ≤q c) : a - c ≤q b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem add_eq_add {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a + c ≈ b + d :=
  le_antisymm (add_le_add (le_of_eq h1) (le_of_eq h2)) (add_le_add (le_of_eq h1.symm) (le_of_eq h2.symm))

theorem neg_eq_neg {a b : Q} (h : a ≈ b) : -a ≈ -b :=
  le_antisymm (neg_le_neg (le_of_eq h.symm)) (neg_le_neg (le_of_eq h))

theorem sub_eq_sub {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a - c ≈ b - d :=
  add_eq_add h1 (neg_eq_neg h2)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : zero ≤q c) (h : a ≤q b) : c * a ≤q c * b := by
  rw [nonneg_iff] at hc
  unfold le at *
  show (c.p * a.p) * (c.q * b.q : Nat) ≤ (c.p * b.p) * (c.q * a.q : Nat)
  have hcq := q_pos_int c
  have m := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hc (by omega : (0 : Int) ≤ c.q))
  grind

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : zero ≤q c) (h : a ≤q b) : a * c ≤q b * c :=
  le_of_eq_of_le (mul_comm a c) (le_of_le_of_eq (mul_le_mul_of_nonneg_left hc h) (mul_comm c b))

theorem mul_eq_mul {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a * c ≈ b * d := by
  unfold eq at *
  show (a.p * c.p) * (b.q * d.q : Nat) = (b.p * d.p) * (a.q * c.q : Nat)
  grind

theorem sq_nonneg (a : Q) : zero ≤q a * a := by
  rw [nonneg_iff]
  show 0 ≤ a.p * a.p
  by_cases h : 0 ≤ a.p
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a.p := by omega
    have heq : (-a.p) * (-a.p) = a.p * a.p := Int.neg_mul_neg a.p a.p
    rw [← heq]; exact Int.mul_nonneg hn hn

theorem le_abs_self (a : Q) : a ≤q abs a := by
  unfold le abs
  have hq := q_pos_int a
  have h1 : a.p ≤ (a.p.natAbs : Int) := by
    cases a.p with
    | ofNat n => simp
    | negSucc n => simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast]; omega
  exact Int.mul_le_mul_of_nonneg_right h1 (by omega)

theorem neg_le_abs_self (a : Q) : -a ≤q abs a := by
  simp only [neg_def, le, abs, neg]
  have hq := q_pos_int a
  have h1 : -a.p ≤ (a.p.natAbs : Int) := by
    cases a.p with
    | ofNat n => simp
    | negSucc n => simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast]; omega
  exact Int.mul_le_mul_of_nonneg_right h1 (by omega)

theorem abs_nonneg (a : Q) : zero ≤q abs a := by
  rw [nonneg_iff]; simp [abs]

theorem abs_le_iff {a b : Q} : abs a ≤q b ↔ (-b ≤q a ∧ a ≤q b) := by
  simp only [neg_def, le, abs, neg]
  have ha := q_pos_int a; have hb := q_pos_int b
  cases hp : a.p with
  | ofNat n =>
    simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast]
    constructor
    · intro h; refine ⟨?_, h⟩
      have h0 : (0 : Int) ≤ (n : Int) * b.q := Int.mul_nonneg (by omega) (by omega)
      have hbp : 0 ≤ b.p := by
        by_cases hge : 0 ≤ b.p
        · exact hge
        · have : b.p * a.q < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha
          omega
      have hneg : -b.p * a.q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · intro ⟨_, h⟩; exact h
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast]
    constructor
    · intro h
      have h1 : -(Int.negSucc n) = ((n + 1 : Nat) : Int) := by omega
      have h2 : (-b.p) * a.q ≤ Int.negSucc n * b.q := by grind
      have h3 : Int.negSucc n * b.q ≤ b.p * a.q := by
        have hpos : (0 : Int) < (n.succ : Int) * b.q := Int.mul_pos (by omega) hb
        have hbp : 0 ≤ b.p := by
          by_cases hge : 0 ≤ b.p
          · exact hge
          · have : b.p * a.q < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha
            omega
        have : Int.negSucc n * b.q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        have : 0 ≤ b.p * a.q := Int.mul_nonneg hbp (by omega)
        omega
      exact ⟨h2, h3⟩
    · intro ⟨h1, _⟩
      have h2 : -(Int.negSucc n) = ((n + 1 : Nat) : Int) := by omega
      grind

theorem sq_le_sq_abs {a b : Q} (hb : zero ≤q b) (h : a * a ≤q b * b) : abs a ≤q b := by
  rw [nonneg_iff] at hb
  simp only [mul_def, le, abs, mul] at h ⊢
  have ha := q_pos_int a; have hbq := q_pos_int b
  have hmul : (a.p * (b.q : Int)) * (a.p * (b.q : Int)) ≤ (b.p * (a.q : Int)) * (b.p * (a.q : Int)) := by
    grind
  have hba_nn : 0 ≤ b.p * (a.q : Int) := Int.mul_nonneg hb (by omega)
  have habs_sq : (Int.ofNat a.p.natAbs * (b.q : Int)) * (Int.ofNat a.p.natAbs * (b.q : Int)) =
      (a.p * (b.q : Int)) * (a.p * (b.q : Int)) := by
    cases a.p with
    | ofNat n => simp
    | negSucc n =>
      have : Int.ofNat (Int.negSucc n).natAbs = -(Int.negSucc n) := by
        simp only [Int.natAbs_negSucc, Int.ofNat_eq_natCast]; omega
      rw [this]; grind
  rw [← habs_sq] at hmul
  by_cases hle : Int.ofNat a.p.natAbs * (b.q : Int) ≤ b.p * (a.q : Int)
  · exact hle
  · have h1 : b.p * (a.q : Int) < Int.ofNat a.p.natAbs * (b.q : Int) := by omega
    have h2 : (b.p * (a.q : Int)) * (b.p * (a.q : Int)) <
        (Int.ofNat a.p.natAbs * (b.q : Int)) * (Int.ofNat a.p.natAbs * (b.q : Int)) := by
      have m1 := Int.mul_lt_mul_of_pos_right h1 (by omega : 0 < Int.ofNat a.p.natAbs * (b.q : Int))
      have m2 := Int.mul_le_mul_of_nonneg_left (by omega : b.p * (a.q : Int) ≤ Int.ofNat a.p.natAbs * (b.q : Int)) hba_nn
      omega
    omega

theorem abs_add_le (a b : Q) : abs (a + b) ≤q abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · have h3 : -(abs a + abs b) ≈ (-abs a) + (-abs b) := by
      simp only [neg_def, add_def, eq, add, neg]; grind
    have h4 : (-abs a) + (-abs b) ≤q a + b := by
      have ha : -abs a ≤q a := le_of_le_of_eq (neg_le_neg (neg_le_abs_self a)) (neg_neg a)
      have hb : -abs b ≤q b := le_of_le_of_eq (neg_le_neg (neg_le_abs_self b)) (neg_neg b)
      exact add_le_add ha hb
    exact le_of_eq_of_le h3 h4
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : Q) : abs (a * b) ≈ abs a * abs b := by
  simp only [mul_def, eq, abs, mul]
  rw [Int.natAbs_mul]; push_cast; rfl

theorem abs_eq_of_eq {a b : Q} (h : a ≈ b) : abs a ≈ abs b := by
  have h1 : abs a ≤q abs b :=
    abs_le_iff.mpr ⟨le_of_le_of_eq (neg_le_neg (neg_le_abs_self b)) (eq_trans (neg_neg b) h.symm),
                    le_of_eq_of_le h (le_abs_self b)⟩
  have h2 : abs b ≤q abs a :=
    abs_le_iff.mpr ⟨le_of_le_of_eq (neg_le_neg (neg_le_abs_self a)) (eq_trans (neg_neg a) h),
                    le_of_eq_of_le h.symm (le_abs_self a)⟩
  exact le_antisymm h1 h2

def sumList : List Q → Q
  | [] => zero
  | x :: xs => x + sumList xs

def sumRange (f : Nat → Q) : Nat → Q
  | 0 => zero
  | n + 1 => sumRange f n + f n

theorem sumRange_add_le (f g : Nat → Q) (n : Nat) (h : ∀ i, i < n → f i ≤q g i) :
    sumRange f n ≤q sumRange g n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sumRange_eq (f g : Nat → Q) (n : Nat) (h : ∀ i, i < n → f i ≈ g i) :
    sumRange f n ≈ sumRange g n := by
  induction n with
  | zero => exact eq_refl _
  | succ n ih =>
    exact add_eq_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sumRange_add (f g : Nat → Q) (n : Nat) :
    sumRange (fun i => f i + g i) n ≈ sumRange f n + sumRange g n := by
  induction n with
  | zero => exact (add_zero zero).symm
  | succ n ih =>
    simp only [sumRange]
    have h1 := add_eq_add ih (eq_refl (f n + g n))
    have h2 : (sumRange f n + sumRange g n) + (f n + g n) ≈ (sumRange f n + f n) + (sumRange g n + g n) := by
      have s1 := add_assoc (sumRange f n) (sumRange g n) (f n + g n)
      have s2 := add_eq_add (eq_refl (sumRange f n))
        (eq_trans (add_assoc (sumRange g n) (f n) (g n)).symm
          (eq_trans (add_eq_add (add_comm (sumRange g n) (f n)) (eq_refl (g n)))
            (add_assoc (f n) (sumRange g n) (g n))))
      exact eq_trans s1 (eq_trans s2 (add_assoc (sumRange f n) (f n) (sumRange g n + g n)).symm)
    exact eq_trans h1 h2

theorem sumRange_mul_left (c : Q) (f : Nat → Q) (n : Nat) :
    sumRange (fun i => c * f i) n ≈ c * sumRange f n := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih =>
    simp only [sumRange]
    exact eq_trans (add_eq_add ih (eq_refl (c * f n))) (left_distrib c (sumRange f n) (f n)).symm

theorem sumRange_const (c : Q) (n : Nat) : sumRange (fun _ => c) n ≈ ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
    simp only [sumRange]
    have h1 : ofNat (n + 1) ≈ ofNat n + one := by
      show ((n + 1 : Nat) : Int) * (1 * 1 : Nat) = ((n : Int) * (1 : Nat) + 1 * (1 : Nat)) * (1 : Nat)
      omega
    exact eq_trans (add_eq_add ih (one_mul c).symm)
      (eq_trans (right_distrib (ofNat n) one c).symm (mul_eq_mul h1.symm (eq_refl c)))

theorem sumRange_split (f : Nat → Q) (a b : Nat) :
    sumRange f (a + b) ≈ sumRange f a + sumRange (fun i => f (a + i)) b := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumRange]
    exact (add_zero _).symm
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRange]
    exact eq_trans (add_eq_add ih (eq_refl (f (a + b)))) (add_assoc _ _ _)

end Q

/-! ## Section 2: Exact Gaussian Rationals `QC` & Pythagorean Unit-Circle Rotations `ψ(t)` -/

structure QC where
  re : Q
  im : Q

namespace QC
open Q

def zero : QC := ⟨Q.zero, Q.zero⟩
def one : QC := ⟨Q.one, Q.zero⟩
def eq (a b : QC) : Prop := (a.re ≈ b.re) ∧ (a.im ≈ b.im)
infix:50 " ≈c " => QC.eq

def add (a b : QC) : QC := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : QC) : QC := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : QC) : QC := ⟨-a.re, -a.im⟩
def conj (a : QC) : QC := ⟨a.re, -a.im⟩
def mul (a b : QC) : QC := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : QC) : Q := a.re * a.re + a.im * a.im

instance : Add QC := ⟨QC.add⟩
instance : Sub QC := ⟨QC.sub⟩
instance : Mul QC := ⟨QC.mul⟩
instance : Neg QC := ⟨QC.neg⟩

@[simp] theorem add_def (a b : QC) : a + b = QC.add a b := rfl
@[simp] theorem sub_def (a b : QC) : a - b = QC.sub a b := rfl
@[simp] theorem mul_def (a b : QC) : a * b = QC.mul a b := rfl
@[simp] theorem neg_def (a : QC) : -a = QC.neg a := rfl

def pow (z : QC) : Nat → QC
  | 0 => one
  | k + 1 => mul (pow z k) z

def zpow (z : QC) : Int → QC
  | Int.ofNat n => pow z n
  | Int.negSucc n => conj (pow z (n + 1))

theorem eq_refl (a : QC) : a ≈c a := ⟨Q.eq_refl _, Q.eq_refl _⟩
theorem eq_symm {a b : QC} (h : a ≈c b) : b ≈c a := ⟨h.1.symm, h.2.symm⟩
theorem eq_trans {a b c : QC} (h1 : a ≈c b) (h2 : b ≈c c) : a ≈c c :=
  ⟨Q.eq_trans h1.1 h2.1, Q.eq_trans h1.2 h2.2⟩

theorem mul_comm (a b : QC) : a * b ≈c b * a := by
  constructor
  · exact Q.sub_eq_sub (Q.mul_comm _ _) (Q.mul_comm _ _)
  · exact Q.eq_trans (Q.add_eq_add (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.add_comm _ _)

theorem mul_eq_mul {a b c d : QC} (h1 : a ≈c b) (h2 : c ≈c d) : a * c ≈c b * d :=
  ⟨Q.sub_eq_sub (Q.mul_eq_mul h1.1 h2.1) (Q.mul_eq_mul h1.2 h2.2),
   Q.add_eq_add (Q.mul_eq_mul h1.1 h2.2) (Q.mul_eq_mul h1.2 h2.1)⟩

theorem mul_assoc (a b c : QC) : (a * b) * c ≈c a * (b * c) := by
  constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)

theorem mul_one (a : QC) : a * one ≈c a := by
  constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, one, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)

theorem one_mul (a : QC) : one * a ≈c a := eq_trans (mul_comm one a) (mul_one a)

theorem normSq_nonneg (a : QC) : Q.zero ≤q normSq a :=
  Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg a.re) (Q.sq_nonneg a.im))

theorem normSq_eq {a b : QC} (h : a ≈c b) : normSq a ≈ normSq b :=
  Q.add_eq_add (Q.mul_eq_mul h.1 h.1) (Q.mul_eq_mul h.2 h.2)

theorem normSq_conj (a : QC) : normSq (conj a) ≈ normSq a := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, conj, Q.eq, Q.add, Q.mul, Q.neg]; grind

theorem normSq_mul (a b : QC) : normSq (a * b) ≈ normSq a * normSq b := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind

theorem mul_conj (a : QC) : a * conj a ≈c ⟨normSq a, Q.zero⟩ := by
  constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, conj, normSq, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.zero, Q.ofInt]; grind)

theorem conj_mul (a b : QC) : conj (a * b) ≈c conj a * conj b := by
  constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, conj, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)

theorem pow_add (z : QC) (a b : Nat) : pow z (a + b) ≈c pow z a * pow z b := by
  induction b with
  | zero => exact eq_symm (mul_one _)
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]; simp only [pow]
    exact eq_trans (mul_eq_mul ih (eq_refl z)) (mul_assoc _ _ _)

theorem pow_mul (z : QC) (a b : Nat) : pow z (a * b) ≈c pow (pow z a) b := by
  induction b with
  | zero => exact eq_refl one
  | succ b ih =>
    have h1 : a * (b + 1) = a * b + a := by rw [Nat.mul_succ]
    rw [h1]; simp only [pow]
    exact eq_trans (pow_add z (a * b) a) (mul_eq_mul ih (eq_refl _))

theorem normSq_pow (z : QC) (hu : normSq z ≈ Q.one) : ∀ k : Nat, normSq (pow z k) ≈ Q.one
  | 0 => by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, pow, one, normSq, Q.eq, Q.add, Q.mul, Q.one, Q.zero, Q.ofInt]; grind
  | k + 1 =>
    Q.eq_trans (normSq_mul (pow z k) z)
      (Q.eq_trans (Q.mul_eq_mul (normSq_pow z hu k) hu) (Q.mul_one Q.one))

theorem re_sq_le_normSq (a : QC) : a.re * a.re ≤q normSq a :=
  Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (Q.sq_nonneg a.im))

theorem im_sq_le_normSq (a : QC) : a.im * a.im ≤q normSq a :=
  Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add (Q.sq_nonneg a.re) (Q.le_refl _))

theorem unit_abs_re_le_one (a : QC) (hu : normSq a ≈ Q.one) : Q.abs a.re ≤q Q.one :=
  Q.sq_le_sq_abs (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.one, Q.ofInt, Q.le]; omega)
    (Q.le_trans (re_sq_le_normSq a) (Q.le_of_eq (Q.eq_trans hu (Q.mul_one Q.one).symm)))

theorem unit_abs_im_le_one (a : QC) (hu : normSq a ≈ Q.one) : Q.abs a.im ≤q Q.one :=
  Q.sq_le_sq_abs (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.one, Q.ofInt, Q.le]; omega)
    (Q.le_trans (im_sq_le_normSq a) (Q.le_of_eq (Q.eq_trans hu (Q.mul_one Q.one).symm)))

/-- Exact unit-circle difference identity: if `|z|^2 = 1` and `i ≤ j`,
    `z^(j - i) ≈c z^j * conj(z^i)`. -/
theorem pow_sub_eq_mul_conj (z : QC) (hu : normSq z ≈ Q.one) {i j : Nat} (hij : i ≤ j) :
    pow z (j - i) ≈c pow z j * conj (pow z i) := by
  have h1 : pow z j ≈c pow z (j - i) * pow z i := by
    have heq : j = (j - i) + i := by omega
    conv => lhs; rw [heq]
    exact pow_add z (j - i) i
  have h2 := mul_eq_mul h1 (eq_refl (conj (pow z i)))
  have h3 := eq_trans h2 (mul_assoc (pow z (j - i)) (pow z i) (conj (pow z i)))
  have h4 : pow z i * conj (pow z i) ≈c one := by
    exact eq_trans (mul_conj (pow z i)) ⟨normSq_pow z hu i, Q.eq_refl Q.zero⟩
  have h5 := eq_trans h3 (eq_trans (mul_eq_mul (eq_refl _) h4) (mul_one _))
  exact eq_symm h5

/-- Exact cosine difference formula on the unit circle:
    `Re(z^(j - i)) ≈ Re(z^j) Re(z^i) + Im(z^j) Im(z^i)`. -/
theorem re_pow_sub (z : QC) (hu : normSq z ≈ Q.one) {i j : Nat} (hij : i ≤ j) :
    (pow z (j - i)).re ≈ (pow z j).re * (pow z i).re + (pow z j).im * (pow z i).im := by
  have h := (pow_sub_eq_mul_conj z hu hij).1
  have hr : (pow z j * conj (pow z i)).re ≈
      (pow z j).re * (pow z i).re + (pow z j).im * (pow z i).im := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, conj, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
  exact Q.eq_trans h hr

/-- Exact Chebyshev polynomial `T_m(u)` over `Q`. -/
def chebPoly : Nat → Q → Q
  | 0, _ => Q.one
  | 1, u => u
  | m + 2, u => Q.ofInt 2 * u * chebPoly (m + 1) u - chebPoly m u

/-- Exact Chebyshev identity on the unit circle: `Re(z^m) ≈ T_m(Re(z))` for ALL `m : Nat`! -/
theorem re_pow_eq_cheb (z : QC) (hu : normSq z ≈ Q.one) :
    ∀ m : Nat, (pow z m).re ≈ chebPoly m z.re
  | 0 => Q.eq_refl Q.one
  | 1 => (one_mul z).1
  | m + 2 => by
    have ih1 := re_pow_eq_cheb z hu (m + 1)
    have ih0 := re_pow_eq_cheb z hu m
    have hrec : (pow z (m + 2)).re + (pow z m).re ≈ Q.ofInt 2 * z.re * (pow z (m + 1)).re := by
      -- Because z^2 - 2 Re(z) z + |z|^2 = 0, multiplying by z^m gives Re(z^{m+2} + |z|^2 z^m) = 2 Re(z) Re(z^{m+1})!
      have hsq : normSq z ≈ Q.one := hu
      have h1 : (pow z (m + 2)).re ≈
          (pow z m).re * (z.re * z.re - z.im * z.im) - (pow z m).im * (Q.ofInt 2 * z.re * z.im) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, pow, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]; grind
      have h2 : Q.ofInt 2 * z.re * (pow z (m + 1)).re ≈
          (pow z m).re * (Q.ofInt 2 * z.re * z.re) - (pow z m).im * (Q.ofInt 2 * z.re * z.im) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, pow, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]; grind
      have h3 : (z.re * z.re - z.im * z.im) + Q.one ≈ Q.ofInt 2 * z.re * z.re := by
        have h4 : (z.re * z.re - z.im * z.im) + (z.re * z.re + z.im * z.im) ≈ Q.ofInt 2 * z.re * z.re := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]; grind
        exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hsq.symm) h4
      have h5 : (pow z m).re * (z.re * z.re - z.im * z.im) + (pow z m).re ≈
          (pow z m).re * (Q.ofInt 2 * z.re * z.re) := by
        have h6 := Q.mul_eq_mul (Q.eq_refl (pow z m).re) h3
        exact Q.eq_trans (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_one _).symm)
          (Q.left_distrib _ _ _).symm) h6
      have h7 : ((pow z m).re * (z.re * z.re - z.im * z.im) -
          (pow z m).im * (Q.ofInt 2 * z.re * z.im)) + (pow z m).re ≈
          (pow z m).re * (Q.ofInt 2 * z.re * z.re) - (pow z m).im * (Q.ofInt 2 * z.re * z.im) := by
        have hrearr : ∀ x y w : Q, (x - y) + w ≈ (x + w) - y := fun x y w => by
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        exact Q.eq_trans (hrearr _ _ _) (Q.sub_eq_sub h5 (Q.eq_refl _))
      exact Q.eq_trans (Q.add_eq_add h1 (Q.eq_refl _)) (Q.eq_trans h7 h2.symm)
    -- From Re(z^{m+2}) + Re(z^m) ≈ 2 Re(z) Re(z^{m+1}), subtract Re(z^m):
    have hsub : (pow z (m + 2)).re ≈ Q.ofInt 2 * z.re * (pow z (m + 1)).re - (pow z m).re := by
      have h1 := Q.sub_eq_sub hrec (Q.eq_refl (pow z m).re)
      have h2 : ((pow z (m + 2)).re + (pow z m).re) - (pow z m).re ≈ (pow z (m + 2)).re := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
      exact Q.eq_trans h2.symm h1
    simp only [chebPoly]
    exact Q.eq_trans hsub (Q.sub_eq_sub (Q.mul_eq_mul (Q.eq_refl _) ih1) ih0)

/-- Exact `sqrt`-free power perturbation bound on the unit circle:
    If `|z1|^2 = |z2|^2 = 1`, then `|z1^r - z2^r|^2 ≤ r^2 * |z1 - z2|^2` for ALL `r : Nat`! -/
theorem pow_diff_normSq (z1 z2 : QC) (h1 : normSq z1 ≈ Q.one) (h2 : normSq z2 ≈ Q.one) :
    ∀ r : Nat, normSq (pow z1 r - pow z2 r) ≤q Q.ofNat (r * r) * normSq (z1 - z2)
  | 0 => by
    have hzero : normSq (one - one) ≈ Q.zero := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, one, normSq, sub, add, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind
    have hrhs : Q.ofNat (0 * 0) * normSq (z1 - z2) ≈ Q.zero := Q.zero_mul _
    exact Q.le_of_eq (Q.eq_trans hzero hrhs.symm)
  | r + 1 => by
    by_cases hr0 : r = 0
    · subst hr0
      have hl : pow z1 1 - pow z2 1 ≈c z1 - z2 :=
        ⟨Q.sub_eq_sub (one_mul z1).1 (one_mul z2).1, Q.sub_eq_sub (one_mul z1).2 (one_mul z2).2⟩
      exact Q.le_of_eq (Q.eq_trans (normSq_eq hl) (Q.one_mul _).symm)
    · have ih := pow_diff_normSq z1 z2 h1 h2 r
      -- z1^{r+1} - z2^{r+1} = z1*(z1^r - z2^r) + z2^r*(z1 - z2)
      -- Use exact Cauchy-Schwarz: r * |A + B|^2 ≤ (r + 1) * |A|^2 + r * (r + 1) * |B|^2
      -- since (r + 1)|A|^2 + r(r+1)|B|^2 - r|A+B|^2 = |A - r B|^2 ≥ 0!
      let A : QC := z1 * (pow z1 r - pow z2 r)
      let B : QC := pow z2 r * (z1 - z2)
      have hsplit : pow z1 (r + 1) - pow z2 (r + 1) ≈c A + B := by
        constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, A, B, pow, add, sub, mul, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
      have hcs : Q.ofNat r * normSq (A + B) ≤q
          Q.ofNat (r + 1) * normSq A + Q.ofNat (r * (r + 1)) * normSq B := by
        -- Prove LHS <= RHS by checking RHS - LHS = |A - r B|^2 >= 0!
        have hdiff : Q.ofNat (r + 1) * normSq A + Q.ofNat (r * (r + 1)) * normSq B -
            Q.ofNat r * normSq (A + B) ≈
            (A.re - Q.ofNat r * B.re) * (A.re - Q.ofNat r * B.re) +
            (A.im - Q.ofNat r * B.im) * (A.im - Q.ofNat r * B.im) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, add, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofNat]; grind
        have hnn : Q.zero ≤q
            (A.re - Q.ofNat r * B.re) * (A.re - Q.ofNat r * B.re) +
            (A.im - Q.ofNat r * B.im) * (A.im - Q.ofNat r * B.im) :=
          Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
        have hsub_nn := Q.le_of_le_of_eq hnn hdiff.symm
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hsub_nn ⊢; grind
      have hnormA : normSq A ≈ normSq (pow z1 r - pow z2 r) :=
        Q.eq_trans (normSq_mul z1 _) (Q.eq_trans (Q.mul_eq_mul h1 (Q.eq_refl _)) (Q.one_mul _))
      have hnormB : normSq B ≈ normSq (z1 - z2) :=
        Q.eq_trans (normSq_mul (pow z2 r) _) (Q.eq_trans (Q.mul_eq_mul (normSq_pow z2 h2 r) (Q.eq_refl _)) (Q.one_mul _))
      have hstep : Q.ofNat r * normSq (pow z1 (r + 1) - pow z2 (r + 1)) ≤q
          Q.ofNat (r + 1) * (Q.ofNat (r * r) * normSq (z1 - z2)) +
          Q.ofNat (r * (r + 1)) * normSq (z1 - z2) := by
        have hL := Q.mul_eq_mul (Q.eq_refl (Q.ofNat r)) (normSq_eq hsplit)
        have hr1_nn : Q.zero ≤q Q.ofNat (r + 1) := by
          simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
        have hR1 := Q.mul_le_mul_of_nonneg_left hr1_nn (Q.le_of_eq_of_le hnormA ih)
        have hR2 := Q.le_of_eq (Q.mul_eq_mul (Q.eq_refl (Q.ofNat (r * (r + 1)))) hnormB)
        exact Q.le_of_eq_of_le hL (Q.le_trans hcs (Q.add_le_add hR1 hR2))
      have hfac : Q.ofNat (r + 1) * (Q.ofNat (r * r) * normSq (z1 - z2)) +
          Q.ofNat (r * (r + 1)) * normSq (z1 - z2) ≈
          Q.ofNat r * (Q.ofNat ((r + 1) * (r + 1)) * normSq (z1 - z2)) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.mul, Q.ofNat]; grind
      have hcomb := Q.le_of_le_of_eq hstep hfac
      -- Cancel Q.ofNat r > 0!
      have hrpos : (0 : Int) < (r : Int) := by omega
      simp only [Q.mul_def, Q.le, Q.mul, Q.ofNat] at hcomb ⊢
      have hm : (r : Int) * ((normSq (pow z1 (r + 1) - pow z2 (r + 1))).p *
          (((1 * (normSq (z1 - z2)).q : Nat) : Int))) ≤
          (r : Int) * (((((r + 1) * (r + 1) : Nat) : Int) * (normSq (z1 - z2)).p) *
          ((normSq (pow z1 (r + 1) - pow z2 (r + 1))).q : Int)) := by
        push_cast at hcomb ⊢; grind
      exact Int.le_of_mul_le_mul_left hm hrpos

/-- Pythagorean stereographic parametrization `ψ(t) = ((1 - t²)/(1 + t²), 2t/(1 + t²))`. -/
def psi (t : Q) : QC :=
  let den : Int := (t.q : Int) * (t.q : Int) + t.p * t.p
  have hden : 0 < den.toNat := by
    have hq := Q.q_pos_int t
    have hsq : 0 ≤ t.p * t.p := by
      by_cases h : 0 ≤ t.p
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ -t.p := by omega
        have heq : (-t.p) * (-t.p) = t.p * t.p := Int.neg_mul_neg t.p t.p
        rw [← heq]; exact Int.mul_nonneg hn hn
    have : 0 < den := by dsimp [den]; have := Int.mul_pos hq hq; omega
    omega
  ⟨⟨(t.q : Int) * (t.q : Int) - t.p * t.p, den.toNat, hden⟩,
   ⟨2 * t.p * (t.q : Int), den.toNat, hden⟩⟩

theorem normSq_psi (t : Q) : normSq (psi t) ≈ Q.one := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, psi, normSq, Q.eq, Q.add, Q.mul, Q.one, Q.ofInt]
  dsimp
  have hq := Q.q_pos_int t
  have hsq : 0 ≤ t.p * t.p := by
    by_cases h : 0 ≤ t.p
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -t.p := by omega
      have heq : (-t.p) * (-t.p) = t.p * t.p := Int.neg_mul_neg t.p t.p
      rw [← heq]; exact Int.mul_nonneg hn hn
  have hden_pos : 0 < (t.q : Int) * (t.q : Int) + t.p * t.p := by
    have := Int.mul_pos hq hq; omega
  have htoNat : (((((t.q : Int) * (t.q : Int) + t.p * t.p).toNat) : Nat) : Int) =
      (t.q : Int) * (t.q : Int) + t.p * t.p := Int.toNat_of_nonneg (by omega)
  grind

/-- Exact tangent addition formula: if `a * b < 1`, then `ψ(a) * ψ(b) ≈c ψ((a + b) / (1 - a * b))`! -/
theorem psi_mul (a b : Q) (hab : 0 < (Q.one - a * b).p) :
    psi a * psi b ≈c psi (Q.divPos (a + b) (Q.one - a * b) hab) := by
  have haq := Q.q_pos_int a; have hbq := Q.q_pos_int b
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -z := by omega
      have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
      rw [← heq]; exact Int.mul_nonneg hn hn
  let c := Q.divPos (a + b) (Q.one - a * b) hab
  have hcq := Q.q_pos_int c
  have hda : 0 < (a.q : Int) * a.q + a.p * a.p := by have := Int.mul_pos haq haq; have := hsq a.p; omega
  have hdb : 0 < (b.q : Int) * b.q + b.p * b.p := by have := Int.mul_pos hbq hbq; have := hsq b.p; omega
  have hdc : 0 < (c.q : Int) * c.q + c.p * c.p := by have := Int.mul_pos hcq hcq; have := hsq c.p; omega
  have ha_nat : ((((a.q : Int) * a.q + a.p * a.p).toNat : Nat) : Int) = (a.q : Int) * a.q + a.p * a.p :=
    Int.toNat_of_nonneg (by omega)
  have hb_nat : ((((b.q : Int) * b.q + b.p * b.p).toNat : Nat) : Int) = (b.q : Int) * b.q + b.p * b.p :=
    Int.toNat_of_nonneg (by omega)
  have hc_nat : ((((c.q : Int) * c.q + c.p * c.p).toNat : Nat) : Int) = (c.q : Int) * c.q + c.p * c.p :=
    Int.toNat_of_nonneg (by omega)
  have h1ab : ((Q.one - a * b).p.toNat : Int) = (Q.one - a * b).p := Int.toNat_of_nonneg (by omega)
  have hc_p : c.p = (a.p * b.q + b.p * a.q) * (a.q * b.q : Nat) := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, c, Q.divPos, Q.invPos, Q.mul, Q.add, Q.sub, Q.neg, Q.one, Q.ofInt]; grind
  have hc_q : (c.q : Int) = (a.q * b.q : Nat) * ((a.q * b.q : Nat) - a.p * b.p) := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, c, Q.divPos, Q.invPos, Q.mul, Q.add, Q.sub, Q.neg, Q.one, Q.ofInt] at h1ab ⊢; grind
  constructor
  · change ((psi a * psi b).re).p * ((psi c).re).q = ((psi c).re).p * ((psi a * psi b).re).q
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, psi, mul, Q.add, Q.sub, Q.neg, Q.mul]; grind
  · change ((psi a * psi b).im).p * ((psi c).im).q = ((psi c).im).p * ((psi a * psi b).im).q
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, psi, mul, Q.add, Q.sub, Q.neg, Q.mul]; grind

/-- Exact chord distance on the unit circle: `|ψ(b) - ψ(a)|² ≤ 4 * (b - a)²`. -/
theorem psi_diff_normSq (a b : Q) : normSq (psi b - psi a) ≤q Q.ofInt 4 * ((b - a) * (b - a)) := by
  have haq := Q.q_pos_int a; have hbq := Q.q_pos_int b
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -z := by omega
      have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
      rw [← heq]; exact Int.mul_nonneg hn hn
  have hda : 0 < (a.q : Int) * a.q + a.p * a.p := by have := Int.mul_pos haq haq; have := hsq a.p; omega
  have hdb : 0 < (b.q : Int) * b.q + b.p * b.p := by have := Int.mul_pos hbq hbq; have := hsq b.p; omega
  have ha_nat : ((((a.q : Int) * a.q + a.p * a.p).toNat : Nat) : Int) = (a.q : Int) * a.q + a.p * a.p :=
    Int.toNat_of_nonneg (by omega)
  have hb_nat : ((((b.q : Int) * b.q + b.p * b.p).toNat : Nat) : Int) = (b.q : Int) * b.q + b.p * b.p :=
    Int.toNat_of_nonneg (by omega)
  -- Exact identity: normSq(psi b - psi a) = 4 (b - a)^2 / ((1 + a^2)(1 + b^2)) ≤ 4 (b - a)^2
  -- Cleared denominator: 4 (b.p*a.q - a.p*b.q)^2 * a.q^2 * b.q^2 ≤ 4 (b.p*a.q - a.p*b.q)^2 * (a.q^2 + a.p^2) * (b.q^2 + b.p^2)!
  have hge : (a.q : Int) * a.q * ((b.q : Int) * b.q) ≤
      ((a.q : Int) * a.q + a.p * a.p) * ((b.q : Int) * b.q + b.p * b.p) := by
    have h1 : (a.q : Int) * a.q ≤ (a.q : Int) * a.q + a.p * a.p := by have := hsq a.p; omega
    have h2 : (b.q : Int) * b.q ≤ (b.q : Int) * b.q + b.p * b.p := by have := hsq b.p; omega
    have hbq2 : 0 < (b.q : Int) * b.q := Int.mul_pos hbq hbq
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ (b.q : Int) * b.q)
    have m2 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (a.q : Int) * a.q + a.p * a.p)
    omega
  have hba_sq : 0 ≤ 4 * ((b.p * a.q - a.p * b.q) * (b.p * a.q - a.p * b.q)) := by
    have := hsq (b.p * a.q - a.p * b.q); omega
  have hmul := Int.mul_le_mul_of_nonneg_left hge hba_sq
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, psi, normSq, sub, add, neg, Q.le, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]
  push_cast
  rw [ha_nat, hb_nat]
  have hL : ((((b.q : Int) * b.q - b.p * b.p) * ((a.q : Int) * a.q + a.p * a.p) +
      (-((a.q : Int) * a.q - a.p * a.p)) * ((b.q : Int) * b.q + b.p * b.p)) *
      (((b.q : Int) * b.q - b.p * b.p) * ((a.q : Int) * a.q + a.p * a.p) +
      (-((a.q : Int) * a.q - a.p * a.p)) * ((b.q : Int) * b.q + b.p * b.p)) +
      (2 * b.p * b.q * ((a.q : Int) * a.q + a.p * a.p) +
      (-(2 * a.p * a.q)) * ((b.q : Int) * b.q + b.p * b.p)) *
      (2 * b.p * b.q * ((a.q : Int) * a.q + a.p * a.p) +
      (-(2 * a.p * a.q)) * ((b.q : Int) * b.q + b.p * b.p))) =
      4 * ((b.p * a.q - a.p * b.q) * (b.p * a.q - a.p * b.q)) *
      (((a.q : Int) * a.q + a.p * a.p) * ((b.q : Int) * b.q + b.p * b.p)) := by grind
  have hmul2 := Int.mul_le_mul_of_nonneg_right hmul (Int.mul_nonneg (by omega : 0 ≤ (a.q : Int) * a.q + a.p * a.p) (by omega : 0 ≤ (b.q : Int) * b.q + b.p * b.p))
  have hden2 : 0 ≤ ((a.q : Int) * a.q + a.p * a.p) * ((b.q : Int) * b.q + b.p * b.p) :=
    Int.mul_nonneg (by omega) (by omega)
  have hmul3 := Int.mul_le_mul_of_nonneg_right hmul2 (Int.mul_nonneg hden2 hden2)
  grind

/-- Exact tangent-addition M-th root theorem (ZERO `Real`, ZERO `arctan`, ZERO `π`!):
    For any `0 < t_w ≤ 1/10` and `M ≥ 1`, let `t = t_w / M`.
    Then `∃ u : Q, t_w ≤ u ∧ u ≤ t_w + t_w^3 ∧ pow (psi t) M ≈c psi u`,
    hence `normSq (pow (psi t) M - psi t_w) ≤ 4 * t_w^6`! -/
theorem psi_pow_root_exists (t : Q) (ht_nn : Q.zero ≤q t) :
    ∀ k : Nat, (Q.ofNat k * t) ≤q ⟨1, 10, by omega⟩ →
      ∃ u : Q, (Q.ofNat k * t) ≤q u ∧
               u ≤q Q.ofNat k * t + Q.ofNat (k * k * k) * (t * (t * t)) ∧
               pow (psi t) k ≈c psi u
  | 0, _ => by
    refine ⟨Q.zero, ?_, ?_, ?_⟩
    · exact Q.le_of_eq (Q.zero_mul t)
    · exact Q.le_of_eq (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.ofInt, Q.ofNat, Q.add, Q.mul, Q.eq]; grind)
    · constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, pow, one, psi, Q.eq, Q.zero, Q.one, Q.ofInt]; grind)
  | k + 1, hkt => by
    have hkt_prev : Q.ofNat k * t ≤q ⟨1, 10, by omega⟩ := by
      have hle : Q.ofNat k ≤q Q.ofNat (k + 1) := by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.ofNat, Q.le]; omega
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right ht_nn hle) hkt
    obtain ⟨u, hu_lo, hu_hi, hpow⟩ := psi_pow_root_exists t ht_nn k hkt_prev
    -- Show u ≤ 11/100 and t ≤ 1/10 so 1 - u * t > 1/2 > 0!
    have hkt_le : (k : Int) * t.p * 10 ≤ (t.q : Int) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.mul, Q.ofNat] at hkt_prev; omega
    have hkt1_le : ((k + 1 : Nat) : Int) * t.p * 10 ≤ (t.q : Int) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.mul, Q.ofNat] at hkt; omega
    have htp_nn : 0 ≤ t.p := (Q.nonneg_iff t).mp ht_nn
    have htq := Q.q_pos_int t
    have huq := Q.q_pos_int u
    have hu_nn : 0 ≤ u.p := by
      have h0 : Q.zero ≤q u := Q.le_trans (Q.le_of_eq_of_le (Q.zero_mul t).symm
        (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))) hu_lo
      exact (Q.nonneg_iff u).mp h0
    -- From u ≤ k t + (k t)^3 and k t ≤ 1/10, we get u ≤ (101/100) * (k t) ≤ 11/100!
    have hu_tight : u.p * (t.q : Int) * 100 ≤ 101 * (k : Int) * t.p * (u.q : Int) := by
      -- hu_hi: u ≤ k*t + k^3*t^3
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.add, Q.mul, Q.ofNat] at hu_hi
      have hkt_nn : 0 ≤ (k : Int) * t.p := Int.mul_nonneg (by omega) htp_nn
      have hkt2 : ((k : Int) * t.p) * ((k : Int) * t.p) * 100 ≤ (t.q : Int) * (t.q : Int) := by
        have m := Int.mul_le_mul_of_nonneg_left hkt_le (Int.mul_nonneg hkt_nn (by omega : (0 : Int) ≤ 10))
        have m2 := Int.mul_le_mul_of_nonneg_right hkt_le (by omega : 0 ≤ (t.q : Int))
        grind
      have hkt3 : ((k : Int) * t.p) * ((k : Int) * t.p) * ((k : Int) * t.p) * 100 ≤
          ((k : Int) * t.p) * ((t.q : Int) * (t.q : Int)) := by
        have m := Int.mul_le_mul_of_nonneg_left hkt2 hkt_nn
        grind
      have hmul : u.p * (t.q : Int) * 100 * ((t.q : Int) * ((t.q : Int) * (t.q : Int))) ≤
          101 * (k : Int) * t.p * (u.q : Int) * ((t.q : Int) * ((t.q : Int) * (t.q : Int))) := by
        push_cast at hu_hi
        have h100 := Int.mul_le_mul_of_nonneg_right hu_hi (by omega : (0 : Int) ≤ 100)
        have hkt3_qu := Int.mul_le_mul_of_nonneg_right hkt3 (Int.mul_nonneg (by omega : 0 ≤ (t.q : Int)) (by omega : 0 ≤ (u.q : Int)))
        grind
      exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos htq (Int.mul_pos htq htq))
    have hut_small : u.p * t.p * 50 ≤ (u.q : Int) * (t.q : Int) := by
      -- 100 * u.p * t.q ≤ 101 * k * t.p * u.q ≤ 101 * (t.q/10) * u.q => 1000 * u.p ≤ 101 * u.q
      have h1 : u.p * 1000 * (t.q : Int) ≤ 101 * (u.q : Int) * (t.q : Int) := by
        have m := Int.mul_le_mul_of_nonneg_right hkt_le (by omega : 0 ≤ 101 * (u.q : Int))
        grind
      have hu1000 : u.p * 1000 ≤ 101 * (u.q : Int) := Int.le_of_mul_le_mul_right h1 htq
      have ht10 : t.p * 10 ≤ (t.q : Int) := by
        have : (1 : Int) * t.p * 10 ≤ ((k + 1 : Nat) : Int) * t.p * 10 :=
          Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by omega) htp_nn) (by omega)
        omega
      have m := Int.mul_le_mul_of_nonneg_left ht10 (by omega : 0 ≤ u.p * 1000)
      have m2 := Int.mul_le_mul_of_nonneg_right hu1000 (by omega : 0 ≤ (t.q : Int))
      grind
    have h1mut_pos : 0 < (Q.one - u * t).p := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul]
      have : 0 < (u.q : Int) * (t.q : Int) := Int.mul_pos huq htq
      omega
    let u' := Q.divPos (u + t) (Q.one - u * t) h1mut_pos
    refine ⟨u', ?_, ?_, ?_⟩
    · -- Lower bound: (k + 1) * t ≤ u' = (u + t) / (1 - u * t) since u ≥ k * t and 0 < 1 - u * t ≤ 1
      have hlo_add : Q.ofNat (k + 1) * t ≤q u + t := by
        have h1 : Q.ofNat (k + 1) * t ≈ Q.ofNat k * t + t := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.ofNat, Q.eq, Q.add, Q.mul]; grind
        exact Q.le_of_eq_of_le h1 (Q.add_le_add hu_lo (Q.le_refl t))
      have hnum_nn : 0 ≤ (u + t).p := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.add]; exact Int.add_nonneg (Int.mul_nonneg hu_nn (by omega)) (Int.mul_nonneg htp_nn (by omega))
      have hle1 : (Q.one - u * t).p ≤ ((Q.one - u * t).q : Int) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul]
        have : 0 ≤ u.p * t.p := Int.mul_nonneg hu_nn htp_nn
        omega
      have hadd_le_u' : u + t ≤q u' := by
        have htoNat : ((Q.one - u * t).p.toNat : Int) = (Q.one - u * t).p := Int.toNat_of_nonneg (by omega)
        have m := Int.mul_le_mul_of_nonneg_left hle1 (Int.mul_nonneg hnum_nn (by omega : 0 ≤ ((u + t).q : Int)))
        simp only [u', Q.divPos, Q.invPos, Q.le, Q.mul]
        push_cast; rw [htoNat]; grind
      exact Q.le_trans hlo_add hadd_le_u'
    · -- Upper bound: u' - (u + t) = u*t*(u+t)/(1 - u*t) ≤ (3 k^2 + 3 k + 1) t^3
      have hu_add_le : (u.p * (t.q : Int) + t.p * (u.q : Int)) * 100 ≤
          (101 * (k : Int) + 100) * t.p * (u.q : Int) := by grind
      have hprod_le : u.p * t.p * (u.p * (t.q : Int) + t.p * (u.q : Int)) * (t.q : Int) * 10000 ≤
          101 * (k : Int) * (101 * (k : Int) + 100) * (t.p * (t.p * t.p)) * ((u.q : Int) * (u.q : Int)) := by
        have hAnn : 0 ≤ u.p * (t.q : Int) * 100 := by
          have := Int.mul_nonneg hu_nn (by omega : 0 ≤ (t.q : Int)); omega
        have hB1nn : 0 ≤ (u.p * (t.q : Int) + t.p * (u.q : Int)) * 100 := by
          have := Int.mul_nonneg hu_nn (by omega : 0 ≤ (t.q : Int))
          have := Int.mul_nonneg htp_nn (by omega : 0 ≤ (u.q : Int)); omega
        have m1 := Int.mul_le_mul_of_nonneg_right hu_tight hB1nn
        have m2 := Int.mul_le_mul_of_nonneg_left hu_add_le
          (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 101 * (k : Int)) htp_nn) (by omega : 0 ≤ (u.q : Int)))
        have m12 : (u.p * (t.q : Int) * 100) * ((u.p * (t.q : Int) + t.p * (u.q : Int)) * 100) ≤
            (101 * (k : Int) * t.p * (u.q : Int)) * ((101 * (k : Int) + 100) * t.p * (u.q : Int)) := by omega
        have m3 := Int.mul_le_mul_of_nonneg_left m12 htp_nn
        grind
      have h49 : 49 * ((u.q : Int) * (t.q : Int)) ≤ 50 * ((u.q : Int) * (t.q : Int) - u.p * t.p) := by omega
      have hk2_nn : 0 ≤ (k : Int) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
      have hcoef : 50 * (101 * (k : Int) * (101 * (k : Int) + 100)) ≤
          49 * 10000 * (3 * ((k : Int) * (k : Int)) + 3 * (k : Int) + 1) := by
        grind
      have htp3_nn : 0 ≤ t.p * (t.p * t.p) := Int.mul_nonneg htp_nn (Int.mul_nonneg htp_nn htp_nn)
      have hgap_int : u.p * t.p * (u.p * (t.q : Int) + t.p * (u.q : Int)) * ((t.q : Int) * (t.q : Int)) ≤
          (3 * ((k : Int) * (k : Int)) + 3 * (k : Int) + 1) * (t.p * (t.p * t.p)) *
            ((u.q : Int) * ((u.q : Int) * (t.q : Int) - u.p * t.p)) := by
        have mA := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hprod_le (by omega : (0 : Int) ≤ 50)) (by omega : 0 ≤ (t.q : Int))
        have mB := Int.mul_le_mul_of_nonneg_right hcoef
          (Int.mul_nonneg htp3_nn (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ (u.q : Int)) (by omega : 0 ≤ (u.q : Int))) (by omega : 0 ≤ (t.q : Int))))
        have hc3_nn : 0 ≤ 10000 * (3 * ((k : Int) * (k : Int)) + 3 * (k : Int) + 1) := by omega
        have mC := Int.mul_le_mul_of_nonneg_left h49
          (Int.mul_nonneg (Int.mul_nonneg hc3_nn htp3_nn) (by omega : 0 ≤ (u.q : Int)))
        have mcomb : 50 * 10000 * (u.p * t.p * (u.p * (t.q : Int) + t.p * (u.q : Int)) * ((t.q : Int) * (t.q : Int))) ≤
            50 * 10000 * ((3 * ((k : Int) * (k : Int)) + 3 * (k : Int) + 1) * (t.p * (t.p * t.p)) *
              ((u.q : Int) * ((u.q : Int) * (t.q : Int) - u.p * t.p))) := by grind
        exact Int.le_of_mul_le_mul_left mcomb (by omega : (0 : Int) < 50 * 10000)
      -- Translate hgap_int to Q: u' - (u + t) ≤ (3k^2 + 3k + 1) * t^3
      have hgap_Q : u' - (u + t) ≤q Q.ofNat (3 * k * k + 3 * k + 1) * (t * (t * t)) := by
        have htoNat : ((Q.one - u * t).p.toNat : Int) = (Q.one - u * t).p := Int.toNat_of_nonneg (by omega)
        have hpos_d : 0 < (u.q : Int) * (t.q : Int) - u.p * t.p := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul] at h1mut_pos; omega
        have h1 : (u' - (u + t)).p * ((Q.ofNat (3 * k * k + 3 * k + 1) * (t * (t * t))).q : Int) =
            (u.p * t.p * (u.p * (t.q : Int) + t.p * (u.q : Int)) * ((t.q : Int) * (t.q : Int))) *
              ((u.q : Int) * (t.q : Int) * (t.q : Int)) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, u', Q.divPos, Q.invPos, Q.sub, Q.add, Q.neg, Q.mul, Q.one, Q.ofInt, Q.ofNat] at htoNat ⊢
          dsimp at htoNat ⊢; grind
        have h2 : (Q.ofNat (3 * k * k + 3 * k + 1) * (t * (t * t))).p * ((u' - (u + t)).q : Int) =
            ((3 * ((k : Int) * (k : Int)) + 3 * (k : Int) + 1) * (t.p * (t.p * t.p)) *
              ((u.q : Int) * ((u.q : Int) * (t.q : Int) - u.p * t.p))) *
              ((u.q : Int) * (t.q : Int) * (t.q : Int)) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, u', Q.divPos, Q.invPos, Q.sub, Q.add, Q.neg, Q.mul, Q.one, Q.ofInt, Q.ofNat] at htoNat ⊢
          dsimp at htoNat ⊢; grind
        show (u' - (u + t)).p * _ ≤ _
        rw [h1, h2]
        exact Int.mul_le_mul_of_nonneg_right hgap_int
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
      -- Combine u ≤ k*t + k^3*t^3 and u' - (u + t) ≤ (3k^2+3k+1)*t^3:
      have hcomb := Q.add_le_add (Q.add_le_add hu_hi (Q.le_refl t)) hgap_Q
      have hL : ((u + t) + (u' - (u + t))) ≈ u' := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
      have hR : ((Q.ofNat k * t + Q.ofNat (k * k * k) * (t * (t * t))) + t) +
          Q.ofNat (3 * k * k + 3 * k + 1) * (t * (t * t)) ≈
          Q.ofNat (k + 1) * t + Q.ofNat ((k + 1) * (k + 1) * (k + 1)) * (t * (t * t)) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.mul, Q.ofNat]; grind
      exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hcomb hR)
    · exact eq_trans (mul_eq_mul hpow (eq_refl (psi t))) (psi_mul u t h1mut_pos)

/-- **Exact M-th root approximation theorem:**
    For `0 < t_w ≤ 1/10` and `M ≥ 1`, letting `t = t_w / M`:
    `normSq (pow (psi t) M - psi t_w) ≤ 4 * (t_w^3)^2`. -/
theorem psi_pow_approx (tw : Q) (htw_nn : Q.zero ≤q tw) (htw_le : tw ≤q ⟨1, 10, by omega⟩)
    (M : Nat) (hM : 0 < M) :
    let t : Q := Q.divPos tw (Q.ofNat M) (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.ofNat]; omega)
    normSq (pow (psi t) M - psi tw) ≤q Q.ofInt 4 * ((tw * (tw * tw)) * (tw * (tw * tw))) := by
  intro t
  have hMt : Q.ofNat M * t ≈ tw := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, t, Q.divPos, Q.invPos, Q.ofNat, Q.eq, Q.mul]
    have : ((M : Int).toNat : Int) = (M : Int) := Int.toNat_of_nonneg (by omega)
    grind
  have ht_nn : Q.zero ≤q t := by
    simp only [t, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le, Q.mul]
    have := (Q.nonneg_iff tw).mp htw_nn
    omega
  have hkt : Q.ofNat M * t ≤q ⟨1, 10, by omega⟩ := Q.le_of_eq_of_le hMt htw_le
  obtain ⟨u, hu_lo, hu_hi, hpow⟩ := psi_pow_root_exists t ht_nn M hkt
  have hlo : tw ≤q u := Q.le_of_eq_of_le hMt.symm hu_lo
  have hhi : u ≤q tw + tw * (tw * tw) := by
    have hcube : Q.ofNat (M * M * M) * (t * (t * t)) ≈ tw * (tw * tw) := by
      have h1 : Q.ofNat (M * M * M) * (t * (t * t)) ≈ (Q.ofNat M * t) * ((Q.ofNat M * t) * (Q.ofNat M * t)) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.ofNat, Q.eq, Q.mul]; grind
      exact Q.eq_trans h1 (Q.mul_eq_mul hMt (Q.mul_eq_mul hMt hMt))
    exact Q.le_of_le_of_eq hu_hi (Q.add_eq_add hMt hcube)
  have hdiff_nn : Q.zero ≤q u - tw := by
    have := Q.sub_le_sub hlo (Q.le_refl tw)
    exact Q.le_of_eq_of_le (Q.sub_self tw).symm this
  have hdiff_le : u - tw ≤q tw * (tw * tw) := by
    have := Q.sub_le_sub hhi (Q.le_refl tw)
    have h1 : (tw + tw * (tw * tw)) - tw ≈ tw * (tw * tw) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
    exact Q.le_of_le_of_eq this h1
  have hsq : (u - tw) * (u - tw) ≤q (tw * (tw * tw)) * (tw * (tw * tw)) := by
    have htw3_nn : Q.zero ≤q tw * (tw * tw) :=
      Q.le_trans hdiff_nn hdiff_le
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiff_nn hdiff_le)
      (Q.mul_le_mul_of_nonneg_right htw3_nn hdiff_le)
  have hnorm_eq : normSq (pow (psi t) M - psi tw) ≈ normSq (psi u - psi tw) :=
    normSq_eq ⟨Q.sub_eq_sub hpow.1 (Q.eq_refl _), Q.sub_eq_sub hpow.2 (Q.eq_refl _)⟩
  exact Q.le_of_eq_of_le hnorm_eq
    (Q.le_trans (psi_diff_normSq tw u)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.ofInt, Q.le]; omega) hsq))

/-- Exact geometric sum telescoping in `QC`:
    `(z - 1) * ∑_{s=1}^T z^s ≈c z^(T+1) - z`. -/
def sumPow (z : QC) : Nat → QC
  | 0 => zero
  | T + 1 => sumPow z T + pow z (T + 1)

theorem geom_sum_telescope (z : QC) :
    ∀ T : Nat, (z - one) * sumPow z T ≈c pow z (T + 1) - z
  | 0 => by
    constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, sumPow, pow, one, zero, sub, add, neg, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)
  | T + 1 => by
    have ih := geom_sum_telescope z T
    have hdist : (z - one) * (sumPow z T + pow z (T + 1)) ≈c
        (z - one) * sumPow z T + (z - one) * pow z (T + 1) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
    have hstep : (z - one) * pow z (T + 1) ≈c pow z (T + 2) - pow z (T + 1) := by
      have h1 : (z - one) * pow z (T + 1) ≈c z * pow z (T + 1) - pow z (T + 1) := by
        constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, sub, add, neg, one, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)
      have h2 : z * pow z (T + 1) ≈c pow z (T + 2) := mul_comm z (pow z (T + 1))
      exact eq_trans h1 ⟨Q.sub_eq_sub h2.1 (Q.eq_refl _), Q.sub_eq_sub h2.2 (Q.eq_refl _)⟩
    have hsum : (pow z (T + 1) - z) + (pow z (T + 2) - pow z (T + 1)) ≈c pow z (T + 2) - z := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg]; grind)
    simp only [sumPow]
    have hmid : (z - one) * sumPow z T + (z - one) * pow z (T + 1) ≈c
        (pow z (T + 1) - z) + (pow z (T + 2) - pow z (T + 1)) :=
      ⟨Q.add_eq_add ih.1 hstep.1, Q.add_eq_add ih.2 hstep.2⟩
    exact eq_trans hdist (eq_trans hmid hsum)

/-- Exact closed-form real part of geometric sum for `z = psi(u)` with `u > 0`:
    `Re(∑_{s=1}^T psi(u)^s) ≈ (-1/2) * Re(psi(u)^(T+1) - psi(u)) + (1/(2u)) * Im(psi(u)^(T+1) - psi(u))`! -/
theorem geom_sum_psi_re (u : Q) (hu : 0 < u.p) (T : Nat) :
    let D := pow (psi u) (T + 1) - psi u
    (Q.ofInt 2 * u) * (sumPow (psi u) T).re ≈ D.im - u * D.re := by
  intro D
  have ht := geom_sum_telescope (psi u) T
  have huq := Q.q_pos_int u
  have hden_pos : 0 < (u.q : Int) * (u.q : Int) + u.p * u.p := by
    have := Int.mul_pos huq huq; have := Int.mul_pos hu hu; omega
  have htoNat : ((((u.q : Int) * (u.q : Int) + u.p * u.p).toNat : Nat) : Int) =
      (u.q : Int) * (u.q : Int) + u.p * u.p := Int.toNat_of_nonneg (by omega)
  have hre := ht.1
  have him := ht.2
  have hcomb : D.im - u * D.re ≈ ((psi u - one) * sumPow (psi u) T).im -
      u * ((psi u - one) * sumPow (psi u) T).re :=
    Q.sub_eq_sub him.symm (Q.mul_eq_mul (Q.eq_refl u) hre.symm)
  have hid : ((psi u - one) * sumPow (psi u) T).im - u * ((psi u - one) * sumPow (psi u) T).re ≈
      (Q.ofInt 2 * u) * (sumPow (psi u) T).re := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, psi, one, sub, add, neg, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind
  exact Q.eq_trans hid.symm hcomb.symm

/-- Exact alternating geometric sum bound: if `|z|^2 = 1` and `z.re ≥ 0`, then
    `|Re(∑_{s=1}^T (-1)^s z^s)| ≤ 2` (INDEPENDENT OF `T` AND `n`!). -/
def sumAltPow (z : QC) : Nat → QC
  | 0 => zero
  | T + 1 =>
    let term := pow z (T + 1)
    if (T + 1) % 2 = 0 then sumAltPow z T + term else sumAltPow z T - term

theorem alt_sum_normSq_le_four (z : QC) (hu : normSq z ≈ Q.one) (hre : Q.zero ≤q z.re) (T : Nat) :
    normSq (sumAltPow z T) ≤q Q.ofInt 2 := by
  have htel : ∀ k : Nat, (neg z - one) * sumAltPow z k ≈c
      (if (k + 1) % 2 = 0 then pow z (k + 1) else neg (pow z (k + 1))) + z := by
    intro k
    induction k with
    | zero =>
      simp only [sumAltPow, show (0 + 1) % 2 = 0 ↔ False by decide, ↓reduceIte]
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, pow, one, zero, sub, add, neg, mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)
    | succ k ih =>
      simp only [sumAltPow]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hk0 | hk1
      · have hk2 : (k + 1 + 1) % 2 = 1 := by omega
        simp only [hk0, hk2, ↓reduceIte, show 1 = 0 ↔ False by decide] at ih ⊢
        have h1 : (neg z - one) * (sumAltPow z k + pow z (k + 1)) ≈c
            (neg z - one) * sumAltPow z k + (neg z - one) * pow z (k + 1) := by
          constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
        have h2 : (neg z - one) * pow z (k + 1) ≈c neg (pow z (k + 2)) - pow z (k + 1) := by
          have hz : z * pow z (k + 1) ≈c pow z (k + 2) := mul_comm z (pow z (k + 1))
          have ha : (neg z - one) * pow z (k + 1) ≈c neg (z * pow z (k + 1)) - pow z (k + 1) := by
            constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, add, sub, neg, one, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)
          exact eq_trans ha ⟨Q.sub_eq_sub (Q.neg_eq_neg hz.1) (Q.eq_refl _),
                             Q.sub_eq_sub (Q.neg_eq_neg hz.2) (Q.eq_refl _)⟩
        have h3 : (pow z (k + 1) + z) + (neg (pow z (k + 2)) - pow z (k + 1)) ≈c
            neg (pow z (k + 2)) + z := by
          constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg]; grind)
        have hmid : (neg z - one) * sumAltPow z k + (neg z - one) * pow z (k + 1) ≈c
            (pow z (k + 1) + z) + (neg (pow z (k + 2)) - pow z (k + 1)) :=
          ⟨Q.add_eq_add ih.1 h2.1, Q.add_eq_add ih.2 h2.2⟩
        exact eq_trans h1 (eq_trans hmid h3)
      · have hk2 : (k + 1 + 1) % 2 = 0 := by omega
        simp only [hk1, hk2, ↓reduceIte, show 1 = 0 ↔ False by decide] at ih ⊢
        have h1 : (neg z - one) * (sumAltPow z k - pow z (k + 1)) ≈c
            (neg z - one) * sumAltPow z k - (neg z - one) * pow z (k + 1) := by
          constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
        have h2 : (neg z - one) * pow z (k + 1) ≈c neg (pow z (k + 2)) - pow z (k + 1) := by
          have hz : z * pow z (k + 1) ≈c pow z (k + 2) := mul_comm z (pow z (k + 1))
          have ha : (neg z - one) * pow z (k + 1) ≈c neg (z * pow z (k + 1)) - pow z (k + 1) := by
            constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, mul, add, sub, neg, one, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind)
          exact eq_trans ha ⟨Q.sub_eq_sub (Q.neg_eq_neg hz.1) (Q.eq_refl _),
                             Q.sub_eq_sub (Q.neg_eq_neg hz.2) (Q.eq_refl _)⟩
        have h3 : (neg (pow z (k + 1)) + z) - (neg (pow z (k + 2)) - pow z (k + 1)) ≈c
            pow z (k + 2) + z := by
          constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg]; grind)
        have hmid : (neg z - one) * sumAltPow z k - (neg z - one) * pow z (k + 1) ≈c
            (neg (pow z (k + 1)) + z) - (neg (pow z (k + 2)) - pow z (k + 1)) :=
          ⟨Q.sub_eq_sub ih.1 h2.1, Q.sub_eq_sub ih.2 h2.2⟩
        exact eq_trans h1 (eq_trans hmid h3)
  let rhs := (if (T + 1) % 2 = 0 then pow z (T + 1) else neg (pow z (T + 1))) + z
  have hrhs_le : normSq rhs ≤q Q.ofInt 4 := by
    let A := if (T + 1) % 2 = 0 then pow z (T + 1) else neg (pow z (T + 1))
    have hA : normSq A ≈ Q.one := by
      dsimp [A]; split
      · exact normSq_pow z hu (T + 1)
      · have hn : normSq (neg (pow z (T + 1))) ≈ normSq (pow z (T + 1)) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, neg, Q.eq, Q.add, Q.mul, Q.neg]; grind
        exact Q.eq_trans hn (normSq_pow z hu (T + 1))
    have h2ab : normSq (A + z) ≤q Q.ofInt 2 * normSq A + Q.ofInt 2 * normSq z := by
      have hdiff : (Q.ofInt 2 * normSq A + Q.ofInt 2 * normSq z) - normSq (A + z) ≈ normSq (A - z) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, add, sub, neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]; grind
      have hnn := Q.le_of_le_of_eq (normSq_nonneg (A - z)) hdiff.symm
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hnn ⊢; grind
    have h4 : Q.ofInt 2 * normSq A + Q.ofInt 2 * normSq z ≈ Q.ofInt 4 := by
      have := Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hA) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hu)
      exact Q.eq_trans this (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.mul, Q.one, Q.ofInt]; grind)
    exact Q.le_of_le_of_eq h2ab h4
  have hnz_ge : Q.ofInt 2 ≤q normSq (neg z - one) := by
    have hid : normSq (neg z - one) ≈ normSq z + Q.one + Q.ofInt 2 * z.re := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, normSq, sub, add, neg, one, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.one, Q.zero, Q.ofInt]; grind
    have h1 : Q.ofInt 2 ≈ Q.one + Q.one + Q.zero := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.eq, Q.add, Q.one, Q.zero, Q.ofInt]; grind
    have h2 : Q.one + Q.one + Q.zero ≤q normSq z + Q.one + Q.ofInt 2 * z.re :=
      Q.add_le_add (Q.add_le_add (Q.le_of_eq hu.symm) (Q.le_refl Q.one))
        (Q.le_of_eq_of_le (Q.mul_zero (Q.ofInt 2)).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.ofInt, Q.le]; omega) hre))
    exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 hid.symm)
  have hprod : Q.ofInt 2 * normSq (sumAltPow z T) ≤q Q.ofInt 4 := by
    have h1 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg (sumAltPow z T)) hnz_ge
    have h2 := normSq_mul (neg z - one) (sumAltPow z T)
    have h3 := normSq_eq (htel T)
    exact Q.le_trans h1 (Q.le_of_eq_of_le (Q.eq_trans h2.symm h3) hrhs_le)
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.mul, Q.ofInt] at hprod ⊢; omega

theorem alt_sum_abs_re_le_two (z : QC) (hu : normSq z ≈ Q.one) (hre : Q.zero ≤q z.re) (T : Nat) :
    Q.abs (sumAltPow z T).re ≤q Q.ofInt 2 := by
  apply Q.sq_le_sq_abs (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.zero, Q.ofInt, Q.le]; omega)
  exact Q.le_trans (re_sq_le_normSq _)
    (Q.le_trans (alt_sum_normSq_le_four z hu hre T) (by simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.ofInt, Q.mul, Q.le]; omega))

end QC

/-! ## Section 3: Exact Discrete 2nd-Difference Step-Envelope Interpolation (Zero Calculus!) -/

section DiscreteC2
open Q

/-- Discrete maximum principle: if `G(0) ≤ 0`, `G(B) ≤ 0`, and `G(j+2) - 2 G(j+1) + G(j) ≥ 0`
    for all `j + 2 ≤ B`, then `G(j) ≤ 0` for all `j ≤ B`! -/
private theorem discrete_convex_nonpos (G : Nat → Q) (B : Nat)
    (h0 : G 0 ≤q Q.zero) (hB : G B ≤q Q.zero)
    (hconv : ∀ j, j + 2 ≤ B → Q.zero ≤q (G (j + 2) - G (j + 1)) - (G (j + 1) - G j)) :
    ∀ j, j ≤ B → G j ≤q Q.zero := by
  have hmono : ∀ j1 j2, j1 ≤ j2 → j2 + 1 ≤ B → G (j1 + 1) - G j1 ≤q G (j2 + 1) - G j2 := by
    intro j1 j2 hle hlt
    induction j2 with
    | zero =>
      have : j1 = 0 := by omega
      subst this; exact Q.le_refl _
    | succ j2 ih =>
      by_cases heq : j1 = j2 + 1
      · subst heq; exact Q.le_refl _
      · have ih' := ih (by omega) (by omega)
        have hstep := hconv j2 (by omega)
        have hstep' : G (j2 + 1) - G j2 ≤q G (j2 + 2) - G (j2 + 1) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hstep ⊢; grind
        exact Q.le_trans ih' hstep'
  intro j hj
  apply Classical.byContradiction; intro hnot
  have hpos : Q.zero <q G j := by simp only [Q.le, Q.lt] at hnot ⊢; omega
  have hj0 : 0 < j := by
    apply Classical.byContradiction; intro hc; have : j = 0 := by omega
    subst this; simp only [Q.le, Q.lt] at h0 hpos; omega
  have hjB : j < B := by
    apply Classical.byContradiction; intro hc; have : j = B := by omega
    subst this; simp only [Q.le, Q.lt] at hB hpos; omega
  have hex : ∃ i, i < j ∧ Q.zero <q G (i + 1) - G i := by
    apply Classical.byContradiction; intro hall
    have hall' : ∀ i, i < j → G (i + 1) ≤q G i := by
      intro i hi
      apply Classical.byContradiction; intro hgt
      apply hall
      refine ⟨i, hi, ?_⟩
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.lt, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hgt ⊢; grind
    have hdec : ∀ k, k ≤ j → G k ≤q G 0 := by
      intro k hk
      induction k with
      | zero => exact Q.le_refl _
      | succ k ih => exact Q.le_trans (hall' k (by omega)) (ih (by omega))
    have hle0 := Q.le_trans (hdec j (Nat.le_refl j)) h0
    simp only [Q.le, Q.lt] at hle0 hpos; omega
  obtain ⟨i0, hi0, hDpos⟩ := hex
  have hinc : ∀ m, j + m ≤ B → G j ≤q G (j + m) := by
    intro m hm
    induction m with
    | zero => exact Q.le_refl _
    | succ m ih =>
      have hDnn : Q.zero ≤q G (i0 + 1) - G i0 := by
        simp only [Q.le, Q.lt] at hDpos ⊢; omega
      have hDm := Q.le_trans hDnn (hmono i0 (j + m) (by omega) (by omega))
      have hstep : G (j + m) ≤q G (j + m + 1) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hDm ⊢; grind
      have h1 : j + (m + 1) = j + m + 1 := by omega
      rw [h1]
      exact Q.le_trans (ih (by omega)) hstep
  have hGjB := hinc (B - j) (by omega)
  have hJB : j + (B - j) = B := by omega
  rw [hJB] at hGjB
  have hG0B := Q.le_trans hGjB hB
  simp only [Q.le, Q.lt] at hG0B hpos; omega

/-- **Exact Discrete C² Step-Envelope Bound (ZERO calculus!):**
    If `F : Nat → Q` satisfies `|F(t+1) - 2 F(t) + F(t-1)| ≤ M2` on `(a, a + B)` (`M2 ≥ 0`),
    then for EVERY integer `k ∈ [a, a + B]`:
      `F k ≤ max(F a, F (a + B)) + (B² / 8) * M2`. -/
theorem discrete_c2_interp (F : Nat → Q) (a B : Nat) (M2 : Q) (hM2 : Q.zero ≤q M2)
    (_hB : 0 < B)
    (hc2 : ∀ j, j + 2 ≤ B →
      Q.abs ((F (a + j + 2) - F (a + j + 1)) - (F (a + j + 1) - F (a + j))) ≤q M2) :
    ∀ k, a ≤ k → k ≤ a + B →
      (F k ≤q F a + Q.divPos (Q.ofNat (B * B)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega) * M2) ∨
      (F k ≤q F (a + B) + Q.divPos (Q.ofNat (B * B)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega) * M2) := by
  intro k hak hkB
  rcases Q.le_total (F a) (F (a + B)) with hmax | hmax
  · right
    let halfM2 : Q := Q.divPos M2 (Q.ofInt 2) (by simp only [Q.ofInt]; omega)
    let G : Nat → Q := fun j => F (a + j) - F (a + B) - halfM2 * Q.ofNat (j * (B - j))
    have hG0 : G 0 ≤q Q.zero := by
      have h1 : G 0 ≈ F a - F (a + B) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, G, halfM2, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt, Q.divPos, Q.invPos]; grind
      have h2 : F a - F (a + B) ≤q Q.zero := by
        have := Q.sub_le_sub hmax (Q.le_refl (F (a + B)))
        exact Q.le_of_le_of_eq this (Q.sub_self _)
      exact Q.le_of_eq_of_le h1 h2
    have hGB : G B ≤q Q.zero := by
      have h1 : G B ≈ Q.zero := by
        have hsub : B - B = 0 := Nat.sub_self B
        simp only [G]; rw [hsub]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, halfM2, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt, Q.zero, Q.divPos, Q.invPos]; grind
      exact Q.le_of_eq h1
    have hGconv : ∀ j, j + 2 ≤ B → Q.zero ≤q (G (j + 2) - G (j + 1)) - (G (j + 1) - G j) := by
      intro j hj
      have hc := (Q.abs_le_iff.mp (hc2 j hj)).1
      have hidd : (G (j + 2) - G (j + 1)) - (G (j + 1) - G j) ≈
          ((F (a + j + 2) - F (a + j + 1)) - (F (a + j + 1) - F (a + j))) + M2 := by
        have h1 : a + (j + 2) = a + j + 2 := by omega
        have h2 : a + (j + 1) = a + j + 1 := by omega
        simp only [G]; rw [h1, h2]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.neg_def, halfM2, Q.divPos, Q.invPos, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt]
        have hb2 : ((B - (j + 2) : Nat) : Int) = (B : Int) - (j : Int) - 2 := by omega
        have hb1 : ((B - (j + 1) : Nat) : Int) = (B : Int) - (j : Int) - 1 := by omega
        have hb0 : ((B - j : Nat) : Int) = (B : Int) - (j : Int) := by omega
        have hp' : (((j + 2) * (B - (j + 2)) : Nat) : Int) - 2 * (((j + 1) * (B - (j + 1)) : Nat) : Int) +
            ((j * (B - j) : Nat) : Int) = -2 := by push_cast; rw [hb2, hb1, hb0]; grind
        grind
      have hge0 : Q.zero ≤q ((F (a + j + 2) - F (a + j + 1)) - (F (a + j + 1) - F (a + j))) + M2 := by
        have := Q.add_le_add hc (Q.le_refl M2)
        have h0 : (-M2) + M2 ≈ Q.zero := Q.eq_trans (Q.add_comm _ _) (Q.add_neg_self M2)
        exact Q.le_of_eq_of_le h0.symm this
      exact Q.le_of_le_of_eq hge0 hidd.symm
    have hGj := discrete_convex_nonpos G B hG0 hGB hGconv (k - a) (by omega)
    have hka : a + (k - a) = k := by omega
    have hquad : Q.ofNat ((k - a) * (B - (k - a))) ≤q Q.divPos (Q.ofNat (B * B)) (Q.ofInt 4) (by simp only [Q.ofInt]; omega) := by
      simp only [Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.le, Q.mul]
      have h1 : (4 : Int) * (((k - a) * (B - (k - a)) : Nat) : Int) ≤ ((B * B : Nat) : Int) := by
        have h2 : 0 ≤ (2 * ((k - a : Nat) : Int) - (B : Int)) * (2 * ((k - a : Nat) : Int) - (B : Int)) := by
          by_cases hs : 0 ≤ 2 * ((k - a : Nat) : Int) - (B : Int)
          · exact Int.mul_nonneg hs hs
          · have hn : 0 ≤ -(2 * ((k - a : Nat) : Int) - (B : Int)) := by omega
            have heq := Int.neg_mul_neg (2 * ((k - a : Nat) : Int) - (B : Int)) (2 * ((k - a : Nat) : Int) - (B : Int))
            rw [← heq]; exact Int.mul_nonneg hn hn
        have hsub : ((B - (k - a) : Nat) : Int) = (B : Int) - ((k - a : Nat) : Int) := by omega
        push_cast; rw [hsub]; grind
      grind
    have hhalf_nn : Q.zero ≤q halfM2 := by
      simp only [halfM2, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.le, Q.mul]
      have := (Q.nonneg_iff M2).mp hM2; omega
    have hprod := Q.mul_le_mul_of_nonneg_left hhalf_nn hquad
    have hB8 : halfM2 * Q.divPos (Q.ofNat (B * B)) (Q.ofInt 4) (by simp only [Q.ofInt]; omega) ≈
        Q.divPos (Q.ofNat (B * B)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega) * M2 := by
      simp only [Q.mul_def, halfM2, Q.divPos, Q.invPos, Q.eq, Q.mul, Q.ofNat, Q.ofInt]; grind
    have hterm := Q.le_of_le_of_eq hprod hB8
    simp only [G] at hGj; rw [hka] at hGj
    have hFk : F k - F (a + B) ≤q halfM2 * Q.ofNat ((k - a) * (B - (k - a))) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hGj ⊢; grind
    have hFk2 := Q.le_trans hFk hterm
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.le, Q.sub, Q.add, Q.neg] at hFk2 ⊢; grind
  · left
    let halfM2 : Q := Q.divPos M2 (Q.ofInt 2) (by simp only [Q.ofInt]; omega)
    let G : Nat → Q := fun j => F (a + j) - F a - halfM2 * Q.ofNat (j * (B - j))
    have hG0 : G 0 ≤q Q.zero := by
      have h1 : G 0 ≈ Q.zero := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, G, halfM2, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt, Q.zero, Q.divPos, Q.invPos]; grind
      exact Q.le_of_eq h1
    have hGB : G B ≤q Q.zero := by
      have h1 : G B ≈ F (a + B) - F a := by
        have hsub : B - B = 0 := Nat.sub_self B
        simp only [G]; rw [hsub]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, halfM2, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt, Q.divPos, Q.invPos]; grind
      have h2 : F (a + B) - F a ≤q Q.zero := by
        have := Q.sub_le_sub hmax (Q.le_refl (F a))
        exact Q.le_of_le_of_eq this (Q.sub_self _)
      exact Q.le_of_eq_of_le h1 h2
    have hGconv : ∀ j, j + 2 ≤ B → Q.zero ≤q (G (j + 2) - G (j + 1)) - (G (j + 1) - G j) := by
      intro j hj
      have hc := (Q.abs_le_iff.mp (hc2 j hj)).1
      have hidd : (G (j + 2) - G (j + 1)) - (G (j + 1) - G j) ≈
          ((F (a + j + 2) - F (a + j + 1)) - (F (a + j + 1) - F (a + j))) + M2 := by
        have h1 : a + (j + 2) = a + j + 2 := by omega
        have h2 : a + (j + 1) = a + j + 1 := by omega
        simp only [G]; rw [h1, h2]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, halfM2, Q.divPos, Q.invPos, Q.eq, Q.sub, Q.add, Q.neg, Q.mul, Q.ofNat, Q.ofInt]
        have hb2 : ((B - (j + 2) : Nat) : Int) = (B : Int) - (j : Int) - 2 := by omega
        have hb1 : ((B - (j + 1) : Nat) : Int) = (B : Int) - (j : Int) - 1 := by omega
        have hb0 : ((B - j : Nat) : Int) = (B : Int) - (j : Int) := by omega
        have hp' : (((j + 2) * (B - (j + 2)) : Nat) : Int) - 2 * (((j + 1) * (B - (j + 1)) : Nat) : Int) +
            ((j * (B - j) : Nat) : Int) = -2 := by push_cast; rw [hb2, hb1, hb0]; grind
        grind
      have hge0 : Q.zero ≤q ((F (a + j + 2) - F (a + j + 1)) - (F (a + j + 1) - F (a + j))) + M2 := by
        have := Q.add_le_add hc (Q.le_refl M2)
        have h0 : (-M2) + M2 ≈ Q.zero := Q.eq_trans (Q.add_comm _ _) (Q.add_neg_self M2)
        exact Q.le_of_eq_of_le h0.symm this
      exact Q.le_of_le_of_eq hge0 hidd.symm
    have hGj := discrete_convex_nonpos G B hG0 hGB hGconv (k - a) (by omega)
    have hka : a + (k - a) = k := by omega
    have hquad : Q.ofNat ((k - a) * (B - (k - a))) ≤q Q.divPos (Q.ofNat (B * B)) (Q.ofInt 4) (by simp only [Q.ofInt]; omega) := by
      simp only [Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.le, Q.mul]
      have h1 : (4 : Int) * (((k - a) * (B - (k - a)) : Nat) : Int) ≤ ((B * B : Nat) : Int) := by
        have h2 : 0 ≤ (2 * ((k - a : Nat) : Int) - (B : Int)) * (2 * ((k - a : Nat) : Int) - (B : Int)) := by
          by_cases hs : 0 ≤ 2 * ((k - a : Nat) : Int) - (B : Int)
          · exact Int.mul_nonneg hs hs
          · have hn : 0 ≤ -(2 * ((k - a : Nat) : Int) - (B : Int)) := by omega
            have heq := Int.neg_mul_neg (2 * ((k - a : Nat) : Int) - (B : Int)) (2 * ((k - a : Nat) : Int) - (B : Int))
            rw [← heq]; exact Int.mul_nonneg hn hn
        have hsub : ((B - (k - a) : Nat) : Int) = (B : Int) - ((k - a : Nat) : Int) := by omega
        push_cast; rw [hsub]; grind
      grind
    have hhalf_nn : Q.zero ≤q halfM2 := by
      simp only [halfM2, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.le, Q.mul]
      have := (Q.nonneg_iff M2).mp hM2; omega
    have hprod := Q.mul_le_mul_of_nonneg_left hhalf_nn hquad
    have hB8 : halfM2 * Q.divPos (Q.ofNat (B * B)) (Q.ofInt 4) (by simp only [Q.ofInt]; omega) ≈
        Q.divPos (Q.ofNat (B * B)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega) * M2 := by
      simp only [Q.mul_def, halfM2, Q.divPos, Q.invPos, Q.eq, Q.mul, Q.ofNat, Q.ofInt]; grind
    have hterm := Q.le_of_le_of_eq hprod hB8
    simp only [G] at hGj; rw [hka] at hGj
    have hFk : F k - F a ≤q halfM2 * Q.ofNat ((k - a) * (B - (k - a))) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hGj ⊢; grind
    have hFk2 := Q.le_trans hFk hterm
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.le, Q.sub, Q.add, Q.neg] at hFk2 ⊢; grind

end DiscreteC2

/-! ## Section 4: Unit-Circle Arithmetic, Indicator-to-Kernel Bound, Fourier Factorization & 5:3 Odd-Pair Cancellation -/

section FourierEngine
open Q QC E34OE E34MomentChirality

/-! ### 4.1 Additional `Q` and `QC` algebra helpers -/

theorem Q.sumRange_neg (f : Nat → Q) (n : Nat) :
    Q.sumRange (fun i => -f i) n ≈ -Q.sumRange f n := by
  induction n with
  | zero => simp only [Q.sumRange, Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; grind
  | succ n ih =>
    simp only [Q.sumRange]
    have h1 := Q.add_eq_add ih (Q.eq_refl (-f n))
    have h2 : (-Q.sumRange f n) + (-f n) ≈ -(Q.sumRange f n + f n) := by
      simp only [Q.add_def, Q.neg_def, Q.eq, Q.add, Q.neg]; grind
    exact Q.eq_trans h1 h2

theorem Q.sumRange_sub (f g : Nat → Q) (n : Nat) :
    Q.sumRange (fun i => f i - g i) n ≈ Q.sumRange f n - Q.sumRange g n := by
  have h1 : Q.sumRange (fun i => f i + (-g i)) n ≈ Q.sumRange f n + Q.sumRange (fun i => -g i) n :=
    Q.sumRange_add f (fun i => -g i) n
  exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_neg g n))

theorem Q.sumRange_rev (f : Nat → Q) (n : Nat) :
    Q.sumRange (fun i => f (n - 1 - i)) n ≈ Q.sumRange f n := by
  have hgen : ∀ (k : Nat) (g : Nat → Q), Q.sumRange (fun i => g (k - 1 - i)) k ≈ Q.sumRange g k := by
    intro k
    induction k with
    | zero => intro g; exact Q.eq_refl _
    | succ k ih =>
      intro g
      simp only [Q.sumRange]
      have hz : k + 1 - 1 - k = 0 := by omega
      rw [hz]
      have hshift : Q.sumRange (fun i => g (k + 1 - 1 - i)) k ≈ Q.sumRange (fun i => g (1 + (k - 1 - i))) k := by
        apply Q.sumRange_eq; intro i hi
        have : k + 1 - 1 - i = 1 + (k - 1 - i) := by omega
        rw [this]; exact Q.eq_refl _
      have h1 := Q.eq_trans hshift (ih (fun j => g (1 + j)))
      have hsplit := Q.sumRange_split g 1 k
      have ec : 1 + k = k + 1 := by omega
      rw [ec] at hsplit
      have h1s : Q.sumRange g 1 ≈ g 0 := Q.zero_add (g 0)
      have h2 := Q.eq_trans (Q.add_eq_add h1 (Q.eq_refl (g 0))) (Q.add_comm _ _)
      have h3 := Q.eq_trans (Q.add_eq_add h1s.symm (Q.eq_refl _)) hsplit.symm
      exact Q.eq_trans h2 h3
  exact hgen n f

theorem Q.sumRange_ofNat (f : Nat → Nat) (n : Nat) :
    Q.sumRange (fun i => Q.ofNat (f i)) n ≈ Q.ofNat (sumTo f n) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ n ih =>
    simp only [Q.sumRange, sumTo]
    have h1 := Q.add_eq_add ih (Q.eq_refl (Q.ofNat (f n)))
    have h2 : Q.ofNat (sumTo f n) + Q.ofNat (f n) ≈ Q.ofNat (sumTo f n + f n) := by
      simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; omega
    exact Q.eq_trans h1 h2

theorem Q.sumRange_abs_le (f : Nat → Q) (n : Nat) :
    Q.abs (Q.sumRange f n) ≤q Q.sumRange (fun i => Q.abs (f i)) n := by
  induction n with
  | zero => simp only [Q.sumRange, Q.abs, Q.zero, Q.ofInt, Q.le]; decide
  | succ n ih =>
    simp only [Q.sumRange]
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ih (Q.le_refl _))

theorem Q.sumRange_eq_sumList_map (f : Nat → Q) (n : Nat) :
    Q.sumRange f n ≈ Q.sumList ((List.range n).map f) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ n ih =>
    have happ : ∀ l1 l2 : List Q, Q.sumList (l1 ++ l2) ≈ Q.sumList l1 + Q.sumList l2 := by
      intro l1 l2
      induction l1 with
      | nil => exact (Q.zero_add _).symm
      | cons x xs ih1 =>
        simp only [List.cons_append, Q.sumList]
        exact Q.eq_trans (Q.add_eq_add (Q.eq_refl x) ih1) (Q.add_assoc _ _ _).symm
    rw [List.range_succ, List.map_append, List.map_singleton]
    simp only [Q.sumRange]
    have h1 := happ ((List.range n).map f) [f n]
    have h2 : Q.sumList [f n] ≈ f n := Q.add_zero (f n)
    exact Q.eq_trans (Q.add_eq_add ih h2.symm) h1.symm

theorem Q.sumList_append (l1 l2 : List Q) : Q.sumList (l1 ++ l2) ≈ Q.sumList l1 + Q.sumList l2 := by
  induction l1 with
  | nil => exact (Q.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, Q.sumList]
    exact Q.eq_trans (Q.add_eq_add (Q.eq_refl x) ih) (Q.add_assoc _ _ _).symm

theorem Q.sumList_map_add (f g : Nat → Q) (l : List Nat) :
    Q.sumList (l.map fun x => f x + g x) ≈ Q.sumList (l.map f) + Q.sumList (l.map g) := by
  induction l with
  | nil => exact (Q.add_zero Q.zero).symm
  | cons x xs ih =>
    simp only [List.map_cons, Q.sumList]
    have h1 := Q.add_eq_add (Q.eq_refl (f x + g x)) ih
    have h2 : (f x + g x) + (Q.sumList (xs.map f) + Q.sumList (xs.map g)) ≈
        (f x + Q.sumList (xs.map f)) + (g x + Q.sumList (xs.map g)) := by
      simp only [Q.add_def, Q.eq, Q.add]; grind
    exact Q.eq_trans h1 h2

/-- Exact Euclidean triangle inequality in `Q[i]` (ZERO `Real`, ZERO `sqrt`!):
    If `|A|² ≤ a²` and `|B|² ≤ b²` (`a, b ≥ 0`), then `|A + B|² ≤ (a + b)²`. -/
theorem qc_triangle (A B : QC) (a b : Q) (ha : Q.zero ≤q a) (hb : Q.zero ≤q b)
    (hA : normSq A ≤q a * a) (hB : normSq B ≤q b * b) :
    normSq (A + B) ≤q (a + b) * (a + b) := by
  have hcs : (A.re * B.re + A.im * B.im) * (A.re * B.re + A.im * B.im) ≤q normSq A * normSq B := by
    have hdiff : normSq A * normSq B - (A.re * B.re + A.im * B.im) * (A.re * B.re + A.im * B.im) ≈
        (A.re * B.im - A.im * B.re) * (A.re * B.im - A.im * B.re) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, normSq, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hnn := Q.le_of_le_of_eq (Q.sq_nonneg (A.re * B.im - A.im * B.re)) hdiff.symm
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hnn ⊢; grind
  have hab_nn : Q.zero ≤q a * b :=
    Q.le_of_eq_of_le (Q.zero_mul b).symm (Q.mul_le_mul_of_nonneg_right hb ha)
  have hprod : normSq A * normSq B ≤q (a * b) * (a * b) := by
    have h1 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg B) hA
    have h2 := Q.mul_le_mul_of_nonneg_left (Q.sq_nonneg a) hB
    have h3 : (a * a) * (b * b) ≈ (a * b) * (a * b) := by
      simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
  have hdot : A.re * B.re + A.im * B.im ≤q a * b :=
    Q.le_trans (Q.le_abs_self _) (Q.sq_le_sq_abs hab_nn (Q.le_trans hcs hprod))
  have hexp1 : normSq (A + B) ≈ normSq A + normSq B + Q.ofInt 2 * (A.re * B.re + A.im * B.im) := by
    simp only [Q.add_def, Q.mul_def, QC.add_def, normSq, QC.add, Q.eq, Q.add, Q.mul, Q.ofInt]; grind
  have hexp2 : (a + b) * (a + b) ≈ a * a + b * b + Q.ofInt 2 * (a * b) := by
    simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul, Q.ofInt]; grind
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have h2dot := Q.mul_le_mul_of_nonneg_left h2_nn hdot
  exact Q.le_of_eq_of_le hexp1 (Q.le_of_le_of_eq (Q.add_le_add (Q.add_le_add hA hB) h2dot) hexp2.symm)

theorem qc_abs_re_le (A : QC) (a : Q) (ha : Q.zero ≤q a) (hA : normSq A ≤q a * a) :
    Q.abs A.re ≤q a :=
  Q.sq_le_sq_abs ha (Q.le_trans (re_sq_le_normSq A) hA)

theorem qc_abs_im_le (A : QC) (a : Q) (ha : Q.zero ≤q a) (hA : normSq A ≤q a * a) :
    Q.abs A.im ≤q a :=
  Q.sq_le_sq_abs ha (Q.le_trans (im_sq_le_normSq A) hA)

/-- Exact `zpow` algebraic laws on the unit circle (`|z|^2 = 1`). -/
theorem normSq_zpow (z : QC) (hu : normSq z ≈ Q.one) : ∀ k : Int, normSq (zpow z k) ≈ Q.one
  | Int.ofNat n => normSq_pow z hu n
  | Int.negSucc n => Q.eq_trans (normSq_conj _) (normSq_pow z hu (n + 1))

theorem zpow_neg (z : QC) : ∀ k : Int, zpow z (-k) ≈c conj (zpow z k)
  | Int.ofNat 0 => by
    show pow z 0 ≈c conj (pow z 0)
    constructor <;> (simp only [pow, QC.one, conj, Q.neg_def, Q.zero, Q.one, Q.ofInt, Q.neg, Q.eq]; try grind)
  | Int.ofNat (n + 1) => eq_refl _
  | Int.negSucc n => by
    have h1 : -(Int.negSucc n) = Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [h1]
    show pow z (n + 1) ≈c conj (conj (pow z (n + 1)))
    constructor
    · exact Q.eq_refl _
    · exact (Q.neg_neg _).symm

theorem zpow_add (z : QC) (hu : normSq z ≈ Q.one) (a b : Int) :
    zpow z (a + b) ≈c zpow z a * zpow z b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => exact pow_add z m k
    | negSucc k =>
      by_cases hmk : k + 1 ≤ m
      · have he : Int.ofNat m + Int.negSucc k = Int.ofNat (m - (k + 1)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [he]; exact pow_sub_eq_mul_conj z hu hmk
      · have he : Int.ofNat m + Int.negSucc k = Int.negSucc (k - m) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [he]
        show conj (pow z (k - m + 1)) ≈c pow z m * conj (pow z (k + 1))
        have hsub : k - m + 1 = (k + 1) - m := by omega
        rw [hsub]
        have h1 := pow_sub_eq_mul_conj z hu (by omega : m ≤ k + 1)
        have h2 : conj (pow z ((k + 1) - m)) ≈c conj (pow z (k + 1) * conj (pow z m)) :=
          ⟨h1.1, Q.neg_eq_neg h1.2⟩
        have h3 := conj_mul (pow z (k + 1)) (conj (pow z m))
        have h4 : conj (conj (pow z m)) ≈c pow z m := ⟨Q.eq_refl _, Q.neg_neg _⟩
        exact eq_trans h2 (eq_trans h3 (eq_trans (mul_eq_mul (eq_refl _) h4) (mul_comm _ _)))
  | negSucc m =>
    cases b with
    | ofNat k =>
      have hcomm : Int.negSucc m + Int.ofNat k = Int.ofNat k + Int.negSucc m := Int.add_comm _ _
      rw [hcomm]
      by_cases hkm : m + 1 ≤ k
      · have he : Int.ofNat k + Int.negSucc m = Int.ofNat (k - (m + 1)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [he]
        exact eq_trans (pow_sub_eq_mul_conj z hu hkm) (mul_comm _ _)
      · have he : Int.ofNat k + Int.negSucc m = Int.negSucc (m - k) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [he]
        show conj (pow z (m - k + 1)) ≈c conj (pow z (m + 1)) * pow z k
        have hsub : m - k + 1 = (m + 1) - k := by omega
        rw [hsub]
        have h1 := pow_sub_eq_mul_conj z hu (by omega : k ≤ m + 1)
        have h2 : conj (pow z ((m + 1) - k)) ≈c conj (pow z (m + 1) * conj (pow z k)) :=
          ⟨h1.1, Q.neg_eq_neg h1.2⟩
        have h3 := conj_mul (pow z (m + 1)) (conj (pow z k))
        have h4 : conj (conj (pow z k)) ≈c pow z k := ⟨Q.eq_refl _, Q.neg_neg _⟩
        exact eq_trans h2 (eq_trans h3 (mul_eq_mul (eq_refl _) h4))
    | negSucc k =>
      have he : Int.negSucc m + Int.negSucc k = Int.negSucc (m + k + 1) := by omega
      rw [he]
      show conj (pow z (m + k + 2)) ≈c conj (pow z (m + 1)) * conj (pow z (k + 1))
      have h1 : m + k + 2 = (m + 1) + (k + 1) := by omega
      rw [h1]
      have h2 := pow_add z (m + 1) (k + 1)
      have h3 : conj (pow z ((m + 1) + (k + 1))) ≈c conj (pow z (m + 1) * pow z (k + 1)) :=
        ⟨h2.1, Q.neg_eq_neg h2.2⟩
      exact eq_trans h3 (conj_mul _ _)

theorem zpow_mul_int (z : QC) (hu : normSq z ≈ Q.one) (a : Int) (b : Nat) :
    zpow z (a * (b : Int)) ≈c pow (zpow z a) b := by
  induction b with
  | zero => simp only [Int.ofNat_zero, Int.mul_zero, zpow, pow]; exact eq_refl one
  | succ b ih =>
    have h1 : a * ((b + 1 : Nat) : Int) = a * (b : Int) + a := by push_cast; grind
    rw [h1]; simp only [pow]
    exact eq_trans (zpow_add z hu _ _) (mul_eq_mul ih (eq_refl _))

/-- Step-by-step unit-circle squaring error propagation (ZERO `sqrt`!). -/
theorem qc_sq_prop (z u z' : QC) (δ η : Q)
    (hu : normSq u ≈ Q.one) (hδ : Q.zero ≤q δ) (hη : Q.zero ≤q η)
    (hz : normSq (z - u) ≤q δ * δ) (hr : normSq (z' - z * z) ≤q η * η) :
    normSq (z' - u * u) ≤q (η + δ * (Q.ofInt 2 + δ)) * (η + δ * (Q.ofInt 2 + δ)) := by
  have h2u : normSq (u + u) ≤q Q.ofInt 2 * Q.ofInt 2 := by
    have h1 : normSq (u + u) ≈ Q.ofInt 4 * normSq u := by
      simp only [Q.add_def, Q.mul_def, QC.add_def, normSq, QC.add, Q.eq, Q.add, Q.mul, Q.ofInt]; grind
    have h2 : Q.ofInt 4 * Q.one ≈ Q.ofInt 2 * Q.ofInt 2 := by
      simp only [Q.mul_def, Q.eq, Q.mul, Q.one, Q.ofInt]; grind
    exact Q.le_of_eq (Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hu) h2))
  have hzu : normSq (z + u) ≤q (Q.ofInt 2 + δ) * (Q.ofInt 2 + δ) := by
    have hsp : z + u ≈c (u + u) + (z - u) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.neg_def, QC.add_def, QC.sub_def, QC.add, QC.sub, Q.eq, Q.add, Q.sub, Q.neg]; grind)
    exact Q.le_of_eq_of_le (normSq_eq hsp)
      (qc_triangle (u + u) (z - u) (Q.ofInt 2) δ (by simp only [Q.zero, Q.ofInt, Q.le]; omega) hδ h2u hz)
  have h2d_nn : Q.zero ≤q Q.ofInt 2 + δ :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (by simp only [Q.zero, Q.ofInt, Q.le]; omega) hδ)
  have hsq_diff : normSq (z * z - u * u) ≤q (δ * (Q.ofInt 2 + δ)) * (δ * (Q.ofInt 2 + δ)) := by
    have hfac : z * z - u * u ≈c (z - u) * (z + u) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.add, QC.sub, QC.mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
    have h1 := Q.eq_trans (normSq_eq hfac) (normSq_mul (z - u) (z + u))
    have h2 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg (z + u)) hz
    have h3 := Q.mul_le_mul_of_nonneg_left (Q.sq_nonneg δ) hzu
    have h4 : (δ * δ) * ((Q.ofInt 2 + δ) * (Q.ofInt 2 + δ)) ≈
        (δ * (Q.ofInt 2 + δ)) * (δ * (Q.ofInt 2 + δ)) := by
      simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq (Q.le_trans h2 h3) h4)
  have htot : z' - u * u ≈c (z' - z * z) + (z * z - u * u) := by
    constructor <;> (simp only [Q.add_def, Q.sub_def, Q.neg_def, QC.add_def, QC.sub_def, QC.add, QC.sub, Q.eq, Q.add, Q.sub, Q.neg]; grind)
  have hd2_nn : Q.zero ≤q δ * (Q.ofInt 2 + δ) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right h2d_nn hδ)
  exact Q.le_of_eq_of_le (normSq_eq htot) (qc_triangle _ _ η (δ * (Q.ofInt 2 + δ)) hη hd2_nn hr hsq_diff)

/-- Step-by-step unit-circle multiplication error propagation (ZERO `sqrt`!). -/
theorem qc_mul_step_prop (z u v w z' : QC) (δ ε η : Q)
    (hu : normSq u ≈ Q.one) (hw : normSq w ≈ Q.one)
    (hδ : Q.zero ≤q δ) (hε : Q.zero ≤q ε) (hη : Q.zero ≤q η)
    (hz : normSq (z - u) ≤q δ * δ) (hv : normSq (v - w) ≤q ε * ε)
    (hr : normSq (z' - z * v) ≤q η * η) :
    normSq (z' - u * w) ≤q (η + (Q.one + δ) * ε + δ) * (η + (Q.one + δ) * ε + δ) := by
  have hz_bound : normSq z ≤q (Q.one + δ) * (Q.one + δ) := by
    have hsp : z ≈c u + (z - u) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.neg_def, QC.add_def, QC.sub_def, QC.add, QC.sub, Q.eq, Q.add, Q.sub, Q.neg]; grind)
    have hu1 : normSq u ≤q Q.one * Q.one :=
      Q.le_of_eq (Q.eq_trans hu (Q.mul_one Q.one).symm)
    exact Q.le_of_eq_of_le (normSq_eq hsp)
      (qc_triangle u (z - u) Q.one δ (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; omega) hδ hu1 hz)
  have h1d_nn : Q.zero ≤q Q.one + δ :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; omega) hδ)
  have h1de_nn : Q.zero ≤q (Q.one + δ) * ε :=
    Q.le_of_eq_of_le (Q.zero_mul ε).symm (Q.mul_le_mul_of_nonneg_right hε h1d_nn)
  have hterm2 : normSq (z * (v - w)) ≤q ((Q.one + δ) * ε) * ((Q.one + δ) * ε) := by
    have h1 := normSq_mul z (v - w)
    have h2 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg (v - w)) hz_bound
    have h3 := Q.mul_le_mul_of_nonneg_left (Q.sq_nonneg (Q.one + δ)) hv
    have h4 : ((Q.one + δ) * (Q.one + δ)) * (ε * ε) ≈ ((Q.one + δ) * ε) * ((Q.one + δ) * ε) := by
      simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq (Q.le_trans h2 h3) h4)
  have hterm3 : normSq ((z - u) * w) ≤q δ * δ := by
    have h1 := Q.eq_trans (normSq_mul (z - u) w) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hw) (Q.mul_one _))
    exact Q.le_of_eq_of_le h1 hz
  have h12 := qc_triangle (z' - z * v) (z * (v - w)) η ((Q.one + δ) * ε) hη h1de_nn hr hterm2
  have hηe_nn : Q.zero ≤q η + (Q.one + δ) * ε :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hη h1de_nn)
  have h123 := qc_triangle ((z' - z * v) + z * (v - w)) ((z - u) * w) (η + (Q.one + δ) * ε) δ hηe_nn hδ h12 hterm3
  have hsp : z' - u * w ≈c ((z' - z * v) + z * (v - w)) + (z - u) * w := by
    constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def, QC.add, QC.sub, QC.mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
  exact Q.le_of_eq_of_le (normSq_eq hsp) h123

/-! ### 4.2 Exact Permutation Lemmas (`2*T = n*(n+1)`, `distinctSumCount ≤ T`, `revPerm`) -/

private theorem sum_perm_range (n : Nat) :
    ∀ (l : List Nat), l.Nodup → l.length = n → (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) →
      2 * l.sum = n * (n + 1) := by
  induction n with
  | zero =>
    intro l _ hlen _
    cases l with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l hnd hlen hb
    by_cases hm : n + 1 ∈ l
    · have hnd' : (l.erase (n + 1)).Nodup := List.Nodup.sublist List.erase_sublist hnd
      have hlen' : (l.erase (n + 1)).length = n := by
        have := length_erase_lt hm; omega
      have hb' : ∀ x ∈ l.erase (n + 1), 1 ≤ x ∧ x ≤ n := by
        intro x hx
        have hx_in : x ∈ l := List.mem_of_mem_erase hx
        have hxb := hb x hx_in
        have hne : x ≠ n + 1 := by
          intro heq; subst heq
          -- x = n + 1 appears in l.erase (n + 1), contradicting hnd!
          have hnot : (n + 1) ∉ l.erase (n + 1) := List.Nodup.not_mem_erase hnd
          exact hnot hx
        omega
      have hih := ih (l.erase (n + 1)) hnd' hlen' hb'
      -- l.sum = (l.erase (n + 1)).sum + (n + 1)
      have hsum : l.sum = (l.erase (n + 1)).sum + (n + 1) := by
        clear ih hnd' hlen' hb' hih hlen hb hnd
        induction l with
        | nil => simp at hm
        | cons a as ihl =>
          by_cases ha : (a == n + 1) = true
          · have hEq : a = n + 1 := by simpa using ha
            subst hEq; simp; omega
          · have hf : (a == n + 1) = false := Bool.eq_false_iff.mpr ha
            have hm' : n + 1 ∈ as := by
              rcases List.mem_cons.mp hm with rfl | hmem
              · simp at ha
              · exact hmem
            simp only [List.erase_cons, hf, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
            have := ihl hm'; omega
      have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    · -- Impossible by pigeonhole: l has n + 1 distinct elements in {1..n}!
      have hsub : ∀ x ∈ l, x ∈ (List.range n).map (· + 1) := by
        intro x hx
        have hxb := hb x hx
        have hne : x ≠ n + 1 := fun h => hm (h ▸ hx)
        simp only [List.mem_map, List.mem_range]
        exact ⟨x - 1, by omega, by omega⟩
      have hle := length_le_of_nodup_subset hnd hsub
      simp at hle; omega

theorem perm_total_eq (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  rw [rangeSum_eq_sum]
  apply sum_perm_range n ((List.range n).map π)
  · exact nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb; exact hp.2.1 a b ha hb e)
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    exact hp.1 i hi

theorem distinctSumCount_le_total (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    distinctSumCount n π ≤ rangeSum π 0 n := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hsub : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ (List.range (rangeSum π 0 n)).map (· + 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := sum_bounds n π (fun i hi => (hp.1 i hi).1) x (List.mem_eraseDups.mp hx)
    simp only [List.mem_map, List.mem_range]
    exact ⟨x - 1, by omega, by omega⟩
  have hle := length_le_of_nodup_subset hnd hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

theorem isPerm_rev (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) : IsPerm n (revPerm n π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; exact hp.1 (n - 1 - i) (by omega)
  · intro i j hi hj heq
    have := hp.2.1 (n - 1 - i) (n - 1 - j) (by omega) (by omega) heq
    omega
  · intro y hy1 hy2
    obtain ⟨j, hj, hπ⟩ := hp.2.2 y hy1 hy2
    refine ⟨n - 1 - j, by omega, ?_⟩
    simp only [revPerm, show n - 1 - (n - 1 - j) = j by omega]
    exact hπ

theorem oddPos_rev (n : Nat) (π : Nat → Nat) :
    ∀ j, j ≤ n → oddPos (revPerm n π) j + oddPos π (n - j) = oddPos π n := by
  intro j
  induction j with
  | zero => intro _; simp [oddPos]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    rw [oddPos_succ]
    have hstep : oddPos π (n - j) = oddPos π (n - (j + 1)) + π (n - (j + 1)) % 2 := by
      have he : n - j = (n - (j + 1)) + 1 := by omega
      rw [he, oddPos_succ]
    have e1 : revPerm n π j = π (n - (j + 1)) := by
      simp only [revPerm, show n - 1 - j = n - (j + 1) by omega]
    rw [e1]; omega

theorem fixed_parity_rev (n c : Nat) (π : Nat → Nat) (hc : c < 2)
    (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    let c' := (c + oddPos π n) % 2
    c' < 2 ∧ ∀ i, i < n → revPerm n π i % 2 = 0 → oddPos (revPerm n π) i % 2 = 1 - c' := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  intro i hi hev
  have hev' : π (n - 1 - i) % 2 = 0 := hev
  have hf := hfix (n - 1 - i) (by omega) hev'
  have hr := oddPos_rev n π i (by omega)
  have hstep : oddPos π (n - i) = oddPos π (n - 1 - i) + π (n - 1 - i) % 2 := by
    have he : n - i = (n - 1 - i) + 1 := by omega
    rw [he, oddPos_succ]
  omega

/-! ### 4.3 Exact Indicator-to-Kernel Bound Directly on `E34OE.distinctSumCount` -/

/-- Double-sum over `0 ≤ i < j ≤ n` of `F (P j - P i)`. -/
def pairSumQ (n : Nat) (P : Nat → Nat) (F : Nat → Q) : Q :=
  Q.sumRange (fun i => Q.sumRange (fun d => F (P (i + d + 1) - P i)) (n - i)) n

private theorem mult_range_sum (F : Nat → Q) (T : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, 1 ≤ x ∧ x ≤ T) →
      Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1)) * F (s + 1)) T ≈ Q.sumList (l.map F)
  | [], _ => by
    have h0 : Q.sumRange (fun s => Q.ofNat 0 * F (s + 1)) T ≈ Q.sumRange (fun _ => Q.zero) T :=
      Q.sumRange_eq _ _ T (fun s _ => Q.zero_mul _)
    exact Q.eq_trans h0 (Q.eq_trans (Q.sumRange_const Q.zero T) (Q.mul_zero _))
  | x :: xs, hb => by
    have hx := hb x List.mem_cons_self
    have ih := mult_range_sum F T xs (fun y hy => hb y (List.mem_cons_of_mem x hy))
    have hsplit : Q.sumRange (fun s => Q.ofNat ((x :: xs).countP (· == s + 1)) * F (s + 1)) T ≈
        Q.sumRange (fun s => (if x = s + 1 then F (s + 1) else Q.zero) +
                             Q.ofNat (xs.countP (· == s + 1)) * F (s + 1)) T := by
      apply Q.sumRange_eq; intro s _
      simp only [List.countP_cons, beq_iff_eq]
      split
      · rename_i heq
        have h1 : Q.ofNat (xs.countP (· == s + 1) + 1) ≈ Q.one + Q.ofNat (xs.countP (· == s + 1)) := by
          simp only [Q.add_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.eq]; push_cast; omega
        exact Q.eq_trans (Q.mul_eq_mul h1 (Q.eq_refl _))
          (Q.eq_trans (Q.right_distrib _ _ _) (Q.add_eq_add (Q.one_mul _) (Q.eq_refl _)))
      · exact (Q.zero_add _).symm
    have hdelta : ∀ (K : Nat) (y : Nat), 1 ≤ y → y ≤ K →
        Q.sumRange (fun s => if y = s + 1 then F (s + 1) else Q.zero) K ≈ F y := by
      intro K
      induction K with
      | zero => intro y hy1 hy2; omega
      | succ K ihK =>
        intro y hy1 hy2
        simp only [Q.sumRange]
        by_cases hyK : y = K + 1
        · subst hyK
          have h0 : Q.sumRange (fun s => if K + 1 = s + 1 then F (s + 1) else Q.zero) K ≈ Q.zero := by
            have he := Q.sumRange_eq (fun s => if K + 1 = s + 1 then F (s + 1) else Q.zero) (fun _ => Q.zero) K (fun s hs => by
              have hne : K + 1 ≠ s + 1 := by omega
              rw [ite_eq_right (fun h => absurd h hne)]; exact Q.eq_refl _)
            exact Q.eq_trans he (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
          simp only [↓reduceIte]
          exact Q.eq_trans (Q.add_eq_add h0 (Q.eq_refl _)) (Q.zero_add _)
        · simp only [hyK, ↓reduceIte]
          exact Q.eq_trans (Q.add_zero _) (ihK y hy1 (by omega))
    have hadd := Q.sumRange_add (fun s => if x = s + 1 then F (s + 1) else Q.zero)
      (fun s => Q.ofNat (xs.countP (· == s + 1)) * F (s + 1)) T
    simp only [List.map_cons, Q.sumList]
    exact Q.eq_trans hsplit (Q.eq_trans hadd (Q.add_eq_add (hdelta T x hx.1 hx.2) ih))

private theorem distinct_count_eq_ind_sum (l : List Nat) (T : Nat) (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ T) :
    l.eraseDups.length = sumTo (fun s => if 1 ≤ l.countP (· == s + 1) then 1 else 0) T := by
  have hnd := nodup_eraseDups l
  have hmem_iff : ∀ y, y ∈ l.eraseDups ↔ 1 ≤ l.countP (· == y) := by
    intro y
    rw [List.mem_eraseDups, List.countP_eq_length_filter]
    constructor
    · intro hy
      have hne : (l.filter (· == y)) ≠ [] := by
        intro hnil
        have : y ∈ l.filter (· == y) := List.mem_filter.mpr ⟨hy, by simp⟩
        rw [hnil] at this; cases this
      cases hf : l.filter (· == y) with
      | nil => exact absurd hf hne
      | cons _ _ => simp
    · intro hlen
      cases hf : l.filter (· == y) with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a as =>
        have ha : a ∈ l.filter (· == y) := by rw [hf]; exact List.mem_cons_self
        have ⟨hal, hay⟩ := List.mem_filter.mp ha
        have hEq : a = y := by simpa using hay
        rwa [← hEq]
  -- Count elements of any Nodup list u with elements in {1..K}:
  have hcount : ∀ (K : Nat) (u : List Nat), u.Nodup → (∀ x ∈ u, 1 ≤ x ∧ x ≤ K) →
      u.length = sumTo (fun s => if s + 1 ∈ u then 1 else 0) K := by
    intro K
    induction K with
    | zero =>
      intro u _ hbu
      cases u with
      | nil => simp [sumTo]
      | cons x _ => have := hbu x List.mem_cons_self; omega
    | succ K ih =>
      intro u hndu hbu
      simp only [sumTo]
      by_cases hm : K + 1 ∈ u
      · have hnd' : (u.erase (K + 1)).Nodup := List.Nodup.sublist List.erase_sublist hndu
        have hbu' : ∀ x ∈ u.erase (K + 1), 1 ≤ x ∧ x ≤ K := by
          intro x hx
          have h1 := hbu x (List.mem_of_mem_erase hx)
          have hne : x ≠ K + 1 := fun h => List.Nodup.not_mem_erase hndu (h ▸ hx)
          omega
        have hih := ih (u.erase (K + 1)) hnd' hbu'
        have heq_s : sumTo (fun s => if s + 1 ∈ u.erase (K + 1) then 1 else 0) K =
            sumTo (fun s => if s + 1 ∈ u then 1 else 0) K := by
          apply sumTo_ext; intro s hs
          have hne : s + 1 ≠ K + 1 := by omega
          have hiff : s + 1 ∈ u.erase (K + 1) ↔ s + 1 ∈ u :=
            ⟨List.mem_of_mem_erase, fun h => mem_erase_of_ne h hne⟩
          by_cases h : s + 1 ∈ u
          · simp [h, hiff.mpr h]
          · simp [h, show s + 1 ∉ u.erase (K + 1) from fun h' => h (hiff.mp h')]
        have her := length_erase_lt hm
        simp only [hm, ↓reduceIte]; omega
      · have hbu' : ∀ x ∈ u, 1 ≤ x ∧ x ≤ K := by
          intro x hx; have h1 := hbu x hx; have hne : x ≠ K + 1 := fun h => hm (h ▸ hx); omega
        have hih := ih u hndu hbu'
        simp only [hm, ↓reduceIte]; omega
  rw [hcount T l.eraseDups hnd (fun x hx => hb x (List.mem_eraseDups.mp hx))]
  apply sumTo_ext; intro s _
  by_cases h : s + 1 ∈ l.eraseDups
  · simp [h, (hmem_iff (s + 1)).mp h]
  · have hnot : ¬ (1 ≤ l.countP (· == s + 1)) := fun hc => h ((hmem_iff (s + 1)).mpr hc)
    simp [h, hnot]

private theorem sumList_allConsecSums (n : Nat) (π : Nat → Nat) (F : Nat → Q) :
    Q.sumList ((allConsecSums n π).map F) ≈ pairSumQ n (rangeSum π 0) F := by
  have hfm : ∀ (l : List Nat) (g : Nat → List Nat),
      Q.sumList ((l.flatMap g).map F) ≈ Q.sumList (l.map fun u => Q.sumList ((g u).map F)) := by
    intro l g
    induction l with
    | nil => exact Q.eq_refl _
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, Q.sumList]
      exact Q.eq_trans (Q.sumList_append _ _) (Q.add_eq_add (Q.eq_refl _) ih)
  unfold allConsecSums pairSumQ
  have h1 := hfm (List.range n) (fun u => (List.range (n - u)).map fun d => segSum π u (u + d))
  have h2 := Q.sumRange_eq_sumList_map
    (fun i => Q.sumRange (fun d => F (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n
  have h3 : Q.sumList ((List.range n).map fun u =>
      Q.sumList (((List.range (n - u)).map fun d => segSum π u (u + d)).map F)) ≈
      Q.sumList ((List.range n).map fun u =>
        Q.sumRange (fun d => F (rangeSum π 0 (u + d + 1) - rangeSum π 0 u)) (n - u)) := by
    have hext : ∀ (ls : List Nat) (f1 f2 : Nat → Q), (∀ x ∈ ls, f1 x ≈ f2 x) →
        Q.sumList (ls.map f1) ≈ Q.sumList (ls.map f2) := by
      intro ls f1 f2 h
      induction ls with
      | nil => exact Q.eq_refl _
      | cons x xs ih =>
        simp only [List.map_cons, Q.sumList]
        exact Q.add_eq_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hext; intro u _
    rw [List.map_map]
    have hs := (Q.sumRange_eq_sumList_map (fun d => F (segSum π u (u + d))) (n - u)).symm
    have hseg : Q.sumRange (fun d => F (segSum π u (u + d))) (n - u) ≈
        Q.sumRange (fun d => F (rangeSum π 0 (u + d + 1) - rangeSum π 0 u)) (n - u) := by
      apply Q.sumRange_eq; intro d _
      have hse := seg_eq π u d
      have e1 : u + (d + 1) = u + d + 1 := by omega
      rw [e1] at hse
      have hdiff : segSum π u (u + d) = rangeSum π 0 (u + d + 1) - rangeSum π 0 u := by omega
      rw [hdiff]; exact Q.eq_refl _
    exact Q.eq_trans hs hseg
  exact Q.eq_trans h1 (Q.eq_trans h3 h2.symm)

/-- **Master Finite-$n$ Indicator-to-Kernel Inequality DIRECTLY on `E34OE.distinctSumCount`:**
    For ANY permutation `π` of `{1..n}` and ANY `Λ : Nat → Q` with `0 ≤ Λ s ≤ 1` on `{1..T}`:
      `distinctSumCount n π ≤ T + ∑_{s=1}^T Λ(s) - ∑_{0 ≤ i < j ≤ n} Λ(P(j) - P(i))`. -/
theorem indicator_to_kernel_bound (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (Λ : Nat → Q) (hΛ0 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Q.zero ≤q Λ s)
    (hΛ1 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Λ s ≤q Q.one) :
    Q.ofNat (distinctSumCount n π) ≤q
      Q.ofNat (rangeSum π 0 n) +
      Q.sumRange (fun s => Λ (s + 1)) (rangeSum π 0 n) -
      pairSumQ n (rangeSum π 0) Λ := by
  let T := rangeSum π 0 n
  let l := allConsecSums n π
  have hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ T := fun x hx => sum_bounds n π (fun i hi => (hp.1 i hi).1) x hx
  have hS : Q.ofNat (distinctSumCount n π) ≈
      Q.sumRange (fun s => Q.ofNat (if 1 ≤ l.countP (· == s + 1) then 1 else 0)) T := by
    unfold distinctSumCount
    rw [distinct_count_eq_ind_sum l T hb]
    exact (Q.sumRange_ofNat _ T).symm
  -- Pointwise: 1_{r ≥ 1} ≤ Λ(s) + (1 - Λ(s)) * r
  have hpw : ∀ s, s < T →
      Q.ofNat (if 1 ≤ l.countP (· == s + 1) then 1 else 0) ≤q
      Λ (s + 1) + (Q.ofNat (l.countP (· == s + 1)) - Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) := by
    intro s hs
    have h0 := hΛ0 (s + 1) (by omega) (by omega)
    have h1 := hΛ1 (s + 1) (by omega) (by omega)
    generalize hr : l.countP (· == s + 1) = r
    cases r with
    | zero =>
      simp only [show 1 ≤ 0 ↔ False by decide, ↓reduceIte]
      have hrhs : Λ (s + 1) + (Q.ofNat 0 - Q.ofNat 0 * Λ (s + 1)) ≈ Λ (s + 1) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
      exact Q.le_of_le_of_eq h0 hrhs.symm
    | succ r =>
      have hr1 : 1 ≤ r + 1 := by omega
      simp only [hr1, ↓reduceIte]
      have hdiff : (Λ (s + 1) + (Q.ofNat (r + 1) - Q.ofNat (r + 1) * Λ (s + 1))) - Q.ofNat 1 ≈
          Q.ofNat r * (Q.one - Λ (s + 1)) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]
        push_cast; grind
      have hnn : Q.zero ≤q Q.ofNat r * (Q.one - Λ (s + 1)) := by
        have h1m : Q.zero ≤q Q.one - Λ (s + 1) :=
          Q.le_of_eq_of_le (Q.sub_self (Λ (s + 1))).symm (Q.sub_le_sub h1 (Q.le_refl _))
        exact Q.le_of_eq_of_le (Q.zero_mul _).symm
          (Q.mul_le_mul_of_nonneg_right h1m (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
      have hsub := Q.le_of_le_of_eq hnn hdiff.symm
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hsub ⊢; grind
  have hsum_le := Q.sumRange_add_le _ _ T hpw
  -- Simplify RHS: ∑ Λ(s+1) + (∑ mult - ∑ mult * Λ(s+1))
  have hR1 := Q.sumRange_add (fun s => Λ (s + 1))
    (fun s => Q.ofNat (l.countP (· == s + 1)) - Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T
  have hR2 := Q.sumRange_sub (fun s => Q.ofNat (l.countP (· == s + 1)))
    (fun s => Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T
  have hmult_one : Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1))) T ≈ Q.ofNat T := by
    have h1 := Q.sumRange_eq (fun s => Q.ofNat (l.countP (· == s + 1)))
      (fun s => Q.ofNat (l.countP (· == s + 1)) * Q.one) T (fun s _ => (Q.mul_one _).symm)
    have h2 := mult_range_sum (fun _ => Q.one) T l hb
    have h3 : Q.sumList (l.map fun _ => Q.one) ≈ Q.ofNat l.length := by
      clear h1 h2 hS hpw hsum_le hR1 hR2 hb
      induction l with
      | nil => exact Q.eq_refl _
      | cons _ xs ih =>
        simp only [List.map_cons, Q.sumList, List.length_cons]
        have := Q.add_eq_add (Q.eq_refl Q.one) ih
        have h4 : Q.one + Q.ofNat xs.length ≈ Q.ofNat (xs.length + 1) := by
          simp only [Q.add_def, Q.one, Q.ofInt, Q.ofNat, Q.add, Q.eq]; push_cast; omega
        exact Q.eq_trans this h4
    -- l.length = n * (n + 1) / 2 = T!
    have hlen : 2 * l.length = n * (n + 1) := by
      have hlen_all : ∀ m : Nat, ((List.range m).flatMap fun u =>
          (List.range (m - u)).map fun d => segSum π u (u + d)).length = sumTo (fun u => m - u) m := by
        intro m
        have hfl : ∀ (ls : List Nat) (g : Nat → List Nat),
            (ls.flatMap g).length = (ls.map fun u => (g u).length).sum := by
          intro ls g; induction ls with | nil => simp | cons a as ih => simp [ih]
        rw [hfl]
        have : ((List.range m).map fun u => ((List.range (m - u)).map fun d => segSum π u (u + d)).length) =
            (List.range m).map fun u => m - u := by
          apply List.map_congr_left; intro u _; simp
        rw [this, sum_map_range]
      have htri : ∀ m : Nat, 2 * sumTo (fun u => m - u) m = m * (m + 1) := by
        intro m
        induction m with
        | zero => simp [sumTo]
        | succ m ihm =>
          have hst : sumTo (fun u => m + 1 - u) (m + 1) = sumTo (fun u => m - u) m + (m + 1) := by
            have h1 : sumTo (fun u => m + 1 - u) (m + 1) = sumTo (fun u => m + 1 - u) m + 1 := by
              simp only [sumTo]; omega
            have h2 : sumTo (fun u => m + 1 - u) m = sumTo (fun u => m - u) m + m := by
              have h3 : sumTo (fun u => m + 1 - u) m = sumTo (fun u => (m - u) + 1) m := by
                apply sumTo_ext; intro u hu; omega
              rw [h3, sumTo_add]
              have hones : ∀ k : Nat, sumTo (fun _ => 1) k = k := by
                intro k; induction k with | zero => rfl | succ k ihk => simp [sumTo, ihk]
              rw [hones]
            omega
          rw [hst]
          have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          omega
      change 2 * (allConsecSums n π).length = n * (n + 1)
      unfold allConsecSums; rw [hlen_all n, htri n]
    have hT := perm_total_eq n π hp
    have hlT : l.length = T := by omega
    rw [hlT] at h3
    exact Q.eq_trans h1 (Q.eq_trans h2 h3)
  have hmult_Λ : Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T ≈
      pairSumQ n (rangeSum π 0) Λ :=
    Q.eq_trans (mult_range_sum Λ T l hb) (sumList_allConsecSums n π Λ)
  have hfinal : Q.sumRange (fun s => Λ (s + 1)) T + (Q.ofNat T - pairSumQ n (rangeSum π 0) Λ) ≈
      Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ := by
    simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
  exact Q.le_of_eq_of_le hS
    (Q.le_of_le_of_eq hsum_le
      (Q.eq_trans hR1
        (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans hR2 (Q.sub_eq_sub hmult_one hmult_Λ)))
          hfinal)))

/-! ### 4.4 Exact Finite Fourier Pair Factorization & Reversal Symmetry -/

/-- Centered half-step unit-circle phase `ζ(z_half, T, m, k) = z_half^(m * (2k - T))`. -/
def zetaPhase (z_half : QC) (T m k : Nat) : QC :=
  zpow z_half ((m : Int) * (2 * (k : Int) - (T : Int)))

theorem normSq_zetaPhase (z_half : QC) (hu : normSq z_half ≈ Q.one) (T m k : Nat) :
    normSq (zetaPhase z_half T m k) ≈ Q.one :=
  normSq_zpow z_half hu _

/-- Exact pair-difference cosine factorization:
    `Re((z_half^2)^(m * (k2 - k1))) = Re(ζ(k2)) Re(ζ(k1)) + Im(ζ(k2)) Im(ζ(k1))` for `k1 ≤ k2`! -/
theorem re_pow_zn_sub_eq_zeta (z_half : QC) (hu : normSq z_half ≈ Q.one) (T m k1 k2 : Nat)
    (hle : k1 ≤ k2) :
    (pow (z_half * z_half) (m * (k2 - k1))).re ≈
      (zetaPhase z_half T m k2).re * (zetaPhase z_half T m k1).re +
      (zetaPhase z_half T m k2).im * (zetaPhase z_half T m k1).im := by
  have h1 : pow (z_half * z_half) (m * (k2 - k1)) ≈c pow z_half (2 * (m * (k2 - k1))) := by
    have hsq : z_half * z_half ≈c pow z_half 2 := by
      show z_half * z_half ≈c (QC.one * z_half) * z_half
      exact mul_eq_mul (QC.eq_symm (one_mul z_half)) (eq_refl z_half)
    have hp : ∀ r : Nat, pow (z_half * z_half) r ≈c pow (pow z_half 2) r := by
      intro r; induction r with
      | zero => exact eq_refl QC.one
      | succ r ih => simp only [pow]; exact mul_eq_mul ih hsq
    exact eq_trans (hp (m * (k2 - k1))) (QC.eq_symm (pow_mul z_half 2 (m * (k2 - k1))))
  have h2 : zpow z_half ((2 * (m * (k2 - k1)) : Nat) : Int) ≈c
      zetaPhase z_half T m k2 * conj (zetaPhase z_half T m k1) := by
    have he : ((2 * (m * (k2 - k1)) : Nat) : Int) =
        (m : Int) * (2 * (k2 : Int) - (T : Int)) + (-((m : Int) * (2 * (k1 : Int) - (T : Int)))) := by
      have hk : ((k2 - k1 : Nat) : Int) = (k2 : Int) - (k1 : Int) := by omega
      push_cast; rw [hk]; grind
    rw [he]
    exact eq_trans (zpow_add z_half hu _ _) (mul_eq_mul (eq_refl _) (zpow_neg z_half _))
  have hre : (zetaPhase z_half T m k2 * conj (zetaPhase z_half T m k1)).re ≈
      (zetaPhase z_half T m k2).re * (zetaPhase z_half T m k1).re +
      (zetaPhase z_half T m k2).im * (zetaPhase z_half T m k1).im := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.mul_def, QC.mul, QC.conj, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
  exact Q.eq_trans h1.1 (Q.eq_trans h2.1 hre)

/-- Exact finite-n Fourier pair factorization (ZERO `AnalyticBridge`, pure algebra!):
    `2 * ∑_{0 ≤ i < j ≤ n} σ(i) σ(j) Re(z_n^(m * (P j - P i))) ≈ C² + S² - ∑_{j=0}^n σ(j)²`
    where `C = ∑_{j=0}^n σ(j) Re(ζ(P j))` and `S = ∑_{j=0}^n σ(j) Im(ζ(P j))`. -/
theorem fourier_pair_factor (z_half : QC) (hu : normSq z_half ≈ Q.one) (T m : Nat)
    (P : Nat → Nat) (hmono : ∀ i j, i ≤ j → P i ≤ P j) (σ : Nat → Q) :
    ∀ n : Nat,
      let C := Q.sumRange (fun j => σ j * (zetaPhase z_half T m (P j)).re) (n + 1)
      let S := Q.sumRange (fun j => σ j * (zetaPhase z_half T m (P j)).im) (n + 1)
      Q.ofInt 2 * pairSumQ n P (fun s => Q.one * (pow (z_half * z_half) (m * s)).re) ≈
        Q.ofInt 2 * pairSumQ n P (fun s => (pow (z_half * z_half) (m * s)).re) ∧
      Q.ofInt 2 * Q.sumRange (fun i => Q.sumRange (fun d =>
          σ i * σ (i + d + 1) * (pow (z_half * z_half) (m * (P (i + d + 1) - P i))).re) (n - i)) n ≈
        C * C + S * S - Q.sumRange (fun j => σ j * σ j) (n + 1) := by
  intro n
  constructor
  · apply Q.mul_eq_mul (Q.eq_refl _)
    unfold pairSumQ
    apply Q.sumRange_eq; intro i _
    apply Q.sumRange_eq; intro d _
    exact Q.one_mul _
  · induction n with
    | zero =>
      simp only [Q.sumRange]
      have h0 : Q.ofInt 2 * Q.zero ≈ Q.zero := Q.mul_zero _
      have hsq : (Q.zero + σ 0 * (zetaPhase z_half T m (P 0)).re) *
                 (Q.zero + σ 0 * (zetaPhase z_half T m (P 0)).re) +
                 (Q.zero + σ 0 * (zetaPhase z_half T m (P 0)).im) *
                 (Q.zero + σ 0 * (zetaPhase z_half T m (P 0)).im) -
                 (Q.zero + σ 0 * σ 0) ≈
                 σ 0 * σ 0 * (normSq (zetaPhase z_half T m (P 0)) - Q.one) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, normSq, Q.zero, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
      have hnorm : normSq (zetaPhase z_half T m (P 0)) - Q.one ≈ Q.zero :=
        Q.eq_trans (Q.sub_eq_sub (normSq_zetaPhase z_half hu T m (P 0)) (Q.eq_refl Q.one)) (Q.sub_self Q.one)
      exact Q.eq_trans h0 (Q.eq_trans (Q.mul_zero (σ 0 * σ 0)).symm
        (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hnorm.symm) hsq.symm))
    | succ n ih =>
      -- Split outer sum at n + 1: inner sums extend by d = n - i (so i + d + 1 = n + 1)!
      let f := fun i d => σ i * σ (i + d + 1) * (pow (z_half * z_half) (m * (P (i + d + 1) - P i))).re
      have hstep : Q.sumRange (fun i => Q.sumRange (f i) (n + 1 - i)) (n + 1) ≈
          Q.sumRange (fun i => Q.sumRange (f i) (n - i)) n +
          Q.sumRange (fun i => σ i * σ (n + 1) * (pow (z_half * z_half) (m * (P (n + 1) - P i))).re) (n + 1) := by
        have h1 : Q.sumRange (fun i => Q.sumRange (f i) (n + 1 - i)) (n + 1) ≈
            Q.sumRange (fun i => Q.sumRange (f i) (n - i) + f i (n - i)) (n + 1) := by
          apply Q.sumRange_eq; intro i hi
          have he : n + 1 - i = (n - i) + 1 := by omega
          rw [he]; exact Q.eq_refl _
        have h2 := Q.sumRange_add (fun i => Q.sumRange (f i) (n - i)) (fun i => f i (n - i)) (n + 1)
        have h3 : Q.sumRange (fun i => Q.sumRange (f i) (n - i)) (n + 1) ≈
            Q.sumRange (fun i => Q.sumRange (f i) (n - i)) n := by
          simp only [Q.sumRange, Nat.sub_self]; exact Q.add_zero _
        have h4 : Q.sumRange (fun i => f i (n - i)) (n + 1) ≈
            Q.sumRange (fun i => σ i * σ (n + 1) * (pow (z_half * z_half) (m * (P (n + 1) - P i))).re) (n + 1) := by
          apply Q.sumRange_eq; intro i hi
          have he : i + (n - i) + 1 = n + 1 := by omega
          simp only [f, he]; exact Q.eq_refl _
        exact Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add h3 h4))
      -- Factor cross term using re_pow_zn_sub_eq_zeta:
      let Cn := Q.sumRange (fun j => σ j * (zetaPhase z_half T m (P j)).re) (n + 1)
      let Sn := Q.sumRange (fun j => σ j * (zetaPhase z_half T m (P j)).im) (n + 1)
      let an := σ (n + 1) * (zetaPhase z_half T m (P (n + 1))).re
      let bn := σ (n + 1) * (zetaPhase z_half T m (P (n + 1))).im
      have hcross : Q.sumRange (fun i => σ i * σ (n + 1) * (pow (z_half * z_half) (m * (P (n + 1) - P i))).re) (n + 1) ≈
          an * Cn + bn * Sn := by
        have hpw : Q.sumRange (fun i => σ i * σ (n + 1) * (pow (z_half * z_half) (m * (P (n + 1) - P i))).re) (n + 1) ≈
            Q.sumRange (fun i => an * (σ i * (zetaPhase z_half T m (P i)).re) +
                                 bn * (σ i * (zetaPhase z_half T m (P i)).im)) (n + 1) := by
          apply Q.sumRange_eq; intro i hi
          have hcos := re_pow_zn_sub_eq_zeta z_half hu T m (P i) (P (n + 1)) (hmono i (n + 1) (by omega))
          have hmul := Q.mul_eq_mul (Q.eq_refl (σ i * σ (n + 1))) hcos
          have hrearr : σ i * σ (n + 1) *
              ((zetaPhase z_half T m (P (n + 1))).re * (zetaPhase z_half T m (P i)).re +
               (zetaPhase z_half T m (P (n + 1))).im * (zetaPhase z_half T m (P i)).im) ≈
              an * (σ i * (zetaPhase z_half T m (P i)).re) +
              bn * (σ i * (zetaPhase z_half T m (P i)).im) := by
            simp only [an, bn, Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul]; grind
          exact Q.eq_trans hmul hrearr
        have hadd := Q.sumRange_add (fun i => an * (σ i * (zetaPhase z_half T m (P i)).re))
          (fun i => bn * (σ i * (zetaPhase z_half T m (P i)).im)) (n + 1)
        exact Q.eq_trans hpw (Q.eq_trans hadd (Q.add_eq_add (Q.sumRange_mul_left an _ _) (Q.sumRange_mul_left bn _ _)))
      -- Combine: (Cn + an)^2 + (Sn + bn)^2 - (sumSq + σ_{n+1}^2) = Cn^2 + Sn^2 - sumSq + 2(an Cn + bn Sn) + (an^2 + bn^2 - σ_{n+1}^2)
      have hab_sq : an * an + bn * bn ≈ σ (n + 1) * σ (n + 1) := by
        have h1 : an * an + bn * bn ≈ σ (n + 1) * σ (n + 1) * normSq (zetaPhase z_half T m (P (n + 1))) := by
          simp only [an, bn, normSq, Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (normSq_zetaPhase z_half hu T m (P (n + 1)))) (Q.mul_one _))
      have hL := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hstep)
        (Q.eq_trans (Q.left_distrib _ _ _)
          (Q.add_eq_add ih (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hcross)))
      have hR : (Cn * Cn + Sn * Sn - Q.sumRange (fun j => σ j * σ j) (n + 1)) +
          Q.ofInt 2 * (an * Cn + bn * Sn) ≈
          (Cn + an) * (Cn + an) + (Sn + bn) * (Sn + bn) -
            (Q.sumRange (fun j => σ j * σ j) (n + 1) + σ (n + 1) * σ (n + 1)) := by
        have hstep1 : (Cn + an) * (Cn + an) + (Sn + bn) * (Sn + bn) -
            (Q.sumRange (fun j => σ j * σ j) (n + 1) + σ (n + 1) * σ (n + 1)) ≈
            ((Cn * Cn + Sn * Sn - Q.sumRange (fun j => σ j * σ j) (n + 1)) +
              Q.ofInt 2 * (an * Cn + bn * Sn)) + ((an * an + bn * bn) - σ (n + 1) * σ (n + 1)) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
        have hzero : (an * an + bn * bn) - σ (n + 1) * σ (n + 1) ≈ Q.zero :=
          Q.eq_trans (Q.sub_eq_sub hab_sq (Q.eq_refl _)) (Q.sub_self _)
        exact Q.eq_trans (Q.add_zero _).symm
          (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hzero.symm) hstep1.symm)
      exact Q.eq_trans hL hR

/-- Signed parity weight `paritySign k = if k % 2 = 0 then 1 else -1`. -/
def paritySign (k : Nat) : Q := if k % 2 = 0 then Q.one else -Q.one

theorem paritySign_mul (a b : Nat) :
    paritySign a * paritySign b ≈ paritySign (a + b) := by
  unfold paritySign
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
  simp only [ha, hb, hab, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
  (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.mul, Q.eq]; decide)

theorem paritySign_sub (a b : Nat) (h : a ≤ b) :
    paritySign a * paritySign b ≈ paritySign (b - a) := by
  have he : b = a + (b - a) := by omega
  have h1 := paritySign_mul a (b - a)
  have h2 : paritySign a * paritySign a ≈ Q.one := by
    unfold paritySign
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    simp only [ha, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
    (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.mul, Q.eq]; decide)
  rw [← he] at h1
  have h3 := Q.mul_eq_mul (Q.eq_refl (paritySign a)) h1
  exact Q.eq_trans h3.symm (Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.eq_trans (Q.mul_eq_mul h2 (Q.eq_refl _)) (Q.one_mul _)))

theorem paritySign_sq (a : Nat) : paritySign a * paritySign a ≈ Q.one := by
  unfold paritySign
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  simp only [ha, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
  (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.mul, Q.eq]; decide)

/-- Exact `revPerm` Fourier symmetry (ZERO error!):
    - `C_m^+(rev π) ≈ C_m^+(π)` and `S_m^+(rev π) ≈ -S_m^+(π)`.
    - With `c' = (c + oddPos π n) % 2`, `G_m^-(rev π).re ≈ G_m^-(π).re` and `G_m^-(rev π).im ≈ -G_m^-(π).im`! -/
theorem revPerm_zeta_conj (z_half : QC) (n m : Nat) (π : Nat → Nat) (j : Nat) (hj : j ≤ n) :
    zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j) ≈c
      conj (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 (n - j))) := by
  have hT := rangeSum_rev_full π n
  have hP : rangeSum (revPerm n π) 0 j = rangeSum π 0 n - rangeSum π 0 (n - j) := by
    have h1 := rangeSum_rev π n 0 j (by omega)
    have h2 := rangeSum_add π 0 (n - j) j
    have e1 : n - 0 - j = n - j := by omega
    have e2 : n - j + j = n := by omega
    rw [e1] at h1; rw [e2] at h2; simp only [Nat.zero_add] at h2; omega
  have hle : rangeSum π 0 (n - j) ≤ rangeSum π 0 n := by
    have h2 := rangeSum_add π 0 (n - j) j
    have e2 : n - j + j = n := by omega
    rw [e2] at h2; omega
  unfold zetaPhase
  rw [hT, hP]
  have he : (m : Int) * (2 * ((rangeSum π 0 n - rangeSum π 0 (n - j) : Nat) : Int) - (rangeSum π 0 n : Int)) =
      -((m : Int) * (2 * (rangeSum π 0 (n - j) : Int) - (rangeSum π 0 n : Int))) := by
    have hsub : ((rangeSum π 0 n - rangeSum π 0 (n - j) : Nat) : Int) =
        (rangeSum π 0 n : Int) - (rangeSum π 0 (n - j) : Int) := by omega
    rw [hsub]; grind
  rw [he]
  exact zpow_neg z_half _

theorem revPerm_fourier_plus (z_half : QC) (n m : Nat) (π : Nat → Nat) :
    Q.sumRange (fun j => (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).re) (n + 1) ≈
      Q.sumRange (fun j => (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).re) (n + 1) ∧
    Q.sumRange (fun j => (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≈
      -Q.sumRange (fun j => (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).im) (n + 1) := by
  let fre : Nat → Q := fun j => (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).re
  let fim : Nat → Q := fun j => (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).im
  constructor
  · have h1 : Q.sumRange (fun j => (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).re) (n + 1) ≈
        Q.sumRange (fun j => fre (n + 1 - 1 - j)) (n + 1) := by
      apply Q.sumRange_eq; intro j hj
      have hc := (revPerm_zeta_conj z_half n m π j (by omega)).1
      have e : n + 1 - 1 - j = n - j := by omega
      simp only [fre, e]; exact hc
    exact Q.eq_trans h1 (Q.sumRange_rev fre (n + 1))
  · have h1 : Q.sumRange (fun j => (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≈
        Q.sumRange (fun j => -fim (n + 1 - 1 - j)) (n + 1) := by
      apply Q.sumRange_eq; intro j hj
      have hc := (revPerm_zeta_conj z_half n m π j (by omega)).2
      have e : n + 1 - 1 - j = n - j := by omega
      simp only [fim, e]; exact hc
    exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_neg (fun j => fim (n + 1 - 1 - j)) (n + 1))
      (Q.neg_eq_neg (Q.sumRange_rev fim (n + 1))))

theorem revPerm_fourier_minus (z_half : QC) (n c m : Nat) (π : Nat → Nat) (hc : c < 2) :
    let c' := (c + oddPos π n) % 2
    Q.sumRange (fun j => paritySign (1 - c') * paritySign (rangeSum (revPerm n π) 0 j) *
        (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).re) (n + 1) ≈
      Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
        (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).re) (n + 1) ∧
    Q.sumRange (fun j => paritySign (1 - c') * paritySign (rangeSum (revPerm n π) 0 j) *
        (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≈
      -Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
        (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).im) (n + 1) := by
  intro c'
  let fre : Nat → Q := fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
    (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).re
  let fim : Nat → Q := fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
    (zetaPhase z_half (rangeSum π 0 n) m (rangeSum π 0 j)).im
  have hsign : ∀ j, j ≤ n →
      paritySign (1 - c') * paritySign (rangeSum (revPerm n π) 0 j) ≈
      paritySign (1 - c) * paritySign (rangeSum π 0 (n - j)) := by
    intro j hj
    have hp1 := pre_parity_gen (revPerm n π) j
    have hp2 := pre_parity_gen π (n - j)
    have hrev := oddPos_rev n π j hj
    have hmod : (1 - c' + rangeSum (revPerm n π) 0 j) % 2 = (1 - c + rangeSum π 0 (n - j)) % 2 := by
      simp only [c']; omega
    have hL := paritySign_mul (1 - c') (rangeSum (revPerm n π) 0 j)
    have hR := paritySign_mul (1 - c) (rangeSum π 0 (n - j))
    have hmid : paritySign (1 - c' + rangeSum (revPerm n π) 0 j) ≈
        paritySign (1 - c + rangeSum π 0 (n - j)) := by
      unfold paritySign; rw [hmod]; exact Q.eq_refl _
    exact Q.eq_trans hL (Q.eq_trans hmid hR.symm)
  constructor
  · have h1 : Q.sumRange (fun j => paritySign (1 - c') * paritySign (rangeSum (revPerm n π) 0 j) *
        (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).re) (n + 1) ≈
      Q.sumRange (fun j => fre (n + 1 - 1 - j)) (n + 1) := by
      apply Q.sumRange_eq; intro j hj
      have e : n + 1 - 1 - j = n - j := by omega
      simp only [fre, e]
      exact Q.mul_eq_mul (hsign j (by omega)) (revPerm_zeta_conj z_half n m π j (by omega)).1
    exact Q.eq_trans h1 (Q.sumRange_rev fre (n + 1))
  · have h1 : Q.sumRange (fun j => paritySign (1 - c') * paritySign (rangeSum (revPerm n π) 0 j) *
        (zetaPhase z_half (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 j)).im) (n + 1) ≈
      Q.sumRange (fun j => -fim (n + 1 - 1 - j)) (n + 1) := by
      apply Q.sumRange_eq; intro j hj
      have e : n + 1 - 1 - j = n - j := by omega
      simp only [fim, e]
      have hm := Q.mul_eq_mul (hsign j (by omega)) (revPerm_zeta_conj z_half n m π j (by omega)).2
      exact Q.eq_trans hm (Q.mul_neg _ _)
    exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_neg (fun j => fim (n + 1 - 1 - j)) (n + 1))
      (Q.neg_eq_neg (Q.sumRange_rev fim (n + 1))))

/-! ### 4.5 Exact `5:3` (`FixedParity`) Odd-Pair Cancellation for ALL `n` and BOTH `c ∈ {0, 1}` -/

/-- Step-shift bound on `zetaPhase` when `z_half = psi t_half` (`t_half ≥ 0`):
    `|Re(ζ(k + d) - ζ(k))| ≤ 4 * m * d * t_half` and `|Im(ζ(k + d) - ζ(k))| ≤ 4 * m * d * t_half`. -/
theorem zetaPhase_shift_bound (t_half : Q) (ht : Q.zero ≤q t_half) (T m k d : Nat) :
    let zh := psi t_half
    Q.abs ((zetaPhase zh T m (k + d)).re - (zetaPhase zh T m k).re) ≤q Q.ofNat (4 * m * d) * t_half ∧
    Q.abs ((zetaPhase zh T m (k + d)).im - (zetaPhase zh T m k).im) ≤q Q.ofNat (4 * m * d) * t_half := by
  intro zh
  have hu : normSq zh ≈ Q.one := normSq_psi t_half
  have h1 : zetaPhase zh T m (k + d) ≈c zetaPhase zh T m k * pow zh (2 * m * d) := by
    unfold zetaPhase
    have he : (m : Int) * (2 * ((k + d : Nat) : Int) - (T : Int)) =
        (m : Int) * (2 * (k : Int) - (T : Int)) + ((2 * m * d : Nat) : Int) := by push_cast; grind
    rw [he]
    exact zpow_add zh hu _ _
  have hdiff : zetaPhase zh T m (k + d) - zetaPhase zh T m k ≈c
      zetaPhase zh T m k * (pow zh (2 * m * d) - QC.one) := by
    have ha : zetaPhase zh T m (k + d) - zetaPhase zh T m k ≈c
        zetaPhase zh T m k * pow zh (2 * m * d) - zetaPhase zh T m k * QC.one :=
      ⟨Q.sub_eq_sub h1.1 (QC.mul_one _).1.symm, Q.sub_eq_sub h1.2 (QC.mul_one _).2.symm⟩
    have hb : zetaPhase zh T m k * pow zh (2 * m * d) - zetaPhase zh T m k * QC.one ≈c
        zetaPhase zh T m k * (pow zh (2 * m * d) - QC.one) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.sub_def, QC.mul_def, QC.sub, QC.mul, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
    exact eq_trans ha hb
  have hpsi0 : psi Q.zero ≈c QC.one := by
    constructor <;> (simp only [psi, QC.one, Q.zero, Q.one, Q.ofInt, Q.eq]; decide)
  have hzh_one : normSq (zh - QC.one) ≤q Q.ofInt 4 * (t_half * t_half) := by
    have hsp : zh - QC.one ≈c psi t_half - psi Q.zero :=
      ⟨Q.sub_eq_sub (Q.eq_refl _) hpsi0.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpsi0.2.symm⟩
    have hsub : (t_half - Q.zero) * (t_half - Q.zero) ≈ t_half * t_half := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg, Q.mul]; grind
    exact Q.le_of_eq_of_le (normSq_eq hsp)
      (Q.le_of_le_of_eq (psi_diff_normSq Q.zero t_half) (Q.mul_eq_mul (Q.eq_refl _) hsub))
  have hpow1 : pow QC.one (2 * m * d) ≈c QC.one := by
    clear h1 hdiff hpsi0 hzh_one
    induction (2 * m * d) with
    | zero => exact eq_refl QC.one
    | succ r ih => simp only [pow]; exact eq_trans (mul_eq_mul ih (eq_refl QC.one)) (QC.mul_one QC.one)
  have hpow_diff : normSq (pow zh (2 * m * d) - QC.one) ≤q
      (Q.ofNat (4 * m * d) * t_half) * (Q.ofNat (4 * m * d) * t_half) := by
    have hsp : pow zh (2 * m * d) - QC.one ≈c pow zh (2 * m * d) - pow QC.one (2 * m * d) :=
      ⟨Q.sub_eq_sub (Q.eq_refl _) hpow1.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpow1.2.symm⟩
    have hone_u : normSq QC.one ≈ Q.one := normSq_pow zh hu 0
    have hp := pow_diff_normSq zh QC.one hu hone_u (2 * m * d)
    have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hsp) hp)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hzh_one)
    have hfac : Q.ofNat (2 * m * d * (2 * m * d)) * (Q.ofInt 4 * (t_half * t_half)) ≈
        (Q.ofNat (4 * m * d) * t_half) * (Q.ofNat (4 * m * d) * t_half) := by
      simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
    exact Q.le_of_le_of_eq hle hfac
  have hnorm : normSq (zetaPhase zh T m (k + d) - zetaPhase zh T m k) ≤q
      (Q.ofNat (4 * m * d) * t_half) * (Q.ofNat (4 * m * d) * t_half) := by
    have h2 := Q.eq_trans (normSq_eq hdiff) (normSq_mul _ _)
    have h3 := Q.eq_trans h2 (Q.eq_trans (Q.mul_eq_mul (normSq_zetaPhase zh hu T m k) (Q.eq_refl _)) (Q.one_mul _))
    exact Q.le_of_eq_of_le h3 hpow_diff
  have hnn : Q.zero ≤q Q.ofNat (4 * m * d) * t_half :=
    Q.le_of_eq_of_le (Q.zero_mul t_half).symm
      (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  exact ⟨qc_abs_re_le _ _ hnn hnorm, qc_abs_im_le _ _ hnn hnorm⟩

/-- **Exact `5:3` Odd-Pair Cancellation Theorem (ALL `n`, BOTH `c ∈ {0, 1}`):**
    For any `FixedParity` permutation `π` (`c < 2`, evens sit at `oddPos % 2 = 1 - c`),
    letting `G_m^-(π) = s_c ∑_{j=0}^n (-1)^{P(j)} ζ_m(P(j))` and `F_m^E(π) = ∑_{i < n, π(i) even} ζ_m(P(i))`:
      `|G_m^-(π).re - F_m^E(π).re| ≤ 2 + 4 * m * T * t_half`
      `|G_m^-(π).im - F_m^E(π).im| ≤ 2 + 4 * m * T * t_half`. -/
theorem fixed_parity_odd_cancel (t_half : Q) (ht : Q.zero ≤q t_half) (n c m : Nat) (π : Nat → Nat)
    (hc : c < 2) (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    let zh := psi t_half
    let T := rangeSum π 0 n
    let Gm_re := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
    let Gm_im := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
    let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
    let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
    Q.abs (Gm_re - FE_re) ≤q Q.ofInt 2 + Q.ofNat (4 * m * T) * t_half ∧
    Q.abs (Gm_im - FE_im) ≤q Q.ofInt 2 + Q.ofNat (4 * m * T) * t_half := by
  intro zh T Gm_re Gm_im FE_re FE_im
  have hu : normSq zh ≈ Q.one := normSq_psi t_half
  -- Generic coordinate proof for f = (·).re or (·).im (each satisfies |f(ζ)| ≤ 1 and |f(ζ(k+d)) - f(ζ(k))| ≤ 4 m d t_half)!
  have hcoord : ∀ (coord : QC → Q),
      (∀ z, normSq z ≈ Q.one → Q.abs (coord z) ≤q Q.one) →
      (∀ k d, Q.abs (coord (zetaPhase zh T m (k + d)) - coord (zetaPhase zh T m k)) ≤q Q.ofNat (4 * m * d) * t_half) →
      Q.abs (Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j))) (n + 1) -
             Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n) ≤q
        Q.ofInt 2 + Q.ofNat (4 * m * T) * t_half := by
    intro coord hbdd hsh
    -- Telescoping invariant Δ(j) = ∑_{i < j} (s_c (-1)^{P(i)} - 1_{π(i) even}) coord(ζ(P(i))) + pending(j)
    -- where pending(j) = if P(j) % 2 = c then -coord(ζ(P(j))) else 0!
    let pend : Nat → Q := fun j =>
      if rangeSum π 0 j % 2 = c then -coord (zetaPhase zh T m (rangeSum π 0 j)) else Q.zero
    let Δ : Nat → Q := fun j =>
      Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j -
      Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j +
      pend j
    have hstep : ∀ j, j ≤ n → Q.abs (Δ j - Δ 0) ≤q Q.ofNat (4 * m * rangeSum π 0 j) * t_half := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0 : Δ 0 - Δ 0 ≈ Q.zero := Q.sub_self _
        have habs0 : Q.abs (Δ 0 - Δ 0) ≈ Q.zero := Q.eq_trans (Q.abs_eq_of_eq h0) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)
        have hr0 : Q.ofNat (4 * m * rangeSum π 0 0) * t_half ≈ Q.zero := by
          simp only [rangeSum, Nat.mul_zero]; exact Q.zero_mul _
        exact Q.le_of_eq (Q.eq_trans habs0 hr0.symm)
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        -- Check Δ(j + 1) - Δ(j) across the 3 parity cases!
        have hdiff_step : Q.abs (Δ (j + 1) - Δ j) ≤q Q.ofNat (4 * m * π j) * t_half := by
          have hPsucc : rangeSum π 0 (j + 1) = rangeSum π 0 j + π j := by simp [rangeSum]
          have hpar := pre_parity_gen π j
          rcases Nat.mod_two_eq_zero_or_one (π j) with hev | hodd
          · -- Case 1: π(j) even ⇒ P(j) % 2 = 1 - c, P(j+1) % 2 = 1 - c ⇒ Δ(j+1) - Δ(j) ≈ 0!
            have hPj : rangeSum π 0 j % 2 = 1 - c := by rw [hpar]; exact hfix j (by omega) hev
            have hPj1 : rangeSum π 0 (j + 1) % 2 = 1 - c := by omega
            have hne1 : rangeSum π 0 j % 2 ≠ c := by omega
            have hne2 : rangeSum π 0 (j + 1) % 2 ≠ c := by omega
            have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ Q.one := by
              rw [show paritySign (rangeSum π 0 j) = paritySign (1 - c) by unfold paritySign; rw [hPj]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
              exact paritySign_sq (1 - c)
            have hzero : Δ (j + 1) - Δ j ≈ Q.zero := by
              simp only [Δ, pend, Q.sumRange, hev, ↓reduceIte, hne1, hne2]
              have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                  coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
              generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
              generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
              generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
              generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
              have hre : ((S1 + w) - (S2 + v) + Q.zero) - (S1 - S2 + Q.zero) ≈ w - v := by
                simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
              exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl v)) (Q.sub_self v))
            have hnn : Q.zero ≤q Q.ofNat (4 * m * π j) * t_half :=
              Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
            exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) hnn
          · -- Case 2 & 3: π(j) odd
            rcases (by omega : rangeSum π 0 j % 2 = c ∨ rangeSum π 0 j % 2 = 1 - c) with hPc | hP1c
            · -- Case 2: P(j) % 2 = c ⇒ P(j+1) % 2 = 1 - c ⇒ Δ(j+1) - Δ(j) ≈ 0!
              have hPj1 : rangeSum π 0 (j + 1) % 2 ≠ c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ -Q.one := by
                unfold paritySign; rw [hPc]
                rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                (simp only [show (1 - 0) % 2 = 1 by decide, show (1 - 1) % 2 = 0 by decide, ↓reduceIte, show 1 = 0 ↔ False by decide, Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
              have hzero : Δ (j + 1) - Δ j ≈ Q.zero := by
                simp only [Δ, pend, Q.sumRange, hodd, show 1 = 0 ↔ False by decide, ↓reduceIte, hPc, hPj1]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    -coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.eq_trans (Q.neg_mul Q.one _) (Q.neg_eq_neg (Q.one_mul _)))
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre : ((S1 + w) - (S2 + Q.zero) + Q.zero) - (S1 - S2 + -v) ≈ w - (-v) := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
                exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl (-v))) (Q.sub_self (-v)))
              have hnn : Q.zero ≤q Q.ofNat (4 * m * π j) * t_half :=
                Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
              exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) hnn
            · -- Case 3: P(j) % 2 = 1 - c ⇒ P(j+1) % 2 = c ⇒ Δ(j+1) - Δ(j) ≈ coord(ζ(P(j))) - coord(ζ(P(j) + π(j)))!
              have hne1 : rangeSum π 0 j % 2 ≠ c := by omega
              have hPj1 : rangeSum π 0 (j + 1) % 2 = c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ Q.one := by
                rw [show paritySign (rangeSum π 0 j) = paritySign (1 - c) by unfold paritySign; rw [hP1c]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
                exact paritySign_sq (1 - c)
              have hstep_eq : Δ (j + 1) - Δ j ≈
                  -(coord (zetaPhase zh T m (rangeSum π 0 j + π j)) - coord (zetaPhase zh T m (rangeSum π 0 j))) := by
                simp only [Δ, pend, Q.sumRange, hodd, show 1 = 0 ↔ False by decide, ↓reduceIte, hne1, hPj1]
                rw [hPsucc]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize coord (zetaPhase zh T m (rangeSum π 0 j + π j)) = v1
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre : ((S1 + w) - (S2 + Q.zero) + -v1) - (S1 - S2 + Q.zero) ≈ w - v1 := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
                have hre2 : v - v1 ≈ -(v1 - v) := by
                  simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.eq, Q.sub, Q.add, Q.neg]; grind
                exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl v1)) hre2)
              have habs_neg : ∀ x : Q, Q.abs (-x) ≈ Q.abs x := fun x => by
                simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]
              exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hstep_eq) (habs_neg _)) (hsh (rangeSum π 0 j) (π j))
        have htri : Δ (j + 1) - Δ 0 ≈ (Δ j - Δ 0) + (Δ (j + 1) - Δ j) := by
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        have hPsucc : rangeSum π 0 (j + 1) = rangeSum π 0 j + π j := by simp [rangeSum]
        have hrhs : Q.ofNat (4 * m * rangeSum π 0 j) * t_half + Q.ofNat (4 * m * π j) * t_half ≈
            Q.ofNat (4 * m * rangeSum π 0 (j + 1)) * t_half := by
          rw [hPsucc]
          simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.eq, Q.add, Q.mul]; push_cast; grind
        exact Q.le_of_eq_of_le (Q.abs_eq_of_eq htri)
          (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eq (Q.add_le_add ih' hdiff_step) hrhs))
    -- Now relate Δ(n) - Δ(0) to Gm - FE!
    -- Gm - FE = (Δ(n) - Δ(0)) + (pend(0) + (s_c (-1)^{P(n)} coord(ζ(P(n))) - pend(n)))
    have hpend0 : Q.abs (pend 0) ≤q Q.one := by
      simp only [pend]; split
      · have habs_neg : ∀ x : Q, Q.abs (-x) ≈ Q.abs x := fun x => by
          simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]
        exact Q.le_of_eq_of_le (habs_neg _) (hbdd _ (normSq_zetaPhase zh hu T m _))
      · simp only [Q.abs, Q.zero, Q.one, Q.ofInt, Q.le]; decide
    have hlast : Q.abs (paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - pend n) ≤q Q.one := by
      simp only [pend]
      rcases (by omega : rangeSum π 0 n % 2 = c ∨ rangeSum π 0 n % 2 = 1 - c) with hPc | hP1c
      · simp only [hPc, ↓reduceIte]
        have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 n) ≈ -Q.one := by
          unfold paritySign; rw [hPc]
          rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
          (simp only [show (1 - 0) % 2 = 1 by decide, show (1 - 1) % 2 = 0 by decide, ↓reduceIte, show 1 = 0 ↔ False by decide, Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
        have hzero : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) -
            -coord (zetaPhase zh T m (rangeSum π 0 n)) ≈ Q.zero := by
          have hm : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) ≈
              -coord (zetaPhase zh T m (rangeSum π 0 n)) :=
            Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.eq_trans (Q.neg_mul Q.one _) (Q.neg_eq_neg (Q.one_mul _)))
          exact Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl _)) (Q.sub_self _)
        have habs0 : Q.abs Q.zero ≈ Q.zero := by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide
        exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) habs0)
          (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; decide)
      · have hne : rangeSum π 0 n % 2 ≠ c := by omega
        simp only [hne, ↓reduceIte]
        have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 n) ≈ Q.one := by
          rw [show paritySign (rangeSum π 0 n) = paritySign (1 - c) by unfold paritySign; rw [hP1c]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
          exact paritySign_sq (1 - c)
        have heq : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - Q.zero ≈
            coord (zetaPhase zh T m (rangeSum π 0 n)) := by
          have hm : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) ≈
              coord (zetaPhase zh T m (rangeSum π 0 n)) :=
            Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
          have hz : ∀ x : Q, x - Q.zero ≈ x := fun x => by
            simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg]; grind
          exact Q.eq_trans (hz _) hm
        exact Q.le_of_eq_of_le (Q.abs_eq_of_eq heq) (hbdd _ (normSq_zetaPhase zh hu T m _))
    have hlink : Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j))) (n + 1) -
        Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n ≈
        (Δ n - Δ 0) + (pend 0 + (paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - pend n)) := by
      simp only [Δ, Q.sumRange]
      generalize Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j))) n = S1
      generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n = S2
      generalize paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) = L
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
    have h2 : Q.one + Q.one ≈ Q.ofInt 2 := by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide
    have hbd1 := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (hstep n (Nat.le_refl n))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eq (Q.add_le_add hpend0 hlast) h2)))
    exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hlink) (Q.le_of_le_of_eq hbd1 (Q.add_comm _ _))
  exact ⟨hcoord (fun z => z.re) unit_abs_re_le_one (fun k d => (zetaPhase_shift_bound t_half ht T m k d).1),
         hcoord (fun z => z.im) unit_abs_im_le_one (fun k d => (zetaPhase_shift_bound t_half ht T m k d).2)⟩

/-- Exact `m = 0` special case for `5:3`: `|s_c ∑_{j=0}^n (-1)^{P(j)} - #{i < n : π(i) even}| ≤ 2`! -/
theorem fixed_parity_m0_cancel (n c : Nat) (π : Nat → Nat) (hc : c < 2)
    (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    Q.abs (Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)) (n + 1) -
           Q.ofNat (sumTo (fun i => if π i % 2 = 0 then 1 else 0) n)) ≤q Q.ofInt 2 := by
  have h := (fixed_parity_odd_cancel Q.zero (Q.le_refl Q.zero) n c 0 π hc hfix).1
  have hz0 : ∀ k, (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 k).re ≈ Q.one := fun k => by
    unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.eq_refl _
  have hL : Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
      (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 j)).re) (n + 1) ≈
      Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)) (n + 1) := by
    apply Q.sumRange_eq; intro j _
    exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (hz0 _)) (Q.mul_one _)
  have hE : Q.sumRange (fun i => if π i % 2 = 0 then
      (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 i)).re else Q.zero) n ≈
      Q.ofNat (sumTo (fun i => if π i % 2 = 0 then 1 else 0) n) := by
    have h1 : Q.sumRange (fun i => if π i % 2 = 0 then
        (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 i)).re else Q.zero) n ≈
        Q.sumRange (fun i => Q.ofNat (if π i % 2 = 0 then 1 else 0)) n := by
      apply Q.sumRange_eq; intro i _
      split
      · exact hz0 _
      · exact Q.eq_refl Q.zero
    exact Q.eq_trans h1 (Q.sumRange_ofNat _ n)
  have hR : Q.ofInt 2 + Q.ofNat (4 * 0 * rangeSum π 0 n) * Q.zero ≈ Q.ofInt 2 := by
    simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.ofNat, Q.zero, Q.eq, Q.add, Q.mul]; grind
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hL.symm hE.symm)) (Q.le_of_le_of_eq h hR)

/-- Exact count of even entries in a permutation `π` of `{1..n}` is `n / 2`. -/
theorem perm_even_count (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    sumTo (fun i => if π i % 2 = 0 then 1 else 0) n = n / 2 := by
  have hodd_le := oddPos_le n π hp
  have hev_le : 2 * sumTo (fun i => if π i % 2 = 0 then 1 else 0) n ≤ n := by
    have hnd : (((List.range n).filter fun i => π i % 2 == 0).map π).Nodup :=
      nodup_map_on π _ (List.Nodup.sublist List.filter_sublist List.nodup_range) (fun a ha b hb e => by
        rw [List.mem_filter, List.mem_range] at ha hb; exact hp.2.1 a b ha.1 hb.1 e)
    have hle := length_le_of_nodup_subset (l₂ := evensUpTo n) hnd (by
      intro x hx
      rw [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_filter, List.mem_range] at hi
      have h1 := hp.1 i hi.1
      have h2 : π i % 2 = 0 := by simpa using hi.2
      exact mem_evensUpTo n (π i) h1.1 h1.2 h2)
    simp only [List.length_map, evensUpTo, List.length_range] at hle
    have hcnt : ((List.range n).filter fun i => π i % 2 == 0).length =
        sumTo (fun i => if π i % 2 = 0 then 1 else 0) n := by
      clear hle hnd hodd_le hp
      induction n with
      | zero => simp [sumTo]
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [sumTo, List.filter_cons, List.filter_nil]
        rcases Nat.mod_two_eq_zero_or_one (π k) with h | h <;> simp [h]
    omega
  have hsum : sumTo (fun i => if π i % 2 = 0 then 1 else 0) n + oddPos π n = n := by
    clear hodd_le hev_le hp
    induction n with
    | zero => simp [sumTo, oddPos]
    | succ k ih =>
      rw [oddPos_succ]; simp only [sumTo]
      rcases Nat.mod_two_eq_zero_or_one (π k) with h | h <;> simp [h] <;> omega
  omega

end FourierEngine

/-! ## Section 5: Finite-n Kantorovich Dual, Total-Variation Telescoping & Piecewise-Linear Hull Summation -/

section KantorovichEngine
open Q E34OE

/-! ### 5.1 Total-Variation Telescoping for `∑ π(i) φ(bin(P(i)))` -/

def binOf (H N k : Nat) : Nat := min (k / H) (N - 1)

theorem binOf_lt (H N k : Nat) (hN : 0 < N) : binOf H N k < N := by
  unfold binOf; omega

theorem binOf_mono (H N : Nat) {a b : Nat} (hab : a ≤ b) : binOf H N a ≤ binOf H N b := by
  unfold binOf
  have hdiv : a / H ≤ b / H := Nat.div_le_div_right hab
  omega

def totalVar (φ : Nat → Q) (N : Nat) : Q :=
  Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) (N - 1)

private theorem tv_diff_le (φ : Nat → Q) :
    ∀ a b : Nat, a ≤ b →
      φ a - φ b ≤q Q.sumRange (fun d => Q.abs (φ (a + d + 1) - φ (a + d))) (b - a) := by
  intro a b hab
  have hgen : ∀ d : Nat, φ a - φ (a + d) ≤q Q.sumRange (fun j => Q.abs (φ (a + j + 1) - φ (a + j))) d := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, Q.sumRange]
      exact Q.le_of_eq (Q.sub_self _)
    | succ d ih =>
      simp only [Q.sumRange]
      have hsp : φ a - φ (a + (d + 1)) ≈ (φ a - φ (a + d)) + (-(φ (a + d + 1) - φ (a + d))) := by
        have e : a + (d + 1) = a + d + 1 := by omega
        rw [e]; simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
      exact Q.le_of_eq_of_le hsp (Q.add_le_add ih (Q.neg_le_abs_self _))
  have h := hgen (b - a)
  have e : a + (b - a) = b := by omega
  rwa [e] at h

private theorem tv_slice_mono (φ : Nat → Q) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    Q.sumRange (fun d => Q.abs (φ (a + d + 1) - φ (a + d))) (b - a) ≤q
    Q.sumRange (fun d => Q.abs (φ (a + d + 1) - φ (a + d))) (c - a) := by
  have he : c - a = (b - a) + (c - b) := by omega
  rw [he]
  have hsp := Q.sumRange_split (fun d => Q.abs (φ (a + d + 1) - φ (a + d))) (b - a) (c - b)
  have hnn : Q.zero ≤q Q.sumRange (fun i => Q.abs (φ (a + (b - a + i) + 1) - φ (a + (b - a + i)))) (c - b) := by
    have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) (c - b) :=
      (Q.eq_trans (Q.sumRange_const Q.zero (c - b)) (Q.mul_zero _)).symm
    exact Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ (c - b) (fun _ _ => Q.abs_nonneg _))
  exact Q.le_of_eq_of_le (Q.add_zero _).symm (Q.le_of_le_of_eq (Q.add_le_add (Q.le_refl _) hnn) hsp.symm)

private theorem sumRange_bin_exact (φ : Nat → Q) (H N T : Nat) (hH : 0 < H) (hN : 0 < N) (hT : N * H ≤ T) :
    Q.sumRange (fun t => φ (binOf H N t)) T ≈
      Q.ofNat H * Q.sumRange φ N + Q.ofNat (T - N * H) * φ (N - 1) := by
  -- First show sumRange (t < k * H) φ (binOf H N t) ≈ H * sumRange φ k for all k ≤ N!
  have hbulk : ∀ k, k ≤ N → Q.sumRange (fun t => φ (binOf H N t)) (k * H) ≈ Q.ofNat H * Q.sumRange φ k := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.zero_mul, Q.sumRange]; exact (Q.mul_zero _).symm
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have he : (k + 1) * H = k * H + H := by rw [Nat.add_mul, Nat.one_mul]
      rw [he]
      have hsp := Q.sumRange_split (fun t => φ (binOf H N t)) (k * H) H
      have hcell : Q.sumRange (fun i => φ (binOf H N (k * H + i))) H ≈ Q.ofNat H * φ k := by
        have hconst : Q.sumRange (fun i => φ (binOf H N (k * H + i))) H ≈ Q.sumRange (fun _ => φ k) H := by
          apply Q.sumRange_eq; intro i hi
          have hdiv : (k * H + i) / H = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hi, Nat.zero_add]
          have hbin : binOf H N (k * H + i) = k := by unfold binOf; rw [hdiv]; omega
          rw [hbin]; exact Q.eq_refl _
        exact Q.eq_trans hconst (Q.sumRange_const (φ k) H)
      simp only [Q.sumRange]
      exact Q.eq_trans hsp (Q.eq_trans (Q.add_eq_add ih' hcell) (Q.left_distrib _ _ _).symm)
  have hsplit := Q.sumRange_split (fun t => φ (binOf H N t)) (N * H) (T - N * H)
  have heT : N * H + (T - N * H) = T := by omega
  rw [heT] at hsplit
  have htail : Q.sumRange (fun i => φ (binOf H N (N * H + i))) (T - N * H) ≈ Q.ofNat (T - N * H) * φ (N - 1) := by
    have hconst : Q.sumRange (fun i => φ (binOf H N (N * H + i))) (T - N * H) ≈ Q.sumRange (fun _ => φ (N - 1)) (T - N * H) := by
      apply Q.sumRange_eq; intro i _
      have hdiv : N ≤ (N * H + i) / H := by
        have hcomm : N * H + i = i + N * H := Nat.add_comm _ _
        rw [hcomm, Nat.add_mul_div_right _ _ hH]; exact Nat.le_add_left N (i / H)
      have hbin : binOf H N (N * H + i) = N - 1 := by unfold binOf; omega
      rw [hbin]; exact Q.eq_refl _
    exact Q.eq_trans hconst (Q.sumRange_const (φ (N - 1)) (T - N * H))
  exact Q.eq_trans hsplit (Q.add_eq_add (hbulk N (Nat.le_refl N)) htail)

/-- **Exact Finite-n Total-Variation Telescoping Bound:**
    For any `π` with `π i ≤ n`, `P(i) = rangeSum π 0 i`, `T = P(n) ≥ N * H`:
      `∑_{i < n} π(i) φ(bin(P i)) ≤ H ∑_{r < N} φ(r) + (T - N H) φ(N - 1) + n * totalVar φ N`. -/
theorem tv_potential_bound (n H N : Nat) (π : Nat → Nat) (φ : Nat → Q)
    (hH : 0 < H) (hN : 0 < N) (hbd : ∀ i, i < n → π i ≤ n)
    (hT : N * H ≤ rangeSum π 0 n) :
    Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H N (rangeSum π 0 i))) n ≤q
      Q.ofNat H * Q.sumRange φ N +
      Q.ofNat (rangeSum π 0 n - N * H) * φ (N - 1) +
      Q.ofNat n * totalVar φ N := by
  -- Prove by induction on m ≤ n:
  -- ∑_{i < m} π(i) φ(bin(P i)) ≤ ∑_{t < P m} φ(bin t) + n * ∑_{r < bin(P m)} |φ(r+1) - φ r|
  have hind : ∀ m, m ≤ n →
      Q.sumRange (fun i => Q.ofNat (π i) * φ (binOf H N (rangeSum π 0 i))) m ≤q
      Q.sumRange (fun t => φ (binOf H N t)) (rangeSum π 0 m) +
      Q.ofNat n * Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) (binOf H N (rangeSum π 0 m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hb0 : binOf H N (rangeSum π 0 0) = 0 := by
        simp only [rangeSum, binOf, Nat.zero_div]; omega
      rw [hb0]; simp only [rangeSum, Q.sumRange]
      have h0 : Q.zero + Q.ofNat n * Q.zero ≈ Q.zero :=
        Q.eq_trans (Q.zero_add _) (Q.mul_zero _)
      exact Q.le_of_eq h0.symm
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      let a := rangeSum π 0 m
      let b := rangeSum π 0 (m + 1)
      have hb_eq : b = a + π m := by simp [a, b, rangeSum]
      let ba := binOf H N a
      let bb := binOf H N b
      have hba_bb : ba ≤ bb := binOf_mono H N (by omega)
      -- Step difference: π m * φ ba - ∑_{t = a}^{b-1} φ(bin t) ≤ n * ∑_{r = ba}^{bb-1} |φ(r+1) - φ r|
      have hcell : Q.ofNat (π m) * φ ba ≤q
          Q.sumRange (fun j => φ (binOf H N (a + j))) (π m) +
          Q.ofNat n * Q.sumRange (fun d => Q.abs (φ (ba + d + 1) - φ (ba + d))) (bb - ba) := by
        let tv_step := Q.sumRange (fun d => Q.abs (φ (ba + d + 1) - φ (ba + d))) (bb - ba)
        have htv_nn : Q.zero ≤q tv_step := by
          have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) (bb - ba) :=
            (Q.eq_trans (Q.sumRange_const Q.zero (bb - ba)) (Q.mul_zero _)).symm
          exact Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ (bb - ba) (fun _ _ => Q.abs_nonneg _))
        have hpw : ∀ j, j < π m → φ ba ≤q φ (binOf H N (a + j)) + tv_step := by
          intro j hj
          have h1 : ba ≤ binOf H N (a + j) := binOf_mono H N (by omega)
          have h2 : binOf H N (a + j) ≤ bb := binOf_mono H N (by omega)
          have hd := Q.le_trans (tv_diff_le φ ba (binOf H N (a + j)) h1) (tv_slice_mono φ h1 h2)
          have hadd := Q.add_le_add (Q.le_refl (φ (binOf H N (a + j)))) hd
          have hL : φ ba ≈ φ (binOf H N (a + j)) + (φ ba - φ (binOf H N (a + j))) := by
            simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.eq, Q.sub, Q.add, Q.neg]; grind
          exact Q.le_of_eq_of_le hL hadd
        have hsum := Q.sumRange_add_le (fun _ => φ ba) (fun j => φ (binOf H N (a + j)) + tv_step) (π m) hpw
        have hL := Q.sumRange_const (φ ba) (π m)
        have hR := Q.eq_trans (Q.sumRange_add (fun j => φ (binOf H N (a + j))) (fun _ => tv_step) (π m))
          (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_const tv_step (π m)))
        have hπle : Q.ofNat (π m) ≤q Q.ofNat n := by
          have := hbd m (by omega); simp only [Q.ofNat, Q.le]; omega
        have hmul_le := Q.mul_le_mul_of_nonneg_right htv_nn hπle
        exact Q.le_of_eq_of_le hL.symm (Q.le_trans (Q.le_of_le_of_eq hsum hR) (Q.add_le_add (Q.le_refl _) hmul_le))
      -- Combine ih' + hcell using sumRange_split!
      have hsp1 : Q.sumRange (fun t => φ (binOf H N t)) b ≈
          Q.sumRange (fun t => φ (binOf H N t)) a + Q.sumRange (fun j => φ (binOf H N (a + j))) (π m) := by
        rw [hb_eq]; exact Q.sumRange_split (fun t => φ (binOf H N t)) a (π m)
      have hsp2 : Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) bb ≈
          Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) ba +
          Q.sumRange (fun d => Q.abs (φ (ba + d + 1) - φ (ba + d))) (bb - ba) := by
        have he : bb = ba + (bb - ba) := by omega
        conv => lhs; rw [he]
        exact Q.sumRange_split (fun r => Q.abs (φ (r + 1) - φ r)) ba (bb - ba)
      have hcomb := Q.add_le_add ih' hcell
      have hrearr :
          (Q.sumRange (fun t => φ (binOf H N t)) a + Q.ofNat n * Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) ba) +
          (Q.sumRange (fun j => φ (binOf H N (a + j))) (π m) + Q.ofNat n * Q.sumRange (fun d => Q.abs (φ (ba + d + 1) - φ (ba + d))) (bb - ba)) ≈
          Q.sumRange (fun t => φ (binOf H N t)) b + Q.ofNat n * Q.sumRange (fun r => Q.abs (φ (r + 1) - φ r)) bb := by
        have h1 : ∀ x1 y1 x2 y2 : Q, (x1 + Q.ofNat n * y1) + (x2 + Q.ofNat n * y2) ≈
            (x1 + x2) + Q.ofNat n * (y1 + y2) := fun x1 y1 x2 y2 => by
          simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul]; grind
        exact Q.eq_trans (h1 _ _ _ _) (Q.add_eq_add hsp1.symm (Q.mul_eq_mul (Q.eq_refl _) hsp2.symm))
      exact Q.le_of_le_of_eq hcomb hrearr
  have hn := hind n (Nat.le_refl n)
  have hbin_n : binOf H N (rangeSum π 0 n) = N - 1 := by
    have hdiv : N ≤ rangeSum π 0 n / H := by
      have := Nat.div_le_div_right (c := H) hT
      rwa [Nat.mul_div_cancel N hH] at this
    unfold binOf; omega
  rw [hbin_n] at hn
  have hex := sumRange_bin_exact φ H N (rangeSum π 0 n) hH hN hT
  exact Q.le_of_le_of_eq hn (Q.add_eq_add hex (Q.eq_refl _))

/-! ### 5.2 Piecewise-Linear Non-Increasing Convex Hull on `[0, 1]` -/

/-- A piecewise-linear function on `[0, 1]` specified by vertices `(x_k, y_k)`. -/
structure QHull where
  xs : Nat → Q
  ys : Nat → Q
  M : Nat
  hM : 0 < M
  hx0 : xs 0 ≈ Q.zero
  hxM : xs M ≈ Q.one
  hinc : ∀ k, k < M → xs k <q xs (k + 1)
  hdec : ∀ k, k < M → ys (k + 1) ≤q ys k
  hconv : ∀ k, k + 1 < M →
    (ys (k + 1) - ys k) * (xs (k + 2) - xs (k + 1)) ≤q (ys (k + 2) - ys (k + 1)) * (xs (k + 1) - xs k)

private theorem Q_eq_of_mul_eq_mul_pos {d a b : Q} (hd : 0 < d.p) (h : d * a ≈ d * b) : a ≈ b := by
  have hdq := Q.q_pos_int d
  simp only [Q.mul_def, Q.eq, Q.mul] at h ⊢
  have hm : (d.q : Int) * (d.p * (a.p * (b.q : Int))) = (d.q : Int) * (d.p * (b.p * (a.q : Int))) := by
    push_cast at h ⊢; grind
  exact Int.eq_of_mul_eq_mul_left (by omega) (Int.eq_of_mul_eq_mul_left (by omega) hm)

private theorem Q_le_of_mul_le_mul_pos {d a b : Q} (hd : 0 < d.p) (h : d * a ≤q d * b) : a ≤q b := by
  have hdq := Q.q_pos_int d
  simp only [Q.mul_def, Q.le, Q.mul] at h ⊢
  have hm : (d.q : Int) * (d.p * (a.p * (b.q : Int))) ≤ (d.q : Int) * (d.p * (b.p * (a.q : Int))) := by
    push_cast at h ⊢; grind
  exact Int.le_of_mul_le_mul_left (Int.le_of_mul_le_mul_left hm hdq) hd

theorem QHull.dx_pos (H : QHull) (k : Nat) (hk : k < H.M) : 0 < (H.xs (k + 1) - H.xs k).p := by
  have h := H.hinc k hk
  simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.lt, Q.sub, Q.add, Q.neg] at h ⊢
  rw [Int.neg_mul]; omega

/-- Linear interpolation on segment `k` (`x_k ≤ x ≤ x_{k+1}`). -/
def QHull.segVal (H : QHull) (k : Nat) (hk : k < H.M) (x : Q) : Q :=
  H.ys k + Q.divPos ((H.ys (k + 1) - H.ys k) * (x - H.xs k)) (H.xs (k + 1) - H.xs k) (H.dx_pos k hk)

/-- Exact cleared-denominator segment value identity:
    `(x_{k+1} - x_k) * segVal k x ≈ (x_{k+1} - x) * y_k + (x - x_k) * y_{k+1}`. -/
theorem QHull.segVal_mul_dx (H : QHull) (k : Nat) (hk : k < H.M) (x : Q) :
    (H.xs (k + 1) - H.xs k) * H.segVal k hk x ≈
      (H.xs (k + 1) - x) * H.ys k + (x - H.xs k) * H.ys (k + 1) := by
  unfold QHull.segVal
  have hdx_pos := H.dx_pos k hk
  have hinv := Q.mul_invPos (H.xs (k + 1) - H.xs k) hdx_pos
  have h1 : (H.xs (k + 1) - H.xs k) * Q.divPos ((H.ys (k + 1) - H.ys k) * (x - H.xs k)) (H.xs (k + 1) - H.xs k) hdx_pos ≈
      (H.ys (k + 1) - H.ys k) * (x - H.xs k) := by
    unfold Q.divPos
    have ha := Q.mul_assoc ((H.ys (k + 1) - H.ys k) * (x - H.xs k)) (Q.invPos (H.xs (k + 1) - H.xs k) hdx_pos) (H.xs (k + 1) - H.xs k)
    have hb := Q.mul_comm (H.xs (k + 1) - H.xs k) (((H.ys (k + 1) - H.ys k) * (x - H.xs k)) * Q.invPos (H.xs (k + 1) - H.xs k) hdx_pos)
    have hc := Q.mul_comm (Q.invPos (H.xs (k + 1) - H.xs k) hdx_pos) (H.xs (k + 1) - H.xs k)
    exact Q.eq_trans hb (Q.eq_trans ha (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans hc hinv)) (Q.mul_one _)))
  have h2 : (H.xs (k + 1) - H.xs k) * (H.ys k + Q.divPos ((H.ys (k + 1) - H.ys k) * (x - H.xs k)) (H.xs (k + 1) - H.xs k) hdx_pos) ≈
      (H.xs (k + 1) - H.xs k) * H.ys k + (H.ys (k + 1) - H.ys k) * (x - H.xs k) :=
    Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.eq_refl _) h1)
  have h3 : (H.xs (k + 1) - H.xs k) * H.ys k + (H.ys (k + 1) - H.ys k) * (x - H.xs k) ≈
      (H.xs (k + 1) - x) * H.ys k + (x - H.xs k) * H.ys (k + 1) := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
  exact Q.eq_trans h2 h3

theorem QHull.segVal_congr (H : QHull) (k : Nat) (hk : k < H.M) {x y : Q} (hxy : x ≈ y) :
    H.segVal k hk x ≈ H.segVal k hk y := by
  have hx := H.segVal_mul_dx k hk x
  have hy := H.segVal_mul_dx k hk y
  have hR : (H.xs (k + 1) - x) * H.ys k + (x - H.xs k) * H.ys (k + 1) ≈
      (H.xs (k + 1) - y) * H.ys k + (y - H.xs k) * H.ys (k + 1) :=
    Q.add_eq_add (Q.mul_eq_mul (Q.sub_eq_sub (Q.eq_refl _) hxy) (Q.eq_refl _))
      (Q.mul_eq_mul (Q.sub_eq_sub hxy (Q.eq_refl _)) (Q.eq_refl _))
  exact Q_eq_of_mul_eq_mul_pos (H.dx_pos k hk) (Q.eq_trans hx (Q.eq_trans hR hy.symm))

/-- Global evaluation `H.eval x` on `[0, 1]` by scanning segments `0..M-1`. -/
def QHull.evalAux (H : QHull) (x : Q) : (k : Nat) → k < H.M → Q
  | 0, h0 => H.segVal 0 h0 x
  | k + 1, hk =>
    if (H.xs (k + 1)).p * (x.q : Int) ≤ x.p * ((H.xs (k + 1)).q : Int) then
      H.segVal (k + 1) hk x
    else
      H.evalAux x k (by omega)

def QHull.eval (H : QHull) (x : Q) : Q :=
  H.evalAux x (H.M - 1) (by have := H.hM; omega)

/-- Exact slope monotonicity between ANY two segments `k1 ≤ k2 < H.M`! -/
theorem QHull.slope_mono (H : QHull) :
    ∀ k1 k2, k1 ≤ k2 → (hk2 : k2 < H.M) →
      (H.ys (k1 + 1) - H.ys k1) * (H.xs (k2 + 1) - H.xs k2) ≤q
      (H.ys (k2 + 1) - H.ys k2) * (H.xs (k1 + 1) - H.xs k1) := by
  intro k1 k2 hle hk2
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact Q.le_refl _
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; exact Q.le_refl _
    · have ih' := ih (by omega) (by omega)
      have hst := H.hconv k2 (by omega)
      have hd1 := H.dx_pos k1 (by omega)
      have hd2 := H.dx_pos k2 (by omega)
      have hd3 : 0 < (H.xs (k2 + 2) - H.xs (k2 + 1)).p := H.dx_pos (k2 + 1) hk2
      have hmul1 := Q.mul_le_mul_of_nonneg_right (by rw [Q.nonneg_iff]; omega : Q.zero ≤q H.xs (k2 + 2) - H.xs (k2 + 1)) ih'
      have hmul2 := Q.mul_le_mul_of_nonneg_right (by rw [Q.nonneg_iff]; omega : Q.zero ≤q H.xs (k1 + 1) - H.xs k1) hst
      have hmid : ((H.ys (k2 + 1) - H.ys k2) * (H.xs (k1 + 1) - H.xs k1)) * (H.xs (k2 + 2) - H.xs (k2 + 1)) ≈
          ((H.ys (k2 + 1) - H.ys k2) * (H.xs (k2 + 2) - H.xs (k2 + 1))) * (H.xs (k1 + 1) - H.xs k1) := by
        simp only [Q.mul_def, Q.eq, Q.mul]; grind
      have hchain := Q.le_trans (Q.le_of_le_of_eq hmul1 hmid) hmul2
      have hL : (H.xs (k2 + 1) - H.xs k2) * ((H.ys (k1 + 1) - H.ys k1) * (H.xs (k2 + 2) - H.xs (k2 + 1))) ≈
          ((H.ys (k1 + 1) - H.ys k1) * (H.xs (k2 + 1) - H.xs k2)) * (H.xs (k2 + 2) - H.xs (k2 + 1)) := by
        simp only [Q.mul_def, Q.eq, Q.mul]; grind
      have hR : ((H.ys (k2 + 2) - H.ys (k2 + 1)) * (H.xs (k2 + 1) - H.xs k2)) * (H.xs (k1 + 1) - H.xs k1) ≈
          (H.xs (k2 + 1) - H.xs k2) * ((H.ys (k2 + 2) - H.ys (k2 + 1)) * (H.xs (k1 + 1) - H.xs k1)) := by
        simp only [Q.mul_def, Q.eq, Q.mul]; grind
      exact Q_le_of_mul_le_mul_pos hd2 (Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hchain hR))

theorem QHull.xs_mono (H : QHull) : ∀ i j, i ≤ j → j ≤ H.M → H.xs i ≤q H.xs j := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact Q.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact Q.le_refl _
    · have hlt := H.hinc j (by omega)
      exact Q.le_trans (ih (by omega) (by omega)) (by simp only [Q.le, Q.lt] at hlt ⊢; omega)

/-- **Exact Supporting-Vertex Dominance Theorem (ZERO division, 3 integer checks per bin!):**
    For ANY affine line `L(x) = b + m * x`, if vertex `v ≤ H.M` satisfies:
    1. `v > 0 → (y_v - y_{v-1}) ≤ m * (x_v - x_{v-1})`
    2. `v < H.M → m * (x_{v+1} - x_v) ≤ (y_{v+1} - y_v)`
    3. `b + m * x_v ≤ y_v`
    then `b + m * x ≤ H.eval x` for EVERY `x ∈ [0, 1]`! -/
theorem QHull.dominates_line (H : QHull) (b m : Q) (v : Nat) (hv : v ≤ H.M)
    (hL : ∀ _hv0 : 0 < v, H.ys v - H.ys (v - 1) ≤q m * (H.xs v - H.xs (v - 1)))
    (hR : ∀ _hvM : v < H.M, m * (H.xs (v + 1) - H.xs v) ≤q H.ys (v + 1) - H.ys v)
    (hpt : b + m * H.xs v ≤q H.ys v) :
    ∀ x : Q, Q.zero ≤q x → x ≤q Q.one → b + m * x ≤q H.eval x := by
  -- First show that b + m * x_k ≤ y_k for EVERY vertex k ≤ H.M!
  have hverts : ∀ k, k ≤ H.M → b + m * H.xs k ≤q H.ys k := by
    intro k hk
    by_cases hkv : v ≤ k
    · -- Walk right from v to k: each step j ≥ v has m * dx_j ≤ dy_j!
      have hwalk : ∀ d, v + d ≤ H.M → b + m * H.xs (v + d) ≤q H.ys (v + d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hpt
        | succ d ih =>
          intro hd
          have ih' := ih (by omega)
          have hstep : m * (H.xs (v + d + 1) - H.xs (v + d)) ≤q H.ys (v + d + 1) - H.ys (v + d) := by
            have hvM : v < H.M := by omega
            have hsm := H.slope_mono v (v + d) (by omega) (by omega)
            have hr := hR hvM
            have hdv := H.dx_pos v hvM
            have hdj := H.dx_pos (v + d) (by omega)
            have h1 := Q.mul_le_mul_of_nonneg_right (by rw [Q.nonneg_iff]; omega : Q.zero ≤q H.xs (v + d + 1) - H.xs (v + d)) hr
            have h2 := Q.le_trans h1 hsm
            have hA : (H.xs (v + 1) - H.xs v) * (m * (H.xs (v + d + 1) - H.xs (v + d))) ≈
                (m * (H.xs (v + 1) - H.xs v)) * (H.xs (v + d + 1) - H.xs (v + d)) := by
              simp only [Q.mul_def, Q.eq, Q.mul]; grind
            have hB : (H.ys (v + d + 1) - H.ys (v + d)) * (H.xs (v + 1) - H.xs v) ≈
                (H.xs (v + 1) - H.xs v) * (H.ys (v + d + 1) - H.ys (v + d)) := Q.mul_comm _ _
            exact Q_le_of_mul_le_mul_pos hdv (Q.le_of_eq_of_le hA (Q.le_of_le_of_eq h2 hB))
          have hadd := Q.add_le_add ih' hstep
          have hL1 : (b + m * H.xs (v + d)) + m * (H.xs (v + d + 1) - H.xs (v + d)) ≈ b + m * H.xs (v + (d + 1)) := by
            have e : v + (d + 1) = v + d + 1 := by omega
            rw [e]; simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
          have hR1 : H.ys (v + d) + (H.ys (v + d + 1) - H.ys (v + d)) ≈ H.ys (v + (d + 1)) := by
            have e : v + (d + 1) = v + d + 1 := by omega
            rw [e]; simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
          exact Q.le_of_eq_of_le hL1.symm (Q.le_of_le_of_eq hadd hR1)
      have h := hwalk (k - v) (by omega)
      have e : v + (k - v) = k := by omega
      rwa [e] at h
    · -- Walk left from v to k: each step j < v has dy_j ≤ m * dx_j!
      have hwalk : ∀ d, d ≤ v → b + m * H.xs (v - d) ≤q H.ys (v - d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hpt
        | succ d ih =>
          intro hd
          have ih' := ih (by omega)
          have hstep : H.ys (v - d) - H.ys (v - (d + 1)) ≤q m * (H.xs (v - d) - H.xs (v - (d + 1))) := by
            have hv0 : 0 < v := by omega
            have hl := hL hv0
            have hsm := H.slope_mono (v - (d + 1)) (v - 1) (by omega) (by omega)
            have e1 : v - (d + 1) + 1 = v - d := by omega
            have e2 : v - 1 + 1 = v := by omega
            have hdv := H.dx_pos (v - 1) (by omega)
            have hdj := H.dx_pos (v - (d + 1)) (by omega)
            rw [e1, e2] at hsm
            rw [e2] at hdv
            rw [e1] at hdj
            have h1 := Q.mul_le_mul_of_nonneg_right (by rw [Q.nonneg_iff]; omega : Q.zero ≤q H.xs (v - d) - H.xs (v - (d + 1))) hl
            have h2 := Q.le_trans hsm h1
            have hA : (H.xs v - H.xs (v - 1)) * (H.ys (v - d) - H.ys (v - (d + 1))) ≈
                (H.ys (v - d) - H.ys (v - (d + 1))) * (H.xs v - H.xs (v - 1)) := Q.mul_comm _ _
            have hB : (m * (H.xs v - H.xs (v - 1))) * (H.xs (v - d) - H.xs (v - (d + 1))) ≈
                (H.xs v - H.xs (v - 1)) * (m * (H.xs (v - d) - H.xs (v - (d + 1)))) := by
              simp only [Q.mul_def, Q.eq, Q.mul]; grind
            exact Q_le_of_mul_le_mul_pos hdv (Q.le_of_eq_of_le hA (Q.le_of_le_of_eq h2 hB))
          have hsub := Q.sub_le_sub ih' hstep
          have hL1 : (b + m * H.xs (v - d)) - m * (H.xs (v - d) - H.xs (v - (d + 1))) ≈ b + m * H.xs (v - (d + 1)) := by
            simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
          have hR1 : H.ys (v - d) - (H.ys (v - d) - H.ys (v - (d + 1))) ≈ H.ys (v - (d + 1)) := by
            simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
          exact Q.le_of_eq_of_le hL1.symm (Q.le_of_le_of_eq hsub hR1)
      have h := hwalk (v - k) (by omega)
      have e : v - (v - k) = k := by omega
      rwa [e] at h
  -- On every segment k containing x ∈ [x_k, x_{k+1}], linear interpolation of endpoints proves b + m * x ≤ segVal k x!
  intro x hx0 hx1
  have hseg : ∀ (k : Nat) (hk : k < H.M), H.xs 0 ≤q x → x ≤q H.xs (k + 1) → b + m * x ≤q H.evalAux x k hk := by
    intro k
    induction k with
    | zero =>
      intro h0 hlo hhi
      simp only [QHull.evalAux]
      have h0v := hverts 0 (by omega)
      have h1v := hverts 1 (by omega)
      have hwa : Q.zero ≤q H.xs 1 - x := Q.le_of_eq_of_le (Q.sub_self x).symm (Q.sub_le_sub hhi (Q.le_refl x))
      have hwb : Q.zero ≤q x - H.xs 0 := Q.le_of_eq_of_le (Q.sub_self (H.xs 0)).symm (Q.sub_le_sub hlo (Q.le_refl _))
      have hcomb := Q.add_le_add (Q.mul_le_mul_of_nonneg_left hwa h0v) (Q.mul_le_mul_of_nonneg_left hwb h1v)
      have hL1 : (H.xs 1 - H.xs 0) * (b + m * x) ≈
          (H.xs 1 - x) * (b + m * H.xs 0) + (x - H.xs 0) * (b + m * H.xs 1) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
      have hR1 := H.segVal_mul_dx 0 h0 x
      exact Q_le_of_mul_le_mul_pos (H.dx_pos 0 h0) (Q.le_of_eq_of_le hL1 (Q.le_of_le_of_eq hcomb hR1.symm))
    | succ k ih =>
      intro hk hlo hhi
      simp only [QHull.evalAux]
      split
      · rename_i hge
        have hlo' : H.xs (k + 1) ≤q x := hge
        have h0v := hverts (k + 1) (by omega)
        have h1v := hverts (k + 2) (by omega)
        have hwa : Q.zero ≤q H.xs (k + 2) - x := Q.le_of_eq_of_le (Q.sub_self x).symm (Q.sub_le_sub hhi (Q.le_refl x))
        have hwb : Q.zero ≤q x - H.xs (k + 1) := Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hlo' (Q.le_refl _))
        have hcomb := Q.add_le_add (Q.mul_le_mul_of_nonneg_left hwa h0v) (Q.mul_le_mul_of_nonneg_left hwb h1v)
        have hL1 : (H.xs (k + 2) - H.xs (k + 1)) * (b + m * x) ≈
            (H.xs (k + 2) - x) * (b + m * H.xs (k + 1)) + (x - H.xs (k + 1)) * (b + m * H.xs (k + 2)) := by
          simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
        have hR1 := H.segVal_mul_dx (k + 1) hk x
        exact Q_le_of_mul_le_mul_pos (H.dx_pos (k + 1) hk) (Q.le_of_eq_of_le hL1 (Q.le_of_le_of_eq hcomb hR1.symm))
      · rename_i hlt
        have hhi' : x ≤q H.xs (k + 1) := by simp only [Q.le]; omega
        exact ih (by omega) hlo hhi'
  have heM : H.M - 1 + 1 = H.M := by have := H.hM; omega
  apply hseg (H.M - 1) (by have := H.hM; omega) (Q.le_of_eq_of_le H.hx0 hx0)
  rw [heM]; exact Q.le_of_le_of_eq hx1 H.hxM.symm

/-- Exact `2 * Area(H)` on `[0, 1]`: `∑_{k < M} (y_k + y_{k+1}) * (x_{k+1} - x_k)`. -/
def QHull.twoArea (H : QHull) : Q :=
  Q.sumRange (fun k => (H.ys k + H.ys (k + 1)) * (H.xs (k + 1) - H.xs k)) H.M

/-- Exact clipped `2 * Area(H)` on `[u, v] ⊆ [0, 1]`! -/
def QHull.segTwoAreaOn (H : QHull) (k : Nat) (hk : k < H.M) (u v : Q) : Q :=
  let p := if (H.xs k).p * (u.q : Int) ≤ u.p * ((H.xs k).q : Int) then u else H.xs k
  let q := if (H.xs (k + 1)).p * (v.q : Int) ≤ v.p * ((H.xs (k + 1)).q : Int) then H.xs (k + 1) else v
  if p.p * (q.q : Int) ≤ q.p * (p.q : Int) then
    (H.segVal k hk p + H.segVal k hk q) * (q - p)
  else Q.zero

def QHull.twoAreaOn (H : QHull) (u v : Q) : Q :=
  Q.sumRange (fun k => if hk : k < H.M then H.segTwoAreaOn k hk u v else Q.zero) H.M

theorem QHull.segVal_mono (H : QHull) (k : Nat) (hk : k < H.M) {a b : Q} (hab : a ≤q b) :
    H.segVal k hk b ≤q H.segVal k hk a := by
  have hdy : H.ys (k + 1) ≤q H.ys k := H.hdec k hk
  have hdiff : ((H.xs (k + 1) - H.xs k) * H.segVal k hk a) - ((H.xs (k + 1) - H.xs k) * H.segVal k hk b) ≈
      (H.ys k - H.ys (k + 1)) * (b - a) := by
    have ha := H.segVal_mul_dx k hk a
    have hb := H.segVal_mul_dx k hk b
    have hsub := Q.sub_eq_sub ha hb
    have hre : ((H.xs (k + 1) - a) * H.ys k + (a - H.xs k) * H.ys (k + 1)) -
        ((H.xs (k + 1) - b) * H.ys k + (b - H.xs k) * H.ys (k + 1)) ≈
        (H.ys k - H.ys (k + 1)) * (b - a) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    exact Q.eq_trans hsub hre
  have hnn : Q.zero ≤q (H.ys k - H.ys (k + 1)) * (b - a) := by
    have h1 : Q.zero ≤q H.ys k - H.ys (k + 1) := Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hdy (Q.le_refl _))
    have h2 : Q.zero ≤q b - a := Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hab (Q.le_refl _))
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right h2 h1)
  have hle := Q.le_of_le_of_eq hnn hdiff.symm
  have hadd := Q.add_le_add hle (Q.le_refl ((H.xs (k + 1) - H.xs k) * H.segVal k hk b))
  have hL : (H.xs (k + 1) - H.xs k) * H.segVal k hk b ≈ Q.zero + (H.xs (k + 1) - H.xs k) * H.segVal k hk b := (Q.zero_add _).symm
  have hR : ((H.xs (k + 1) - H.xs k) * H.segVal k hk a - (H.xs (k + 1) - H.xs k) * H.segVal k hk b) +
      (H.xs (k + 1) - H.xs k) * H.segVal k hk b ≈ (H.xs (k + 1) - H.xs k) * H.segVal k hk a := by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.eq, Q.sub, Q.add, Q.neg]; grind
  exact Q_le_of_mul_le_mul_pos (H.dx_pos k hk) (Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hadd hR))

theorem QHull.segVal_endpoints (H : QHull) (k : Nat) (hk : k < H.M) :
    H.segVal k hk (H.xs k) ≈ H.ys k ∧ H.segVal k hk (H.xs (k + 1)) ≈ H.ys (k + 1) := by
  constructor
  · have h := H.segVal_mul_dx k hk (H.xs k)
    have hR : (H.xs (k + 1) - H.xs k) * H.ys k + (H.xs k - H.xs k) * H.ys (k + 1) ≈ (H.xs (k + 1) - H.xs k) * H.ys k := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    exact Q_eq_of_mul_eq_mul_pos (H.dx_pos k hk) (Q.eq_trans h hR)
  · have h := H.segVal_mul_dx k hk (H.xs (k + 1))
    have hR : (H.xs (k + 1) - H.xs (k + 1)) * H.ys k + (H.xs (k + 1) - H.xs k) * H.ys (k + 1) ≈ (H.xs (k + 1) - H.xs k) * H.ys (k + 1) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    exact Q_eq_of_mul_eq_mul_pos (H.dx_pos k hk) (Q.eq_trans h hR)

theorem QHull.eval_mono (H : QHull) {a b : Q} (ha0 : Q.zero ≤q a) (hab : a ≤q b) (hb1 : b ≤q Q.one) :
    H.eval b ≤q H.eval a := by
  have hgen : ∀ (k : Nat) (hk : k < H.M) (x y : Q),
      H.xs 0 ≤q x → x ≤q y → y ≤q H.xs (k + 1) → H.evalAux y k hk ≤q H.evalAux x k hk := by
    intro k
    induction k with
    | zero =>
      intro h0 x y _ hxy _; exact H.segVal_mono 0 h0 hxy
    | succ k ih =>
      intro hk x y hx0 hxy hy1
      simp only [QHull.evalAux]
      split <;> split
      · exact H.segVal_mono (k + 1) hk hxy
      · rename_i hyge hxlt
        have hy_le : H.segVal (k + 1) hk y ≤q H.ys (k + 1) :=
          Q.le_of_le_of_eq (H.segVal_mono (k + 1) hk hyge) (H.segVal_endpoints (k + 1) hk).1
        have hx_le : x ≤q H.xs (k + 1) := by simp only [Q.le]; omega
        have hmid := ih (by omega) x (H.xs (k + 1)) hx0 hx_le (Q.le_refl _)
        have hval_k : H.evalAux (H.xs (k + 1)) k (by omega) ≈ H.ys (k + 1) := by
          cases k with
          | zero => exact (H.segVal_endpoints 0 (by omega)).2
          | succ k' =>
            simp only [QHull.evalAux]
            have hge : (H.xs (k' + 1)).p * ((H.xs (k' + 2)).q : Int) ≤ (H.xs (k' + 2)).p * ((H.xs (k' + 1)).q : Int) := by
              have h := H.hinc (k' + 1) (by omega)
              have e : k' + 1 + 1 = k' + 2 := by omega
              rw [e] at h; simp only [Q.lt] at h; omega
            rw [ite_eq_left hge]
            exact (H.segVal_endpoints (k' + 1) (by omega)).2
        exact Q.le_trans hy_le (Q.le_of_eq_of_le hval_k.symm hmid)
      · rename_i hylt hxge
        have hle1 : H.xs (k + 1) ≤q x := hxge
        have hle2 := Q.le_trans hle1 hxy
        exact absurd hle2 hylt
      · rename_i hylt _
        have hy_le : y ≤q H.xs (k + 1) := by simp only [Q.le]; omega
        exact ih (by omega) x y hx0 hxy hy_le
  have heM : H.M - 1 + 1 = H.M := by have := H.hM; omega
  apply hgen (H.M - 1) (by have := H.hM; omega) a b (Q.le_of_eq_of_le H.hx0 ha0) hab
  rw [heM]; exact Q.le_of_le_of_eq hb1 H.hxM.symm

/-- Exact `2 * (v - u) * H.eval v ≤ H.twoAreaOn u v` for any `0 ≤ u ≤ v ≤ 1`! -/
theorem QHull.rect_le_twoAreaOn (H : QHull) (u v : Q) (hu0 : Q.zero ≤q u) (huv : u ≤q v) (hv1 : v ≤q Q.one) :
    Q.ofInt 2 * (v - u) * H.eval v ≤q H.twoAreaOn u v := by
  have heval_le_seg : ∀ (k : Nat) (hk : k < H.M) (q : Q),
      H.xs k ≤q q → q ≤q H.xs (k + 1) → q ≤q v → H.eval v ≤q H.segVal k hk q := by
    intro k hk q hkq hqk1 hqv
    have h1 := H.eval_mono (Q.le_trans (Q.le_of_eq H.hx0.symm) (Q.le_trans (H.xs_mono 0 k (Nat.zero_le k) (by omega)) hkq)) hqv hv1
    have hq_eq : ∀ (j : Nat) (hj : j < H.M), k ≤ j → H.evalAux q j hj ≈ H.segVal k hk q := by
      intro j
      induction j with
      | zero =>
        intro hj hkj
        have hk0 : k = 0 := by omega
        subst hk0; exact Q.eq_refl _
      | succ j ih =>
        intro hj hkj
        simp only [QHull.evalAux]
        by_cases hkj_eq : k = j + 1
        · subst hkj_eq
          have hge : (H.xs (j + 1)).p * (q.q : Int) ≤ q.p * ((H.xs (j + 1)).q : Int) := hkq
          rw [ite_eq_left hge]; exact Q.eq_refl _
        · have hqle : q ≤q H.xs (j + 1) := Q.le_trans hqk1 (H.xs_mono (k + 1) (j + 1) (by omega) (by omega))
          split
          · rename_i hge
            have hqeq : q ≈ H.xs (j + 1) := Q.le_antisymm hqle hge
            have hqeq_k : H.xs (k + 1) ≈ H.xs (j + 1) := Q.le_antisymm (H.xs_mono (k + 1) (j + 1) (by omega) (by omega)) (Q.le_trans hge hqk1)
            have hkj' : k = j := by
              by_cases hlt : k + 1 < j + 1
              · have h1 := H.hinc (k + 1) (by omega)
                have h2 := H.xs_mono (k + 2) (j + 1) (by omega) (by omega)
                have h3 : H.xs (k + 1) <q H.xs (j + 1) := by
                  have ha := Q.q_pos_int (H.xs (k + 1)); have hb := Q.q_pos_int (H.xs (k + 2)); have hc := Q.q_pos_int (H.xs (j + 1))
                  simp only [Q.lt, Q.le] at h1 h2 ⊢
                  have m1 := Int.mul_lt_mul_of_pos_right h1 hc
                  have m2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ ((H.xs (k + 1)).q : Int))
                  have m3 : (H.xs (k + 1)).p * ((H.xs (j + 1)).q : Int) * ((H.xs (k + 2)).q : Int) <
                      (H.xs (j + 1)).p * ((H.xs (k + 1)).q : Int) * ((H.xs (k + 2)).q : Int) := by grind
                  exact Int.lt_of_mul_lt_mul_right m3 (by omega : 0 ≤ ((H.xs (k + 2)).q : Int))
                simp only [Q.eq, Q.lt] at hqeq_k h3; omega
              · omega
            subst hkj'
            exact Q.eq_trans (H.segVal_congr (k + 1) hj hqeq)
              (Q.eq_trans (H.segVal_endpoints (k + 1) hj).1
                (Q.eq_trans (H.segVal_endpoints k hk).2.symm (H.segVal_congr k hk hqeq.symm)))
          · exact ih (by omega) (by omega)
    exact Q.le_of_le_of_eq h1 (hq_eq (H.M - 1) (by have := H.hM; omega) (by omega))
  let segLen : Nat → Q := fun k =>
    let p := if (H.xs k).p * (u.q : Int) ≤ u.p * ((H.xs k).q : Int) then u else H.xs k
    let q := if (H.xs (k + 1)).p * (v.q : Int) ≤ v.p * ((H.xs (k + 1)).q : Int) then H.xs (k + 1) else v
    if p.p * (q.q : Int) ≤ q.p * (p.q : Int) then q - p else Q.zero
  have hlen_sum : ∀ m, m ≤ H.M →
      Q.sumRange segLen m ≈
        (if (H.xs m).p * (v.q : Int) ≤ v.p * ((H.xs m).q : Int) then H.xs m else v) -
        (if (H.xs m).p * (u.q : Int) ≤ u.p * ((H.xs m).q : Int) then H.xs m else u) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Q.sumRange]
      have h0u : (H.xs 0).p * (u.q : Int) ≤ u.p * ((H.xs 0).q : Int) := Q.le_of_eq_of_le H.hx0 hu0
      have h0v : (H.xs 0).p * (v.q : Int) ≤ v.p * ((H.xs 0).q : Int) := Q.le_of_eq_of_le H.hx0 (Q.le_trans hu0 huv)
      rw [ite_eq_left h0v, ite_eq_left h0u]
      exact (Q.sub_self _).symm
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      simp only [Q.sumRange]
      have hxm_lt : H.xs m ≤q H.xs (m + 1) := H.xs_mono m (m + 1) (by omega) hm
      have hstep : ((if (H.xs m).p * (v.q : Int) ≤ v.p * ((H.xs m).q : Int) then H.xs m else v) -
                    (if (H.xs m).p * (u.q : Int) ≤ u.p * ((H.xs m).q : Int) then H.xs m else u)) +
                   segLen m ≈
                   (if (H.xs (m + 1)).p * (v.q : Int) ≤ v.p * ((H.xs (m + 1)).q : Int) then H.xs (m + 1) else v) -
                   (if (H.xs (m + 1)).p * (u.q : Int) ≤ u.p * ((H.xs (m + 1)).q : Int) then H.xs (m + 1) else u) := by
        dsimp only [segLen]
        by_cases h1 : H.xs m ≤q u <;> by_cases h2 : H.xs m ≤q v <;>
        by_cases h3 : H.xs (m + 1) ≤q u <;> by_cases h4 : H.xs (m + 1) ≤q v
        all_goals try exact absurd (Q.le_trans h1 huv) h2
        all_goals try exact absurd (Q.le_trans h3 huv) h4
        all_goals try exact absurd (Q.le_trans hxm_lt h3) h1
        all_goals try exact absurd (Q.le_trans hxm_lt h4) h2
        all_goals (simp only [Q.le] at h1 h2 h3 h4; simp only [h1, h2, h3, h4, ↓reduceIte])
        · split
          · rename_i hpq
            have heq : u ≈ H.xs (m + 1) := Q.le_antisymm hpq h3
            simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg] at heq ⊢; grind
          · simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
        · have hpq : u.p * ((H.xs (m + 1)).q : Int) ≤ (H.xs (m + 1)).p * (u.q : Int) := by omega
          simp only [hpq, ↓reduceIte]
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        · have huv' : u.p * (v.q : Int) ≤ v.p * (u.q : Int) := huv
          simp only [huv', ↓reduceIte]
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        · have hx' : (H.xs m).p * ((H.xs (m + 1)).q : Int) ≤ (H.xs (m + 1)).p * ((H.xs m).q : Int) := hxm_lt
          simp only [hx', ↓reduceIte]
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        · simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        · exact Q.add_zero _
      exact Q.eq_trans (Q.add_eq_add ih' (Q.eq_refl _)) hstep
  have hlenM := hlen_sum H.M (Nat.le_refl H.M)
  have hv_leM : v ≤q H.xs H.M := Q.le_of_le_of_eq hv1 H.hxM.symm
  have hu_leM : u ≤q H.xs H.M := Q.le_trans huv hv_leM
  have htot_len : Q.sumRange segLen H.M ≈ v - u := by
    have hR : (if (H.xs H.M).p * (v.q : Int) ≤ v.p * ((H.xs H.M).q : Int) then H.xs H.M else v) -
              (if (H.xs H.M).p * (u.q : Int) ≤ u.p * ((H.xs H.M).q : Int) then H.xs H.M else u) ≈ v - u := by
      split <;> split
      · rename_i h1 h2; exact Q.sub_eq_sub (Q.le_antisymm h1 hv_leM) (Q.le_antisymm h2 hu_leM)
      · rename_i h1 _; exact Q.sub_eq_sub (Q.le_antisymm h1 hv_leM) (Q.eq_refl u)
      · rename_i _ h2; exact Q.sub_eq_sub (Q.eq_refl v) (Q.le_antisymm h2 hu_leM)
      · exact Q.eq_refl _
    exact Q.eq_trans hlenM hR
  have hpw : ∀ k, k < H.M →
      Q.ofInt 2 * H.eval v * segLen k ≤q
      (if hk : k < H.M then H.segTwoAreaOn k hk u v else Q.zero) := by
    intro k hk
    simp only [hk, ↓reduceDIte]
    have hstep_pq : ∀ p q : Q, H.xs k ≤q p → q ≤q H.xs (k + 1) → q ≤q v →
        Q.ofInt 2 * H.eval v * (if p.p * (q.q : Int) ≤ q.p * (p.q : Int) then q - p else Q.zero) ≤q
        (if p.p * (q.q : Int) ≤ q.p * (p.q : Int) then (H.segVal k hk p + H.segVal k hk q) * (q - p) else Q.zero) := by
      intro p q hkp hqk1 hqv
      split
      · rename_i hpq
        have hev_q : H.eval v ≤q H.segVal k hk q := heval_le_seg k hk q (Q.le_trans hkp hpq) hqk1 hqv
        have hq_p : H.segVal k hk q ≤q H.segVal k hk p := H.segVal_mono k hk hpq
        have h2ev : Q.ofInt 2 * H.eval v ≤q H.segVal k hk p + H.segVal k hk q := by
          have h1 : Q.ofInt 2 * H.eval v ≈ H.eval v + H.eval v := by
            simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
          exact Q.le_of_eq_of_le h1 (Q.add_le_add (Q.le_trans hev_q hq_p) hev_q)
        have hqp_nn : Q.zero ≤q q - p := Q.le_of_eq_of_le (Q.sub_self p).symm (Q.sub_le_sub hpq (Q.le_refl p))
        exact Q.mul_le_mul_of_nonneg_right hqp_nn h2ev
      · exact Q.le_of_eq (Q.mul_zero _)
    dsimp only [segLen, QHull.segTwoAreaOn]
    apply hstep_pq
    · split
      · rename_i h; exact h
      · exact Q.le_refl _
    · split
      · exact Q.le_refl _
      · rename_i h; simp only [Q.le]; omega
    · split
      · rename_i h; exact h
      · exact Q.le_refl _
  have hsum := Q.sumRange_add_le _ _ H.M hpw
  have hL : Q.ofInt 2 * (v - u) * H.eval v ≈ Q.sumRange (fun k => Q.ofInt 2 * H.eval v * segLen k) H.M := by
    have h1 := Q.sumRange_mul_left (Q.ofInt 2 * H.eval v) segLen H.M
    have h2 : Q.ofInt 2 * (v - u) * H.eval v ≈ (Q.ofInt 2 * H.eval v) * (v - u) := by
      simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.eq_trans h2 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) htot_len.symm) h1.symm)
  exact Q.le_of_eq_of_le hL hsum

/-- Exact additivity of `twoAreaOn`: `twoAreaOn u v + twoAreaOn v w ≈ twoAreaOn u w` (`0 ≤ u ≤ v ≤ w ≤ 1`)! -/
theorem QHull.twoAreaOn_add (H : QHull) (u v w : Q) (huv : u ≤q v) (hvw : v ≤q w) :
    H.twoAreaOn u v + H.twoAreaOn v w ≈ H.twoAreaOn u w := by
  unfold QHull.twoAreaOn
  refine Q.eq_trans (Q.sumRange_add _ _ H.M).symm (Q.sumRange_eq _ _ H.M fun k hk => ?_)
  simp only [hk, ↓reduceDIte]
  dsimp only [QHull.segTwoAreaOn]
  have hxlt : H.xs k ≤q H.xs (k + 1) := H.xs_mono k (k + 1) (by omega) (by omega)
  have htrap_add : ∀ a b c : Q,
      (H.segVal k hk a + H.segVal k hk b) * (b - a) + (H.segVal k hk b + H.segVal k hk c) * (c - b) ≈
      (H.segVal k hk a + H.segVal k hk c) * (c - a) := fun a b c => by
    let d := H.xs (k + 1) - H.xs k
    have ha := H.segVal_mul_dx k hk a
    have hb := H.segVal_mul_dx k hk b
    have hc := H.segVal_mul_dx k hk c
    have hmulL : d * ((H.segVal k hk a + H.segVal k hk b) * (b - a) + (H.segVal k hk b + H.segVal k hk c) * (c - b)) ≈
        ((d * H.segVal k hk a + d * H.segVal k hk b) * (b - a) + (d * H.segVal k hk b + d * H.segVal k hk c) * (c - b)) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hmulR : d * ((H.segVal k hk a + H.segVal k hk c) * (c - a)) ≈
        (d * H.segVal k hk a + d * H.segVal k hk c) * (c - a) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have halg : (((H.xs (k + 1) - a) * H.ys k + (a - H.xs k) * H.ys (k + 1)) +
                 ((H.xs (k + 1) - b) * H.ys k + (b - H.xs k) * H.ys (k + 1))) * (b - a) +
                (((H.xs (k + 1) - b) * H.ys k + (b - H.xs k) * H.ys (k + 1)) +
                 ((H.xs (k + 1) - c) * H.ys k + (c - H.xs k) * H.ys (k + 1))) * (c - b) ≈
                (((H.xs (k + 1) - a) * H.ys k + (a - H.xs k) * H.ys (k + 1)) +
                 ((H.xs (k + 1) - c) * H.ys k + (c - H.xs k) * H.ys (k + 1))) * (c - a) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have h1 := Q.eq_trans hmulL (Q.add_eq_add (Q.mul_eq_mul (Q.add_eq_add ha hb) (Q.eq_refl _))
      (Q.mul_eq_mul (Q.add_eq_add hb hc) (Q.eq_refl _)))
    have h2 := Q.eq_trans h1 (Q.eq_trans halg (Q.eq_trans (Q.mul_eq_mul (Q.add_eq_add ha.symm hc.symm) (Q.eq_refl _)) hmulR.symm))
    exact Q_eq_of_mul_eq_mul_pos (H.dx_pos k hk) h2
  by_cases hv1 : H.xs k ≤q v
  · by_cases hv2 : H.xs (k + 1) ≤q v
    · have hvw1 : H.xs (k + 1) ≤q w := Q.le_trans hv2 hvw
      simp only [Q.le] at hv1 hv2 hvw1
      simp only [hv1, hv2, hvw1, ↓reduceIte]
      have h0 : (if v.p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * (v.q : Int) then
            (H.segVal k hk v + H.segVal k hk (H.xs (k + 1))) * (H.xs (k + 1) - v) else Q.zero) ≈ Q.zero := by
        split
        · rename_i hdeg
          have hveq : v ≈ H.xs (k + 1) := Q.le_antisymm hdeg hv2
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) hveq) (Q.sub_self _))) (Q.mul_zero _)
        · exact Q.eq_refl _
      exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h0) (Q.add_zero _)
    · have hv_lt : v.p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * (v.q : Int) := by simp only [Q.le] at hv2; omega
      have huv' : u.p * (v.q : Int) ≤ v.p * (u.q : Int) := huv
      have hvw' : v.p * (w.q : Int) ≤ w.p * (v.q : Int) := hvw
      have huw' : u.p * (w.q : Int) ≤ w.p * (u.q : Int) := Q.le_trans huv hvw
      have hxlt' : (H.xs k).p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * ((H.xs k).q : Int) := hxlt
      have hxw' : (H.xs k).p * (w.q : Int) ≤ w.p * ((H.xs k).q : Int) := Q.le_trans hv1 hvw
      have hux1' : u.p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * (u.q : Int) := Q.le_trans huv hv_lt
      simp only [Q.le] at hv1 hv2
      simp only [hv1, hv2, ↓reduceIte]
      by_cases hu0 : H.xs k ≤q u <;> by_cases hw1 : H.xs (k + 1) ≤q w
      · simp only [Q.le] at hu0 hw1; simp only [hu0, hw1, huv', hv_lt, hux1', ↓reduceIte]
        exact htrap_add u v (H.xs (k + 1))
      · simp only [Q.le] at hu0 hw1; simp only [hu0, hw1, huv', hvw', huw', ↓reduceIte]
        exact htrap_add u v w
      · simp only [Q.le] at hu0 hw1; simp only [hu0, hw1, hv1, hv_lt, hxlt', ↓reduceIte]
        exact htrap_add (H.xs k) v (H.xs (k + 1))
      · simp only [Q.le] at hu0 hw1; simp only [hu0, hw1, hv1, hvw', hxw', ↓reduceIte]
        exact htrap_add (H.xs k) v w
  · have huv0 : ¬ (H.xs k ≤q u) := fun h => hv1 (Q.le_trans h huv)
    have hv_lt : ¬ (H.xs (k + 1) ≤q v) := fun h => hv1 (Q.le_trans hxlt h)
    simp only [Q.le] at hv1 huv0 hv_lt
    simp only [hv1, huv0, hv_lt, ↓reduceIte]
    exact Q.zero_add _

theorem QHull.twoAreaOn_full (H : QHull) : H.twoAreaOn Q.zero Q.one ≈ H.twoArea := by
  unfold QHull.twoAreaOn QHull.twoArea
  apply Q.sumRange_eq; intro k hk
  simp only [hk, ↓reduceDIte]
  dsimp only [QHull.segTwoAreaOn]
  have h0k : Q.zero ≤q H.xs k := Q.le_of_eq_of_le H.hx0.symm (H.xs_mono 0 k (Nat.zero_le k) (by omega))
  have hk1 : H.xs (k + 1) ≤q Q.one := Q.le_of_le_of_eq (H.xs_mono (k + 1) H.M (by omega) (Nat.le_refl _)) H.hxM
  have hxlt : H.xs k ≤q H.xs (k + 1) := H.xs_mono k (k + 1) (by omega) (by omega)
  have hstep : ∀ a b : Q, a ≈ H.xs k → b ≈ H.xs (k + 1) →
      (H.segVal k hk a + H.segVal k hk b) * (b - a) ≈ (H.ys k + H.ys (k + 1)) * (H.xs (k + 1) - H.xs k) := fun a b ha hb =>
    Q.mul_eq_mul
      (Q.add_eq_add (Q.eq_trans (H.segVal_congr k hk ha) (H.segVal_endpoints k hk).1)
        (Q.eq_trans (H.segVal_congr k hk hb) (H.segVal_endpoints k hk).2))
      (Q.sub_eq_sub hb ha)
  have hk1' : (H.xs (k + 1)).p * (Q.one.q : Int) ≤ Q.one.p * ((H.xs (k + 1)).q : Int) := hk1
  simp only [hk1', ↓reduceIte]
  split
  · rename_i h0eq
    have heq : Q.zero ≈ H.xs k := Q.le_antisymm h0k h0eq
    have hle' : Q.zero.p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * (Q.zero.q : Int) := Q.le_of_eq_of_le heq hxlt
    simp only [hle', ↓reduceIte]
    exact hstep Q.zero (H.xs (k + 1)) heq (Q.eq_refl _)
  · have hle' : (H.xs k).p * ((H.xs (k + 1)).q : Int) ≤ (H.xs (k + 1)).p * ((H.xs k).q : Int) := hxlt
    simp only [hle', ↓reduceIte]
    exact hstep (H.xs k) (H.xs (k + 1)) (Q.eq_refl _) (Q.eq_refl _)

/-- Lower bound on `twoAreaOn`: `2 * (v - u) * y_M ≤ twoAreaOn u v` (used to drop tail `[a_m, 1]`!). -/
theorem QHull.tail_ge_yM (H : QHull) (u v : Q) (hu0 : Q.zero ≤q u) (huv : u ≤q v) (hv1 : v ≤q Q.one) :
    Q.ofInt 2 * (v - u) * H.ys H.M ≤q H.twoAreaOn u v := by
  have hv_ge : H.ys H.M ≤q H.eval v := by
    have h1 := H.eval_mono (Q.le_trans hu0 huv) hv1 (Q.le_refl Q.one)
    have h1eq : H.eval Q.one ≈ H.ys H.M := by
      unfold QHull.eval
      have haux : ∀ (k : Nat) (hk : k < H.M), k + 1 = H.M → H.evalAux Q.one k hk ≈ H.ys H.M := by
        intro k hk hkeq
        have heq1 : H.xs (k + 1) ≈ Q.one := by rw [hkeq]; exact H.hxM
        have hseg1 : H.segVal k hk Q.one ≈ H.ys H.M := by
          have h := H.segVal_congr k hk heq1.symm
          have h2 : H.segVal k hk (H.xs (k + 1)) ≈ H.ys H.M := by
            rw [← hkeq]; exact (H.segVal_endpoints k hk).2
          exact Q.eq_trans h h2
        cases k with
        | zero => exact hseg1
        | succ k' =>
          simp only [QHull.evalAux]
          have hle1 : (H.xs (k' + 1)).p * (Q.one.q : Int) ≤ Q.one.p * ((H.xs (k' + 1)).q : Int) :=
            Q.le_of_le_of_eq (H.xs_mono (k' + 1) H.M (by omega) (Nat.le_refl _)) H.hxM
          simp only [hle1, ↓reduceIte]
          exact hseg1
      exact haux (H.M - 1) (by have := H.hM; omega) (by have := H.hM; omega)
    exact Q.le_of_eq_of_le h1eq.symm h1
  have h2nn : Q.zero ≤q Q.ofInt 2 * (v - u) := by
    have hvu : Q.zero ≤q v - u := Q.le_of_eq_of_le (Q.sub_self u).symm (Q.sub_le_sub huv (Q.le_refl u))
    exact Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; omega) hvu)
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_left h2nn hv_ge) (H.rect_le_twoAreaOn u v hu0 huv hv1)

/-- **Exact Right-Riemann Sum Bound for ALL (`g = 1..n`):**
    `2 * ∑_{g=1}^n H.eval(g / n) ≤ n * H.twoArea` (ZERO error!) -/
theorem QHull.sum_all_le (H : QHull) (n : Nat) (hn : 0 < n) :
    Q.ofInt 2 * Q.sumRange (fun g => H.eval (Q.divPos (Q.ofNat (g + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) n ≤q
      Q.ofNat n * H.twoArea := by
  have hn_pos : 0 < (Q.ofNat n).p := by simp only [Q.ofNat]; omega
  let pt : Nat → Q := fun j => Q.divPos (Q.ofNat j) (Q.ofNat n) hn_pos
  have hind : ∀ k, k ≤ n →
      Q.ofInt 2 * Q.sumRange (fun g => H.eval (pt (g + 1))) k ≤q Q.ofNat n * H.twoAreaOn Q.zero (pt k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Q.sumRange]
      have h0 : pt 0 ≈ Q.zero := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      have ha0 : H.twoAreaOn Q.zero (pt 0) ≈ Q.zero := by
        unfold QHull.twoAreaOn
        have hpw : ∀ r, r < H.M → (if hk : r < H.M then H.segTwoAreaOn r hk Q.zero (pt 0) else Q.zero) ≈ Q.zero := by
          intro r hr; rw [dite_eq_left hr]; dsimp only [QHull.segTwoAreaOn]
          have h0r : Q.zero ≤q H.xs r := Q.le_of_eq_of_le H.hx0.symm (H.xs_mono 0 r (Nat.zero_le r) (by omega))
          have h0r1 : Q.zero <q H.xs (r + 1) := by
            have hlt := H.hinc r hr
            have ha := Q.q_pos_int Q.zero; have hb := Q.q_pos_int (H.xs r); have hc := Q.q_pos_int (H.xs (r + 1))
            simp only [Q.le, Q.lt] at h0r hlt ⊢
            have m1 := Int.mul_le_mul_of_nonneg_right h0r (by omega : 0 ≤ ((H.xs (r + 1)).q : Int))
            have m2 := Int.mul_lt_mul_of_pos_right hlt ha
            have m3 : Q.zero.p * ((H.xs (r + 1)).q : Int) * ((H.xs r).q : Int) <
                (H.xs (r + 1)).p * (Q.zero.q : Int) * ((H.xs r).q : Int) := by grind
            exact Int.lt_of_mul_lt_mul_right m3 (by omega : 0 ≤ ((H.xs r).q : Int))
          have hnot1 : ¬ (H.xs (r + 1) ≤q pt 0) := by
            intro hle; have hlt := Q.le_of_le_of_eq hle h0
            simp only [Q.le, Q.lt] at h0r1 hlt; omega
          simp only [Q.le] at hnot1
          rw [ite_eq_right (fun h => absurd h hnot1)]
          split
          · rename_i hr0
            have hsub : pt 0 - Q.zero ≈ Q.zero := Q.eq_trans (Q.sub_eq_sub h0 (Q.eq_refl _)) (Q.sub_self _)
            split
            · exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hsub) (Q.mul_zero _)
            · exact Q.eq_refl _
          · rename_i hrgt
            split
            · rename_i hpq
              have hle : H.xs r ≤q Q.zero := Q.le_of_le_of_eq hpq h0
              exact absurd hle hrgt
            · exact Q.eq_refl _
        exact Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) H.M hpw) (Q.eq_trans (Q.sumRange_const Q.zero H.M) (Q.mul_zero _))
      exact Q.le_of_eq (Q.eq_trans (Q.mul_zero _) (Q.eq_trans (Q.mul_zero (Q.ofNat n)).symm (Q.mul_eq_mul (Q.eq_refl _) ha0.symm)))
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h0k : Q.zero ≤q pt k := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have hkk1 : pt k ≤q pt (k + 1) := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hk1 : pt (k + 1) ≤q Q.one := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have hrect := H.rect_le_twoAreaOn (pt k) (pt (k + 1)) h0k hkk1 hk1
      have hdiff : Q.ofNat n * (pt (k + 1) - pt k) ≈ Q.one := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hstep : Q.ofInt 2 * H.eval (pt (k + 1)) ≤q Q.ofNat n * H.twoAreaOn (pt k) (pt (k + 1)) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hrect
        have hL : Q.ofInt 2 * H.eval (pt (k + 1)) ≈ Q.ofNat n * (Q.ofInt 2 * (pt (k + 1) - pt k) * H.eval (pt (k + 1))) := by
          have h1 : Q.ofNat n * (Q.ofInt 2 * (pt (k + 1) - pt k) * H.eval (pt (k + 1))) ≈
              Q.ofInt 2 * (Q.ofNat n * (pt (k + 1) - pt k)) * H.eval (pt (k + 1)) := by
            simp only [Q.mul_def, Q.eq, Q.mul]; grind
          exact Q.eq_trans (Q.eq_trans (Q.mul_eq_mul (Q.mul_one _).symm (Q.eq_refl _))
            (Q.mul_eq_mul (Q.mul_eq_mul (Q.eq_refl _) hdiff.symm) (Q.eq_refl _))) h1.symm
        exact Q.le_of_eq_of_le hL hm
      simp only [Q.sumRange]
      have hadd := Q.add_le_add ih' hstep
      have hL1 : Q.ofInt 2 * (Q.sumRange (fun g => H.eval (pt (g + 1))) k + H.eval (pt (k + 1))) ≈
          Q.ofInt 2 * Q.sumRange (fun g => H.eval (pt (g + 1))) k + Q.ofInt 2 * H.eval (pt (k + 1)) := Q.left_distrib _ _ _
      have hR1 : Q.ofNat n * H.twoAreaOn Q.zero (pt k) + Q.ofNat n * H.twoAreaOn (pt k) (pt (k + 1)) ≈
          Q.ofNat n * H.twoAreaOn Q.zero (pt (k + 1)) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) (H.twoAreaOn_add Q.zero (pt k) (pt (k + 1)) h0k hkk1))
      exact Q.le_of_eq_of_le hL1 (Q.le_of_le_of_eq hadd hR1)
  have hn1 := hind n (Nat.le_refl n)
  have hptn : pt n ≈ Q.one := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.eq]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; grind
  have ha_eq : H.twoAreaOn Q.zero (pt n) ≈ H.twoArea := by
    have h1 := H.twoAreaOn_add Q.zero (pt n) Q.one (by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega) (Q.le_of_eq hptn)
    have h0 : H.twoAreaOn (pt n) Q.one ≈ Q.zero := by
      unfold QHull.twoAreaOn
      have hpw : ∀ r, r < H.M → (if hk : r < H.M then H.segTwoAreaOn r hk (pt n) Q.one else Q.zero) ≈ Q.zero := by
        intro r hr; rw [dite_eq_left hr]; dsimp only [QHull.segTwoAreaOn]
        have hr1 : (H.xs r).p * ((pt n).q : Int) ≤ (pt n).p * ((H.xs r).q : Int) :=
          Q.le_trans (H.xs_mono r H.M (by omega) (Nat.le_refl _)) (Q.le_of_eq (Q.eq_trans H.hxM hptn.symm))
        have hr1' : (H.xs (r + 1)).p * (Q.one.q : Int) ≤ Q.one.p * ((H.xs (r + 1)).q : Int) :=
          Q.le_of_le_of_eq (H.xs_mono (r + 1) H.M (by omega) (Nat.le_refl _)) H.hxM
        rw [ite_eq_left hr1, ite_eq_left hr1']
        split
        · rename_i hpq
          have he : H.xs (r + 1) ≈ pt n := Q.le_antisymm (Q.le_of_le_of_eq hr1' hptn.symm) hpq
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.sub_eq_sub he (Q.eq_refl _)) (Q.sub_self _))) (Q.mul_zero _)
        · exact Q.eq_refl _
      exact Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) H.M hpw) (Q.eq_trans (Q.sumRange_const Q.zero H.M) (Q.mul_zero _))
    exact Q.eq_trans (Q.add_zero _).symm (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) h0.symm) (Q.eq_trans h1 H.twoAreaOn_full))
  exact Q.le_of_le_of_eq hn1 (Q.mul_eq_mul (Q.eq_refl _) ha_eq)

/-- **Exact Even/Odd Half-Step Riemann Sum Bounds for `5:3`:**
    1. Evens (`2, 4, ..., 2*(n/2)`): `4 * ∑_{j < n/2} H.eval((2j+2)/n) ≤ n * H.twoArea + 2 * |y_M|`.
    2. Odds  (`1, 3, ..., 2*((n+1)/2)-1`): `4 * ∑_{j < (n+1)/2} H.eval((2j+1)/n) ≤ n * H.twoArea + 4 * |y_0| + 4 * |y_M|`. -/
theorem QHull.sum_evens_le (H : QHull) (n : Nat) (hn : 0 < n) :
    Q.ofInt 4 * Q.sumRange (fun j => H.eval (Q.divPos (Q.ofNat (2 * j + 2)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) (n / 2) ≤q
      Q.ofNat n * H.twoArea + Q.ofInt 2 * Q.abs (H.ys H.M) := by
  have hn_pos : 0 < (Q.ofNat n).p := by simp only [Q.ofNat]; omega
  let pt : Nat → Q := fun j => Q.divPos (Q.ofNat j) (Q.ofNat n) hn_pos
  have hind : ∀ k, 2 * k ≤ n →
      Q.ofInt 4 * Q.sumRange (fun j => H.eval (pt (2 * j + 2))) k ≤q Q.ofNat n * H.twoAreaOn Q.zero (pt (2 * k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Q.sumRange]
      have h0 : pt 0 ≈ Q.zero := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      have htail := H.tail_ge_yM Q.zero (pt 0) (Q.le_refl _) (Q.le_of_eq h0.symm) (by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]; omega)
      have hzero : Q.ofInt 2 * (pt 0 - Q.zero) * H.ys H.M ≈ Q.zero :=
        Q.eq_trans (Q.mul_eq_mul (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.sub_eq_sub h0 (Q.eq_refl _)) (Q.sub_self _))) (Q.mul_zero _)) (Q.eq_refl _)) (Q.zero_mul _)
      have hnn : Q.zero ≤q H.twoAreaOn Q.zero (pt 0) := Q.le_of_eq_of_le hzero.symm htail
      exact Q.le_of_eq_of_le (Q.eq_trans (Q.mul_zero _) (Q.mul_zero (Q.ofNat n)).symm)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hnn)
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h0k : Q.zero ≤q pt (2 * k) := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have hkk2 : pt (2 * k) ≤q pt (2 * k + 2) := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hk1 : pt (2 * k + 2) ≤q Q.one := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have hrect := H.rect_le_twoAreaOn (pt (2 * k)) (pt (2 * k + 2)) h0k hkk2 hk1
      have hdiff : Q.ofNat n * (pt (2 * k + 2) - pt (2 * k)) ≈ Q.ofInt 2 := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hstep : Q.ofInt 4 * H.eval (pt (2 * k + 2)) ≤q Q.ofNat n * H.twoAreaOn (pt (2 * k)) (pt (2 * k + 2)) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hrect
        have hL : Q.ofInt 4 * H.eval (pt (2 * k + 2)) ≈ Q.ofNat n * (Q.ofInt 2 * (pt (2 * k + 2) - pt (2 * k)) * H.eval (pt (2 * k + 2))) := by
          have h1 : Q.ofNat n * (Q.ofInt 2 * (pt (2 * k + 2) - pt (2 * k)) * H.eval (pt (2 * k + 2))) ≈
              Q.ofInt 2 * (Q.ofNat n * (pt (2 * k + 2) - pt (2 * k))) * H.eval (pt (2 * k + 2)) := by
            simp only [Q.mul_def, Q.eq, Q.mul]; grind
          have h4 : Q.ofInt 2 * Q.ofInt 2 ≈ Q.ofInt 4 := by simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; decide
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_trans h4.symm (Q.mul_eq_mul (Q.eq_refl _) hdiff.symm)) (Q.eq_refl _)) h1.symm
        exact Q.le_of_eq_of_le hL hm
      simp only [Q.sumRange]
      have hadd := Q.add_le_add ih' hstep
      have hL1 := Q.left_distrib (Q.ofInt 4) (Q.sumRange (fun j => H.eval (pt (2 * j + 2))) k) (H.eval (pt (2 * k + 2)))
      have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [e2]
      have hR1 : Q.ofNat n * H.twoAreaOn Q.zero (pt (2 * k)) + Q.ofNat n * H.twoAreaOn (pt (2 * k)) (pt (2 * k + 2)) ≈
          Q.ofNat n * H.twoAreaOn Q.zero (pt (2 * k + 2)) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) (H.twoAreaOn_add Q.zero (pt (2 * k)) (pt (2 * k + 2)) h0k hkk2))
      exact Q.le_of_eq_of_le hL1 (Q.le_of_le_of_eq hadd hR1)
  have hmain := hind (n / 2) (by omega)
  have h0e : Q.zero ≤q pt (2 * (n / 2)) := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have he1 : pt (2 * (n / 2)) ≤q Q.one := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; omega
  have hsplit := Q.eq_trans (H.twoAreaOn_add Q.zero (pt (2 * (n / 2))) Q.one h0e he1) H.twoAreaOn_full
  have htail := H.tail_ge_yM (pt (2 * (n / 2))) Q.one h0e he1 (Q.le_refl Q.one)
  have hwid : Q.ofNat n * (Q.one - pt (2 * (n / 2))) ≤q Q.one := by
    have hgap : (n : Int) - 2 * ((n / 2 : Nat) : Int) ≤ 1 := by omega
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]
    have hm := Int.mul_le_mul_of_nonneg_left hgap (by omega : (0 : Int) ≤ n)
    grind
  have hwid_nn : Q.zero ≤q Q.ofNat n * (Q.one - pt (2 * (n / 2))) := by
    have h1 : Q.zero ≤q Q.one - pt (2 * (n / 2)) := Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub he1 (Q.le_refl _))
    exact Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h1)
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hneg_tail : -(Q.ofNat n * H.twoAreaOn (pt (2 * (n / 2))) Q.one) ≤q Q.ofInt 2 * Q.abs (H.ys H.M) := by
    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) htail
    have hneg := Q.neg_le_neg hm
    have h1 : -(Q.ofNat n * (Q.ofInt 2 * (Q.one - pt (2 * (n / 2))) * H.ys H.M)) ≈
        Q.ofInt 2 * (Q.ofNat n * (Q.one - pt (2 * (n / 2)))) * (-H.ys H.M) := by
      simp only [Q.mul_def, Q.neg_def, Q.eq, Q.mul, Q.neg]; grind
    have h2 : Q.ofInt 2 * (Q.ofNat n * (Q.one - pt (2 * (n / 2)))) * (-H.ys H.M) ≤q
        Q.ofInt 2 * Q.one * Q.abs (H.ys H.M) := by
      have ha := Q.mul_le_mul_of_nonneg_left (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h2_nn hwid_nn)) (Q.neg_le_abs_self (H.ys H.M))
      have hb := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (H.ys H.M)) (Q.mul_le_mul_of_nonneg_left h2_nn hwid)
      exact Q.le_trans ha hb
    have h3 : Q.ofInt 2 * Q.one * Q.abs (H.ys H.M) ≈ Q.ofInt 2 * Q.abs (H.ys H.M) :=
      Q.mul_eq_mul (Q.mul_one _) (Q.eq_refl _)
    exact Q.le_trans hneg (Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 h3))
  have hsub_eq : Q.ofNat n * H.twoAreaOn Q.zero (pt (2 * (n / 2))) ≈
      Q.ofNat n * H.twoArea + -(Q.ofNat n * H.twoAreaOn (pt (2 * (n / 2))) Q.one) := by
    have h1 := Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hsplit
    have h2 := Q.left_distrib (Q.ofNat n) (H.twoAreaOn Q.zero (pt (2 * (n / 2)))) (H.twoAreaOn (pt (2 * (n / 2))) Q.one)
    have h3 := Q.eq_trans h2.symm h1
    simp only [Q.add_def, Q.neg_def, Q.eq, Q.add, Q.neg] at h3 ⊢; grind
  exact Q.le_trans hmain (Q.le_of_eq_of_le hsub_eq (Q.add_le_add (Q.le_refl _) hneg_tail))

theorem QHull.sum_odds_le (H : QHull) (n : Nat) (hn : 0 < n) :
    Q.ofInt 4 * Q.sumRange (fun j => H.eval (Q.divPos (Q.ofNat (2 * j + 1)) (Q.ofNat n) (by simp only [Q.ofNat]; omega))) ((n + 1) / 2) ≤q
      Q.ofNat n * H.twoArea + Q.ofInt 4 * Q.abs (H.ys 0) + Q.ofInt 4 * Q.abs (H.ys H.M) := by
  have hn_pos : 0 < (Q.ofNat n).p := by simp only [Q.ofNat]; omega
  let pt : Nat → Q := fun j => Q.divPos (Q.ofNat j) (Q.ofNat n) hn_pos
  have hind : ∀ k, 2 * k + 1 ≤ n →
      Q.ofInt 4 * Q.sumRange (fun j => H.eval (pt (2 * (j + 1) + 1))) k ≤q
        Q.ofNat n * H.twoAreaOn (pt 1) (pt (2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.zero_add, Q.sumRange]
      have h01 : Q.zero ≤q pt 1 := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have h11 : pt 1 ≤q Q.one := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have htail := H.tail_ge_yM (pt 1) (pt 1) h01 (Q.le_refl _) h11
      have hzero : Q.ofInt 2 * (pt 1 - pt 1) * H.ys H.M ≈ Q.zero :=
        Q.eq_trans (Q.mul_eq_mul (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.sub_self _)) (Q.mul_zero _)) (Q.eq_refl _)) (Q.zero_mul _)
      have hnn : Q.zero ≤q H.twoAreaOn (pt 1) (pt 1) := Q.le_of_eq_of_le hzero.symm htail
      exact Q.le_of_eq_of_le (Q.eq_trans (Q.mul_zero _) (Q.mul_zero (Q.ofNat n)).symm)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hnn)
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h0a : Q.zero ≤q pt (2 * k + 1) := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
      have h1a : pt 1 ≤q pt (2 * k + 1) := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hab : pt (2 * k + 1) ≤q pt (2 * k + 3) := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hb1 : pt (2 * k + 3) ≤q Q.one := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; omega
      have hrect := H.rect_le_twoAreaOn (pt (2 * k + 1)) (pt (2 * k + 3)) h0a hab hb1
      have hdiff : Q.ofNat n * (pt (2 * k + 3) - pt (2 * k + 1)) ≈ Q.ofInt 2 := by
        simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; grind
      have hstep : Q.ofInt 4 * H.eval (pt (2 * k + 3)) ≤q Q.ofNat n * H.twoAreaOn (pt (2 * k + 1)) (pt (2 * k + 3)) := by
        have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hrect
        have hL : Q.ofInt 4 * H.eval (pt (2 * k + 3)) ≈ Q.ofNat n * (Q.ofInt 2 * (pt (2 * k + 3) - pt (2 * k + 1)) * H.eval (pt (2 * k + 3))) := by
          have h1 : Q.ofNat n * (Q.ofInt 2 * (pt (2 * k + 3) - pt (2 * k + 1)) * H.eval (pt (2 * k + 3))) ≈
              Q.ofInt 2 * (Q.ofNat n * (pt (2 * k + 3) - pt (2 * k + 1))) * H.eval (pt (2 * k + 3)) := by
            simp only [Q.mul_def, Q.eq, Q.mul]; grind
          have h4 : Q.ofInt 2 * Q.ofInt 2 ≈ Q.ofInt 4 := by simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; decide
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_trans h4.symm (Q.mul_eq_mul (Q.eq_refl _) hdiff.symm)) (Q.eq_refl _)) h1.symm
        exact Q.le_of_eq_of_le hL hm
      simp only [Q.sumRange]
      have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [e2]
      have hadd := Q.add_le_add ih' hstep
      have hL1 := Q.left_distrib (Q.ofInt 4) (Q.sumRange (fun j => H.eval (pt (2 * (j + 1) + 1))) k) (H.eval (pt (2 * k + 3)))
      have hR1 : Q.ofNat n * H.twoAreaOn (pt 1) (pt (2 * k + 1)) + Q.ofNat n * H.twoAreaOn (pt (2 * k + 1)) (pt (2 * k + 3)) ≈
          Q.ofNat n * H.twoAreaOn (pt 1) (pt (2 * k + 3)) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) (H.twoAreaOn_add (pt 1) (pt (2 * k + 1)) (pt (2 * k + 3)) h1a hab))
      exact Q.le_of_eq_of_le hL1 (Q.le_of_le_of_eq hadd hR1)
  let m := (n + 1) / 2 - 1
  have hm_eq : (n + 1) / 2 = 1 + m := by omega
  have hsplit_s : Q.sumRange (fun j => H.eval (pt (2 * j + 1))) ((n + 1) / 2) ≈
      H.eval (pt 1) + Q.sumRange (fun j => H.eval (pt (2 * (j + 1) + 1))) m := by
    rw [hm_eq]
    have hsp := Q.sumRange_split (fun j => H.eval (pt (2 * j + 1))) 1 m
    have h1 : Q.sumRange (fun j => H.eval (pt (2 * j + 1))) 1 ≈ H.eval (pt 1) := Q.zero_add _
    have h2 : Q.sumRange (fun i => H.eval (pt (2 * (1 + i) + 1))) m ≈
        Q.sumRange (fun i => H.eval (pt (2 * (i + 1) + 1))) m := by
      apply Q.sumRange_eq; intro i _
      have e : 2 * (1 + i) + 1 = 2 * (i + 1) + 1 := by omega
      rw [e]; exact Q.eq_refl _
    exact Q.eq_trans hsp (Q.add_eq_add h1 h2)
  have hmain := hind m (by omega)
  have h01 : Q.zero ≤q pt 1 := by simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have h11 : pt 1 ≤q Q.one := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; omega
  have hev0 : H.eval Q.zero ≈ H.ys 0 := by
    have haux : ∀ k (hk : k < H.M), H.evalAux Q.zero k hk ≈ H.ys 0 := by
      intro k
      induction k with
      | zero =>
        intro h0; simp only [QHull.evalAux]
        exact Q.eq_trans (H.segVal_congr 0 h0 H.hx0.symm) (H.segVal_endpoints 0 h0).1
      | succ k ih =>
        intro hk; simp only [QHull.evalAux]
        have hgt : Q.zero <q H.xs (k + 1) := by
          have h1 : H.xs 0 <q H.xs 1 := H.hinc 0 (by omega)
          have h2 := H.xs_mono 1 (k + 1) (by omega) (by omega)
          have h0e := H.hx0
          have hb := Q.q_pos_int (H.xs 0); have hc := Q.q_pos_int (H.xs 1); have hd := Q.q_pos_int (H.xs (k + 1))
          simp only [Q.zero, Q.ofInt, Q.eq, Q.lt, Q.le] at h0e h1 h2 ⊢
          have hx0p : (H.xs 0).p = 0 := by omega
          rw [hx0p] at h1
          have hx1p : 0 < (H.xs 1).p := by
            have : 0 < (H.xs 1).p * ((H.xs 0).q : Int) := by omega
            have hle : (H.xs 1).p ≤ 0 → (H.xs 1).p * ((H.xs 0).q : Int) ≤ 0 := fun h => Int.mul_nonpos_of_nonpos_of_nonneg h (by omega)
            by_cases hp1 : 0 < (H.xs 1).p
            · exact hp1
            · have := hle (by omega); omega
          have hxkp : 0 < (H.xs (k + 1)).p := by
            have hp : 0 < (H.xs 1).p * ((H.xs (k + 1)).q : Int) := Int.mul_pos hx1p hd
            have hp2 : 0 < (H.xs (k + 1)).p * ((H.xs 1).q : Int) := by omega
            by_cases hpk : 0 < (H.xs (k + 1)).p
            · exact hpk
            · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : (H.xs (k + 1)).p ≤ 0) (by omega : 0 ≤ ((H.xs 1).q : Int)); omega
          omega
        have hnot : ¬ ((H.xs (k + 1)).p * (Q.zero.q : Int) ≤ Q.zero.p * ((H.xs (k + 1)).q : Int)) := by
          simp only [Q.lt] at hgt; omega
        rw [ite_eq_right (fun h => absurd h hnot)]; exact ih (by omega)
    exact haux (H.M - 1) (by have := H.hM; omega)
  have hj0 : H.eval (pt 1) ≤q Q.abs (H.ys 0) :=
    Q.le_trans (Q.le_of_le_of_eq (H.eval_mono (Q.le_refl _) h01 h11) hev0) (Q.le_abs_self _)
  have h1m : pt 1 ≤q pt (2 * m + 1) := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; grind
  have hm1 : pt (2 * m + 1) ≤q Q.one := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; omega
  have htot := Q.eq_trans (H.twoAreaOn_add Q.zero (pt 1) Q.one h01 h11) H.twoAreaOn_full
  have htot2 := H.twoAreaOn_add (pt 1) (pt (2 * m + 1)) Q.one h1m hm1
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have htail_bound : ∀ a b : Q, Q.zero ≤q a → a ≤q b → b ≤q Q.one → Q.ofNat n * (b - a) ≤q Q.one →
      -(Q.ofNat n * H.twoAreaOn a b) ≤q Q.ofInt 2 * Q.abs (H.ys H.M) := by
    intro a b ha0 hab hb1 hw
    have ht := H.tail_ge_yM a b ha0 hab hb1
    have hwnn : Q.zero ≤q Q.ofNat n * (b - a) :=
      Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) (Q.le_of_eq_of_le (Q.sub_self a).symm (Q.sub_le_sub hab (Q.le_refl a))))
    have hneg := Q.neg_le_neg (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) ht)
    have h1 : -(Q.ofNat n * (Q.ofInt 2 * (b - a) * H.ys H.M)) ≈ Q.ofInt 2 * (Q.ofNat n * (b - a)) * (-H.ys H.M) := by
      simp only [Q.mul_def, Q.neg_def, Q.eq, Q.mul, Q.neg]; grind
    have h2 := Q.le_trans
      (Q.mul_le_mul_of_nonneg_left (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h2_nn hwnn)) (Q.neg_le_abs_self (H.ys H.M)))
      (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (H.ys H.M)) (Q.mul_le_mul_of_nonneg_left h2_nn hw))
    exact Q.le_trans hneg (Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 (Q.mul_eq_mul (Q.mul_one _) (Q.eq_refl _))))
  have hwL : Q.ofNat n * (pt 1 - Q.zero) ≤q Q.one := by
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.one, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; grind
  have hwR : Q.ofNat n * (Q.one - pt (2 * m + 1)) ≤q Q.one := by
    have hgap : (n : Int) - (2 * (m : Int) + 1) ≤ 1 := by omega
    simp only [pt, Q.divPos, Q.invPos, Q.ofNat, Q.one, Q.ofInt, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
    have : ((n : Int).toNat : Int) = (n : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]
    have hm := Int.mul_le_mul_of_nonneg_left hgap (by omega : (0 : Int) ≤ n)
    grind
  have hbL := htail_bound Q.zero (pt 1) (Q.le_refl _) h01 h11 hwL
  have hbR := htail_bound (pt (2 * m + 1)) Q.one (Q.le_trans h01 h1m) hm1 (Q.le_refl _) hwR
  have hmid_eq : Q.ofNat n * H.twoAreaOn (pt 1) (pt (2 * m + 1)) ≈
      Q.ofNat n * H.twoArea + (-(Q.ofNat n * H.twoAreaOn Q.zero (pt 1)) + -(Q.ofNat n * H.twoAreaOn (pt (2 * m + 1)) Q.one)) := by
    have h1 : H.twoAreaOn Q.zero (pt 1) + (H.twoAreaOn (pt 1) (pt (2 * m + 1)) + H.twoAreaOn (pt (2 * m + 1)) Q.one) ≈ H.twoArea :=
      Q.eq_trans (Q.add_eq_add (Q.eq_refl _) htot2) htot
    have h2 := Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) h1
    simp only [Q.add_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.mul, Q.neg] at h2 ⊢; grind
  have h4j0 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; omega : Q.zero ≤q Q.ofInt 4) hj0
  have h4yM : Q.ofInt 2 * Q.abs (H.ys H.M) + Q.ofInt 2 * Q.abs (H.ys H.M) ≈ Q.ofInt 4 * Q.abs (H.ys H.M) := by
    simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
  have hmid_bd : Q.ofNat n * H.twoAreaOn (pt 1) (pt (2 * m + 1)) ≤q Q.ofNat n * H.twoArea + Q.ofInt 4 * Q.abs (H.ys H.M) :=
    Q.le_of_eq_of_le hmid_eq (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eq (Q.add_le_add hbL hbR) h4yM))
  have hcomb := Q.add_le_add h4j0 (Q.le_trans hmain hmid_bd)
  have hLtot : Q.ofInt 4 * Q.sumRange (fun j => H.eval (pt (2 * j + 1))) ((n + 1) / 2) ≈
      Q.ofInt 4 * H.eval (pt 1) + Q.ofInt 4 * Q.sumRange (fun j => H.eval (pt (2 * (j + 1) + 1))) m :=
    Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hsplit_s) (Q.left_distrib _ _ _)
  have hRtot : Q.ofInt 4 * Q.abs (H.ys 0) + (Q.ofNat n * H.twoArea + Q.ofInt 4 * Q.abs (H.ys H.M)) ≈
      Q.ofNat n * H.twoArea + Q.ofInt 4 * Q.abs (H.ys 0) + Q.ofInt 4 * Q.abs (H.ys H.M) := by
    simp only [Q.add_def, Q.eq, Q.add]; grind
  exact Q.le_of_eq_of_le hLtot (Q.le_of_le_of_eq hcomb hRtot)

/-! ### 5.3 Exact Permutation Sum Reindexing (`ALL`, `Evens`, `Odds`) -/

private theorem sumList_perm (F : Nat → Q) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    Q.sumList (l1.map F) ≈ Q.sumList (l2.map F) := by
  induction hp with
  | nil => exact Q.eq_refl _
  | cons x _ ih => simp only [List.map_cons, Q.sumList]; exact Q.add_eq_add (Q.eq_refl _) ih
  | swap x y l =>
    simp only [List.map_cons, Q.sumList]
    have h : F y + (F x + Q.sumList (l.map F)) ≈ F x + (F y + Q.sumList (l.map F)) := by
      simp only [Q.add_def, Q.eq, Q.add]; grind
    exact h
  | trans _ _ ih1 ih2 => exact Q.eq_trans ih1 ih2

private theorem perm_of_nodup_equiv {l1 l2 : List Nat} (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons y _ => have := (heq y).mpr List.mem_cons_self; cases this
  | cons a xs ih =>
    have ⟨hna, hnd1'⟩ := List.nodup_cons.mp hnd1
    have ha2 : a ∈ l2 := (heq a).mp List.mem_cons_self
    have hnd2' : (l2.erase a).Nodup := List.Nodup.sublist List.erase_sublist hnd2
    have heq' : ∀ x, x ∈ xs ↔ x ∈ l2.erase a := by
      intro x; constructor
      · intro hx
        have hne : x ≠ a := fun h => hna (h ▸ hx)
        exact mem_erase_of_ne ((heq x).mp (List.mem_cons_of_mem a hx)) hne
      · intro hx
        have hx2 := List.mem_of_mem_erase hx
        have hne : x ≠ a := fun h => List.Nodup.not_mem_erase hnd2 (h ▸ hx)
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    have hih := ih hnd1' hnd2' heq'
    have her : (a :: l2.erase a).Perm l2 := (List.perm_cons_erase ha2).symm
    exact (List.Perm.cons a hih).trans her

theorem perm_sum_all (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (F : Nat → Q) :
    Q.sumRange (fun i => F (π i)) n ≈ Q.sumRange (fun g => F (g + 1)) n := by
  have hnd1 : ((List.range n).map π).Nodup :=
    nodup_map_on π _ List.nodup_range (fun a ha b hb e => by
      rw [List.mem_range] at ha hb; exact hp.2.1 a b ha hb e)
  have hnd2 : ((List.range n).map (· + 1)).Nodup :=
    nodup_map_on (· + 1) _ List.nodup_range (fun _ _ _ _ e => by omega)
  have hperm : ((List.range n).map π).Perm ((List.range n).map (· + 1)) :=
    perm_of_nodup_equiv hnd1 hnd2 (fun y => by
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; have := hp.1 i hi; exact ⟨π i - 1, by omega, by omega⟩
      · rintro ⟨g, hg, rfl⟩; exact hp.2.2 (g + 1) (by omega) (by omega))
  have h1 := Q.sumRange_eq_sumList_map (fun i => F (π i)) n
  have h2 := Q.sumRange_eq_sumList_map (fun g => F (g + 1)) n
  have hm1 : (List.range n).map (fun i => F (π i)) = ((List.range n).map π).map F := by rw [List.map_map]; rfl
  have hm2 : (List.range n).map (fun g => F (g + 1)) = ((List.range n).map (· + 1)).map F := by rw [List.map_map]; rfl
  rw [hm1] at h1; rw [hm2] at h2
  exact Q.eq_trans h1 (Q.eq_trans (sumList_perm F hperm) h2.symm)

theorem perm_sum_evens (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (F : Nat → Q) :
    Q.sumRange (fun i => if π i % 2 = 0 then F (π i) else Q.zero) n ≈
    Q.sumRange (fun j => F (2 * j + 2)) (n / 2) := by
  have hflt : Q.sumRange (fun i => if π i % 2 = 0 then F (π i) else Q.zero) n ≈
      Q.sumList ((((List.range n).filter fun i => π i % 2 == 0).map π).map F) := by
    clear hp
    induction n with
    | zero => exact Q.eq_refl _
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.map_append]
      simp only [Q.sumRange, List.filter_cons, List.filter_nil]
      have happ := Q.sumList_append
        ((((List.range k).filter fun i => π i % 2 == 0).map π).map F)
        (((if (π k % 2 == 0) = true then [k] else []).map π).map F)
      rcases Nat.mod_two_eq_zero_or_one (π k) with h | h
      · simp only [h, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil, Q.sumList] at happ ⊢
        exact Q.eq_trans (Q.add_eq_add ih (Q.add_zero _).symm) happ.symm
      · simp only [h, show (1 == 0) = false by decide, Bool.false_eq_true, show 1 = 0 ↔ False by decide, ↓reduceIte, List.map_nil, Q.sumList] at happ ⊢
        exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl Q.zero)) happ.symm
  have hnd1 : (((List.range n).filter fun i => π i % 2 == 0).map π).Nodup :=
    nodup_map_on π _ (List.Nodup.sublist List.filter_sublist List.nodup_range) (fun a ha b hb e => by
      rw [List.mem_filter, List.mem_range] at ha hb; exact hp.2.1 a b ha.1 hb.1 e)
  have hnd2 : ((List.range (n / 2)).map fun j => 2 * j + 2).Nodup :=
    nodup_map_on _ _ List.nodup_range (fun _ _ _ _ e => by omega)
  have hperm : (((List.range n).filter fun i => π i % 2 == 0).map π).Perm
      ((List.range (n / 2)).map fun j => 2 * j + 2) :=
    perm_of_nodup_equiv hnd1 hnd2 (fun y => by
      simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨i, ⟨hi, hev⟩, rfl⟩; have := hp.1 i hi; exact ⟨π i / 2 - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨i, hi, hπ⟩ := hp.2.2 (2 * j + 2) (by omega) (by omega)
        exact ⟨i, ⟨hi, by omega⟩, hπ⟩)
  have h2 := Q.sumRange_eq_sumList_map (fun j => F (2 * j + 2)) (n / 2)
  have hm2 : (List.range (n / 2)).map (fun j => F (2 * j + 2)) = ((List.range (n / 2)).map fun j => 2 * j + 2).map F := by
    rw [List.map_map]; rfl
  rw [hm2] at h2
  exact Q.eq_trans hflt (Q.eq_trans (sumList_perm F hperm) h2.symm)

theorem perm_sum_odds (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (F : Nat → Q) :
    Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else F (π i)) n ≈
    Q.sumRange (fun j => F (2 * j + 1)) ((n + 1) / 2) := by
  have hflt : Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else F (π i)) n ≈
      Q.sumList ((((List.range n).filter fun i => π i % 2 == 1).map π).map F) := by
    clear hp
    induction n with
    | zero => exact Q.eq_refl _
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.map_append]
      simp only [Q.sumRange, List.filter_cons, List.filter_nil]
      have happ := Q.sumList_append
        ((((List.range k).filter fun i => π i % 2 == 1).map π).map F)
        (((if (π k % 2 == 1) = true then [k] else []).map π).map F)
      rcases Nat.mod_two_eq_zero_or_one (π k) with h | h
      · simp only [h, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, List.map_nil, Q.sumList] at happ ⊢
        exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl Q.zero)) happ.symm
      · simp only [h, beq_self_eq_true, show 1 = 0 ↔ False by decide, ↓reduceIte, List.map_cons, List.map_nil, Q.sumList] at happ ⊢
        exact Q.eq_trans (Q.add_eq_add ih (Q.add_zero _).symm) happ.symm
  have hnd1 : (((List.range n).filter fun i => π i % 2 == 1).map π).Nodup :=
    nodup_map_on π _ (List.Nodup.sublist List.filter_sublist List.nodup_range) (fun a ha b hb e => by
      rw [List.mem_filter, List.mem_range] at ha hb; exact hp.2.1 a b ha.1 hb.1 e)
  have hnd2 : ((List.range ((n + 1) / 2)).map fun j => 2 * j + 1).Nodup :=
    nodup_map_on _ _ List.nodup_range (fun _ _ _ _ e => by omega)
  have hperm : (((List.range n).filter fun i => π i % 2 == 1).map π).Perm
      ((List.range ((n + 1) / 2)).map fun j => 2 * j + 1) :=
    perm_of_nodup_equiv hnd1 hnd2 (fun y => by
      simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨i, ⟨hi, hodd⟩, rfl⟩; have := hp.1 i hi; exact ⟨π i / 2, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨i, hi, hπ⟩ := hp.2.2 (2 * j + 1) (by omega) (by omega)
        exact ⟨i, ⟨hi, by omega⟩, hπ⟩)
  have h2 := Q.sumRange_eq_sumList_map (fun j => F (2 * j + 1)) ((n + 1) / 2)
  have hm2 : (List.range ((n + 1) / 2)).map (fun j => F (2 * j + 1)) = ((List.range ((n + 1) / 2)).map fun j => 2 * j + 1).map F := by
    rw [List.map_map]; rfl
  rw [hm2] at h2
  exact Q.eq_trans hflt (Q.eq_trans (sumList_perm F hperm) h2.symm)

end KantorovichEngine

/-! ============================================================================
    SECTION 6: ZERO-`AnalyticBridge` CERTIFICATE ENGINE (`ALL` AND `5:3`)
    6.1 Symbolic Bernstein Polynomial Non-Negativity (`0 ≤ Λ_E, Λ_O ≤ 1`)
    6.2 Subdivided Pythagorean Trig Table, Geometric Sum, & Discrete C² Envelope
    6.3 Integer Convex-Hull Tree & Lockstep Adaptive-Stride Leaf Checker
    6.4 Master End-to-End Theorems directly on `E34OE.distinctSumCount`
    ============================================================================ -/

section CertEngine
open E34OE Q QC

/-! ### 6.1 Symbolic Bernstein Non-Negativity on `[-1, 1]` -/

def qPow (a : Q) : Nat → Q
  | 0 => Q.one
  | k + 1 => qPow a k * a

theorem qPow_nonneg {a : Q} (ha : Q.zero ≤q a) : ∀ k, Q.zero ≤q qPow a k
  | 0 => by simp only [qPow, Q.zero, Q.one, Q.ofInt, Q.le]; decide
  | k + 1 =>
    Q.le_of_eq_of_le (Q.zero_mul a).symm (Q.mul_le_mul_of_nonneg_right ha (qPow_nonneg ha k))

theorem qPow_pos {a : Q} (ha : 0 < a.p) : ∀ k, 0 < (qPow a k).p
  | 0 => by simp only [qPow, Q.one, Q.ofInt]; omega
  | k + 1 => by
    have ih := qPow_pos ha k
    simp only [qPow, Q.mul_def, Q.mul]; exact Int.mul_pos ih ha

theorem qPow_ofInt (z : Int) : ∀ k : Nat, qPow (Q.ofInt z) k ≈ Q.ofInt (z ^ k)
  | 0 => by simp only [qPow, Int.pow_zero, Q.one, Q.ofInt, Q.eq]
  | k + 1 => by
    have ih := qPow_ofInt z k
    have h1 := Q.mul_eq_mul ih (Q.eq_refl (Q.ofInt z))
    have h2 : Q.ofInt (z ^ k) * Q.ofInt z ≈ Q.ofInt (z ^ (k + 1)) := by
      simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq, Int.pow_succ, Int.mul_one]
    exact Q.eq_trans h1 h2

def polyEvalInt : List Int → Q → Q
  | [], _ => Q.zero
  | c :: cs, u => Q.ofInt c + u * polyEvalInt cs u

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (a : Int) : List Int → List Int
  | [] => []
  | x :: xs => (a * x) :: polyScale a xs

def polySub (p q : List Int) : List Int := polyAdd p (polyScale (-1) q)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul (polyPow p k) p

def polyTrimRev : List Int → List Int
  | [] => []
  | 0 :: xs => polyTrimRev xs
  | xs => xs

def polyTrim (p : List Int) : List Int := (polyTrimRev p.reverse).reverse

theorem polyEvalInt_add (p q : List Int) (u : Q) :
    polyEvalInt (polyAdd p q) u ≈ polyEvalInt p u + polyEvalInt q u := by
  induction p generalizing q with
  | nil => simp only [polyAdd, polyEvalInt]; exact (Q.zero_add _).symm
  | cons x xs ih =>
    cases q with
    | nil => simp only [polyAdd, polyEvalInt]; exact (Q.add_zero _).symm
    | cons y ys =>
      simp only [polyAdd, polyEvalInt]
      have hih := ih ys
      have h1 : Q.ofInt (x + y) + u * polyEvalInt (polyAdd xs ys) u ≈
          Q.ofInt (x + y) + u * (polyEvalInt xs u + polyEvalInt ys u) :=
        Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl u) hih)
      have h2 : Q.ofInt (x + y) + u * (polyEvalInt xs u + polyEvalInt ys u) ≈
          (Q.ofInt x + u * polyEvalInt xs u) + (Q.ofInt y + u * polyEvalInt ys u) := by
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
      exact Q.eq_trans h1 h2

theorem polyEvalInt_scale (a : Int) (p : List Int) (u : Q) :
    polyEvalInt (polyScale a p) u ≈ Q.ofInt a * polyEvalInt p u := by
  induction p with
  | nil => simp only [polyScale, polyEvalInt]; exact (Q.mul_zero _).symm
  | cons x xs ih =>
    simp only [polyScale, polyEvalInt]
    have h1 := Q.add_eq_add (Q.eq_refl (Q.ofInt (a * x))) (Q.mul_eq_mul (Q.eq_refl u) ih)
    have h2 : Q.ofInt (a * x) + u * (Q.ofInt a * polyEvalInt xs u) ≈
        Q.ofInt a * (Q.ofInt x + u * polyEvalInt xs u) := by
      simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
    exact Q.eq_trans h1 h2

theorem polyEvalInt_sub (p q : List Int) (u : Q) :
    polyEvalInt (polySub p q) u ≈ polyEvalInt p u - polyEvalInt q u := by
  unfold polySub
  have h1 := Q.eq_trans (polyEvalInt_add p (polyScale (-1) q) u)
    (Q.add_eq_add (Q.eq_refl _) (polyEvalInt_scale (-1) q u))
  have h2 : polyEvalInt p u + Q.ofInt (-1) * polyEvalInt q u ≈ polyEvalInt p u - polyEvalInt q u := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
  exact Q.eq_trans h1 h2

theorem polyEvalInt_mul (p q : List Int) (u : Q) :
    polyEvalInt (polyMul p q) u ≈ polyEvalInt p u * polyEvalInt q u := by
  induction p with
  | nil => simp only [polyMul, polyEvalInt]; exact (Q.zero_mul _).symm
  | cons x xs ih =>
    simp only [polyMul, polyEvalInt]
    have h1 := polyEvalInt_add (polyScale x q) (0 :: polyMul xs q) u
    have h2 : polyEvalInt (0 :: polyMul xs q) u ≈ u * (polyEvalInt xs u * polyEvalInt q u) := by
      simp only [polyEvalInt]
      exact Q.eq_trans (Q.zero_add _) (Q.mul_eq_mul (Q.eq_refl u) ih)
    have h3 := Q.eq_trans h1 (Q.add_eq_add (polyEvalInt_scale x q u) h2)
    have h4 : Q.ofInt x * polyEvalInt q u + u * (polyEvalInt xs u * polyEvalInt q u) ≈
        (Q.ofInt x + u * polyEvalInt xs u) * polyEvalInt q u := by
      simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul]; grind
    exact Q.eq_trans h3 h4

theorem polyEvalInt_pow (p : List Int) (k : Nat) (u : Q) :
    polyEvalInt (polyPow p k) u ≈ qPow (polyEvalInt p u) k := by
  induction k with
  | zero =>
    simp only [polyPow, polyEvalInt, qPow]
    exact Q.eq_trans (Q.add_eq_add (Q.eq_refl Q.one) (Q.mul_zero u)) (Q.add_zero Q.one)
  | succ k ih =>
    simp only [polyPow, qPow]
    exact Q.eq_trans (polyEvalInt_mul (polyPow p k) p u) (Q.mul_eq_mul ih (Q.eq_refl _))

theorem polyEvalInt_append_zero (p : List Int) (u : Q) :
    polyEvalInt (p ++ [0]) u ≈ polyEvalInt p u := by
  induction p with
  | nil =>
    simp only [List.nil_append, polyEvalInt]
    exact Q.eq_trans (Q.zero_add _) (Q.mul_zero u)
  | cons x xs ih =>
    simp only [List.cons_append, polyEvalInt]
    exact Q.add_eq_add (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl u) ih)

theorem polyEvalInt_trim (p : List Int) (u : Q) :
    polyEvalInt (polyTrim p) u ≈ polyEvalInt p u := by
  unfold polyTrim
  have hrev : ∀ l : List Int, polyEvalInt (polyTrimRev l).reverse u ≈ polyEvalInt l.reverse u := by
    intro l
    induction l with
    | nil => exact Q.eq_refl _
    | cons x xs ih =>
      cases x with
      | ofNat k =>
        cases k with
        | zero =>
          simp only [Int.ofNat_zero, polyTrimRev, List.reverse_cons]
          exact Q.eq_trans ih (polyEvalInt_append_zero xs.reverse u).symm
        | succ _ => exact Q.eq_refl _
      | negSucc _ => exact Q.eq_refl _
  have h := hrev p.reverse
  rwa [List.reverse_reverse] at h

/-- Exact Chebyshev polynomial `T_m(u)` in monomial `Int` coefficients. -/
def chebMono : Nat → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | m + 2 => polySub (polyMul [0, 2] (chebMono (m + 1))) (chebMono m)

theorem polyEvalInt_chebMono (u : Q) : ∀ m : Nat, polyEvalInt (chebMono m) u ≈ chebPoly m u
  | 0 => by
    simp only [chebMono, chebPoly, polyEvalInt]
    exact Q.eq_trans (Q.add_eq_add (Q.eq_refl Q.one) (Q.mul_zero u)) (Q.add_zero Q.one)
  | 1 => by
    simp only [chebMono, chebPoly, polyEvalInt]
    have h1 : Q.ofInt 1 + u * Q.zero ≈ Q.one := Q.eq_trans (Q.add_eq_add (Q.eq_refl Q.one) (Q.mul_zero u)) (Q.add_zero Q.one)
    exact Q.eq_trans (Q.zero_add _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl u) h1) (Q.mul_one u))
  | m + 2 => by
    simp only [chebMono, chebPoly]
    have ih1 := polyEvalInt_chebMono u (m + 1)
    have ih0 := polyEvalInt_chebMono u m
    have h2u : polyEvalInt [0, 2] u ≈ Q.ofInt 2 * u := by
      simp only [polyEvalInt, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
    have hsub := polyEvalInt_sub (polyMul [0, 2] (chebMono (m + 1))) (chebMono m) u
    have hmul := Q.eq_trans (polyEvalInt_mul [0, 2] (chebMono (m + 1)) u) (Q.mul_eq_mul h2u ih1)
    exact Q.eq_trans hsub (Q.sub_eq_sub hmul ih0)

/-- Convert cosine coefficients `[c_0, c_1, ..., c_K]` to monomial polynomial `∑ c_m T_m(u)`. -/
def trigToPolyAux (idx : Nat) : List Int → List Int
  | [] => []
  | c :: cs => polyAdd (polyScale c (chebMono idx)) (trigToPolyAux (idx + 1) cs)

def trigToPoly (cs : List Int) : List Int := trigToPolyAux 0 cs

theorem polyEvalInt_trigToPolyAux (z : QC) (hu : normSq z ≈ Q.one) (s : Nat) :
    ∀ (idx : Nat) (cs : List Int),
      polyEvalInt (trigToPolyAux idx cs) (pow z s).re ≈
        Q.sumRange (fun j => Q.ofInt (cs.getD j 0) * (pow z ((idx + j) * s)).re) cs.length := by
  intro idx cs
  induction cs generalizing idx with
  | nil => exact Q.eq_refl _
  | cons c cs ih =>
    simp only [trigToPolyAux, List.length_cons]
    have hsp := Q.sumRange_split (fun j => Q.ofInt ((c :: cs).getD j 0) * (pow z ((idx + j) * s)).re) 1 cs.length
    have hlen : 1 + cs.length = cs.length + 1 := by omega
    rw [hlen] at hsp
    have h0 : Q.sumRange (fun j => Q.ofInt ((c :: cs).getD j 0) * (pow z ((idx + j) * s)).re) 1 ≈
        Q.ofInt c * (pow z (idx * s)).re := by
      simp only [Q.sumRange, List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      exact Q.zero_add _
    have htail : Q.sumRange (fun i => Q.ofInt ((c :: cs).getD (1 + i) 0) * (pow z ((idx + (1 + i)) * s)).re) cs.length ≈
        Q.sumRange (fun j => Q.ofInt (cs.getD j 0) * (pow z ((idx + 1 + j) * s)).re) cs.length := by
      apply Q.sumRange_eq; intro j _
      have e1 : 1 + j = j + 1 := by omega
      have e2 : idx + (j + 1) = idx + 1 + j := by omega
      rw [e1, e2]; simp only [List.getD, List.getElem?_cons_succ]; exact Q.eq_refl _
    have hcheb : polyEvalInt (chebMono idx) (pow z s).re ≈ (pow z (idx * s)).re := by
      have hc := polyEvalInt_chebMono (pow z s).re idx
      have hre := re_pow_eq_cheb (pow z s) (normSq_pow z hu s) idx
      have hpm := pow_mul z s idx
      have hcomm : s * idx = idx * s := Nat.mul_comm s idx
      rw [hcomm] at hpm
      exact Q.eq_trans hc (Q.eq_trans hre.symm hpm.1.symm)
    have hhead : polyEvalInt (polyScale c (chebMono idx)) (pow z s).re ≈ Q.ofInt c * (pow z (idx * s)).re :=
      Q.eq_trans (polyEvalInt_scale c (chebMono idx) _) (Q.mul_eq_mul (Q.eq_refl _) hcheb)
    have hadd := polyEvalInt_add (polyScale c (chebMono idx)) (trigToPolyAux (idx + 1) cs) (pow z s).re
    exact Q.eq_trans hadd (Q.eq_trans (Q.add_eq_add hhead (ih (idx + 1))) (Q.eq_trans (Q.add_eq_add h0.symm htail.symm) hsp.symm))

theorem polyEvalInt_trigToPoly (cs : List Int) (z : QC) (hu : normSq z ≈ Q.one) (s : Nat) :
    polyEvalInt (trigToPoly cs) (pow z s).re ≈
      Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) cs.length := by
  have h := polyEvalInt_trigToPolyAux z hu s 0 cs
  refine Q.eq_trans h (Q.sumRange_eq _ _ cs.length fun m _ => ?_)
  simp only [Nat.zero_add]; exact Q.eq_refl _

/-- Scale polynomial variable: `D^d * p(x / D)` where `d = p.length - 1`. -/
def polySubstScaleAux (D : Int) : Nat → List Int → List Int
  | _, [] => []
  | d, c :: cs => (c * D ^ d) :: polySubstScaleAux D (d - 1) cs

def polySubstScale (D : Int) (p : List Int) : List Int :=
  polySubstScaleAux D (p.length - 1) p

theorem polyEvalInt_substScaleAux (D : Int) (u : Q) :
    ∀ (p : List Int) (d : Nat), p.length ≤ d + 1 →
      polyEvalInt (polySubstScaleAux D d p) (Q.ofInt D * u) ≈
        Q.ofInt (D ^ d) * polyEvalInt p u := by
  intro p
  induction p with
  | nil => intro d _; simp only [polySubstScaleAux, polyEvalInt]; exact (Q.mul_zero _).symm
  | cons c cs ih =>
    intro d hd
    simp only [polySubstScaleAux, polyEvalInt]
    cases cs with
    | nil =>
      simp only [polySubstScaleAux, polyEvalInt]
      have h1 : Q.ofInt (c * D ^ d) + (Q.ofInt D * u) * Q.zero ≈ Q.ofInt (c * D ^ d) :=
        Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero _)) (Q.add_zero _)
      have h2 : Q.ofInt (D ^ d) * (Q.ofInt c + u * Q.zero) ≈ Q.ofInt (c * D ^ d) := by
        simp only [Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
      exact Q.eq_trans h1 h2.symm
    | cons c2 cs2 =>
      have hd1 : 1 ≤ d := by simp only [List.length_cons] at hd; omega
      have hih := ih (d - 1) (by simp only [List.length_cons] at hd ⊢; omega)
      have hpow : D * D ^ (d - 1) = D ^ d := by
        have e : d = (d - 1) + 1 := by omega
        conv => rhs; rw [e]
        rw [Int.pow_succ, Int.mul_comm]
      have h1 := Q.add_eq_add (Q.eq_refl (Q.ofInt (c * D ^ d))) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt D * u)) hih)
      have h2 : Q.ofInt (c * D ^ d) + (Q.ofInt D * u) * (Q.ofInt (D ^ (d - 1)) * polyEvalInt (c2 :: cs2) u) ≈
          Q.ofInt (D ^ d) * (Q.ofInt c + u * polyEvalInt (c2 :: cs2) u) := by
        have hdd : Q.ofInt D * Q.ofInt (D ^ (d - 1)) ≈ Q.ofInt (D ^ d) := by
          rw [← hpow]; simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.mul] at hdd ⊢; grind
      exact Q.eq_trans h1 h2

/-- Expand Bernstein combination `∑_{k=0}^d cs[k] * (b - x)^(d - k) * (x - a)^k` to monomials. -/
def bernExpandAux (a b : Int) (d k : Nat) : List Int → List Int
  | [] => []
  | c :: cs =>
    polyAdd (polyScale c (polyMul (polyPow [b, -1] (d - k)) (polyPow [-a, 1] k)))
            (bernExpandAux a b d (k + 1) cs)

def bernExpand (a b : Int) (d : Nat) (cs : List Int) : List Int :=
  bernExpandAux a b d 0 cs

theorem polyEvalInt_bernExpandAux_nonneg (a b : Int) (d : Nat) (x : Q)
    (hax : Q.ofInt a ≤q x) (hxb : x ≤q Q.ofInt b) :
    ∀ (k : Nat) (cs : List Int), (∀ c ∈ cs, 0 ≤ c) → Q.zero ≤q polyEvalInt (bernExpandAux a b d k cs) x := by
  intro k cs
  induction cs generalizing k with
  | nil => intro _; exact Q.le_refl Q.zero
  | cons c cs ih =>
    intro hall
    have hc : 0 ≤ c := hall c List.mem_cons_self
    have htail := ih (k + 1) (fun y hy => hall y (List.mem_cons_of_mem c hy))
    simp only [bernExpandAux]
    have hbx : polyEvalInt [b, -1] x ≈ Q.ofInt b - x := by
      simp only [polyEvalInt, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hxa : polyEvalInt [-a, 1] x ≈ x - Q.ofInt a := by
      simp only [polyEvalInt, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hbx_nn : Q.zero ≤q polyEvalInt [b, -1] x :=
      Q.le_of_le_of_eq (Q.le_of_eq_of_le (Q.sub_self x).symm (Q.sub_le_sub hxb (Q.le_refl x))) hbx.symm
    have hxa_nn : Q.zero ≤q polyEvalInt [-a, 1] x :=
      Q.le_of_le_of_eq (Q.le_of_eq_of_le (Q.sub_self (Q.ofInt a)).symm (Q.sub_le_sub hax (Q.le_refl _))) hxa.symm
    have hp1 : Q.zero ≤q polyEvalInt (polyPow [b, -1] (d - k)) x :=
      Q.le_of_le_of_eq (qPow_nonneg hbx_nn (d - k)) (polyEvalInt_pow [b, -1] (d - k) x).symm
    have hp2 : Q.zero ≤q polyEvalInt (polyPow [-a, 1] k) x :=
      Q.le_of_le_of_eq (qPow_nonneg hxa_nn k) (polyEvalInt_pow [-a, 1] k x).symm
    have hprod : Q.zero ≤q polyEvalInt (polyMul (polyPow [b, -1] (d - k)) (polyPow [-a, 1] k)) x :=
      Q.le_of_le_of_eq (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hp2 hp1))
        (polyEvalInt_mul _ _ x).symm
    have hterm : Q.zero ≤q polyEvalInt (polyScale c (polyMul (polyPow [b, -1] (d - k)) (polyPow [-a, 1] k))) x :=
      Q.le_of_le_of_eq
        (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; omega) hprod))
        (polyEvalInt_scale c _ x).symm
    exact Q.le_of_le_of_eq (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hterm htail))
      (polyEvalInt_add _ _ x).symm

/-- Dyadic Bernstein non-negativity certificate for a polynomial on `[-1, 1]`. -/
structure BernCert where
  D : Nat
  pieces : List (Int × Int × List Int)
  deriving Repr

def checkBernPieces (pScaled : List Int) (d : Nat) (cur target : Int) : List (Int × Int × List Int) → Bool
  | [] => cur == target
  | (a, b, cs) :: rest =>
    (a == cur) && (a < b) && (cs.length == d + 1) && (cs.all (fun c => 0 ≤ c)) &&
    (polyTrim (bernExpand a b d cs) == polyTrim (polyScale ((b - a) ^ d) pScaled)) &&
    checkBernPieces pScaled d b target rest

def checkBernCert (p : List Int) (cert : BernCert) : Bool :=
  (0 < cert.D) &&
  let d := p.length - 1
  let pScaled := polySubstScale (cert.D : Int) p
  checkBernPieces pScaled d (-(cert.D : Int)) (cert.D : Int) cert.pieces

theorem checkBernCert_sound (p : List Int) (cert : BernCert)
    (hok : checkBernCert p cert = true) :
    ∀ u : Q, -Q.one ≤q u → u ≤q Q.one → Q.zero ≤q polyEvalInt p u := by
  unfold checkBernCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hDpos, hpcs⟩ := hok
  let d := p.length - 1
  let D_int : Int := (cert.D : Int)
  let pScaled := polySubstScale D_int p
  intro u huLo huHi
  let x := Q.ofInt D_int * u
  have hxLo : Q.ofInt (-D_int) ≤q x := by
    have hDnn : Q.zero ≤q Q.ofInt D_int := by simp only [Q.zero, Q.ofInt, Q.le, D_int]; omega
    have hm := Q.mul_le_mul_of_nonneg_left hDnn huLo
    have hL : Q.ofInt (-D_int) ≈ Q.ofInt D_int * (-Q.one) := by
      simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.eq, Q.mul, Q.neg]; grind
    exact Q.le_of_eq_of_le hL hm
  have hxHi : x ≤q Q.ofInt D_int := by
    have hDnn : Q.zero ≤q Q.ofInt D_int := by simp only [Q.zero, Q.ofInt, Q.le, D_int]; omega
    have hm := Q.mul_le_mul_of_nonneg_left hDnn huHi
    exact Q.le_of_le_of_eq hm (Q.mul_one _)
  -- Walk the tiling pieces to find the one covering x!
  have hwalk2 : ∀ (cur : Int) (pcs : List (Int × Int × List Int)),
      checkBernPieces pScaled d cur D_int pcs = true →
      (Q.ofInt cur ≤q x ∧ x ≤q Q.ofInt D_int) →
      (pcs = [] → False) →
      Q.zero ≤q polyEvalInt pScaled x := by
    intro cur pcs
    induction pcs generalizing cur with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons pc rest ih =>
      rcases pc with ⟨a, b, cs⟩
      intro h ⟨hlo, hhi⟩ _
      simp only [checkBernPieces, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ha_eq, hab⟩, _⟩, hcs_nn⟩, htrim⟩, hrest⟩ := h
      subst ha_eq
      rcases Q.le_total x (Q.ofInt b) with hxb | hbx
      · -- x ∈ [a, b]: Bernstein expansion proves 0 ≤ (b - a)^d * polyEvalInt pScaled x!
        have hnn_b : Q.zero ≤q polyEvalInt (bernExpand a b d cs) x :=
          polyEvalInt_bernExpandAux_nonneg a b d x hlo hxb 0 cs (fun c hc => hcs_nn c hc)
        have heq_t : polyEvalInt (bernExpand a b d cs) x ≈ polyEvalInt (polyScale ((b - a) ^ d) pScaled) x :=
          Q.eq_trans (polyEvalInt_trim _ x).symm (htrim ▸ polyEvalInt_trim _ x)
        have hnn_s := Q.le_of_le_of_eq hnn_b (Q.eq_trans heq_t (polyEvalInt_scale ((b - a) ^ d) pScaled x))
        have hpos_ba : (0 : Int) < (b - a) ^ d := by
          clear hnn_b heq_t hnn_s hrest htrim hcs_nn hlo hhi hxb hpcs
          induction d with
          | zero => simp
          | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
        have hmul_zero : Q.ofInt ((b - a) ^ d) * Q.zero ≤q Q.ofInt ((b - a) ^ d) * polyEvalInt pScaled x :=
          Q.le_of_eq_of_le (Q.mul_zero _) hnn_s
        exact Q_le_of_mul_le_mul_pos (by simp only [Q.ofInt]; exact hpos_ba) hmul_zero
      · -- x ≥ b: if rest = [], then b = D_int so x ≈ b and we still sit in [a, b]!
        cases rest with
        | nil =>
          simp only [checkBernPieces, beq_iff_eq] at hrest
          subst hrest
          have hxb : x ≤q Q.ofInt D_int := hhi
          have hnn_b : Q.zero ≤q polyEvalInt (bernExpand a D_int d cs) x :=
            polyEvalInt_bernExpandAux_nonneg a D_int d x hlo hxb 0 cs (fun c hc => hcs_nn c hc)
          have heq_t : polyEvalInt (bernExpand a D_int d cs) x ≈ polyEvalInt (polyScale ((D_int - a) ^ d) pScaled) x :=
            Q.eq_trans (polyEvalInt_trim _ x).symm (htrim ▸ polyEvalInt_trim _ x)
          have hnn_s := Q.le_of_le_of_eq hnn_b (Q.eq_trans heq_t (polyEvalInt_scale ((D_int - a) ^ d) pScaled x))
          have hpos_ba : (0 : Int) < (D_int - a) ^ d := by
            clear hnn_b heq_t hnn_s htrim hcs_nn hlo hhi hxb hpcs
            induction d with
            | zero => simp
            | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
          exact Q_le_of_mul_le_mul_pos (by simp only [Q.ofInt]; exact hpos_ba) (Q.le_of_eq_of_le (Q.mul_zero _) hnn_s)
        | cons pc2 rest2 =>
          exact ih b hrest ⟨hbx, hhi⟩ (by intro hc; cases hc)
  have hne : cert.pieces ≠ [] := by
    intro hemp; rw [hemp] at hpcs
    simp only [checkBernPieces, beq_iff_eq] at hpcs; omega
  have hpS_nn : Q.zero ≤q polyEvalInt pScaled x := hwalk2 (-D_int) cert.pieces hpcs ⟨hxLo, hxHi⟩ hne
  have hsub := polyEvalInt_substScaleAux D_int u p d (by simp only [d]; omega)
  have hnn_mul : Q.ofInt (D_int ^ d) * Q.zero ≤q Q.ofInt (D_int ^ d) * polyEvalInt p u :=
    Q.le_of_eq_of_le (Q.mul_zero _) (Q.le_of_le_of_eq hpS_nn hsub)
  have hpos_D : (0 : Int) < D_int ^ d := by
    clear hnn_mul hsub hpS_nn hwalk2 hpcs hxLo hxHi
    induction d with
    | zero => simp
    | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by dsimp [D_int]; omega)
  exact Q_le_of_mul_le_mul_pos (by simp only [Q.ofInt]; exact hpos_D) hnn_mul

/-- Parity-split cosine kernel `Λ(z, s) = Λ_+(z, s) + (-1)^s Λ_-(z, s)` divided by `a_den`. -/
def parityKernel (a_den : Nat) (hden : 0 < a_den) (ap_nums am_nums : List Int) (z : QC) (s : Nat) : Q :=
  let c : Nat → Int := fun m =>
    if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0
    else ap_nums.getD m 0 - am_nums.getD m 0
  Q.divPos (Q.sumRange (fun m => Q.ofInt (c m) * (pow z (m * s)).re) ap_nums.length)
           (Q.ofNat a_den) (by simp only [Q.ofNat]; omega)

theorem parityKernel_eq_split (a_den : Nat) (hden : 0 < a_den) (ap_nums am_nums : List Int)
    (_hlen : ap_nums.length = am_nums.length) (z : QC) (s : Nat) :
    parityKernel a_den hden ap_nums am_nums z s ≈
      Q.sumRange (fun m => Q.divPos (Q.ofInt (ap_nums.getD m 0)) (Q.ofNat a_den) (by simp only [Q.ofNat]; omega) * (pow z (m * s)).re) ap_nums.length +
      paritySign s * Q.sumRange (fun m => Q.divPos (Q.ofInt (am_nums.getD m 0)) (Q.ofNat a_den) (by simp only [Q.ofNat]; omega) * (pow z (m * s)).re) ap_nums.length := by
  have hdpos : 0 < (Q.ofNat a_den).p := by simp only [Q.ofNat]; omega
  unfold parityKernel
  have hfactor : ∀ (f : Nat → Q),
      Q.divPos (Q.sumRange f ap_nums.length) (Q.ofNat a_den) hdpos ≈
      Q.sumRange (fun m => Q.divPos (f m) (Q.ofNat a_den) hdpos) ap_nums.length := fun f => by
    unfold Q.divPos
    have h1 := Q.mul_comm (Q.sumRange f ap_nums.length) (Q.invPos (Q.ofNat a_den) hdpos)
    have h2 := Q.sumRange_mul_left (Q.invPos (Q.ofNat a_den) hdpos) f ap_nums.length
    have h3 := Q.sumRange_eq (fun m => Q.invPos (Q.ofNat a_den) hdpos * f m)
      (fun m => f m * Q.invPos (Q.ofNat a_den) hdpos) ap_nums.length (fun m _ => Q.mul_comm _ _)
    exact Q.eq_trans h1 (Q.eq_trans h2.symm h3)
  let c : Nat → Int := fun m =>
    if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0
    else ap_nums.getD m 0 - am_nums.getD m 0
  have h1 := hfactor (fun m => Q.ofInt (c m) * (pow z (m * s)).re)
  have h2 := Q.sumRange_mul_left (paritySign s)
    (fun m => Q.divPos (Q.ofInt (am_nums.getD m 0)) (Q.ofNat a_den) hdpos * (pow z (m * s)).re) ap_nums.length
  have h3 := Q.sumRange_add
    (fun m => Q.divPos (Q.ofInt (ap_nums.getD m 0)) (Q.ofNat a_den) hdpos * (pow z (m * s)).re)
    (fun m => paritySign s * (Q.divPos (Q.ofInt (am_nums.getD m 0)) (Q.ofNat a_den) hdpos * (pow z (m * s)).re)) ap_nums.length
  refine Q.eq_trans h1 (Q.eq_trans ?_ (Q.eq_trans h3 (Q.add_eq_add (Q.eq_refl _) h2)))
  apply Q.sumRange_eq; intro m _
  dsimp [c]; unfold paritySign
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
  simp only [hs, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
  (simp only [Q.divPos, Q.invPos, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)

def zipAddInt : List Int → List Int → List Int
  | [], [] => []
  | a :: as, b :: bs => (a + b) :: zipAddInt as bs
  | _, _ => []

def zipSubInt : List Int → List Int → List Int
  | [], [] => []
  | a :: as, b :: bs => (a - b) :: zipSubInt as bs
  | _, _ => []

theorem zipAddInt_getD : ∀ (l1 l2 : List Int), l1.length = l2.length →
    ∀ m, (zipAddInt l1 l2).getD m 0 = l1.getD m 0 + l2.getD m 0
  | [], [], _, m => by simp [zipAddInt]
  | a :: as, b :: bs, hlen, 0 => by simp [zipAddInt]
  | a :: as, b :: bs, hlen, m + 1 => by
    simp only [zipAddInt, List.getD, List.getElem?_cons_succ]
    exact zipAddInt_getD as bs (by simp at hlen; omega) m

theorem zipAddInt_len : ∀ (l1 l2 : List Int), l1.length = l2.length → (zipAddInt l1 l2).length = l1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, hlen => by simp only [zipAddInt, List.length_cons, zipAddInt_len as bs (by simp at hlen; omega)]

theorem zipSubInt_getD : ∀ (l1 l2 : List Int), l1.length = l2.length →
    ∀ m, (zipSubInt l1 l2).getD m 0 = l1.getD m 0 - l2.getD m 0
  | [], [], _, m => by simp [zipSubInt]
  | a :: as, b :: bs, hlen, 0 => by simp [zipSubInt]
  | a :: as, b :: bs, hlen, m + 1 => by
    simp only [zipSubInt, List.getD, List.getElem?_cons_succ]
    exact zipSubInt_getD as bs (by simp at hlen; omega) m

theorem zipSubInt_len : ∀ (l1 l2 : List Int), l1.length = l2.length → (zipSubInt l1 l2).length = l1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, hlen => by simp only [zipSubInt, List.length_cons, zipSubInt_len as bs (by simp at hlen; omega)]

/-- Master Symbolic Bernstein Kernel Soundness:
    4 `BernCert`s prove `0 ≤ Λ(z, s) ≤ 1` for EVERY unit `z : QC` and EVERY `s : Nat`! -/
def checkKernelCerts (a_den : Nat) (ap_nums am_nums : List Int)
    (bcE0 bcE1 bcO0 bcO1 : BernCert) : Bool :=
  (0 < a_den) && (ap_nums.length == am_nums.length) &&
  let pE := trigToPoly (zipAddInt ap_nums am_nums)
  let pO := trigToPoly (zipSubInt ap_nums am_nums)
  let pE1 := polySub [(a_den : Int)] pE
  let pO1 := polySub [(a_den : Int)] pO
  checkBernCert pE bcE0 && checkBernCert pE1 bcE1 &&
  checkBernCert pO bcO0 && checkBernCert pO1 bcO1

theorem checkKernelCerts_sound (a_den : Nat) (hden : 0 < a_den) (ap_nums am_nums : List Int)
    (bcE0 bcE1 bcO0 bcO1 : BernCert)
    (hok : checkKernelCerts a_den ap_nums am_nums bcE0 bcE1 bcO0 bcO1 = true) :
    ap_nums.length = am_nums.length ∧
    ∀ (z : QC), normSq z ≈ Q.one → ∀ s : Nat,
      Q.zero ≤q parityKernel a_den hden ap_nums am_nums z s ∧
      parityKernel a_den hden ap_nums am_nums z s ≤q Q.one := by
  unfold checkKernelCerts at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hlen : ap_nums.length = am_nums.length := hok.1.2
  have hE0 : checkBernCert (trigToPoly (zipAddInt ap_nums am_nums)) bcE0 = true := hok.2.1.1.1
  have hE1 : checkBernCert (polySub [(a_den : Int)] (trigToPoly (zipAddInt ap_nums am_nums))) bcE1 = true := hok.2.1.1.2
  have hO0 : checkBernCert (trigToPoly (zipSubInt ap_nums am_nums)) bcO0 = true := hok.2.1.2
  have hO1 : checkBernCert (polySub [(a_den : Int)] (trigToPoly (zipSubInt ap_nums am_nums))) bcO1 = true := hok.2.2
  refine ⟨hlen, fun z hu s => ?_⟩
  have hu_s : normSq (pow z s) ≈ Q.one := normSq_pow z hu s
  have hre_bd := Q.abs_le_iff.mp (unit_abs_re_le_one (pow z s) hu_s)
  have hdpos : 0 < (Q.ofNat a_den).p := by simp only [Q.ofNat]; omega
  have hdiv_bounds : ∀ (cs : List Int), cs.length = ap_nums.length →
      Q.zero ≤q polyEvalInt (trigToPoly cs) (pow z s).re →
      Q.zero ≤q polyEvalInt (polySub [(a_den : Int)] (trigToPoly cs)) (pow z s).re →
      Q.zero ≤q Q.divPos (Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos ∧
      Q.divPos (Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos ≤q Q.one := by
    intro cs hcl h0 h1
    have htr := polyEvalInt_trigToPoly cs z hu s
    rw [hcl] at htr
    have hsum0 : Q.zero ≤q Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length :=
      Q.le_of_le_of_eq h0 htr
    have hsub1 := polyEvalInt_sub [(a_den : Int)] (trigToPoly cs) (pow z s).re
    have hconst : polyEvalInt [(a_den : Int)] (pow z s).re ≈ Q.ofNat a_den := by
      simp only [polyEvalInt, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, Q.eq, Q.add, Q.mul]; grind
    have hsum1 : Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length ≤q Q.ofNat a_den := by
      have hge := Q.le_of_le_of_eq h1 (Q.eq_trans hsub1 (Q.sub_eq_sub hconst htr))
      have hadd := Q.add_le_add hge (Q.le_refl (Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length))
      have hL : Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length ≈
          Q.zero + Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length := (Q.zero_add _).symm
      have hR : (Q.ofNat a_den - Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length) +
          Q.sumRange (fun m => Q.ofInt (cs.getD m 0) * (pow z (m * s)).re) ap_nums.length ≈ Q.ofNat a_den := by
        simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hadd hR)
    have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat a_den) hdpos := by
      simp only [Q.invPos, Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    constructor
    · unfold Q.divPos
      exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hinv_nn hsum0)
    · unfold Q.divPos
      exact Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right hinv_nn hsum1) (Q.mul_invPos (Q.ofNat a_den) hdpos)
  unfold parityKernel
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · have heq : Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0 else ap_nums.getD m 0 - am_nums.getD m 0) * (pow z (m * s)).re) ap_nums.length ≈
        Q.sumRange (fun m => Q.ofInt ((zipAddInt ap_nums am_nums).getD m 0) * (pow z (m * s)).re) ap_nums.length := by
      apply Q.sumRange_eq; intro m _
      simp only [hs, ↓reduceIte, zipAddInt_getD ap_nums am_nums hlen m]; exact Q.eq_refl _
    have hbd := hdiv_bounds (zipAddInt ap_nums am_nums) (zipAddInt_len ap_nums am_nums hlen)
      (checkBernCert_sound _ bcE0 hE0 _ hre_bd.1 hre_bd.2)
      (checkBernCert_sound _ bcE1 hE1 _ hre_bd.1 hre_bd.2)
    have hdeq : Q.divPos (Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0 else ap_nums.getD m 0 - am_nums.getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos ≈
        Q.divPos (Q.sumRange (fun m => Q.ofInt ((zipAddInt ap_nums am_nums).getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos :=
      Q.mul_eq_mul heq (Q.eq_refl _)
    exact ⟨Q.le_of_le_of_eq hbd.1 hdeq.symm, Q.le_of_eq_of_le hdeq hbd.2⟩
  · have heq : Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0 else ap_nums.getD m 0 - am_nums.getD m 0) * (pow z (m * s)).re) ap_nums.length ≈
        Q.sumRange (fun m => Q.ofInt ((zipSubInt ap_nums am_nums).getD m 0) * (pow z (m * s)).re) ap_nums.length := by
      apply Q.sumRange_eq; intro m _
      simp only [hs, show 1 = 0 ↔ False by decide, ↓reduceIte, zipSubInt_getD ap_nums am_nums hlen m]; exact Q.eq_refl _
    have hbd := hdiv_bounds (zipSubInt ap_nums am_nums) (zipSubInt_len ap_nums am_nums hlen)
      (checkBernCert_sound _ bcO0 hO0 _ hre_bd.1 hre_bd.2)
      (checkBernCert_sound _ bcO1 hO1 _ hre_bd.1 hre_bd.2)
    have hdeq : Q.divPos (Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then ap_nums.getD m 0 + am_nums.getD m 0 else ap_nums.getD m 0 - am_nums.getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos ≈
        Q.divPos (Q.sumRange (fun m => Q.ofInt ((zipSubInt ap_nums am_nums).getD m 0) * (pow z (m * s)).re) ap_nums.length) (Q.ofNat a_den) hdpos :=
      Q.mul_eq_mul heq (Q.eq_refl _)
    exact ⟨Q.le_of_le_of_eq hbd.1 hdeq.symm, Q.le_of_eq_of_le hdeq hbd.2⟩

/-! ### 6.2 Subdivided Pythagorean Trig Table (`SC = 10¹⁵`), Geometric Sum, & Discrete C² Envelope -/

def SC : Nat := 1000000000000000
def SF : Nat := 1000000000
def SX : Nat := 1000000
def SA : Nat := 1000000
def SB : Nat := 65536000

theorem SC_pos : 0 < SC := by decide
theorem SF_pos : 0 < SF := by decide
theorem SX_pos : 0 < SX := by decide
theorem SA_pos : 0 < SA := by decide
theorem SB_pos : 0 < SB := by decide

def qOfScaled (x : Int) (S : Nat) (hS : 0 < S) : Q := ⟨x, S, hS⟩
def qcOfInt (p : Int × Int) : QC := ⟨⟨p.1, SC, SC_pos⟩, ⟨p.2, SC, SC_pos⟩⟩

/-- Fast 2-integer rounding check: `|p' - (a * b) / SC| ≤ 1` in both coordinates (`normSq ≤ (2/SC)²`). -/
def checkMulSC (a b p' : Int × Int) : Bool :=
  let reM := a.1 * b.1 - a.2 * b.2
  let imM := a.1 * b.2 + a.2 * b.1
  let sc : Int := (SC : Int)
  (p'.1 * sc - reM).natAbs ≤ SC && (p'.2 * sc - imM).natAbs ≤ SC

theorem checkMulSC_sound (a b p' : Int × Int) (h : checkMulSC a b p' = true) :
    normSq (qcOfInt p' - qcOfInt a * qcOfInt b) ≤q
      qOfScaled 2 SC SC_pos * qOfScaled 2 SC SC_pos := by
  unfold checkMulSC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hre, him⟩ := h
  let d1 : Int := p'.1 * (SC : Int) - (a.1 * b.1 - a.2 * b.2)
  let d2 : Int := p'.2 * (SC : Int) - (a.1 * b.2 + a.2 * b.1)
  have hre_sq : d1 * d1 ≤ (SC : Int) * (SC : Int) := by
    have h1 : -(SC : Int) ≤ d1 := by dsimp [d1]; omega
    have h2 : d1 ≤ (SC : Int) := by dsimp [d1]; omega
    have h3 : 0 ≤ ((SC : Int) - d1) * ((SC : Int) + d1) := Int.mul_nonneg (by omega) (by omega)
    grind
  have him_sq : d2 * d2 ≤ (SC : Int) * (SC : Int) := by
    have h1 : -(SC : Int) ≤ d2 := by dsimp [d2]; omega
    have h2 : d2 ≤ (SC : Int) := by dsimp [d2]; omega
    have h3 : 0 ≤ ((SC : Int) - d2) * ((SC : Int) + d2) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hsc2_nn : (0 : Int) ≤ (SC : Int) * (SC : Int) := Int.mul_nonneg (by omega) (by omega)
  have hsum : d1 * d1 + d2 * d2 ≤ 4 * ((SC : Int) * (SC : Int)) := by omega
  -- Prove normSq (qcOfInt p' - qcOfInt a * qcOfInt b) ≈ (d1^2 + d2^2) / SC^4 directly:
  have hsc4_pos : 0 < SC * SC * (SC * SC) := Nat.mul_pos (Nat.mul_pos SC_pos SC_pos) (Nat.mul_pos SC_pos SC_pos)
  have hL : normSq (qcOfInt p' - qcOfInt a * qcOfInt b) ≈ ⟨d1 * d1 + d2 * d2, SC * SC * (SC * SC), hsc4_pos⟩ := by
    have hr : (qcOfInt p' - qcOfInt a * qcOfInt b).re ≈ ⟨d1, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ := by
      simp only [d1, qcOfInt, QC.sub_def, QC.mul_def, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
                 QC.sub, QC.mul, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    have hi : (qcOfInt p' - qcOfInt a * qcOfInt b).im ≈ ⟨d2, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ := by
      simp only [d2, qcOfInt, QC.sub_def, QC.mul_def, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
                 QC.sub, QC.mul, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    have hns := Q.add_eq_add (Q.mul_eq_mul hr hr) (Q.mul_eq_mul hi hi)
    have h2 : (⟨d1, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ * ⟨d1, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ +
        ⟨d2, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ * ⟨d2, SC * SC, Nat.mul_pos SC_pos SC_pos⟩ : Q) ≈
        ⟨d1 * d1 + d2 * d2, SC * SC * (SC * SC), hsc4_pos⟩ := by
      simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.eq_trans hns h2
  have hle : (⟨d1 * d1 + d2 * d2, SC * SC * (SC * SC), hsc4_pos⟩ : Q) ≤q
      qOfScaled 2 SC SC_pos * qOfScaled 2 SC SC_pos := by
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]; push_cast
    have hm := Int.mul_le_mul_of_nonneg_right hsum (Int.mul_nonneg (by omega : (0 : Int) ≤ SC) (by omega : (0 : Int) ≤ SC))
    grind
  exact Q.le_of_eq_of_le hL hle

/-- Exact check that `p0 : Int × Int` approximates `psi(tw_p / tw_q)` within `2 / SC`. -/
def checkPsiInit (tw_p tw_q : Nat) (p0 : Int × Int) : Bool :=
  let den : Int := (tw_q : Int) * (tw_q : Int) + (tw_p : Int) * (tw_p : Int)
  let reN : Int := (tw_q : Int) * (tw_q : Int) - (tw_p : Int) * (tw_p : Int)
  let imN : Int := 2 * (tw_p : Int) * (tw_q : Int)
  let sc : Int := (SC : Int)
  (p0.1 * den - reN * sc).natAbs ≤ den.natAbs &&
  (p0.2 * den - imN * sc).natAbs ≤ den.natAbs

theorem checkPsiInit_sound (tw_p tw_q : Nat) (hq : 0 < tw_q) (p0 : Int × Int)
    (h : checkPsiInit tw_p tw_q p0 = true) :
    normSq (qcOfInt p0 - psi ⟨(tw_p : Int), tw_q, hq⟩) ≤q
      qOfScaled 2 SC SC_pos * qOfScaled 2 SC SC_pos := by
  unfold checkPsiInit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hre, him⟩ := h
  let den : Int := (tw_q : Int) * (tw_q : Int) + (tw_p : Int) * (tw_p : Int)
  let reN : Int := (tw_q : Int) * (tw_q : Int) - (tw_p : Int) * (tw_p : Int)
  let imN : Int := 2 * (tw_p : Int) * (tw_q : Int)
  let d1 : Int := p0.1 * den - reN * (SC : Int)
  let d2 : Int := p0.2 * den - imN * (SC : Int)
  have hden_pos : 0 < den := by
    have : 0 < (tw_q : Int) * (tw_q : Int) := Int.mul_pos (by omega) (by omega)
    have : 0 ≤ (tw_p : Int) * (tw_p : Int) := Int.mul_nonneg (by omega) (by omega)
    dsimp [den]; omega
  have hden_nat : (den.toNat : Int) = den := Int.toNat_of_nonneg (by omega)
  have hre' : d1.natAbs ≤ den.natAbs := hre
  have him' : d2.natAbs ≤ den.natAbs := him
  have hre_sq : d1 * d1 ≤ den * den := by
    have h1 : -den ≤ d1 := by omega
    have h2 : d1 ≤ den := by omega
    have h3 : 0 ≤ (den - d1) * (den + d1) := Int.mul_nonneg (by omega) (by omega)
    grind
  have him_sq : d2 * d2 ≤ den * den := by
    have h1 : -den ≤ d2 := by omega
    have h2 : d2 ≤ den := by omega
    have h3 : 0 ≤ (den - d2) * (den + d2) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hden2_nn : 0 ≤ den * den := Int.mul_nonneg (by omega) (by omega)
  have hsum : d1 * d1 + d2 * d2 ≤ 4 * (den * den) := by omega
  have hden_toNat_pos : 0 < den.toNat := by omega
  have hD_pos : 0 < (SC * den.toNat) * (SC * den.toNat) :=
    Nat.mul_pos (Nat.mul_pos SC_pos hden_toNat_pos) (Nat.mul_pos SC_pos hden_toNat_pos)
  have hL : normSq (qcOfInt p0 - psi ⟨(tw_p : Int), tw_q, hq⟩) ≈
      ⟨d1 * d1 + d2 * d2, (SC * den.toNat) * (SC * den.toNat), hD_pos⟩ := by
    have hr : (qcOfInt p0 - psi ⟨(tw_p : Int), tw_q, hq⟩).re ≈ ⟨d1, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ := by
      simp only [d1, reN, qcOfInt, psi, QC.sub_def, Q.sub_def, Q.add_def, Q.neg_def, QC.sub, Q.sub, Q.add, Q.neg, Q.eq]
      push_cast; rw [show (((tw_q : Int) * (tw_q : Int) + (tw_p : Int) * (tw_p : Int)).toNat : Int) = den from hden_nat]
      dsimp [den]; grind
    have hi : (qcOfInt p0 - psi ⟨(tw_p : Int), tw_q, hq⟩).im ≈ ⟨d2, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ := by
      simp only [d2, imN, qcOfInt, psi, QC.sub_def, Q.sub_def, Q.add_def, Q.neg_def, QC.sub, Q.sub, Q.add, Q.neg, Q.eq]
      push_cast; rw [show (((tw_q : Int) * (tw_q : Int) + (tw_p : Int) * (tw_p : Int)).toNat : Int) = den from hden_nat]
      dsimp [den]; grind
    have hns := Q.add_eq_add (Q.mul_eq_mul hr hr) (Q.mul_eq_mul hi hi)
    have h2 : (⟨d1, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ * ⟨d1, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ +
        ⟨d2, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ * ⟨d2, SC * den.toNat, Nat.mul_pos SC_pos hden_toNat_pos⟩ : Q) ≈
        ⟨d1 * d1 + d2 * d2, (SC * den.toNat) * (SC * den.toNat), hD_pos⟩ := by
      simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.eq_trans hns h2
  have hle : (⟨d1 * d1 + d2 * d2, (SC * den.toNat) * (SC * den.toNat), hD_pos⟩ : Q) ≤q
      qOfScaled 2 SC SC_pos * qOfScaled 2 SC SC_pos := by
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]; push_cast; rw [hden_nat]
    have hm := Int.mul_le_mul_of_nonneg_right hsum (Int.mul_nonneg (by omega : (0 : Int) ≤ SC) (by omega : (0 : Int) ≤ SC))
    grind
  exact Q.le_of_eq_of_le hL hle

/-- Integer error-propagation step functions (in units of `1 / SC`). -/
def sqErrSC (e : Nat) : Nat := 2 + 2 * e + (e * e / SC + 1)
def mulErrSC (d e : Nat) : Nat := 2 + d + e + (d * e / SC + 1)

theorem sqErrSC_bound (e : Nat) :
    qOfScaled 2 SC SC_pos + qOfScaled (e : Int) SC SC_pos * (Q.ofInt 2 + qOfScaled (e : Int) SC SC_pos) ≤q
      qOfScaled (sqErrSC e : Int) SC SC_pos := by
  have hdiv : (e : Int) * (e : Int) ≤ ((e * e / SC + 1 : Nat) : Int) * (SC : Int) := by
    have : e * e < (e * e / SC + 1) * SC := by
      have hm := Nat.div_add_mod (e * e) SC
      have hmod := Nat.mod_lt (e * e) SC_pos
      have : (e * e / SC + 1) * SC = SC * (e * e / SC) + SC := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    exact_mod_cast (Nat.le_of_lt this)
  simp only [sqErrSC, qOfScaled, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]
  push_cast
  have hsc : (0 : Int) ≤ (SC : Int) * (SC : Int) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right hdiv hsc
  grind

theorem mulErrSC_bound (d e : Nat) :
    qOfScaled 2 SC SC_pos + (Q.one + qOfScaled (d : Int) SC SC_pos) * qOfScaled (e : Int) SC SC_pos + qOfScaled (d : Int) SC SC_pos ≤q
      qOfScaled (mulErrSC d e : Int) SC SC_pos := by
  have hdiv : (d : Int) * (e : Int) ≤ ((d * e / SC + 1 : Nat) : Int) * (SC : Int) := by
    have : d * e < (d * e / SC + 1) * SC := by
      have hm := Nat.div_add_mod (d * e) SC
      have hmod := Nat.mod_lt (d * e) SC_pos
      have : (d * e / SC + 1) * SC = SC * (d * e / SC) + SC := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    exact_mod_cast (Nat.le_of_lt this)
  have hL : qOfScaled 2 SC SC_pos + (Q.one + qOfScaled (d : Int) SC SC_pos) * qOfScaled (e : Int) SC SC_pos + qOfScaled (d : Int) SC SC_pos ≈
      ⟨(2 + (d : Int) + (e : Int)) * (SC : Int) + (d : Int) * (e : Int), SC * SC, Nat.mul_pos SC_pos SC_pos⟩ := by
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.one, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
  have hle : (⟨(2 + (d : Int) + (e : Int)) * (SC : Int) + (d : Int) * (e : Int), SC * SC, Nat.mul_pos SC_pos SC_pos⟩ : Q) ≤q
      qOfScaled (mulErrSC d e : Int) SC SC_pos := by
    simp only [mulErrSC, qOfScaled, Q.le]; push_cast
    have hm := Int.mul_le_mul_of_nonneg_right hdiv (by omega : (0 : Int) ≤ SC)
    grind
  exact Q.le_of_eq_of_le hL hle

/-- Helper: monotonic `normSq` bound widening and right-subtraction congruence. -/
theorem normSq_le_mono {A : QC} {a b : Q} (ha : Q.zero ≤q a) (hab : a ≤q b) (h : normSq A ≤q a * a) :
    normSq A ≤q b * b :=
  Q.le_trans h (Q.le_trans (Q.mul_le_mul_of_nonneg_left ha hab)
    (Q.mul_le_mul_of_nonneg_right (Q.le_trans ha hab) hab))

theorem normSq_sub_eq_right (a : QC) {b c : QC} (h : b ≈c c) :
    normSq (a - b) ≈ normSq (a - c) :=
  normSq_eq (a := a - b) (b := a - c) ⟨Q.sub_eq_sub (Q.eq_refl a.re) h.1, Q.sub_eq_sub (Q.eq_refl a.im) h.2⟩

/-- Squaring chain verifier & exact error tracker. -/
def checkSqChain : List (Int × Int) → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => checkMulSC a a b && checkSqChain (b :: rest)

def sqErrIter (e : Nat) : Nat → Nat
  | 0 => e
  | k + 1 => sqErrSC (sqErrIter e k)

theorem checkSqChain_sound (u : QC) (hu : normSq u ≈ Q.one) :
    ∀ (l : List (Int × Int)) (e0 : Nat),
      checkSqChain l = true →
      (h0 : 0 < l.length) →
      normSq (qcOfInt (l.getD 0 (0, 0)) - u) ≤q qOfScaled (e0 : Int) SC SC_pos * qOfScaled (e0 : Int) SC SC_pos →
      ∀ k, k < l.length →
        normSq (qcOfInt (l.getD k (0, 0)) - pow u (2 ^ k)) ≤q
          qOfScaled (sqErrIter e0 k : Int) SC SC_pos * qOfScaled (sqErrIter e0 k : Int) SC SC_pos := by
  intro l
  induction l generalizing u with
  | nil => intro _ _ h0; simp at h0
  | cons a rest ih =>
    intro e0 hok _ ha k hk
    cases rest with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.pow_zero, sqErrIter, List.getD, List.getElem?_cons_zero, Option.getD_some] at ha ⊢
      exact Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt a) (one_mul u)) ha
    | cons b rest' =>
      simp only [checkSqChain, Bool.and_eq_true] at hok
      obtain ⟨hstep, hrest⟩ := hok
      cases k with
      | zero =>
        simp only [Nat.pow_zero, sqErrIter, List.getD, List.getElem?_cons_zero, Option.getD_some] at ha ⊢
        exact Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt a) (one_mul u)) ha
      | succ k' =>
        have hb_sq := qc_sq_prop (qcOfInt a) u (qcOfInt b) (qOfScaled (e0 : Int) SC SC_pos) (qOfScaled 2 SC SC_pos)
          hu (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
          (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
          ha (checkMulSC_sound a a b hstep)
        have hstep_nn : Q.zero ≤q qOfScaled 2 SC SC_pos + qOfScaled (e0 : Int) SC SC_pos * (Q.ofInt 2 + qOfScaled (e0 : Int) SC SC_pos) := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.add, Q.mul, Q.le]; push_cast
          have h1 : (0 : Int) ≤ (e0 : Int) * (2 * (SC : Int) + (e0 : Int)) := Int.mul_nonneg (by omega) (by omega)
          have h2 : (0 : Int) ≤ 2 * ((SC : Int) * (SC : Int)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
          have h3 : (0 : Int) ≤ (SC : Int) * (e0 : Int) * (2 * (SC : Int) + (e0 : Int)) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
          grind
        have hb_err : normSq (qcOfInt b - u * u) ≤q
            qOfScaled (sqErrSC e0 : Int) SC SC_pos * qOfScaled (sqErrSC e0 : Int) SC SC_pos :=
          normSq_le_mono hstep_nn (sqErrSC_bound e0) hb_sq
        have hu2 : normSq (u * u) ≈ Q.one :=
          Q.eq_trans (normSq_mul u u) (Q.eq_trans (Q.mul_eq_mul hu hu) (Q.mul_one Q.one))
        have hih := ih (u * u) hu2 (sqErrSC e0) hrest (by simp) hb_err k' (by simp at hk; omega)
        have he_iter : sqErrIter (sqErrSC e0) k' = sqErrIter e0 (k' + 1) := by
          clear hih hb_err hb_sq hu2 hstep_nn hrest hstep ha hk
          induction k' with
          | zero => rfl
          | succ m ihm => simp only [sqErrIter, ihm]
        rw [he_iter] at hih
        have hpow_eq : pow (u * u) (2 ^ k') ≈c pow u (2 ^ (k' + 1)) := by
          have hsq : u * u ≈c pow u 2 := by
            show u * u ≈c (QC.one * u) * u
            exact mul_eq_mul (QC.eq_symm (one_mul u)) (eq_refl u)
          have hp : ∀ r, pow (u * u) r ≈c pow (pow u 2) r := fun r => by
            induction r with
            | zero => exact eq_refl QC.one
            | succ r ihr => simp only [pow]; exact mul_eq_mul ihr hsq
          have h2 : 2 * 2 ^ k' = 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [← h2]
          exact eq_trans (hp (2 ^ k')) (QC.eq_symm (pow_mul u 2 (2 ^ k')))
        exact Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpow_eq)) hih

/-- Step-multiplication chain verifier (`z_{j+1} ≈ z_j * step`). -/
def checkMulChain (step : Int × Int) : List (Int × Int) → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => checkMulSC a step b && checkMulChain step (b :: rest)

def mulErrIter (d e : Nat) : Nat → Nat
  | 0 => e
  | k + 1 => mulErrSC d (mulErrIter d e k)

theorem checkMulChain_sound (u step_q : QC) (step : Int × Int) (hu : normSq u ≈ Q.one) (hs : normSq step_q ≈ Q.one)
    (d : Nat) (hd : normSq (qcOfInt step - step_q) ≤q qOfScaled (d : Int) SC SC_pos * qOfScaled (d : Int) SC SC_pos) :
    ∀ (l : List (Int × Int)) (e0 : Nat),
      checkMulChain step l = true →
      (0 < l.length) →
      normSq (qcOfInt (l.getD 0 (0, 0)) - u) ≤q qOfScaled (e0 : Int) SC SC_pos * qOfScaled (e0 : Int) SC SC_pos →
      ∀ k, k < l.length →
        normSq (qcOfInt (l.getD k (0, 0)) - u * pow step_q k) ≤q
          qOfScaled (mulErrIter d e0 k : Int) SC SC_pos * qOfScaled (mulErrIter d e0 k : Int) SC SC_pos := by
  intro l
  induction l generalizing u with
  | nil => intro _ _ h0; simp at h0
  | cons a rest ih =>
    intro e0 hok _ ha k hk
    cases rest with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [pow, mulErrIter, List.getD, List.getElem?_cons_zero, Option.getD_some] at ha ⊢
      exact Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt a) (QC.mul_one u)) ha
    | cons b rest' =>
      simp only [checkMulChain, Bool.and_eq_true] at hok
      obtain ⟨hstep, hrest⟩ := hok
      cases k with
      | zero =>
        simp only [pow, mulErrIter, List.getD, List.getElem?_cons_zero, Option.getD_some] at ha ⊢
        exact Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt a) (QC.mul_one u)) ha
      | succ k' =>
        have hb_m := qc_mul_step_prop (qcOfInt step) step_q (qcOfInt a) u (qcOfInt b)
          (qOfScaled (d : Int) SC SC_pos) (qOfScaled (e0 : Int) SC SC_pos) (qOfScaled 2 SC SC_pos)
          hs hu (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
          (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
          (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
          hd ha (Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt b) (QC.mul_comm _ _)) (checkMulSC_sound a step b hstep))
        have hnn : Q.zero ≤q qOfScaled 2 SC SC_pos + (Q.one + qOfScaled (d : Int) SC SC_pos) * qOfScaled (e0 : Int) SC SC_pos + qOfScaled (d : Int) SC SC_pos := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.zero, Q.one, Q.ofInt, Q.add, Q.mul, Q.le]; push_cast
          have h1 : (0 : Int) ≤ ((SC : Int) + (d : Int)) * (e0 : Int) := Int.mul_nonneg (by omega) (by omega)
          have h2 : (0 : Int) ≤ (SC : Int) * (SC : Int) := Int.mul_nonneg (by omega) (by omega)
          have h3 : (0 : Int) ≤ (SC : Int) * (((SC : Int) + (d : Int)) * (e0 : Int)) := Int.mul_nonneg (by omega) h1
          grind
        have hb_err : normSq (qcOfInt b - u * step_q) ≤q
            qOfScaled (mulErrSC d e0 : Int) SC SC_pos * qOfScaled (mulErrSC d e0 : Int) SC SC_pos :=
          normSq_le_mono hnn (mulErrSC_bound d e0)
            (Q.le_of_eq_of_le (normSq_sub_eq_right (qcOfInt b) (QC.mul_comm _ _)) hb_m)
        have hus : normSq (u * step_q) ≈ Q.one :=
          Q.eq_trans (normSq_mul u step_q) (Q.eq_trans (Q.mul_eq_mul hu hs) (Q.mul_one Q.one))
        have hih := ih (u * step_q) hus (mulErrSC d e0) hrest (by simp) hb_err k' (by simp at hk; omega)
        have he_iter : mulErrIter d (mulErrSC d e0) k' = mulErrIter d e0 (k' + 1) := by
          clear hih hb_err hb_m hus hnn hrest hstep ha hk
          induction k' with
          | zero => rfl
          | succ m ihm => simp only [mulErrIter, ihm]
        rw [he_iter] at hih
        have hpow_eq : (u * step_q) * pow step_q k' ≈c u * pow step_q (k' + 1) := by
          have h1 : step_q * pow step_q k' ≈c pow step_q (k' + 1) := QC.mul_comm step_q (pow step_q k')
          exact eq_trans (mul_assoc u step_q (pow step_q k')) (mul_eq_mul (eq_refl u) h1)
        exact Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpow_eq)) hih

/-- Row-wise step check: `next[m] ≈ cur[m] * wms[m]` for all `m = 1..K` in lockstep! -/
def checkRowStep : List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | [], [], [] => true
  | c :: cs, w :: ws, n :: ns => checkMulSC c w n && checkRowStep cs ws ns
  | _, _, _ => false

def checkRows (wms : List (Int × Int)) : List (List (Int × Int)) → Bool
  | [] => false
  | [_] => true
  | r1 :: r2 :: rest => checkRowStep r1 wms r2 && checkRows wms (r2 :: rest)

/-- Verified integer trig table for `K` harmonics, subdivision `S = 2^kS`, grid `N = 2^kN`. -/
structure TrigTable where
  K : Nat
  kS : Nat
  kN : Nat
  tw_p : Nat
  tw_q : Nat
  wpow2 : List (Int × Int)           -- len kS + 2: w_sub^{2^k}, ending at w = w_sub^{2S}
  wms : List (Int × Int)             -- len K: w^1, ..., w^K
  wN_chains : List (List (Int × Int))-- len K, each len kN + 1: squaring w^m to w^{m*N}
  rows : List (List (Int × Int))     -- len N/2 + 1, each len K: rows[j][m-1] ≈ w^{m*j}
  deriving Repr

def TrigTable.S (T : TrigTable) : Nat := 2 ^ T.kS
def TrigTable.N (T : TrigTable) : Nat := 2 ^ T.kN
def TrigTable.Nhalf (T : TrigTable) : Nat := 2 ^ (T.kN - 1)

def checkWNChains (kN : Nat) : List (Int × Int) → List (List (Int × Int)) → Bool
  | [], [] => true
  | w :: ws, ch :: chs =>
    (ch.length == kN + 1) && (ch.head? == some w) && checkSqChain ch && checkWNChains kN ws chs
  | _, _ => false

def checkTrigTable (T : TrigTable) : Bool :=
  (1 ≤ T.K) && (1 ≤ T.kN) && (0 < T.tw_p) && (10 * T.tw_p ≤ T.tw_q) &&
  (T.wpow2.length == T.kS + 2) &&
  checkPsiInit T.tw_p T.tw_q (T.wpow2.getD 0 (0, 0)) &&
  checkSqChain T.wpow2 &&
  (let w := T.wpow2.getD (T.kS + 1) (0, 0)
   (T.wms.length == T.K) && (T.wms.head? == some w) && checkMulChain w T.wms &&
   checkWNChains T.kN T.wms T.wN_chains &&
   (T.rows.length == T.Nhalf + 1) &&
   (T.rows.head? == some (List.replicate T.K ((SC : Int), 0))) &&
   checkRows T.wms T.rows)

/-- Maximum `1/SC` error of `T.wpow2[kS+1] ≈ w`, `T.wms[m-1] ≈ w^m`, `T.wN[m-1] ≈ w^{m*N}`, `T.rows[j][m-1] ≈ w^{m*j}`. -/
def TrigTable.errW (T : TrigTable) : Nat := sqErrIter 2 (T.kS + 1)
def TrigTable.errWm (T : TrigTable) (m : Nat) : Nat := mulErrIter T.errW T.errW (m - 1)
def TrigTable.errWN (T : TrigTable) (m : Nat) : Nat := sqErrIter (T.errWm m) T.kN
def TrigTable.errRow (T : TrigTable) (m j : Nat) : Nat := mulErrIter (T.errWm m) 0 j

theorem checkRowStep_getD : ∀ (r1 wms r2 : List (Int × Int)),
    checkRowStep r1 wms r2 = true →
    r1.length = wms.length ∧ r2.length = wms.length ∧
    ∀ idx, idx < wms.length → checkMulSC (r1.getD idx (0, 0)) (wms.getD idx (0, 0)) (r2.getD idx (0, 0)) = true
  | [], [], [], _ => ⟨rfl, rfl, fun _ h => by simp at h⟩
  | c :: cs, w :: ws, n :: ns, h => by
    simp only [checkRowStep, Bool.and_eq_true] at h
    have ⟨hl1, hl2, hall⟩ := checkRowStep_getD cs ws ns h.2
    refine ⟨by simp [hl1], by simp [hl2], fun idx hidx => ?_⟩
    cases idx with
    | zero => exact h.1
    | succ idx' => exact hall idx' (by simp at hidx; omega)
  | [], _ :: _, _, h => by simp [checkRowStep] at h
  | _ :: _, [], _, h => by simp [checkRowStep] at h
  | _ :: _, _ :: _, [], h => by simp [checkRowStep] at h

theorem checkRows_col_sound (wms : List (Int × Int)) (idx : Nat) (hidx : idx < wms.length) :
    ∀ (rows : List (List (Int × Int))),
      checkRows wms rows = true →
      checkMulChain (wms.getD idx (0, 0)) (rows.map fun r => r.getD idx (0, 0)) = true
  | [], h => by simp [checkRows] at h
  | [_], _ => rfl
  | r1 :: r2 :: rest, h => by
    simp only [checkRows, Bool.and_eq_true] at h
    have hstep := (checkRowStep_getD r1 wms r2 h.1).2.2 idx hidx
    have hrest := checkRows_col_sound wms idx hidx (r2 :: rest) h.2
    simp only [List.map_cons, checkMulChain, Bool.and_eq_true]
    exact ⟨hstep, hrest⟩

/-- Master `checkTrigTable` soundness: EVERY entry in `wN_chains` and `rows` matches exact `w = psi(tw_sub)^{2S}`! -/
theorem checkTrigTable_sound (T : TrigTable) (hok : checkTrigTable T = true) :
    let hq : 0 < T.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(T.tw_p : Int), T.tw_q, hq⟩
    let w : QC := pow (psi tw_sub) (2 * T.S)
    1 ≤ T.K ∧ 1 ≤ T.kN ∧ 0 < T.tw_p ∧ 10 * T.tw_p ≤ T.tw_q ∧
    T.rows.length = T.Nhalf + 1 ∧
    (∀ m, 1 ≤ m → m ≤ T.K →
      normSq (qcOfInt ((T.wN_chains.getD (m - 1) []).getD T.kN (0, 0)) - pow w (m * T.N)) ≤q
        qOfScaled (T.errWN m : Int) SC SC_pos * qOfScaled (T.errWN m : Int) SC SC_pos) ∧
    (∀ m, 1 ≤ m → m ≤ T.K → ∀ j, j ≤ T.Nhalf →
      normSq (qcOfInt ((T.rows.getD j []).getD (m - 1) (0, 0)) - pow w (m * j)) ≤q
        qOfScaled (T.errRow m j : Int) SC SC_pos * qOfScaled (T.errRow m j : Int) SC SC_pos) := by
  intro hq tw_sub w
  have hok' := hok
  unfold checkTrigTable at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  have hK1 : 1 ≤ T.K := hok'.1.1.1.1.1.1.1
  have hkN1 : 1 ≤ T.kN := hok'.1.1.1.1.1.1.2
  have htwp : 0 < T.tw_p := hok'.1.1.1.1.1.2
  have htwle : 10 * T.tw_p ≤ T.tw_q := hok'.1.1.1.1.2
  have hwp_len : T.wpow2.length = T.kS + 2 := hok'.1.1.1.2
  have hpsi : checkPsiInit T.tw_p T.tw_q (T.wpow2.getD 0 (0, 0)) = true := hok'.1.1.2
  have hsq : checkSqChain T.wpow2 = true := hok'.1.2
  have hwms_len : T.wms.length = T.K := hok'.2.1.1.1.1.1.1
  have hwms_hd : T.wms.head? = some (T.wpow2.getD (T.kS + 1) (0, 0)) := hok'.2.1.1.1.1.1.2
  have hwms_ch : checkMulChain (T.wpow2.getD (T.kS + 1) (0, 0)) T.wms = true := hok'.2.1.1.1.1.2
  have hwN_ok : checkWNChains T.kN T.wms T.wN_chains = true := hok'.2.1.1.1.2
  have hrows_len : T.rows.length = T.Nhalf + 1 := hok'.2.1.1.2
  have hrows_hd : T.rows.head? = some (List.replicate T.K ((SC : Int), 0)) := hok'.2.1.2
  have hrows_ok : checkRows T.wms T.rows = true := hok'.2.2
  have hu_sub : normSq (psi tw_sub) ≈ Q.one := normSq_psi tw_sub
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) hu_sub (2 * T.S)
  -- 1. Bound w_approx = wpow2[kS + 1] against w = psi(tw_sub)^{2 S} = psi(tw_sub)^{2^(kS+1)}!
  have hw_approx : normSq (qcOfInt (T.wpow2.getD (T.kS + 1) (0, 0)) - w) ≤q
      qOfScaled (T.errW : Int) SC SC_pos * qOfScaled (T.errW : Int) SC SC_pos := by
    have h0 := checkPsiInit_sound T.tw_p T.tw_q hq (T.wpow2.getD 0 (0, 0)) hpsi
    have hch := checkSqChain_sound (psi tw_sub) hu_sub T.wpow2 2 hsq (by omega) h0 (T.kS + 1) (by omega)
    have hpow2 : 2 ^ (T.kS + 1) = 2 * T.S := by unfold TrigTable.S; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2] at hch
    exact hch
  -- 2. Bound wms[m - 1] against w^m for 1 ≤ m ≤ K!
  have hwm_approx : ∀ m, 1 ≤ m → m ≤ T.K →
      normSq (qcOfInt (T.wms.getD (m - 1) (0, 0)) - pow w m) ≤q
        qOfScaled (T.errWm m : Int) SC SC_pos * qOfScaled (T.errWm m : Int) SC SC_pos := by
    intro m hm1 hmK
    have h0 : T.wms.getD 0 (0, 0) = T.wpow2.getD (T.kS + 1) (0, 0) := by
      cases hw : T.wms with
      | nil => simp [hw] at hwms_hd
      | cons x xs => simp [hw] at hwms_hd; simp [hwms_hd]
    have hch := checkMulChain_sound w w (T.wpow2.getD (T.kS + 1) (0, 0)) hu_w hu_w T.errW hw_approx
      T.wms T.errW hwms_ch (by omega) (by rw [h0]; exact hw_approx) (m - 1) (by omega)
    have hpm : w * pow w (m - 1) ≈c pow w m := by
      have e : (m - 1) + 1 = m := by omega
      conv => rhs; rw [← e]
      exact QC.mul_comm w (pow w (m - 1))
    exact Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpm)) hch
  -- 3. Bound wN_chains[m - 1][kN] against w^{m * N}!
  have hwN_approx : ∀ m, 1 ≤ m → m ≤ T.K →
      normSq (qcOfInt ((T.wN_chains.getD (m - 1) []).getD T.kN (0, 0)) - pow w (m * T.N)) ≤q
        qOfScaled (T.errWN m : Int) SC SC_pos * qOfScaled (T.errWN m : Int) SC SC_pos := by
    have hget : ∀ (ws : List (Int × Int)) (chs : List (List (Int × Int))),
        checkWNChains T.kN ws chs = true →
        ∀ idx, idx < ws.length →
          let ch := chs.getD idx []
          ch.length = T.kN + 1 ∧ ch.getD 0 (0, 0) = ws.getD idx (0, 0) ∧ checkSqChain ch = true := by
      intro ws chs
      induction ws generalizing chs with
      | nil => intro _ idx hidx; simp at hidx
      | cons a as ih =>
        cases chs with
        | nil => intro h; simp [checkWNChains] at h
        | cons ch chs' =>
          intro h idx hidx
          simp only [checkWNChains, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hcl, hhd⟩, hsqc⟩, hrest⟩ := h
          cases idx with
          | zero =>
            refine ⟨hcl, ?_, hsqc⟩
            cases hc : ch with
            | nil => simp [hc] at hhd
            | cons x _ => simp [hc] at hhd; simp [hhd]
          | succ idx' => exact ih chs' hrest idx' (by simp at hidx; omega)
    intro m hm1 hmK
    have ⟨hcl, hhd, hsqc⟩ := hget T.wms T.wN_chains hwN_ok (m - 1) (by omega)
    have hwm := hwm_approx m hm1 hmK
    have hch := checkSqChain_sound (pow w m) (normSq_pow w hu_w m)
      (T.wN_chains.getD (m - 1) []) (T.errWm m) hsqc (by omega) (by rw [hhd]; exact hwm) T.kN (by omega)
    have hpm : pow (pow w m) (2 ^ T.kN) ≈c pow w (m * T.N) := QC.eq_symm (pow_mul w m T.N)
    exact Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpm)) hch
  -- 4. Bound rows[j][m - 1] against w^{m * j}!
  have hrow_approx : ∀ m, 1 ≤ m → m ≤ T.K → ∀ j, j ≤ T.Nhalf →
      normSq (qcOfInt ((T.rows.getD j []).getD (m - 1) (0, 0)) - pow w (m * j)) ≤q
        qOfScaled (T.errRow m j : Int) SC SC_pos * qOfScaled (T.errRow m j : Int) SC SC_pos := by
    intro m hm1 hmK j hj
    let col : List (Int × Int) := T.rows.map fun r => r.getD (m - 1) (0, 0)
    let e0 : Nat := 0
    have hcol : checkMulChain (T.wms.getD (m - 1) (0, 0)) col = true :=
      checkRows_col_sound T.wms (m - 1) (by omega) T.rows hrows_ok
    have hwm := hwm_approx m hm1 hmK
    have h0_val : col.getD 0 (0, 0) = ((SC : Int), 0) := by
      dsimp [col]
      cases hr : T.rows with
      | nil => simp [hr] at hrows_hd
      | cons r0 rs =>
        simp [hr] at hrows_hd
        simp only [List.map_cons, List.getD, List.getElem?_cons_zero, Option.getD_some, hrows_hd,
          List.getElem?_replicate, show m - 1 < T.K by omega, ↓reduceIte]
    have h0_err : normSq (qcOfInt (col.getD 0 (0, 0)) - QC.one) ≤q
        qOfScaled (e0 : Int) SC SC_pos * qOfScaled (e0 : Int) SC SC_pos := by
      rw [h0_val]
      have h1 : qcOfInt ((SC : Int), 0) - QC.one ≈c QC.zero := by
        constructor <;> (simp only [qcOfInt, QC.one, QC.zero, QC.sub_def, Q.sub_def, Q.add_def, Q.neg_def, QC.sub, Q.sub, Q.add, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind)
      have h2 : normSq (qcOfInt ((SC : Int), 0) - QC.one) ≈ Q.zero :=
        Q.eq_trans (normSq_eq h1) (by simp only [normSq, QC.zero, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; decide)
      have h3 : qOfScaled (e0 : Int) SC SC_pos * qOfScaled (e0 : Int) SC SC_pos ≈ Q.zero := by
        simp only [e0, qOfScaled, Q.mul_def, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_of_eq (Q.eq_trans h2 h3.symm)
    have hch := checkMulChain_sound QC.one (pow w m) (T.wms.getD (m - 1) (0, 0))
      (by simp only [normSq, QC.one, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; decide)
      (normSq_pow w hu_w m) (T.errWm m) hwm
      col e0 hcol (by simp [col]; omega) h0_err j (by simp [col]; omega)
    have hget_map : col.getD j (0, 0) = (T.rows.getD j []).getD (m - 1) (0, 0) := by
      dsimp [col]
      have hj' : j < T.rows.length := by omega
      simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
    rw [hget_map] at hch
    have hpm : QC.one * pow (pow w m) j ≈c pow w (m * j) :=
      eq_trans (one_mul _) (QC.eq_symm (pow_mul w m j))
    exact Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpm)) hch
  exact ⟨hK1, hkN1, htwp, htwle, hrows_len, hwN_approx, hrow_approx⟩

theorem _root_.E34FK.Q.abs_of_nonneg {x : Q} (hx : Q.zero ≤q x) : Q.abs x ≈ x := by
  have hp : 0 ≤ x.p := (Q.nonneg_iff x).mp hx
  simp only [Q.abs, Q.eq]
  cases hxp : x.p with
  | ofNat k => rfl
  | negSucc k => rw [hxp] at hp; omega

private theorem qOfNat_le_of_le {a b : Nat} (h : a ≤ b) : Q.ofNat a ≤q Q.ofNat b := by
  simp only [Q.ofNat, Q.le]; grind

/-- **Exact Discrete C² Step-Envelope for `ζ_m(k) = zetaPhase (psi t_half) T m k`:**
    `|Δ²(kc Re ζ_m + ks Im ζ_m)| ≤ 16 * m² * t_half² * hyp` whenever `kc² + ks² ≤ hyp²` (`hyp ≥ 0`)! -/
theorem zetaPhase_c2_bound (t_half : Q) (_ht : Q.zero ≤q t_half) (T m k : Nat) (kc ks hyp : Q)
    (hhyp : Q.zero ≤q hyp) (hcs : kc * kc + ks * ks ≤q hyp * hyp) :
    let zh := psi t_half
    let f : Nat → Q := fun r => kc * (zetaPhase zh T m r).re + ks * (zetaPhase zh T m r).im
    Q.abs ((f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) ≤q
      Q.ofNat (16 * m * m) * (t_half * t_half) * hyp := by
  intro zh f
  have hu : normSq zh ≈ Q.one := normSq_psi t_half
  let zm := pow zh (2 * m)
  have h1 : zetaPhase zh T m (k + 1) ≈c zetaPhase zh T m k * zm := by
    unfold zetaPhase
    have he : (m : Int) * (2 * ((k + 1 : Nat) : Int) - (T : Int)) =
        (m : Int) * (2 * (k : Int) - (T : Int)) + ((2 * m : Nat) : Int) := by push_cast; grind
    rw [he]; exact zpow_add zh hu _ _
  have h2 : zetaPhase zh T m (k + 2) ≈c zetaPhase zh T m k * (zm * zm) := by
    have ha : zetaPhase zh T m (k + 2) ≈c zetaPhase zh T m (k + 1) * zm := by
      unfold zetaPhase
      have he : (m : Int) * (2 * ((k + 2 : Nat) : Int) - (T : Int)) =
          (m : Int) * (2 * ((k + 1 : Nat) : Int) - (T : Int)) + ((2 * m : Nat) : Int) := by push_cast; grind
      rw [he]; exact zpow_add zh hu _ _
    exact eq_trans ha (eq_trans (mul_eq_mul h1 (eq_refl zm)) (mul_assoc _ _ _))
  let D2 : QC := (zetaPhase zh T m (k + 2) - zetaPhase zh T m (k + 1)) - (zetaPhase zh T m (k + 1) - zetaPhase zh T m k)
  have hD2_eq : D2 ≈c zetaPhase zh T m k * ((zm - QC.one) * (zm - QC.one)) := by
    have hstep : D2 ≈c (zetaPhase zh T m k * (zm * zm) - zetaPhase zh T m k * zm) -
        (zetaPhase zh T m k * zm - zetaPhase zh T m k) :=
      ⟨Q.sub_eq_sub (Q.sub_eq_sub h2.1 h1.1) (Q.sub_eq_sub h1.1 (Q.eq_refl _)),
       Q.sub_eq_sub (Q.sub_eq_sub h2.2 h1.2) (Q.sub_eq_sub h1.2 (Q.eq_refl _))⟩
    have halg : (zetaPhase zh T m k * (zm * zm) - zetaPhase zh T m k * zm) -
        (zetaPhase zh T m k * zm - zetaPhase zh T m k) ≈c
        zetaPhase zh T m k * ((zm - QC.one) * (zm - QC.one)) := by
      constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.sub_def, QC.mul_def, QC.one, QC.sub, QC.mul, Q.one, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
    exact eq_trans hstep halg
  -- Bound normSq (zm - 1) ≤ 16 m^2 t_half^2 (same as zetaPhase_shift_bound at d = 1):
  have hzm_diff : normSq (zm - QC.one) ≤q Q.ofNat (16 * m * m) * (t_half * t_half) := by
    have hpsi0 : psi Q.zero ≈c QC.one := by constructor <;> (simp only [psi, QC.one, Q.zero, Q.one, Q.ofInt, Q.eq]; decide)
    have hzh1 : normSq (zh - QC.one) ≤q Q.ofInt 4 * (t_half * t_half) := by
      have hsp : zh - QC.one ≈c psi t_half - psi Q.zero :=
        ⟨Q.sub_eq_sub (Q.eq_refl _) hpsi0.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpsi0.2.symm⟩
      have hsub : (t_half - Q.zero) * (t_half - Q.zero) ≈ t_half * t_half := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg, Q.mul]; grind
      exact Q.le_of_eq_of_le (normSq_eq hsp) (Q.le_of_le_of_eq (psi_diff_normSq Q.zero t_half) (Q.mul_eq_mul (Q.eq_refl _) hsub))
    have hpow1 : pow QC.one (2 * m) ≈c QC.one := by
      clear h1 h2 hD2_eq hpsi0 hzh1
      induction (2 * m) with
      | zero => exact eq_refl QC.one
      | succ r ih => simp only [pow]; exact eq_trans (mul_eq_mul ih (eq_refl QC.one)) (QC.mul_one QC.one)
    have hsp : zm - QC.one ≈c pow zh (2 * m) - pow QC.one (2 * m) :=
      ⟨Q.sub_eq_sub (Q.eq_refl _) hpow1.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpow1.2.symm⟩
    have hp := pow_diff_normSq zh QC.one hu (normSq_pow zh hu 0) (2 * m)
    have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hsp) hp)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hzh1)
    have hfac : Q.ofNat (2 * m * (2 * m)) * (Q.ofInt 4 * (t_half * t_half)) ≈
        Q.ofNat (16 * m * m) * (t_half * t_half) := by
      simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
    exact Q.le_of_le_of_eq hle hfac
  have hD2_norm : normSq D2 ≤q (Q.ofNat (16 * m * m) * (t_half * t_half)) * (Q.ofNat (16 * m * m) * (t_half * t_half)) := by
    have hA := Q.eq_trans (normSq_eq hD2_eq) (normSq_mul _ _)
    have hB := Q.eq_trans hA (Q.eq_trans (Q.mul_eq_mul (normSq_zetaPhase zh hu T m k) (normSq_mul _ _)) (Q.one_mul _))
    have hnn := normSq_nonneg (zm - QC.one)
    have hrnn : Q.zero ≤q Q.ofNat (16 * m * m) * (t_half * t_half) :=
      Q.le_trans hnn hzm_diff
    exact Q.le_of_eq_of_le hB (Q.le_trans (Q.mul_le_mul_of_nonneg_left hnn hzm_diff) (Q.mul_le_mul_of_nonneg_right hrnn hzm_diff))
  -- Cauchy-Schwarz: (kc * D2.re + ks * D2.im)^2 ≤ (kc^2 + ks^2) * normSq D2 ≤ (hyp * 16 m^2 t_half^2)^2!
  have hlin : (f (k + 2) - f (k + 1)) - (f (k + 1) - f k) ≈ kc * D2.re + ks * D2.im := by
    simp only [f, D2, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.eq, Q.sub, Q.add, Q.neg, Q.mul]; grind
  have hcs_dot : (kc * D2.re + ks * D2.im) * (kc * D2.re + ks * D2.im) ≤q (kc * kc + ks * ks) * normSq D2 := by
    have hdiff : (kc * kc + ks * ks) * normSq D2 - (kc * D2.re + ks * D2.im) * (kc * D2.re + ks * D2.im) ≈
        (kc * D2.im - ks * D2.re) * (kc * D2.im - ks * D2.re) := by
      simp only [normSq, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hnn := Q.le_of_le_of_eq (Q.sq_nonneg (kc * D2.im - ks * D2.re)) hdiff.symm
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hnn ⊢; grind
  have hrnn : Q.zero ≤q Q.ofNat (16 * m * m) * (t_half * t_half) :=
    Q.le_trans (normSq_nonneg (zm - QC.one)) hzm_diff
  have hprod : (kc * kc + ks * ks) * normSq D2 ≤q
      (Q.ofNat (16 * m * m) * (t_half * t_half) * hyp) * (Q.ofNat (16 * m * m) * (t_half * t_half) * hyp) := by
    have h1 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg D2) hcs
    have h2 := Q.mul_le_mul_of_nonneg_left (Q.sq_nonneg hyp) hD2_norm
    have h3 : (hyp * hyp) * ((Q.ofNat (16 * m * m) * (t_half * t_half)) * (Q.ofNat (16 * m * m) * (t_half * t_half))) ≈
        (Q.ofNat (16 * m * m) * (t_half * t_half) * hyp) * (Q.ofNat (16 * m * m) * (t_half * t_half) * hyp) := by
      simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
  have hbn : Q.zero ≤q Q.ofNat (16 * m * m) * (t_half * t_half) * hyp :=
    Q.le_of_eq_of_le (Q.zero_mul hyp).symm (Q.mul_le_mul_of_nonneg_right hhyp hrnn)
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hlin) (Q.sq_le_sq_abs hbn (Q.le_trans hcs_dot hprod))

/-! ### 6.2b Exact Grid-to-Table, Geometric-Sum, & Discrete C² Bin-Envelope Bridge -/

theorem two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.one_pos
  | k + 1 => by rw [Nat.pow_succ]; have := two_pow_pos k; omega

theorem normSq_sub_eq_left {a b : QC} (c : QC) (h : a ≈c b) :
    normSq (a - c) ≈ normSq (b - c) :=
  normSq_eq (a := a - c) (b := b - c) ⟨Q.sub_eq_sub h.1 (Q.eq_refl c.re), Q.sub_eq_sub h.2 (Q.eq_refl c.im)⟩

theorem mulErrIter_mono (d e : Nat) : ∀ j1 j2, j1 ≤ j2 → mulErrIter d e j1 ≤ mulErrIter d e j2 := by
  intro j1 j2 hle
  induction j2 with
  | zero =>
    have h0 : j1 = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ j2 ih =>
    by_cases h : j1 = j2 + 1
    · subst h; exact Nat.le_refl _
    · have hih := ih (by omega)
      simp only [mulErrIter, mulErrSC]
      have hdiv : 0 ≤ d * mulErrIter d e j2 / SC := Nat.zero_le _
      omega

/-- Cauchy-Schwarz dot-product bound: `|kc * d.re + ks * d.im| ≤ hyp * δ`. -/
theorem dot_abs_le_hyp (kc ks hyp δ : Q) (d : QC) (hhyp : Q.zero ≤q hyp) (hδ : Q.zero ≤q δ)
    (hcs : kc * kc + ks * ks ≤q hyp * hyp) (hd : normSq d ≤q δ * δ) :
    Q.abs (kc * d.re + ks * d.im) ≤q hyp * δ := by
  have hcs_dot : (kc * d.re + ks * d.im) * (kc * d.re + ks * d.im) ≤q (kc * kc + ks * ks) * normSq d := by
    have hdiff : (kc * kc + ks * ks) * normSq d - (kc * d.re + ks * d.im) * (kc * d.re + ks * d.im) ≈
        (kc * d.im - ks * d.re) * (kc * d.im - ks * d.re) := by
      simp only [normSq, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    have hnn := Q.le_of_le_of_eq (Q.sq_nonneg (kc * d.im - ks * d.re)) hdiff.symm
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.le, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg] at hnn ⊢; grind
  have hprod : (kc * kc + ks * ks) * normSq d ≤q (hyp * δ) * (hyp * δ) := by
    have h1 := Q.mul_le_mul_of_nonneg_right (normSq_nonneg d) hcs
    have h2 := Q.mul_le_mul_of_nonneg_left (Q.sq_nonneg hyp) hd
    have h3 : (hyp * hyp) * (δ * δ) ≈ (hyp * δ) * (hyp * δ) := by simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
  have hbn : Q.zero ≤q hyp * δ := Q.le_of_eq_of_le (Q.zero_mul δ).symm (Q.mul_le_mul_of_nonneg_right hδ hhyp)
  exact Q.sq_le_sq_abs hbn (Q.le_trans hcs_dot hprod)

theorem pow_psi_sub_one_normSq (t : Q) (k : Nat) :
    normSq (pow (psi t) k - QC.one) ≤q (Q.ofNat (2 * k) * t) * (Q.ofNat (2 * k) * t) := by
  have hpsi0 : psi Q.zero ≈c QC.one := by constructor <;> (simp only [psi, QC.one, Q.zero, Q.one, Q.ofInt, Q.eq]; decide)
  have h1 : normSq (psi t - QC.one) ≤q Q.ofInt 4 * (t * t) := by
    have hsp : psi t - QC.one ≈c psi t - psi Q.zero :=
      ⟨Q.sub_eq_sub (Q.eq_refl _) hpsi0.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpsi0.2.symm⟩
    have hsub : (t - Q.zero) * (t - Q.zero) ≈ t * t := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg, Q.mul]; grind
    exact Q.le_of_eq_of_le (normSq_eq hsp) (Q.le_of_le_of_eq (psi_diff_normSq Q.zero t) (Q.mul_eq_mul (Q.eq_refl _) hsub))
  have hpow1 : pow QC.one k ≈c QC.one := by
    clear hpsi0 h1
    induction k with
    | zero => exact eq_refl QC.one
    | succ r ih => simp only [pow]; exact eq_trans (mul_eq_mul ih (eq_refl QC.one)) (QC.mul_one QC.one)
  have hu1 : normSq QC.one ≈ Q.one := by
    simp only [normSq, QC.one, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; decide
  have hp := pow_diff_normSq (psi t) QC.one (normSq_psi t) hu1 k
  have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_right _ (QC.eq_symm hpow1)) hp)
    (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h1)
  have hfac : Q.ofNat (k * k) * (Q.ofInt 4 * (t * t)) ≈ (Q.ofNat (2 * k) * t) * (Q.ofNat (2 * k) * t) := by
    simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
  exact Q.le_of_le_of_eq hle hfac

/-- Exact `2H`-step vs `w = psi(tw_sub)^{2 S}` distance (`≤ 4 S tw_sub³`). -/
theorem pow_zhalf_2H_approx (tw_sub : Q) (htw_nn : Q.zero ≤q tw_sub) (htw_le : tw_sub ≤q ⟨1, 10, by omega⟩)
    (S B : Nat) (hB : 0 < B) :
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let w : QC := pow (psi tw_sub) (2 * S)
    normSq (pow zh (2 * (S * B)) - w) ≤q
      (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) := by
  intro t_half zh w
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hu_tw : normSq (psi tw_sub) ≈ Q.one := normSq_psi tw_sub
  have hp1 : pow zh (2 * (S * B)) ≈c pow (pow zh B) (2 * S) := by
    have he : 2 * (S * B) = B * (2 * S) := by grind
    rw [he]; exact pow_mul zh B (2 * S)
  have hdiff := pow_diff_normSq (pow zh B) (psi tw_sub) (normSq_pow zh hu_zh B) hu_tw (2 * S)
  have hB_err := psi_pow_approx tw_sub htw_nn htw_le B hB
  have hsub : normSq (pow zh (2 * (S * B)) - w) ≈ normSq (pow (pow zh B) (2 * S) - w) :=
    normSq_sub_eq_left w hp1
  have hle := Q.le_trans (Q.le_of_eq_of_le hsub hdiff)
    (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hB_err)
  have hfac : Q.ofNat (2 * S * (2 * S)) * (Q.ofInt 4 * ((tw_sub * (tw_sub * tw_sub)) * (tw_sub * (tw_sub * tw_sub)))) ≈
      (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) := by
    simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
  exact Q.le_of_le_of_eq hle hfac

/-- Exact helper: `|zh^{±2 m j H} * zh^{-m R} - w^{± m j}| ≤ 4 m j S tw_sub³ + 2 m R t_half`. -/
theorem zetaPhase_grid_diff (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (T B : Nat) (hB : 0 < B) (hB_lo : Tab.S * Tab.N * B ≤ T) (hB_hi : T < Tab.S * Tab.N * (B + 1)) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let H : Nat := Tab.S * B
    let δ_grid : Nat → Q := fun m =>
      qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos +
      Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) +
      Q.ofNat (2 * m * Tab.S * Tab.N) * t_half
    ∀ m, 1 ≤ m → m ≤ Tab.K → ∀ j, j ≤ Tab.Nhalf →
      normSq (zetaPhase zh T m ((Tab.Nhalf + j) * H) - qcOfInt ((Tab.rows.getD j []).getD (m - 1) (0, 0))) ≤q
        δ_grid m * δ_grid m ∧
      normSq (zetaPhase zh T m ((Tab.Nhalf - j) * H) - conj (qcOfInt ((Tab.rows.getD j []).getD (m - 1) (0, 0)))) ≤q
        δ_grid m * δ_grid m := by
  intro hq tw_sub t_half zh H δ_grid m hm1 hmK j hj
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, hkN1, _, htwle, _, _, hrow_approx⟩ := htab
  have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
  have htw_10 : tw_sub ≤q ⟨1, 10, by omega⟩ := by simp only [tw_sub, Q.le]; omega
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  let w : QC := pow (psi tw_sub) (2 * Tab.S)
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) (2 * Tab.S)
  have h2Nh : 2 * Tab.Nhalf = Tab.N := by
    unfold TrigTable.Nhalf TrigTable.N
    have e : Tab.kN = (Tab.kN - 1) + 1 := by omega
    conv => rhs; rw [e]
    rw [Nat.pow_succ, Nat.mul_comm]
  let R : Nat := T - Tab.N * H
  have hNH_eq : Tab.N * H = Tab.S * Tab.N * B := by dsimp [H]; grind
  have hR_lt : R < Tab.S * Tab.N := by
    have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hT_eq : T = 2 * Tab.Nhalf * H + R := by rw [h2Nh]; omega
  -- 1. Distance from pow zh (2 * m * j * H) to pow w (m * j): ≤ 2 m N S tw_sub³
  have h2H := pow_zhalf_2H_approx tw_sub htw_nn htw_10 Tab.S B hB
  have htw3_nn : Q.zero ≤q tw_sub * (tw_sub * tw_sub) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
      (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)) htw_nn)
  have hmj_err : normSq (pow zh (2 * m * j * H) - pow w (m * j)) ≤q
      (Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub))) *
      (Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub))) := by
    have hp : pow zh (2 * m * j * H) ≈c pow (pow zh (2 * H)) (m * j) := by
      have he : 2 * m * j * H = (2 * H) * (m * j) := by grind
      rw [he]; exact pow_mul zh (2 * H) (m * j)
    have hpd := pow_diff_normSq (pow zh (2 * H)) w (normSq_pow zh hu_zh (2 * H)) hu_w (m * j)
    have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_left (pow w (m * j)) hp) hpd)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h2H)
    have hfac : Q.ofNat (m * j * (m * j)) * ((Q.ofNat (4 * Tab.S) * (tw_sub * (tw_sub * tw_sub))) *
        (Q.ofNat (4 * Tab.S) * (tw_sub * (tw_sub * tw_sub)))) ≈
        (Q.ofNat (4 * m * j * Tab.S) * (tw_sub * (tw_sub * tw_sub))) *
        (Q.ofNat (4 * m * j * Tab.S) * (tw_sub * (tw_sub * tw_sub))) := by
      simp only [Q.mul_def, Q.ofNat, Q.eq, Q.mul]; push_cast; grind
    have hmono : Q.ofNat (4 * m * j * Tab.S) * (tw_sub * (tw_sub * tw_sub)) ≤q
        Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) := by
      apply Q.mul_le_mul_of_nonneg_right htw3_nn
      apply qOfNat_le_of_le
      have h2j : 2 * j ≤ Tab.N := by omega
      have h1 : 2 * j * (2 * m * Tab.S) ≤ Tab.N * (2 * m * Tab.S) := Nat.mul_le_mul_right _ h2j
      grind
    have hnn1 : Q.zero ≤q Q.ofNat (4 * m * j * Tab.S) * (tw_sub * (tw_sub * tw_sub)) :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    exact normSq_le_mono hnn1 hmono (Q.le_of_le_of_eq hle hfac)
  -- 2. Distance from pow zh (m * R) to 1: ≤ 2 m S N t_half
  have hR_err : normSq (conj (pow zh (m * R)) - QC.one) ≤q
      (Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) * (Q.ofNat (2 * m * Tab.S * Tab.N) * t_half) := by
    have hcnj : normSq (conj (pow zh (m * R)) - QC.one) ≈ normSq (pow zh (m * R) - QC.one) := by
      simp only [normSq, QC.sub_def, QC.conj, QC.one, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
                 Q.sub, Q.add, Q.mul, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind
    have h1 := Q.le_of_eq_of_le hcnj (pow_psi_sub_one_normSq t_half (m * R))
    have hmono : Q.ofNat (2 * (m * R)) * t_half ≤q Q.ofNat (2 * m * Tab.S * Tab.N) * t_half := by
      apply Q.mul_le_mul_of_nonneg_right ht_nn
      apply qOfNat_le_of_le
      have h1 : m * R ≤ m * (Tab.S * Tab.N) := Nat.mul_le_mul_left m (Nat.le_of_lt hR_lt)
      grind
    have hnn1 : Q.zero ≤q Q.ofNat (2 * (m * R)) * t_half :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    exact normSq_le_mono hnn1 hmono h1
  -- 3. Table row error widened from errRow m j to errRow m Nhalf
  let rowQ : QC := qcOfInt ((Tab.rows.getD j []).getD (m - 1) (0, 0))
  have hrow_e : normSq (pow w (m * j) - rowQ) ≤q
      qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos * qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos := by
    have hsym : normSq (pow w (m * j) - rowQ) ≈ normSq (rowQ - pow w (m * j)) := by
      simp only [normSq, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
    have hle := Q.le_of_eq_of_le hsym (hrow_approx m hm1 hmK j hj)
    have hmon : qOfScaled (Tab.errRow m j : Int) SC SC_pos ≤q qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos := by
      simp only [qOfScaled, Q.le, TrigTable.errRow]
      have := mulErrIter_mono (Tab.errWm m) 0 j Tab.Nhalf hj
      have hm := Int.mul_le_mul_of_nonneg_right (show (mulErrIter (Tab.errWm m) 0 j : Int) ≤ (mulErrIter (Tab.errWm m) 0 Tab.Nhalf : Int) by exact_mod_cast this) (by omega : (0 : Int) ≤ SC)
      exact hm
    exact normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) hmon hle
  -- Combine the 3 errors cleanly via triangle inequality!
  let e1 := qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos
  let e2 := Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub))
  let e3 := Q.ofNat (2 * m * Tab.S * Tab.N) * t_half
  have he1 : Q.zero ≤q e1 := by simp only [e1, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
  have he2 : Q.zero ≤q e2 := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  have he3 : Q.zero ≤q e3 := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  have h12 : normSq (pow zh (2 * m * j * H) - rowQ) ≤q (e1 + e2) * (e1 + e2) := by
    have hsp : pow zh (2 * m * j * H) - rowQ ≈c (pow w (m * j) - rowQ) + (pow zh (2 * m * j * H) - pow w (m * j)) := by
      constructor <;> (simp only [QC.add_def, QC.sub_def, QC.add, QC.sub, Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind)
    exact Q.le_of_eq_of_le (normSq_eq hsp) (qc_triangle _ _ e1 e2 he1 he2 hrow_e hmj_err)
  have h12_nn : Q.zero ≤q e1 + e2 := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add he1 he2)
  constructor
  · -- Upper half: zetaPhase zh T m ((Nhalf + j) * H) ≈c pow zh (2 m j H) * conj (pow zh (m R))
    have hz_eq : zetaPhase zh T m ((Tab.Nhalf + j) * H) ≈c pow zh (2 * m * j * H) * conj (pow zh (m * R)) := by
      unfold zetaPhase
      have he : (m : Int) * (2 * (((Tab.Nhalf + j) * H : Nat) : Int) - (T : Int)) =
          ((2 * m * j * H : Nat) : Int) + (-((m * R : Nat) : Int)) := by
        rw [hT_eq]; push_cast; grind
      rw [he]
      exact eq_trans (zpow_add zh hu_zh _ _) (mul_eq_mul (eq_refl _) (zpow_neg zh _))
    have hsp : zetaPhase zh T m ((Tab.Nhalf + j) * H) - rowQ ≈c
        (pow zh (2 * m * j * H) - rowQ) + pow zh (2 * m * j * H) * (conj (pow zh (m * R)) - QC.one) := by
      have h1 : zetaPhase zh T m ((Tab.Nhalf + j) * H) - rowQ ≈c
          pow zh (2 * m * j * H) * conj (pow zh (m * R)) - rowQ :=
        ⟨Q.sub_eq_sub hz_eq.1 (Q.eq_refl _), Q.sub_eq_sub hz_eq.2 (Q.eq_refl _)⟩
      have h2 : pow zh (2 * m * j * H) * conj (pow zh (m * R)) - rowQ ≈c
          (pow zh (2 * m * j * H) - rowQ) + pow zh (2 * m * j * H) * (conj (pow zh (m * R)) - QC.one) := by
        constructor <;> (simp only [QC.add_def, QC.sub_def, QC.mul_def, QC.one, QC.add, QC.sub, QC.mul,
          Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind)
      exact eq_trans h1 h2
    have hR_mul : normSq (pow zh (2 * m * j * H) * (conj (pow zh (m * R)) - QC.one)) ≤q e3 * e3 := by
      have hm : normSq (pow zh (2 * m * j * H) * (conj (pow zh (m * R)) - QC.one)) ≈ normSq (conj (pow zh (m * R)) - QC.one) :=
        Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_pow zh hu_zh _) (Q.eq_refl _)) (Q.one_mul _))
      exact Q.le_of_eq_of_le hm hR_err
    exact Q.le_of_eq_of_le (normSq_eq hsp) (qc_triangle _ _ (e1 + e2) e3 h12_nn he3 h12 hR_mul)
  · -- Lower half: zetaPhase zh T m ((Nhalf - j) * H) ≈c conj (pow zh (2 m j H)) * conj (pow zh (m R))
    have hz_eq : zetaPhase zh T m ((Tab.Nhalf - j) * H) ≈c conj (pow zh (2 * m * j * H)) * conj (pow zh (m * R)) := by
      unfold zetaPhase
      have hsub : ((Tab.Nhalf - j : Nat) : Int) = (Tab.Nhalf : Int) - (j : Int) := by omega
      have he : (m : Int) * (2 * (((Tab.Nhalf - j) * H : Nat) : Int) - (T : Int)) =
          (-((2 * m * j * H : Nat) : Int)) + (-((m * R : Nat) : Int)) := by
        rw [hT_eq]; push_cast; rw [hsub]; grind
      rw [he]
      exact eq_trans (zpow_add zh hu_zh _ _) (mul_eq_mul (zpow_neg zh _) (zpow_neg zh _))
    have hsp : zetaPhase zh T m ((Tab.Nhalf - j) * H) - conj rowQ ≈c
        (conj (pow zh (2 * m * j * H)) - conj rowQ) + conj (pow zh (2 * m * j * H)) * (conj (pow zh (m * R)) - QC.one) := by
      have h1 : zetaPhase zh T m ((Tab.Nhalf - j) * H) - conj rowQ ≈c
          conj (pow zh (2 * m * j * H)) * conj (pow zh (m * R)) - conj rowQ :=
        ⟨Q.sub_eq_sub hz_eq.1 (Q.eq_refl _), Q.sub_eq_sub hz_eq.2 (Q.eq_refl _)⟩
      have h2 : conj (pow zh (2 * m * j * H)) * conj (pow zh (m * R)) - conj rowQ ≈c
          (conj (pow zh (2 * m * j * H)) - conj rowQ) + conj (pow zh (2 * m * j * H)) * (conj (pow zh (m * R)) - QC.one) := by
        constructor <;> (simp only [QC.add_def, QC.sub_def, QC.mul_def, QC.one, QC.add, QC.sub, QC.mul,
          Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind)
      exact eq_trans h1 h2
    have h12_conj : normSq (conj (pow zh (2 * m * j * H)) - conj rowQ) ≤q (e1 + e2) * (e1 + e2) := by
      have hc : normSq (conj (pow zh (2 * m * j * H)) - conj rowQ) ≈ normSq (pow zh (2 * m * j * H) - rowQ) := by
        simp only [normSq, QC.sub_def, QC.conj, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hc h12
    have hR_mul : normSq (conj (pow zh (2 * m * j * H)) * (conj (pow zh (m * R)) - QC.one)) ≤q e3 * e3 := by
      have hu_c : normSq (conj (pow zh (2 * m * j * H))) ≈ Q.one :=
        Q.eq_trans (normSq_conj _) (normSq_pow zh hu_zh _)
      have hm : normSq (conj (pow zh (2 * m * j * H)) * (conj (pow zh (m * R)) - QC.one)) ≈ normSq (conj (pow zh (m * R)) - QC.one) :=
        Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul hu_c (Q.eq_refl _)) (Q.one_mul _))
      exact Q.le_of_eq_of_le hm hR_err
    exact Q.le_of_eq_of_le (normSq_eq hsp) (qc_triangle _ _ (e1 + e2) e3 h12_nn he3 h12_conj hR_mul)

/-- Exact alternating geometric sum bound for `z_n^m = (psi t_half)^{2m}` when `2 m t_half ≤ 1/10`. -/
theorem altSum_approx (t_half : Q) (ht : Q.zero ≤q t_half) (m T : Nat)
    (hmt : Q.ofNat (2 * m) * t_half ≤q ⟨1, 10, by omega⟩) :
    Q.abs (sumAltPow (pow (psi t_half * psi t_half) m) T).re ≤q Q.ofInt 2 := by
  have hu : normSq (psi t_half) ≈ Q.one := normSq_psi t_half
  obtain ⟨u, hu_lo, hu_hi, hpow⟩ := psi_pow_root_exists t_half ht (2 * m) hmt
  have hzm : pow (psi t_half * psi t_half) m ≈c psi u := by
    have hsq : psi t_half * psi t_half ≈c pow (psi t_half) 2 := by
      show psi t_half * psi t_half ≈c (QC.one * psi t_half) * psi t_half
      exact mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)
    have hp : ∀ r, pow (psi t_half * psi t_half) r ≈c pow (pow (psi t_half) 2) r := fun r => by
      induction r with
      | zero => exact eq_refl QC.one
      | succ r ih => simp only [pow]; exact mul_eq_mul ih hsq
    exact eq_trans (hp m) (eq_trans (QC.eq_symm (pow_mul (psi t_half) 2 m)) hpow)
  have hsum_eq : ∀ k, sumAltPow (pow (psi t_half * psi t_half) m) k ≈c sumAltPow (psi u) k := fun k => by
    induction k with
    | zero => exact eq_refl QC.zero
    | succ k ih =>
      simp only [sumAltPow]
      have hpk : ∀ r, pow (pow (psi t_half * psi t_half) m) r ≈c pow (psi u) r := fun r => by
        induction r with
        | zero => exact eq_refl QC.one
        | succ r ihr => simp only [pow]; exact mul_eq_mul ihr hzm
      split
      · exact ⟨Q.add_eq_add ih.1 (hpk (k + 1)).1, Q.add_eq_add ih.2 (hpk (k + 1)).2⟩
      · exact ⟨Q.sub_eq_sub ih.1 (hpk (k + 1)).1, Q.sub_eq_sub ih.2 (hpk (k + 1)).2⟩
  -- u ≤ 1/10 + 1/1000 < 1 ⇒ (psi u).re ≥ 0!
  have hu_le1 : u ≤q Q.one := by
    have h1 : Q.ofNat (2 * m) * t_half ≤q ⟨1, 10, by omega⟩ := hmt
    have hnn : Q.zero ≤q Q.ofNat (2 * m) * t_half :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    have hcube : Q.ofNat ((2 * m) * (2 * m) * (2 * m)) * (t_half * (t_half * t_half)) ≤q ⟨1, 1000, by omega⟩ := by
      have heq : Q.ofNat ((2 * m) * (2 * m) * (2 * m)) * (t_half * (t_half * t_half)) ≈
          (Q.ofNat (2 * m) * t_half) * ((Q.ofNat (2 * m) * t_half) * (Q.ofNat (2 * m) * t_half)) := by
        simp only [Q.mul_def, Q.ofNat, Q.eq, Q.mul]; push_cast; grind
      have h10_nn : Q.zero ≤q (⟨1, 10, by omega⟩ : Q) := by simp only [Q.zero, Q.ofInt, Q.le]; decide
      have hsq := Q.le_trans (Q.mul_le_mul_of_nonneg_left hnn h1) (Q.mul_le_mul_of_nonneg_right h10_nn h1)
      have hc := Q.le_trans (Q.mul_le_mul_of_nonneg_left hnn hsq)
        (Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.mul, Q.le]; decide : Q.zero ≤q (⟨1, 10, by omega⟩ : Q) * ⟨1, 10, by omega⟩) h1)
      exact Q.le_of_eq_of_le heq (Q.le_trans hc (by simp only [Q.mul_def, Q.mul, Q.le]; decide))
    exact Q.le_trans hu_hi (Q.le_trans (Q.add_le_add h1 hcube) (by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.le]; decide))
  have hre_nn : Q.zero ≤q (psi u).re := by
    have hu_nn : Q.zero ≤q u := Q.le_trans (Q.le_of_eq_of_le (Q.zero_mul _).symm
      (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))) hu_lo
    simp only [psi, Q.zero, Q.one, Q.ofInt, Q.le] at hu_nn hu_le1 ⊢
    have h1 : 0 ≤ ((u.q : Int) - u.p) * ((u.q : Int) + u.p) := Int.mul_nonneg (by omega) (by omega)
    grind
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq (hsum_eq T).1) (alt_sum_abs_re_le_two (psi u) (normSq_psi u) hre_nn T)

/-- **Exact Geometric Sum Approximation (ZERO `π`, ZERO `sin`, ZERO `Real`!):**
    For `1 ≤ m ≤ Tab.K`, `n ≥ 1`, `2 * T = n * (n + 1)`, `B = T / (S * N) > 0`, `20 m tw_p ≤ B tw_q`:
      `|Re(∑_{s=1}^T z_n^{m s}) - n² * I_m| ≤ n² * δ_int(m) + n * C_int(m)`
    where `I_m = (wN_im / SC) / (8 m S N tw_sub)` and `δ_int(m) = (errWN m / SC + 4 m N S tw_sub³) / (8 m S N tw_sub)`. -/
theorem geomSum_approx (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (n T B m : Nat) (hn : 1 ≤ n) (h2T : 2 * T = n * (n + 1)) (hB : 0 < B)
    (hB_lo : Tab.S * Tab.N * B ≤ T) (hB_hi : T < Tab.S * Tab.N * (B + 1))
    (hm1 : 1 ≤ m) (hmK : m ≤ Tab.K) (hsmall : 20 * m * Tab.tw_p ≤ B * Tab.tw_q) :
    let hq : 0 < Tab.tw_q := by
      unfold checkTrigTable at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; omega
    let htwp : 0 < Tab.tw_p := (checkTrigTable_sound Tab hok).2.2.1
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let wN_im : Int := ((Tab.wN_chains.getD (m - 1) []).getD Tab.kN (0, 0)).2
    let den_m : Q := Q.ofNat (8 * m * Tab.S * Tab.N) * tw_sub
    have hden_pos : 0 < den_m.p := by
      simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
      have hS : 0 < Tab.S := two_pow_pos Tab.kS
      have hN : 0 < Tab.N := two_pow_pos Tab.kN
      have : 0 < 8 * m * Tab.S * Tab.N := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hm1) hS) hN
      exact Int.mul_pos (by exact_mod_cast this) (by exact_mod_cast htwp)
    let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hden_pos
    let δ_int_m : Q := Q.divPos
      (qOfScaled (Tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)))
      den_m hden_pos
    let C_int_m : Q := Q.ofNat (Tab.S * Tab.N + 4) + δ_int_m +
      Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * Tab.S * Tab.N)) den_m hden_pos
    Q.abs ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m) ≤q
      Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m := by
  intro hq htwp tw_sub t_half zh wN_im den_m hden_pos I_m δ_int_m C_int_m
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, hkN1, _, htwle, _, hwN_approx, _⟩ := htab
  have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
  have htw_10 : tw_sub ≤q ⟨1, 10, by omega⟩ := by simp only [tw_sub, Q.le]; omega
  have ht_pos : 0 < t_half.p := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.mul]; omega
  have ht_nn : Q.zero ≤q t_half := by rw [Q.nonneg_iff]; omega
  have hmt : Q.ofNat (2 * m) * t_half ≤q ⟨1, 10, by omega⟩ := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.mul_def, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    push_cast; rw [hBn]
    have : (20 * m * Tab.tw_p : Int) ≤ (B * Tab.tw_q : Int) := by exact_mod_cast hsmall
    grind
  obtain ⟨u, hu_lo, hu_hi, hpow_u⟩ := psi_pow_root_exists t_half ht_nn (2 * m) hmt
  have hzm : pow (zh * zh) m ≈c psi u := by
    have hsq : zh * zh ≈c pow zh 2 := by
      show zh * zh ≈c (QC.one * zh) * zh
      exact mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)
    have hp : ∀ r, pow (zh * zh) r ≈c pow (pow zh 2) r := fun r => by
      induction r with
      | zero => exact eq_refl QC.one
      | succ r ih => simp only [pow]; exact mul_eq_mul ih hsq
    exact eq_trans (hp m) (eq_trans (QC.eq_symm (pow_mul zh 2 m)) hpow_u)
  have hsp_eq : ∀ k, sumPow (pow (zh * zh) m) k ≈c sumPow (psi u) k := fun k => by
    induction k with
    | zero => exact eq_refl QC.zero
    | succ k ih =>
      simp only [sumPow]
      have hpk : ∀ r, pow (pow (zh * zh) m) r ≈c pow (psi u) r := fun r => by
        induction r with
        | zero => exact eq_refl QC.one
        | succ r ihr => simp only [pow]; exact mul_eq_mul ihr hzm
      exact ⟨Q.add_eq_add ih.1 (hpk (k + 1)).1, Q.add_eq_add ih.2 (hpk (k + 1)).2⟩
  -- 1. u > 0 and geom_sum_psi_re gives (sumPow (psi u) T).re ≈ D.im / (2 u) - D.re / 2
  have h2mt_pos : 0 < (Q.ofNat (2 * m) * t_half).p := by
    simp only [Q.mul_def, Q.ofNat, Q.mul]; exact Int.mul_pos (by omega) ht_pos
  have hu_pos : 0 < u.p := by
    have hq1 := Q.q_pos_int (Q.ofNat (2 * m) * t_half); have hq2 := Q.q_pos_int u
    simp only [Q.le] at hu_lo
    have : 0 < (Q.ofNat (2 * m) * t_half).p * (u.q : Int) := Int.mul_pos h2mt_pos hq2
    have : 0 < u.p * ((Q.ofNat (2 * m) * t_half).q : Int) := by omega
    by_cases hp' : 0 < u.p
    · exact hp'
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : u.p ≤ 0) (by omega : 0 ≤ ((Q.ofNat (2 * m) * t_half).q : Int))
      omega
  have h2u_pos : 0 < (Q.ofInt 2 * u).p := by simp only [Q.mul_def, Q.ofInt, Q.mul]; omega
  have h4mt_pos : 0 < (Q.ofNat (4 * m) * t_half).p := by
    simp only [Q.mul_def, Q.ofNat, Q.mul]; exact Int.mul_pos (by omega) ht_pos
  let D : QC := pow (psi u) (T + 1) - psi u
  have hgeom := geom_sum_psi_re u hu_pos T
  have hS_expr : (sumPow (psi u) T).re ≈
      Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega) := by
    apply Q_eq_of_mul_eq_mul_pos h2u_pos
    have hR : (Q.ofInt 2 * u) * (Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega)) ≈
        D.im - u * D.re := by
      have h1 : (Q.ofInt 2 * u) * Q.divPos D.im (Q.ofInt 2 * u) h2u_pos ≈ D.im := by
        unfold Q.divPos
        exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_invPos _ h2u_pos))) (Q.mul_one _)))
      have h2 : (Q.ofInt 2 * u) * Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega) ≈ u * D.re := by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      have hdist : (Q.ofInt 2 * u) * (Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega)) ≈
          (Q.ofInt 2 * u) * Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - (Q.ofInt 2 * u) * Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
      exact Q.eq_trans hdist (Q.sub_eq_sub h1 h2)
    exact Q.eq_trans hgeom hR.symm
  -- 2. Bound |D.re / 2| ≤ 1 and |D.im| ≤ 2
  have hD_re : Q.abs (Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega)) ≤q Q.one := by
    have hd : Q.abs D.re ≤q Q.ofInt 2 :=
      Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eq (Q.add_le_add (unit_abs_re_le_one _ (normSq_pow _ (normSq_psi u) (T + 1)))
        (Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]) (unit_abs_re_le_one _ (normSq_psi u))))
        (by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide))
    simp only [Q.divPos, Q.invPos, Q.abs, Q.mul, Q.one, Q.ofInt, Q.le] at hd ⊢
    have h2 : Int.toNat 2 = 2 := rfl
    rw [h2]; push_cast at hd ⊢; simp only [Int.mul_one] at hd ⊢; omega
  have hD_im : Q.abs D.im ≤q Q.ofInt 2 :=
    Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eq (Q.add_le_add (unit_abs_im_le_one _ (normSq_pow _ (normSq_psi u) (T + 1)))
      (Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]) (unit_abs_im_le_one _ (normSq_psi u))))
      (by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide))
  -- 3. Bound |D.im / (2 u) - D.im / (4 m t_half)| ≤ 1!
  have hterm1 : Q.abs (Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) ≤q Q.one := by
    have hdiff_id : Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
        -D.im * Q.divPos (u - Q.ofNat (2 * m) * t_half) (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half))
          (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos h2mt_pos) := by
      apply Q_eq_of_mul_eq_mul_pos (show 0 < (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)).p by
        simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos h4mt_pos)
      have hA : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * Q.divPos D.im (Q.ofInt 2 * u) h2u_pos ≈
          (Q.ofNat (4 * m) * t_half) * D.im := by
        unfold Q.divPos
        have := Q.mul_invPos (Q.ofInt 2 * u) h2u_pos
        have h1 : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * (D.im * Q.invPos (Q.ofInt 2 * u) h2u_pos) ≈
            (Q.ofInt 2 * u * Q.invPos (Q.ofInt 2 * u) h2u_pos) * ((Q.ofNat (4 * m) * t_half) * D.im) := by
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul this (Q.eq_refl _)) (Q.one_mul _))
      have hB' : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
          (Q.ofInt 2 * u) * D.im := by
        unfold Q.divPos
        have := Q.mul_invPos (Q.ofNat (4 * m) * t_half) h4mt_pos
        have h1 : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * (D.im * Q.invPos (Q.ofNat (4 * m) * t_half) h4mt_pos) ≈
            ((Q.ofNat (4 * m) * t_half) * Q.invPos (Q.ofNat (4 * m) * t_half) h4mt_pos) * ((Q.ofInt 2 * u) * D.im) := by
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul this (Q.eq_refl _)) (Q.one_mul _))
      have hC : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) *
          (-D.im * Q.divPos (u - Q.ofNat (2 * m) * t_half) (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half))
            (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos h2mt_pos)) ≈
          -D.im * (Q.ofInt 2 * (u - Q.ofNat (2 * m) * t_half)) := by
        unfold Q.divPos
        have hp' : 0 < (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half)).p := by
          simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos h2mt_pos
        have hinv := Q.mul_invPos _ hp'
        have h4eq : Q.ofNat (4 * m) * t_half ≈ Q.ofInt 2 * (Q.ofNat (2 * m) * t_half) := by
          simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
        have h1 : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) *
            (-D.im * ((u - Q.ofNat (2 * m) * t_half) * Q.invPos (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half)) hp')) ≈
            ((Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half)) * Q.invPos (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half)) hp') *
            (-D.im * (Q.ofInt 2 * (u - Q.ofNat (2 * m) * t_half))) := by
          have := Q.mul_eq_mul (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2 * u)) h4eq)
            (Q.eq_refl (-D.im * ((u - Q.ofNat (2 * m) * t_half) * Q.invPos (Q.ofInt 2 * u * (Q.ofNat (2 * m) * t_half)) hp')))
          refine Q.eq_trans this ?_
          simp only [Q.mul_def, Q.eq, Q.mul]; grind
        exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul hinv (Q.eq_refl _)) (Q.one_mul _))
      have hdist : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) *
          (Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) ≈
          (Q.ofNat (4 * m) * t_half) * D.im - (Q.ofInt 2 * u) * D.im := by
        have hd : (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) *
            (Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) ≈
            (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * Q.divPos D.im (Q.ofInt 2 * u) h2u_pos -
            (Q.ofInt 2 * u * (Q.ofNat (4 * m) * t_half)) * Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos := by
          simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
        exact Q.eq_trans hd (Q.sub_eq_sub hA hB')
      have halg : (Q.ofNat (4 * m) * t_half) * D.im - (Q.ofInt 2 * u) * D.im ≈
          -D.im * (Q.ofInt 2 * (u - Q.ofNat (2 * m) * t_half)) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
        push_cast; grind
      exact Q.eq_trans hdist (Q.eq_trans halg hC.symm)
    let x := Q.ofNat (2 * m) * t_half
    have hx_pos : 0 < x.p := h2mt_pos
    have hx_nn : Q.zero ≤q x := by rw [Q.nonneg_iff]; omega
    have hnum_nn : Q.zero ≤q u - x := Q.le_of_eq_of_le (Q.sub_self x).symm (Q.sub_le_sub hu_lo (Q.le_refl x))
    have hnum_le : u - x ≤q x * (x * x) := by
      have hcube : Q.ofNat ((2 * m) * (2 * m) * (2 * m)) * (t_half * (t_half * t_half)) ≈ x * (x * x) := by
        simp only [x, Q.mul_def, Q.ofNat, Q.eq, Q.mul]; push_cast; grind
      have h1 := Q.sub_le_sub (Q.le_of_le_of_eq hu_hi (Q.add_eq_add (Q.eq_refl x) hcube)) (Q.le_refl x)
      have h2 : (x + x * (x * x)) - x ≈ x * (x * x) := by
        simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
      exact Q.le_of_le_of_eq h1 h2
    have hquot_le : Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos) ≤q
        Q.divPos Q.one (Q.ofInt 2) (by simp only [Q.ofInt]; omega) := by
      have hp' : 0 < (Q.ofInt 2 * u * x).p := by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos
      apply Q_le_of_mul_le_mul_pos hp'
      have hL : (Q.ofInt 2 * u * x) * Q.divPos (u - x) (Q.ofInt 2 * u * x) hp' ≈ u - x := by
        unfold Q.divPos
        exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_invPos _ hp'))) (Q.mul_one _)))
      have hR : (Q.ofInt 2 * u * x) * Q.divPos Q.one (Q.ofInt 2) (by simp only [Q.ofInt]; omega) ≈ u * x := by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.one, Q.ofInt, Q.mul, Q.eq]; grind
      have hx2 : x * (x * x) ≤q x * x := by
        have hx1 : x ≤q Q.one := Q.le_trans hmt (by simp only [Q.one, Q.ofInt, Q.le]; decide)
        exact Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left hx_nn (Q.mul_le_mul_of_nonneg_left hx_nn hx1))
          (Q.mul_eq_mul (Q.eq_refl x) (Q.mul_one x))
      have hux : x * x ≤q u * x := Q.mul_le_mul_of_nonneg_right hx_nn hu_lo
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq (Q.le_trans hnum_le (Q.le_trans hx2 hux)) hR.symm)
    have hquot_nn : Q.zero ≤q Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos) := by
      unfold Q.divPos
      exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
        (by simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]; omega) hnum_nn)
    have habs_m : Q.abs (-D.im * Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos)) ≈
        Q.abs D.im * Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos) := by
      have h1 := Q.abs_mul (-D.im) (Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos))
      have h2 : Q.abs (-D.im) ≈ Q.abs D.im := by simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]
      have h3 : Q.abs (Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos)) ≈
          Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos) :=
        Q.abs_of_nonneg hquot_nn
      exact Q.eq_trans h1 (Q.mul_eq_mul h2 h3)
    have hprod : Q.abs D.im * Q.divPos (u - x) (Q.ofInt 2 * u * x) (by simp only [Q.mul_def, Q.mul]; exact Int.mul_pos h2u_pos hx_pos) ≤q Q.one := by
      have h1 := Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg D.im) hquot_le
      have hhalf_nn : Q.zero ≤q Q.divPos Q.one (Q.ofInt 2) (by simp only [Q.ofInt]; omega) := by
        simp only [Q.divPos, Q.invPos, Q.zero, Q.one, Q.ofInt, Q.mul, Q.le]; decide
      have h2 := Q.mul_le_mul_of_nonneg_right hhalf_nn hD_im
      have h3 : Q.ofInt 2 * Q.divPos Q.one (Q.ofInt 2) (by simp only [Q.ofInt]; omega) ≈ Q.one := by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.one, Q.ofInt, Q.mul, Q.eq]; decide
      exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
    exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hdiff_id) habs_m) hprod
  -- 4. Bound |D.im - wN_im / SC| ≤ errWN m / SC + 4 m N S tw_sub³ + (4 m S N + 8 m) * t_half!
  let R : Nat := T - Tab.N * (Tab.S * B)
  have hNH_eq : Tab.N * (Tab.S * B) = Tab.S * Tab.N * B := by grind
  have hR_lt : R < Tab.S * Tab.N := by
    have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hT_eq : T = Tab.N * (Tab.S * B) + R := by omega
  let w : QC := pow (psi tw_sub) (2 * Tab.S)
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) (2 * Tab.S)
  have htw3_nn : Q.zero ≤q tw_sub * (tw_sub * tw_sub) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
      (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)) htw_nn)
  let eWN := qOfScaled (Tab.errWN m : Int) SC SC_pos
  let eCub := Q.ofNat (4 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub))
  let eRem := Q.ofNat (4 * m * Tab.S * Tab.N) * t_half
  have heWN : Q.zero ≤q eWN := by simp only [eWN, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
  have heCub : Q.zero ≤q eCub := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  have heRem : Q.zero ≤q eRem := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
  let wN_q : QC := qcOfInt ((Tab.wN_chains.getD (m - 1) []).getD Tab.kN (0, 0))
  have hpowT_err : normSq (pow (psi u) (T + 1) - wN_q) ≤q (eWN + eCub + eRem) * (eWN + eCub + eRem) := by
    have hpT : pow (psi u) (T + 1) ≈c pow zh (2 * m * (Tab.N * (Tab.S * B))) * pow zh (2 * m * (R + 1)) := by
      have hp1 : ∀ r, pow (psi u) r ≈c pow (pow zh (2 * m)) r := fun r => by
        induction r with
        | zero => exact eq_refl QC.one
        | succ r ihr => simp only [pow]; exact mul_eq_mul ihr (QC.eq_symm hpow_u)
      have h1 := eq_trans (hp1 (T + 1)) (QC.eq_symm (pow_mul zh (2 * m) (T + 1)))
      have he : 2 * m * (T + 1) = 2 * m * (Tab.N * (Tab.S * B)) + 2 * m * (R + 1) := by rw [hT_eq]; grind
      rw [he] at h1
      exact eq_trans h1 (pow_add zh _ _)
    have h2H := pow_zhalf_2H_approx tw_sub htw_nn htw_10 Tab.S B hB
    have hN_err : normSq (pow zh (2 * m * (Tab.N * (Tab.S * B))) - pow w (m * Tab.N)) ≤q eCub * eCub := by
      have hp : pow zh (2 * m * (Tab.N * (Tab.S * B))) ≈c pow (pow zh (2 * (Tab.S * B))) (m * Tab.N) := by
        have he : 2 * m * (Tab.N * (Tab.S * B)) = (2 * (Tab.S * B)) * (m * Tab.N) := by grind
        rw [he]; exact pow_mul zh _ _
      have hpd := pow_diff_normSq (pow zh (2 * (Tab.S * B))) w (normSq_pow zh hu_zh _) hu_w (m * Tab.N)
      have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_left (pow w (m * Tab.N)) hp) hpd)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h2H)
      have hfac : Q.ofNat (m * Tab.N * (m * Tab.N)) * ((Q.ofNat (4 * Tab.S) * (tw_sub * (tw_sub * tw_sub))) *
          (Q.ofNat (4 * Tab.S) * (tw_sub * (tw_sub * tw_sub)))) ≈ eCub * eCub := by
        simp only [eCub, Q.mul_def, Q.ofNat, Q.eq, Q.mul]; push_cast; grind
      exact Q.le_of_le_of_eq hle hfac
    have hWN_e : normSq (pow w (m * Tab.N) - wN_q) ≤q eWN * eWN := by
      have hsym : normSq (pow w (m * Tab.N) - wN_q) ≈ normSq (wN_q - pow w (m * Tab.N)) := by
        simp only [normSq, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hsym (hwN_approx m hm1 hmK)
    have hR1_e : normSq (pow zh (2 * m * (R + 1)) - QC.one) ≤q eRem * eRem := by
      have h1 := pow_psi_sub_one_normSq t_half (2 * m * (R + 1))
      have hmono : Q.ofNat (2 * (2 * m * (R + 1))) * t_half ≤q eRem := by
        apply Q.mul_le_mul_of_nonneg_right ht_nn
        apply qOfNat_le_of_le
        have : m * (R + 1) ≤ m * (Tab.S * Tab.N) := Nat.mul_le_mul_left m (by omega)
        grind
      exact normSq_le_mono (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))) hmono h1
    have h12 : normSq (pow zh (2 * m * (Tab.N * (Tab.S * B))) - wN_q) ≤q (eWN + eCub) * (eWN + eCub) := by
      have hsp : pow zh (2 * m * (Tab.N * (Tab.S * B))) - wN_q ≈c
          (pow w (m * Tab.N) - wN_q) + (pow zh (2 * m * (Tab.N * (Tab.S * B))) - pow w (m * Tab.N)) := by
        constructor <;> (simp only [QC.add_def, QC.sub_def, QC.add, QC.sub, Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind)
      exact Q.le_of_eq_of_le (normSq_eq hsp) (qc_triangle _ _ eWN eCub heWN heCub hWN_e hN_err)
    have hsp : pow (psi u) (T + 1) - wN_q ≈c
        (pow zh (2 * m * (Tab.N * (Tab.S * B))) - wN_q) + pow zh (2 * m * (Tab.N * (Tab.S * B))) * (pow zh (2 * m * (R + 1)) - QC.one) := by
      have h1 : pow (psi u) (T + 1) - wN_q ≈c
          pow zh (2 * m * (Tab.N * (Tab.S * B))) * pow zh (2 * m * (R + 1)) - wN_q :=
        ⟨Q.sub_eq_sub hpT.1 (Q.eq_refl _), Q.sub_eq_sub hpT.2 (Q.eq_refl _)⟩
      have h2 : pow zh (2 * m * (Tab.N * (Tab.S * B))) * pow zh (2 * m * (R + 1)) - wN_q ≈c
          (pow zh (2 * m * (Tab.N * (Tab.S * B))) - wN_q) + pow zh (2 * m * (Tab.N * (Tab.S * B))) * (pow zh (2 * m * (R + 1)) - QC.one) := by
        constructor <;> (simp only [QC.add_def, QC.sub_def, QC.mul_def, QC.one, QC.add, QC.sub, QC.mul,
          Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind)
      exact eq_trans h1 h2
    have hRm : normSq (pow zh (2 * m * (Tab.N * (Tab.S * B))) * (pow zh (2 * m * (R + 1)) - QC.one)) ≤q eRem * eRem := by
      have hm : normSq (pow zh (2 * m * (Tab.N * (Tab.S * B))) * (pow zh (2 * m * (R + 1)) - QC.one)) ≈
          normSq (pow zh (2 * m * (R + 1)) - QC.one) :=
        Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_pow zh hu_zh _) (Q.eq_refl _)) (Q.one_mul _))
      exact Q.le_of_eq_of_le hm hR1_e
    have h12_nn : Q.zero ≤q eWN + eCub := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add heWN heCub)
    exact Q.le_of_eq_of_le (normSq_eq hsp) (qc_triangle _ _ (eWN + eCub) eRem h12_nn heRem h12 hRm)
  -- Also |(psi u).im| ≤ 2 u ≤ 8 m t_half!
  have hpsiu_im : Q.abs (psi u).im ≤q Q.ofNat (8 * m) * t_half := by
    have h1 : Q.abs (psi u).im ≤q Q.ofInt 2 * u := by
      have hre_nn : Q.zero ≤q (psi u).im := by
        simp only [psi, Q.zero, Q.ofInt, Q.le]
        have := Q.q_pos_int u; have : 0 ≤ 2 * u.p * (u.q : Int) := Int.mul_nonneg (by omega) (by omega); omega
      refine Q.le_of_eq_of_le (Q.abs_of_nonneg hre_nn) ?_
      simp only [psi, Q.mul_def, Q.ofInt, Q.mul, Q.le]
      have hq_pos := Q.q_pos_int u
      have hden_pos : 0 < (u.q : Int) * (u.q : Int) + u.p * u.p := by
        have := Int.mul_pos hq_pos hq_pos; have := Int.mul_pos hu_pos hu_pos; omega
      have htoNat : ((((u.q : Int) * (u.q : Int) + u.p * u.p).toNat : Nat) : Int) = (u.q : Int) * (u.q : Int) + u.p * u.p :=
        Int.toNat_of_nonneg (by omega)
      push_cast; rw [htoNat]
      have : 0 ≤ 2 * u.p * (u.p * u.p) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      grind
    have h2u_le : Q.ofInt 2 * u ≤q Q.ofNat (8 * m) * t_half := by
      let x := Q.ofNat (2 * m) * t_half
      have hx_nn : Q.zero ≤q x := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
      have hx1 : x ≤q Q.one := Q.le_trans hmt (by simp only [Q.one, Q.ofInt, Q.le]; decide)
      have hcube : Q.ofNat ((2 * m) * (2 * m) * (2 * m)) * (t_half * (t_half * t_half)) ≤q x := by
        have heq : Q.ofNat ((2 * m) * (2 * m) * (2 * m)) * (t_half * (t_half * t_half)) ≈ x * (x * x) := by
          simp only [x, Q.mul_def, Q.ofNat, Q.eq, Q.mul]; push_cast; grind
        have hsq : x * x ≤q Q.one := Q.le_of_le_of_eq (Q.le_trans (Q.mul_le_mul_of_nonneg_left hx_nn hx1)
          (Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; decide) hx1)) (Q.mul_one Q.one)
        exact Q.le_of_eq_of_le heq (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left hx_nn hsq) (Q.mul_one x))
      have hu2x : u ≤q x + x := Q.le_trans hu_hi (Q.add_le_add (Q.le_refl x) hcube)
      have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; omega : Q.zero ≤q Q.ofInt 2) hu2x
      have hR : Q.ofInt 2 * (x + x) ≈ Q.ofNat (8 * m) * t_half := by
        simp only [x, Q.add_def, Q.mul_def, Q.ofInt, Q.ofNat, Q.eq, Q.add, Q.mul]; push_cast; grind
      exact Q.le_of_le_of_eq hm hR
    exact Q.le_trans h1 h2u_le
  have hDim_diff : Q.abs (D.im - qOfScaled wN_im SC SC_pos) ≤q eWN + eCub + eRem + Q.ofNat (8 * m) * t_half := by
    have hsp : D.im - qOfScaled wN_im SC SC_pos ≈ (pow (psi u) (T + 1) - wN_q).im + -(psi u).im := by
      simp only [D, wN_q, wN_im, qcOfInt, qOfScaled, QC.sub_def, QC.sub, Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    have hnn123 : Q.zero ≤q eWN + eCub + eRem :=
      Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add heWN heCub)) heRem)
    have h1 := qc_abs_im_le _ _ hnn123 hpowT_err
    have h2 : Q.abs (-(psi u).im) ≤q Q.ofNat (8 * m) * t_half :=
      Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]) hpsiu_im
    exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add h1 h2))
  -- 5. Divide by 4 m t_half = den_m / (2 S N B)!
  have hinv_eq : ∀ y : Q, Q.divPos y (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
      Q.ofNat (2 * Tab.S * Tab.N * B) * Q.divPos y den_m hden_pos := fun y => by
    apply Q_eq_of_mul_eq_mul_pos h4mt_pos
    have hL : (Q.ofNat (4 * m) * t_half) * Q.divPos y (Q.ofNat (4 * m) * t_half) h4mt_pos ≈ y := by
      unfold Q.divPos
      exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans (Q.mul_assoc _ _ _)
        (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_invPos _ h4mt_pos))) (Q.mul_one _)))
    have hR : (Q.ofNat (4 * m) * t_half) * (Q.ofNat (2 * Tab.S * Tab.N * B) * Q.divPos y den_m hden_pos) ≈ y := by
      have hden_id : (Q.ofNat (4 * m) * t_half) * Q.ofNat (2 * Tab.S * Tab.N * B) ≈ den_m := by
        simp only [t_half, den_m, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hBn]; grind
      have h1 : (Q.ofNat (4 * m) * t_half) * (Q.ofNat (2 * Tab.S * Tab.N * B) * Q.divPos y den_m hden_pos) ≈
          den_m * Q.divPos y den_m hden_pos :=
        Q.eq_trans (Q.mul_assoc _ _ _).symm (Q.mul_eq_mul hden_id (Q.eq_refl _))
      have h2 : den_m * Q.divPos y den_m hden_pos ≈ y := by
        unfold Q.divPos
        exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans (Q.mul_assoc _ _ _)
          (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_invPos _ hden_pos))) (Q.mul_one _)))
      exact Q.eq_trans h1 h2
    exact Q.eq_trans hL hR.symm
  -- Term 2: |(D.im - wN_im/SC) / (4 m t_half)| ≤ (n^2 + n) * δ_int_m + (S * N + 2)
  have hterm2 : Q.abs (Q.divPos (D.im - qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos) ≤q
      Q.ofNat (n * n) * δ_int_m + Q.ofNat n * (δ_int_m + Q.ofNat (Tab.S * Tab.N + 2)) := by
    have habs_div : Q.abs (Q.divPos (D.im - qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos) ≈
        Q.divPos (Q.abs (D.im - qOfScaled wN_im SC SC_pos)) (Q.ofNat (4 * m) * t_half) h4mt_pos := by
      unfold Q.divPos
      exact Q.eq_trans (Q.abs_mul _ _) (Q.mul_eq_mul (Q.eq_refl _) (Q.abs_of_nonneg (by simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]; omega)))
    have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat (4 * m) * t_half) h4mt_pos := by simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]; omega
    have h1 : Q.divPos (Q.abs (D.im - qOfScaled wN_im SC SC_pos)) (Q.ofNat (4 * m) * t_half) h4mt_pos ≤q
        Q.divPos (eWN + eCub + (eRem + Q.ofNat (8 * m) * t_half)) (Q.ofNat (4 * m) * t_half) h4mt_pos := by
      unfold Q.divPos
      refine Q.mul_le_mul_of_nonneg_right hinv_nn (Q.le_of_le_of_eq hDim_diff ?_)
      simp only [Q.add_def, Q.add, Q.eq]; grind
    have hsp : Q.divPos (eWN + eCub + (eRem + Q.ofNat (8 * m) * t_half)) (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
        Q.ofNat (2 * Tab.S * Tab.N * B) * δ_int_m + Q.ofNat (Tab.S * Tab.N + 2) := by
      have ha : Q.divPos (eWN + eCub + (eRem + Q.ofNat (8 * m) * t_half)) (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
          Q.divPos (eWN + eCub) (Q.ofNat (4 * m) * t_half) h4mt_pos +
          Q.divPos (eRem + Q.ofNat (8 * m) * t_half) (Q.ofNat (4 * m) * t_half) h4mt_pos := by
        unfold Q.divPos; exact Q.right_distrib _ _ _
      have hb : Q.divPos (eRem + Q.ofNat (8 * m) * t_half) (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
          Q.ofNat (Tab.S * Tab.N + 2) := by
        apply Q_eq_of_mul_eq_mul_pos h4mt_pos
        have hL : (Q.ofNat (4 * m) * t_half) * Q.divPos (eRem + Q.ofNat (8 * m) * t_half) (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
            eRem + Q.ofNat (8 * m) * t_half := by
          unfold Q.divPos
          exact Q.eq_trans (Q.mul_comm _ _) (Q.eq_trans (Q.mul_assoc _ _ _)
            (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.eq_trans (Q.mul_comm _ _) (Q.mul_invPos _ h4mt_pos))) (Q.mul_one _)))
        have hR : (Q.ofNat (4 * m) * t_half) * Q.ofNat (Tab.S * Tab.N + 2) ≈ eRem + Q.ofNat (8 * m) * t_half := by
          simp only [eRem, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        exact Q.eq_trans hL hR.symm
      exact Q.eq_trans ha (Q.add_eq_add (hinv_eq (eWN + eCub)) hb)
    have h2SNB_le : 2 * Tab.S * Tab.N * B ≤ n * n + n := by
      have : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
      grind
    have hδ_nn : Q.zero ≤q δ_int_m := by
      unfold δ_int_m Q.divPos
      exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
        (by simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]; omega)
        (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add heWN heCub)))
    have hB_le : Q.ofNat (2 * Tab.S * Tab.N * B) * δ_int_m ≤q Q.ofNat (n * n) * δ_int_m + Q.ofNat n * δ_int_m := by
      have h1' : Q.ofNat (2 * Tab.S * Tab.N * B) ≤q Q.ofNat (n * n + n) := qOfNat_le_of_le h2SNB_le
      have h2' := Q.mul_le_mul_of_nonneg_right hδ_nn h1'
      have h3' : Q.ofNat (n * n + n) * δ_int_m ≈ Q.ofNat (n * n) * δ_int_m + Q.ofNat n * δ_int_m := by
        simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
      exact Q.le_of_le_of_eq h2' h3'
    have hsn_le : Q.ofNat (Tab.S * Tab.N + 2) ≤q Q.ofNat n * Q.ofNat (Tab.S * Tab.N + 2) := by
      have h1 : Q.ofNat (Tab.S * Tab.N + 2) ≤q Q.ofNat (n * (Tab.S * Tab.N + 2)) :=
        qOfNat_le_of_le (by have := Nat.mul_le_mul_right (Tab.S * Tab.N + 2) hn; omega)
      exact Q.le_of_le_of_eq h1 (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
    have hcomb := Q.add_le_add hB_le hsn_le
    have hre : (Q.ofNat (n * n) * δ_int_m + Q.ofNat n * δ_int_m) + Q.ofNat n * Q.ofNat (Tab.S * Tab.N + 2) ≈
        Q.ofNat (n * n) * δ_int_m + Q.ofNat n * (δ_int_m + Q.ofNat (Tab.S * Tab.N + 2)) := by
      simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    exact Q.le_of_eq_of_le habs_div (Q.le_trans (Q.le_of_le_of_eq h1 hsp) (Q.le_of_le_of_eq hcomb hre))
  -- Term 3: |wN_im/SC / (4 m t_half) - n^2 * I_m| = |(2 S N B - n^2) * I_m| ≤ n * (1 + 2 S N) * |I_m|
  have hterm3 : Q.abs (Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.ofNat (n * n) * I_m) ≤q
      Q.ofNat n * (Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * Tab.S * Tab.N)) den_m hden_pos) := by
    have heq : Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.ofNat (n * n) * I_m ≈
        (Q.ofNat (2 * Tab.S * Tab.N * B) - Q.ofNat (n * n)) * I_m := by
      have h1 := Q.sub_eq_sub (hinv_eq (qOfScaled wN_im SC SC_pos)) (Q.eq_refl (Q.ofNat (n * n) * I_m))
      have h2 : Q.ofNat (2 * Tab.S * Tab.N * B) * I_m - Q.ofNat (n * n) * I_m ≈
          (Q.ofNat (2 * Tab.S * Tab.N * B) - Q.ofNat (n * n)) * I_m := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
      exact Q.eq_trans h1 h2
    have hgap : Q.abs (Q.ofNat (2 * Tab.S * Tab.N * B) - Q.ofNat (n * n)) ≤q Q.ofNat n * Q.ofNat (1 + 2 * Tab.S * Tab.N) := by
      have hlo_2 : n * n + n < 2 * Tab.S * Tab.N * B + 2 * Tab.S * Tab.N := by
        have : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
        have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
        grind
      have hhi_2 : 2 * Tab.S * Tab.N * B ≤ n * n + n := by
        have : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
        grind
      have hsn_nn : (0 : Int) ≤ 2 * (Tab.S : Int) * (Tab.N : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      have h1 : ((2 * Tab.S * Tab.N * B : Nat) : Int) - ((n * n : Nat) : Int) ≤ (n : Int) * (1 + 2 * (Tab.S : Int) * (Tab.N : Int)) := by
        have : (n : Int) ≤ (n : Int) * (1 + 2 * (Tab.S : Int) * (Tab.N : Int)) := by
          have : 0 ≤ (n : Int) * (2 * (Tab.S : Int) * (Tab.N : Int)) := Int.mul_nonneg (by omega) hsn_nn
          grind
        grind
      have h2 : -((n : Int) * (1 + 2 * (Tab.S : Int) * (Tab.N : Int))) ≤ ((2 * Tab.S * Tab.N * B : Nat) : Int) - ((n * n : Nat) : Int) := by
        have : 2 * (Tab.S : Int) * (Tab.N : Int) ≤ (n : Int) * (2 * (Tab.S : Int) * (Tab.N : Int)) := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ n) hsn_nn
          grind
        grind
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.abs, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
      push_cast
      have h3 : ((((2 * Tab.S * Tab.N * B : Nat) : Int) - ((n * n : Nat) : Int)).natAbs : Int) ≤
          (n : Int) * (1 + 2 * (Tab.S : Int) * (Tab.N : Int)) := by omega
      push_cast at h3
      grind
    have hI_abs : Q.abs I_m ≈ Q.abs (qOfScaled wN_im SC SC_pos) * Q.invPos den_m hden_pos := by
      unfold I_m Q.divPos
      exact Q.eq_trans (Q.abs_mul _ _) (Q.mul_eq_mul (Q.eq_refl _) (Q.abs_of_nonneg (by simp only [Q.invPos, Q.zero, Q.ofInt, Q.le]; omega)))
    have hprod := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg I_m) hgap
    have hR : (Q.ofNat n * Q.ofNat (1 + 2 * Tab.S * Tab.N)) * Q.abs I_m ≈
        Q.ofNat n * (Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * Tab.S * Tab.N)) den_m hden_pos) := by
      have h1 := Q.mul_eq_mul (Q.eq_refl (Q.ofNat n * Q.ofNat (1 + 2 * Tab.S * Tab.N))) hI_abs
      refine Q.eq_trans h1 ?_
      unfold Q.divPos; simp only [Q.mul_def, Q.eq, Q.mul]; grind
    exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq heq) (Q.abs_mul _ _)) (Q.le_of_le_of_eq hprod hR)
  -- Combine all 4 terms!
  have hsplit : (sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m ≈
      ((Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) +
       (-Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega))) +
      (Q.divPos (D.im - qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos +
       (Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.ofNat (n * n) * I_m)) := by
    have h1 := Q.sub_eq_sub (Q.eq_trans (hsp_eq T).1 hS_expr) (Q.eq_refl (Q.ofNat (n * n) * I_m))
    have hdiv_sub : Q.divPos (D.im - qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos ≈
        Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos := by
      unfold Q.divPos; simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    have h2 : Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega) - Q.ofNat (n * n) * I_m ≈
        ((Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) +
         (-Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega))) +
        ((Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos) +
         (Q.divPos (qOfScaled wN_im SC SC_pos) (Q.ofNat (4 * m) * t_half) h4mt_pos - Q.ofNat (n * n) * I_m)) := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add (Q.eq_refl _) (Q.add_eq_add hdiv_sub.symm (Q.eq_refl _))))
  have h14 : Q.abs ((Q.divPos D.im (Q.ofInt 2 * u) h2u_pos - Q.divPos D.im (Q.ofNat (4 * m) * t_half) h4mt_pos) +
      (-Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega))) ≤q Q.ofNat n * Q.ofNat 2 := by
    have hneg_re : Q.abs (-Q.divPos D.re (Q.ofInt 2) (by simp only [Q.ofInt]; omega)) ≤q Q.one :=
      Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.abs, Q.neg, Q.eq, Int.natAbs_neg]) hD_re
    have ha := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hterm1 hneg_re)
    exact Q.le_trans ha (by simp only [Q.add_def, Q.mul_def, Q.one, Q.ofInt, Q.ofNat, Q.add, Q.mul, Q.le]; grind)
  have htot := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add h14 (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hterm2 hterm3)))
  have hR : Q.ofNat n * Q.ofNat 2 +
      ((Q.ofNat (n * n) * δ_int_m + Q.ofNat n * (δ_int_m + Q.ofNat (Tab.S * Tab.N + 2))) +
       Q.ofNat n * (Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * Tab.S * Tab.N)) den_m hden_pos)) ≈
      Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m := by
    simp only [C_int_m, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hsplit) (Q.le_of_le_of_eq htot hR)

/-- **Exact Adaptive-Stride Discrete C² Bin-Envelope Theorem (`∀ k ≤ T`):**
    For any dyadic stride `step = 2^lvl` (`lvl ≤ Tab.kN - 1`), any `kc, ks, hyp : List Int` (scale `SF`),
    every `k ≤ T` lies below the max of its two adjacent table rows plus the exact `B`-free error `qErr_exact`! -/
theorem bin_c2_envelope (Tab : TrigTable) (hok : checkTrigTable Tab = true)
    (T B lvl : Nat) (hB : 0 < B) (hB_lo : Tab.S * Tab.N * B ≤ T) (hB_hi : T < Tab.S * Tab.N * (B + 1))
    (hlvl : lvl ≤ Tab.kN - 1)
    (kc ks hyp : List Int)
    (hhyp : ∀ i, i < Tab.K → 0 ≤ hyp.getD i 0 ∧
      (kc.getD i 0) * (kc.getD i 0) + (ks.getD i 0) * (ks.getD i 0) ≤ (hyp.getD i 0) * (hyp.getD i 0)) :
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
    let rowHi : Nat → Q := fun j => Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).re +
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).im) Tab.K
    let rowLo : Nat → Q := fun j => Q.sumRange (fun i =>
      qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).re -
      qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).im) Tab.K
    ∀ k, k ≤ T →
      let r := binOf H_leaf N_leaf k
      if Nhalf_leaf ≤ r then
        let j := r - Nhalf_leaf
        F_exact k ≤q rowHi j + qErr_exact ∨ F_exact k ≤q rowHi (j + 1) + qErr_exact
      else
        let j := Nhalf_leaf - 1 - r
        F_exact k ≤q rowLo j + qErr_exact ∨ F_exact k ≤q rowLo (j + 1) + qErr_exact := by
  intro hq tw_sub t_half zh step N_leaf Nhalf_leaf H_leaf δ_grid qErr_exact F_exact rowHi rowLo k hkT r
  have htab := checkTrigTable_sound Tab hok
  obtain ⟨_, hkN1, _, htwle, _, _, _⟩ := htab
  have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have hstep_pos : 0 < step := two_pow_pos lvl
  have hS_pos : 0 < Tab.S := two_pow_pos Tab.kS
  have hH_pos : 0 < H_leaf := Nat.mul_pos hstep_pos (Nat.mul_pos hS_pos hB)
  have hstep_dvd_Nh : step * Nhalf_leaf = Tab.Nhalf := by
    dsimp [step, Nhalf_leaf]; unfold TrigTable.Nhalf
    have hpow : 2 ^ (Tab.kN - 1) = 2 ^ lvl * 2 ^ (Tab.kN - 1 - lvl) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lvl)]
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
  have hstep_dvd_N : step * N_leaf = Tab.N := by
    have h2N : 2 * Tab.Nhalf = Tab.N := by
      unfold TrigTable.Nhalf TrigTable.N
      have e : Tab.kN = (Tab.kN - 1) + 1 := by omega
      conv => rhs; rw [e]
      rw [Nat.pow_succ, Nat.mul_comm]
    grind
  have hNh_pos : 0 < Nhalf_leaf := by
    have hpos : 0 < Tab.Nhalf := two_pow_pos (Tab.kN - 1)
    by_cases h : 0 < Nhalf_leaf
    · exact h
    · have : Nhalf_leaf = 0 := by omega
      rw [this, Nat.mul_zero] at hstep_dvd_Nh; omega
  have hN_pos : 0 < N_leaf := by omega
  have hNH_eq : N_leaf * H_leaf = Tab.S * Tab.N * B := by
    dsimp [H_leaf]; have : N_leaf * (step * (Tab.S * B)) = Tab.S * (step * N_leaf) * B := by grind
    rw [this, hstep_dvd_N]
  -- Nonnegativity of each component of qErr_exact
  have htw3_nn : Q.zero ≤q tw_sub * (tw_sub * tw_sub) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right
      (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)) htw_nn)
  have hδ_nn : ∀ m, Q.zero ≤q δ_grid m := fun m => by
    dsimp [δ_grid]
    have h1 : Q.zero ≤q qOfScaled (Tab.errRow m Tab.Nhalf : Int) SC SC_pos := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    have h2 : Q.zero ≤q Q.ofNat (2 * m * Tab.N * Tab.S) * (tw_sub * (tw_sub * tw_sub)) :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw3_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    have h3 : Q.zero ≤q Q.ofNat (2 * m * Tab.S * Tab.N) * t_half :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    exact Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add h1 h2)) h3)
  have hhypQ : ∀ i, i < Tab.K →
      Q.zero ≤q qOfScaled (hyp.getD i 0) SF SF_pos ∧
      qOfScaled (kc.getD i 0) SF SF_pos * qOfScaled (kc.getD i 0) SF SF_pos +
      qOfScaled (ks.getD i 0) SF SF_pos * qOfScaled (ks.getD i 0) SF SF_pos ≤q
      qOfScaled (hyp.getD i 0) SF SF_pos * qOfScaled (hyp.getD i 0) SF SF_pos := fun i hi => by
    have ⟨hnn, hcs⟩ := hhyp i hi
    refine ⟨by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega, ?_⟩
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.le]; push_cast
    have hsf2 : (0 : Int) ≤ (SF : Int) * (SF : Int) := Int.mul_nonneg (by omega) (by omega)
    have hsf4 : (0 : Int) ≤ ((SF : Int) * (SF : Int)) * ((SF : Int) * (SF : Int)) := Int.mul_nonneg hsf2 hsf2
    have hm := Int.mul_le_mul_of_nonneg_right hcs hsf4
    grind
  -- Grid point approximation: |F_exact ((Nhalf_leaf + j) * H_leaf) - rowHi j| ≤ ∑ δ_grid(i+1) * hm
  have hgrid := zetaPhase_grid_diff Tab hok T B hB hB_lo hB_hi
  let eGrid : Q := Q.sumRange (fun i => δ_grid (i + 1) * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
  let eC2 : Q := Q.sumRange (fun i =>
    Q.ofNat (2 * (step * Tab.S * (i + 1)) * (step * Tab.S * (i + 1))) * (tw_sub * tw_sub) *
    qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
  let eTail : Q := Q.sumRange (fun i =>
    Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
  have heq_qErr : eC2 + eGrid + eTail ≈ qErr_exact := by
    refine Q.eq_trans (Q.eq_trans (Q.add_eq_add (Q.sumRange_add _ _ Tab.K).symm (Q.eq_refl _)) (Q.sumRange_add _ _ Tab.K).symm)
      (Q.sumRange_eq _ _ Tab.K fun i _ => ?_)
    simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
  have heC2_nn : Q.zero ≤q eC2 := by
    have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
    refine Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
    have hnn := (hhypQ i hi).1
    have htw2 : Q.zero ≤q tw_sub * tw_sub := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn htw_nn)
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hnn
      (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw2 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
  have heTail_nn : Q.zero ≤q eTail := by
    have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
    refine Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
    have hnn := (hhypQ i hi).1
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hnn
      (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
  have hHi_pt : ∀ j, j ≤ Nhalf_leaf → F_exact ((Nhalf_leaf + j) * H_leaf) ≤q rowHi j + eGrid := by
    intro j hj
    have hj_s : j * step ≤ Tab.Nhalf := by
      have : j * step ≤ Nhalf_leaf * step := Nat.mul_le_mul_right step hj
      grind
    have hidx : (Nhalf_leaf + j) * H_leaf = (Tab.Nhalf + j * step) * (Tab.S * B) := by
      dsimp [H_leaf]; have : (Nhalf_leaf + j) * (step * (Tab.S * B)) = (step * Nhalf_leaf + j * step) * (Tab.S * B) := by grind
      rw [this, hstep_dvd_Nh]
    rw [hidx]
    have hdiff : F_exact ((Tab.Nhalf + j * step) * (Tab.S * B)) - rowHi j ≤q eGrid := by
      refine Q.le_of_eq_of_le (Q.sumRange_sub _ _ Tab.K).symm (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
      have hg := (hgrid (i + 1) (by omega) (by omega) (j * step) hj_s).1
      have hterm : (qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf + j * step) * (Tab.S * B))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf + j * step) * (Tab.S * B))).im) -
          (qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).im) ≈
          qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf + j * step) * (Tab.S * B)) -
            qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf + j * step) * (Tab.S * B)) -
            qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).im := by
        simp only [QC.sub_def, QC.sub, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; grind
      have hdot := dot_abs_le_hyp _ _ _ (δ_grid (i + 1)) _ (hhypQ i hi).1 (hδ_nn (i + 1)) (hhypQ i hi).2 hg
      exact Q.le_of_eq_of_le hterm (Q.le_trans (Q.le_abs_self _) (Q.le_of_le_of_eq hdot (Q.mul_comm _ _)))
    have hadd := Q.add_le_add (Q.le_refl (rowHi j)) hdiff
    have hL : rowHi j + (F_exact ((Tab.Nhalf + j * step) * (Tab.S * B)) - rowHi j) ≈ F_exact ((Tab.Nhalf + j * step) * (Tab.S * B)) := by
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    exact Q.le_of_eq_of_le hL.symm hadd
  have hLo_pt : ∀ j, j ≤ Nhalf_leaf → F_exact ((Nhalf_leaf - j) * H_leaf) ≤q rowLo j + eGrid := by
    intro j hj
    have hj_s : j * step ≤ Tab.Nhalf := by
      have : j * step ≤ Nhalf_leaf * step := Nat.mul_le_mul_right step hj
      grind
    have hidx : (Nhalf_leaf - j) * H_leaf = (Tab.Nhalf - j * step) * (Tab.S * B) := by
      dsimp [H_leaf]
      have hsub : (Nhalf_leaf - j) * step = Tab.Nhalf - j * step := by
        rw [Nat.sub_mul]; have : Nhalf_leaf * step = Tab.Nhalf := by grind
        rw [this]
      rw [← Nat.mul_assoc, hsub]
    rw [hidx]
    have hdiff : F_exact ((Tab.Nhalf - j * step) * (Tab.S * B)) - rowLo j ≤q eGrid := by
      refine Q.le_of_eq_of_le (Q.sumRange_sub _ _ Tab.K).symm (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
      have hg := (hgrid (i + 1) (by omega) (by omega) (j * step) hj_s).2
      have hterm : (qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf - j * step) * (Tab.S * B))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf - j * step) * (Tab.S * B))).im) -
          (qOfScaled (kc.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).re -
          qOfScaled (ks.getD i 0) SF SF_pos * (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0))).im) ≈
          qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf - j * step) * (Tab.S * B)) -
            conj (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0)))).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) ((Tab.Nhalf - j * step) * (Tab.S * B)) -
            conj (qcOfInt ((Tab.rows.getD (j * step) []).getD i (0, 0)))).im := by
        simp only [QC.sub_def, QC.sub, QC.conj, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; grind
      have hdot := dot_abs_le_hyp _ _ _ (δ_grid (i + 1)) _ (hhypQ i hi).1 (hδ_nn (i + 1)) (hhypQ i hi).2 hg
      exact Q.le_of_eq_of_le hterm (Q.le_trans (Q.le_abs_self _) (Q.le_of_le_of_eq hdot (Q.mul_comm _ _)))
    have hadd := Q.add_le_add (Q.le_refl (rowLo j)) hdiff
    have hL : rowLo j + (F_exact ((Tab.Nhalf - j * step) * (Tab.S * B)) - rowLo j) ≈ F_exact ((Tab.Nhalf - j * step) * (Tab.S * B)) := by
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    exact Q.le_of_eq_of_le hL.symm hadd
  -- C^2 interpolation on any bin [r * H_leaf, (r + 1) * H_leaf]
  have hbin_c2 : ∀ a, a ≤ k → k ≤ a + H_leaf → F_exact k ≤q F_exact a + eC2 ∨ F_exact k ≤q F_exact (a + H_leaf) + eC2 := by
    intro a hak hkH
    let M2 : Q := Q.sumRange (fun i =>
      Q.ofNat (16 * (i + 1) * (i + 1)) * (t_half * t_half) * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
    have hM2_nn : Q.zero ≤q M2 := by
      have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) Tab.K := (Q.eq_trans (Q.sumRange_const Q.zero Tab.K) (Q.mul_zero _)).symm
      refine Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
      have ht2 : Q.zero ≤q t_half * t_half := Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn ht_nn)
      exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (hhypQ i hi).1
        (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht2 (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
    have hc2 : ∀ j, j + 2 ≤ H_leaf →
        Q.abs ((F_exact (a + j + 2) - F_exact (a + j + 1)) - (F_exact (a + j + 1) - F_exact (a + j))) ≤q M2 := by
      intro j _
      have hsum_d2 : (F_exact (a + j + 2) - F_exact (a + j + 1)) - (F_exact (a + j + 1) - F_exact (a + j)) ≈
          Q.sumRange (fun i =>
            let f : Nat → Q := fun t => qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) t).re +
              qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) t).im
            (f (a + j + 2) - f (a + j + 1)) - (f (a + j + 1) - f (a + j))) Tab.K :=
        Q.eq_trans (Q.sub_eq_sub (Q.sumRange_sub _ _ Tab.K).symm (Q.sumRange_sub _ _ Tab.K).symm) (Q.sumRange_sub _ _ Tab.K).symm
      exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hsum_d2)
        (Q.le_trans (Q.sumRange_abs_le _ Tab.K)
          (Q.sumRange_add_le _ _ Tab.K fun i hi =>
            zetaPhase_c2_bound t_half ht_nn T (i + 1) (a + j) _ _ _ (hhypQ i hi).1 (hhypQ i hi).2))
    have hB2_eq : Q.divPos (Q.ofNat (H_leaf * H_leaf)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega) * M2 ≈ eC2 := by
      have hdist := Q.sumRange_mul_left (Q.divPos (Q.ofNat (H_leaf * H_leaf)) (Q.ofInt 8) (by simp only [Q.ofInt]; omega))
        (fun i => Q.ofNat (16 * (i + 1) * (i + 1)) * (t_half * t_half) * qOfScaled (hyp.getD i 0) SF SF_pos) Tab.K
      refine Q.eq_trans hdist.symm (Q.sumRange_eq _ _ Tab.K fun i _ => ?_)
      simp only [H_leaf, t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hBn]; grind
    rcases discrete_c2_interp F_exact a H_leaf M2 hM2_nn hH_pos hc2 k hak hkH with hL | hR
    · left; exact Q.le_of_le_of_eq hL (Q.add_eq_add (Q.eq_refl _) hB2_eq)
    · right; exact Q.le_of_le_of_eq hR (Q.add_eq_add (Q.eq_refl _) hB2_eq)
  -- Case split on whether k < N_leaf * H_leaf or k ≥ N_leaf * H_leaf (tail!)
  by_cases hbulk : k < N_leaf * H_leaf
  · have hr_eq : r = k / H_leaf := by
      dsimp [r, binOf]
      have hdiv_lt : k / H_leaf < N_leaf := (Nat.div_lt_iff_lt_mul hH_pos).mpr hbulk
      omega
    have hak : r * H_leaf ≤ k := by
      rw [hr_eq]; have hdm := Nat.div_add_mod k H_leaf; rw [Nat.mul_comm] at hdm; omega
    have hkH : k ≤ r * H_leaf + H_leaf := by
      rw [hr_eq]; have hdm := Nat.div_add_mod k H_leaf; have hml := Nat.mod_lt k hH_pos; rw [Nat.mul_comm] at hdm; omega
    have hr_lt : r < N_leaf := binOf_lt H_leaf N_leaf k hN_pos
    rcases hbin_c2 (r * H_leaf) hak hkH with hL | hR
    · split
      · rename_i hge
        have hr_j : r = Nhalf_leaf + (r - Nhalf_leaf) := by omega
        have hj_le : r - Nhalf_leaf ≤ Nhalf_leaf := by omega
        left
        have h1 := Q.le_trans hL (Q.add_le_add (by rw [hr_j]; exact hHi_pt (r - Nhalf_leaf) hj_le) (Q.le_refl eC2))
        have h2 : (rowHi (r - Nhalf_leaf) + eGrid) + eC2 ≤q rowHi (r - Nhalf_leaf) + (eC2 + eGrid + eTail) := by
          have := Q.add_le_add (Q.le_refl (rowHi (r - Nhalf_leaf) + eGrid + eC2)) heTail_nn
          have hA : (rowHi (r - Nhalf_leaf) + eGrid + eC2) + Q.zero ≈ (rowHi (r - Nhalf_leaf) + eGrid) + eC2 := Q.add_zero _
          have hB' : (rowHi (r - Nhalf_leaf) + eGrid + eC2) + eTail ≈ rowHi (r - Nhalf_leaf) + (eC2 + eGrid + eTail) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.le_of_eq_of_le hA.symm (Q.le_of_le_of_eq this hB')
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (Q.add_eq_add (Q.eq_refl _) heq_qErr)
      · rename_i hlt
        have hr_j : r = Nhalf_leaf - (Nhalf_leaf - 1 - r + 1) := by omega
        have hj1_le : Nhalf_leaf - 1 - r + 1 ≤ Nhalf_leaf := by omega
        right
        have h1 := Q.le_trans hL (Q.add_le_add (by rw [hr_j]; exact hLo_pt (Nhalf_leaf - 1 - r + 1) hj1_le) (Q.le_refl eC2))
        have h2 : (rowLo (Nhalf_leaf - 1 - r + 1) + eGrid) + eC2 ≤q rowLo (Nhalf_leaf - 1 - r + 1) + (eC2 + eGrid + eTail) := by
          have := Q.add_le_add (Q.le_refl (rowLo (Nhalf_leaf - 1 - r + 1) + eGrid + eC2)) heTail_nn
          have hA : (rowLo (Nhalf_leaf - 1 - r + 1) + eGrid + eC2) + Q.zero ≈ (rowLo (Nhalf_leaf - 1 - r + 1) + eGrid) + eC2 := Q.add_zero _
          have hB' : (rowLo (Nhalf_leaf - 1 - r + 1) + eGrid + eC2) + eTail ≈ rowLo (Nhalf_leaf - 1 - r + 1) + (eC2 + eGrid + eTail) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.le_of_eq_of_le hA.symm (Q.le_of_le_of_eq this hB')
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (Q.add_eq_add (Q.eq_refl _) heq_qErr)
    · have hr1_eq : r * H_leaf + H_leaf = (r + 1) * H_leaf := by rw [Nat.add_mul, Nat.one_mul]
      rw [hr1_eq] at hR
      split
      · rename_i hge
        have hr1_j : r + 1 = Nhalf_leaf + (r - Nhalf_leaf + 1) := by omega
        have hj1_le : r - Nhalf_leaf + 1 ≤ Nhalf_leaf := by omega
        right
        have h1 := Q.le_trans hR (Q.add_le_add (by rw [hr1_j]; exact hHi_pt (r - Nhalf_leaf + 1) hj1_le) (Q.le_refl eC2))
        have h2 : (rowHi (r - Nhalf_leaf + 1) + eGrid) + eC2 ≤q rowHi (r - Nhalf_leaf + 1) + (eC2 + eGrid + eTail) := by
          have := Q.add_le_add (Q.le_refl (rowHi (r - Nhalf_leaf + 1) + eGrid + eC2)) heTail_nn
          have hA : (rowHi (r - Nhalf_leaf + 1) + eGrid + eC2) + Q.zero ≈ (rowHi (r - Nhalf_leaf + 1) + eGrid) + eC2 := Q.add_zero _
          have hB' : (rowHi (r - Nhalf_leaf + 1) + eGrid + eC2) + eTail ≈ rowHi (r - Nhalf_leaf + 1) + (eC2 + eGrid + eTail) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.le_of_eq_of_le hA.symm (Q.le_of_le_of_eq this hB')
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (Q.add_eq_add (Q.eq_refl _) heq_qErr)
      · rename_i hlt
        have hr1_j : r + 1 = Nhalf_leaf - (Nhalf_leaf - 1 - r) := by omega
        have hj_le : Nhalf_leaf - 1 - r ≤ Nhalf_leaf := by omega
        left
        have h1 := Q.le_trans hR (Q.add_le_add (by rw [hr1_j]; exact hLo_pt (Nhalf_leaf - 1 - r) hj_le) (Q.le_refl eC2))
        have h2 : (rowLo (Nhalf_leaf - 1 - r) + eGrid) + eC2 ≤q rowLo (Nhalf_leaf - 1 - r) + (eC2 + eGrid + eTail) := by
          have := Q.add_le_add (Q.le_refl (rowLo (Nhalf_leaf - 1 - r) + eGrid + eC2)) heTail_nn
          have hA : (rowLo (Nhalf_leaf - 1 - r) + eGrid + eC2) + Q.zero ≈ (rowLo (Nhalf_leaf - 1 - r) + eGrid) + eC2 := Q.add_zero _
          have hB' : (rowLo (Nhalf_leaf - 1 - r) + eGrid + eC2) + eTail ≈ rowLo (Nhalf_leaf - 1 - r) + (eC2 + eGrid + eTail) := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.le_of_eq_of_le hA.symm (Q.le_of_le_of_eq this hB')
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) (Q.add_eq_add (Q.eq_refl _) heq_qErr)
  · -- Tail: N_leaf * H_leaf ≤ k ≤ T ⇒ r = N_leaf - 1 ≥ Nhalf_leaf, j + 1 = Nhalf_leaf!
    have hr_last : r = N_leaf - 1 := by
      dsimp [r, binOf]
      have hdiv_ge : N_leaf ≤ k / H_leaf := by
        have h1 : N_leaf * H_leaf ≤ k := by omega
        have := Nat.div_le_div_right (c := H_leaf) h1
        rwa [Nat.mul_div_cancel _ hH_pos] at this
      omega
    have hge : Nhalf_leaf ≤ r := by omega
    simp only [hge, ↓reduceIte]
    have hj1 : r - Nhalf_leaf + 1 = Nhalf_leaf := by omega
    rw [hj1]
    right
    let d : Nat := k - N_leaf * H_leaf
    have hd_lt : d < Tab.S * Tab.N := by
      have : Tab.S * Tab.N * (B + 1) = Tab.S * Tab.N * B + Tab.S * Tab.N := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hk_eq : k = N_leaf * H_leaf + d := by omega
    have htail_diff : F_exact k - F_exact (N_leaf * H_leaf) ≤q eTail := by
      rw [hk_eq]
      refine Q.le_of_eq_of_le (Q.sumRange_sub _ _ Tab.K).symm (Q.sumRange_add_le _ _ Tab.K fun i hi => ?_)
      have hsh : normSq (zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf)) ≤q
          (Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half) * (Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half) := by
        have h1 : zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) ≈c
            zetaPhase zh T (i + 1) (N_leaf * H_leaf) * pow zh (2 * (i + 1) * d) := by
          unfold zetaPhase
          have he : ((i + 1 : Nat) : Int) * (2 * ((N_leaf * H_leaf + d : Nat) : Int) - (T : Int)) =
              ((i + 1 : Nat) : Int) * (2 * ((N_leaf * H_leaf : Nat) : Int) - (T : Int)) + ((2 * (i + 1) * d : Nat) : Int) := by
            push_cast; grind
          rw [he]; exact zpow_add zh (normSq_psi t_half) _ _
        have h2 : zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf) ≈c
            zetaPhase zh T (i + 1) (N_leaf * H_leaf) * (pow zh (2 * (i + 1) * d) - QC.one) := by
          have ha : zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf) ≈c
              zetaPhase zh T (i + 1) (N_leaf * H_leaf) * pow zh (2 * (i + 1) * d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf) :=
            ⟨Q.sub_eq_sub h1.1 (Q.eq_refl _), Q.sub_eq_sub h1.2 (Q.eq_refl _)⟩
          have hb : zetaPhase zh T (i + 1) (N_leaf * H_leaf) * pow zh (2 * (i + 1) * d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf) ≈c
              zetaPhase zh T (i + 1) (N_leaf * H_leaf) * (pow zh (2 * (i + 1) * d) - QC.one) := by
            constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.one, QC.sub, QC.mul,
              Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.one, Q.zero, Q.ofInt, Q.eq]; grind)
          exact eq_trans ha hb
        have hns := Q.eq_trans (normSq_eq h2) (Q.eq_trans (normSq_mul _ _)
          (Q.eq_trans (Q.mul_eq_mul (normSq_zetaPhase zh (normSq_psi t_half) T (i + 1) _) (Q.eq_refl _)) (Q.one_mul _)))
        have hp := Q.le_of_eq_of_le hns (pow_psi_sub_one_normSq t_half (2 * (i + 1) * d))
        have hmon : Q.ofNat (2 * (2 * (i + 1) * d)) * t_half ≤q Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half := by
          apply Q.mul_le_mul_of_nonneg_right ht_nn
          apply qOfNat_le_of_le
          have : (i + 1) * d ≤ (i + 1) * (Tab.S * Tab.N) := Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt)
          grind
        exact normSq_le_mono (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))) hmon hp
      have hterm : (qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf + d)).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf + d)).im) -
          (qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf)).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf)).im) ≈
          qOfScaled (kc.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf)).re +
          qOfScaled (ks.getD i 0) SF SF_pos * (zetaPhase zh T (i + 1) (N_leaf * H_leaf + d) - zetaPhase zh T (i + 1) (N_leaf * H_leaf)).im := by
        simp only [QC.sub_def, QC.sub, Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; grind
      have hdot := dot_abs_le_hyp _ _ _ (Q.ofNat (4 * (i + 1) * Tab.S * Tab.N) * t_half) _ (hhypQ i hi).1
        (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)))
        (hhypQ i hi).2 hsh
      exact Q.le_of_eq_of_le hterm (Q.le_trans (Q.le_abs_self _) (Q.le_of_le_of_eq hdot (Q.mul_comm _ _)))
    have hNH_pt : F_exact (N_leaf * H_leaf) ≤q rowHi Nhalf_leaf + eGrid := by
      have : N_leaf * H_leaf = (Nhalf_leaf + Nhalf_leaf) * H_leaf := by grind
      rw [this]; exact hHi_pt Nhalf_leaf (Nat.le_refl _)
    have hFk : F_exact k ≤q (rowHi Nhalf_leaf + eGrid) + eTail := by
      have h1 := Q.add_le_add hNH_pt htail_diff
      have hL : F_exact (N_leaf * H_leaf) + (F_exact k - F_exact (N_leaf * H_leaf)) ≈ F_exact k := by
        simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hL.symm h1
    have h2 : (rowHi Nhalf_leaf + eGrid) + eTail ≤q rowHi Nhalf_leaf + (eC2 + eGrid + eTail) := by
      have := Q.add_le_add (Q.le_refl (rowHi Nhalf_leaf + eGrid + eTail)) heC2_nn
      have hA : (rowHi Nhalf_leaf + eGrid + eTail) + Q.zero ≈ (rowHi Nhalf_leaf + eGrid) + eTail := Q.add_zero _
      have hB' : (rowHi Nhalf_leaf + eGrid + eTail) + eC2 ≈ rowHi Nhalf_leaf + (eC2 + eGrid + eTail) := by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      exact Q.le_of_eq_of_le hA.symm (Q.le_of_le_of_eq this hB')
    exact Q.le_of_le_of_eq (Q.le_trans hFk h2) (Q.add_eq_add (Q.eq_refl _) heq_qErr)

end CertEngine
end E34FK





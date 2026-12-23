/-
  RationalFourier.lean
  --------------------
  100% Init-only Core Lean 4 (ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `π`,
  ZERO `sin`/`cos`, ZERO `sqrt`, ZERO `sorry`, ZERO `native_decide`) discrete Fourier
  engine on finite cyclic groups `ℤ/Nℤ` via Pythagorean unit-circle rationals
  `ζ(t) = ((1 - t²)/(1 + t²), 2t/(1 + t²)) ∈ ℚ[i]`.

  What this module proves from first principles:
  1. Ordered field `RatQ` (quotient of integer fractions) and Gaussian-rational ring
     `QC := RatQ × RatQ` with `NormLe z B` (`0 ≤ B ∧ normSq z ≤ B²`), exact triangle
     inequality (via Lagrange's identity, zero `sqrt`), and finite-sum triangle inequality.
  2. Pythagorean unit circle `zeta (t : RatQ) : QC`:
     - exact norm 1 (`normSq (zeta t) = 1`),
     - exact tangent difference law `zeta t2 * conj (zeta t1) = zeta ((t2 - t1)/(1 + t1*t2))`,
     - exact Lipschitz bound `NormLe (zeta t2^k - zeta t1^k) (2 * k * (t2 - t1))`.
  3. Approximate `M`-th root of unity (`exists_approx_root_of_unity`):
     For every `M ≥ 8` and `L ≥ 100 * M * M`, discrete quadrant-winding IVT produces
     `ζ : QC` with `normSq ζ = 1`, `NormLe (ζ^M - 1) (4 * M / L)`, and exact chord
     lower bound `normSq (ζ^a - 1) ≥ (1/16) * (min a (M - a) / M)²` for all `1 ≤ a < M`.
  4. Subgroup / divisor specialization: for any `N | M` (`N ≥ 1`), setting `ζ_N = ζ^(M/N)`
     gives exact power-compatibility across multiple divisors (e.g. `m = q^k` and
     `φ = (q-1)q^(k-1)` inside `M = (q-1)q^k` share the EXACT same `ζ_{q^ℓ}`!) and
     exact geometric-sum cancellation `NormLe (∑_{z=0}^{N-1} ζ_N^(a*z)) (16 * |a| * M² / L)`
     whenever `N ∤ a`.
  5. Discrete Fejér kernel `fejerK ζ_N H u` on `ℤ/Nℤ`:
     - exact nonnegativity (`0 ≤ fejerK`),
     - exact Fourier expansion `fejerK ζ_N H u = ∑_{h = -(H-1)}^{H-1} (1 - |h|/H) * (ζ_N^(h*u)).re`,
     - exact tail bound `fejerK ζ_N H u ≤ 64 * N² / (H * min(u%N, N - u%N)²)` (`u%N ≠ 0`),
     - exact 1D interval Fejér majorant and product 2D / 6D box majorants on finite tori.
-/

set_option autoImplicit false

namespace E34RatFourier

/-! ============================================================================
    SECTION 1: Ordered Field `RatQ` (Pure Init-Only Quotient of `Int × Nat+`)
    ============================================================================ -/

structure QRaw where
  num : Int
  den : Nat
  hden : 0 < den

private def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

private theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

private theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at hab hbc ⊢
  have hbd : (b.den : Int) ≠ 0 := by have := b.hden; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hbd h1

private instance qRawSetoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

private theorem qsound {a b : QRaw} (h : QRaw.equiv a b) :
    Quotient.mk qRawSetoid a = Quotient.mk qRawSetoid b := Quotient.sound h

private theorem qexact {a b : QRaw} (h : Quotient.mk qRawSetoid a = Quotient.mk qRawSetoid b) :
    QRaw.equiv a b := Quotient.exact h

def RatQ : Type := Quotient qRawSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk qRawSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

private def rawAdd (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def rawNeg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.hden⟩

private def rawMul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def rawInv (a : QRaw) : QRaw :=
  if hpos : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if hneg : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, by omega⟩

private theorem rawAdd_wd (a1 a2 b1 b2 : QRaw) (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold QRaw.equiv at ha hb ⊢; unfold rawAdd
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
              Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc,
              Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [t1, t2]

private theorem rawNeg_wd (a1 a2 : QRaw) (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (rawNeg a1) (rawNeg a2) := by
  unfold QRaw.equiv at ha ⊢; unfold rawNeg
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawMul_wd (a1 a2 b1 b2 : QRaw) (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (rawMul a1 b1) (rawMul a2 b2) := by
  unfold QRaw.equiv at ha hb ⊢; unfold rawMul
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]

private theorem rawInv_wd (a1 a2 : QRaw) (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (rawInv a1) (rawInv a2) := by
  unfold QRaw.equiv at ha
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.hden; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.hden; omega
  unfold rawInv QRaw.equiv
  by_cases h1p : 0 < a1.num
  · have h2p : 0 < a2.num := by
      have hm : 0 < a1.num * (a2.den : Int) := Int.mul_pos h1p hd2
      rw [ha] at hm
      by_cases hle : a2.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (a1.den : Int)); omega
      · omega
    simp only [h1p, h2p, ↓reduceDIte]
    have c1 : (a1.num.toNat : Int) = a1.num := by omega
    have c2 : (a2.num.toNat : Int) = a2.num := by omega
    rw [c1, c2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
  · by_cases h1n : a1.num < 0
    · have h2p : ¬(0 < a2.num) := by
        intro hp
        have hm1 : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        have hm2 : 0 < a2.num * (a1.den : Int) := Int.mul_pos hp hd1
        omega
      have h2n : a2.num < 0 := by
        have hm1 : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hm1
        by_cases hge : 0 ≤ a2.num
        · have := Int.mul_nonneg hge (by omega : (0 : Int) ≤ (a1.den : Int)); omega
        · omega
      simp only [h1p, h1n, h2p, h2n, ↓reduceDIte]
      have c1 : ((-a1.num).toNat : Int) = -a1.num := by omega
      have c2 : ((-a2.num).toNat : Int) = -a2.num := by omega
      rw [c1, c2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a1.den : Int),
          Int.mul_comm (a2.den : Int), ha]
    · have h1z : a1.num = 0 := by omega
      rw [h1z, Int.zero_mul] at ha
      have h2z : a2.num = 0 := by
        have hne : (a1.den : Int) ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_right hne (by rw [Int.zero_mul]; exact ha.symm)
      have h2p : ¬(0 < a2.num) := by omega
      have h2n : ¬(a2.num < 0) := by omega
      simp only [h1p, h1n, h2p, h2n, ↓reduceDIte]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qRawSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => qsound (rawAdd_wd _ _ _ _ ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qRawSetoid (rawNeg a))
    (fun _ _ ha => qsound (rawNeg_wd _ _ ha))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qRawSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => qsound (rawMul_wd _ _ _ _ ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qRawSetoid (rawInv a))
    (fun _ _ ha => qsound (rawInv_wd _ _ ha))

def div (x y : RatQ) : RatQ := mul x (inv y)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩

private def rawLe (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem rawLe_wd (a1 a2 b1 b2 : QRaw) (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    rawLe a1 b1 = rawLe a2 b2 := by
  unfold QRaw.equiv at ha hb; unfold rawLe
  apply propext
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.hden; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.hden; omega
  have he1 : (0 : Int) < (b1.den : Int) := by have := b1.hden; omega
  have he2 : (0 : Int) < (b2.den : Int) := by have := b2.hden; omega
  have h12 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos hd2 he2
  have h21 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos hd1 he1
  have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
              Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc,
              Int.mul_comm (b1.den : Int) (a1.den : Int)]
  constructor
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (a2.den : Int) * (b2.den : Int))
    rw [hL, hR] at hm
    by_cases hc : a2.num * (b2.den : Int) ≤ b2.num * (a2.den : Int)
    · exact hc
    · have hgt : b2.num * (a2.den : Int) < a2.num * (b2.den : Int) := by omega
      have := Int.mul_lt_mul_of_pos_right hgt h21
      omega
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (a1.den : Int) * (b1.den : Int))
    rw [← hL, ← hR] at hm
    by_cases hc : a1.num * (b1.den : Int) ≤ b1.num * (a1.den : Int)
    · exact hc
    · have hgt : b1.num * (a1.den : Int) < a1.num * (b1.den : Int) := by omega
      have := Int.mul_lt_mul_of_pos_right hgt h12
      omega

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => rawLe_wd _ _ _ _ ha hb)

def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem eq_iff_mk (a b : QRaw) :
    Quotient.mk qRawSetoid a = Quotient.mk qRawSetoid b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) :=
  ⟨qexact, qsound⟩

theorem add_comm (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => qsound <| by
    unfold QRaw.equiv rawAdd
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => qsound <| by
    unfold QRaw.equiv rawAdd
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]
    have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int), Int.mul_assoc (a.den : Int)]
    have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num,
          Int.mul_comm (b.den : Int) (a.den : Int), Int.mul_assoc (a.den : Int)]
    rw [e1, e2, e3, Int.add_assoc, Int.add_mul]

theorem add_zero (x : RatQ) : x + 0 = x :=
  Quotient.inductionOn x fun a => qsound <| by
    unfold QRaw.equiv rawAdd
    change (a.num * (1 : Int) + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
    simp

theorem zero_add (x : RatQ) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 :=
  Quotient.inductionOn x fun a => qsound <| by
    unfold QRaw.equiv rawAdd rawNeg
    change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * 1 = 0 * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul]; omega

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem neg_neg (x : RatQ) : -(-x) = x :=
  Quotient.inductionOn x fun a => qsound <| by
    unfold QRaw.equiv rawNeg; simp

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) :=
  Quotient.inductionOn₂ x y fun a b => qsound <| by
    unfold QRaw.equiv rawNeg rawAdd
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem mul_comm (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => qsound <| by
    unfold QRaw.equiv rawMul
    simp only [Int.natCast_mul]
    rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => qsound <| by
    unfold QRaw.equiv rawMul
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]

instance : Std.Associative (α := RatQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := RatQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := RatQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := RatQ) (· * ·) := ⟨mul_comm⟩

theorem add_right_comm (x y z : RatQ) : x + y + z = x + z + y := by ac_rfl
theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by ac_rfl
theorem mul_right_comm (x y z : RatQ) : x * y * z = x * z * y := by ac_rfl
theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by ac_rfl

theorem mul_one (x : RatQ) : x * 1 = x :=
  Quotient.inductionOn x fun a => qsound <| by
    unfold QRaw.equiv rawMul
    change (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
    simp

theorem one_mul (x : RatQ) : 1 * x = x := by rw [mul_comm, mul_one]

theorem mul_zero (x : RatQ) : x * 0 = 0 :=
  Quotient.inductionOn x fun a => qsound <| by
    unfold QRaw.equiv rawMul
    change (a.num * 0) * 1 = 0 * ((a.den * 1 : Nat) : Int)
    simp

theorem zero_mul (x : RatQ) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem mul_add (x y z : RatQ) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => qsound <| by
    unfold QRaw.equiv rawMul rawAdd
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
        a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
        a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    rw [t1, t2]

theorem add_mul (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => qsound <| by
    unfold QRaw.equiv rawMul rawNeg; rw [Int.mul_neg, Int.neg_mul]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel (x : RatQ) (hx : x ≠ 0) : x * x.inv = 1 := by
  induction x using Quotient.inductionOn with
  | h a =>
    have hnz : a.num ≠ 0 := by
      intro hz
      apply hx
      apply qsound
      unfold QRaw.equiv; change a.num * 1 = 0 * (a.den : Int); rw [hz]; simp
    apply qsound
    unfold QRaw.equiv rawMul rawInv
    by_cases hpos : 0 < a.num
    · simp only [hpos, ↓reduceDIte]
      change (a.num * (a.den : Int)) * 1 = 1 * ((a.den * a.num.toNat : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have hc : (a.num.toNat : Int) = a.num := by omega
      rw [hc, Int.mul_comm]
    · have hneg : a.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      change (a.num * (-(a.den : Int))) * 1 = 1 * ((a.den * (-a.num).toNat : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have hc : ((-a.num).toNat : Int) = -a.num := by omega
      rw [hc, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel (x : RatQ) (hx : x ≠ 0) : x.inv * x = 1 := by
  rw [mul_comm, mul_inv_cancel x hx]

theorem div_mul_cancel (x y : RatQ) (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * y.inv) * y = x
  rw [mul_assoc, inv_mul_cancel y hy, mul_one]

theorem mul_div_cancel (x y : RatQ) (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * y.inv = x
  rw [mul_assoc, mul_inv_cancel y hy, mul_one]

theorem div_self (x : RatQ) (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel x hx

theorem add_div (x y z : RatQ) : (x + y) / z = x / z + y / z := add_mul x y z.inv
theorem sub_div (x y z : RatQ) : (x - y) / z = x / z - y / z := sub_mul x y z.inv

theorem div_mul_div (a b c d : RatQ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h0
    have h1 : (b * d) * d.inv = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, mul_inv_cancel d hd, mul_one] at h1
    exact hb h1
  have h1 : ((a / b) * (c / d)) * (b * d) = a * c := by
    calc ((a / b) * (c / d)) * (b * d)
        = ((a / b) * b) * ((c / d) * d) := by ac_rfl
      _ = a * c := by rw [div_mul_cancel a b hb, div_mul_cancel c d hd]
  calc (a / b) * (c / d) = (((a / b) * (c / d)) * (b * d)) / (b * d) := (mul_div_cancel _ _ hbd).symm
    _ = (a * c) / (b * d) := by rw [h1]

theorem le_refl (x : RatQ) : x ≤ x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      induction z using Quotient.inductionOn with
      | h c =>
        change rawLe a b at hxy
        change rawLe b c at hyz
        change rawLe a c
        unfold rawLe at hxy hyz ⊢
        have ha : (0 : Int) < (a.den : Int) := by have := a.hden; omega
        have hb : (0 : Int) < (b.den : Int) := by have := b.hden; omega
        have hc : (0 : Int) < (c.den : Int) := by have := c.hden; omega
        have h1 := Int.mul_le_mul_of_nonneg_right hxy (by omega : (0 : Int) ≤ (c.den : Int))
        have h2 := Int.mul_le_mul_of_nonneg_right hyz (by omega : (0 : Int) ≤ (a.den : Int))
        have heq1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
        have h3 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) := by
          omega
        have heqL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
        have heqR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
        rw [heqL, heqR] at h3
        by_cases hle : a.num * (c.den : Int) ≤ c.num * (a.den : Int)
        · exact hle
        · have hgt : c.num * (a.den : Int) < a.num * (c.den : Int) := by omega
          have := Int.mul_lt_mul_of_pos_right hgt hb
          omega

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      change rawLe a b at hxy
      change rawLe b a at hyx
      apply qsound
      unfold rawLe at hxy hyx; unfold QRaw.equiv
      omega

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      change rawLe a b ∨ rawLe b a
      unfold rawLe; omega

theorem lt_of_not_le {x y : RatQ} (h : ¬(y ≤ x)) : x < y := by
  rcases le_total x y with hxy | hyx
  · exact ⟨hxy, fun heq => h (heq ▸ le_refl x)⟩
  · exact absurd hyx h

theorem not_le_of_lt {x y : RatQ} (h : x < y) : ¬(y ≤ x) :=
  fun hyx => h.2 (le_antisymm h.1 hyx)

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := h.1

theorem lt_of_le_of_lt {x y z : RatQ} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  ⟨le_trans hxy hyz.1, fun heq => hyz.2 (le_antisymm hyz.1 (heq ▸ hxy))⟩

theorem lt_of_lt_of_le {x y z : RatQ} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  ⟨le_trans hxy.1 hyz, fun heq => hxy.2 (le_antisymm hxy.1 (heq ▸ hyz))⟩

theorem lt_trans {x y z : RatQ} (hxy : x < y) (hyz : y < z) : x < z :=
  lt_of_lt_of_le hxy hyz.1

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      induction z using Quotient.inductionOn with
      | h c =>
        change rawLe a b at h
        change rawLe (rawAdd a c) (rawAdd b c)
        unfold rawLe at h ⊢; unfold rawAdd
        simp only [Int.natCast_mul]
        rw [Int.add_mul, Int.add_mul]
        have hc : (0 : Int) < (c.den : Int) := by have := c.hden; omega
        have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
        have h1 := Int.mul_le_mul_of_nonneg_right h hc2
        have e1 : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
        have e2 : b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
        have e3 : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
            c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
        rw [e1, e2, e3]; omega

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem sub_nonneg {x y : RatQ} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-y)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {x y : RatQ} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    refine ⟨sub_nonneg.mp h.1, fun heq => h.2 ?_⟩
    rw [heq, sub_self]
  · intro h
    refine ⟨sub_nonneg.mpr h.1, fun heq => h.2 ?_⟩
    have h1 : x = (x - y) + y := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero]
    rw [← heq, zero_add] at h1
    exact h1.symm

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right (add_le_add_right h (-x)) (-y)
  rw [add_neg_cancel, zero_add, add_comm y (-x), add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      change rawLe ⟨0, 1, by omega⟩ a at hx
      change rawLe ⟨0, 1, by omega⟩ b at hy
      change rawLe ⟨0, 1, by omega⟩ (rawMul a b)
      unfold rawLe at hx hy ⊢; unfold rawMul
      simp at hx hy ⊢
      exact Int.mul_nonneg hx hy

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun h0 => ?_⟩
  have hxne : x ≠ 0 := hx.2.symm
  have h1 : x.inv * (x * y) = 0 := by rw [← h0, mul_zero]
  rw [← mul_assoc, inv_mul_cancel x hxne, one_mul] at h1
  exact hy.2 h1.symm

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hz (sub_nonneg.mpr hxy)

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left hxy hz

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      have := neg_le_neg hx
      have hz : -(0 : RatQ) = 0 := by
        apply qsound; unfold QRaw.equiv rawNeg; simp
      rw [hz] at this; exact this
    have := mul_nonneg hnx hnx
    rw [neg_mul, mul_neg, neg_neg] at this
    exact this

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < x.inv := by
  apply lt_of_not_le
  intro hle
  have hne : x ≠ 0 := hx.2.symm
  have hprod : x * x.inv ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hle hx.1
    rw [mul_zero] at h1; exact h1
  rw [mul_inv_cancel x hne] at hprod
  have h10 : ¬((1 : RatQ) ≤ 0) := by
    intro h; change rawLe ⟨1, 1, by omega⟩ ⟨0, 1, by omega⟩ at h; unfold rawLe at h; dsimp at h; omega
  exact h10 hprod

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (inv_pos hy).1

theorem div_le_div_of_pos {x y z : RatQ} (hxy : x ≤ y) (hz : 0 < z) : x / z ≤ y / z :=
  mul_le_mul_of_nonneg_right hxy (inv_pos hz).1

theorem le_div_iff {x y z : RatQ} (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hz.1
    rwa [div_mul_cancel y z hz.2.symm] at h1
  · intro h
    have h1 := div_le_div_of_pos h hz
    rwa [mul_div_cancel x z hz.2.symm] at h1

theorem div_le_iff {x y z : RatQ} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hz.1
    rwa [div_mul_cancel x z hz.2.symm] at h1
  · intro h
    have h1 := div_le_div_of_pos h hz
    rwa [mul_div_cancel y z hz.2.symm] at h1

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b :=
  qsound <| by unfold QRaw.equiv rawAdd; simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b :=
  qsound <| by unfold QRaw.equiv rawMul; simp

theorem ofInt_le_iff (a b : Int) : ofInt a ≤ ofInt b ↔ a ≤ b := by
  change rawLe ⟨a, 1, by omega⟩ ⟨b, 1, by omega⟩ ↔ a ≤ b
  unfold rawLe; simp

theorem ofInt_lt_iff (a b : Int) : ofInt a < ofInt b ↔ a < b := by
  constructor
  · intro h
    have hle := (ofInt_le_iff a b).mp h.1
    have hne : a ≠ b := fun heq => h.2 (heq ▸ rfl)
    omega
  · intro h
    refine ⟨(ofInt_le_iff a b).mpr (by omega), fun heq => ?_⟩
    have := (eq_iff_mk ⟨a, 1, by omega⟩ ⟨b, 1, by omega⟩).mp heq
    simp at this; omega

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  unfold ofNat; rw [Int.natCast_add, ofInt_add]

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  unfold ofNat; rw [Int.natCast_mul, ofInt_mul]

theorem ofNat_le_iff (a b : Nat) : ofNat a ≤ ofNat b ↔ a ≤ b := by
  unfold ofNat; rw [ofInt_le_iff]; omega

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n := by
  change ofInt 0 < ofInt (n : Int); rw [ofInt_lt_iff]; omega

theorem ofNat_nonneg (n : Nat) : (0 : RatQ) ≤ ofNat n := by
  change ofInt 0 ≤ ofInt (n : Int); rw [ofInt_le_iff]; omega

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 := (ofNat_pos hn).2.symm

theorem one_le_one_add_sq (t : RatQ) : (1 : RatQ) ≤ 1 + t * t := by
  have h := add_le_add_right (sq_nonneg t) 1
  rwa [zero_add, add_comm] at h

theorem one_add_sq_pos (t : RatQ) : (0 : RatQ) < 1 + t * t :=
  lt_of_lt_of_le (ofNat_pos (by omega : 0 < 1)) (one_le_one_add_sq t)

theorem sq_le_sq_of_nonneg {a b : RatQ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  rcases le_total a b with h | h
  · exact h
  · have hlt : b < a → False := by
      intro hba
      have hsub : 0 < a - b := sub_pos.mpr hba
      have hsum : 0 < a + b := lt_of_lt_of_le (lt_of_le_of_lt hb hba) (by
        have := add_le_add_right hb a; rwa [zero_add, add_comm] at this)
      have hprod : 0 < (a - b) * (a + b) := mul_pos hsub hsum
      have hid : (a - b) * (a + b) = a * a - b * b := by
        rw [sub_mul, mul_add, mul_add, mul_comm b a]
        rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, add_assoc (a * a),
            ← add_assoc (a * b), add_neg_cancel, zero_add]
      rw [hid] at hprod
      exact not_le_of_lt (sub_pos.mp hprod) hsq
    by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · exfalso; exact hlt ⟨h, fun hba => heq hba.symm⟩

theorem abs_le_of_sq_le {a B : RatQ} (hB : 0 ≤ B) (hsq : a * a ≤ B * B) :
    -B ≤ a ∧ a ≤ B := by
  constructor
  · rcases le_total 0 a with ha | ha
    · exact le_trans (by have := neg_le_neg hB; rwa [show -(0 : RatQ) = 0 from by
        apply qsound; unfold QRaw.equiv rawNeg; simp] at this) ha
    · have hna : 0 ≤ -a := by
        have := neg_le_neg ha
        rwa [show -(0 : RatQ) = 0 from by
          apply qsound; unfold QRaw.equiv rawNeg; simp] at this
      have hsq' : (-a) * (-a) ≤ B * B := by rwa [neg_mul, mul_neg, neg_neg]
      have hle := sq_le_sq_of_nonneg hna hB hsq'
      have := neg_le_neg hle; rwa [neg_neg] at this
  · rcases le_total 0 a with ha | ha
    · exact sq_le_sq_of_nonneg ha hB hsq
    · exact le_trans ha hB

theorem sum_eq_add_zero_rat : (0 : RatQ) = ofNat 0 := rfl

end RatQ

/-! ============================================================================
    SECTION 2: Gaussian Rationals `QC := RatQ × RatQ` and `NormLe` (Zero `sqrt`)
    ============================================================================ -/

structure QC where
  re : RatQ
  im : RatQ

namespace QC

open RatQ

def zero : QC := ⟨0, 0⟩
def one : QC := ⟨1, 0⟩
def add (z w : QC) : QC := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : QC) : QC := ⟨-z.re, -z.im⟩
def sub (z w : QC) : QC := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : QC) : QC := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QC) : QC := ⟨z.re, -z.im⟩
def smul (c : RatQ) (z : QC) : QC := ⟨c * z.re, c * z.im⟩
def normSq (z : QC) : RatQ := z.re * z.re + z.im * z.im

instance : Zero QC := ⟨zero⟩
instance : One QC := ⟨one⟩
instance : Add QC := ⟨add⟩
instance : Neg QC := ⟨neg⟩
instance : Sub QC := ⟨sub⟩
instance : Mul QC := ⟨mul⟩

def pow (z : QC) : Nat → QC
  | 0 => 1
  | k + 1 => pow z k * z

/-- Signed integer power for norm-1 elements: negative exponents use `conj`. -/
def zpow (z : QC) (k : Int) : QC :=
  if 0 ≤ k then pow z k.toNat else pow (conj z) (-k).toNat

def sumList : List QC → QC
  | [] => 0
  | x :: xs => x + sumList xs

def sumRat : List RatQ → RatQ
  | [] => 0
  | x :: xs => x + sumRat xs

theorem ext {z w : QC} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

@[simp] theorem zero_re : (0 : QC).re = 0 := rfl
@[simp] theorem zero_im : (0 : QC).im = 0 := rfl
@[simp] theorem one_re : (1 : QC).re = 1 := rfl
@[simp] theorem one_im : (1 : QC).im = 0 := rfl
@[simp] theorem add_re (z w : QC) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : QC) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : QC) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : QC) : (z - w).im = z.im - w.im := rfl
@[simp] theorem neg_re (z : QC) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : QC) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : QC) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : QC) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : QC) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : QC) : (conj z).im = -z.im := rfl
@[simp] theorem smul_re (c : RatQ) (z : QC) : (smul c z).re = c * z.re := rfl
@[simp] theorem smul_im (c : RatQ) (z : QC) : (smul c z).im = c * z.im := rfl

theorem add_comm (z w : QC) : z + w = w + z :=
  ext (RatQ.add_comm _ _) (RatQ.add_comm _ _)

theorem add_assoc (x y z : QC) : (x + y) + z = x + (y + z) :=
  ext (RatQ.add_assoc _ _ _) (RatQ.add_assoc _ _ _)

theorem add_zero (z : QC) : z + 0 = z :=
  ext (RatQ.add_zero _) (RatQ.add_zero _)

theorem zero_add (z : QC) : 0 + z = z :=
  ext (RatQ.zero_add _) (RatQ.zero_add _)

theorem mul_comm (z w : QC) : z * w = w * z := by
  apply ext
  · simp only [mul_re]
    rw [RatQ.mul_comm z.re w.re, RatQ.mul_comm z.im w.im]
  · simp only [mul_im]
    rw [RatQ.mul_comm z.re w.im, RatQ.mul_comm z.im w.re, RatQ.add_comm]

theorem mul_one (z : QC) : z * 1 = z := by
  apply ext <;> simp only [mul_re, mul_im, one_re, one_im]
  · rw [RatQ.mul_one, RatQ.mul_zero, RatQ.sub_eq_add_neg,
        show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
        RatQ.add_zero]
  · rw [RatQ.mul_zero, RatQ.mul_one, RatQ.zero_add]

theorem one_mul (z : QC) : 1 * z = z := by rw [mul_comm, mul_one]

theorem mul_zero (z : QC) : z * 0 = 0 := by
  apply ext <;> simp only [mul_re, mul_im, zero_re, zero_im]
  · rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.sub_self]
  · rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]

theorem zero_mul (z : QC) : 0 * z = 0 := by rw [mul_comm, mul_zero]

theorem mul_assoc (x y z : QC) : (x * y) * z = x * (y * z) := by
  apply ext <;> simp only [mul_re, mul_im]
  · rw [RatQ.sub_mul, RatQ.add_mul, RatQ.mul_sub, RatQ.mul_add]
    simp only [RatQ.mul_assoc, RatQ.sub_eq_add_neg, RatQ.neg_add]
    ac_rfl
  · rw [RatQ.sub_mul, RatQ.add_mul, RatQ.mul_add, RatQ.mul_sub]
    simp only [RatQ.mul_assoc, RatQ.sub_eq_add_neg]
    ac_rfl

instance : Std.Associative (α := QC) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := QC) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := QC) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := QC) (· * ·) := ⟨mul_comm⟩

theorem mul_add (x y z : QC) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_re, mul_im, add_re, add_im]
  · rw [RatQ.mul_add, RatQ.mul_add]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
  · rw [RatQ.mul_add, RatQ.mul_add]; ac_rfl

theorem add_mul (x y z : QC) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : QC) : x * (y - z) = x * y - x * z := by
  apply ext <;> simp only [mul_re, mul_im, sub_re, sub_im]
  · rw [RatQ.mul_sub, RatQ.mul_sub]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
  · rw [RatQ.mul_sub, RatQ.mul_sub]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl

theorem sub_mul (x y z : QC) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem conj_mul (z w : QC) : conj (z * w) = conj z * conj w := by
  apply ext <;> simp only [conj_re, conj_im, mul_re, mul_im]
  · rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  · rw [RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_add]

theorem conj_conj (z : QC) : conj (conj z) = z :=
  ext rfl (RatQ.neg_neg _)

theorem conj_one : conj 1 = 1 :=
  ext rfl (by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp)

theorem mul_conj_self (z : QC) : z * conj z = ⟨normSq z, 0⟩ := by
  apply ext <;> simp only [mul_re, mul_im, conj_re, conj_im, normSq]
  · rw [RatQ.mul_neg, RatQ.sub_eq_add_neg, RatQ.neg_neg]
  · rw [RatQ.mul_neg, RatQ.mul_comm z.im z.re, RatQ.add_comm, RatQ.add_neg_cancel]

theorem normSq_nonneg (z : QC) : (0 : RatQ) ≤ normSq z := by
  unfold normSq
  have h := RatQ.add_le_add (RatQ.sq_nonneg z.re) (RatQ.sq_nonneg z.im)
  rwa [RatQ.add_zero] at h

theorem normSq_conj (z : QC) : normSq (conj z) = normSq z := by
  unfold normSq conj; rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]

theorem normSq_neg (z : QC) : normSq (-z) = normSq z := by
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]

theorem normSq_mul (z w : QC) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  simp only [mul_re, mul_im]
  rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub,
      RatQ.add_mul, RatQ.mul_add, RatQ.mul_add,
      RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
  have hcross : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by ac_rfl
  have hc1 : z.im * w.im * (z.re * w.re) = z.re * w.im * (z.im * w.re) := by ac_rfl
  have hc2 : z.im * w.re * (z.re * w.im) = z.re * w.im * (z.im * w.re) := by ac_rfl
  have hd1 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by ac_rfl
  have hd2 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by ac_rfl
  have hd3 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by ac_rfl
  have hd4 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by ac_rfl
  rw [hcross, hc1, hc2, hd1, hd2, hd3, hd4]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
  let X := z.re * w.im * (z.im * w.re)
  have hcancel : X + -X = 0 := RatQ.add_neg_cancel X
  calc z.re * z.re * (w.re * w.re) + -X + (-X + z.im * z.im * (w.im * w.im)) +
        (z.re * z.re * (w.im * w.im) + X + (X + z.im * z.im * (w.re * w.re)))
      = (z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
         (z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im))) +
        ((X + -X) + (X + -X)) := by ac_rfl
    _ = z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
        (z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im)) := by
        rw [hcancel, RatQ.add_zero, RatQ.add_zero]

theorem pow_add (z : QC) (a b : Nat) : pow z (a + b) = pow z a * pow z b := by
  induction b with
  | zero => simp only [Nat.add_zero, pow, mul_one]
  | succ k ih => rw [Nat.add_succ]; simp only [pow, ih, mul_assoc]

theorem pow_mul (z : QC) (a b : Nat) : pow z (a * b) = pow (pow z a) b := by
  induction b with
  | zero => simp only [Nat.mul_zero, pow]
  | succ k ih => rw [Nat.mul_succ, pow_add, ih]; rfl

theorem pow_conj (z : QC) (n : Nat) : pow (conj z) n = conj (pow z n) := by
  induction n with
  | zero => exact conj_one.symm
  | succ k ih => simp only [pow, ih, conj_mul]

theorem normSq_one : normSq 1 = 1 := by
  unfold normSq; change (1 : RatQ) * 1 + 0 * 0 = 1
  rw [RatQ.mul_one, RatQ.mul_zero, RatQ.add_zero]

theorem normSq_pow_one {z : QC} (hz : normSq z = 1) (n : Nat) : normSq (pow z n) = 1 := by
  induction n with
  | zero => exact normSq_one
  | succ k ih => simp only [pow, normSq_mul, ih, hz, RatQ.mul_one]

theorem normSq_zpow_one {z : QC} (hz : normSq z = 1) (k : Int) : normSq (zpow z k) = 1 := by
  unfold zpow
  by_cases h : 0 ≤ k
  · simp only [h, ↓reduceIte]; exact normSq_pow_one hz _
  · simp only [h, ↓reduceIte]; exact normSq_pow_one (by rw [normSq_conj, hz]) _

theorem zpow_add {z : QC} (hz : normSq z = 1) (a b : Int) :
    zpow z (a + b) = zpow z a * zpow z b := by
  have hmc : z * conj z = 1 := by rw [mul_conj_self, hz]; rfl
  have hpow_cancel : ∀ m n : Nat, pow z m * pow (conj z) n =
      if n ≤ m then pow z (m - n) else pow (conj z) (n - m) := by
    intro m n
    induction n generalizing m with
    | zero => simp [pow, mul_one]
    | succ k ih =>
      cases m with
      | zero => simp [pow, one_mul]
      | succ r =>
        have hstep : pow z (r + 1) * pow (conj z) (k + 1) = pow z r * pow (conj z) k := by
          calc pow z (r + 1) * pow (conj z) (k + 1)
              = (pow z r * z) * (pow (conj z) k * conj z) := rfl
            _ = (pow z r * pow (conj z) k) * (z * conj z) := by ac_rfl
            _ = pow z r * pow (conj z) k := by rw [hmc, mul_one]
        rw [hstep, ih r]
        by_cases hle : k ≤ r
        · have hle' : k + 1 ≤ r + 1 := by omega
          have hsub : r + 1 - (k + 1) = r - k := by omega
          simp only [hle, hle', hsub, ↓reduceIte]
        · have hle' : ¬(k + 1 ≤ r + 1) := by omega
          have hsub : k + 1 - (r + 1) = k - r := by omega
          simp only [hle, hle', hsub, ↓reduceIte]
  unfold zpow
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [show (a + b).toNat = a.toNat + b.toNat by omega, pow_add]
  · simp only [ha, hb, ↓reduceIte]
    rw [hpow_cancel]
    by_cases hab : 0 ≤ a + b
    · have hle : (-b).toNat ≤ a.toNat := by omega
      simp only [hab, hle, ↓reduceIte]
      rw [show (a + b).toNat = a.toNat - (-b).toNat by omega]
    · have hle : ¬((-b).toNat ≤ a.toNat) := by omega
      simp only [hab, hle, ↓reduceIte]
      rw [show (-(a + b)).toNat = (-b).toNat - a.toNat by omega]
  · simp only [ha, hb, ↓reduceIte]
    rw [mul_comm, hpow_cancel]
    by_cases hab : 0 ≤ a + b
    · have hle : (-a).toNat ≤ b.toNat := by omega
      simp only [hab, hle, ↓reduceIte]
      rw [show (a + b).toNat = b.toNat - (-a).toNat by omega]
    · have hle : ¬((-a).toNat ≤ b.toNat) := by omega
      simp only [hab, hle, ↓reduceIte]
      rw [show (-(a + b)).toNat = (-a).toNat - b.toNat by omega]
  · have hab : ¬(0 ≤ a + b) := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [show (-(a + b)).toNat = (-a).toNat + (-b).toNat by omega, pow_add]

theorem zpow_neg {z : QC} (k : Int) : zpow z (-k) = conj (zpow z k) := by
  unfold zpow
  by_cases h0 : k = 0
  · subst h0; simp [pow, conj_one]
  · by_cases hpos : 0 ≤ k
    · have hneg : ¬(0 ≤ -k) := by omega
      simp only [hpos, hneg, ↓reduceIte, Int.neg_neg, pow_conj]
    · have hneg : 0 ≤ -k := by omega
      simp only [hpos, hneg, ↓reduceIte, pow_conj, conj_conj]

theorem zpow_mul {z : QC} (_hz : normSq z = 1) (a b : Int) :
    zpow z (a * b) = zpow (zpow z a) b := by
  have toNat_mul : ∀ x y : Int, 0 ≤ x → 0 ≤ y → (x * y).toNat = x.toNat * y.toNat := by
    intro x y hx hy
    have h1 : x = (x.toNat : Int) := by omega
    have h2 : y = (y.toNat : Int) := by omega
    have hm : x * y = ((x.toNat * y.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, ← h1, ← h2]
    rw [hm, Int.toNat_natCast]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
    unfold zpow
    simp only [ha, hb, hab, ↓reduceIte]
    rw [toNat_mul a b ha hb, pow_mul]
  · have hnb : 0 ≤ -b := by omega
    have h1 := zpow_neg (z := z) (a * (-b))
    have h2 := zpow_neg (z := zpow z a) (-b)
    rw [Int.mul_neg, Int.neg_neg] at h1
    rw [Int.neg_neg] at h2
    have hpos : zpow z (a * (-b)) = zpow (zpow z a) (-b) := by
      have hab : 0 ≤ a * (-b) := Int.mul_nonneg ha hnb
      unfold zpow
      simp only [ha, hnb, hab, ↓reduceIte]
      rw [toNat_mul a (-b) ha hnb, pow_mul]
    rw [h1, ← Int.mul_neg, hpos, ← h2]
  · have hna : 0 ≤ -a := by omega
    have hpos : zpow z ((-a) * b) = zpow (zpow z (-a)) b := by
      have hab : 0 ≤ (-a) * b := Int.mul_nonneg hna hb
      unfold zpow
      simp only [hna, hb, hab, ↓reduceIte]
      rw [toNat_mul (-a) b hna hb, pow_mul]
    have h1 : a * b = -((-a) * b) := by rw [Int.neg_mul, Int.neg_neg]
    rw [h1, zpow_neg, hpos, zpow_neg]
    unfold zpow
    simp only [hb, ↓reduceIte, pow_conj, conj_conj]
  · have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have hab : 0 ≤ a * b := by
      have := Int.mul_nonneg hna hnb; rwa [Int.neg_mul_neg] at this
    unfold zpow
    simp only [ha, hb, hab, ↓reduceIte]
    rw [← pow_conj, conj_conj]
    have h3 : a * b = (-a) * (-b) := (Int.neg_mul_neg a b).symm
    rw [show (a * b).toNat = (-a).toNat * (-b).toNat by rw [h3]; exact toNat_mul (-a) (-b) hna hnb, pow_mul]

/-- Norm upper bound without square roots: `0 ≤ B ∧ |z|² ≤ B²`. -/
def NormLe (z : QC) (B : RatQ) : Prop :=
  0 ≤ B ∧ normSq z ≤ B * B

theorem normLe_zero : NormLe 0 0 := by
  refine ⟨RatQ.le_refl 0, ?_⟩
  unfold normSq; change (0 : RatQ) * 0 + 0 * 0 ≤ 0 * 0
  rw [RatQ.mul_zero, RatQ.add_zero]; exact RatQ.le_refl 0

theorem normLe_of_normSq_one {z : QC} (hz : normSq z = 1) : NormLe z 1 :=
  ⟨(RatQ.ofNat_pos (by omega : 0 < 1)).1, by rw [hz, RatQ.mul_one]; exact RatQ.le_refl 1⟩

theorem normLe_mono {z : QC} {B1 B2 : RatQ} (h : NormLe z B1) (hle : B1 ≤ B2) : NormLe z B2 :=
  ⟨RatQ.le_trans h.1 hle,
   RatQ.le_trans h.2 (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hle h.1)
     (RatQ.mul_le_mul_of_nonneg_right hle (RatQ.le_trans h.1 hle)))⟩

theorem normLe_neg {z : QC} {B : RatQ} (h : NormLe z B) : NormLe (-z) B :=
  ⟨h.1, by rw [normSq_neg]; exact h.2⟩

theorem normLe_mul {z w : QC} {B1 B2 : RatQ} (h1 : NormLe z B1) (h2 : NormLe w B2) :
    NormLe (z * w) (B1 * B2) := by
  refine ⟨RatQ.mul_nonneg h1.1 h2.1, ?_⟩
  rw [normSq_mul]
  have hle1 := RatQ.mul_le_mul_of_nonneg_right h1.2 (normSq_nonneg w)
  have hle2 := RatQ.mul_le_mul_of_nonneg_left h2.2 (RatQ.mul_nonneg h1.1 h1.1)
  have heq : B1 * B1 * (B2 * B2) = (B1 * B2) * (B1 * B2) := by ac_rfl
  rw [heq] at hle2
  exact RatQ.le_trans hle1 hle2

/-- Exact triangle inequality via Lagrange's identity (ZERO `sqrt`!). -/
theorem normLe_add {z w : QC} {B1 B2 : RatQ} (h1 : NormLe z B1) (h2 : NormLe w B2) :
    NormLe (z + w) (B1 + B2) := by
  refine ⟨by have := RatQ.add_le_add h1.1 h2.1; rwa [RatQ.add_zero] at this, ?_⟩
  let dot := z.re * w.re + z.im * w.im
  let cross := z.re * w.im - z.im * w.re
  have hlag : dot * dot + cross * cross = normSq z * normSq w := by
    have := normSq_mul z (conj w)
    rw [normSq_conj] at this
    unfold normSq at this
    simp only [mul_re, mul_im, conj_re, conj_im] at this
    have hre : z.re * w.re - z.im * (-w.im) = dot := by
      rw [RatQ.mul_neg, RatQ.sub_eq_add_neg, RatQ.neg_neg]
    have him : z.re * (-w.im) + z.im * w.re = -cross := by
      rw [RatQ.mul_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
      simp only [cross, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
    rw [hre, him, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg] at this
    exact this
  have hdot_sq : dot * dot ≤ (B1 * B2) * (B1 * B2) := by
    have hc := RatQ.sq_nonneg cross
    have hle0 : dot * dot ≤ dot * dot + cross * cross := by
      have := RatQ.add_le_add_right hc (dot * dot)
      rwa [RatQ.zero_add, RatQ.add_comm] at this
    have hm1 := RatQ.mul_le_mul_of_nonneg_right h1.2 (normSq_nonneg w)
    have hm2 := RatQ.mul_le_mul_of_nonneg_left h2.2 (RatQ.mul_nonneg h1.1 h1.1)
    have heq : B1 * B1 * (B2 * B2) = (B1 * B2) * (B1 * B2) := by ac_rfl
    rw [heq] at hm2
    exact RatQ.le_trans hle0 (by rw [hlag]; exact RatQ.le_trans hm1 hm2)
  have hdot_le : dot ≤ B1 * B2 :=
    (RatQ.abs_le_of_sq_le (RatQ.mul_nonneg h1.1 h2.1) hdot_sq).2
  have hexp : normSq (z + w) = normSq z + normSq w + (dot + dot) := by
    unfold normSq; simp only [add_re, add_im]
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
    rw [RatQ.mul_comm w.re z.re, RatQ.mul_comm w.im z.im]
    simp only [dot]; ac_rfl
  have hrhs : (B1 + B2) * (B1 + B2) = B1 * B1 + B2 * B2 + (B1 * B2 + B1 * B2) := by
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm B2 B1]; ac_rfl
  rw [hexp, hrhs]
  exact RatQ.add_le_add (RatQ.add_le_add h1.2 h2.2) (RatQ.add_le_add hdot_le hdot_le)

theorem normLe_sub {z w : QC} {B1 B2 : RatQ} (h1 : NormLe z B1) (h2 : NormLe w B2) :
    NormLe (z - w) (B1 + B2) := by
  have heq : z - w = z + (-w) := ext rfl rfl
  rw [heq]
  exact normLe_add h1 (normLe_neg h2)

theorem normLe_re_bounds {z : QC} {B : RatQ} (h : NormLe z B) : -B ≤ z.re ∧ z.re ≤ B := by
  have hsq : z.re * z.re ≤ B * B := by
    have him := RatQ.sq_nonneg z.im
    have h0 : z.re * z.re ≤ normSq z := by
      unfold normSq
      have := RatQ.add_le_add_right him (z.re * z.re)
      rwa [RatQ.zero_add, RatQ.add_comm] at this
    exact RatQ.le_trans h0 h.2
  exact RatQ.abs_le_of_sq_le h.1 hsq

theorem normLe_im_bounds {z : QC} {B : RatQ} (h : NormLe z B) : -B ≤ z.im ∧ z.im ≤ B := by
  have hsq : z.im * z.im ≤ B * B := by
    have hre := RatQ.sq_nonneg z.re
    have h0 : z.im * z.im ≤ normSq z := by
      unfold normSq
      have := RatQ.add_le_add_right hre (z.im * z.im)
      rwa [RatQ.zero_add] at this
    exact RatQ.le_trans h0 h.2
  exact RatQ.abs_le_of_sq_le h.1 hsq

theorem normLe_sumList {α : Type} (l : List α) (f : α → QC) (B : α → RatQ)
    (h : ∀ x ∈ l, NormLe (f x) (B x)) :
    NormLe (sumList (l.map f)) (sumRat (l.map B)) := by
  induction l with
  | nil => exact normLe_zero
  | cons a t ih =>
    simp only [List.map_cons, sumList, sumRat]
    exact normLe_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem sumRat_const {α : Type} (l : List α) (c : RatQ) :
    sumRat (l.map (fun _ => c)) = RatQ.ofNat l.length * c := by
  induction l with
  | nil => simp only [List.map_nil, sumRat, List.length_nil, RatQ.ofNat_zero]; exact (RatQ.zero_mul c).symm
  | cons a t ih =>
    simp only [List.map_cons, sumRat, List.length_cons, ih]
    rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul, RatQ.add_comm]

theorem normLe_sumList_const {α : Type} (l : List α) (f : α → QC) (c : RatQ)
    (_hc : 0 ≤ c) (h : ∀ x ∈ l, NormLe (f x) c) :
    NormLe (sumList (l.map f)) (RatQ.ofNat l.length * c) := by
  have hs := normLe_sumList l f (fun _ => c) h
  rwa [sumRat_const] at hs

theorem sumList_re (l : List QC) : (sumList l).re = sumRat (l.map QC.re) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumList, List.map_cons, sumRat]; exact congrArg (a.re + ·) ih

theorem sumList_append (l1 l2 : List QC) : sumList (l1 ++ l2) = sumList l1 + sumList l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, sumList, zero_add]
  | cons a t ih => simp only [List.cons_append, sumList, ih, add_assoc]

theorem sumRat_append (l1 l2 : List RatQ) : sumRat (l1 ++ l2) = sumRat l1 + sumRat l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, sumRat, RatQ.zero_add]
  | cons a t ih => simp only [List.cons_append, sumRat, ih, RatQ.add_assoc]

theorem sumList_mul_left (c : QC) (l : List QC) :
    c * sumList l = sumList (l.map (fun x => c * x)) := by
  induction l with
  | nil => simp only [List.map_nil, sumList, mul_zero]
  | cons a t ih => simp only [List.map_cons, sumList, mul_add, ih]

theorem sumList_mul_right (l : List QC) (c : QC) :
    sumList l * c = sumList (l.map (fun x => x * c)) := by
  induction l with
  | nil => simp only [List.map_nil, sumList, zero_mul]
  | cons a t ih => simp only [List.map_cons, sumList, add_mul, ih]

theorem sumRat_le_sumRat {α : Type} (l : List α) (f g : α → RatQ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumRat (l.map f) ≤ sumRat (l.map g) := by
  induction l with
  | nil => exact RatQ.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    exact RatQ.add_le_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem sumRat_mul_left (c : RatQ) (l : List RatQ) :
    c * sumRat l = sumRat (l.map (fun x => c * x)) := by
  induction l with
  | nil => simp only [List.map_nil, sumRat, RatQ.mul_zero]
  | cons a t ih => simp only [List.map_cons, sumRat, RatQ.mul_add, ih]

theorem sumRat_add {α : Type} (l : List α) (f g : α → RatQ) :
    sumRat (l.map (fun x => f x + g x)) = sumRat (l.map f) + sumRat (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumRat, RatQ.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, sumRat, ih]; ac_rfl

/-- Exact geometric series identity in `QC`: `(w - 1) * ∑_{j=0}^{n-1} w^j = w^n - 1`. -/
theorem geom_sum_mul (w : QC) (n : Nat) :
    (w - 1) * sumList ((List.range n).map (fun j => pow w j)) = pow w n - 1 := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, sumList, pow, mul_zero]
    exact (ext (RatQ.sub_self 1) (RatQ.sub_self 0)).symm
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumList_append,
        sumList, sumList, add_zero, mul_add, ih]
    apply ext <;> simp only [pow, add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im]
    · have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
      rw [RatQ.sub_mul, RatQ.one_mul, RatQ.sub_mul, RatQ.zero_mul]
      simp only [RatQ.sub_eq_add_neg, h0, RatQ.add_zero]
      rw [RatQ.mul_comm w.re (pow w k).re, RatQ.mul_comm w.im (pow w k).im]
      let A := (pow w k).re
      have hcancel : A + -A = 0 := RatQ.add_neg_cancel A
      calc A + -(1 : RatQ) + ((pow w k).re * w.re + -A + -((pow w k).im * w.im))
          = (pow w k).re * w.re + -((pow w k).im * w.im) + -(1 : RatQ) + (A + -A) := by ac_rfl
        _ = (pow w k).re * w.re + -((pow w k).im * w.im) + -(1 : RatQ) := by rw [hcancel, RatQ.add_zero]
    · have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
      rw [RatQ.sub_mul, RatQ.one_mul, RatQ.sub_eq_add_neg, h0, RatQ.add_zero]
      simp only [RatQ.sub_eq_add_neg, h0, RatQ.add_zero]
      rw [RatQ.mul_comm w.re (pow w k).im, RatQ.mul_comm w.im (pow w k).re]
      let B := (pow w k).im
      have hcancel : B + -B = 0 := RatQ.add_neg_cancel B
      calc B + ((pow w k).im * w.re + -B + (pow w k).re * w.im)
          = (pow w k).re * w.im + (pow w k).im * w.re + (B + -B) := by ac_rfl
        _ = (pow w k).re * w.im + (pow w k).im * w.re := by rw [hcancel, RatQ.add_zero]

/-- Exact Lipschitz bound for powers of norm-1 elements. -/
theorem normLe_pow_sub {z w : QC} {δ : RatQ} (hz : normSq z = 1) (hw : normSq w = 1)
    (hδ : NormLe (z - w) δ) (k : Nat) :
    NormLe (pow z k - pow w k) (RatQ.ofNat k * δ) := by
  induction k with
  | zero =>
    simp only [pow]
    have h0 : (1 : QC) - 1 = 0 := ext (RatQ.sub_self 1) (RatQ.sub_self 0)
    rw [h0, RatQ.ofNat_zero, RatQ.zero_mul]; exact normLe_zero
  | succ r ih =>
    have hstep : pow z (r + 1) - pow w (r + 1) =
        (pow z r - pow w r) * z + pow w r * (z - w) := by
      simp only [pow]
      rw [sub_mul, mul_sub]
      apply ext <;> simp only [add_re, add_im, sub_re, sub_im, RatQ.sub_eq_add_neg]
      · symm
        let M := (pow w r * z).re
        have hc : M + -M = 0 := RatQ.add_neg_cancel M
        calc (pow z r * z).re + -M + (M + -(pow w r * w).re)
            = (pow z r * z).re + -(pow w r * w).re + (M + -M) := by ac_rfl
          _ = (pow z r * z).re + -(pow w r * w).re := by rw [hc, RatQ.add_zero]
      · symm
        let M := (pow w r * z).im
        have hc : M + -M = 0 := RatQ.add_neg_cancel M
        calc (pow z r * z).im + -M + (M + -(pow w r * w).im)
            = (pow z r * z).im + -(pow w r * w).im + (M + -M) := by ac_rfl
          _ = (pow z r * z).im + -(pow w r * w).im := by rw [hc, RatQ.add_zero]
    rw [hstep, RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
    have h1 := normLe_mul ih (normLe_of_normSq_one hz)
    rw [RatQ.mul_one] at h1
    have h2 := normLe_mul (normLe_of_normSq_one (normSq_pow_one hw r)) hδ
    rw [RatQ.one_mul] at h2
    exact normLe_add h1 h2

end QC

/-! ============================================================================
    SECTION 3: Pythagorean Unit Circle `zeta (t)` and Approximate Roots of Unity
    ============================================================================ -/

namespace PythCircle

open RatQ QC

/-- Rational parametrization of the unit circle: `ζ(t) = ((1-t²)/(1+t²), 2t/(1+t²))`. -/
def zeta (t : RatQ) : QC :=
  ⟨(1 - t * t) / (1 + t * t), (RatQ.ofNat 2 * t) / (1 + t * t)⟩

theorem zeta_zero : zeta 0 = 1 := by
  apply QC.ext <;> simp only [zeta, QC.one_re, QC.one_im]
  · rw [RatQ.mul_zero, RatQ.sub_eq_add_neg,
        show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
        RatQ.add_zero, RatQ.div_self 1 (RatQ.ofNat_ne_zero (by omega : 0 < 1))]
  · rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero]
    change (0 : RatQ) * (1 : RatQ).inv = 0; rw [RatQ.zero_mul]

theorem zeta_one : zeta 1 = ⟨0, 1⟩ := by
  apply QC.ext <;> simp only [zeta]
  · rw [RatQ.mul_one, RatQ.sub_self]
    change (0 : RatQ) * (1 + 1 : RatQ).inv = 0; rw [RatQ.zero_mul]
  · rw [RatQ.mul_one, RatQ.mul_one]
    have h2 : (1 : RatQ) + 1 = RatQ.ofNat 2 := (RatQ.ofNat_add 1 1).symm
    rw [h2, RatQ.div_self _ (RatQ.ofNat_ne_zero (by omega : 0 < 2))]

theorem zeta_normSq (t : RatQ) : normSq (zeta t) = 1 := by
  unfold normSq zeta
  have hd : 1 + t * t ≠ 0 := (RatQ.one_add_sq_pos t).2.symm
  have hd2 : (1 + t * t) * (1 + t * t) ≠ 0 :=
    (RatQ.mul_pos (RatQ.one_add_sq_pos t) (RatQ.one_add_sq_pos t)).2.symm
  rw [RatQ.div_mul_div _ _ _ _ hd hd, RatQ.div_mul_div _ _ _ _ hd hd, ← RatQ.add_div]
  have hnum : (1 - t * t) * (1 - t * t) + RatQ.ofNat 2 * t * (RatQ.ofNat 2 * t) =
      (1 + t * t) * (1 + t * t) := by
    have h2 : RatQ.ofNat 2 = 1 + 1 := by rw [RatQ.ofNat_add 1 1, RatQ.ofNat_one]
    rw [h2]
    simp only [RatQ.add_mul, RatQ.mul_add, RatQ.mul_one, RatQ.one_mul,
        RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
    let S := t * t
    have hc : S + -S = 0 := RatQ.add_neg_cancel S
    calc 1 + -S + (-S + S * S) + (S + S + (S + S))
        = (1 + S + (S + S * S)) + ((S + -S) + (S + -S)) := by ac_rfl
      _ = 1 + S + (S + S * S) := by rw [hc, RatQ.add_zero, RatQ.add_zero]
  rw [hnum, RatQ.div_self _ hd2]

/-- Exact tangent difference formula: `ζ(t2) * conj(ζ(t1)) = ζ((t2 - t1)/(1 + t1*t2))`. -/
theorem zeta_mul_conj {t1 t2 : RatQ} (hpos : 0 < 1 + t1 * t2) :
    zeta t2 * conj (zeta t1) = zeta ((t2 - t1) / (1 + t1 * t2)) := by
  let u := (t2 - t1) / (1 + t1 * t2)
  have hd1 : 1 + t1 * t1 ≠ 0 := (RatQ.one_add_sq_pos t1).2.symm
  have hd2 : 1 + t2 * t2 ≠ 0 := (RatQ.one_add_sq_pos t2).2.symm
  have hd12 : 1 + t1 * t2 ≠ 0 := hpos.2.symm
  have hdu : 1 + u * u ≠ 0 := (RatQ.one_add_sq_pos u).2.symm
  have h1u : (1 + u * u) * ((1 + t1 * t2) * (1 + t1 * t2)) = (1 + t1 * t1) * (1 + t2 * t2) := by
    have hu2 : u * u * ((1 + t1 * t2) * (1 + t1 * t2)) = (t2 - t1) * (t2 - t1) := by
      simp only [u]
      rw [RatQ.div_mul_div _ _ _ _ hd12 hd12,
          RatQ.div_mul_cancel _ _ (RatQ.mul_pos hpos hpos).2.symm]
    rw [RatQ.add_mul, RatQ.one_mul, hu2]
    simp only [RatQ.add_mul, RatQ.mul_add, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_one, RatQ.one_mul]
    have hc1 : t1 * t2 = t2 * t1 := RatQ.mul_comm t1 t2
    have hc2 : t1 * t2 * (t1 * t2) = t1 * t1 * (t2 * t2) := by ac_rfl
    rw [hc2, ← hc1]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    let P := t1 * t2
    have hc : P + -P = 0 := RatQ.add_neg_cancel P
    have hkill : (1 + t2 * t2 + (t1 * t1 + t1 * t1 * (t2 * t2))) + ((P + -P) + (P + -P)) =
        1 + t2 * t2 + (t1 * t1 + t1 * t1 * (t2 * t2)) := by rw [hc, RatQ.add_zero, RatQ.add_zero]
    have hL : 1 + P + (P + t1 * t1 * (t2 * t2)) + (t2 * t2 + -P + (-P + t1 * t1)) =
        (1 + t2 * t2 + (t1 * t1 + t1 * t1 * (t2 * t2))) + ((P + -P) + (P + -P)) := by ac_rfl
    rw [hL, hkill]; ac_rfl
  have hDne : (1 + t1 * t1) * (1 + t2 * t2) ≠ 0 :=
    (RatQ.mul_pos (RatQ.one_add_sq_pos t1) (RatQ.one_add_sq_pos t2)).2.symm
  have h2_eq : RatQ.ofNat 2 = 1 + 1 := RatQ.ofNat_add 1 1
  apply QC.ext
  · -- Real part: multiply both sides by `(1+t1^2)(1+t2^2)`
    have hL : (zeta t2 * conj (zeta t1)).re * ((1 + t1 * t1) * (1 + t2 * t2)) =
        (1 - t2 * t2) * (1 - t1 * t1) + (RatQ.ofNat 2 * t2) * (RatQ.ofNat 2 * t1) := by
      simp only [QC.mul_re, QC.conj_re, QC.conj_im, zeta]
      rw [RatQ.mul_neg, RatQ.sub_eq_add_neg, RatQ.neg_neg]
      rw [RatQ.div_mul_div _ _ _ _ hd2 hd1, RatQ.div_mul_div _ _ _ _ hd2 hd1, ← RatQ.add_div]
      rw [RatQ.mul_comm (1 + t2 * t2) (1 + t1 * t1), RatQ.div_mul_cancel _ _ hDne]
    have hR : (zeta u).re * ((1 + t1 * t1) * (1 + t2 * t2)) =
        (1 + t1 * t2) * (1 + t1 * t2) - (t2 - t1) * (t2 - t1) := by
      simp only [zeta]
      rw [← h1u, ← RatQ.mul_assoc, RatQ.div_mul_cancel _ _ hdu]
      rw [RatQ.sub_mul, RatQ.one_mul]
      have hu2 : u * u * ((1 + t1 * t2) * (1 + t1 * t2)) = (t2 - t1) * (t2 - t1) := by
        simp only [u]
        rw [RatQ.div_mul_div _ _ _ _ hd12 hd12,
            RatQ.div_mul_cancel _ _ (RatQ.mul_pos hpos hpos).2.symm]
      rw [hu2]
    have hLR : (1 - t2 * t2) * (1 - t1 * t1) + (RatQ.ofNat 2 * t2) * (RatQ.ofNat 2 * t1) =
        (1 + t1 * t2) * (1 + t1 * t2) - (t2 - t1) * (t2 - t1) := by
      rw [h2_eq]
      simp only [RatQ.sub_mul, RatQ.mul_sub, RatQ.add_mul, RatQ.mul_add, RatQ.mul_one, RatQ.one_mul]
      have c1 : t2 * t1 = t1 * t2 := RatQ.mul_comm t2 t1
      have c2 : t2 * t2 * (t1 * t1) = t1 * t2 * (t1 * t2) := by ac_rfl
      rw [c1, c2]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    have hmul : (zeta t2 * conj (zeta t1)).re * ((1 + t1 * t1) * (1 + t2 * t2)) =
        (zeta u).re * ((1 + t1 * t1) * (1 + t2 * t2)) := by rw [hL, hR, hLR]
    calc (zeta t2 * conj (zeta t1)).re
        = ((zeta t2 * conj (zeta t1)).re * ((1 + t1 * t1) * (1 + t2 * t2))) / ((1 + t1 * t1) * (1 + t2 * t2)) :=
          (RatQ.mul_div_cancel _ _ hDne).symm
      _ = ((zeta u).re * ((1 + t1 * t1) * (1 + t2 * t2))) / ((1 + t1 * t1) * (1 + t2 * t2)) := by rw [hmul]
      _ = (zeta u).re := RatQ.mul_div_cancel _ _ hDne
  · -- Imaginary part
    have hL : (zeta t2 * conj (zeta t1)).im * ((1 + t1 * t1) * (1 + t2 * t2)) =
        (RatQ.ofNat 2 * t2) * (1 - t1 * t1) - (1 - t2 * t2) * (RatQ.ofNat 2 * t1) := by
      simp only [QC.mul_im, QC.conj_re, QC.conj_im, zeta]
      rw [RatQ.mul_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
      rw [RatQ.div_mul_div _ _ _ _ hd2 hd1, RatQ.div_mul_div _ _ _ _ hd2 hd1, ← RatQ.sub_div]
      rw [RatQ.mul_comm (1 + t2 * t2) (1 + t1 * t1), RatQ.div_mul_cancel _ _ hDne]
    have hR : (zeta u).im * ((1 + t1 * t1) * (1 + t2 * t2)) =
        RatQ.ofNat 2 * (t2 - t1) * (1 + t1 * t2) := by
      simp only [zeta]
      rw [← h1u, ← RatQ.mul_assoc, RatQ.div_mul_cancel _ _ hdu]
      have hu1 : u * ((1 + t1 * t2) * (1 + t1 * t2)) = (t2 - t1) * (1 + t1 * t2) := by
        simp only [u]; rw [← RatQ.mul_assoc, RatQ.div_mul_cancel _ _ hd12]
      rw [RatQ.mul_assoc, hu1, ← RatQ.mul_assoc]
    have hLR : (RatQ.ofNat 2 * t2) * (1 - t1 * t1) - (1 - t2 * t2) * (RatQ.ofNat 2 * t1) =
        RatQ.ofNat 2 * (t2 - t1) * (1 + t1 * t2) := by
      simp only [RatQ.mul_sub, RatQ.sub_mul, RatQ.mul_add, RatQ.mul_one, RatQ.one_mul]
      have c1 : RatQ.ofNat 2 * t2 * (t1 * t1) = RatQ.ofNat 2 * t1 * (t1 * t2) := by ac_rfl
      have c2 : t2 * t2 * (RatQ.ofNat 2 * t1) = RatQ.ofNat 2 * t2 * (t1 * t2) := by ac_rfl
      rw [c1, c2]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    have hmul : (zeta t2 * conj (zeta t1)).im * ((1 + t1 * t1) * (1 + t2 * t2)) =
        (zeta u).im * ((1 + t1 * t1) * (1 + t2 * t2)) := by rw [hL, hR, hLR]
    calc (zeta t2 * conj (zeta t1)).im
        = ((zeta t2 * conj (zeta t1)).im * ((1 + t1 * t1) * (1 + t2 * t2))) / ((1 + t1 * t1) * (1 + t2 * t2)) :=
          (RatQ.mul_div_cancel _ _ hDne).symm
      _ = ((zeta u).im * ((1 + t1 * t1) * (1 + t2 * t2))) / ((1 + t1 * t1) * (1 + t2 * t2)) := by rw [hmul]
      _ = (zeta u).im := RatQ.mul_div_cancel _ _ hDne

theorem zeta_sub_one_normSq (t : RatQ) :
    normSq (zeta t - 1) = (RatQ.ofNat 4 * (t * t)) / (1 + t * t) := by
  have hd : 1 + t * t ≠ 0 := (RatQ.one_add_sq_pos t).2.symm
  have hd2 : (1 + t * t) * (1 + t * t) ≠ 0 :=
    (RatQ.mul_pos (RatQ.one_add_sq_pos t) (RatQ.one_add_sq_pos t)).2.symm
  have hre : (zeta t - 1).re = -(RatQ.ofNat 2 * (t * t)) / (1 + t * t) := by
    simp only [QC.sub_re, QC.one_re, zeta]
    have h1 : (1 : RatQ) = (1 + t * t) / (1 + t * t) := (RatQ.div_self _ hd).symm
    calc (1 - t * t) / (1 + t * t) - 1
        = (1 - t * t) / (1 + t * t) - (1 + t * t) / (1 + t * t) := by rw [← h1]
      _ = ((1 - t * t) - (1 + t * t)) / (1 + t * t) := (RatQ.sub_div _ _ _).symm
      _ = -(RatQ.ofNat 2 * (t * t)) / (1 + t * t) := by
        congr 1
        rw [RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
        have hc : (1 : RatQ) + -(1 : RatQ) = 0 := RatQ.add_neg_cancel 1
        calc 1 + -(t * t) + (-(1 : RatQ) + -(t * t))
            = (1 + -(1 : RatQ)) + (-(t * t) + -(t * t)) := by ac_rfl
          _ = -(t * t) + -(t * t) := by rw [hc, RatQ.zero_add]
  have him : (zeta t - 1).im = (RatQ.ofNat 2 * t) / (1 + t * t) := by
    simp only [QC.sub_im, QC.one_im, zeta]
    rw [RatQ.sub_eq_add_neg,
        show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
        RatQ.add_zero]
  unfold normSq
  rw [hre, him, RatQ.div_mul_div _ _ _ _ hd hd, RatQ.div_mul_div _ _ _ _ hd hd, ← RatQ.add_div]
  have h4 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
  have hnum : (-(RatQ.ofNat 2 * (t * t))) * (-(RatQ.ofNat 2 * (t * t))) +
      RatQ.ofNat 2 * t * (RatQ.ofNat 2 * t) = RatQ.ofNat 4 * (t * t) * (1 + t * t) := by
    rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_add, RatQ.mul_one]
    have e1 : RatQ.ofNat 2 * (t * t) * (RatQ.ofNat 2 * (t * t)) =
        RatQ.ofNat 4 * (t * t) * (t * t) := by rw [← h4]; ac_rfl
    have e2 : RatQ.ofNat 2 * t * (RatQ.ofNat 2 * t) = RatQ.ofNat 4 * (t * t) := by
      rw [← h4]; ac_rfl
    rw [e1, e2, RatQ.add_comm]
  rw [hnum, ← RatQ.div_mul_div _ _ _ _ hd hd, RatQ.div_self _ hd, RatQ.mul_one]

theorem zeta_sub_one_normLe {t : RatQ} (ht : 0 ≤ t) :
    NormLe (zeta t - 1) (RatQ.ofNat 2 * t) := by
  refine ⟨RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) ht, ?_⟩
  rw [zeta_sub_one_normSq]
  have h4 : RatQ.ofNat 2 * t * (RatQ.ofNat 2 * t) = RatQ.ofNat 4 * (t * t) := by
    have : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
    rw [← this]; ac_rfl
  rw [h4]
  apply (RatQ.div_le_iff (RatQ.one_add_sq_pos t)).mpr
  have h1 := RatQ.mul_le_mul_of_nonneg_left (RatQ.one_le_one_add_sq t)
    (RatQ.mul_nonneg (RatQ.ofNat_nonneg 4) (RatQ.sq_nonneg t))
  rwa [RatQ.mul_one] at h1

theorem zeta_lipschitz {t1 t2 : RatQ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    NormLe (zeta t2 - zeta t1) (RatQ.ofNat 2 * (t2 - t1)) := by
  have h2 : 0 ≤ t2 := RatQ.le_trans h1 h12
  have hp : 0 < 1 + t1 * t2 :=
    RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by omega : 0 < 1))
      (by have := RatQ.add_le_add_right (RatQ.mul_nonneg h1 h2) 1
          rwa [RatQ.zero_add, RatQ.add_comm] at this)
  have hge1 : (1 : RatQ) ≤ 1 + t1 * t2 := by
    have := RatQ.add_le_add_right (RatQ.mul_nonneg h1 h2) 1
    rwa [RatQ.zero_add, RatQ.add_comm] at this
  have hprod : (zeta t2 - zeta t1) * conj (zeta t1) = zeta ((t2 - t1) / (1 + t1 * t2)) - 1 := by
    rw [QC.sub_mul, zeta_mul_conj hp, QC.mul_conj_self, zeta_normSq]; rfl
  have hns : normSq (zeta t2 - zeta t1) = normSq (zeta ((t2 - t1) / (1 + t1 * t2)) - 1) := by
    have := congrArg QC.normSq hprod
    rw [QC.normSq_mul, QC.normSq_conj, zeta_normSq, RatQ.mul_one] at this
    exact this
  have hu_nn : 0 ≤ (t2 - t1) / (1 + t1 * t2) :=
    RatQ.div_nonneg (RatQ.sub_nonneg.mpr h12) hp
  have hu_le : (t2 - t1) / (1 + t1 * t2) ≤ t2 - t1 := by
    apply (RatQ.div_le_iff hp).mpr
    have := RatQ.mul_le_mul_of_nonneg_left hge1 (RatQ.sub_nonneg.mpr h12)
    rwa [RatQ.mul_one] at this
  have hle := zeta_sub_one_normLe hu_nn
  have hle2 := QC.normLe_mono hle (RatQ.mul_le_mul_of_nonneg_left hu_le (RatQ.ofNat_nonneg 2))
  exact ⟨hle2.1, by rw [hns]; exact hle2.2⟩

theorem zeta_pow_lipschitz {t1 t2 : RatQ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (k : Nat) :
    NormLe (pow (zeta t2) k - pow (zeta t1) k) (RatQ.ofNat (2 * k) * (t2 - t1)) := by
  have h := QC.normLe_pow_sub (zeta_normSq t2) (zeta_normSq t1) (zeta_lipschitz h1 h12) k
  have heq : RatQ.ofNat k * (RatQ.ofNat 2 * (t2 - t1)) = RatQ.ofNat (2 * k) * (t2 - t1) := by
    rw [RatQ.ofNat_mul]; ac_rfl
  rwa [heq] at h

/-- Classical quadrant index of a nonzero point in `QC`:
    `0` = Q0 (`re > 0, im ≥ 0`), `1` = Q1 (`re ≤ 0, im > 0`),
    `2` = Q2 (`re < 0, im ≤ 0`), `3` = Q3 (`re ≥ 0, im < 0`). -/
noncomputable def quad (z : QC) : Nat :=
  open Classical in
  if 0 < z.re ∧ 0 ≤ z.im then 0
  else if z.re ≤ 0 ∧ 0 < z.im then 1
  else if z.re < 0 ∧ z.im ≤ 0 then 2
  else 3

theorem quad_lt_4 (z : QC) : quad z < 4 := by
  unfold quad
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem quad_eq_0 {z : QC} (hr : 0 < z.re) (hi : 0 ≤ z.im) : quad z = 0 := by
  unfold quad; simp only [hr, hi, and_self, ↓reduceIte]

theorem quad_eq_1 {z : QC} (hr : z.re ≤ 0) (hi : 0 < z.im) : quad z = 1 := by
  unfold quad
  have h1 : ¬(0 < z.re ∧ 0 ≤ z.im) := fun h => RatQ.not_le_of_lt h.1 hr
  simp only [h1, hr, hi, and_self, ↓reduceIte]

theorem quad_eq_2 {z : QC} (hr : z.re < 0) (hi : z.im ≤ 0) : quad z = 2 := by
  unfold quad
  have h1 : ¬(0 < z.re ∧ 0 ≤ z.im) := fun h => RatQ.not_le_of_lt (RatQ.lt_trans hr h.1) (RatQ.le_refl _)
  have h2 : ¬(z.re ≤ 0 ∧ 0 < z.im) := fun h => RatQ.not_le_of_lt h.2 hi
  simp only [h1, h2, hr, hi, and_self, ↓reduceIte]

theorem quad_eq_3 {z : QC} (hr : 0 ≤ z.re) (hi : z.im < 0) : quad z = 3 := by
  unfold quad
  have h1 : ¬(0 < z.re ∧ 0 ≤ z.im) := fun h => RatQ.not_le_of_lt hi h.2
  have h2 : ¬(z.re ≤ 0 ∧ 0 < z.im) := fun h => RatQ.not_le_of_lt (RatQ.lt_trans hi h.2) (RatQ.le_refl _)
  have h3 : ¬(z.re < 0 ∧ z.im ≤ 0) := fun h => RatQ.not_le_of_lt h.1 hr
  simp only [h1, h2, h3, ↓reduceIte]

theorem quad_cases {z : QC} (h1 : normSq z = 1) :
    (quad z = 0 ∧ 0 < z.re ∧ 0 ≤ z.im) ∨
    (quad z = 1 ∧ z.re ≤ 0 ∧ 0 < z.im) ∨
    (quad z = 2 ∧ z.re < 0 ∧ z.im ≤ 0) ∨
    (quad z = 3 ∧ 0 ≤ z.re ∧ z.im < 0) := by
  have hne0 : ¬(z.re = 0 ∧ z.im = 0) := by
    intro ⟨hr, hi⟩
    unfold normSq at h1
    rw [hr, hi, RatQ.mul_zero, RatQ.add_zero] at h1
    exact (RatQ.ofNat_ne_zero (by omega : 0 < 1)) h1.symm
  rcases RatQ.le_total 0 z.re with hr0 | hr0 <;> rcases RatQ.le_total 0 z.im with hi0 | hi0
  · by_cases hrz : z.re = 0
    · have hip : 0 < z.im := ⟨hi0, fun heq => hne0 ⟨hrz, heq.symm⟩⟩
      exact Or.inr (Or.inl ⟨quad_eq_1 (hrz ▸ RatQ.le_refl 0) hip, hrz ▸ RatQ.le_refl 0, hip⟩)
    · have hrp : 0 < z.re := ⟨hr0, fun heq => hrz heq.symm⟩
      exact Or.inl ⟨quad_eq_0 hrp hi0, hrp, hi0⟩
  · by_cases hiz : z.im = 0
    · have hrp : 0 < z.re := ⟨hr0, fun heq => hne0 ⟨heq.symm, hiz⟩⟩
      exact Or.inl ⟨quad_eq_0 hrp (hiz ▸ RatQ.le_refl 0), hrp, hiz ▸ RatQ.le_refl 0⟩
    · have hin : z.im < 0 := ⟨hi0, hiz⟩
      exact Or.inr (Or.inr (Or.inr ⟨quad_eq_3 hr0 hin, hr0, hin⟩))
  · by_cases hiz : z.im = 0
    · have hrn : z.re < 0 := ⟨hr0, fun heq => hne0 ⟨heq, hiz⟩⟩
      exact Or.inr (Or.inr (Or.inl ⟨quad_eq_2 hrn (hiz ▸ RatQ.le_refl 0), hrn, hiz ▸ RatQ.le_refl 0⟩))
    · have hip : 0 < z.im := ⟨hi0, fun heq => hiz heq.symm⟩
      exact Or.inr (Or.inl ⟨quad_eq_1 hr0 hip, hr0, hip⟩)
  · by_cases hrz : z.re = 0
    · have hin : z.im < 0 := ⟨hi0, fun heq => hne0 ⟨hrz, heq⟩⟩
      exact Or.inr (Or.inr (Or.inr ⟨quad_eq_3 (hrz ▸ RatQ.le_refl 0) hin, hrz ▸ RatQ.le_refl 0, hin⟩))
    · have hrn : z.re < 0 := ⟨hr0, hrz⟩
      exact Or.inr (Or.inr (Or.inl ⟨quad_eq_2 hrn hi0, hrn, hi0⟩))

/-- Multiplying a norm-1 point `z` by any norm-1 point `w` with `w.re ≥ 0, w.im ≥ 0`
    advances `quad` by `0` or `1` modulo 4. -/
theorem quad_mul_Q0 {z w : QC} (hz : normSq z = 1) (hw : normSq w = 1)
    (hwr : 0 ≤ w.re) (hwi : 0 ≤ w.im) :
    (quad (z * w) + 4 - quad z) % 4 ≤ 1 := by
  have hzw : normSq (z * w) = 1 := by rw [QC.normSq_mul, hz, hw, RatQ.mul_one]
  have hne : ¬(w.re = 0 ∧ w.im = 0) := by
    intro ⟨h1, h2⟩; unfold normSq at hw; rw [h1, h2, RatQ.mul_zero, RatQ.add_zero] at hw
    exact (RatQ.ofNat_ne_zero (by omega : 0 < 1)) hw.symm
  -- Helper: if `a > 0, b ≥ 0, c ≥ 0, d ≥ 0, (c,d) ≠ (0,0)` then `a*c + b*d` or `a*d + b*c`
  rcases quad_cases hz with ⟨hq, hr, hi⟩ | ⟨hq, hr, hi⟩ | ⟨hq, hr, hi⟩ | ⟨hq, hr, hi⟩
  · -- z in Q0 (hr : 0 < z.re, hi : 0 ≤ z.im) => (z*w).im ≥ 0, and if (z*w).im = 0 then (z*w).re > 0
    have him : 0 ≤ (z * w).im := by
      have h1 := RatQ.mul_nonneg hr.1 hwi
      have h2 := RatQ.mul_nonneg hi hwr
      have := RatQ.add_le_add h1 h2; rwa [RatQ.add_zero] at this
    rcases quad_cases hzw with ⟨hq', _, _⟩ | ⟨hq', _, _⟩ | ⟨hq', _, hi'⟩ | ⟨hq', _, hi'⟩
    · rw [hq, hq']; decide
    · rw [hq, hq']; decide
    · exfalso
      have hiz : (z * w).im = 0 := RatQ.le_antisymm hi' him
      -- `z.re * w.im = 0` and `z.im * w.re = 0`, so `w.im = 0`, hence `w.re > 0`, so `(z*w).re = z.re*w.re > 0`!
      have hwim0 : w.im = 0 := by
        apply Classical.byContradiction; intro hne_i
        have hpos : 0 < z.re * w.im := RatQ.mul_pos hr ⟨hwi, fun h => hne_i h.symm⟩
        have hge : 0 < (z * w).im := by
          have := RatQ.add_le_add (RatQ.le_refl (z.re * w.im)) (RatQ.mul_nonneg hi hwr)
          rw [RatQ.add_zero] at this
          exact RatQ.lt_of_lt_of_le hpos this
        exact hge.2 hiz.symm
      have hwrp : 0 < w.re := ⟨hwr, fun h => hne ⟨h.symm, hwim0⟩⟩
      have hrep : 0 < (z * w).re := by
        change 0 < z.re * w.re - z.im * w.im
        rw [hwim0, RatQ.mul_zero, RatQ.sub_eq_add_neg,
            show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
            RatQ.add_zero]
        exact RatQ.mul_pos hr hwrp
      have hneg := (quad_cases hzw).resolve_left (fun h => by omega) |>.resolve_left (fun h => by omega) |>.resolve_right (fun h => by omega)
      exact RatQ.not_le_of_lt (RatQ.lt_trans hneg.2.1 hrep) (RatQ.le_refl _)
    · exact absurd him (RatQ.not_le_of_lt hi')
  · -- z in Q1 (hr : z.re ≤ 0, hi : 0 < z.im) => (z*w).re ≤ 0, and if (z*w).re = 0 then (z*w).im > 0
    have hre : (z * w).re ≤ 0 := by
      have h1 : z.re * w.re ≤ 0 := by
        have := RatQ.mul_le_mul_of_nonneg_right hr hwr; rwa [RatQ.zero_mul] at this
      have h2 : 0 ≤ z.im * w.im := RatQ.mul_nonneg hi.1 hwi
      have h3 := RatQ.neg_le_neg h2
      rw [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at h3
      have := RatQ.add_le_add h1 h3; rwa [RatQ.add_zero, ← RatQ.sub_eq_add_neg] at this
    rcases quad_cases hzw with ⟨hq', hr', _⟩ | ⟨hq', _, _⟩ | ⟨hq', _, _⟩ | ⟨hq', hr', hi'⟩
    · exact absurd hre (RatQ.not_le_of_lt hr')
    · rw [hq, hq']; decide
    · rw [hq, hq']; decide
    · exfalso
      have hrez : (z * w).re = 0 := RatQ.le_antisymm hre hr'
      have hwim0 : w.im = 0 := by
        apply Classical.byContradiction; intro hne_i
        have hpos : 0 < z.im * w.im := RatQ.mul_pos hi ⟨hwi, fun h => hne_i h.symm⟩
        have h1 : z.re * w.re ≤ 0 := by
          have := RatQ.mul_le_mul_of_nonneg_right hr hwr; rwa [RatQ.zero_mul] at this
        have hlt : (z * w).re < 0 := by
          change z.re * w.re - z.im * w.im < 0
          have := RatQ.add_le_add_right h1 (-(z.im * w.im))
          rw [RatQ.zero_add, ← RatQ.sub_eq_add_neg] at this
          have hlt0 : -(z.im * w.im) < 0 := by
            apply RatQ.sub_pos.mp
            rw [RatQ.sub_eq_add_neg, RatQ.neg_neg, RatQ.zero_add]; exact hpos
          exact RatQ.lt_of_le_of_lt this hlt0
        exact hlt.2 hrez
      have hwrp : 0 < w.re := ⟨hwr, fun h => hne ⟨h.symm, hwim0⟩⟩
      have himp : 0 < (z * w).im := by
        change 0 < z.re * w.im + z.im * w.re
        rw [hwim0, RatQ.mul_zero, RatQ.zero_add]
        exact RatQ.mul_pos hi hwrp
      exact RatQ.not_le_of_lt (RatQ.lt_trans hi' himp) (RatQ.le_refl _)
  · -- z in Q2 (hr : z.re < 0, hi : z.im ≤ 0) => (z*w).im ≤ 0
    have him : (z * w).im ≤ 0 := by
      have h1 : z.re * w.im ≤ 0 := by
        have := RatQ.mul_le_mul_of_nonneg_right hr.1 hwi; rwa [RatQ.zero_mul] at this
      have h2 : z.im * w.re ≤ 0 := by
        have := RatQ.mul_le_mul_of_nonneg_right hi hwr; rwa [RatQ.zero_mul] at this
      have := RatQ.add_le_add h1 h2; rwa [RatQ.add_zero] at this
    rcases quad_cases hzw with ⟨hq', hr', hi'⟩ | ⟨hq', _, hi'⟩ | ⟨hq', _, _⟩ | ⟨hq', _, _⟩
    · exfalso
      have hiz : (z * w).im = 0 := RatQ.le_antisymm him hi'
      have hwim0 : w.im = 0 := by
        apply Classical.byContradiction; intro hne_i
        have hpos : 0 < (-z.re) * w.im := RatQ.mul_pos
          (by have hp := RatQ.sub_pos.mpr hr; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at hp)
          ⟨hwi, fun h => hne_i h.symm⟩
        have hlt : z.re * w.im < 0 := by
          apply RatQ.sub_pos.mp
          rw [RatQ.sub_eq_add_neg, RatQ.zero_add, ← RatQ.neg_mul]; exact hpos
        have h2 : z.im * w.re ≤ 0 := by
          have := RatQ.mul_le_mul_of_nonneg_right hi hwr; rwa [RatQ.zero_mul] at this
        have htot : (z * w).im < 0 := by
          change z.re * w.im + z.im * w.re < 0
          have := RatQ.add_le_add_right h2 (z.re * w.im)
          rw [RatQ.zero_add, RatQ.add_comm] at this
          exact RatQ.lt_of_le_of_lt this hlt
        exact htot.2 hiz
      have hwrp : 0 < w.re := ⟨hwr, fun h => hne ⟨h.symm, hwim0⟩⟩
      have hren : (z * w).re < 0 := by
        change z.re * w.re - z.im * w.im < 0
        rw [hwim0, RatQ.mul_zero, RatQ.sub_eq_add_neg,
            show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
            RatQ.add_zero]
        have hp : 0 < (-z.re) * w.re := RatQ.mul_pos
          (by have := RatQ.sub_pos.mpr hr; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at this) hwrp
        apply RatQ.sub_pos.mp
        rw [RatQ.sub_eq_add_neg, RatQ.zero_add, ← RatQ.neg_mul]; exact hp
      exact RatQ.not_le_of_lt (RatQ.lt_trans hren hr') (RatQ.le_refl _)
    · exact absurd him (RatQ.not_le_of_lt hi')
    · rw [hq, hq']; decide
    · rw [hq, hq']; decide
  · -- z in Q3 (hr : 0 ≤ z.re, hi : z.im < 0) => (z*w).re ≥ 0
    have hre : 0 ≤ (z * w).re := by
      have h1 : 0 ≤ z.re * w.re := RatQ.mul_nonneg hr hwr
      have h2 : 0 ≤ (-z.im) * w.im := RatQ.mul_nonneg
        (by have := RatQ.sub_pos.mpr hi; rw [RatQ.sub_eq_add_neg, RatQ.zero_add] at this; exact this.1) hwi
      rw [RatQ.neg_mul] at h2
      have := RatQ.add_le_add h1 h2; rwa [RatQ.add_zero, ← RatQ.sub_eq_add_neg] at this
    rcases quad_cases hzw with ⟨hq', _, _⟩ | ⟨hq', hr', hi'⟩ | ⟨hq', hr', _⟩ | ⟨hq', _, _⟩
    · rw [hq, hq']; decide
    · exfalso
      have hrez : (z * w).re = 0 := RatQ.le_antisymm hr' hre
      have hwim0 : w.im = 0 := by
        apply Classical.byContradiction; intro hne_i
        have hpos : 0 < (-z.im) * w.im := RatQ.mul_pos
          (by have := RatQ.sub_pos.mpr hi; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at this)
          ⟨hwi, fun h => hne_i h.symm⟩
        have h1 : 0 ≤ z.re * w.re := RatQ.mul_nonneg hr hwr
        have htot : 0 < (z * w).re := by
          change 0 < z.re * w.re - z.im * w.im
          rw [RatQ.sub_eq_add_neg, ← RatQ.neg_mul]
          have := RatQ.add_le_add_right h1 ((-z.im) * w.im)
          rw [RatQ.zero_add] at this
          exact RatQ.lt_of_lt_of_le hpos this
        exact htot.2 hrez.symm
      have hwrp : 0 < w.re := ⟨hwr, fun h => hne ⟨h.symm, hwim0⟩⟩
      have himn : (z * w).im < 0 := by
        change z.re * w.im + z.im * w.re < 0
        rw [hwim0, RatQ.mul_zero, RatQ.zero_add]
        have hp : 0 < (-z.im) * w.re := RatQ.mul_pos
          (by have := RatQ.sub_pos.mpr hi; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at this) hwrp
        apply RatQ.sub_pos.mp
        rw [RatQ.sub_eq_add_neg, RatQ.zero_add, ← RatQ.neg_mul]; exact hp
      exact RatQ.not_le_of_lt (RatQ.lt_trans himn hi') (RatQ.le_refl _)
    · exact absurd hre (RatQ.not_le_of_lt hr')
    · rw [hq, hq']; decide

/-- Cumulative quadrant winding count of `ζ(t)^0, ζ(t)^1, …, ζ(t)^N`. -/
noncomputable def winding (t : RatQ) : Nat → Nat
  | 0 => 0
  | k + 1 => winding t k + (quad (pow (zeta t) (k + 1)) + 4 - quad (pow (zeta t) k)) % 4

theorem winding_mod_4 (t : RatQ) (k : Nat) :
    winding t k % 4 = quad (pow (zeta t) k) := by
  induction k with
  | zero =>
    simp only [winding, pow]
    have hq0 : quad (1 : QC) = 0 := quad_eq_0 (RatQ.ofNat_pos (by omega : 0 < 1)) (RatQ.le_refl 0)
    rw [hq0]
  | succ r ih =>
    simp only [winding]
    have h1 := quad_lt_4 (pow (zeta t) r)
    have h2 := quad_lt_4 (pow (zeta t) (r + 1))
    omega

theorem winding_step_le_one {t : RatQ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : Nat) :
    winding t (k + 1) ≤ winding t k + 1 := by
  simp only [winding]
  have hwr : 0 ≤ (zeta t).re := by
    simp only [zeta]
    apply RatQ.div_nonneg _ (RatQ.one_add_sq_pos t)
    apply RatQ.sub_nonneg.mpr
    have := RatQ.mul_le_mul_of_nonneg_right ht1 ht0
    rw [RatQ.one_mul] at this
    exact RatQ.le_trans this ht1
  have hwi : 0 ≤ (zeta t).im := by
    simp only [zeta]
    exact RatQ.div_nonneg (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) ht0) (RatQ.one_add_sq_pos t)
  have hq := quad_mul_Q0 (QC.normSq_pow_one (zeta_normSq t) k) (zeta_normSq t) hwr hwi
  exact Nat.add_le_add_left hq _

theorem winding_mono_step (t : RatQ) (k : Nat) : winding t k ≤ winding t (k + 1) := by
  simp only [winding]; omega

theorem winding_mono_k (t : RatQ) {a b : Nat} (hab : a ≤ b) : winding t a ≤ winding t b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (winding_mono_step t _)

theorem winding_zero (N : Nat) : winding 0 N = 0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [winding, ih, zeta_zero]
    have hp : ∀ r, pow (1 : QC) r = 1 := fun r => by
      induction r with
      | zero => rfl
      | succ s hs => simp only [pow, hs, QC.mul_one]
    rw [hp (k + 1), hp k]; omega

/-- At `t = 1/2`, `ζ(1/2) = (3/5, 4/5)` advances past 4 quadrants within 8 steps (`8 * 53.1° > 360°`). -/
theorem winding_half_ge_4 : 4 ≤ winding (1 / RatQ.ofNat 2) 8 := by
  let z := zeta (1 / RatQ.ofNat 2)
  have hz : z = ⟨RatQ.ofInt 3 / RatQ.ofNat 5, RatQ.ofInt 4 / RatQ.ofNat 5⟩ := by
    apply QC.ext <;> simp only [z, zeta]
    · apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawAdd RatQ.rawNeg RatQ.rawInv; decide
    · apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawAdd RatQ.rawInv; decide
  have hpow_int : ∀ (k : Nat) (x y : Int) (d : Nat) (hd : 0 < d),
      pow z k = ⟨RatQ.ofInt x / RatQ.ofNat d, RatQ.ofInt y / RatQ.ofNat d⟩ →
      pow z (k + 1) = ⟨RatQ.ofInt (3 * x - 4 * y) / RatQ.ofNat (5 * d),
                       RatQ.ofInt (4 * x + 3 * y) / RatQ.ofNat (5 * d)⟩ := by
    intro k x y d hd hpk
    rw [pow, hpk, hz]
    have hd_ne : RatQ.ofNat d ≠ 0 := RatQ.ofNat_ne_zero hd
    have h5_ne : RatQ.ofNat 5 ≠ 0 := RatQ.ofNat_ne_zero (by omega : 0 < 5)
    have h5d : RatQ.ofNat (5 * d) = RatQ.ofNat d * RatQ.ofNat 5 := by
      rw [RatQ.ofNat_mul, RatQ.mul_comm]
    apply QC.ext <;> simp only [QC.mul_re, QC.mul_im]
    · rw [RatQ.div_mul_div _ _ _ _ hd_ne h5_ne, RatQ.div_mul_div _ _ _ _ hd_ne h5_ne,
          ← RatQ.sub_div, h5d]
      congr 1
      change RatQ.ofInt x * RatQ.ofInt 3 - RatQ.ofInt y * RatQ.ofInt 4 = RatQ.ofInt (3 * x - 4 * y)
      rw [← RatQ.ofInt_mul, ← RatQ.ofInt_mul]
      apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawNeg; simp; omega
    · rw [RatQ.div_mul_div _ _ _ _ hd_ne h5_ne, RatQ.div_mul_div _ _ _ _ hd_ne h5_ne,
          ← RatQ.add_div, h5d]
      congr 1
      change RatQ.ofInt x * RatQ.ofInt 4 + RatQ.ofInt y * RatQ.ofInt 3 = RatQ.ofInt (4 * x + 3 * y)
      rw [← RatQ.ofInt_mul, ← RatQ.ofInt_mul, ← RatQ.ofInt_add]
      congr 1; omega
  have hp0 : pow z 0 = ⟨RatQ.ofInt 1 / RatQ.ofNat 1, RatQ.ofInt 0 / RatQ.ofNat 1⟩ := by
    apply QC.ext <;> simp only [pow, QC.one_re, QC.one_im]
    · exact (RatQ.div_self 1 (RatQ.ofNat_ne_zero (by omega : 0 < 1))).symm
    · change (0 : RatQ) = 0 * (1 : RatQ).inv; rw [RatQ.zero_mul]
  have hp1 : pow z 1 = ⟨RatQ.ofInt 3 / RatQ.ofNat 5, RatQ.ofInt 4 / RatQ.ofNat 5⟩ :=
    hpow_int 0 1 0 1 (by omega) hp0
  have hp2 : pow z 2 = ⟨RatQ.ofInt (-7) / RatQ.ofNat 25, RatQ.ofInt 24 / RatQ.ofNat 25⟩ :=
    hpow_int 1 3 4 5 (by omega) hp1
  have hp3 : pow z 3 = ⟨RatQ.ofInt (-117) / RatQ.ofNat 125, RatQ.ofInt 44 / RatQ.ofNat 125⟩ :=
    hpow_int 2 (-7) 24 25 (by omega) hp2
  have hp4 : pow z 4 = ⟨RatQ.ofInt (-527) / RatQ.ofNat 625, RatQ.ofInt (-336) / RatQ.ofNat 625⟩ :=
    hpow_int 3 (-117) 44 125 (by omega) hp3
  have hp5 : pow z 5 = ⟨RatQ.ofInt (-237) / RatQ.ofNat 3125, RatQ.ofInt (-3116) / RatQ.ofNat 3125⟩ :=
    hpow_int 4 (-527) (-336) 625 (by omega) hp4
  have hp6 : pow z 6 = ⟨RatQ.ofInt 11753 / RatQ.ofNat 15625, RatQ.ofInt (-10296) / RatQ.ofNat 15625⟩ :=
    hpow_int 5 (-237) (-3116) 3125 (by omega) hp5
  have hp7 : pow z 7 = ⟨RatQ.ofInt 76443 / RatQ.ofNat 78125, RatQ.ofInt 16124 / RatQ.ofNat 78125⟩ :=
    hpow_int 6 11753 (-10296) 15625 (by omega) hp6
  have hdiv_pos : ∀ (x : Int) (d : Nat), 0 < x → 0 < d → (0 : RatQ) < RatQ.ofInt x / RatQ.ofNat d :=
    fun x d hx hd => RatQ.div_pos ((RatQ.ofInt_lt_iff 0 x).mpr hx) (RatQ.ofNat_pos hd)
  have hdiv_neg : ∀ (x : Int) (d : Nat), x < 0 → 0 < d → RatQ.ofInt x / RatQ.ofNat d < 0 := by
    intro x d hx hd
    apply RatQ.sub_pos.mp
    have h0 : (0 : RatQ) - RatQ.ofInt x / RatQ.ofNat d = RatQ.ofInt (-x) / RatQ.ofNat d := by
      rw [RatQ.sub_eq_add_neg, RatQ.zero_add]
      change -(RatQ.ofInt x * (RatQ.ofNat d).inv) = RatQ.ofInt (-x) * (RatQ.ofNat d).inv
      rw [← RatQ.neg_mul]; congr 1
    rw [h0]; exact hdiv_pos (-x) d (by omega) hd
  have hq0 : quad (pow z 0) = 0 := quad_eq_0 (RatQ.ofNat_pos (by omega : 0 < 1)) (RatQ.le_refl 0)
  have hq1 : quad (pow z 1) = 0 := by
    rw [hp1]; exact quad_eq_0 (hdiv_pos _ _ (by omega) (by omega)) (hdiv_pos _ _ (by omega) (by omega)).1
  have hq2 : quad (pow z 2) = 1 := by
    rw [hp2]; exact quad_eq_1 (hdiv_neg _ _ (by omega) (by omega)).1 (hdiv_pos _ _ (by omega) (by omega))
  have hq3 : quad (pow z 3) = 1 := by
    rw [hp3]; exact quad_eq_1 (hdiv_neg _ _ (by omega) (by omega)).1 (hdiv_pos _ _ (by omega) (by omega))
  have hq4 : quad (pow z 4) = 2 := by
    rw [hp4]; exact quad_eq_2 (hdiv_neg _ _ (by omega) (by omega)) (hdiv_neg _ _ (by omega) (by omega)).1
  have hq5 : quad (pow z 5) = 2 := by
    rw [hp5]; exact quad_eq_2 (hdiv_neg _ _ (by omega) (by omega)) (hdiv_neg _ _ (by omega) (by omega)).1
  have hq6 : quad (pow z 6) = 3 := by
    rw [hp6]; exact quad_eq_3 (hdiv_pos _ _ (by omega) (by omega)).1 (hdiv_neg _ _ (by omega) (by omega))
  have hq7 : quad (pow z 7) = 0 := by
    rw [hp7]; exact quad_eq_0 (hdiv_pos _ _ (by omega) (by omega)) (hdiv_pos _ _ (by omega) (by omega)).1
  have hw7 : winding (1 / RatQ.ofNat 2) 7 = 4 := by
    simp only [winding]
    change 0 + (quad (pow z 1) + 4 - quad (pow z 0)) % 4 +
      (quad (pow z 2) + 4 - quad (pow z 1)) % 4 +
      (quad (pow z 3) + 4 - quad (pow z 2)) % 4 +
      (quad (pow z 4) + 4 - quad (pow z 3)) % 4 +
      (quad (pow z 5) + 4 - quad (pow z 4)) % 4 +
      (quad (pow z 6) + 4 - quad (pow z 5)) % 4 +
      (quad (pow z 7) + 4 - quad (pow z 6)) % 4 = 4
    rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
  have hw8 : winding (1 / RatQ.ofNat 2) 7 ≤ winding (1 / RatQ.ofNat 2) 8 :=
    winding_mono_step (1 / RatQ.ofNat 2) 7
  omega

/-- Small-step monotonicity of `winding`: if `0 ≤ t1 ≤ t2 ≤ 1` and `2 * N * (t2 - t1) ≤ 1/2`,
    then `winding t1 j ≤ winding t2 j ≤ winding t1 j + 1` for every `j ≤ N`. -/
theorem winding_small_step {t1 t2 : RatQ} {N : Nat}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ 1)
    (hsmall : RatQ.ofNat (2 * N) * (t2 - t1) ≤ 1 / RatQ.ofNat 2) :
    ∀ j ≤ N, winding t1 j ≤ winding t2 j ∧ winding t2 j ≤ winding t1 j + 1 := by
  have hpos12 : 0 < 1 + t1 * t2 :=
    RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by omega : 0 < 1))
      (by have := RatQ.add_le_add_right (RatQ.mul_nonneg h1 (RatQ.le_trans h1 h12)) 1
          rwa [RatQ.zero_add, RatQ.add_comm] at this)
  let u := (t2 - t1) / (1 + t1 * t2)
  have hu0 : 0 ≤ u := RatQ.div_nonneg (RatQ.sub_nonneg.mpr h12) hpos12
  have hu1 : u ≤ 1 := by
    apply (RatQ.div_le_iff hpos12).mpr
    rw [RatQ.one_mul]
    have h1' : t2 - t1 ≤ 1 := by
      have := RatQ.add_le_add h2 (RatQ.neg_le_neg h1)
      rw [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero, ← RatQ.sub_eq_add_neg] at this
      exact this
    have h2' : (1 : RatQ) ≤ 1 + t1 * t2 := by
      have := RatQ.add_le_add_right (RatQ.mul_nonneg h1 (RatQ.le_trans h1 h12)) 1
      rwa [RatQ.zero_add, RatQ.add_comm] at this
    exact RatQ.le_trans h1' h2'
  have hfac : ∀ j : Nat, pow (zeta t2) j = pow (zeta t1) j * pow (zeta u) j := by
    intro j
    have hbase : zeta t2 = zeta t1 * zeta u := by
      calc zeta t2 = zeta t2 * (conj (zeta t1) * zeta t1) := by
            rw [QC.mul_comm (conj _), QC.mul_conj_self, zeta_normSq]; exact (QC.mul_one _).symm
        _ = (zeta t2 * conj (zeta t1)) * zeta t1 := (QC.mul_assoc _ _ _).symm
        _ = zeta u * zeta t1 := by rw [zeta_mul_conj hpos12]
        _ = zeta t1 * zeta u := QC.mul_comm _ _
    induction j with
    | zero => simp [pow, QC.mul_one]
    | succ r ih =>
      rw [pow, ih, hbase, pow, pow]; ac_rfl
  -- Show `pow (zeta u) j` stays in Q0 (`re > 0, im ≥ 0`) for all `j ≤ N`:
  have hzu_Q0 : ∀ j ≤ N, 0 < (pow (zeta u) j).re ∧ 0 ≤ (pow (zeta u) j).im := by
    intro j hj
    induction j with
    | zero => exact ⟨RatQ.ofNat_pos (by omega : 0 < 1), RatQ.le_refl 0⟩
    | succ r ih =>
      obtain ⟨hrr, hri⟩ := ih (by omega)
      have hur : 0 ≤ (zeta u).re := by
        simp only [zeta]
        apply RatQ.div_nonneg _ (RatQ.one_add_sq_pos u)
        apply RatQ.sub_nonneg.mpr
        have := RatQ.mul_le_mul_of_nonneg_right hu1 hu0
        rw [RatQ.one_mul] at this; exact RatQ.le_trans this hu1
      have hui : 0 ≤ (zeta u).im := by
        simp only [zeta]
        exact RatQ.div_nonneg (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hu0) (RatQ.one_add_sq_pos u)
      have him_nn : 0 ≤ (pow (zeta u) (r + 1)).im := by
        change 0 ≤ (pow (zeta u) r).re * (zeta u).im + (pow (zeta u) r).im * (zeta u).re
        have := RatQ.add_le_add (RatQ.mul_nonneg hrr.1 hui) (RatQ.mul_nonneg hri hur)
        rwa [RatQ.add_zero] at this
      -- From `NormLe (pow (zeta t2) (r+1) - pow (zeta t1) (r+1)) (1/2)`, we get `NormLe (pow (zeta u) (r+1) - 1) (1/2)`:
      have hlip := zeta_pow_lipschitz h1 h12 (r + 1)
      have hsub_le : RatQ.ofNat (2 * (r + 1)) * (t2 - t1) ≤ 1 / RatQ.ofNat 2 := by
        have hleN : RatQ.ofNat (2 * (r + 1)) ≤ RatQ.ofNat (2 * N) :=
          (RatQ.ofNat_le_iff _ _).mpr (by omega)
        exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hleN (RatQ.sub_nonneg.mpr h12)) hsmall
      have hlip' := QC.normLe_mono hlip hsub_le
      have hns_eq : normSq (pow (zeta u) (r + 1) - 1) =
          normSq (pow (zeta t2) (r + 1) - pow (zeta t1) (r + 1)) := by
        rw [hfac (r + 1)]
        have hf : pow (zeta t1) (r + 1) * pow (zeta u) (r + 1) - pow (zeta t1) (r + 1) =
            pow (zeta t1) (r + 1) * (pow (zeta u) (r + 1) - 1) := by
          rw [QC.mul_sub, QC.mul_one]
        rw [hf, QC.normSq_mul, QC.normSq_pow_one (zeta_normSq t1) (r + 1), RatQ.one_mul]
      have hnl : NormLe (pow (zeta u) (r + 1) - 1) (1 / RatQ.ofNat 2) :=
        ⟨hlip'.1, by rw [hns_eq]; exact hlip'.2⟩
      have hreb := (QC.normLe_re_bounds hnl).1
      -- `-(1/2) ≤ re - 1`, so `1/2 ≤ re`, hence `0 < re`!
      have hhalf_pos : (0 : RatQ) < 1 / RatQ.ofNat 2 :=
        RatQ.div_pos (RatQ.ofNat_pos (by omega : 0 < 1)) (RatQ.ofNat_pos (by omega : 0 < 2))
      have hre_ge : 1 / RatQ.ofNat 2 ≤ (pow (zeta u) (r + 1)).re := by
        have h1' := RatQ.add_le_add_right hreb 1
        change -(1 / RatQ.ofNat 2) + 1 ≤ ((pow (zeta u) (r + 1)).re - 1) + 1 at h1'
        rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-(1 : RatQ)) 1,
            RatQ.add_neg_cancel, RatQ.add_zero] at h1'
        have hhalf : -(1 / RatQ.ofNat 2) + 1 = 1 / RatQ.ofNat 2 := by
          apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawNeg RatQ.rawMul RatQ.rawInv; decide
        rwa [hhalf] at h1'
      exact ⟨RatQ.lt_of_lt_of_le hhalf_pos hre_ge, him_nn⟩
  intro j hj
  induction j with
  | zero => simp [winding]
  | succ r ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hq_shift : (quad (pow (zeta t2) (r + 1)) + 4 - quad (pow (zeta t1) (r + 1))) % 4 ≤ 1 := by
      rw [hfac (r + 1)]
      obtain ⟨hpr, hpi⟩ := hzu_Q0 (r + 1) hj
      exact quad_mul_Q0 (QC.normSq_pow_one (zeta_normSq t1) (r + 1))
        (QC.normSq_pow_one (zeta_normSq u) (r + 1)) hpr.1 hpi
    have hs1 := winding_step_le_one h1 (RatQ.le_trans h12 h2) r
    have hs2 := winding_step_le_one (RatQ.le_trans h1 h12) h2 r
    have hm1 := winding_mono_step t1 r
    have hm2 := winding_mono_step t2 r
    have hmod1 := winding_mod_4 t1 (r + 1)
    have hmod2 := winding_mod_4 t2 (r + 1)
    omega

/-- Discrete IVT on `k ∈ {0, …, L}`: finds `k*` with `winding (k*/L) N = 4` and `winding ((k*-1)/L) N = 3`. -/
private theorem exists_first_ge_4 (f : Nat → Nat) (L : Nat) (h0 : f 0 = 0) (hL : 4 ≤ f L) :
    ∃ k, 1 ≤ k ∧ k ≤ L ∧ f (k - 1) < 4 ∧ 4 ≤ f k := by
  induction L with
  | zero => omega
  | succ r ih =>
    by_cases hr : 4 ≤ f r
    · obtain ⟨k, hk1, hkr, hlt, hge⟩ := ih hr
      exact ⟨k, hk1, by omega, hlt, hge⟩
    · exact ⟨r + 1, by omega, Nat.le_refl _, by simpa using Nat.lt_of_not_ge hr, hL⟩

/-- Crossing bound on the unit circle: if `z1` is in Q3 (`re ≥ 0, im < 0`) and `z2` is in Q0
    (`re > 0, im ≥ 0`) with `|z1| = |z2| = 1`, then `|z2 - 1| ≤ 2 |z2 - z1|`. -/
theorem unit_crossing_bound {z1 z2 : QC} {δ : RatQ}
    (_h1 : normSq z1 = 1) (h2 : normSq z2 = 1)
    (hz1_i : z1.im < 0) (hz2_r : 0 < z2.re) (hz2_i : 0 ≤ z2.im)
    (hdiff : NormLe (z2 - z1) δ) :
    NormLe (z2 - 1) (RatQ.ofNat 2 * δ) := by
  refine ⟨RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hdiff.1, ?_⟩
  -- `|z2 - 1|^2 = (1 - x2)^2 + y2^2 = 2(1 - x2) = 2 y2^2 / (1 + x2) ≤ 2 y2^2 ≤ 2(y2 - y1)^2 ≤ 2|z2 - z1|^2 ≤ 4 δ^2`!
  have h1mx : (1 - z2.re) * (1 + z2.re) = z2.im * z2.im := by
    have hns : z2.re * z2.re + z2.im * z2.im = 1 := h2
    rw [RatQ.sub_mul, RatQ.one_mul, RatQ.mul_add, RatQ.mul_one]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
    have hc : z2.re + -z2.re = 0 := RatQ.add_neg_cancel z2.re
    have hsub : 1 + -(z2.re * z2.re) = z2.im * z2.im := by
      rw [← hns]; let A := z2.re * z2.re
      have ha : A + -A = 0 := RatQ.add_neg_cancel A
      calc A + z2.im * z2.im + -A = z2.im * z2.im + (A + -A) := by ac_rfl
        _ = z2.im * z2.im := by rw [ha, RatQ.add_zero]
    calc 1 + z2.re + (-z2.re + -(z2.re * z2.re))
        = (1 + -(z2.re * z2.re)) + (z2.re + -z2.re) := by ac_rfl
      _ = z2.im * z2.im := by rw [hsub, hc, RatQ.add_zero]
  have h1mx_nn : 0 ≤ 1 - z2.re := by
    apply RatQ.sub_nonneg.mpr
    exact (RatQ.abs_le_of_sq_le (RatQ.ofNat_nonneg 1) (by
      have := RatQ.sq_nonneg z2.im
      have h0 : z2.re * z2.re ≤ normSq z2 := by
        unfold normSq; have := RatQ.add_le_add_right this (z2.re * z2.re)
        rwa [RatQ.zero_add, RatQ.add_comm] at this
      rw [h2] at h0; rw [RatQ.ofNat_one, RatQ.mul_one]; exact h0)).2
  have h1px_ge1 : (1 : RatQ) ≤ 1 + z2.re := by
    have := RatQ.add_le_add_right hz2_r.1 1; rwa [RatQ.zero_add, RatQ.add_comm] at this
  have h1mx_le_y2 : 1 - z2.re ≤ z2.im * z2.im := by
    have h := RatQ.mul_le_mul_of_nonneg_left h1px_ge1 h1mx_nn
    rwa [RatQ.mul_one, h1mx] at h
  have hns_z2 : normSq (z2 - 1) = (1 - z2.re) + (1 - z2.re) := by
    unfold normSq; simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
    have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
    rw [RatQ.sub_eq_add_neg z2.im 0, h0, RatQ.add_zero]
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_one, RatQ.one_mul]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    have hns : z2.re * z2.re + z2.im * z2.im = 1 := h2
    calc z2.re * z2.re + -z2.re + (-z2.re + 1) + z2.im * z2.im
        = (z2.re * z2.re + z2.im * z2.im) + 1 + -z2.re + -z2.re := by ac_rfl
      _ = 1 + -z2.re + (1 + -z2.re) := by rw [hns]; ac_rfl
  have hy2_le_dy : z2.im ≤ z2.im - z1.im := by
    have hp : 0 < -z1.im := by
      have := RatQ.sub_pos.mpr hz1_i; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at this
    have := RatQ.add_le_add_right hp.1 z2.im
    rwa [RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg] at this
  have hdy_sq : z2.im * z2.im ≤ (z2.im - z1.im) * (z2.im - z1.im) :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hy2_le_dy hz2_i)
      (RatQ.mul_le_mul_of_nonneg_right hy2_le_dy (RatQ.le_trans hz2_i hy2_le_dy))
  have hdy_ns : (z2.im - z1.im) * (z2.im - z1.im) ≤ normSq (z2 - z1) := by
    unfold normSq; simp only [QC.sub_re, QC.sub_im]
    have := RatQ.add_le_add_right (RatQ.sq_nonneg (z2.re - z1.re)) ((z2.im - z1.im) * (z2.im - z1.im))
    rwa [RatQ.zero_add] at this
  have h1_le : normSq (z2 - 1) ≤ RatQ.ofNat 2 * (δ * δ) := by
    rw [hns_z2, RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
    have hstep := RatQ.le_trans h1mx_le_y2 (RatQ.le_trans hdy_sq (RatQ.le_trans hdy_ns hdiff.2))
    exact RatQ.add_le_add hstep hstep
  have h2_le_4 : RatQ.ofNat 2 * (δ * δ) ≤ (RatQ.ofNat 2 * δ) * (RatQ.ofNat 2 * δ) := by
    have h4 : (RatQ.ofNat 2 * δ) * (RatQ.ofNat 2 * δ) = RatQ.ofNat 4 * (δ * δ) := by
      have : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
      rw [← this]; ac_rfl
    rw [h4]
    exact RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff 2 4).mpr (by omega)) (RatQ.sq_nonneg δ)
  exact RatQ.le_trans h1_le h2_le_4

/-- **MAIN PYTHAGOREAN ROOT-OF-UNITY EXISTENCE THEOREM (ZERO `Real`, ZERO `π`, ZERO `sin`/`cos`!).**
    For every `M ≥ 8` and `L ≥ 100 * M * M`, there exists `ζ ∈ QC` with:
    1. `normSq ζ = 1`
    2. `NormLe (pow ζ M - 1) (4 * M / L)`
    3. For every `1 ≤ a < M`:
       `normSq (pow ζ a - 1) ≥ (1 / 16) * (min a (M - a) / M)²`. -/
theorem exists_approx_root_of_unity (M L : Nat) (hM : 8 ≤ M) (hL : 100 * M * M ≤ L) :
    ∃ ζ : QC,
      normSq ζ = 1 ∧
      NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L) ∧
      ∀ a, 1 ≤ a → a < M →
        (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
          (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1) := by
  have hLpos : 0 < L := by
    have : 100 * 8 * 8 ≤ 100 * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hM) hM
    omega
  have hMpos : 0 < M := by omega
  let tOf : Nat → RatQ := fun k => RatQ.ofNat k / RatQ.ofNat (2 * L)
  have ht_0 : tOf 0 = 0 := by
    simp only [tOf]; change (0 : RatQ) * (RatQ.ofNat (2 * L)).inv = 0; rw [RatQ.zero_mul]
  have ht_L : tOf L = 1 / RatQ.ofNat 2 := by
    simp only [tOf]
    rw [RatQ.ofNat_mul 2 L]
    have hLne := RatQ.ofNat_ne_zero hLpos
    have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
    have h1 := RatQ.div_mul_div 1 (RatQ.ofNat 2) (RatQ.ofNat L) (RatQ.ofNat L) h2ne hLne
    rw [RatQ.div_self _ hLne, RatQ.mul_one, RatQ.one_mul] at h1
    exact h1.symm
  have hw0 : winding (tOf 0) M = 0 := by rw [ht_0]; exact winding_zero M
  have hwL : 4 ≤ winding (tOf L) M := by
    rw [ht_L]; exact Nat.le_trans winding_half_ge_4 (winding_mono_k _ hM)
  obtain ⟨ks, hks1, hksL, hlt4, hge4⟩ := exists_first_ge_4 (fun k => winding (tOf k) M) L hw0 hwL
  let t1 := tOf (ks - 1)
  let t2 := tOf ks
  have h2L_pos : (0 : RatQ) < RatQ.ofNat (2 * L) := RatQ.ofNat_pos (by omega)
  have ht1_nn : 0 ≤ t1 := RatQ.div_nonneg (RatQ.ofNat_nonneg _) h2L_pos
  have ht2_le_half : t2 ≤ 1 / RatQ.ofNat 2 := by
    rw [← ht_L]
    exact RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff _ _).mpr hksL) h2L_pos
  have hhalf_le_1 : (1 : RatQ) / RatQ.ofNat 2 ≤ 1 := by
    apply (RatQ.div_le_iff (RatQ.ofNat_pos (by omega : 0 < 2))).mpr
    rw [RatQ.one_mul]; exact (RatQ.ofNat_le_iff 1 2).mpr (by omega)
  have ht2_le_1 : t2 ≤ 1 := RatQ.le_trans ht2_le_half hhalf_le_1
  have ht_diff : t2 - t1 = 1 / RatQ.ofNat (2 * L) := by
    simp only [t2, t1, tOf, ← RatQ.sub_div]
    congr 1
    have hks_eq : ks = (ks - 1) + 1 := by omega
    have hks_rat : RatQ.ofNat ks = RatQ.ofNat (ks - 1) + 1 := by
      calc RatQ.ofNat ks = RatQ.ofNat ((ks - 1) + 1) := congrArg RatQ.ofNat hks_eq
        _ = RatQ.ofNat (ks - 1) + 1 := by rw [RatQ.ofNat_add, RatQ.ofNat_one]
    rw [hks_rat, RatQ.sub_eq_add_neg, RatQ.add_comm (RatQ.ofNat (ks - 1)) 1,
        RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
  have ht12 : t1 ≤ t2 := by
    apply RatQ.sub_nonneg.mp; rw [ht_diff]
    exact (RatQ.div_pos (RatQ.ofNat_pos (by omega : 0 < 1)) h2L_pos).1
  have hstep_small' : RatQ.ofNat (2 * M) * (t2 - t1) ≤ 1 / RatQ.ofNat 2 := by
    rw [ht_diff]
    have h1 : RatQ.ofNat (2 * M) * (1 / RatQ.ofNat (2 * L)) = RatQ.ofNat M / RatQ.ofNat L := by
      have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
      have hLne := RatQ.ofNat_ne_zero hLpos
      rw [RatQ.ofNat_mul 2 M, RatQ.ofNat_mul 2 L]
      have hstep : (RatQ.ofNat 2 * RatQ.ofNat M) * (1 / (RatQ.ofNat 2 * RatQ.ofNat L)) =
          (RatQ.ofNat 2 * RatQ.ofNat M) / (RatQ.ofNat 2 * RatQ.ofNat L) := by
        change (RatQ.ofNat 2 * RatQ.ofNat M) * (1 * (RatQ.ofNat 2 * RatQ.ofNat L).inv) = _
        rw [RatQ.one_mul]; rfl
      rw [hstep, ← RatQ.div_mul_div (RatQ.ofNat 2) (RatQ.ofNat 2) (RatQ.ofNat M) (RatQ.ofNat L) h2ne hLne,
          RatQ.div_self _ h2ne, RatQ.one_mul]
    rw [h1]
    apply (RatQ.div_le_iff (RatQ.ofNat_pos hLpos)).mpr
    have h2pos := RatQ.ofNat_pos (by omega : 0 < 2)
    have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
    have h2M_le_L : 2 * M ≤ L := by
      have : 1 ≤ M := by omega
      have h100 : 100 * M ≤ 100 * M * M := by
        calc 100 * M = 100 * M * 1 := (Nat.mul_one _).symm
          _ ≤ 100 * M * M := Nat.mul_le_mul_left _ this
      omega
    have hle : RatQ.ofNat M * RatQ.ofNat 2 ≤ ((1 / RatQ.ofNat 2) * RatQ.ofNat L) * RatQ.ofNat 2 := by
      have hrhs : ((1 / RatQ.ofNat 2) * RatQ.ofNat L) * RatQ.ofNat 2 = RatQ.ofNat L := by
        rw [RatQ.mul_right_comm, RatQ.div_mul_cancel 1 _ h2ne, RatQ.one_mul]
      rw [hrhs, ← RatQ.ofNat_mul, Nat.mul_comm]
      exact (RatQ.ofNat_le_iff _ _).mpr h2M_le_L
    have hdiv := RatQ.div_le_div_of_pos hle h2pos
    rwa [RatQ.mul_div_cancel _ _ h2ne, RatQ.mul_div_cancel _ _ h2ne] at hdiv
  have hws := winding_small_step ht1_nn ht12 ht2_le_1 hstep_small' M (Nat.le_refl M)
  have hlt4' : winding t1 M < 4 := hlt4
  have hge4' : 4 ≤ winding t2 M := hge4
  have hw1_eq : winding t1 M = 3 := by omega
  have hw2_eq : winding t2 M = 4 := by omega
  let ζ := zeta t2
  have hζ_ns : normSq ζ = 1 := zeta_normSq t2
  -- Crossing bound for `pow ζ M - 1`:
  have hq1_3 : quad (pow (zeta t1) M) = 3 := by rw [← winding_mod_4 t1 M, hw1_eq]
  have hq2_0 : quad (pow ζ M) = 0 := by rw [← winding_mod_4 t2 M, hw2_eq]
  have hz1_im : (pow (zeta t1) M).im < 0 := by
    rcases quad_cases (QC.normSq_pow_one (zeta_normSq t1) M) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hi⟩
    · omega
    · omega
    · omega
    · exact hi
  have hz2_q0 : 0 < (pow ζ M).re ∧ 0 ≤ (pow ζ M).im := by
    rcases quad_cases (QC.normSq_pow_one hζ_ns M) with ⟨_, hr, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨hr, hi⟩
    · omega
    · omega
    · omega
  have hlipM := zeta_pow_lipschitz ht1_nn ht12 M
  have hdiff_eq : RatQ.ofNat (2 * M) * (t2 - t1) = RatQ.ofNat M / RatQ.ofNat L := by
    rw [ht_diff]
    have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
    have hLne := RatQ.ofNat_ne_zero hLpos
    rw [RatQ.ofNat_mul 2 M, RatQ.ofNat_mul 2 L]
    have hstep : (RatQ.ofNat 2 * RatQ.ofNat M) * (1 / (RatQ.ofNat 2 * RatQ.ofNat L)) =
        (RatQ.ofNat 2 * RatQ.ofNat M) / (RatQ.ofNat 2 * RatQ.ofNat L) := by
      change (RatQ.ofNat 2 * RatQ.ofNat M) * (1 * (RatQ.ofNat 2 * RatQ.ofNat L).inv) = _
      rw [RatQ.one_mul]; rfl
    rw [hstep, ← RatQ.div_mul_div (RatQ.ofNat 2) (RatQ.ofNat 2) (RatQ.ofNat M) (RatQ.ofNat L) h2ne hLne,
        RatQ.div_self _ h2ne, RatQ.one_mul]
  rw [hdiff_eq] at hlipM
  have hcross := unit_crossing_bound (QC.normSq_pow_one (zeta_normSq t1) M)
    (QC.normSq_pow_one hζ_ns M) hz1_im hz2_q0.1 hz2_q0.2 hlipM
  have h2M_le_4M : RatQ.ofNat 2 * (RatQ.ofNat M / RatQ.ofNat L) ≤ RatQ.ofNat (4 * M) / RatQ.ofNat L := by
    have h1 : RatQ.ofNat 2 * (RatQ.ofNat M / RatQ.ofNat L) = RatQ.ofNat (2 * M) / RatQ.ofNat L := by
      change RatQ.ofNat 2 * (RatQ.ofNat M * (RatQ.ofNat L).inv) =
          RatQ.ofNat (2 * M) * (RatQ.ofNat L).inv
      rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
    rw [h1]
    exact RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff _ _).mpr (by omega)) (RatQ.ofNat_pos hLpos)
  have hζM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L) :=
    QC.normLe_mono hcross h2M_le_4M
  have ht2_nn : 0 ≤ t2 := RatQ.le_trans ht1_nn ht12
  have hex_w2 : ∃ j2, j2 < M ∧ winding t2 j2 = 2 := by
    have hfind : ∀ n, 2 ≤ winding t2 n → ∃ j, j ≤ n ∧ winding t2 j = 2 := by
      intro n
      induction n with
      | zero => simp [winding]
      | succ r ih =>
        intro hge
        by_cases h2 : 2 ≤ winding t2 r
        · obtain ⟨j, hj, hwj⟩ := ih h2
          exact ⟨j, by omega, hwj⟩
        · have hstep := winding_step_le_one ht2_nn ht2_le_1 r
          exact ⟨r + 1, Nat.le_refl _, by omega⟩
    obtain ⟨j2, hj2, hwj2⟩ := hfind M (by omega)
    have hne : j2 ≠ M := by intro heq; subst heq; omega
    exact ⟨j2, by omega, hwj2⟩
  obtain ⟨j2, hj2_lt, hwj2⟩ := hex_w2
  have hj2_re : (pow ζ j2).re < 0 := by
    have hq : quad (pow ζ j2) = 2 := by rw [← winding_mod_4 t2 j2, hwj2]
    rcases quad_cases (QC.normSq_pow_one hζ_ns j2) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr, _⟩ | ⟨h, _⟩
    · omega
    · omega
    · exact hr
    · omega
  have hpow_one_all : ∀ n, pow (1 : QC) n = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ r ih => simp only [QC.pow, ih, QC.mul_one]
  have h1_le_2j2t2 : (1 : RatQ) ≤ RatQ.ofNat (2 * j2) * t2 := by
    have hlip := zeta_pow_lipschitz (RatQ.le_refl 0) ht2_nn j2
    have hz0 : pow (zeta 0) j2 = 1 := by rw [zeta_zero]; exact hpow_one_all j2
    rw [hz0, show t2 - 0 = t2 from by
      rw [RatQ.sub_eq_add_neg,
          show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero]] at hlip
    have hre_bnd := (QC.normLe_re_bounds hlip).1
    change -(RatQ.ofNat (2 * j2) * t2) ≤ (pow ζ j2).re - 1 at hre_bnd
    have hlt1 : (pow ζ j2).re - 1 ≤ -(1 : RatQ) := by
      have := RatQ.add_le_add_right hj2_re.1 (-(1 : RatQ))
      rwa [RatQ.zero_add, ← RatQ.sub_eq_add_neg] at this
    have hle := RatQ.le_trans hre_bnd hlt1
    have hneg := RatQ.neg_le_neg hle
    rwa [RatQ.neg_neg, RatQ.neg_neg] at hneg
  have h1_le_tail : (1 : RatQ) - RatQ.ofNat (4 * M) / RatQ.ofNat L ≤
      RatQ.ofNat (2 * (M - j2)) * t2 := by
    have hlip := zeta_pow_lipschitz (RatQ.le_refl 0) ht2_nn (M - j2)
    have hz0 : pow (zeta 0) (M - j2) = 1 := by rw [zeta_zero]; exact hpow_one_all (M - j2)
    rw [hz0, show t2 - 0 = t2 from by
      rw [RatQ.sub_eq_add_neg,
          show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero]] at hlip
    have hns_eq : normSq (pow ζ M - pow ζ j2) = normSq (pow ζ (M - j2) - 1) := by
      have hsplit : pow ζ M = pow ζ j2 * pow ζ (M - j2) := by
        rw [← QC.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hsplit]
      have hf : pow ζ j2 * pow ζ (M - j2) - pow ζ j2 = pow ζ j2 * (pow ζ (M - j2) - 1) := by
        rw [QC.mul_sub, QC.mul_one]
      rw [hf, QC.normSq_mul, QC.normSq_pow_one hζ_ns j2, RatQ.one_mul]
    have hnl : NormLe (pow ζ M - pow ζ j2) (RatQ.ofNat (2 * (M - j2)) * t2) :=
      ⟨hlip.1, by rw [hns_eq]; exact hlip.2⟩
    have hre1 := (QC.normLe_re_bounds hnl).2
    have hre2 := (QC.normLe_re_bounds hζM_err).1
    change (pow ζ M).re - (pow ζ j2).re ≤ RatQ.ofNat (2 * (M - j2)) * t2 at hre1
    change -(RatQ.ofNat (4 * M) / RatQ.ofNat L) ≤ (pow ζ M).re - 1 at hre2
    have h1' : 1 - RatQ.ofNat (4 * M) / RatQ.ofNat L ≤ (pow ζ M).re := by
      have := RatQ.add_le_add_right hre2 1
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-(1 : RatQ)) 1,
          RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_comm] at this
      exact this
    have h2' : (pow ζ M).re ≤ (pow ζ M).re - (pow ζ j2).re := by
      have hnj : 0 ≤ -(pow ζ j2).re := by
        have := RatQ.neg_le_neg hj2_re.1
        rwa [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at this
      have := RatQ.add_le_add_right hnj (pow ζ M).re
      rwa [RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg] at this
    exact RatQ.le_trans h1' (RatQ.le_trans h2' hre1)
  have h4ML_le_half : RatQ.ofNat (4 * M) / RatQ.ofNat L ≤ 1 / RatQ.ofNat (20 * M) := by
    have h1 : (4 * M) * (20 * M) ≤ L := by
      have h80 : 4 * M * (20 * M) = 80 * M * M := by
        calc 4 * M * (20 * M) = 4 * 20 * M * M := by ac_rfl
          _ = 80 * M * M := rfl
      have hle80 : 80 * M * M ≤ 100 * M * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_right M (by omega))
      omega
    have hLposQ := RatQ.ofNat_pos hLpos
    have h20Mpos := RatQ.ofNat_pos (by omega : 0 < 20 * M)
    apply (RatQ.div_le_iff hLposQ).mpr
    have hq : RatQ.ofNat (4 * M) * RatQ.ofNat (20 * M) ≤ RatQ.ofNat L := by
      rw [← RatQ.ofNat_mul]; exact (RatQ.ofNat_le_iff _ _).mpr h1
    have hd := RatQ.div_le_div_of_pos hq h20Mpos
    rw [RatQ.mul_div_cancel _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 20 * M))] at hd
    have heq : RatQ.ofNat L / RatQ.ofNat (20 * M) = (1 / RatQ.ofNat (20 * M)) * RatQ.ofNat L := by
      change RatQ.ofNat L * (RatQ.ofNat (20 * M)).inv = (1 * (RatQ.ofNat (20 * M)).inv) * RatQ.ofNat L
      rw [RatQ.one_mul, RatQ.mul_comm]
    rwa [heq] at hd
  have ht2_ge : RatQ.ofNat 3 / RatQ.ofNat (4 * M) ≤ t2 := by
    have hsum := RatQ.add_le_add h1_le_2j2t2 h1_le_tail
    have hlhs_ge : RatQ.ofNat 3 / RatQ.ofNat 2 ≤ 1 + (1 - RatQ.ofNat (4 * M) / RatQ.ofNat L) := by
      have h4le : RatQ.ofNat (4 * M) / RatQ.ofNat L ≤ 1 / RatQ.ofNat 2 := by
        apply RatQ.le_trans h4ML_le_half
        have h2p := RatQ.ofNat_pos (by omega : 0 < 2)
        have h20p := RatQ.ofNat_pos (by omega : 0 < 20 * M)
        apply (RatQ.div_le_iff h20p).mpr
        have h1' : (1 : RatQ) * RatQ.ofNat 2 ≤ RatQ.ofNat (20 * M) := by
          rw [RatQ.one_mul]; exact (RatQ.ofNat_le_iff 2 (20 * M)).mpr (by omega)
        have h2' := RatQ.div_le_div_of_pos h1' h2p
        rw [RatQ.mul_div_cancel _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 2))] at h2'
        have heq : RatQ.ofNat (20 * M) / RatQ.ofNat 2 = (1 / RatQ.ofNat 2) * RatQ.ofNat (20 * M) := by
          change RatQ.ofNat (20 * M) * (RatQ.ofNat 2).inv = (1 * (RatQ.ofNat 2).inv) * RatQ.ofNat (20 * M)
          rw [RatQ.one_mul, RatQ.mul_comm]
        rwa [heq] at h2'
      have h32 : RatQ.ofNat 3 / RatQ.ofNat 2 = 1 + (1 - 1 / RatQ.ofNat 2) := by
        apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawNeg RatQ.rawMul RatQ.rawInv; decide
      rw [h32]
      exact RatQ.add_le_add (RatQ.le_refl 1)
        (RatQ.add_le_add (RatQ.le_refl 1) (RatQ.neg_le_neg h4le))
    have hrhs_eq : RatQ.ofNat (2 * j2) * t2 + RatQ.ofNat (2 * (M - j2)) * t2 =
        RatQ.ofNat (2 * M) * t2 := by
      rw [← RatQ.add_mul, ← RatQ.ofNat_add, show 2 * j2 + 2 * (M - j2) = 2 * M by omega]
    rw [hrhs_eq] at hsum
    have hge := RatQ.le_trans hlhs_ge hsum
    have h2Mpos := RatQ.ofNat_pos (by omega : 0 < 2 * M)
    have hdiv := RatQ.div_le_div_of_pos hge h2Mpos
    rw [RatQ.mul_comm (RatQ.ofNat (2 * M)) t2,
        RatQ.mul_div_cancel t2 _ (RatQ.ofNat_ne_zero (by omega : 0 < 2 * M))] at hdiv
    have h34 : (RatQ.ofNat 3 / RatQ.ofNat 2) / RatQ.ofNat (2 * M) = RatQ.ofNat 3 / RatQ.ofNat (4 * M) := by
      have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
      have h2Mne := RatQ.ofNat_ne_zero (by omega : 0 < 2 * M)
      have h4M : RatQ.ofNat 2 * RatQ.ofNat (2 * M) = RatQ.ofNat (4 * M) := by
        rw [← RatQ.ofNat_mul, show 2 * (2 * M) = 4 * M by omega]
      calc (RatQ.ofNat 3 / RatQ.ofNat 2) / RatQ.ofNat (2 * M)
          = (RatQ.ofNat 3 / RatQ.ofNat 2) * (1 / RatQ.ofNat (2 * M)) := by
            change (RatQ.ofNat 3 / RatQ.ofNat 2) * (RatQ.ofNat (2 * M)).inv =
                (RatQ.ofNat 3 / RatQ.ofNat 2) * (1 * (RatQ.ofNat (2 * M)).inv)
            rw [RatQ.one_mul]
        _ = (RatQ.ofNat 3 * 1) / (RatQ.ofNat 2 * RatQ.ofNat (2 * M)) :=
            RatQ.div_mul_div _ _ _ _ h2ne h2Mne
        _ = RatQ.ofNat 3 / RatQ.ofNat (4 * M) := by rw [RatQ.mul_one, h4M]
    rwa [h34] at hdiv
  have hc_sub_1_add_s : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤ (zeta t2).re + (zeta t2).im - 1 := by
    have hd := RatQ.one_add_sq_pos t2
    have hnum : (zeta t2).re + (zeta t2).im - 1 = (RatQ.ofNat 2 * t2 * (1 - t2)) / (1 + t2 * t2) := by
      simp only [zeta]
      rw [← RatQ.add_div]
      have h1 : (1 : RatQ) = (1 + t2 * t2) / (1 + t2 * t2) := (RatQ.div_self _ hd.2.symm).symm
      calc ((1 - t2 * t2) + RatQ.ofNat 2 * t2) / (1 + t2 * t2) - 1
          = ((1 - t2 * t2) + RatQ.ofNat 2 * t2) / (1 + t2 * t2) - (1 + t2 * t2) / (1 + t2 * t2) := by rw [← h1]
        _ = (((1 - t2 * t2) + RatQ.ofNat 2 * t2) - (1 + t2 * t2)) / (1 + t2 * t2) := (RatQ.sub_div _ _ _).symm
        _ = (RatQ.ofNat 2 * t2 * (1 - t2)) / (1 + t2 * t2) := by
          congr 1
          rw [RatQ.mul_sub, RatQ.mul_one, RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
          simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
          have hc : (1 : RatQ) + -(1 : RatQ) = 0 := RatQ.add_neg_cancel 1
          have hm : (t2 + t2) * t2 = t2 * t2 + t2 * t2 := RatQ.add_mul t2 t2 t2
          rw [hm]
          calc 1 + -(t2 * t2) + (t2 + t2) + (-(1 : RatQ) + -(t2 * t2))
              = (t2 + t2) + (-(t2 * t2) + -(t2 * t2)) + (1 + -(1 : RatQ)) := by ac_rfl
            _ = (t2 + t2) + -(t2 * t2 + t2 * t2) := by rw [hc, RatQ.add_zero, RatQ.neg_add]
    rw [hnum]
    apply (RatQ.le_div_iff hd).mpr
    have h1 : 1 / RatQ.ofNat 2 ≤ 1 - t2 := by
      have h12 : (1 : RatQ) - 1 / RatQ.ofNat 2 = 1 / RatQ.ofNat 2 := by
        apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawNeg RatQ.rawMul RatQ.rawInv; decide
      rw [← h12]
      exact RatQ.add_le_add (RatQ.le_refl 1) (RatQ.neg_le_neg ht2_le_half)
    have h2 : 1 + t2 * t2 ≤ RatQ.ofNat 5 / RatQ.ofNat 4 := by
      have ht2_sq : t2 * t2 ≤ 1 / RatQ.ofNat 4 := by
        have hq := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left ht2_le_half ht2_nn)
          (RatQ.mul_le_mul_of_nonneg_right ht2_le_half (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < 2))))
        have h4 : (1 / RatQ.ofNat 2 : RatQ) * (1 / RatQ.ofNat 2) = 1 / RatQ.ofNat 4 := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        rwa [h4] at hq
      have h54 : (1 : RatQ) + 1 / RatQ.ofNat 4 = RatQ.ofNat 5 / RatQ.ofNat 4 := by
        apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawMul RatQ.rawInv; decide
      rw [← h54]
      exact RatQ.add_le_add (RatQ.le_refl 1) ht2_sq
    have hL : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 * (1 + t2 * t2) ≤ t2 := by
      have hle := RatQ.mul_le_mul_of_nonneg_left h2 (RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 4) (RatQ.ofNat_pos (by omega : 0 < 5))) ht2_nn)
      have h45 : (RatQ.ofNat 4 / RatQ.ofNat 5) * (RatQ.ofNat 5 / RatQ.ofNat 4) = 1 := by
        apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
      have heq : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 * (RatQ.ofNat 5 / RatQ.ofNat 4) = t2 := by
        calc (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 * (RatQ.ofNat 5 / RatQ.ofNat 4)
            = ((RatQ.ofNat 4 / RatQ.ofNat 5) * (RatQ.ofNat 5 / RatQ.ofNat 4)) * t2 := by ac_rfl
          _ = t2 := by rw [h45, RatQ.one_mul]
      rwa [heq] at hle
    have hR : t2 ≤ RatQ.ofNat 2 * t2 * (1 - t2) := by
      have hle := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) ht2_nn)
      have h2half : RatQ.ofNat 2 * (1 / RatQ.ofNat 2) = 1 := by
        apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
      have heq : RatQ.ofNat 2 * t2 * (1 / RatQ.ofNat 2) = t2 := by
        calc RatQ.ofNat 2 * t2 * (1 / RatQ.ofNat 2)
            = (RatQ.ofNat 2 * (1 / RatQ.ofNat 2)) * t2 := by ac_rfl
          _ = t2 := by rw [h2half, RatQ.one_mul]
      rwa [heq] at hle
    exact RatQ.le_trans hL hR
  have h1_sub_c_add_s : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤ 1 - (zeta t2).re + (zeta t2).im := by
    have hle : (zeta t2).re ≤ 1 := by
      have hns : normSq (zeta t2) = 1 := hζ_ns
      exact (RatQ.abs_le_of_sq_le (RatQ.ofNat_nonneg 1) (by
        have := RatQ.sq_nonneg (zeta t2).im
        have h0 : (zeta t2).re * (zeta t2).re ≤ normSq (zeta t2) := by
          unfold normSq; have := RatQ.add_le_add_right this ((zeta t2).re * (zeta t2).re)
          rwa [RatQ.zero_add, RatQ.add_comm] at this
        rw [hns] at h0; rw [RatQ.ofNat_one, RatQ.mul_one]; exact h0)).2
    have hdiff_nn : 0 ≤ (1 - (zeta t2).re + (zeta t2).im) - ((zeta t2).re + (zeta t2).im - 1) := by
      have hid : (1 - (zeta t2).re + (zeta t2).im) - ((zeta t2).re + (zeta t2).im - 1) =
          (1 - (zeta t2).re) + (1 - (zeta t2).re) := by
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
        let Y := (zeta t2).im
        have hc : Y + -Y = 0 := RatQ.add_neg_cancel Y
        calc 1 + -(zeta t2).re + Y + (-(zeta t2).re + -Y + 1)
            = (1 + -(zeta t2).re) + (1 + -(zeta t2).re) + (Y + -Y) := by ac_rfl
          _ = (1 + -(zeta t2).re) + (1 + -(zeta t2).re) := by rw [hc, RatQ.add_zero]
      rw [hid]
      have h1r := RatQ.sub_nonneg.mpr hle
      have := RatQ.add_le_add h1r h1r; rwa [RatQ.add_zero] at this
    exact RatQ.le_trans hc_sub_1_add_s (RatQ.sub_nonneg.mp hdiff_nn)
  have hprogress_Q0 : ∀ j : Nat, quad (pow ζ j) = 0 →
      (1 - (pow ζ j).re) + (pow ζ j).im + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤
      (1 - (pow ζ (j + 1)).re) + (pow ζ (j + 1)).im := by
    intro j hqj
    have hq0 : 0 < (pow ζ j).re ∧ 0 ≤ (pow ζ j).im := by
      rcases quad_cases (QC.normSq_pow_one hζ_ns j) with ⟨_, hr, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨hr, hi⟩
      · omega
      · omega
      · omega
    let x := (pow ζ j).re; let y := (pow ζ j).im
    let c := (zeta t2).re; let s := (zeta t2).im
    have hxy_ge1 : (1 : RatQ) ≤ x + y := by
      have hns : x * x + y * y = 1 := QC.normSq_pow_one hζ_ns j
      have hsq : (1 : RatQ) * 1 ≤ (x + y) * (x + y) := by
        rw [RatQ.mul_one, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
        have h2xy : 0 ≤ x * y + y * x := by
          have := RatQ.add_le_add (RatQ.mul_nonneg hq0.1.1 hq0.2) (RatQ.mul_nonneg hq0.2 hq0.1.1)
          rwa [RatQ.add_zero] at this
        have hstep := RatQ.add_le_add_right h2xy (x * x + y * y)
        rw [hns, RatQ.zero_add] at hstep
        have heq : x * x + x * y + (y * x + y * y) = x * y + y * x + 1 := by
          rw [← hns]; ac_rfl
        rw [heq]; exact hstep
      exact RatQ.sq_le_sq_of_nonneg (RatQ.ofNat_nonneg 1)
        (by have := RatQ.add_le_add hq0.1.1 hq0.2; rwa [RatQ.add_zero] at this) hsq
    have hid : ((1 - (pow ζ (j + 1)).re) + (pow ζ (j + 1)).im) - ((1 - x) + y) =
        x * (1 - c + s) + y * (c + s - 1) := by
      change (1 - (x * c - y * s) + (x * s + y * c)) - (1 - x + y) =
          x * (1 - c + s) + y * (c + s - 1)
      rw [RatQ.mul_add, RatQ.mul_sub, RatQ.mul_one, RatQ.mul_sub, RatQ.mul_add, RatQ.mul_one]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      have h1c : (1 : RatQ) + -(1 : RatQ) = 0 := RatQ.add_neg_cancel 1
      calc 1 + (-(x * c) + y * s) + (x * s + y * c) + (-(1 : RatQ) + x + -y)
          = (x + -(x * c) + x * s + (y * c + y * s + -y)) + (1 + -(1 : RatQ)) := by ac_rfl
        _ = x + -(x * c) + x * s + (y * c + y * s + -y) := by rw [h1c, RatQ.add_zero]
    apply RatQ.sub_nonneg.mp
    have hrew : ((1 - (pow ζ (j + 1)).re) + (pow ζ (j + 1)).im) -
        ((1 - x) + y + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2) =
        (((1 - (pow ζ (j + 1)).re) + (pow ζ (j + 1)).im) - ((1 - x) + y)) -
        (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
    rw [hrew, hid]
    apply RatQ.sub_nonneg.mpr
    have h1 := RatQ.mul_le_mul_of_nonneg_left h1_sub_c_add_s hq0.1.1
    have h2 := RatQ.mul_le_mul_of_nonneg_left hc_sub_1_add_s hq0.2
    have h3 := RatQ.add_le_add h1 h2
    have h4 : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤ x * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) +
        y * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) := by
      rw [← RatQ.add_mul]
      have := RatQ.mul_le_mul_of_nonneg_right hxy_ge1
        (RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 4) (RatQ.ofNat_pos (by omega : 0 < 5))) ht2_nn)
      rwa [RatQ.one_mul] at this
    exact RatQ.le_trans h4 h3
  have hprogress_Q3 : ∀ j : Nat, quad (pow ζ j) = 3 →
      (1 - (pow ζ (j + 1)).re) - (pow ζ (j + 1)).im + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤
      (1 - (pow ζ j).re) - (pow ζ j).im := by
    intro j hqj
    have hq3 : 0 ≤ (pow ζ j).re ∧ (pow ζ j).im < 0 := by
      rcases quad_cases (QC.normSq_pow_one hζ_ns j) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr, hi⟩
      · omega
      · omega
      · omega
      · exact ⟨hr, hi⟩
    let x := (pow ζ j).re; let y := -(pow ζ j).im
    let c := (zeta t2).re; let s := (zeta t2).im
    have hy_pos : 0 < y := by
      have := RatQ.sub_pos.mpr hq3.2; rwa [RatQ.sub_eq_add_neg, RatQ.zero_add] at this
    have hxy_ge1 : (1 : RatQ) ≤ x + y := by
      have hns : x * x + y * y = 1 := by
        have := QC.normSq_pow_one hζ_ns j
        unfold normSq at this
        simpa [x, y, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg] using this
      have hsq : (1 : RatQ) * 1 ≤ (x + y) * (x + y) := by
        rw [RatQ.mul_one, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
        have h2xy : 0 ≤ x * y + y * x := by
          have := RatQ.add_le_add (RatQ.mul_nonneg hq3.1 hy_pos.1) (RatQ.mul_nonneg hy_pos.1 hq3.1)
          rwa [RatQ.add_zero] at this
        have hstep := RatQ.add_le_add_right h2xy (x * x + y * y)
        rw [hns, RatQ.zero_add] at hstep
        have heq : x * x + x * y + (y * x + y * y) = x * y + y * x + 1 := by rw [← hns]; ac_rfl
        rw [heq]; exact hstep
      exact RatQ.sq_le_sq_of_nonneg (RatQ.ofNat_nonneg 1)
        (by have := RatQ.add_le_add hq3.1 hy_pos.1; rwa [RatQ.add_zero] at this) hsq
    have hid : ((1 - (pow ζ j).re) - (pow ζ j).im) - ((1 - (pow ζ (j + 1)).re) - (pow ζ (j + 1)).im) =
        x * (c + s - 1) + y * (1 - c + s) := by
      have him_eq : (pow ζ j).im = -y := (RatQ.neg_neg _).symm
      have hre_s : (pow ζ (j + 1)).re = x * c + y * s := by
        change x * c - (pow ζ j).im * s = _
        rw [him_eq, RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg]
      have him_s : (pow ζ (j + 1)).im = x * s - y * c := by
        change x * s + (pow ζ j).im * c = _
        rw [him_eq, RatQ.neg_mul, ← RatQ.sub_eq_add_neg]
      rw [hre_s, him_s]
      change (1 - x - (pow ζ j).im) - (1 - (x * c + y * s) - (x * s - y * c)) =
          x * (c + s - 1) + y * (1 - c + s)
      rw [him_eq, RatQ.mul_sub, RatQ.mul_add, RatQ.mul_one,
          RatQ.mul_add, RatQ.mul_sub, RatQ.mul_one]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      have h1c : (1 : RatQ) + -(1 : RatQ) = 0 := RatQ.add_neg_cancel 1
      rw [← RatQ.add_zero (x * c + x * s + -x + (y + -(y * c) + y * s)), ← h1c]
      ac_rfl
    apply RatQ.sub_nonneg.mp
    have hrew : ((1 - (pow ζ j).re) - (pow ζ j).im) -
        ((1 - (pow ζ (j + 1)).re) - (pow ζ (j + 1)).im + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2) =
        (((1 - (pow ζ j).re) - (pow ζ j).im) - ((1 - (pow ζ (j + 1)).re) - (pow ζ (j + 1)).im)) -
        (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
    rw [hrew, hid]
    apply RatQ.sub_nonneg.mpr
    have h1 := RatQ.mul_le_mul_of_nonneg_left hc_sub_1_add_s hq3.1
    have h2 := RatQ.mul_le_mul_of_nonneg_left h1_sub_c_add_s hy_pos.1
    have h3 := RatQ.add_le_add h1 h2
    have h4 : (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 ≤ x * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) +
        y * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) := by
      rw [← RatQ.add_mul]
      have := RatQ.mul_le_mul_of_nonneg_right hxy_ge1
        (RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 4) (RatQ.ofNat_pos (by omega : 0 < 5))) ht2_nn)
      rwa [RatQ.one_mul] at this
    exact RatQ.le_trans h4 h3
  have hstep_ge : RatQ.ofNat 3 / RatQ.ofNat (5 * M) ≤ (RatQ.ofNat 4 / RatQ.ofNat 5) * t2 := by
    have h1 := RatQ.mul_le_mul_of_nonneg_left ht2_ge
      (RatQ.div_nonneg (RatQ.ofNat_nonneg 4) (RatQ.ofNat_pos (by omega : 0 < 5)))
    have heq : (RatQ.ofNat 4 / RatQ.ofNat 5) * (RatQ.ofNat 3 / RatQ.ofNat (4 * M)) =
        RatQ.ofNat 3 / RatQ.ofNat (5 * M) := by
      have h5ne := RatQ.ofNat_ne_zero (by omega : 0 < 5)
      have h4ne := RatQ.ofNat_ne_zero (by omega : 0 < 4)
      have hMne := RatQ.ofNat_ne_zero hMpos
      have h4Mne := RatQ.ofNat_ne_zero (by omega : 0 < 4 * M)
      rw [RatQ.div_mul_div _ _ _ _ h5ne h4Mne]
      have hnum : RatQ.ofNat 4 * RatQ.ofNat 3 = RatQ.ofNat 4 * RatQ.ofNat 3 := rfl
      have hden : RatQ.ofNat 5 * RatQ.ofNat (4 * M) = RatQ.ofNat 4 * RatQ.ofNat (5 * M) := by
        rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul, show 5 * (4 * M) = 4 * (5 * M) by omega]
      rw [hden, ← RatQ.div_mul_div _ _ _ _ h4ne (RatQ.ofNat_ne_zero (by omega : 0 < 5 * M)),
          RatQ.div_self _ h4ne, RatQ.one_mul]
    rwa [heq] at h1
  -- Ready to return `⟨ζ, hζ_ns, hζM_err, hchord⟩`!
  refine ⟨ζ, hζ_ns, hζM_err, ?_⟩
  intro a ha1 haM
  let d := Nat.min a (M - a)
  have hd_le_a : d ≤ a := Nat.min_le_left _ _
  have hd_le_Ma : d ≤ M - a := Nat.min_le_right _ _
  have hd_le_M : d ≤ M := by omega
  have hw_le4 : winding t2 a ≤ 4 := by rw [← hw2_eq]; exact winding_mono_k t2 (by omega)
  have hq_mod : quad (pow ζ a) = winding t2 a % 4 := (winding_mod_4 t2 a).symm
  -- Helper: `2 * (x^2 + y^2) ≥ (x + y)^2` in `RatQ`
  have h2sq : ∀ x y : RatQ, (x + y) * (x + y) ≤ RatQ.ofNat 2 * (x * x + y * y) := by
    intro x y
    apply RatQ.sub_nonneg.mp
    have hid : RatQ.ofNat 2 * (x * x + y * y) - (x + y) * (x + y) = (x - y) * (x - y) := by
      rw [RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add,
          RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm y x]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      let X := x * x; let Y := y * y
      have hx : X + -X = 0 := RatQ.add_neg_cancel X
      have hy : Y + -Y = 0 := RatQ.add_neg_cancel Y
      calc X + Y + (X + Y) + (-X + -(x * y) + (-(x * y) + -Y))
          = (X + -(x * y) + (-(x * y) + Y)) + (X + -X) + (Y + -Y) := by ac_rfl
        _ = X + -(x * y) + (-(x * y) + Y) := by rw [hx, hy, RatQ.add_zero, RatQ.add_zero]
    rw [hid]; exact RatQ.sq_nonneg (x - y)
  -- Helper: `1/16 * (d/M)^2 ≤ 1`
  have h16_le_1 : (1 / RatQ.ofNat 16) * ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M)) ≤ 1 := by
    have hdM : RatQ.ofNat d / RatQ.ofNat M ≤ 1 := by
      apply (RatQ.div_le_iff (RatQ.ofNat_pos hMpos)).mpr
      rw [RatQ.one_mul]; exact (RatQ.ofNat_le_iff _ _).mpr hd_le_M
    have hdM_nn : 0 ≤ RatQ.ofNat d / RatQ.ofNat M := RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hMpos)
    have hsq1 : (RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M) ≤ 1 := by
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hdM hdM_nn) (by rw [RatQ.mul_one]; exact hdM)
    have h16 : (1 : RatQ) / RatQ.ofNat 16 ≤ 1 := by
      apply (RatQ.div_le_iff (RatQ.ofNat_pos (by omega : 0 < 16))).mpr
      rw [RatQ.one_mul]; exact (RatQ.ofNat_le_iff 1 16).mpr (by omega)
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hsq1 (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < 16)))) (by rwa [RatQ.mul_one])
  -- Case split on `winding t2 a ∈ {0, 1, 2, 3, 4}`!
  have hcases : winding t2 a = 0 ∨ winding t2 a = 1 ∨ winding t2 a = 2 ∨ winding t2 a = 3 ∨ winding t2 a = 4 := by omega
  rcases hcases with hw0' | hw1' | hw2' | hw3' | hw4'
  · -- Case 0: `winding t2 a = 0`, so every `j < a` is in Q0!
    have hsum_Q0 : ∀ k ≤ a, RatQ.ofNat k * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) ≤
        (1 - (pow ζ k).re) + (pow ζ k).im := by
      intro k hk
      induction k with
      | zero =>
        simp only [pow]; change RatQ.ofNat 0 * _ ≤ (1 - (1 : RatQ)) + 0
        rw [RatQ.ofNat_zero, RatQ.zero_mul, RatQ.sub_self, RatQ.add_zero]; exact RatQ.le_refl 0
      | succ r ih =>
        have hwr0 : winding t2 r = 0 := by
          have := winding_mono_k t2 (by omega : r ≤ a); omega
        have hqr0 : quad (pow ζ r) = 0 := by rw [← winding_mod_4 t2 r, hwr0]
        have hp := hprogress_Q0 r hqr0
        have ihr := ih (by omega)
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
        exact RatQ.le_trans (RatQ.add_le_add_right ihr _) hp
    have hL1 := hsum_Q0 a (Nat.le_refl a)
    have hge_d : RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M) ≤ (1 - (pow ζ a).re) + (pow ζ a).im := by
      have h1 : RatQ.ofNat d * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) ≤
          RatQ.ofNat a * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) :=
        RatQ.le_trans
          (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff d a).mpr hd_le_a)
            (RatQ.div_nonneg (RatQ.ofNat_nonneg 3) (RatQ.ofNat_pos (by omega : 0 < 5 * M))))
          (RatQ.mul_le_mul_of_nonneg_left hstep_ge (RatQ.ofNat_nonneg a))
      have heq : RatQ.ofNat d * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) =
          RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M) := by
        change RatQ.ofNat d * (RatQ.ofNat 3 * (RatQ.ofNat (5 * M)).inv) =
            RatQ.ofNat (3 * d) * (RatQ.ofNat (5 * M)).inv
        rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, Nat.mul_comm]
      rw [heq] at h1
      exact RatQ.le_trans h1 hL1
    have hnn : 0 ≤ RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M) :=
      RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < 5 * M))
    have hsq := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hge_d hnn)
      (RatQ.mul_le_mul_of_nonneg_right hge_d (RatQ.le_trans hnn hge_d))
    have hns_eq : (1 - (pow ζ a).re) * (1 - (pow ζ a).re) + (pow ζ a).im * (pow ζ a).im =
        normSq (pow ζ a - 1) := by
      unfold normSq; simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
      have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
      rw [RatQ.sub_eq_add_neg (pow ζ a).im 0, h0, RatQ.add_zero]
      have hneg : ((pow ζ a).re - 1) * ((pow ζ a).re - 1) = (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
        have h1' : (pow ζ a).re - 1 = -(1 - (pow ζ a).re) := by
          simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
        rw [h1', RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
      rw [hneg]
    have h2n := h2sq (1 - (pow ζ a).re) (pow ζ a).im
    rw [hns_eq] at h2n
    have hcomb := RatQ.le_trans hsq h2n
    have h2pos := RatQ.ofNat_pos (by omega : 0 < 2)
    have hdiv := RatQ.div_le_div_of_pos hcomb h2pos
    rw [RatQ.mul_comm (RatQ.ofNat 2), RatQ.mul_div_cancel _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 2))] at hdiv
    have hcoef : (1 / RatQ.ofNat 16) * ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M)) ≤
        ((RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M)) * (RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M))) / RatQ.ofNat 2 := by
      have h35 : RatQ.ofNat (3 * d) / RatQ.ofNat (5 * M) =
          (RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat d / RatQ.ofNat M) := by
        rw [RatQ.ofNat_mul 3 d, RatQ.ofNat_mul 5 M]
        exact (RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 5)) (RatQ.ofNat_ne_zero hMpos)).symm
      rw [h35]
      have hrhs : ((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat d / RatQ.ofNat M) *
          ((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat d / RatQ.ofNat M))) / RatQ.ofNat 2 =
          (((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat 3 / RatQ.ofNat 5)) / RatQ.ofNat 2) *
          ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M)) := by
        change (((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat d / RatQ.ofNat M)) *
            ((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat d / RatQ.ofNat M))) * (RatQ.ofNat 2).inv =
            (((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat 3 / RatQ.ofNat 5)) * (RatQ.ofNat 2).inv) *
            ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M))
        ac_rfl
      rw [hrhs]
      have h950 : (1 : RatQ) / RatQ.ofNat 16 ≤
          ((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat 3 / RatQ.ofNat 5)) / RatQ.ofNat 2 := by
        have heq9 : ((RatQ.ofNat 3 / RatQ.ofNat 5) * (RatQ.ofNat 3 / RatQ.ofNat 5)) / RatQ.ofNat 2 =
            RatQ.ofNat 9 / RatQ.ofNat 50 := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        rw [heq9]
        have hmk : RatQ.mk 1 16 (by decide) ≤ RatQ.mk 9 50 (by decide) := by
          change RatQ.rawLe ⟨1, 16, by decide⟩ ⟨9, 50, by decide⟩; unfold RatQ.rawLe; decide
        have heq1 : (1 : RatQ) / RatQ.ofNat 16 = RatQ.mk 1 16 (by decide) := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        have heq2 : RatQ.ofNat 9 / RatQ.ofNat 50 = RatQ.mk 9 50 (by decide) := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        rw [heq1, heq2]; exact hmk
      exact RatQ.mul_le_mul_of_nonneg_right h950 (RatQ.sq_nonneg _)
    exact RatQ.le_trans hcoef hdiv
  · -- Case 1: `quad (pow ζ a) = 1`, so `re ≤ 0`, hence `normSq (ζ^a - 1) ≥ 1`!
    have hre : (pow ζ a).re ≤ 0 := by
      rcases quad_cases (QC.normSq_pow_one hζ_ns a) with ⟨h, _⟩ | ⟨_, hr, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact hr
      · omega
      · omega
    have hge1 : (1 : RatQ) ≤ normSq (pow ζ a - 1) := by
      have h1 : (1 : RatQ) ≤ 1 - (pow ζ a).re := by
        have hnr : 0 ≤ -(pow ζ a).re := by
          have := RatQ.neg_le_neg hre
          rwa [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at this
        have := RatQ.add_le_add_right hnr 1
        rwa [RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg] at this
      have hsq1 : (1 : RatQ) ≤ (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
        have := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg 1)
        rw [RatQ.mul_one] at this
        exact RatQ.le_trans this (RatQ.mul_le_mul_of_nonneg_right h1 (RatQ.le_trans (RatQ.ofNat_nonneg 1) h1))
      have hns : (1 - (pow ζ a).re) * (1 - (pow ζ a).re) ≤ normSq (pow ζ a - 1) := by
        unfold normSq; simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
        have hneg : ((pow ζ a).re - 1) * ((pow ζ a).re - 1) = (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
          have h' : (pow ζ a).re - 1 = -(1 - (pow ζ a).re) := by
            simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
          rw [h', RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
        rw [hneg]
        have := RatQ.add_le_add_right (RatQ.sq_nonneg ((pow ζ a).im - 0)) ((1 - (pow ζ a).re) * (1 - (pow ζ a).re))
        rwa [RatQ.zero_add, RatQ.add_comm] at this
      exact RatQ.le_trans hsq1 hns
    exact RatQ.le_trans h16_le_1 hge1
  · -- Case 2: `quad (pow ζ a) = 2`, so `re < 0`, hence `normSq (ζ^a - 1) ≥ 1`!
    have hre : (pow ζ a).re ≤ 0 := by
      rcases quad_cases (QC.normSq_pow_one hζ_ns a) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · exact hr.1
      · omega
    have hge1 : (1 : RatQ) ≤ normSq (pow ζ a - 1) := by
      have h1 : (1 : RatQ) ≤ 1 - (pow ζ a).re := by
        have hnr : 0 ≤ -(pow ζ a).re := by
          have := RatQ.neg_le_neg hre
          rwa [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at this
        have := RatQ.add_le_add_right hnr 1
        rwa [RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg] at this
      have hsq1 : (1 : RatQ) ≤ (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
        have := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg 1)
        rw [RatQ.mul_one] at this
        exact RatQ.le_trans this (RatQ.mul_le_mul_of_nonneg_right h1 (RatQ.le_trans (RatQ.ofNat_nonneg 1) h1))
      have hns : (1 - (pow ζ a).re) * (1 - (pow ζ a).re) ≤ normSq (pow ζ a - 1) := by
        unfold normSq; simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
        have hneg : ((pow ζ a).re - 1) * ((pow ζ a).re - 1) = (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
          have h' : (pow ζ a).re - 1 = -(1 - (pow ζ a).re) := by
            simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
          rw [h', RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
        rw [hneg]
        have := RatQ.add_le_add_right (RatQ.sq_nonneg ((pow ζ a).im - 0)) ((1 - (pow ζ a).re) * (1 - (pow ζ a).re))
        rwa [RatQ.zero_add, RatQ.add_comm] at this
      exact RatQ.le_trans hsq1 hns
    exact RatQ.le_trans h16_le_1 hge1
  · -- Case 3: `winding t2 a = 3`.
    have hno_early4 : ∀ j, j < M → winding t2 j < 4 := by
      intro j hj
      apply Classical.byContradiction; intro hge4'
      have hwj4 : winding t2 j = 4 := by
        have := winding_mono_k t2 (by omega : j ≤ M); omega
      have hsum_tail : ∀ s, j + s ≤ M →
          ((1 - (pow ζ j).re) + (pow ζ j).im) + RatQ.ofNat s * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) ≤
          (1 - (pow ζ (j + s)).re) + (pow ζ (j + s)).im := by
        intro s hs
        induction s with
        | zero => simp only [Nat.add_zero, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.add_zero]; exact RatQ.le_refl _
        | succ r ih =>
          have hwr4 : winding t2 (j + r) = 4 := by
            have h1' := winding_mono_k t2 (by omega : j ≤ j + r)
            have h2' := winding_mono_k t2 (by omega : j + r ≤ M)
            omega
          have hqr0 : quad (pow ζ (j + r)) = 0 := by rw [← winding_mod_4 t2 (j + r), hwr4]
          have hp := hprogress_Q0 (j + r) hqr0
          have ihr := ih (by omega)
          rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul, ← RatQ.add_assoc]
          exact RatQ.le_trans (RatQ.add_le_add_right ihr _) hp
      have hM_tail := hsum_tail (M - j) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at hM_tail
      have hj_q0 : (0 : RatQ) ≤ (1 - (pow ζ j).re) + (pow ζ j).im := by
        have hqj : quad (pow ζ j) = 0 := by rw [← winding_mod_4 t2 j, hwj4]
        rcases quad_cases (QC.normSq_pow_one hζ_ns j) with ⟨_, _, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · have hre_le1 : (pow ζ j).re ≤ 1 := (RatQ.abs_le_of_sq_le (RatQ.ofNat_nonneg 1) (by
            have := RatQ.sq_nonneg (pow ζ j).im
            have h0 : (pow ζ j).re * (pow ζ j).re ≤ normSq (pow ζ j) := by
              unfold normSq; have := RatQ.add_le_add_right this ((pow ζ j).re * (pow ζ j).re)
              rwa [RatQ.zero_add, RatQ.add_comm] at this
            rw [QC.normSq_pow_one hζ_ns j] at h0; rw [RatQ.ofNat_one, RatQ.mul_one]; exact h0)).2
          have := RatQ.add_le_add (RatQ.sub_nonneg.mpr hre_le1) hi
          rwa [RatQ.add_zero] at this
        · omega
        · omega
        · omega
      have hge_35 : RatQ.ofNat 3 / RatQ.ofNat (5 * M) ≤ (1 - (pow ζ M).re) + (pow ζ M).im := by
        have h1' : RatQ.ofNat 1 * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) ≤
            RatQ.ofNat (M - j) * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) :=
          RatQ.le_trans
            (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff 1 (M - j)).mpr (by omega))
              (RatQ.div_nonneg (RatQ.ofNat_nonneg 3) (RatQ.ofNat_pos (by omega : 0 < 5 * M))))
            (RatQ.mul_le_mul_of_nonneg_left hstep_ge (RatQ.ofNat_nonneg _))
        rw [RatQ.ofNat_one, RatQ.one_mul] at h1'
        have h2' := RatQ.add_le_add hj_q0 h1'
        rw [RatQ.zero_add] at h2'
        exact RatQ.le_trans h2' hM_tail
      have hre_bnd := (QC.normLe_re_bounds hζM_err).1
      have him_bnd := (QC.normLe_im_bounds hζM_err).2
      have h1mre : 1 - (pow ζ M).re ≤ RatQ.ofNat (4 * M) / RatQ.ofNat L := by
        change -(RatQ.ofNat (4 * M) / RatQ.ofNat L) ≤ (pow ζ M).re - 1 at hre_bnd
        have hneg := RatQ.neg_le_neg hre_bnd
        rw [RatQ.neg_neg] at hneg
        have heq : -((pow ζ M).re - 1) = 1 - (pow ζ M).re := by
          simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
        rwa [heq] at hneg
      have him_le : (pow ζ M).im ≤ RatQ.ofNat (4 * M) / RatQ.ofNat L := by
        change (pow ζ M).im - 0 ≤ _ at him_bnd
        rwa [RatQ.sub_eq_add_neg,
            show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
            RatQ.add_zero] at him_bnd
      have hupper := RatQ.add_le_add (RatQ.le_trans h1mre h4ML_le_half) (RatQ.le_trans him_le h4ML_le_half)
      have hcontra := RatQ.le_trans hge_35 hupper
      have h20 := RatQ.ofNat_pos (by omega : 0 < 20 * M)
      have h5 := RatQ.ofNat_pos (by omega : 0 < 5 * M)
      have hsum2 : 1 / RatQ.ofNat (20 * M) + 1 / RatQ.ofNat (20 * M) = RatQ.ofNat 2 / RatQ.ofNat (20 * M) := by
        rw [← RatQ.add_div, ← RatQ.ofNat_one, ← RatQ.ofNat_add 1 1]
      rw [hsum2] at hcontra
      have hm1 := RatQ.mul_le_mul_of_nonneg_right hcontra h20.1
      rw [RatQ.div_mul_cancel _ _ h20.2.symm] at hm1
      have hmul5 : (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) * RatQ.ofNat (20 * M) = RatQ.ofNat 12 := by
        have h20eq : RatQ.ofNat (20 * M) = RatQ.ofNat (5 * M) * RatQ.ofNat 4 := by
          rw [← RatQ.ofNat_mul, show 5 * M * 4 = 20 * M by omega]
        rw [h20eq, ← RatQ.mul_assoc, RatQ.div_mul_cancel _ _ h5.2.symm, ← RatQ.ofNat_mul]
      rw [hmul5] at hm1
      have h12 : 12 ≤ 2 := (RatQ.ofNat_le_iff 12 2).mp hm1
      omega
    have hsum_Q3 : ∀ s, a + s ≤ M →
        ((1 - (pow ζ (a + s)).re) - (pow ζ (a + s)).im) +
        RatQ.ofNat s * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) ≤
        (1 - (pow ζ a).re) - (pow ζ a).im := by
      intro s hs
      induction s with
      | zero => simp only [Nat.add_zero, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.add_zero]; exact RatQ.le_refl _
      | succ r ih =>
        have hwr3 : winding t2 (a + r) = 3 := by
          have h1' := winding_mono_k t2 (by omega : a ≤ a + r)
          have h2' := hno_early4 (a + r) (by omega)
          omega
        have hqr3 : quad (pow ζ (a + r)) = 3 := by rw [← winding_mod_4 t2 (a + r), hwr3]
        have hp := hprogress_Q3 (a + r) hqr3
        have ihr := ih (by omega)
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
        have hcomb : ((1 - (pow ζ (a + r + 1)).re) - (pow ζ (a + r + 1)).im) +
            (RatQ.ofNat r * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2) =
            ((1 - (pow ζ (a + r + 1)).re) - (pow ζ (a + r + 1)).im + (RatQ.ofNat 4 / RatQ.ofNat 5) * t2) +
            RatQ.ofNat r * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) := by ac_rfl
        rw [← Nat.add_assoc a r 1, hcomb]
        exact RatQ.le_trans (RatQ.add_le_add_right hp _) ihr
    have hM_Q3 := hsum_Q3 (M - a) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hM_Q3
    have hd_pos : 1 ≤ d := by simp only [d]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
    have him_M_le : (pow ζ M).im ≤ 1 / RatQ.ofNat (20 * M) := by
      have him_bnd := (QC.normLe_im_bounds hζM_err).2
      change (pow ζ M).im - 0 ≤ _ at him_bnd
      rw [RatQ.sub_eq_add_neg,
          show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero] at him_bnd
      exact RatQ.le_trans him_bnd h4ML_le_half
    have h1mre_M_nn : 0 ≤ 1 - (pow ζ M).re := by
      apply RatQ.sub_nonneg.mpr
      exact (RatQ.abs_le_of_sq_le (RatQ.ofNat_nonneg 1) (by
        have := RatQ.sq_nonneg (pow ζ M).im
        have h0 : (pow ζ M).re * (pow ζ M).re ≤ normSq (pow ζ M) := by
          unfold normSq; have := RatQ.add_le_add_right this ((pow ζ M).re * (pow ζ M).re)
          rwa [RatQ.zero_add, RatQ.add_comm] at this
        rw [QC.normSq_pow_one hζ_ns M] at h0; rw [RatQ.ofNat_one, RatQ.mul_one]; exact h0)).2
    have hM_term : -(1 / RatQ.ofNat (20 * M)) ≤ (1 - (pow ζ M).re) - (pow ζ M).im := by
      have h1' := RatQ.add_le_add h1mre_M_nn (RatQ.neg_le_neg him_M_le)
      rwa [RatQ.zero_add, ← RatQ.sub_eq_add_neg] at h1'
    have hstep_d : RatQ.ofNat (12 * d) / RatQ.ofNat (20 * M) ≤
        RatQ.ofNat (M - a) * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) := by
      have h1' : RatQ.ofNat d * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) ≤
          RatQ.ofNat (M - a) * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) :=
        RatQ.le_trans
          (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff d (M - a)).mpr hd_le_Ma)
            (RatQ.div_nonneg (RatQ.ofNat_nonneg 3) (RatQ.ofNat_pos (by omega : 0 < 5 * M))))
          (RatQ.mul_le_mul_of_nonneg_left hstep_ge (RatQ.ofNat_nonneg _))
      have heq : RatQ.ofNat d * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) =
          RatQ.ofNat (12 * d) / RatQ.ofNat (20 * M) := by
        have h5ne := RatQ.ofNat_ne_zero (by omega : 0 < 5 * M)
        have h4ne := RatQ.ofNat_ne_zero (by omega : 0 < 4)
        have h20ne := RatQ.ofNat_ne_zero (by omega : 0 < 20 * M)
        have h12d : RatQ.ofNat (12 * d) = RatQ.ofNat 4 * (RatQ.ofNat d * RatQ.ofNat 3) := by
          rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul, show 4 * (d * 3) = 12 * d by omega]
        have h20M : RatQ.ofNat (20 * M) = RatQ.ofNat 4 * RatQ.ofNat (5 * M) := by
          rw [← RatQ.ofNat_mul, show 4 * (5 * M) = 20 * M by omega]
        rw [h12d, h20M, ← RatQ.div_mul_div _ _ _ _ h4ne h5ne, RatQ.div_self _ h4ne, RatQ.one_mul]
        change RatQ.ofNat d * (RatQ.ofNat 3 * (RatQ.ofNat (5 * M)).inv) =
            (RatQ.ofNat d * RatQ.ofNat 3) * (RatQ.ofNat (5 * M)).inv
        rw [RatQ.mul_assoc]
      rwa [heq] at h1'
    have hL1_Q3 : RatQ.ofNat d / RatQ.ofNat (2 * M) ≤ (1 - (pow ζ a).re) - (pow ζ a).im := by
      have hcomb := RatQ.le_trans (RatQ.add_le_add hM_term hstep_d) hM_Q3
      have hsub : RatQ.ofNat d / RatQ.ofNat (2 * M) ≤
          -(1 / RatQ.ofNat (20 * M)) + RatQ.ofNat (12 * d) / RatQ.ofNat (20 * M) := by
        have h1' : -(1 / RatQ.ofNat (20 * M)) + RatQ.ofNat (12 * d) / RatQ.ofNat (20 * M) =
            RatQ.ofNat (12 * d - 1) / RatQ.ofNat (20 * M) := by
          rw [RatQ.add_comm, ← RatQ.sub_eq_add_neg, ← RatQ.sub_div]
          congr 1
          have h12eq : RatQ.ofNat (12 * d) = RatQ.ofNat (12 * d - 1) + 1 := by
            rw [← RatQ.ofNat_one, ← RatQ.ofNat_add, show 12 * d - 1 + 1 = 12 * d by omega]
          rw [h12eq, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
        have h2' : RatQ.ofNat d / RatQ.ofNat (2 * M) = RatQ.ofNat (10 * d) / RatQ.ofNat (20 * M) := by
          have h10ne := RatQ.ofNat_ne_zero (by omega : 0 < 10)
          have h2Mne := RatQ.ofNat_ne_zero (by omega : 0 < 2 * M)
          rw [RatQ.ofNat_mul 10 d, show RatQ.ofNat (20 * M) = RatQ.ofNat 10 * RatQ.ofNat (2 * M) by
            rw [← RatQ.ofNat_mul, show 10 * (2 * M) = 20 * M by omega]]
          rw [← RatQ.div_mul_div _ _ _ _ h10ne h2Mne, RatQ.div_self _ h10ne, RatQ.one_mul]
        rw [h1', h2']
        exact RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff _ _).mpr (by omega)) (RatQ.ofNat_pos (by omega : 0 < 20 * M))
      exact RatQ.le_trans hsub hcomb
    have hnn : 0 ≤ RatQ.ofNat d / RatQ.ofNat (2 * M) :=
      RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < 2 * M))
    have hsq := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hL1_Q3 hnn)
      (RatQ.mul_le_mul_of_nonneg_right hL1_Q3 (RatQ.le_trans hnn hL1_Q3))
    have hns_eq : (1 - (pow ζ a).re) * (1 - (pow ζ a).re) + (-(pow ζ a).im) * (-(pow ζ a).im) =
        normSq (pow ζ a - 1) := by
      unfold normSq; simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
      have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
      rw [RatQ.sub_eq_add_neg (pow ζ a).im 0, h0, RatQ.add_zero, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
      have hneg : ((pow ζ a).re - 1) * ((pow ζ a).re - 1) = (1 - (pow ζ a).re) * (1 - (pow ζ a).re) := by
        have h1' : (pow ζ a).re - 1 = -(1 - (pow ζ a).re) := by
          simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
        rw [h1', RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
      rw [hneg]
    have h2n := h2sq (1 - (pow ζ a).re) (-(pow ζ a).im)
    rw [hns_eq, ← RatQ.sub_eq_add_neg] at h2n
    have hcomb := RatQ.le_trans hsq h2n
    have h2pos := RatQ.ofNat_pos (by omega : 0 < 2)
    have hdiv := RatQ.div_le_div_of_pos hcomb h2pos
    rw [RatQ.mul_comm (RatQ.ofNat 2), RatQ.mul_div_cancel _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 2))] at hdiv
    have hcoef : (1 / RatQ.ofNat 16) * ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M)) ≤
        ((RatQ.ofNat d / RatQ.ofNat (2 * M)) * (RatQ.ofNat d / RatQ.ofNat (2 * M))) / RatQ.ofNat 2 := by
      have h12 : RatQ.ofNat d / RatQ.ofNat (2 * M) = (1 / RatQ.ofNat 2) * (RatQ.ofNat d / RatQ.ofNat M) := by
        rw [RatQ.ofNat_mul 2 M]
        have := (RatQ.div_mul_div 1 (RatQ.ofNat 2) (RatQ.ofNat d) (RatQ.ofNat M)
          (RatQ.ofNat_ne_zero (by omega : 0 < 2)) (RatQ.ofNat_ne_zero hMpos)).symm
        rwa [RatQ.one_mul] at this
      rw [h12]
      have hrhs : ((1 / RatQ.ofNat 2) * (RatQ.ofNat d / RatQ.ofNat M) *
          ((1 / RatQ.ofNat 2) * (RatQ.ofNat d / RatQ.ofNat M))) / RatQ.ofNat 2 =
          (((1 / RatQ.ofNat 2) * (1 / RatQ.ofNat 2)) / RatQ.ofNat 2) *
          ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M)) := by
        change (((1 / RatQ.ofNat 2) * (RatQ.ofNat d / RatQ.ofNat M)) *
            ((1 / RatQ.ofNat 2) * (RatQ.ofNat d / RatQ.ofNat M))) * (RatQ.ofNat 2).inv =
            (((1 / RatQ.ofNat 2) * (1 / RatQ.ofNat 2)) * (RatQ.ofNat 2).inv) *
            ((RatQ.ofNat d / RatQ.ofNat M) * (RatQ.ofNat d / RatQ.ofNat M))
        ac_rfl
      rw [hrhs]
      have h18 : (1 : RatQ) / RatQ.ofNat 16 ≤ ((1 / RatQ.ofNat 2) * (1 / RatQ.ofNat 2)) / RatQ.ofNat 2 := by
        have heq8 : ((1 / RatQ.ofNat 2) * (1 / RatQ.ofNat 2)) / RatQ.ofNat 2 = RatQ.mk 1 8 (by decide) := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        have heq16 : (1 : RatQ) / RatQ.ofNat 16 = RatQ.mk 1 16 (by decide) := by
          apply qsound; unfold QRaw.equiv RatQ.rawMul RatQ.rawInv; decide
        rw [heq8, heq16]
        change RatQ.rawLe ⟨1, 16, by decide⟩ ⟨1, 8, by decide⟩; unfold RatQ.rawLe; decide
      exact RatQ.mul_le_mul_of_nonneg_right h18 (RatQ.sq_nonneg _)
    exact RatQ.le_trans hcoef hdiv
  · -- Case 4: `winding t2 a = 4` with `a < M` is impossible!
    exfalso
    have hsum_tail : ∀ s, a + s ≤ M →
        ((1 - (pow ζ a).re) + (pow ζ a).im) + RatQ.ofNat s * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) ≤
        (1 - (pow ζ (a + s)).re) + (pow ζ (a + s)).im := by
      intro s hs
      induction s with
      | zero => simp only [Nat.add_zero, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.add_zero]; exact RatQ.le_refl _
      | succ r ih =>
        have hwr4 : winding t2 (a + r) = 4 := by
          have h1' := winding_mono_k t2 (by omega : a ≤ a + r)
          have h2' := winding_mono_k t2 (by omega : a + r ≤ M)
          omega
        have hqr0 : quad (pow ζ (a + r)) = 0 := by rw [← winding_mod_4 t2 (a + r), hwr4]
        have hp := hprogress_Q0 (a + r) hqr0
        have ihr := ih (by omega)
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul, ← RatQ.add_assoc]
        exact RatQ.le_trans (RatQ.add_le_add_right ihr _) hp
    have hM_tail := hsum_tail (M - a) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hM_tail
    have ha_q0 : (0 : RatQ) ≤ (1 - (pow ζ a).re) + (pow ζ a).im := by
      have hqa : quad (pow ζ a) = 0 := by rw [← winding_mod_4 t2 a, hw4']
      rcases quad_cases (QC.normSq_pow_one hζ_ns a) with ⟨_, _, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have hre_le1 : (pow ζ a).re ≤ 1 := (RatQ.abs_le_of_sq_le (RatQ.ofNat_nonneg 1) (by
          have := RatQ.sq_nonneg (pow ζ a).im
          have h0 : (pow ζ a).re * (pow ζ a).re ≤ normSq (pow ζ a) := by
            unfold normSq; have := RatQ.add_le_add_right this ((pow ζ a).re * (pow ζ a).re)
            rwa [RatQ.zero_add, RatQ.add_comm] at this
          rw [QC.normSq_pow_one hζ_ns a] at h0; rw [RatQ.ofNat_one, RatQ.mul_one]; exact h0)).2
        have := RatQ.add_le_add (RatQ.sub_nonneg.mpr hre_le1) hi
        rwa [RatQ.add_zero] at this
      · omega
      · omega
      · omega
    have hge_35 : RatQ.ofNat 3 / RatQ.ofNat (5 * M) ≤ (1 - (pow ζ M).re) + (pow ζ M).im := by
      have h1' : RatQ.ofNat 1 * (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) ≤
          RatQ.ofNat (M - a) * ((RatQ.ofNat 4 / RatQ.ofNat 5) * t2) :=
        RatQ.le_trans
          (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff 1 (M - a)).mpr (by omega))
            (RatQ.div_nonneg (RatQ.ofNat_nonneg 3) (RatQ.ofNat_pos (by omega : 0 < 5 * M))))
          (RatQ.mul_le_mul_of_nonneg_left hstep_ge (RatQ.ofNat_nonneg _))
      rw [RatQ.ofNat_one, RatQ.one_mul] at h1'
      have h2' := RatQ.add_le_add ha_q0 h1'
      rw [RatQ.zero_add] at h2'
      exact RatQ.le_trans h2' hM_tail
    have hre_bnd := (QC.normLe_re_bounds hζM_err).1
    have him_bnd := (QC.normLe_im_bounds hζM_err).2
    have h1mre : 1 - (pow ζ M).re ≤ RatQ.ofNat (4 * M) / RatQ.ofNat L := by
      change -(RatQ.ofNat (4 * M) / RatQ.ofNat L) ≤ (pow ζ M).re - 1 at hre_bnd
      have hneg := RatQ.neg_le_neg hre_bnd
      rw [RatQ.neg_neg] at hneg
      have heq : -((pow ζ M).re - 1) = 1 - (pow ζ M).re := by
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
      rwa [heq] at hneg
    have him_le : (pow ζ M).im ≤ RatQ.ofNat (4 * M) / RatQ.ofNat L := by
      change (pow ζ M).im - 0 ≤ _ at him_bnd
      rwa [RatQ.sub_eq_add_neg,
          show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero] at him_bnd
    have hupper := RatQ.add_le_add (RatQ.le_trans h1mre h4ML_le_half) (RatQ.le_trans him_le h4ML_le_half)
    have hcontra := RatQ.le_trans hge_35 hupper
    have h20 := RatQ.ofNat_pos (by omega : 0 < 20 * M)
    have h5 := RatQ.ofNat_pos (by omega : 0 < 5 * M)
    have hsum2 : 1 / RatQ.ofNat (20 * M) + 1 / RatQ.ofNat (20 * M) = RatQ.ofNat 2 / RatQ.ofNat (20 * M) := by
      rw [← RatQ.add_div, ← RatQ.ofNat_one, ← RatQ.ofNat_add 1 1]
    rw [hsum2] at hcontra
    have hm1 := RatQ.mul_le_mul_of_nonneg_right hcontra h20.1
    rw [RatQ.div_mul_cancel _ _ h20.2.symm] at hm1
    have hmul5 : (RatQ.ofNat 3 / RatQ.ofNat (5 * M)) * RatQ.ofNat (20 * M) = RatQ.ofNat 12 := by
      have h20eq : RatQ.ofNat (20 * M) = RatQ.ofNat (5 * M) * RatQ.ofNat 4 := by
        rw [← RatQ.ofNat_mul, show 5 * M * 4 = 20 * M by omega]
      rw [h20eq, ← RatQ.mul_assoc, RatQ.div_mul_cancel _ _ h5.2.symm, ← RatQ.ofNat_mul]
    rw [hmul5] at hm1
    have h12 : 12 ≤ 2 := (RatQ.ofNat_le_iff 12 2).mp hm1
    omega

/-! ============================================================================
    SECTION 4: Divisor Specialization, Geometric-Sum Cancellation & Fejér Kernel
    ============================================================================ -/

/-- Exact rational `min(a % N, N - a % N)` chord distance on `ℤ/Nℤ`. -/
def circDist (N : Nat) (a : Int) : Nat :=
  let r := (a % (N : Int)).toNat
  Nat.min r (N - r)

/-- Any divisor `N | M` (`N ≥ 1`) inherits an approximate `N`-th root of unity `ζ_N = ζ^(M/N)`
    with exact geometric-sum cancellation and chord lower bound! -/
theorem divisor_root_props {M L N d : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1))
    (hLpos : 0 < L) :
    let ζN := pow ζ d
    normSq ζN = 1 ∧
    NormLe (pow ζN N - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L) ∧
    (∀ (k : Int),
      NormLe (zpow ζN (k * (N : Int)) - 1) (RatQ.ofNat (4 * M * k.natAbs) / RatQ.ofNat L)) ∧
    (∀ (a : Int), a % (N : Int) ≠ 0 →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (circDist N a) / RatQ.ofNat N) *
        (RatQ.ofNat (circDist N a) / RatQ.ofNat N)) ≤ normSq (zpow ζN a - 1) +
        (RatQ.ofNat (16 * M * (a.natAbs / N + 1)) / RatQ.ofNat L)) := by
  intro ζN
  have hζN_ns : normSq ζN = 1 := QC.normSq_pow_one hns d
  have hζN_N : pow ζN N = pow ζ M := by rw [← QC.pow_mul, ← hM_eq]
  have h1p_all : ∀ m : Nat, pow (1 : QC) m = 1 := fun m => by
    induction m with | zero => rfl | succ r ih => simp only [QC.pow, ih, QC.mul_one]
  have hpow_z : ∀ n : Nat, NormLe (pow (pow ζN N) n - 1)
      (RatQ.ofNat (4 * M * n) / RatQ.ofNat L) := by
    intro n
    have h1 := QC.normLe_pow_sub (QC.normSq_pow_one hζN_ns N) QC.normSq_one
      (by rw [hζN_N]; exact hM_err) n
    rw [h1p_all n] at h1
    have heq : RatQ.ofNat n * (RatQ.ofNat (4 * M) / RatQ.ofNat L) =
        RatQ.ofNat (4 * M * n) / RatQ.ofNat L := by
      change RatQ.ofNat n * (RatQ.ofNat (4 * M) * (RatQ.ofNat L).inv) =
          RatQ.ofNat (4 * M * n) * (RatQ.ofNat L).inv
      rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, Nat.mul_comm]
    rwa [heq] at h1
  have hmulN_proof : ∀ (k : Int),
      NormLe (zpow ζN (k * (N : Int)) - 1) (RatQ.ofNat (4 * M * k.natAbs) / RatQ.ofNat L) := by
    intro k
    by_cases hk : 0 ≤ k
    · have hk_eq : k * (N : Int) = ((k.natAbs * N : Nat) : Int) := by
        have hka : k = (k.natAbs : Int) := by omega
        calc k * (N : Int) = (k.natAbs : Int) * (N : Int) := congrArg (· * (N : Int)) hka
          _ = ((k.natAbs * N : Nat) : Int) := (Int.natCast_mul _ _).symm
      rw [hk_eq]
      have hz : zpow ζN ((k.natAbs * N : Nat) : Int) = pow (pow ζN N) k.natAbs := by
        unfold zpow; simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        rw [Nat.mul_comm, QC.pow_mul]
      rw [hz]; exact hpow_z k.natAbs
    · have hk_eq : -(k * (N : Int)) = ((k.natAbs * N : Nat) : Int) := by
        have hka : -k = (k.natAbs : Int) := by omega
        calc -(k * (N : Int)) = (-k) * (N : Int) := (Int.neg_mul _ _).symm
          _ = (k.natAbs : Int) * (N : Int) := by rw [hka]
          _ = ((k.natAbs * N : Nat) : Int) := (Int.natCast_mul _ _).symm
      have hneg : normSq (zpow ζN (k * (N : Int)) - 1) =
          normSq (zpow ζN (-(k * (N : Int))) - 1) := by
        have h1 : zpow ζN (-(k * (N : Int))) - 1 = conj (zpow ζN (k * (N : Int)) - 1) := by
          rw [QC.zpow_neg]
          apply QC.ext <;> simp only [QC.conj_re, QC.conj_im, QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
          have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
          simp only [RatQ.sub_eq_add_neg, h0, RatQ.add_zero]
        rw [h1, QC.normSq_conj]
      have hz : zpow ζN (-(k * (N : Int))) = pow (pow ζN N) k.natAbs := by
        rw [hk_eq]; unfold zpow; simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        rw [Nat.mul_comm, QC.pow_mul]
      have hb := hpow_z k.natAbs
      exact ⟨hb.1, by rw [hneg, hz]; exact hb.2⟩
  refine ⟨hζN_ns, by rw [hζN_N]; exact hM_err, hmulN_proof, ?_⟩
  · intro a ha_ne
    have hNpos : 0 < N := by omega
    have hdpos : 0 < d := by omega
    have hMpos : 0 < M := by rw [hM_eq]; exact Nat.mul_pos hdpos hNpos
    let r := (a % (N : Int)).toNat
    have hr_lt : r < N := by
      have hm := Int.emod_lt_of_pos a (by omega : (0 : Int) < (N : Int))
      have hm0 := Int.emod_nonneg a (by omega : (N : Int) ≠ 0)
      omega
    have hr_pos : 1 ≤ r := by
      have hm0 := Int.emod_nonneg a (by omega : (N : Int) ≠ 0)
      omega
    have hq_def : a = (a / (N : Int)) * (N : Int) + (r : Int) := by
      have hdm := Int.mul_ediv_add_emod a (N : Int)
      have hm0 := Int.emod_nonneg a (by omega : (N : Int) ≠ 0)
      have hr_cast : (r : Int) = a % (N : Int) := by omega
      rw [Int.mul_comm, ← hr_cast] at hdm; exact hdm.symm
    have hdr_pos : 1 ≤ d * r := Nat.mul_pos hdpos hr_pos
    have hdr_lt : d * r < M := by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_left hr_lt hdpos
    have hch := hchord (d * r) hdr_pos hdr_lt
    have hmin_eq : Nat.min (d * r) (M - d * r) = d * circDist N a := by
      have hsub : M - d * r = d * (N - r) := by rw [hM_eq, Nat.mul_sub]
      rw [hsub]; unfold circDist
      change Nat.min (d * r) (d * (N - r)) = d * Nat.min r (N - r)
      by_cases hle : r ≤ N - r
      · have hle' : d * r ≤ d * (N - r) := Nat.mul_le_mul_left d hle
        simp only [Nat.min_def, hle, hle', ↓reduceIte]
      · have hgt' : ¬(d * r ≤ d * (N - r)) := fun h => hle (Nat.le_of_mul_le_mul_left h hdpos)
        simp only [Nat.min_def, hle, hgt', ↓reduceIte]
    have hratio : RatQ.ofNat (Nat.min (d * r) (M - d * r)) / RatQ.ofNat M =
        RatQ.ofNat (circDist N a) / RatQ.ofNat N := by
      rw [hmin_eq, hM_eq, RatQ.ofNat_mul d, RatQ.ofNat_mul d]
      rw [← RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero hdpos) (RatQ.ofNat_ne_zero hNpos),
          RatQ.div_self _ (RatQ.ofNat_ne_zero hdpos), RatQ.one_mul]
    rw [hratio, QC.pow_mul] at hch
    let q := a / (N : Int)
    have hq_abs : q.natAbs ≤ a.natAbs / N + 1 := by
      have hmul_le : q.natAbs * N ≤ a.natAbs + N := by
        have hqN : (q.natAbs * N : Nat) = (q * (N : Int)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hsub : q * (N : Int) = a - (r : Int) := by
          have := hq_def; simp only [q] at *; omega
        have htri : (q * (N : Int)).natAbs ≤ a.natAbs + r := by
          rw [hsub]; omega
        omega
      have hdiv := Nat.div_le_div_right (c := N) hmul_le
      rw [Nat.mul_div_cancel _ hNpos, Nat.add_div_right _ hNpos] at hdiv
      exact hdiv
    have hpow_z' : NormLe (zpow ζN (q * (N : Int)) - 1) (RatQ.ofNat (4 * M * q.natAbs) / RatQ.ofNat L) :=
      hmulN_proof q
    let E := RatQ.ofNat (4 * M * q.natAbs) / RatQ.ofNat L
    have hdiff_vu : NormLe (zpow ζN a - pow ζN r) E := by
      have hfac : zpow ζN a - pow ζN r = pow ζN r * (zpow ζN (q * (N : Int)) - 1) := by
        have hza : zpow ζN a = zpow ζN (q * (N : Int)) * zpow ζN (r : Int) := by
          have : a = q * (N : Int) + (r : Int) := hq_def
          rw [this, QC.zpow_add hζN_ns]
        have hzr : zpow ζN (r : Int) = pow ζN r := by unfold zpow; simp
        rw [hza, hzr, QC.mul_comm, QC.mul_sub, QC.mul_one]
      rw [hfac]
      have h1 := QC.normLe_mul (QC.normLe_of_normSq_one (QC.normSq_pow_one hζN_ns r)) hpow_z'
      rwa [RatQ.one_mul] at h1
    have hns_sub : normSq (pow ζN r - 1) - normSq (zpow ζN a - 1) =
        RatQ.ofNat 2 * ((zpow ζN a).re - (pow ζN r).re) := by
      have h1 : ∀ w : QC, normSq w = 1 → normSq (w - 1) = RatQ.ofNat 2 - RatQ.ofNat 2 * w.re := by
        intro w hw
        unfold normSq at hw ⊢
        simp only [QC.sub_re, QC.sub_im, QC.one_re, QC.one_im]
        have h0 : -(0 : RatQ) = 0 := by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp
        have h2 : RatQ.ofNat 2 = 1 + 1 := by rw [RatQ.ofNat_add 1 1, RatQ.ofNat_one]
        rw [RatQ.sub_eq_add_neg w.im 0, h0, RatQ.add_zero, h2]
        rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.add_mul, RatQ.mul_one, RatQ.one_mul]
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
        calc w.re * w.re + -w.re + (-w.re + 1) + w.im * w.im
            = (w.re * w.re + w.im * w.im) + 1 + (-w.re + -w.re) := by ac_rfl
          _ = 1 + 1 + (-w.re + -w.re) := by rw [hw]
      rw [h1 (pow ζN r) (QC.normSq_pow_one hζN_ns r), h1 (zpow ζN a) (QC.normSq_zpow_one hζN_ns a),
          RatQ.mul_sub]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      have h2c : RatQ.ofNat 2 + -(RatQ.ofNat 2) = 0 := RatQ.add_neg_cancel _
      calc RatQ.ofNat 2 + -(RatQ.ofNat 2 * (pow ζN r).re) +
            (-(RatQ.ofNat 2) + RatQ.ofNat 2 * (zpow ζN a).re)
          = RatQ.ofNat 2 * (zpow ζN a).re + -(RatQ.ofNat 2 * (pow ζN r).re) +
            (RatQ.ofNat 2 + -(RatQ.ofNat 2)) := by ac_rfl
        _ = RatQ.ofNat 2 * (zpow ζN a).re + -(RatQ.ofNat 2 * (pow ζN r).re) := by rw [h2c, RatQ.add_zero]
    have hre_le := (QC.normLe_re_bounds hdiff_vu).2
    have hdiff_le : normSq (pow ζN r - 1) - normSq (zpow ζN a - 1) ≤
        RatQ.ofNat (16 * M * (a.natAbs / N + 1)) / RatQ.ofNat L := by
      rw [hns_sub]
      have h1 := RatQ.mul_le_mul_of_nonneg_left hre_le (RatQ.ofNat_nonneg 2)
      have h2 : RatQ.ofNat 2 * E ≤ RatQ.ofNat (16 * M * (a.natAbs / N + 1)) / RatQ.ofNat L := by
        simp only [E]
        change RatQ.ofNat 2 * (RatQ.ofNat (4 * M * q.natAbs) * (RatQ.ofNat L).inv) ≤
            RatQ.ofNat (16 * M * (a.natAbs / N + 1)) * (RatQ.ofNat L).inv
        rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
        apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
        apply (RatQ.ofNat_le_iff _ _).mpr
        have hm1 : 2 * (4 * M * q.natAbs) = 8 * M * q.natAbs := by
          calc 2 * (4 * M * q.natAbs) = (2 * 4) * M * q.natAbs := by ac_rfl
            _ = 8 * M * q.natAbs := rfl
        have hm2 : 8 * M * q.natAbs ≤ 8 * M * (a.natAbs / N + 1) := Nat.mul_le_mul_left _ hq_abs
        have hm3 : 8 * M * (a.natAbs / N + 1) ≤ 16 * M * (a.natAbs / N + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact RatQ.le_trans h1 h2
    have hfinal := RatQ.add_le_add_right hdiff_le (normSq (zpow ζN a - 1))
    rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-(normSq (zpow ζN a - 1))),
        RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_comm] at hfinal
    exact RatQ.le_trans hch hfinal

/-- Exact geometric-sum cancellation on `ℤ/Nℤ` for `ζN = ζ^d` (`M = d * N`) and `N ∤ a`:
    whenever `L ≥ 512 * M^3 * (|a| + 1)`, `NormLe (∑_{z=0}^{N-1} ζN^(a*z)) (32 * M² * |a| / L)`. -/
theorem geom_sum_cancel {M L N d : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1))
    (a : Int) (ha_ne : a % (N : Int) ≠ 0)
    (hL_big : 512 * M * M * M * (a.natAbs + 1) ≤ L) :
    let ζN := pow ζ d
    NormLe (sumList ((List.range N).map (fun z : Nat => zpow ζN (a * (z : Int)))))
      (RatQ.ofNat (32 * M * M * a.natAbs) / RatQ.ofNat L) := by
  intro ζN
  obtain ⟨hζN_ns, _, hmulN, hch_a⟩ := divisor_root_props hN hd hM_eq hns hM_err hchord hLpos
  let w := zpow ζN a
  have hzpow_nat : ∀ (u : QC) (n : Nat), zpow u (n : Int) = pow u n := fun u n => by
    unfold zpow; simp
  have hmap_eq : (List.range N).map (fun z : Nat => zpow ζN (a * (z : Int))) =
      (List.range N).map (fun z : Nat => pow w z) := by
    apply List.map_congr_left
    intro z _
    rw [QC.zpow_mul hζN_ns a (z : Int), hzpow_nat]
  rw [hmap_eq]
  let S := sumList ((List.range N).map (fun z : Nat => pow w z))
  have hgeom := QC.geom_sum_mul w N
  have hwN : pow w N = zpow ζN (a * (N : Int)) := by
    rw [QC.zpow_mul hζN_ns a (N : Int), hzpow_nat]
  rw [hwN] at hgeom
  have hnum := hmulN a
  have hcd_ge1 : 1 ≤ circDist N a := by
    unfold circDist; dsimp only
    have hm0 := Int.emod_nonneg a (by omega : (N : Int) ≠ 0)
    have hmlt := Int.emod_lt_of_pos a (by omega : (0 : Int) < (N : Int))
    have h1 : 1 ≤ (a % (N : Int)).toNat := by omega
    have h2 : 1 ≤ N - (a % (N : Int)).toNat := by omega
    exact Nat.le_min.mpr ⟨h1, h2⟩
  have hch1 := hch_a a ha_ne
  have hd_pos : 0 < d := by omega
  have hN_le_M : N ≤ M := by
    rw [hM_eq]; calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ d * N := Nat.mul_le_mul_right N hd_pos
  have hNN_pos : 0 < N * N := Nat.mul_pos (by omega) (by omega)
  have h32NN_pos : 0 < 32 * N * N := by
    have : 32 * N * N = 32 * (N * N) := Nat.mul_assoc _ _ _
    rw [this]; exact Nat.mul_pos (by omega) hNN_pos
  have h16NN_pos : 0 < 16 * N * N := by
    have : 16 * N * N = 16 * (N * N) := Nat.mul_assoc _ _ _
    rw [this]; exact Nat.mul_pos (by omega) hNN_pos
  have hlb_1 : (1 : RatQ) / RatQ.ofNat (16 * N * N) ≤
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (circDist N a) / RatQ.ofNat N) *
        (RatQ.ofNat (circDist N a) / RatQ.ofNat N)) := by
    have h1 : (1 : RatQ) / RatQ.ofNat N ≤ RatQ.ofNat (circDist N a) / RatQ.ofNat N := by
      have := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 1 _).mpr hcd_ge1) (RatQ.ofNat_pos (by omega : 0 < N))
      rwa [RatQ.ofNat_one] at this
    have hnn : (0 : RatQ) ≤ 1 / RatQ.ofNat N := by
      have := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < N))
      rwa [RatQ.ofNat_one] at this
    have hsq := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h1 hnn)
      (RatQ.mul_le_mul_of_nonneg_right h1 (RatQ.le_trans hnn h1))
    have hmul := RatQ.mul_le_mul_of_nonneg_left hsq
      (by have := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < 16)); rwa [RatQ.ofNat_one] at this)
    have hlhs : (1 / RatQ.ofNat 16) * ((1 / RatQ.ofNat N) * (1 / RatQ.ofNat N)) =
        1 / RatQ.ofNat (16 * N * N) := by
      have h16ne := RatQ.ofNat_ne_zero (by omega : 0 < 16)
      have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
      have hNNne := RatQ.ofNat_ne_zero hNN_pos
      rw [RatQ.div_mul_div _ _ _ _ hNne hNne, RatQ.one_mul, ← RatQ.ofNat_mul,
          RatQ.div_mul_div _ _ _ _ h16ne hNNne, RatQ.one_mul, ← RatQ.ofNat_mul,
          show 16 * (N * N) = 16 * N * N from (Nat.mul_assoc 16 N N).symm]
    rwa [hlhs] at hmul
  have herr_le : RatQ.ofNat (16 * M * (a.natAbs / N + 1)) / RatQ.ofNat L ≤
      1 / RatQ.ofNat (32 * N * N) := by
    have h1 : 16 * M * (a.natAbs / N + 1) * (32 * N * N) ≤ L := by
      have ha_le : a.natAbs / N + 1 ≤ a.natAbs + 1 := by
        have := Nat.div_le_self a.natAbs N; omega
      have hNN : N * N ≤ M * M := Nat.mul_le_mul hN_le_M hN_le_M
      have hstep1 : 16 * M * (a.natAbs / N + 1) * (32 * N * N) =
          512 * M * (N * N) * (a.natAbs / N + 1) := by
        have h16_32 : 16 * 32 = 512 := rfl
        calc 16 * M * (a.natAbs / N + 1) * (32 * N * N)
            = (16 * 32) * M * (N * N) * (a.natAbs / N + 1) := by ac_rfl
          _ = 512 * M * (N * N) * (a.natAbs / N + 1) := by rw [h16_32]
      rw [hstep1]
      have hstep2 : 512 * M * (N * N) * (a.natAbs / N + 1) ≤
          512 * M * (M * M) * (a.natAbs + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (512 * M) hNN) ha_le
      have hstep3 : 512 * M * (M * M) * (a.natAbs + 1) = 512 * M * M * M * (a.natAbs + 1) := by ac_rfl
      omega
    have hLposQ := RatQ.ofNat_pos hLpos
    have h32pos := RatQ.ofNat_pos h32NN_pos
    apply (RatQ.div_le_iff hLposQ).mpr
    have hq : RatQ.ofNat (16 * M * (a.natAbs / N + 1)) * RatQ.ofNat (32 * N * N) ≤ RatQ.ofNat L := by
      rw [← RatQ.ofNat_mul]; exact (RatQ.ofNat_le_iff _ _).mpr h1
    have hd' := RatQ.div_le_div_of_pos hq h32pos
    rw [RatQ.mul_div_cancel _ _ h32pos.2.symm] at hd'
    have heq : RatQ.ofNat L / RatQ.ofNat (32 * N * N) =
        (1 / RatQ.ofNat (32 * N * N)) * RatQ.ofNat L := by
      change RatQ.ofNat L * (RatQ.ofNat (32 * N * N)).inv =
          (1 * (RatQ.ofNat (32 * N * N)).inv) * RatQ.ofNat L
      rw [RatQ.one_mul, RatQ.mul_comm]
    rwa [heq] at hd'
  have hw_lb : (1 : RatQ) / RatQ.ofNat (32 * N * N) ≤ normSq (w - 1) := by
    have hhalf : (1 : RatQ) / RatQ.ofNat (32 * N * N) + 1 / RatQ.ofNat (32 * N * N) =
        1 / RatQ.ofNat (16 * N * N) := by
      rw [← RatQ.add_div, ← RatQ.ofNat_one, ← RatQ.ofNat_add]
      have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
      have h16ne := RatQ.ofNat_ne_zero h16NN_pos
      have h32 : RatQ.ofNat (32 * N * N) = RatQ.ofNat 2 * RatQ.ofNat (16 * N * N) := by
        rw [← RatQ.ofNat_mul]
        congr 1
        calc 32 * N * N = (2 * 16) * N * N := rfl
          _ = 2 * (16 * N * N) := by ac_rfl
      rw [h32]
      have := RatQ.div_mul_div (RatQ.ofNat 2) (RatQ.ofNat 2) 1 (RatQ.ofNat (16 * N * N)) h2ne h16ne
      rw [RatQ.div_self _ h2ne, RatQ.one_mul, RatQ.mul_one] at this
      exact this.symm
    have htot := RatQ.le_trans hlb_1 hch1
    rw [← hhalf] at htot
    have h1 := RatQ.add_le_add_right herr_le (normSq (w - 1))
    rw [RatQ.add_comm (1 / RatQ.ofNat (32 * N * N)), RatQ.add_comm (RatQ.ofNat _ / RatQ.ofNat L)] at h1
    have h2 := RatQ.le_trans htot h1
    have h3 := RatQ.add_le_add_right h2 (-(1 / RatQ.ofNat (32 * N * N)))
    rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero,
        RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h3
    exact h3
  refine ⟨RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos), ?_⟩
  have hprod_le : normSq (w - 1) * normSq S ≤
      (RatQ.ofNat (4 * M * a.natAbs) / RatQ.ofNat L) * (RatQ.ofNat (4 * M * a.natAbs) / RatQ.ofNat L) := by
    rw [← QC.normSq_mul, hgeom]; exact hnum.2
  have h1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hw_lb (QC.normSq_nonneg S)) hprod_le
  have h32pos := RatQ.ofNat_pos h32NN_pos
  have hmul := RatQ.mul_le_mul_of_nonneg_left h1 h32pos.1
  have hlhs : RatQ.ofNat (32 * N * N) * ((1 / RatQ.ofNat (32 * N * N)) * normSq S) = normSq S := by
    rw [← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat (32 * N * N)),
        RatQ.div_mul_cancel 1 _ h32pos.2.symm, RatQ.one_mul]
  rw [hlhs] at hmul
  have hrhs_le : RatQ.ofNat (32 * N * N) *
      ((RatQ.ofNat (4 * M * a.natAbs) / RatQ.ofNat L) * (RatQ.ofNat (4 * M * a.natAbs) / RatQ.ofNat L)) ≤
      (RatQ.ofNat (32 * M * M * a.natAbs) / RatQ.ofNat L) * (RatQ.ofNat (32 * M * M * a.natAbs) / RatQ.ofNat L) := by
    have hLne := RatQ.ofNat_ne_zero hLpos
    have hLLpos := RatQ.ofNat_pos (Nat.mul_pos hLpos hLpos)
    rw [RatQ.div_mul_div _ _ _ _ hLne hLne, RatQ.div_mul_div _ _ _ _ hLne hLne,
        ← RatQ.ofNat_mul L L]
    have h1' : RatQ.ofNat (32 * N * N) *
        ((RatQ.ofNat (4 * M * a.natAbs) * RatQ.ofNat (4 * M * a.natAbs)) / RatQ.ofNat (L * L)) =
        RatQ.ofNat (32 * N * N * ((4 * M * a.natAbs) * (4 * M * a.natAbs))) / RatQ.ofNat (L * L) := by
      change RatQ.ofNat (32 * N * N) * ((RatQ.ofNat _ * RatQ.ofNat _) * (RatQ.ofNat (L * L)).inv) =
          RatQ.ofNat _ * (RatQ.ofNat (L * L)).inv
      rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
    rw [h1', ← RatQ.ofNat_mul (32 * M * M * a.natAbs)]
    apply RatQ.div_le_div_of_pos _ hLLpos
    apply (RatQ.ofNat_le_iff _ _).mpr
    have hNN : N * N ≤ M * M := Nat.mul_le_mul hN_le_M hN_le_M
    have hL_rew : 32 * N * N * ((4 * M * a.natAbs) * (4 * M * a.natAbs)) =
        512 * (N * N) * (M * M * (a.natAbs * a.natAbs)) := by
      have hc : 32 * 4 * 4 = 512 := rfl
      calc 32 * N * N * ((4 * M * a.natAbs) * (4 * M * a.natAbs))
          = (32 * 4 * 4) * (N * N) * (M * M * (a.natAbs * a.natAbs)) := by ac_rfl
        _ = 512 * (N * N) * (M * M * (a.natAbs * a.natAbs)) := by rw [hc]
    have hR_rew : (32 * M * M * a.natAbs) * (32 * M * M * a.natAbs) =
        1024 * (M * M) * (M * M * (a.natAbs * a.natAbs)) := by
      have hc : 32 * 32 = 1024 := rfl
      calc (32 * M * M * a.natAbs) * (32 * M * M * a.natAbs)
          = (32 * 32) * (M * M) * (M * M * (a.natAbs * a.natAbs)) := by ac_rfl
        _ = 1024 * (M * M) * (M * M * (a.natAbs * a.natAbs)) := by rw [hc]
    rw [hL_rew, hR_rew]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hNN)
  exact RatQ.le_trans hmul hrhs_le

/-! ============================================================================
    SECTION 5: Exact Discrete Fejér Kernel on `ℤ/Nℤ` (Pure `RatQ`, Zero `Real`)
    ============================================================================ -/

/-- Discrete Fejér kernel of degree `H ≥ 1` evaluated at `u : Int`:
    `fejerK ζN H u = (1 / H) * normSq (∑_{j=0}^{H-1} zpow ζN (j * u))`. -/
def fejerK (ζN : QC) (H : Nat) (u : Int) : RatQ :=
  (1 / RatQ.ofNat H) * normSq (sumList ((List.range H).map (fun j : Nat => zpow ζN ((j : Int) * u))))

theorem fejerK_nonneg (ζN : QC) (H : Nat) (hH : 1 ≤ H) (u : Int) :
    (0 : RatQ) ≤ fejerK ζN H u :=
  RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega)))
    (QC.normSq_nonneg _)

/-- Exact Fourier expansion of the discrete Fejér kernel in pure `RatQ`:
    `fejerK ζN H u = ∑_{h = -(H-1)}^{H-1} (1 - |h|/H) * (zpow ζN (h * u)).re`. -/
theorem fejerK_fourier_expansion {ζN : QC} (hns : normSq ζN = 1) (H : Nat) (hH : 1 ≤ H) (u : Int) :
    fejerK ζN H u =
      sumRat ((List.range (2 * H - 1)).map (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * u)).re)) := by
  let w := zpow ζN u
  have hw_ns : normSq w = 1 := QC.normSq_zpow_one hns u
  have hmap_w : ∀ l : List Nat, l.map (fun j : Nat => zpow ζN ((j : Int) * u)) = l.map (fun j : Nat => zpow w (j : Int)) := by
    intro l; apply List.map_congr_left; intro j _
    rw [Int.mul_comm, QC.zpow_mul hns u (j : Int)]
  have hconj_sum : ∀ l : List QC, conj (sumList l) = sumList (l.map conj) := by
    intro l; induction l with
    | nil => exact QC.ext rfl (by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp)
    | cons a t ih =>
      simp only [sumList, List.map_cons]
      apply QC.ext <;> simp only [QC.conj_re, QC.conj_im, QC.add_re, QC.add_im, ← ih, RatQ.neg_add]
  have hns_sum : ∀ l : List QC,
      normSq (sumList l) = sumRat (l.flatMap (fun a => l.map (fun b => (a * conj b).re))) := by
    intro l
    have h1 : normSq (sumList l) = (sumList l * conj (sumList l)).re := by
      rw [QC.mul_conj_self]
    rw [h1, hconj_sum]
    have hmul_sum : ∀ (l1 l2 : List QC),
        (sumList l1 * sumList l2).re = sumRat (l1.flatMap (fun a => l2.map (fun b => (a * b).re))) := by
      intro l1 l2
      induction l1 with
      | nil => simp [sumList, QC.zero_mul, sumRat]
      | cons a t ih =>
        simp only [sumList, QC.add_mul, List.flatMap_cons, sumRat_append]
        change (a * sumList l2).re + (sumList t * sumList l2).re = _
        rw [ih, QC.sumList_mul_left, QC.sumList_re, List.map_map]
        rfl
    rw [hmul_sum l (l.map conj)]
    congr 1
    have hfm : ∀ l1 : List QC, l1.flatMap (fun a => (l.map conj).map (fun b => (a * b).re)) =
        l1.flatMap (fun a => l.map (fun b => (a * conj b).re)) := by
      intro l1; induction l1 with
      | nil => rfl
      | cons a t ih => simp only [List.flatMap_cons, ih]; rw [List.map_map]; rfl
    exact hfm l
  have hdouble : normSq (sumList ((List.range H).map (fun j : Nat => zpow w (j : Int)))) =
      sumRat ((List.range H).flatMap (fun j : Nat => (List.range H).map (fun k : Nat =>
        (zpow ζN (((j : Int) - (k : Int)) * u)).re))) := by
    rw [hns_sum]
    congr 1
    have hfl : ∀ l1 : List Nat,
        (l1.map (fun j : Nat => zpow w (j : Int))).flatMap
          (fun a => ((List.range H).map (fun k : Nat => zpow w (k : Int))).map (fun b => (a * conj b).re)) =
        l1.flatMap (fun j : Nat => (List.range H).map (fun k : Nat => (zpow ζN (((j : Int) - (k : Int)) * u)).re)) := by
      intro l1; induction l1 with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ih, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp]
        rw [← QC.zpow_neg, ← QC.zpow_add hw_ns, ← Int.sub_eq_add_neg]
        simp only [w]
        rw [← QC.zpow_mul hns u ((a : Int) - (k : Int)), Int.mul_comm]
    exact hfl (List.range H)
  have hgroup : ∀ (f : Int → RatQ),
      sumRat ((List.range H).flatMap (fun j : Nat => (List.range H).map (fun k : Nat => f ((j : Int) - (k : Int))))) =
      sumRat ((List.range (2 * H - 1)).map (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        RatQ.ofNat (H - h.natAbs) * f h)) := by
    intro f
    have hgen : ∀ m, 1 ≤ m →
        sumRat ((List.range m).flatMap (fun j : Nat => (List.range m).map (fun k : Nat => f ((j : Int) - (k : Int))))) =
        sumRat ((List.range (2 * m - 1)).map (fun idx : Nat =>
          let h : Int := (idx : Int) - ((m - 1 : Nat) : Int)
          RatQ.ofNat (m - h.natAbs) * f h)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero =>
          simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
              sumRat, RatQ.add_zero]
          have h0 : ((0 : Nat) : Int) - ((1 - 1 : Nat) : Int) = 0 := by omega
          rw [h0, Int.natAbs_zero, Nat.sub_zero, RatQ.ofNat_one, RatQ.one_mul]
        | succ r' =>
          let m0 := r' + 1
          have ihm := ih (by omega)
          have hsplit_lhs :
              sumRat ((List.range (m0 + 1)).flatMap (fun j : Nat => (List.range (m0 + 1)).map (fun k : Nat => f ((j : Int) - (k : Int))))) =
              sumRat ((List.range m0).flatMap (fun j : Nat => (List.range m0).map (fun k : Nat => f ((j : Int) - (k : Int))))) +
              sumRat ((List.range (2 * m0 + 1)).map (fun idx : Nat => f ((idx : Int) - (m0 : Int)))) := by
            rw [List.range_succ (n := m0), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, sumRat_append]
            have hfirst : sumRat ((List.range m0).flatMap (fun j : Nat => (List.range m0 ++ [m0]).map (fun k : Nat => f ((j : Int) - (k : Int))))) =
                sumRat ((List.range m0).flatMap (fun j : Nat => (List.range m0).map (fun k : Nat => f ((j : Int) - (k : Int))))) +
                sumRat ((List.range m0).map (fun j : Nat => f ((j : Int) - (m0 : Int)))) := by
              have haux : ∀ l : List Nat,
                  sumRat (l.flatMap (fun j : Nat => (List.range m0 ++ [m0]).map (fun k : Nat => f ((j : Int) - (k : Int))))) =
                  sumRat (l.flatMap (fun j : Nat => (List.range m0).map (fun k : Nat => f ((j : Int) - (k : Int))))) +
                  sumRat (l.map (fun j : Nat => f ((j : Int) - (m0 : Int)))) := by
                intro l; induction l with
                | nil => simp [sumRat, RatQ.add_zero]
                | cons a t iht =>
                  rw [List.flatMap_cons, List.flatMap_cons, List.map_cons, List.map_append,
                      List.map_cons, List.map_nil, sumRat_append, sumRat_append, sumRat_append,
                      sumRat, sumRat, sumRat, RatQ.add_zero, iht]
                  ac_rfl
              exact haux (List.range m0)
            rw [hfirst, RatQ.add_assoc]
            congr 1
            have hsplit_r : List.range (2 * m0 + 1) = List.range m0 ++ (List.range (m0 + 1)).map (fun t : Nat => m0 + t) := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                rw [List.getElem_range, List.getElem_append]
                simp only [List.length_range] at *
                split
                · simp
                · simp; omega
            rw [← List.range_succ (n := m0), hsplit_r, List.map_append, sumRat_append]
            congr 1
            have hrev : ∀ n : Nat,
                sumRat ((List.range (n + 1)).map (fun k : Nat => f ((n : Int) - (k : Int)))) =
                sumRat ((List.range (n + 1)).map (fun t : Nat => f (t : Int))) := by
              intro n
              have hrev_list : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun k : Nat => n - k) := by
                apply List.ext_getElem
                · simp
                · intro i h1 h2
                  simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]
                  omega
              have hsum_rev : ∀ l : List RatQ, sumRat l.reverse = sumRat l := by
                intro l; induction l with
                | nil => rfl
                | cons a t iht =>
                  rw [List.reverse_cons, sumRat_append, iht]; simp [sumRat, RatQ.add_zero, RatQ.add_comm]
              have hmap_rev : ((List.range (n + 1)).map (fun t : Nat => f (t : Int))).reverse =
                  (List.range (n + 1)).map (fun k : Nat => f ((n : Int) - (k : Int))) := by
                rw [← List.map_reverse, hrev_list, List.map_map]
                apply List.map_congr_left
                intro k hk
                have hk_le : k ≤ n := by have := List.mem_range.mp hk; omega
                simp only [Function.comp]
                congr 1; omega
              rw [← hmap_rev, hsum_rev]
            rw [hrev m0, List.map_map]
            congr 1
            apply List.map_congr_left
            intro t _
            simp only [Function.comp]
            congr 1; omega
          rw [hsplit_lhs, ihm]
          have hrange_split : List.range (2 * m0 + 1) =
              0 :: ((List.range (2 * m0 - 1)).map (· + 1) ++ [2 * m0]) := by
            apply List.ext_getElem
            · simp; omega
            · intro i h1 h2
              cases i with
              | zero => simp
              | succ j =>
                simp only [List.getElem_range, List.getElem_cons_succ]
                rw [List.getElem_append]
                split
                · simp
                · rename_i hge
                  simp only [List.length_map, List.length_range] at hge
                  simp only [List.length_range] at h1
                  have hj_eq : j - (2 * m0 - 1) = 0 := by omega
                  simp [hj_eq]; omega
          have hstep_sum : ∀ g : Nat → RatQ,
              sumRat ((List.range (2 * m0 + 1)).map g) =
              g 0 + sumRat ((List.range (2 * m0 - 1)).map (fun j : Nat => g (j + 1))) + g (2 * m0) := by
            intro g
            rw [hrange_split, List.map_cons, List.map_append, List.map_map, List.map_singleton,
                sumRat, sumRat_append, sumRat, sumRat, RatQ.add_zero, RatQ.add_assoc]
            rfl
          rw [show 2 * (m0 + 1) - 1 = 2 * m0 + 1 by omega]
          change sumRat ((List.range (2 * m0 - 1)).map (fun idx : Nat =>
              RatQ.ofNat (m0 - ((idx : Int) - ((m0 - 1 : Nat) : Int)).natAbs) * f ((idx : Int) - ((m0 - 1 : Nat) : Int)))) +
            sumRat ((List.range (2 * m0 + 1)).map (fun idx : Nat => f ((idx : Int) - (m0 : Int)))) =
            sumRat ((List.range (2 * m0 + 1)).map (fun idx : Nat =>
              RatQ.ofNat (m0 + 1 - ((idx : Int) - (m0 : Int)).natAbs) * f ((idx : Int) - (m0 : Int))))
          rw [hstep_sum (fun idx : Nat => f ((idx : Int) - (m0 : Int))),
              hstep_sum (fun idx : Nat => RatQ.ofNat (m0 + 1 - ((idx : Int) - (m0 : Int)).natAbs) * f ((idx : Int) - (m0 : Int)))]
          have h0_eq : RatQ.ofNat (m0 + 1 - (((0 : Nat) : Int) - (m0 : Int)).natAbs) = 1 := by
            have : (((0 : Nat) : Int) - (m0 : Int)).natAbs = m0 := by omega
            rw [this, show m0 + 1 - m0 = 1 by omega]; rfl
          have htop_eq : RatQ.ofNat (m0 + 1 - (((2 * m0 : Nat) : Int) - (m0 : Int)).natAbs) = 1 := by
            have : (((2 * m0 : Nat) : Int) - (m0 : Int)).natAbs = m0 := by omega
            rw [this, show m0 + 1 - m0 = 1 by omega]; rfl
          rw [h0_eq, htop_eq, RatQ.one_mul, RatQ.one_mul]
          have hmid : sumRat ((List.range (2 * m0 - 1)).map (fun j : Nat =>
              RatQ.ofNat (m0 + 1 - (((j + 1 : Nat) : Int) - (m0 : Int)).natAbs) * f (((j + 1 : Nat) : Int) - (m0 : Int)))) =
              sumRat ((List.range (2 * m0 - 1)).map (fun j : Nat =>
                RatQ.ofNat (m0 - ((j : Int) - ((m0 - 1 : Nat) : Int)).natAbs) * f ((j : Int) - ((m0 - 1 : Nat) : Int)))) +
              sumRat ((List.range (2 * m0 - 1)).map (fun j : Nat => f (((j + 1 : Nat) : Int) - (m0 : Int)))) := by
            rw [← QC.sumRat_add]
            congr 1
            apply List.map_congr_left
            intro j hj
            have hj_lt : j < 2 * m0 - 1 := List.mem_range.mp hj
            have hshift : (((j + 1 : Nat) : Int) - (m0 : Int)) = ((j : Int) - ((m0 - 1 : Nat) : Int)) := by omega
            have habs_le : ((j : Int) - ((m0 - 1 : Nat) : Int)).natAbs ≤ m0 := by omega
            rw [hshift]
            have hnat : m0 + 1 - ((j : Int) - ((m0 - 1 : Nat) : Int)).natAbs =
                (m0 - ((j : Int) - ((m0 - 1 : Nat) : Int)).natAbs) + 1 := by omega
            rw [hnat, RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
          rw [hmid]; ac_rfl
    exact hgen H hH
  unfold fejerK
  rw [hmap_w, hdouble, hgroup (fun h => (zpow ζN (h * u)).re), QC.sumRat_mul_left, List.map_map]
  congr 1
  apply List.map_congr_left
  intro idx _
  simp only [Function.comp]
  change (1 / RatQ.ofNat H) * (RatQ.ofNat (H - ((idx : Int) - ((H - 1 : Nat) : Int)).natAbs) * _) =
      (RatQ.ofNat (H - ((idx : Int) - ((H - 1 : Nat) : Int)).natAbs) / RatQ.ofNat H) * _
  rw [← RatQ.mul_assoc]
  congr 1
  change (1 * (RatQ.ofNat H).inv) * RatQ.ofNat _ = RatQ.ofNat _ * (RatQ.ofNat H).inv
  rw [RatQ.one_mul, RatQ.mul_comm]

/-- Exact Fejér tail bound on `ℤ/Nℤ` for `u` with `N ∤ u`:
    `fejerK ζN H u ≤ 128 * N² / (H * circDist(N, u)²)`. -/
theorem fejerK_tail_bound {M L N d H : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N) (hH : 1 ≤ H) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1))
    (u : Int) (hu_ne : u % (N : Int) ≠ 0)
    (hL_big : 512 * M * M * M * (u.natAbs + 1) ≤ L) :
    let ζN := pow ζ d
    fejerK ζN H u ≤
      RatQ.ofNat (128 * N * N) / RatQ.ofNat (H * circDist N u * circDist N u) := by
  intro ζN
  obtain ⟨hζN_ns, _, _, hch_u⟩ := divisor_root_props hN hd hM_eq hns hM_err hchord hLpos
  let w := zpow ζN u
  have hw_ns : normSq w = 1 := QC.normSq_zpow_one hζN_ns u
  have hzpow_nat : ∀ (u : QC) (n : Nat), zpow u (n : Int) = pow u n := fun u n => by
    unfold zpow; simp
  have hmap_eq : (List.range H).map (fun j : Nat => zpow ζN ((j : Int) * u)) =
      (List.range H).map (fun j : Nat => pow w j) := by
    apply List.map_congr_left; intro j _
    rw [Int.mul_comm, QC.zpow_mul hζN_ns u (j : Int), hzpow_nat]
  let S := sumList ((List.range H).map (fun j : Nat => pow w j))
  have hgeom := QC.geom_sum_mul w H
  have hnum_le : normSq (pow w H - 1) ≤ RatQ.ofNat 4 := by
    have h1 := QC.normLe_sub (QC.normLe_of_normSq_one (QC.normSq_pow_one hw_ns H))
      (QC.normLe_of_normSq_one QC.normSq_one)
    have h2 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by rw [← RatQ.ofNat_one, ← RatQ.ofNat_add]
    have h4 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
    rw [h2] at h1
    have hsq := h1.2; rwa [h4] at hsq
  let cd := circDist N u
  have hcd_ge1 : 1 ≤ cd := by
    unfold cd circDist; dsimp only
    have hm0 := Int.emod_nonneg u (by omega : (N : Int) ≠ 0)
    have hmlt := Int.emod_lt_of_pos u (by omega : (0 : Int) < (N : Int))
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have hd_pos : 0 < d := by omega
  have hN_le_M : N ≤ M := by
    rw [hM_eq]; calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ d * N := Nat.mul_le_mul_right N hd_pos
  have hcd_le_N : cd ≤ N := by
    unfold cd circDist; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
  have hN2_pos : 0 < N * N := Nat.mul_pos (by omega) (by omega)
  have h32N2_pos : 0 < 32 * N * N := by
    have : 32 * N * N = 32 * (N * N) := Nat.mul_assoc _ _ _
    rw [this]; exact Nat.mul_pos (by omega) hN2_pos
  have herr_le : RatQ.ofNat (16 * M * (u.natAbs / N + 1)) / RatQ.ofNat L ≤
      (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) := by
    have h1 : (1 : RatQ) / RatQ.ofNat (32 * N * N) ≤
        (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) := by
      have hc : (1 : RatQ) / RatQ.ofNat N ≤ RatQ.ofNat cd / RatQ.ofNat N := by
        have := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 1 cd).mpr hcd_ge1) (RatQ.ofNat_pos (by omega : 0 < N))
        rwa [RatQ.ofNat_one] at this
      have hnn : (0 : RatQ) ≤ 1 / RatQ.ofNat N := by
        have := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < N))
        rwa [RatQ.ofNat_one] at this
      have hsq := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hc hnn)
        (RatQ.mul_le_mul_of_nonneg_right hc (RatQ.le_trans hnn hc))
      have hm := RatQ.mul_le_mul_of_nonneg_left hsq
        (by have := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < 32)); rwa [RatQ.ofNat_one] at this)
      have hlhs : (1 / RatQ.ofNat 32) * ((1 / RatQ.ofNat N) * (1 / RatQ.ofNat N)) =
          1 / RatQ.ofNat (32 * N * N) := by
        have h32ne := RatQ.ofNat_ne_zero (by omega : 0 < 32)
        have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
        have hNNne := RatQ.ofNat_ne_zero hN2_pos
        rw [RatQ.div_mul_div _ _ _ _ hNne hNne, RatQ.one_mul, ← RatQ.ofNat_mul,
            RatQ.div_mul_div _ _ _ _ h32ne hNNne, RatQ.one_mul, ← RatQ.ofNat_mul,
            show 32 * (N * N) = 32 * N * N from (Nat.mul_assoc 32 N N).symm]
      rwa [hlhs] at hm
    apply RatQ.le_trans _ h1
    have hnat : 16 * M * (u.natAbs / N + 1) * (32 * N * N) ≤ L := by
      have ha_le : u.natAbs / N + 1 ≤ u.natAbs + 1 := by
        have := Nat.div_le_self u.natAbs N; omega
      have hNN : N * N ≤ M * M := Nat.mul_le_mul hN_le_M hN_le_M
      have h1' : 16 * M * (u.natAbs / N + 1) * (32 * N * N) =
          512 * M * (N * N) * (u.natAbs / N + 1) := by
        have hc : 16 * 32 = 512 := rfl
        calc 16 * M * (u.natAbs / N + 1) * (32 * N * N)
            = (16 * 32) * M * (N * N) * (u.natAbs / N + 1) := by ac_rfl
          _ = 512 * M * (N * N) * (u.natAbs / N + 1) := by rw [hc]
      rw [h1']
      have h2' : 512 * M * (N * N) * (u.natAbs / N + 1) ≤ 512 * M * (M * M) * (u.natAbs + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (512 * M) hNN) ha_le
      have h3' : 512 * M * (M * M) * (u.natAbs + 1) = 512 * M * M * M * (u.natAbs + 1) := by ac_rfl
      omega
    have h32pos := RatQ.ofNat_pos h32N2_pos
    apply (RatQ.div_le_iff (RatQ.ofNat_pos hLpos)).mpr
    have hq : RatQ.ofNat (16 * M * (u.natAbs / N + 1)) * RatQ.ofNat (32 * N * N) ≤ RatQ.ofNat L := by
      rw [← RatQ.ofNat_mul]; exact (RatQ.ofNat_le_iff _ _).mpr hnat
    have hd' := RatQ.div_le_div_of_pos hq h32pos
    rw [RatQ.mul_div_cancel _ _ h32pos.2.symm] at hd'
    have heq : RatQ.ofNat L / RatQ.ofNat (32 * N * N) =
        (1 / RatQ.ofNat (32 * N * N)) * RatQ.ofNat L := by
      change RatQ.ofNat L * (RatQ.ofNat (32 * N * N)).inv =
          (1 * (RatQ.ofNat (32 * N * N)).inv) * RatQ.ofNat L
      rw [RatQ.one_mul, RatQ.mul_comm]
    rwa [heq] at hd'
  have hw_lb : (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) ≤
      normSq (w - 1) := by
    have hch1 := hch_u u hu_ne
    have hhalf : (1 : RatQ) / RatQ.ofNat 32 + 1 / RatQ.ofNat 32 = 1 / RatQ.ofNat 16 := by
      apply qsound; unfold QRaw.equiv RatQ.rawAdd RatQ.rawMul RatQ.rawInv; decide
    have hsplit : (1 / RatQ.ofNat 16) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) =
        (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) +
        (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) := by
      rw [← hhalf, RatQ.add_mul]
    rw [hsplit] at hch1
    have h1 := RatQ.add_le_add_right herr_le (normSq (w - 1))
    rw [RatQ.add_comm ((1 / RatQ.ofNat 32) * _), RatQ.add_comm (RatQ.ofNat _ / RatQ.ofNat L)] at h1
    have h2 := RatQ.le_trans hch1 h1
    have h3 := RatQ.add_le_add_right h2 (-((1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N))))
    rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero,
        RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h3
    exact h3
  unfold fejerK
  rw [hmap_eq]
  have hprod_le : normSq (w - 1) * normSq S ≤ RatQ.ofNat 4 := by
    rw [← QC.normSq_mul, hgeom]; exact hnum_le
  have h1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hw_lb (QC.normSq_nonneg S)) hprod_le
  have hcd2_pos : 0 < cd * cd := Nat.mul_pos (by omega) (by omega)
  have hHcd2_pos : 0 < H * cd * cd := by
    have : H * cd * cd = H * (cd * cd) := Nat.mul_assoc _ _ _
    rw [this]; exact Nat.mul_pos (by omega) hcd2_pos
  have hrew_lb : (1 / RatQ.ofNat 32) * ((RatQ.ofNat cd / RatQ.ofNat N) * (RatQ.ofNat cd / RatQ.ofNat N)) =
      RatQ.ofNat (cd * cd) / RatQ.ofNat (32 * N * N) := by
    have h32ne := RatQ.ofNat_ne_zero (by omega : 0 < 32)
    have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
    have hN2ne := RatQ.ofNat_ne_zero hN2_pos
    rw [RatQ.div_mul_div _ _ _ _ hNne hNne, ← RatQ.ofNat_mul cd cd, ← RatQ.ofNat_mul N N,
        RatQ.div_mul_div _ _ _ _ h32ne hN2ne, RatQ.one_mul, ← RatQ.ofNat_mul 32 (N * N),
        show 32 * (N * N) = 32 * N * N from (Nat.mul_assoc 32 N N).symm]
  rw [hrew_lb] at h1
  have h32N2_posQ := RatQ.ofNat_pos h32N2_pos
  have hm := RatQ.mul_le_mul_of_nonneg_left h1 h32N2_posQ.1
  have hlhs_m : RatQ.ofNat (32 * N * N) * ((RatQ.ofNat (cd * cd) / RatQ.ofNat (32 * N * N)) * normSq S) =
      RatQ.ofNat (cd * cd) * normSq S := by
    rw [← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat (32 * N * N)),
        RatQ.div_mul_cancel _ _ h32N2_posQ.2.symm]
  have hrhs_m : RatQ.ofNat (32 * N * N) * RatQ.ofNat 4 = RatQ.ofNat (128 * N * N) := by
    rw [← RatQ.ofNat_mul]
    congr 1
    have hc : 32 * 4 = 128 := rfl
    calc 32 * N * N * 4 = (32 * 4) * N * N := by ac_rfl
      _ = 128 * N * N := by rw [hc]
  rw [hlhs_m, hrhs_m] at hm
  have hdiv := RatQ.div_le_div_of_pos hm (RatQ.ofNat_pos hHcd2_pos)
  have hlhs_d : (RatQ.ofNat (cd * cd) * normSq S) / RatQ.ofNat (H * cd * cd) =
      (1 / RatQ.ofNat H) * normSq S := by
    have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
    have hcd2ne := RatQ.ofNat_ne_zero hcd2_pos
    have hHcd_eq : RatQ.ofNat (H * cd * cd) = RatQ.ofNat (cd * cd) * RatQ.ofNat H := by
      rw [← RatQ.ofNat_mul, show cd * cd * H = H * cd * cd by ac_rfl]
    rw [hHcd_eq, ← RatQ.div_mul_div (RatQ.ofNat (cd * cd)) (RatQ.ofNat (cd * cd)) (normSq S) (RatQ.ofNat H) hcd2ne hHne,
        RatQ.div_self _ hcd2ne, RatQ.one_mul]
    change normSq S * (RatQ.ofNat H).inv = (1 * (RatQ.ofNat H).inv) * normSq S
    rw [RatQ.one_mul, RatQ.mul_comm]
  rwa [hlhs_d] at hdiv

/-- Pure-`RatQ` telescoping tail sum: `∑_{r = R}^{K} 1 / r² ≤ 1 / (R - 1)` for `2 ≤ R`. -/
theorem sum_inv_sq_tail (R len : Nat) (hR : 2 ≤ R) :
    sumRat ((List.range' R len).map (fun r => (1 : RatQ) / RatQ.ofNat (r * r))) ≤
      (1 : RatQ) / RatQ.ofNat (R - 1) := by
  have htele : sumRat ((List.range' R len).map (fun r =>
      (1 : RatQ) / RatQ.ofNat (r - 1) - (1 : RatQ) / RatQ.ofNat r)) =
      (1 : RatQ) / RatQ.ofNat (R - 1) - (1 : RatQ) / RatQ.ofNat (R + len - 1) := by
    induction len generalizing R with
    | zero =>
      simp only [List.range'_zero, List.map_nil, sumRat, Nat.add_zero, RatQ.sub_self]
    | succ k ih =>
      rw [List.range'_succ, List.map_cons, sumRat, ih (R + 1) (by omega)]
      rw [show R + 1 - 1 = R by omega, show R + 1 + k - 1 = R + (k + 1) - 1 by omega]
      simp only [RatQ.sub_eq_add_neg]
      let A := (1 : RatQ) / RatQ.ofNat R
      have hc : A + -A = 0 := RatQ.add_neg_cancel A
      calc (1 : RatQ) / RatQ.ofNat (R - 1) + -A + (A + -((1 : RatQ) / RatQ.ofNat (R + (k + 1) - 1)))
          = (1 : RatQ) / RatQ.ofNat (R - 1) + -((1 : RatQ) / RatQ.ofNat (R + (k + 1) - 1)) + (A + -A) := by ac_rfl
        _ = (1 : RatQ) / RatQ.ofNat (R - 1) + -((1 : RatQ) / RatQ.ofNat (R + (k + 1) - 1)) := by rw [hc, RatQ.add_zero]
  have hpw : ∀ r ∈ List.range' R len,
      (1 : RatQ) / RatQ.ofNat (r * r) ≤ (1 : RatQ) / RatQ.ofNat (r - 1) - (1 : RatQ) / RatQ.ofNat r := by
    intro r hr
    have hr_ge : R ≤ r := by
      obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hr; omega
    have hr_pos : 0 < r := by omega
    have hrm1_pos : 0 < r - 1 := by omega
    have hdiff : (1 : RatQ) / RatQ.ofNat (r - 1) - (1 : RatQ) / RatQ.ofNat r =
        (1 : RatQ) / RatQ.ofNat ((r - 1) * r) := by
      have h1ne := RatQ.ofNat_ne_zero hrm1_pos
      have h2ne := RatQ.ofNat_ne_zero hr_pos
      have ha : (1 : RatQ) / RatQ.ofNat (r - 1) = RatQ.ofNat r / RatQ.ofNat ((r - 1) * r) := by
        have h := RatQ.div_mul_div 1 (RatQ.ofNat (r - 1)) (RatQ.ofNat r) (RatQ.ofNat r) h1ne h2ne
        rw [RatQ.div_self _ h2ne, RatQ.mul_one, RatQ.one_mul, ← RatQ.ofNat_mul] at h
        exact h
      have hb : (1 : RatQ) / RatQ.ofNat r = RatQ.ofNat (r - 1) / RatQ.ofNat ((r - 1) * r) := by
        have h := RatQ.div_mul_div (RatQ.ofNat (r - 1)) (RatQ.ofNat (r - 1)) 1 (RatQ.ofNat r) h1ne h2ne
        rw [RatQ.div_self _ h1ne, RatQ.one_mul, RatQ.mul_one, ← RatQ.ofNat_mul] at h
        exact h
      rw [ha, hb, ← RatQ.sub_div]
      congr 1
      have hreq : RatQ.ofNat r = RatQ.ofNat (r - 1) + 1 := by
        rw [← RatQ.ofNat_one, ← RatQ.ofNat_add, show r - 1 + 1 = r by omega]
      rw [hreq, RatQ.sub_eq_add_neg, RatQ.add_comm (RatQ.ofNat (r - 1)) 1,
          RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
    rw [hdiff]
    have hle_den : (r - 1) * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    have hpos1 := RatQ.ofNat_pos (Nat.mul_pos hr_pos hr_pos)
    have hpos2 := RatQ.ofNat_pos (Nat.mul_pos hrm1_pos hr_pos)
    apply (RatQ.div_le_iff hpos1).mpr
    have hq : RatQ.ofNat ((r - 1) * r) ≤ RatQ.ofNat (r * r) := (RatQ.ofNat_le_iff _ _).mpr hle_den
    have hd' := RatQ.div_le_div_of_pos hq hpos2
    rw [RatQ.div_self _ hpos2.2.symm] at hd'
    have heq : RatQ.ofNat (r * r) / RatQ.ofNat ((r - 1) * r) =
        (1 / RatQ.ofNat ((r - 1) * r)) * RatQ.ofNat (r * r) := by
      change RatQ.ofNat (r * r) * (RatQ.ofNat _).inv = (1 * (RatQ.ofNat _).inv) * RatQ.ofNat (r * r)
      rw [RatQ.one_mul, RatQ.mul_comm]
    rwa [heq] at hd'
  have hle1 := QC.sumRat_le_sumRat (List.range' R len) _ _ hpw
  rw [htele] at hle1
  have hsub_le : (1 : RatQ) / RatQ.ofNat (R - 1) - (1 : RatQ) / RatQ.ofNat (R + len - 1) ≤
      (1 : RatQ) / RatQ.ofNat (R - 1) := by
    have hpos : (0 : RatQ) ≤ (1 : RatQ) / RatQ.ofNat (R + len - 1) :=
      RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega))
    have hneg := RatQ.neg_le_neg hpos
    rw [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at hneg
    have := RatQ.add_le_add_right hneg ((1 : RatQ) / RatQ.ofNat (R - 1))
    rwa [RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg] at this
  exact RatQ.le_trans hle1 hsub_le

/-- **1D DISCRETE FEJÉR INTERVAL MAJORANT ON `ℤ/Nℤ`!**
    Given any discrete cyclic interval `I = [a, b)` (`0 ≤ a ≤ b ≤ N`) and padding `pad ≥ 2`
    (with `b - a + 2 * pad ≤ N`), define the smoothed majorant on `x ∈ [0, N)` by
    `Ψ(x) = (1 / N) * ∑_{y ∈ I^+} fejerK ζN H (x - y)`
    where `I^+` is the cyclic `pad`-enlargement of `I` (size `|I| + 2 * pad`).
    Then:
    1. `0 ≤ Ψ(x)` for ALL `x`.
    2. For every `x ∈ [a, b)`:
       `Ψ(x) ≥ 1 - 256 * N / (H * (pad - 1)) - H * (32 * M^2 * H / L)`.
    3. Exact Fourier expansion:
       `Ψ(x) = (|I^+| / N) + ∑_{0 < |h| < H} c_h * zpow ζN (h * x)` (real part),
       where every coefficient `c_h` satisfies `NormLe c_h 1`! -/
def cyclicPadList (N a b pad : Nat) : List Nat :=
  (List.range (b - a + 2 * pad)).map (fun t => (a + N - pad + t) % N)

def fejerInterval (ζN : QC) (N H a b pad : Nat) (x : Nat) : RatQ :=
  (1 / RatQ.ofNat N) * sumRat ((cyclicPadList N a b pad).map (fun y : Nat =>
    fejerK ζN H ((x : Int) - (y : Int))))

theorem fejerInterval_nonneg (ζN : QC) (N H a b pad x : Nat) (hN : 1 ≤ N) (hH : 1 ≤ H) :
    (0 : RatQ) ≤ fejerInterval ζN N H a b pad x := by
  unfold fejerInterval
  apply RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega)))
  have h0 : (0 : RatQ) = sumRat ((cyclicPadList N a b pad).map (fun _ => (0 : RatQ))) := by
    rw [QC.sumRat_const, RatQ.mul_zero]
  rw [h0]
  exact QC.sumRat_le_sumRat _ _ _ (fun y _ => fejerK_nonneg ζN H hH _)

/-- Exact Fourier decomposition of `fejerInterval`:
    `fejerInterval ζN N H a b pad x = (∑_{h = -(H-1)}^{H-1} c_h * zpow ζN (h * x)).re`
    with `c_0 = (|I^+| / N, 0)` and `NormLe c_h 1` for all `h`! -/
def fejerCoeff (ζN : QC) (N H a b pad : Nat) (h : Int) : QC :=
  let w : RatQ := RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N)
  QC.smul w (sumList ((cyclicPadList N a b pad).map (fun y : Nat => zpow ζN (-(h * (y : Int))))))

theorem fejerInterval_eq_fourier {ζN : QC} (hns : normSq ζN = 1)
    (N H a b pad x : Nat) (hN : 1 ≤ N) (hH : 1 ≤ H) :
    fejerInterval ζN N H a b pad x =
      (sumList ((List.range (2 * H - 1)).map (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        fejerCoeff ζN N H a b pad h * zpow ζN (h * (x : Int))))).re := by
  -- Pure swap of finite sums (`y` and `idx`):
  have hswap : ∀ (l1 l2 : List Nat) (F : Nat → Nat → RatQ),
      sumRat (l1.map (fun y => sumRat (l2.map (fun i => F y i)))) =
      sumRat (l2.map (fun i => sumRat (l1.map (fun y => F y i)))) := by
    intro l1 l2 F
    induction l1 with
    | nil =>
      simp only [List.map_nil, sumRat]
      have h0 : ∀ l : List Nat, sumRat (l.map (fun _ => (0 : RatQ))) = 0 := fun l => by
        rw [QC.sumRat_const, RatQ.mul_zero]
      exact (h0 l2).symm
    | cons a t ih =>
      simp only [List.map_cons, sumRat, ih, QC.sumRat_add]
  unfold fejerInterval
  have hrew : (cyclicPadList N a b pad).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int))) =
      (cyclicPadList N a b pad).map (fun y : Nat =>
        sumRat ((List.range (2 * H - 1)).map (fun idx : Nat =>
          let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
          (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re))) := by
    apply List.map_congr_left
    intro y _
    exact fejerK_fourier_expansion hns H hH _
  rw [hrew, hswap, QC.sumRat_mul_left, List.map_map, QC.sumList_re, List.map_map]
  congr 1
  apply List.map_congr_left
  intro idx _
  simp only [Function.comp]
  let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
  unfold fejerCoeff
  -- Match LHS `(1/N) * ∑_y ((H-|h|)/H) * (zpow ζN (h*(x-y))).re` with RHS `(smul w (∑_y zpow ζN (-h*y)) * zpow ζN (h*x)).re`!
  have hsmul_mul : ∀ (c : RatQ) (z w : QC), (QC.smul c z * w).re = c * (z * w).re := by
    intro c z w
    simp only [QC.mul_re, QC.smul_re, QC.smul_im]
    rw [RatQ.mul_sub, RatQ.mul_assoc, RatQ.mul_assoc]
  rw [hsmul_mul, QC.sumList_mul_right, QC.sumList_re, List.map_map,
      QC.sumRat_mul_left, QC.sumRat_mul_left]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro y _
  simp only [Function.comp]
  have hzp : zpow ζN (-(h * (y : Int))) * zpow ζN (h * (x : Int)) = zpow ζN (h * ((x : Int) - (y : Int))) := by
    rw [← QC.zpow_add hns]
    congr 1
    rw [Int.mul_sub]; omega
  rw [hzp, ← RatQ.mul_assoc]
  congr 1
  have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
  have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
  rw [RatQ.div_mul_div _ _ _ _ hNne hHne, RatQ.one_mul, ← RatQ.ofNat_mul, Nat.mul_comm N H]

theorem fejerCoeff_normLe {ζN : QC} (hns : normSq ζN = 1)
    (N H a b pad : Nat) (hN : 1 ≤ N) (hH : 1 ≤ H) (hlen : b - a + 2 * pad ≤ N) (h : Int) :
    NormLe (fejerCoeff ζN N H a b pad h) 1 := by
  unfold fejerCoeff
  let w := RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N)
  have hw_nn : 0 ≤ w := RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hsum := QC.normLe_sumList_const (cyclicPadList N a b pad)
    (fun y : Nat => zpow ζN (-(h * (y : Int)))) 1 (RatQ.ofNat_nonneg 1)
    (fun y _ => QC.normLe_of_normSq_one (QC.normSq_zpow_one hns _))
  rw [RatQ.mul_one] at hsum
  have hsmul : ∀ (c : RatQ) (z : QC) (B : RatQ), 0 ≤ c → NormLe z B → NormLe (QC.smul c z) (c * B) := by
    intro c z B hc hz
    refine ⟨RatQ.mul_nonneg hc hz.1, ?_⟩
    have hns_sm : normSq (QC.smul c z) = (c * c) * normSq z := by
      simp only [normSq, QC.smul]
      rw [RatQ.mul_add]; congr 1 <;> ac_rfl
    rw [hns_sm]
    have heq : c * B * (c * B) = c * c * (B * B) := by ac_rfl
    rw [heq]
    exact RatQ.mul_le_mul_of_nonneg_left hz.2 (RatQ.sq_nonneg c)
  have h1 := hsmul w _ _ hw_nn hsum
  apply QC.normLe_mono h1
  -- Show `((H - |h|) / (H * N)) * (b - a + 2*pad) ≤ 1`:
  have hlen_eq : (cyclicPadList N a b pad).length = b - a + 2 * pad := by
    unfold cyclicPadList; rw [List.length_map, List.length_range]
  rw [hlen_eq]
  have hHNpos := RatQ.ofNat_pos (Nat.mul_pos (by omega : 0 < H) (by omega : 0 < N))
  have hprod : w * RatQ.ofNat (b - a + 2 * pad) =
      RatQ.ofNat ((H - h.natAbs) * (b - a + 2 * pad)) / RatQ.ofNat (H * N) := by
    simp only [w]
    change (RatQ.ofNat (H - h.natAbs) * (RatQ.ofNat (H * N)).inv) * RatQ.ofNat _ =
        RatQ.ofNat _ * (RatQ.ofNat (H * N)).inv
    rw [RatQ.mul_right_comm, ← RatQ.ofNat_mul]
  rw [hprod]
  apply (RatQ.div_le_iff hHNpos).mpr
  rw [RatQ.one_mul]
  exact (RatQ.ofNat_le_iff _ _).mpr (Nat.mul_le_mul (Nat.sub_le H h.natAbs) hlen)

theorem fejerCoeff_zero (ζN : QC) (N H a b pad : Nat) (hN : 1 ≤ N) (hH : 1 ≤ H) :
    fejerCoeff ζN N H a b pad 0 =
      ⟨RatQ.ofNat (b - a + 2 * pad) / RatQ.ofNat N, 0⟩ := by
  unfold fejerCoeff
  simp only [Int.natAbs_zero, Nat.sub_zero, Int.zero_mul, Int.neg_zero]
  have hsum1 : ∀ l : List Nat, sumList (l.map (fun _ => zpow ζN 0)) = ⟨RatQ.ofNat l.length, 0⟩ := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih =>
      simp only [List.map_cons, sumList, List.length_cons, ih]
      have hz0 : zpow ζN 0 = 1 := rfl
      rw [hz0]
      apply QC.ext
      · change (1 : RatQ) + RatQ.ofNat t.length = RatQ.ofNat (t.length + 1)
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_comm]
      · change (0 : RatQ) + 0 = 0; rw [RatQ.add_zero]
  rw [hsum1]
  have hlen : (cyclicPadList N a b pad).length = b - a + 2 * pad := by
    unfold cyclicPadList; rw [List.length_map, List.length_range]
  rw [hlen]
  apply QC.ext <;> simp only [QC.smul]
  · have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
    have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
    have hmul : RatQ.ofNat H / RatQ.ofNat (H * N) = (RatQ.ofNat H / RatQ.ofNat H) * (1 / RatQ.ofNat N) := by
      rw [RatQ.div_mul_div _ _ _ _ hHne hNne, RatQ.mul_one, ← RatQ.ofNat_mul]
    rw [hmul, RatQ.div_self _ hHne, RatQ.one_mul]
    change (1 * (RatQ.ofNat N).inv) * RatQ.ofNat _ = RatQ.ofNat _ * (RatQ.ofNat N).inv
    rw [RatQ.one_mul, RatQ.mul_comm]
  · rw [RatQ.mul_zero]

/-- **1D LOWER BOUND ON THE INTERVAL `x ∈ [a, b)`!**
    For every `x` with `a ≤ x < b` (and `pad ≥ 2`, `b - a + 2*pad ≤ N`, `L` large enough):
    `1 - 256 * N / (H * (pad - 1)) - 64 * M² * H² / L ≤ fejerInterval ζN N H a b pad x`. -/
theorem fejerInterval_lower_on_interval {M L N d H a b pad x : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N) (hH : 1 ≤ H) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ t, 1 ≤ t → t < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min t (M - t)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min t (M - t)) / RatQ.ofNat M)) ≤ normSq (pow ζ t - 1))
    (ha : a ≤ x) (hx : x < b) (hb : b ≤ N) (hpad2 : 2 ≤ pad) (hlen : b - a + 2 * pad ≤ N)
    (hL_big : 512 * M * M * M * (H + N + 1) ≤ L) :
    let ζN := pow ζ d
    (1 : RatQ) - RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1)) -
      RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L ≤
    fejerInterval ζN N H a b pad x := by
  intro ζN
  have hζN_ns : normSq ζN = 1 := QC.normSq_pow_one hns d
  -- Step 1: Full sum `(1/N) * ∑_{y=0}^{N-1} fejerK ζN H (x - y) ≥ 1 - 64*M^2*H^2 / L`!
  have hfull : (1 : RatQ) - RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L ≤
      (1 / RatQ.ofNat N) * sumRat ((List.range N).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))) := by
    have hswap : ∀ (l1 l2 : List Nat) (F : Nat → Nat → RatQ),
        sumRat (l1.map (fun y => sumRat (l2.map (fun i => F y i)))) =
        sumRat (l2.map (fun i => sumRat (l1.map (fun y => F y i)))) := by
      intro l1 l2 F
      induction l1 with
      | nil =>
        simp only [List.map_nil, sumRat]
        rw [show sumRat (l2.map (fun _ => (0 : RatQ))) = 0 from by rw [QC.sumRat_const, RatQ.mul_zero]]
      | cons u t ih => simp only [List.map_cons, sumRat, ih, QC.sumRat_add]
    have hrew : (List.range N).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int))) =
        (List.range N).map (fun y : Nat =>
          sumRat ((List.range (2 * H - 1)).map (fun idx : Nat =>
            let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
            (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re))) := by
      apply List.map_congr_left; intro y _; exact fejerK_fourier_expansion hζN_ns H hH _
    rw [hrew, hswap, QC.sumRat_mul_left, List.map_map]
    have hterm_bnd : ∀ idx ∈ List.range (2 * H - 1),
        (if idx = H - 1 then (1 : RatQ) else -(RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L)) ≤
        (1 / RatQ.ofNat N) * sumRat ((List.range N).map (fun y : Nat =>
          let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
          (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re)) := by
      intro idx hidx
      have hidx_lt : idx < 2 * H - 1 := List.mem_range.mp hidx
      let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
      have hh_abs : h.natAbs < H := by omega
      by_cases h0 : idx = H - 1
      · simp only [h0, ↓reduceIte]
        have hh0 : ((H - 1 : Nat) : Int) - ((H - 1 : Nat) : Int) = 0 := by omega
        simp only [hh0, Int.natAbs_zero, Nat.sub_zero, Int.zero_mul]
        have hz0 : (zpow ζN 0).re = 1 := rfl
        have hHH : RatQ.ofNat H / RatQ.ofNat H = 1 := RatQ.div_self _ (RatQ.ofNat_ne_zero (by omega))
        simp only [hz0, hHH, RatQ.mul_one, QC.sumRat_const, List.length_range]
        have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
        change (1 : RatQ) ≤ (1 * (RatQ.ofNat N).inv) * RatQ.ofNat N
        rw [RatQ.one_mul, RatQ.inv_mul_cancel _ hNne]; exact RatQ.le_refl 1
      · simp only [h0, ↓reduceIte]
        have hh_ne0 : h ≠ 0 := by omega
        have hfac : (1 / RatQ.ofNat N) * sumRat ((List.range N).map (fun y : Nat =>
            (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re)) =
            (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N)) *
            (zpow ζN (h * (x : Int)) * sumList ((List.range N).map (fun y : Nat => zpow ζN ((-h) * (y : Int))))).re := by
          have hpull : (List.range N).map (fun y : Nat =>
              (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re) =
              ((List.range N).map (fun y : Nat => (zpow ζN (h * ((x : Int) - (y : Int)))).re)).map
                (fun v => (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * v) := by rw [List.map_map]; rfl
          rw [hpull, ← QC.sumRat_mul_left, ← RatQ.mul_assoc]
          have hcoef : (1 / RatQ.ofNat N) * (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) =
              RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N) := by
            have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
            have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
            rw [RatQ.ofNat_mul H N, RatQ.div_mul_div _ _ _ _ hNne hHne, RatQ.one_mul, RatQ.mul_comm (RatQ.ofNat N)]
          rw [hcoef, QC.sumList_mul_left, QC.sumList_re, List.map_map, List.map_map]
          congr 1; congr 1
          apply List.map_congr_left; intro y _
          simp only [Function.comp]
          rw [← QC.zpow_add hζN_ns]; congr 1; congr 1; rw [Int.mul_sub, Int.neg_mul]; omega
        rw [hfac]
        by_cases hdivN : (-h) % (N : Int) = 0
        · rw [← hfac]
          have hpos_each : ∀ y ∈ List.range N, (0 : RatQ) ≤
              (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re := by
            intro y hy
            have hy_lt : y < N := List.mem_range.mp hy
            apply RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega)))
            obtain ⟨_, _, hmulN, _⟩ := divisor_root_props hN hd hM_eq hns hM_err hchord hLpos
            have hm0 : h % (N : Int) = 0 := by
              have hdm := Int.mul_ediv_add_emod (-h) (N : Int)
              rw [hdivN, Int.add_zero] at hdm
              have heq : h = (-((-h) / (N : Int))) * (N : Int) := by
                rw [Int.mul_comm, Int.mul_neg, hdm, Int.neg_neg]
              rw [heq, Int.mul_emod_left]
            have hq_eq : h = (h / (N : Int)) * (N : Int) := by
              have hdm := Int.mul_ediv_add_emod h (N : Int)
              rw [hm0, Int.add_zero, Int.mul_comm] at hdm; exact hdm.symm
            have hprod_N : h * ((x : Int) - (y : Int)) = ((h / (N : Int)) * ((x : Int) - (y : Int))) * (N : Int) := by
              calc h * ((x : Int) - (y : Int))
                  = ((h / (N : Int)) * (N : Int)) * ((x : Int) - (y : Int)) := congrArg (· * ((x : Int) - (y : Int))) hq_eq
                _ = ((h / (N : Int)) * ((x : Int) - (y : Int))) * (N : Int) := Int.mul_right_comm _ _ _
            rw [hprod_N]
            have herr := hmulN ((h / (N : Int)) * ((x : Int) - (y : Int)))
            have hreb := (QC.normLe_re_bounds herr).1
            have habs_le : ((h / (N : Int)) * ((x : Int) - (y : Int))).natAbs ≤ H := by
              have h1 : ((h / (N : Int)) * ((x : Int) - (y : Int))).natAbs =
                  (h / (N : Int)).natAbs * ((x : Int) - (y : Int)).natAbs := Int.natAbs_mul _ _
              have h2 : (h / (N : Int)).natAbs * N = h.natAbs := by
                have := congrArg Int.natAbs hq_eq
                rw [Int.natAbs_mul, Int.natAbs_natCast] at this
                exact this.symm
              have h3 : ((x : Int) - (y : Int)).natAbs ≤ N := by omega
              have h4 : (h / (N : Int)).natAbs * ((x : Int) - (y : Int)).natAbs ≤
                  (h / (N : Int)).natAbs * N := Nat.mul_le_mul_left _ h3
              omega
            have h4le1 : RatQ.ofNat (4 * M * ((h / (N : Int)) * ((x : Int) - (y : Int))).natAbs) / RatQ.ofNat L ≤ 1 := by
              apply (RatQ.div_le_iff (RatQ.ofNat_pos hLpos)).mpr
              rw [RatQ.one_mul]
              apply (RatQ.ofNat_le_iff _ _).mpr
              have hM1 : 1 ≤ M := by rw [hM_eq]; exact Nat.mul_pos hd hN
              have hMM : M ≤ M * M * M := by
                have h1' : M ≤ M * M := Nat.le_mul_of_pos_right M hM1
                exact Nat.le_trans h1' (Nat.le_mul_of_pos_right (M * M) hM1)
              have hstep1 : 4 * M * ((h / (N : Int)) * ((x : Int) - (y : Int))).natAbs ≤ 4 * M * H :=
                Nat.mul_le_mul_left _ habs_le
              have hstep2 : 4 * M * H ≤ 512 * M * M * M * (H + N + 1) := by
                have : 4 * M ≤ 512 * M * M * M := by
                  calc 4 * M ≤ 512 * M := by omega
                    _ ≤ 512 * (M * M * M) := Nat.mul_le_mul_left 512 hMM
                    _ = 512 * M * M * M := by ac_rfl
                exact Nat.mul_le_mul this (by omega)
              omega
            have h1' := RatQ.le_trans (RatQ.neg_le_neg h4le1) hreb
            have h2' := RatQ.add_le_add_right h1' 1
            change -(1 : RatQ) + 1 ≤ ((zpow ζN _).re - 1) + 1 at h2'
            rw [RatQ.add_comm (-(1 : RatQ)) 1, RatQ.add_neg_cancel,
                RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-(1 : RatQ)) 1,
                RatQ.add_neg_cancel, RatQ.add_zero] at h2'
            exact h2'
          have hnn_sum : (0 : RatQ) ≤ (1 / RatQ.ofNat N) * sumRat ((List.range N).map (fun y : Nat =>
              (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat H) * (zpow ζN (h * ((x : Int) - (y : Int)))).re)) := by
            apply RatQ.mul_nonneg (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega)))
            rw [show (0 : RatQ) = sumRat ((List.range N).map (fun _ => (0 : RatQ))) from by rw [QC.sumRat_const, RatQ.mul_zero]]
            exact QC.sumRat_le_sumRat _ _ _ hpos_each
          have hneg_le0 : -(RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L) ≤ 0 := by
            have := RatQ.neg_le_neg (RatQ.div_nonneg (RatQ.ofNat_nonneg (32 * M * M * H)) (RatQ.ofNat_pos hLpos))
            rwa [show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp] at this
          exact RatQ.le_trans hneg_le0 hnn_sum
        · have hL_h : 512 * M * M * M * ((-h).natAbs + 1) ≤ L := by
            have : (-h).natAbs + 1 ≤ H + N + 1 := by omega
            exact Nat.le_trans (Nat.mul_le_mul_left _ this) hL_big
          have hgc := geom_sum_cancel hN hd hM_eq hLpos hns hM_err hchord (-h) hdivN hL_h
          have hprod := QC.normLe_mul (QC.normLe_of_normSq_one (QC.normSq_zpow_one hζN_ns (h * (x : Int)))) hgc
          rw [RatQ.one_mul] at hprod
          have hreb := (QC.normLe_re_bounds hprod).1
          have hcoef_le1 : RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N) ≤ 1 := by
            apply (RatQ.div_le_iff (RatQ.ofNat_pos (Nat.mul_pos (by omega : 0 < H) (by omega : 0 < N)))).mpr
            rw [RatQ.one_mul]
            exact (RatQ.ofNat_le_iff _ _).mpr (Nat.le_trans (Nat.sub_le H h.natAbs) (Nat.le_mul_of_pos_right H (by omega)))
          have hcoef_nn : (0 : RatQ) ≤ RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N) :=
            RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (Nat.mul_pos (by omega : 0 < H) (by omega : 0 < N)))
          have h1 := RatQ.mul_le_mul_of_nonneg_left hreb hcoef_nn
          have h2 : -(RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L) ≤
              (RatQ.ofNat (H - h.natAbs) / RatQ.ofNat (H * N)) *
              (-(RatQ.ofNat (32 * M * M * (-h).natAbs) / RatQ.ofNat L)) := by
            rw [RatQ.mul_neg]
            apply RatQ.neg_le_neg
            have hle_a : RatQ.ofNat (32 * M * M * (-h).natAbs) / RatQ.ofNat L ≤
                RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L :=
              RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff _ _).mpr (Nat.mul_le_mul_left _ (by omega))) (RatQ.ofNat_pos hLpos)
            exact RatQ.le_trans
              (RatQ.mul_le_mul_of_nonneg_right hcoef_le1 (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)))
              (by rwa [RatQ.one_mul])
          exact RatQ.le_trans h2 h1
    have hsum_bnd := QC.sumRat_le_sumRat (List.range (2 * H - 1)) _ _ hterm_bnd
    have hlhs_eval : (1 : RatQ) - RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L ≤
        sumRat ((List.range (2 * H - 1)).map (fun idx =>
          if idx = H - 1 then (1 : RatQ) else -(RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L))) := by
      let E := RatQ.ofNat (32 * M * M * H) / RatQ.ofNat L
      have hsplit_idx : List.range (2 * H - 1) =
          List.range (H - 1) ++ [H - 1] ++ (List.range (H - 1)).map (fun t => H + t) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_range]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append]
          simp only [List.length_range] at *
          split
          · simp
          · rename_i hge
            by_cases hi0 : i = H - 1
            · subst hi0; simp [Nat.sub_self]
            · have hsub : i - (H - 1) = (i - H) + 1 := by omega
              simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
              omega
      rw [hsplit_idx, List.map_append, List.map_append, List.map_singleton, sumRat_append, sumRat_append]
      change (1 : RatQ) - RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L ≤
        sumRat ((List.range (H - 1)).map (fun idx => if idx = H - 1 then (1 : RatQ) else -E)) +
        sumRat [if H - 1 = H - 1 then (1 : RatQ) else -E] +
        sumRat (((List.range (H - 1)).map (fun t => H + t)).map (fun idx => if idx = H - 1 then (1 : RatQ) else -E))
      have h1 : (List.range (H - 1)).map (fun idx => if idx = H - 1 then (1 : RatQ) else -E) =
          (List.range (H - 1)).map (fun _ => -E) := by
        apply List.map_congr_left; intro i hi
        have := List.mem_range.mp hi
        have hne : i ≠ H - 1 := by omega
        simp only [hne, ↓reduceIte]
      have h2 : ((List.range (H - 1)).map (fun t => H + t)).map (fun idx => if idx = H - 1 then (1 : RatQ) else -E) =
          (List.range (H - 1)).map (fun _ => -E) := by
        rw [List.map_map]; apply List.map_congr_left; intro t _
        have hne : H + t ≠ H - 1 := by omega
        simp only [Function.comp, hne, ↓reduceIte]
      rw [h1, h2, QC.sumRat_const, List.length_range]
      simp only [↓reduceIte, sumRat, RatQ.add_zero]
      have hcombine : RatQ.ofNat (H - 1) * (-E) + 1 + RatQ.ofNat (H - 1) * (-E) =
          1 - RatQ.ofNat (2 * (H - 1)) * E := by
        rw [RatQ.mul_neg, RatQ.ofNat_mul 2, RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul 1 1, RatQ.one_mul,
            RatQ.add_mul, RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
      rw [hcombine]
      apply RatQ.add_le_add (RatQ.le_refl 1)
      apply RatQ.neg_le_neg
      simp only [E]
      change RatQ.ofNat (2 * (H - 1)) * (RatQ.ofNat (32 * M * M * H) * (RatQ.ofNat L).inv) ≤
          RatQ.ofNat (64 * M * M * H * H) * (RatQ.ofNat L).inv
      rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
      apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
      apply (RatQ.ofNat_le_iff _ _).mpr
      have hleH : 2 * (H - 1) ≤ 2 * H := by omega
      have hm1 := Nat.mul_le_mul_right (32 * M * M * H) hleH
      have heq : 2 * H * (32 * M * M * H) = 64 * M * M * H * H := by ac_rfl
      omega
    exact RatQ.le_trans hlhs_eval hsum_bnd
  -- Step 2: Bound the complement `(1/N) * ∑_{y ∉ I^+} fejerK ζN H (x - y) ≤ 256*N / (H*(pad - 1))`!
  let L_in := b - a + 2 * pad
  let compList := (List.range (N - L_in)).map (fun t => (a + N - pad + L_in + t) % N)
  have hsum_all_eq : sumRat ((List.range N).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))) =
      sumRat ((cyclicPadList N a b pad).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))) +
      sumRat (compList.map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))) := by
    rw [← sumRat_append, ← List.map_append]
    have hcat : cyclicPadList N a b pad ++ compList =
        (List.range N).map (fun t => (a + N - pad + t) % N) := by
      unfold cyclicPadList compList
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_append]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        split
        · rfl
        · congr 1; omega
    rw [hcat]
    have hshift : ∀ s : Nat, ∀ g : Nat → RatQ,
        sumRat ((List.range N).map (fun t => g ((s + t) % N))) = sumRat ((List.range N).map g) := by
      intro s g
      let r := s % N
      have hr : r < N := Nat.mod_lt s (by omega)
      have hsplit1 : List.range N = List.range (N - r) ++ (List.range r).map (fun j => (N - r) + j) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_range, List.getElem_append]
          simp only [List.length_range] at *
          split
          · simp
          · rename_i hge; simp only [List.getElem_map, List.getElem_range]; omega
      have hsplit2 : List.range N = List.range r ++ (List.range (N - r)).map (fun j => r + j) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_range, List.getElem_append]
          simp only [List.length_range] at *
          split
          · simp
          · rename_i hge; simp only [List.getElem_map, List.getElem_range]; omega
      have hLHS : sumRat ((List.range N).map (fun t => g ((s + t) % N))) =
          sumRat (((List.range (N - r)).map (fun t => g ((s + t) % N)))) +
          sumRat (((List.range r).map (fun j => (N - r) + j)).map (fun t => g ((s + t) % N))) := by
        rw [← sumRat_append, ← List.map_append, ← hsplit1]
      have hRHS : sumRat ((List.range N).map g) =
          sumRat ((List.range r).map g) +
          sumRat (((List.range (N - r)).map (fun j => r + j)).map g) := by
        rw [← sumRat_append, ← List.map_append, ← hsplit2]
      rw [hLHS, hRHS, RatQ.add_comm]
      congr 1
      · rw [List.map_map]; congr 1; apply List.map_congr_left; intro j hj
        have hj_lt : j < r := List.mem_range.mp hj
        simp only [Function.comp]
        congr 1
        have hs_eq : s = (s / N) * N + r := by
          have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; change s = s / N * N + s % N; omega
        have : (s + (N - r + j)) % N = ((s / N + 1) * N + j) % N := by
          congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        rw [this, Nat.mul_comm (s / N + 1) N, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · rw [List.map_map]; congr 1; apply List.map_congr_left; intro j hj
        have hj_lt : j < N - r := List.mem_range.mp hj
        simp only [Function.comp]
        congr 1
        have hs_eq : s = (s / N) * N + r := by
          have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; change s = s / N * N + s % N; omega
        have : (s + j) % N = ((s / N) * N + (r + j)) % N := by congr 1; omega
        rw [this, Nat.mul_comm (s / N) N, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [List.map_map]
    exact (hshift (a + N - pad) (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))).symm
  have hcomp_bnd : (1 / RatQ.ofNat N) * sumRat (compList.map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int)))) ≤
      RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1)) := by
    have hcomp_pw : ∀ t ∈ List.range (N - L_in),
        fejerK ζN H ((x : Int) - (((a + N - pad + L_in + t) % N : Nat) : Int)) ≤
        RatQ.ofNat (128 * N * N) / RatQ.ofNat (H * (Nat.min (b - x + pad + t) (N - (b - x + pad + t))) *
          (Nat.min (b - x + pad + t) (N - (b - x + pad + t)))) := by
      intro t ht
      have ht_lt : t < N - L_in := List.mem_range.mp ht
      let y := (a + N - pad + L_in + t) % N
      let u0 := b - x + pad + t
      have hu0_lo : pad ≤ u0 := by omega
      have hu0_hi : u0 ≤ N - pad := by omega
      have hcd_eq : circDist N ((x : Int) - (y : Int)) = Nat.min u0 (N - u0) := by
        have hy_mod : y = (x + u0) % N := by
          simp only [y, u0, L_in]
          have : a + N - pad + (b - a + 2 * pad) + t = x + (b - x + pad + t) + N := by omega
          rw [this, Nat.add_mod_right]
        have hrem : ((x : Int) - (y : Int)) % (N : Int) = ((N - u0 : Nat) : Int) := by
          have hy_lt : y < N := Nat.mod_lt _ (by omega)
          have h2 : (((x : Int) - (y : Int)) - ((N - u0 : Nat) : Int)) % (N : Int) = 0 := by
            have h3 : (y : Int) + ((N - u0 : Nat) : Int) = (x : Int) + (N : Int) * (if x + u0 < N then 1 else 0) := by
              by_cases hlt : x + u0 < N
              · have hy_val : y = x + u0 := by rw [hy_mod, Nat.mod_eq_of_lt hlt]
                simp only [hlt, ↓reduceIte]; omega
              · have hlt2 : x + u0 < 2 * N := by omega
                have hy_val : y = x + u0 - N :=
                  calc y = (x + u0) % N := hy_mod
                    _ = ((x + u0 - N) + N) % N := congrArg (· % N) (by omega)
                    _ = (x + u0 - N) % N := Nat.add_mod_right _ _
                    _ = x + u0 - N := Nat.mod_eq_of_lt (by omega)
                simp only [hlt, ↓reduceIte]; omega
            have h4 : (x : Int) - (y : Int) - ((N - u0 : Nat) : Int) =
                -((N : Int) * (if x + u0 < N then 1 else 0)) := by omega
            rw [h4]
            by_cases hlt : x + u0 < N
            · simp only [hlt, ↓reduceIte, Int.mul_one]
              have : -(N : Int) = (-1) * (N : Int) := by omega
              rw [this, Int.mul_emod_left]
            · simp [hlt]
          have hsub_mod : ((x : Int) - (y : Int)) % (N : Int) = ((N - u0 : Nat) : Int) % (N : Int) := by
            have hq := Int.mul_ediv_add_emod ((x : Int) - (y : Int) - ((N - u0 : Nat) : Int)) (N : Int)
            rw [h2, Int.add_zero] at hq
            have heq : (x : Int) - (y : Int) = ((N - u0 : Nat) : Int) + (N : Int) * (((x : Int) - (y : Int) - ((N - u0 : Nat) : Int)) / (N : Int)) := by omega
            rw [heq, Int.add_mul_emod_self_left]
          rw [hsub_mod, Int.emod_eq_of_lt (by omega) (by omega)]
        unfold circDist
        rw [hrem, Int.toNat_natCast]
        dsimp only
        have : N - (N - u0) = u0 := by omega
        rw [this]
        change (if N - u0 ≤ u0 then N - u0 else u0) = (if u0 ≤ N - u0 then u0 else N - u0)
        split <;> split <;> omega
      have hu_ne : ((x : Int) - (y : Int)) % (N : Int) ≠ 0 := by
        have : 1 ≤ circDist N ((x : Int) - (y : Int)) := by
          rw [hcd_eq]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
        unfold circDist at this
        intro h0; rw [h0] at this; simp at this
      have hL_u : 512 * M * M * M * (((x : Int) - (y : Int)).natAbs + 1) ≤ L := by
        have hy_lt : y < N := Nat.mod_lt _ (by omega)
        have : ((x : Int) - (y : Int)).natAbs + 1 ≤ H + N + 1 := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left _ this) hL_big
      have htb := fejerK_tail_bound hN hd hM_eq hH hLpos hns hM_err hchord ((x : Int) - (y : Int)) hu_ne hL_u
      rwa [hcd_eq] at htb
    unfold compList
    rw [List.map_map]
    have hle1 := QC.sumRat_le_sumRat (List.range (N - L_in)) _ _ (fun t ht => hcomp_pw t ht)
    have hsplit_min : ∀ t ∈ List.range (N - L_in),
        RatQ.ofNat (128 * N * N) / RatQ.ofNat (H * (Nat.min (b - x + pad + t) (N - (b - x + pad + t))) *
          (Nat.min (b - x + pad + t) (N - (b - x + pad + t)))) ≤
        (RatQ.ofNat (128 * N * N) / RatQ.ofNat H) *
          ((1 / RatQ.ofNat ((b - x + pad + t) * (b - x + pad + t))) +
           (1 / RatQ.ofNat ((N - (b - x + pad + t)) * (N - (b - x + pad + t))))) := by
      intro t ht
      have ht_lt : t < N - L_in := List.mem_range.mp ht
      let u0 := b - x + pad + t
      have hu0_pos : 0 < u0 := by omega
      have hNu0_pos : 0 < N - u0 := by omega
      have hrew : ∀ r, 0 < r →
          RatQ.ofNat (128 * N * N) / RatQ.ofNat (H * r * r) =
          (RatQ.ofNat (128 * N * N) / RatQ.ofNat H) * (1 / RatQ.ofNat (r * r)) := by
        intro r hr
        have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
        have hr2ne := RatQ.ofNat_ne_zero (Nat.mul_pos hr hr)
        rw [RatQ.div_mul_div _ _ _ _ hHne hr2ne, RatQ.mul_one, ← RatQ.ofNat_mul, ← Nat.mul_assoc]
      change RatQ.ofNat (128 * N * N) / RatQ.ofNat (H * Nat.min u0 (N - u0) * Nat.min u0 (N - u0)) ≤
          (RatQ.ofNat (128 * N * N) / RatQ.ofNat H) *
            ((1 / RatQ.ofNat (u0 * u0)) + (1 / RatQ.ofNat ((N - u0) * (N - u0))))
      by_cases hle : u0 ≤ N - u0
      · simp only [Nat.min_def, hle, ↓reduceIte]
        rw [hrew u0 hu0_pos]
        apply RatQ.mul_le_mul_of_nonneg_left _
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < H)))
        have hnn := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (Nat.mul_pos hNu0_pos hNu0_pos))
        have := RatQ.add_le_add_right hnn (1 / RatQ.ofNat (u0 * u0))
        rwa [RatQ.zero_add, RatQ.add_comm] at this
      · simp only [Nat.min_def, hle, ↓reduceIte]
        rw [hrew (N - u0) hNu0_pos]
        apply RatQ.mul_le_mul_of_nonneg_left _
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < H)))
        have hnn := RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (Nat.mul_pos hu0_pos hu0_pos))
        have := RatQ.add_le_add_right hnn (1 / RatQ.ofNat ((N - u0) * (N - u0)))
        rwa [RatQ.zero_add] at this
    have hle2 := RatQ.le_trans hle1 (QC.sumRat_le_sumRat (List.range (N - L_in)) _ _ hsplit_min)
    have hpull2 : (List.range (N - L_in)).map (fun t =>
        (RatQ.ofNat (128 * N * N) / RatQ.ofNat H) *
          ((1 / RatQ.ofNat ((b - x + pad + t) * (b - x + pad + t))) +
           (1 / RatQ.ofNat ((N - (b - x + pad + t)) * (N - (b - x + pad + t)))))) =
        ((List.range (N - L_in)).map (fun t =>
          (1 / RatQ.ofNat ((b - x + pad + t) * (b - x + pad + t))) +
          (1 / RatQ.ofNat ((N - (b - x + pad + t)) * (N - (b - x + pad + t)))))).map
            (fun v => (RatQ.ofNat (128 * N * N) / RatQ.ofNat H) * v) := by rw [List.map_map]; rfl
    rw [hpull2, ← QC.sumRat_mul_left, QC.sumRat_add] at hle2
    have hsumA : sumRat ((List.range (N - L_in)).map (fun t =>
        (1 : RatQ) / RatQ.ofNat ((b - x + pad + t) * (b - x + pad + t)))) ≤
        (1 : RatQ) / RatQ.ofNat (pad - 1) := by
      have hmap : (List.range (N - L_in)).map (fun t => (1 : RatQ) / RatQ.ofNat ((b - x + pad + t) * (b - x + pad + t))) =
          (List.range' (b - x + pad) (N - L_in)).map (fun r => (1 : RatQ) / RatQ.ofNat (r * r)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [hmap]
      have ht := sum_inv_sq_tail (b - x + pad) (N - L_in) (by omega)
      have hden : pad - 1 ≤ b - x + pad - 1 := by omega
      have h1 : (1 : RatQ) / RatQ.ofNat (b - x + pad - 1) ≤ (1 : RatQ) / RatQ.ofNat (pad - 1) := by
        have hp1 := RatQ.ofNat_pos (by omega : 0 < b - x + pad - 1)
        have hp2 := RatQ.ofNat_pos (by omega : 0 < pad - 1)
        apply (RatQ.div_le_iff hp1).mpr
        have hq := (RatQ.ofNat_le_iff _ _).mpr hden
        have hd' := RatQ.div_le_div_of_pos hq hp2
        rw [RatQ.div_self _ hp2.2.symm] at hd'
        have heq : RatQ.ofNat (b - x + pad - 1) / RatQ.ofNat (pad - 1) =
            (1 / RatQ.ofNat (pad - 1)) * RatQ.ofNat (b - x + pad - 1) := by
          change RatQ.ofNat _ * (RatQ.ofNat _).inv = (1 * (RatQ.ofNat _).inv) * RatQ.ofNat _
          rw [RatQ.one_mul, RatQ.mul_comm]
        rwa [heq] at hd'
      exact RatQ.le_trans ht h1
    have hsumB : sumRat ((List.range (N - L_in)).map (fun t =>
        (1 : RatQ) / RatQ.ofNat ((N - (b - x + pad + t)) * (N - (b - x + pad + t))))) ≤
        (1 : RatQ) / RatQ.ofNat (pad - 1) := by
      cases hlen0 : N - L_in with
      | zero =>
        simp [sumRat]
        exact RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega))
      | succ k =>
        have hsum_rev : ∀ l : List RatQ, sumRat l.reverse = sumRat l := by
          intro l; induction l with
          | nil => rfl
          | cons u t ih => rw [List.reverse_cons, sumRat_append, ih]; simp [sumRat, RatQ.add_zero, RatQ.add_comm]
        let R0 := N - (b - x + pad + k)
        have hR0 : pad ≤ R0 := by omega
        have hrev_eq : ((List.range (k + 1)).map (fun t =>
            (1 : RatQ) / RatQ.ofNat ((N - (b - x + pad + t)) * (N - (b - x + pad + t))))).reverse =
            (List.range' R0 (k + 1)).map (fun r => (1 : RatQ) / RatQ.ofNat (r * r)) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
                List.length_range, List.getElem_range']
            have hi_lt : i < k + 1 := by
              simp only [List.length_reverse, List.length_map, List.length_range] at h1; exact h1
            have : N - (b - x + pad + (k + 1 - 1 - i)) = R0 + 1 * i := by simp only [R0]; omega
            rw [this]
        rw [← hsum_rev, hrev_eq]
        have ht := sum_inv_sq_tail R0 (k + 1) (by omega)
        have hden : pad - 1 ≤ R0 - 1 := by omega
        have h1 : (1 : RatQ) / RatQ.ofNat (R0 - 1) ≤ (1 : RatQ) / RatQ.ofNat (pad - 1) := by
          have hp1 := RatQ.ofNat_pos (by omega : 0 < R0 - 1)
          have hp2 := RatQ.ofNat_pos (by omega : 0 < pad - 1)
          apply (RatQ.div_le_iff hp1).mpr
          have hq := (RatQ.ofNat_le_iff _ _).mpr hden
          have hd' := RatQ.div_le_div_of_pos hq hp2
          rw [RatQ.div_self _ hp2.2.symm] at hd'
          have heq : RatQ.ofNat (R0 - 1) / RatQ.ofNat (pad - 1) =
              (1 / RatQ.ofNat (pad - 1)) * RatQ.ofNat (R0 - 1) := by
            change RatQ.ofNat _ * (RatQ.ofNat _).inv = (1 * (RatQ.ofNat _).inv) * RatQ.ofNat _
            rw [RatQ.one_mul, RatQ.mul_comm]
          rwa [heq] at hd'
        exact RatQ.le_trans ht h1
    have hsumAB := RatQ.add_le_add hsumA hsumB
    have hle3 := RatQ.le_trans hle2 (RatQ.mul_le_mul_of_nonneg_left hsumAB
      (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < H))))
    have hmulN := RatQ.mul_le_mul_of_nonneg_left hle3
      (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < N)))
    have hrhs_eq : (1 / RatQ.ofNat N) * ((RatQ.ofNat (128 * N * N) / RatQ.ofNat H) *
        (1 / RatQ.ofNat (pad - 1) + 1 / RatQ.ofNat (pad - 1))) =
        RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1)) := by
      have hNne := RatQ.ofNat_ne_zero (by omega : 0 < N)
      have hHne := RatQ.ofNat_ne_zero (by omega : 0 < H)
      have hpne := RatQ.ofNat_ne_zero (by omega : 0 < pad - 1)
      rw [← RatQ.add_div, ← RatQ.ofNat_one, ← RatQ.ofNat_add 1 1]
      rw [RatQ.div_mul_div _ _ _ _ hHne hpne, ← RatQ.ofNat_mul (128 * N * N) 2, ← RatQ.ofNat_mul H (pad - 1)]
      have h256 : 128 * N * N * 2 = N * (256 * N) := by
        calc 128 * N * N * 2 = N * (128 * 2 * N) := by ac_rfl
          _ = N * (256 * N) := rfl
      rw [h256, RatQ.ofNat_mul N (256 * N)]
      rw [RatQ.div_mul_div _ _ _ _ hNne (RatQ.ofNat_ne_zero (Nat.mul_pos (by omega) (by omega))),
          RatQ.ofNat_one, RatQ.one_mul, ← RatQ.div_mul_div (RatQ.ofNat N) (RatQ.ofNat N) (RatQ.ofNat (256 * N)) _ hNne
            (RatQ.ofNat_ne_zero (Nat.mul_pos (by omega) (by omega))),
          RatQ.div_self _ hNne, RatQ.one_mul]
    rw [RatQ.ofNat_one] at hmulN
    rwa [hrhs_eq] at hmulN
  -- Step 3: Subtract `hcomp_bnd` from `hfull`!
  unfold fejerInterval
  rw [hsum_all_eq, RatQ.mul_add] at hfull
  have h1 := RatQ.add_le_add hfull (RatQ.neg_le_neg hcomp_bnd)
  let A := (1 / RatQ.ofNat N) * sumRat ((cyclicPadList N a b pad).map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int))))
  let B := (1 / RatQ.ofNat N) * sumRat (compList.map (fun y : Nat => fejerK ζN H ((x : Int) - (y : Int))))
  have hrhs_c : A + B + -B = A := by rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
  rw [hrhs_c] at h1
  have hlhs_c : (1 : RatQ) - RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1)) -
      RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L =
      (1 - RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L) +
      -(RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1))) := by
    simp only [RatQ.sub_eq_add_neg]; ac_rfl
  rwa [← hlhs_c] at h1

/-! ============================================================================
    SECTION 6: Exact `QC` Fourier Expansion & General `d`-Dim Fejér Box Majorant
    ============================================================================ -/

private theorem rat_eq_neg_zero {x : RatQ} (h : -x = x) : x = 0 := by
  have h1 : x + x = 0 := by
    have := congrArg (fun t => x + t) h
    rw [RatQ.add_neg_cancel] at this
    exact this.symm
  have h2 : RatQ.ofNat 2 * x = 0 := by
    rw [RatQ.ofNat_add 1 1, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]; exact h1
  have h2ne := RatQ.ofNat_ne_zero (by omega : 0 < 2)
  have h3 := congrArg (fun t => (RatQ.ofNat 2).inv * t) h2
  rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel _ h2ne, RatQ.one_mul, RatQ.mul_zero] at h3
  exact h3

private theorem sumList_conj (l : List QC) : conj (sumList l) = sumList (l.map conj) := by
  induction l with
  | nil => exact QC.ext rfl (by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp)
  | cons a t ih =>
    simp only [sumList, List.map_cons]
    apply QC.ext <;> simp only [QC.conj_re, QC.conj_im, QC.add_re, QC.add_im, ← ih, RatQ.neg_add]

private theorem sumList_reverse (l : List QC) : sumList l.reverse = sumList l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, QC.sumList_append, ih]
    simp only [sumList, QC.add_zero, QC.add_comm]

private theorem sumList_mul_sumList (l1 l2 : List QC) :
    sumList l1 * sumList l2 = sumList (l1.flatMap (fun a => l2.map (fun b => a * b))) := by
  induction l1 with
  | nil => simp [sumList, QC.zero_mul]
  | cons a t ih =>
    simp only [sumList, QC.add_mul, List.flatMap_cons, QC.sumList_append]
    rw [ih, QC.sumList_mul_left]

private theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → QC) :
    sumList (l1.map (fun a => sumList (l2.map (fun b => F a b)))) =
    sumList (l2.map (fun b => sumList (l1.map (fun a => F a b)))) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, sumList]
    have hz : ∀ l : List β, sumList (l.map (fun _ => (0 : QC))) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, sumList, ih, QC.zero_add]
    exact (hz l2).symm
  | cons a t ih =>
    simp only [List.map_cons, sumList, ih]
    have hadd : ∀ l : List β, ∀ f g : β → QC,
        sumList (l.map (fun b => f b + g b)) = sumList (l.map f) + sumList (l.map g) := by
      intro l f g; induction l with
      | nil => simp [sumList, QC.add_zero]
      | cons b tb ihb =>
        simp only [List.map_cons, sumList, ihb]
        apply QC.ext <;> simp only [QC.add_re, QC.add_im] <;> ac_rfl
    exact (hadd l2 (fun b => F a b) (fun b => sumList (t.map (fun x => F x b)))).symm

/-- Full `QC` Fourier expansion of `fejerInterval`: imaginary part cancels identically by `h ↦ -h`. -/
theorem fejerInterval_eq_fourier_QC {ζN : QC} (hns : normSq ζN = 1)
    (N H a b pad x : Nat) (hN : 1 ≤ N) (hH : 1 ≤ H) :
    (⟨fejerInterval ζN N H a b pad x, 0⟩ : QC) =
      sumList ((List.range (2 * H - 1)).map (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        fejerCoeff ζN N H a b pad h * zpow ζN (h * (x : Int)))) := by
  apply QC.ext
  · exact fejerInterval_eq_fourier hns N H a b pad x hN hH
  · let f : Nat → QC := fun idx =>
      let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
      fejerCoeff ζN N H a b pad h * zpow ζN (h * (x : Int))
    let S := sumList ((List.range (2 * H - 1)).map f)
    have hconj_coeff : ∀ h : Int, conj (fejerCoeff ζN N H a b pad h) = fejerCoeff ζN N H a b pad (-h) := by
      intro h
      unfold fejerCoeff
      simp only [Int.natAbs_neg]
      have hsm : ∀ (c : RatQ) (z : QC), conj (QC.smul c z) = QC.smul c (conj z) := by
        intro c z; apply QC.ext <;> simp only [QC.conj_re, QC.conj_im, QC.smul_re, QC.smul_im, RatQ.mul_neg]
      rw [hsm, sumList_conj, List.map_map]
      congr 1; congr 1
      apply List.map_congr_left; intro y _
      simp only [Function.comp]
      have hz := QC.zpow_neg (z := ζN) (-(h * (y : Int)))
      have hneg : -(-(h * (y : Int))) = -((-h) * (y : Int)) := by rw [Int.neg_mul]
      rw [hneg] at hz
      exact hz.symm
    have hconj_f : ∀ idx, idx < 2 * H - 1 → conj (f idx) = f (2 * H - 2 - idx) := by
      intro idx hidx
      simp only [f]
      have hh : ((2 * H - 2 - idx : Nat) : Int) - ((H - 1 : Nat) : Int) =
          -(((idx : Int) - ((H - 1 : Nat) : Int))) := by omega
      rw [hh, QC.conj_mul, hconj_coeff]
      congr 1
      rw [Int.neg_mul, ← Int.neg_mul, ← QC.zpow_neg]
      congr 1; rw [Int.neg_mul]
    have hmap_eq : ((List.range (2 * H - 1)).map f).map conj =
        ((List.range (2 * H - 1)).map f).reverse := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map, List.length_range]
        have heq : 2 * H - 1 - 1 - i = 2 * H - 2 - i := by omega
        rw [heq]
        exact hconj_f i h1
    have hconjS : conj S = S := by
      simp only [S]
      rw [sumList_conj, hmap_eq, sumList_reverse]
    have him : -S.im = S.im := congrArg QC.im hconjS
    exact (rat_eq_neg_zero him).symm

/-- Specification of one coordinate of a `d`-dimensional Fejér box. -/
structure BoxDim (α : Type) where
  ζN : QC
  N : Nat
  a : Nat
  b : Nat
  pad : Nat
  coord : α → Nat

def fejerProd {α : Type} (H : Nat) : List (BoxDim α) → α → RatQ
  | [], _ => 1
  | d :: ds, p => fejerInterval d.ζN d.N H d.a d.b d.pad (d.coord p) * fejerProd H ds p

def freqList {α : Type} (H : Nat) : List (BoxDim α) → List (List Int)
  | [] => [[]]
  | _ :: ds =>
    (List.range (2 * H - 1)).flatMap fun idx : Nat =>
      let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
      (freqList H ds).map (fun hs => h :: hs)

def boxCoeff {α : Type} (H : Nat) : List (BoxDim α) → List Int → QC
  | d :: ds, h :: hs => fejerCoeff d.ζN d.N H d.a d.b d.pad h * boxCoeff H ds hs
  | _, _ => 1

def boxChar {α : Type} (p : α) : List (BoxDim α) → List Int → QC
  | d :: ds, h :: hs => zpow d.ζN (h * (d.coord p : Int)) * boxChar p ds hs
  | _, _ => 1

def boxVolPad {α : Type} : List (BoxDim α) → RatQ
  | [] => 1
  | d :: ds => (RatQ.ofNat (d.b - d.a + 2 * d.pad) / RatQ.ofNat d.N) * boxVolPad ds

def inBox {α : Type} (p : α) : List (BoxDim α) → Bool
  | [] => true
  | d :: ds => decide (d.a ≤ d.coord p ∧ d.coord p < d.b) && inBox p ds

def ratPow (c : RatQ) : Nat → RatQ
  | 0 => 1
  | k + 1 => c * ratPow c k

def allZero : List Int → Bool
  | [] => true
  | h :: hs => decide (h = 0) && allZero hs

theorem freqList_length {α : Type} (H : Nat) (dims : List (BoxDim α)) :
    (freqList H dims).length = (2 * H - 1) ^ dims.length := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    simp only [freqList, List.length_cons, Nat.pow_succ, Nat.mul_comm _ (2 * H - 1)]
    have hfl : ∀ (l : List Nat) (k : Nat) (F : Nat → List (List Int)),
        (∀ x ∈ l, (F x).length = k) → (l.flatMap F).length = l.length * k := by
      intro l k F hF; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
            hF a (List.mem_cons_self ..), iht (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hfl (List.range (2 * H - 1)) ((2 * H - 1) ^ ds.length) _ (fun _ _ => by rw [List.length_map, ih]),
        List.length_range]

theorem freqList_mem_bounds {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α))
    (hs : List Int) (hmem : hs ∈ freqList H dims) :
    hs.length = dims.length ∧ ∀ h ∈ hs, h.natAbs < H := by
  induction dims generalizing hs with
  | nil =>
    simp only [freqList, List.mem_singleton] at hmem
    subst hmem; exact ⟨rfl, by simp⟩
  | cons d ds ih =>
    simp only [freqList, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨idx, hidx, t, ht, rfl⟩ := hmem
    obtain ⟨hlen, hbnd⟩ := ih t ht
    refine ⟨by simp [hlen], ?_⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hht
    · omega
    · exact hbnd h hht

private theorem fejerProd_nonneg {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α))
    (hdims : ∀ d ∈ dims, 1 ≤ d.N) (p : α) :
    (0 : RatQ) ≤ fejerProd H dims p := by
  induction dims with
  | nil => exact RatQ.ofNat_nonneg 1
  | cons d ds ih =>
    exact RatQ.mul_nonneg
      (fejerInterval_nonneg d.ζN d.N H d.a d.b d.pad (d.coord p) (hdims d (List.mem_cons_self ..)) hH)
      (ih (fun x hx => hdims x (List.mem_cons_of_mem _ hx)))

private theorem fejerProd_lower_inBox {α : Type} (H : Nat) (dims : List (BoxDim α))
    (c_lb : RatQ) (hc_nn : 0 ≤ c_lb)
    (hlb : ∀ d ∈ dims, ∀ x, d.a ≤ x → x < d.b → c_lb ≤ fejerInterval d.ζN d.N H d.a d.b d.pad x)
    (p : α) (hin : inBox p dims = true) :
    ratPow c_lb dims.length ≤ fejerProd H dims p := by
  induction dims with
  | nil => exact RatQ.le_refl 1
  | cons d ds ih =>
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hin
    simp only [List.length_cons, ratPow, fejerProd]
    have h1 := hlb d (List.mem_cons_self ..) (d.coord p) hin.1.1 hin.1.2
    have h2 := ih (fun x hx => hlb x (List.mem_cons_of_mem _ hx)) hin.2
    have hpow_nn : ∀ k, (0 : RatQ) ≤ ratPow c_lb k := by
      intro k; induction k with
      | zero => exact RatQ.ofNat_nonneg 1
      | succ r ihr => exact RatQ.mul_nonneg hc_nn ihr
    exact RatQ.le_trans
      (RatQ.mul_le_mul_of_nonneg_right h1 (hpow_nn ds.length))
      (RatQ.mul_le_mul_of_nonneg_left h2 (RatQ.le_trans hc_nn h1))

private theorem fejerProd_eq_fourier_QC {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α))
    (hdims : ∀ d ∈ dims, normSq d.ζN = 1 ∧ 1 ≤ d.N) (p : α) :
    (⟨fejerProd H dims p, 0⟩ : QC) =
      sumList ((freqList H dims).map (fun hs => boxCoeff H dims hs * boxChar p dims hs)) := by
  induction dims with
  | nil =>
    simp only [fejerProd, freqList, List.map_singleton, boxCoeff, boxChar, sumList, QC.mul_one, QC.add_zero]
    rfl
  | cons d ds ih =>
    have hd := hdims d (List.mem_cons_self ..)
    have h1 := fejerInterval_eq_fourier_QC hd.1 d.N H d.a d.b d.pad (d.coord p) hd.2 hH
    have h2 := ih (fun x hx => hdims x (List.mem_cons_of_mem _ hx))
    have hmul_real : (⟨fejerInterval d.ζN d.N H d.a d.b d.pad (d.coord p) * fejerProd H ds p, 0⟩ : QC) =
        (⟨fejerInterval d.ζN d.N H d.a d.b d.pad (d.coord p), 0⟩ : QC) * (⟨fejerProd H ds p, 0⟩ : QC) := by
      apply QC.ext
      · simp only [QC.mul_re, RatQ.mul_zero, RatQ.sub_eq_add_neg,
            show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
            RatQ.add_zero]
      · simp only [QC.mul_im, RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]
    simp only [fejerProd, freqList]
    rw [hmul_real, h1, h2, sumList_mul_sumList]
    congr 1
    -- Show the two flatMap lists are identical!
    have hfl : ∀ (l1 : List Nat) (l2 : List (List Int))
        (F1 : Nat → QC) (F2 : List Int → QC),
        (l1.map F1).flatMap (fun a => (l2.map F2).map (fun b => a * b)) =
        (l1.flatMap (fun idx => l2.map (fun hs => (idx, hs)))).map (fun q => F1 q.1 * F2 q.2) := by
      intro l1 l2 F1 F2
      induction l1 with
      | nil => rfl
      | cons u t iht =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        rw [iht, List.map_map, List.map_map]
        rfl
    rw [hfl]
    have hfl2 : ∀ (l1 : List Nat) (l2 : List (List Int)),
        (l1.flatMap (fun idx => l2.map (fun hs => (idx, hs)))).map (fun q =>
          (let h : Int := (q.1 : Int) - ((H - 1 : Nat) : Int)
           fejerCoeff d.ζN d.N H d.a d.b d.pad h * zpow d.ζN (h * (d.coord p : Int))) *
          (boxCoeff H ds q.2 * boxChar p ds q.2)) =
        (l1.flatMap (fun idx : Nat =>
          let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
          l2.map (fun hs => h :: hs))).map (fun hs => boxCoeff H (d :: ds) hs * boxChar p (d :: ds) hs) := by
      intro l1 l2; induction l1 with
      | nil => rfl
      | cons u t iht =>
        simp only [List.flatMap_cons, List.map_append, List.map_map, iht]
        congr 1
        apply List.map_congr_left; intro hs _
        simp only [Function.comp, boxCoeff, boxChar]
        ac_rfl
    exact hfl2 (List.range (2 * H - 1)) (freqList H ds)

private theorem boxCoeff_normLe {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α))
    (hdims : ∀ d ∈ dims, normSq d.ζN = 1 ∧ 1 ≤ d.N ∧ d.b - d.a + 2 * d.pad ≤ d.N) (hs : List Int) :
    NormLe (boxCoeff H dims hs) 1 := by
  induction dims generalizing hs with
  | nil => exact QC.normLe_of_normSq_one QC.normSq_one
  | cons d ds ih =>
    cases hs with
    | nil => exact QC.normLe_of_normSq_one QC.normSq_one
    | cons h t =>
      simp only [boxCoeff]
      have hd := hdims d (List.mem_cons_self ..)
      have h1 := fejerCoeff_normLe hd.1 d.N H d.a d.b d.pad hd.2.1 hH hd.2.2 h
      have h2 := ih (fun x hx => hdims x (List.mem_cons_of_mem _ hx)) t
      have hm := QC.normLe_mul h1 h2
      rwa [RatQ.mul_one] at hm

private theorem boxCoeff_allZero {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α))
    (hdims : ∀ d ∈ dims, 1 ≤ d.N) (hs : List Int) (hlen : hs.length = dims.length) (hz : allZero hs = true) :
    boxCoeff H dims hs = ⟨boxVolPad dims, 0⟩ := by
  induction dims generalizing hs with
  | nil => rfl
  | cons d ds ih =>
    cases hs with
    | nil => simp at hlen
    | cons h t =>
      simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨hh0, hz2⟩ := hz
      subst hh0
      simp only [boxCoeff, boxVolPad]
      rw [fejerCoeff_zero d.ζN d.N H d.a d.b d.pad (hdims d (List.mem_cons_self ..)) hH,
          ih (fun x hx => hdims x (List.mem_cons_of_mem _ hx)) t (by simp at hlen; omega) hz2]
      apply QC.ext
      · simp only [QC.mul_re, RatQ.mul_zero, RatQ.sub_eq_add_neg,
            show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
            RatQ.add_zero]
      · simp only [QC.mul_im, RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]

private theorem boxChar_allZero {α : Type} (p : α) (dims : List (BoxDim α))
    (hs : List Int) (hz : allZero hs = true) :
    boxChar p dims hs = 1 := by
  induction dims generalizing hs with
  | nil => rfl
  | cons d ds ih =>
    cases hs with
    | nil => rfl
    | cons h t =>
      simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨hh0, hz2⟩ := hz
      subst hh0
      simp only [boxChar, Int.zero_mul]
      have hz0 : zpow d.ζN 0 = 1 := rfl
      rw [hz0, QC.one_mul, ih t hz2]

private theorem freqList_count_allZero {α : Type} (H : Nat) (hH : 1 ≤ H) (dims : List (BoxDim α)) :
    ((freqList H dims).filter allZero).length = 1 := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    simp only [freqList]
    have hfilt_fm : ∀ (l : List Nat),
        (l.flatMap (fun idx : Nat =>
          let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
          (freqList H ds).map (fun hs => h :: hs))).filter allZero =
        l.flatMap (fun idx : Nat =>
          let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
          if h = 0 then ((freqList H ds).filter allZero).map (fun hs => h :: hs) else []) := by
      intro l; induction l with
      | nil => rfl
      | cons idx t iht =>
        simp only [List.flatMap_cons, List.filter_append, iht]
        congr 1
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        have hstep : ∀ (ll : List (List Int)),
            (ll.map (fun hs => h :: hs)).filter allZero =
            if h = 0 then (ll.filter allZero).map (fun hs => h :: hs) else [] := by
          intro ll; induction ll with
          | nil => by_cases hh : h = 0 <;> simp [hh]
          | cons u tu ihu =>
            simp only [List.map_cons, List.filter_cons, allZero]
            by_cases hh : h = 0
            · simp only [hh, ↓reduceIte] at ihu
              simp only [hh, ↓reduceIte, decide_true, Bool.true_and]
              cases hzu : allZero u
              · simp only [Bool.false_eq_true, ↓reduceIte, ihu]
              · simp only [↓reduceIte, List.map_cons, ihu]
            · simp only [hh, ↓reduceIte] at ihu
              simp only [hh, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
              exact ihu
        exact hstep (freqList H ds)
    rw [hfilt_fm]
    have hsplit : List.range (2 * H - 1) =
        List.range (H - 1) ++ [H - 1] ++ (List.range (H - 1)).map (fun t => H + t) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_range]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [List.getElem_append]
        simp only [List.length_range] at *
        split
        · simp
        · rename_i hge
          by_cases hi0 : i = H - 1
          · subst hi0; simp [Nat.sub_self]
          · have hsub : i - (H - 1) = (i - H) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hnil1 : (List.range (H - 1)).flatMap (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        if h = 0 then ((freqList H ds).filter allZero).map (fun hs => h :: hs) else []) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro idx hidx
      have := List.mem_range.mp hidx
      have hne : ((idx : Int) - ((H - 1 : Nat) : Int)) ≠ 0 := by omega
      simp [hne]
    have hnil2 : ((List.range (H - 1)).map (fun t => H + t)).flatMap (fun idx : Nat =>
        let h : Int := (idx : Int) - ((H - 1 : Nat) : Int)
        if h = 0 then ((freqList H ds).filter allZero).map (fun hs => h :: hs) else []) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro idx hidx
      simp only [List.mem_map, List.mem_range] at hidx
      obtain ⟨t, _, rfl⟩ := hidx
      have hne : ((H : Int) + (t : Int) - ((H - 1 : Nat) : Int)) ≠ 0 := by omega
      simp only [Int.natCast_add, hne, ↓reduceIte]
    rw [hnil1, hnil2, List.nil_append, List.append_nil]
    have hz : (((H - 1 : Nat) : Int) - ((H - 1 : Nat) : Int)) = 0 := by omega
    simp only [hz, ↓reduceIte, List.length_map, ih]

/-- **UNIVERSAL `d`-DIMENSIONAL RATIONAL FEJÉR BOX MAJORANT (ZERO `Real`, ZERO ETK, ZERO ISOTROPIC DISCREPANCY)!**
    Given ANY finite list of points `pts`, ANY `d`-dimensional coordinate box `dims`, a uniform
    lower bound `c_lb ≥ 0` on each 1D `fejerInterval` over `[a_j, b_j)`, and a character-sum bound
    `E_char ≥ 0` on all nonzero frequencies `hs ∈ [-(H-1), H-1]^d \ {0}`:
      `c_lb^d · #{p ∈ pts : p ∈ Box} ≤ |pts| · ∏_j (|I_j^+| / N_j) + (2H - 1)^d · E_char`. -/
theorem fejerBox_upper_bound {α : Type} (H : Nat) (hH : 1 ≤ H)
    (dims : List (BoxDim α))
    (hdims : ∀ d ∈ dims, normSq d.ζN = 1 ∧ 1 ≤ d.N ∧ d.b - d.a + 2 * d.pad ≤ d.N)
    (c_lb : RatQ) (hc_nn : 0 ≤ c_lb)
    (hlb : ∀ d ∈ dims, ∀ x, d.a ≤ x → x < d.b →
      c_lb ≤ fejerInterval d.ζN d.N H d.a d.b d.pad x)
    (pts : List α) (E_char : RatQ) (hE_nn : 0 ≤ E_char)
    (hchar : ∀ hs ∈ freqList H dims, allZero hs = false →
      NormLe (sumList (pts.map (fun p => boxChar p dims hs))) E_char) :
    ratPow c_lb dims.length * RatQ.ofNat (pts.filter (fun p => inBox p dims)).length ≤
      RatQ.ofNat pts.length * boxVolPad dims +
      RatQ.ofNat ((2 * H - 1) ^ dims.length) * E_char := by
  -- Step 1: Lower bound `sumRat (pts.map (fejerProd H dims))` by `c_lb^d * |pts.filter inBox|`:
  have hlower : ratPow c_lb dims.length * RatQ.ofNat (pts.filter (fun p => inBox p dims)).length ≤
      sumRat (pts.map (fejerProd H dims)) := by
    have hpw : ∀ p ∈ pts,
        (if inBox p dims then ratPow c_lb dims.length else 0) ≤ fejerProd H dims p := by
      intro p _
      cases hin : inBox p dims
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact fejerProd_nonneg H hH dims (fun d hd => (hdims d hd).2.1) p
      · simp only [↓reduceIte]
        exact fejerProd_lower_inBox H dims c_lb hc_nn hlb p hin
    have hsum_ite : ∀ l : List α,
        sumRat (l.map (fun p => if inBox p dims then ratPow c_lb dims.length else 0)) =
        ratPow c_lb dims.length * RatQ.ofNat (l.filter (fun p => inBox p dims)).length := by
      intro l; induction l with
      | nil => simp [sumRat, RatQ.ofNat_zero, RatQ.mul_zero]
      | cons a t ih =>
        simp only [List.map_cons, sumRat, List.filter_cons, ih]
        cases inBox a dims
        · simp only [Bool.false_eq_true, ↓reduceIte, RatQ.zero_add]
        · simp only [↓reduceIte, List.length_cons]
          rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.mul_add, RatQ.mul_one, RatQ.add_comm]
    rw [← hsum_ite pts]
    exact QC.sumRat_le_sumRat pts _ _ hpw
  -- Step 2: Rewrite `sumRat (pts.map (fejerProd H dims))` via `fejerProd_eq_fourier_QC` + `sumList_swap`:
  have hfourier : sumRat (pts.map (fejerProd H dims)) =
      sumRat ((freqList H dims).map (fun hs =>
        (boxCoeff H dims hs * sumList (pts.map (fun p => boxChar p dims hs))).re)) := by
    have hre : sumRat (pts.map (fejerProd H dims)) =
        (sumList (pts.map (fun p => (⟨fejerProd H dims p, 0⟩ : QC)))).re := by
      rw [QC.sumList_re, List.map_map]; rfl
    rw [hre]
    have hmap : pts.map (fun p => (⟨fejerProd H dims p, 0⟩ : QC)) =
        pts.map (fun p => sumList ((freqList H dims).map (fun hs => boxCoeff H dims hs * boxChar p dims hs))) := by
      apply List.map_congr_left; intro p _
      exact fejerProd_eq_fourier_QC H hH dims (fun d hd => ⟨(hdims d hd).1, (hdims d hd).2.1⟩) p
    rw [hmap, sumList_swap, QC.sumList_re, List.map_map]
    congr 1
    apply List.map_congr_left; intro hs _
    simp only [Function.comp]
    have hpull : pts.map (fun a => boxCoeff H dims hs * boxChar a dims hs) =
        (pts.map (fun p => boxChar p dims hs)).map (fun z => boxCoeff H dims hs * z) := by
      rw [List.map_map]; rfl
    rw [hpull, ← QC.sumList_mul_left]
  -- Step 3: Bound each frequency term `hs ∈ freqList H dims`:
  have hterm : ∀ hs ∈ freqList H dims,
      (boxCoeff H dims hs * sumList (pts.map (fun p => boxChar p dims hs))).re ≤
      if allZero hs then RatQ.ofNat pts.length * boxVolPad dims else E_char := by
    intro hs hhs
    cases hzero : allZero hs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc := boxCoeff_normLe H hH dims hdims hs
      have hcs := hchar hs hhs hzero
      have hprod := QC.normLe_mul hc hcs
      rw [RatQ.one_mul] at hprod
      exact (QC.normLe_re_bounds hprod).2
    · simp only [↓reduceIte]
      have hlen := (freqList_mem_bounds H hH dims hs hhs).1
      rw [boxCoeff_allZero H hH dims (fun d hd => (hdims d hd).2.1) hs hlen hzero]
      have hsum1 : ∀ l : List α, sumList (l.map (fun p => boxChar p dims hs)) = ⟨RatQ.ofNat l.length, 0⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, sumList, List.length_cons, ih, boxChar_allZero a dims hs hzero]
          apply QC.ext
          · change (1 : RatQ) + RatQ.ofNat t.length = RatQ.ofNat (t.length + 1)
            rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_comm]
          · change (0 : RatQ) + 0 = 0; rw [RatQ.add_zero]
      rw [hsum1 pts]
      simp only [QC.mul_re, RatQ.mul_zero, RatQ.sub_eq_add_neg,
          show -(0 : RatQ) = 0 from by apply qsound; unfold QRaw.equiv RatQ.rawNeg; simp,
          RatQ.add_zero, RatQ.mul_comm]
      exact RatQ.le_refl _
  have hupper1 := QC.sumRat_le_sumRat (freqList H dims) _ _ hterm
  -- Step 4: Evaluate `sumRat ((freqList H dims).map (fun hs => if allZero hs then M else E_char))`:
  have hsum_eval : ∀ (l : List (List Int)) (M : RatQ),
      sumRat (l.map (fun hs => if allZero hs then M else E_char)) =
      RatQ.ofNat (l.filter allZero).length * M +
      RatQ.ofNat (l.filter (fun hs => !allZero hs)).length * E_char := by
    intro l M; induction l with
    | nil => simp [sumRat, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.add_zero]
    | cons u t ih =>
      simp only [List.map_cons, sumRat, List.filter_cons, ih]
      cases allZero u
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]; ac_rfl
      · simp only [↓reduceIte, Bool.not_true, List.length_cons]
        rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]; ac_rfl
  rw [hsum_eval, freqList_count_allZero H hH dims, RatQ.ofNat_one, RatQ.one_mul] at hupper1
  have hlen_le : ((freqList H dims).filter (fun hs => !allZero hs)).length ≤ (2 * H - 1) ^ dims.length := by
    rw [← freqList_length H dims]
    exact List.length_filter_le _ _
  have hupper2 : RatQ.ofNat pts.length * boxVolPad dims +
      RatQ.ofNat ((freqList H dims).filter (fun hs => !allZero hs)).length * E_char ≤
      RatQ.ofNat pts.length * boxVolPad dims +
      RatQ.ofNat ((2 * H - 1) ^ dims.length) * E_char :=
    RatQ.add_le_add (RatQ.le_refl _)
      (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr hlen_le) hE_nn)
  rw [hfourier] at hlower
  exact RatQ.le_trans hlower (RatQ.le_trans hupper1 hupper2)

end PythCircle

end E34RatFourier

#print axioms E34RatFourier.PythCircle.exists_approx_root_of_unity
#print axioms E34RatFourier.PythCircle.geom_sum_cancel
#print axioms E34RatFourier.PythCircle.fejerK_fourier_expansion
#print axioms E34RatFourier.PythCircle.fejerK_tail_bound
#print axioms E34RatFourier.PythCircle.fejerInterval_eq_fourier
#print axioms E34RatFourier.PythCircle.fejerInterval_eq_fourier_QC
#print axioms E34RatFourier.PythCircle.fejerInterval_lower_on_interval
#print axioms E34RatFourier.PythCircle.fejerBox_upper_bound

/-
  Checkerboard.lean (2026-12-16): the algebra behind `synthesis/right_fill.md` §8 (FAM-157), a step of CAND-50's
  conjecture (`WORKING_THEORY.md` §4bt T3: runs across the even block's two blocks).
  Init only; no Mathlib, no `sorry`.  Scope `DESIGN`: best1's even block (shared by the phase-k designs and the
  tail-reversed 3-phase O_4), whose adjacent pairs of even values sum to C/2 + 2 or 3C/2 + 2 with C = n (`checkerboard.log`, part A).

  With C = 2h: a run of a pairs of the first kind and b of the second has sum a(h + 2) + b(3h + 2).  When the pairs'
  multiples of h add up to d multiples of C (a + 3b = 2d), the sum is dC + 4d − 4b: its offset from dC is 4d − 4b,
  so u = offset − 4d ≡ −4b ≡ 0 or 4 (mod 8).  This is where a 4d per multiple of C can come from.  Which classes
  of targets end up as holes is not derived here (runs that start or end inside a pair add single values).
-/

namespace Checkerboard

/-- Whole pairs reaching d multiples of C = 2h land at dC + 4d − 4b. -/
theorem whole_pairs (a b d h : Int) (hd : a + 3 * b = 2 * d) :
    a * (h + 2) + b * (3 * h + 2) = d * (2 * h) + 4 * d - 4 * b := by
  have e1 : a * (h + 2) + b * (3 * h + 2) = a * h + 3 * (b * h) + 2 * a + 2 * b := by
    simp only [Int.mul_add]
    rw [Int.mul_left_comm b 3 h]
    omega
  have e2 : (a + 3 * b) * h = (2 * d) * h := by rw [hd]
  have e3 : (a + 3 * b) * h = a * h + 3 * (b * h) := by
    rw [Int.add_mul, Int.mul_assoc]
  have e4 : (2 * d) * h = 2 * (d * h) := Int.mul_assoc 2 d h
  have e5 : d * (2 * h) = 2 * (d * h) := Int.mul_left_comm d 2 h
  rw [e1, e5]
  omega

/-- The residue of such a run: u = offset − 4d = −4b, which is 0 or 4 mod 8 (the classes u = 2, 6 are not reached
    by whole pairs that end at a multiple). -/
theorem whole_pairs_residue (b : Int) : (-(4 * b)) % 8 = 0 ∨ (-(4 * b)) % 8 = 4 := by
  omega

end Checkerboard

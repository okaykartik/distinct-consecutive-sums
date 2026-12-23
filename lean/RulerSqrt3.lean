/-
  RulerSqrt3.lean (2026-12-16): the arithmetic of `synthesis/ruler_sqrt3.md` (METH-101, METH-102).
  The owner's question: if lim F(N)/√N = √3 in Erdős #170 (call it H), what does it give #34?

  Init only; no Mathlib, no `sorry`, no `native_decide`.  Not here, because they need the cosine or the
  hypothesis H itself: Leech's inequality and its stable form M² + 4h ≥ 2.4345·N (an ARGUMENT in the note,
  checked numerically in `synthesis/ruler_sqrt3.py`); H's own consequences.  What is here is the arithmetic
  those statements reduce to.

  Scopes (SCOPES.md): `gap_blind_margin`, `b6_*` are scope `ALL` (they bound what an argument about c can
  give); `complete_repeats`, `above_flat_stays_above`, `complete_bottom_*` are `THEORY` (H, and for the
  last two METH-75's as-if assumption).
-/

namespace RulerSqrt3

/-! ## 1. The ceiling of every argument that forgets the gaps (METH-102, scope `ALL`) -/

/-- 31/72 − 91/216 = 1/108: the free sets' value (B6 × Singer, `erdos34_audit.lean`) is 1/108 above the
    target 91/216 (the unconditional lower bound for c_odd). -/
theorem gap_blind_margin : 31 * 216 = 91 * 72 + 144 ∧ 144 * 108 = 72 * 216 := by decide

/-- (6q + 5)(3q + 3) expanded: T = n(n + 1)/2 for n = 6q + 5. -/
theorem b6_T (q : Nat) : (6 * q + 5) * (3 * q + 3) = 18 * (q * q) + 33 * q + 15 := by
  have h : 6 * q * (3 * q) = 18 * (q * q) := by
    rw [Nat.mul_mul_mul_comm]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- (6q + 6)² expanded: M² for M = n + 1 = 6(q + 1) points. -/
theorem b6_M (q : Nat) : (6 * q + 6) * (6 * q + 6) = 36 * (q * q) + 72 * q + 36 := by
  have h : 6 * q * (6 * q) = 36 * (q * q) := by
    rw [Nat.mul_mul_mul_comm]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- The holes of B6 × Singer.  With T = (6q + 5)(3q + 3) targets and D = (31v − 1)/2 distinct positive
    differences, v = q² + q + 1 (`B6_singer_count_identity`, `B6_singer_fits_in_M` in
    `lean_proofs/erdos34_audit.lean`), the holes h = T − D satisfy 2T + 1 = 31v + 2h with 2h = 5q² + 35q. -/
theorem b6_holes (q : Nat) :
    2 * ((6 * q + 5) * (3 * q + 3)) + 1 = 31 * (q * q + q + 1) + (5 * (q * q) + 35 * q) := by
  rw [b6_T]
  omega

/-- A stable form of H, M² + κ·h ≥ 3N − o(N), needs κ ≥ 36/5.  On B6 × Singer (N = T, M = 6q + 6,
    2h = 5q² + 35q): 10(3T − M²) + 990q = 36·(2h) + 90.  So (3T − M²)/h = 36/5 − 2(99q − 9)/(5q² + 35q),
    below 36/5 at every q ≥ 1 and tending to it. -/
theorem b6_stable (q : Nat) :
    10 * (3 * ((6 * q + 5) * (3 * q + 3))) + 990 * q
      = 10 * ((6 * q + 6) * (6 * q + 6)) + 36 * (5 * (q * q) + 35 * q) + 90 := by
  rw [b6_T, b6_M]
  omega

/-- The same, as the inequality: at every q ≥ 1, 10(3T − M²) < 36·(2h), and 3T > M². -/
theorem b6_stable_below (q : Nat) (hq : 1 ≤ q) :
    10 * (3 * ((6 * q + 5) * (3 * q + 3))) < 10 * ((6 * q + 6) * (6 * q + 6)) + 36 * (5 * (q * q) + 35 * q)
    ∧ (6 * q + 6) * (6 * q + 6) < 3 * ((6 * q + 5) * (3 * q + 3)) := by
  rw [b6_T, b6_M]
  omega

/-- At κ = 36/5 the stable form gives nothing below 31/72: with M² = 2T, h ≥ (3T − 2T)·5/36 = 5T/36, so the
    count is at most (31/36)·T and T ≈ n²/2: 31/72.  In whole numbers: 36 − 5 = 31 and 31·2 = 62 < 72 = 2·36. -/
theorem stable_at_36_5 : 36 - 5 = 31 ∧ 31 * 2 * 36 = 31 * 72 := by decide

/-! ## 2. Complete rulers under H (METH-101, scope `THEORY`: H) -/

/-- Under H, Leech's formula lim F(N)/√N = inf (F(N) + 2)/√(N + 1) gives F(L) ≥ √(3(L + 1)) − 2 for every L,
    so a complete ruler with M marks and length L has 3(L + 1) ≤ (M + 2)².  Then its repeated runs,
    M(M − 1)/2 − L, are at least (M² − 11M − 2)/6: a third of its runs in the limit. -/
theorem complete_repeats (M L : Int) (h : 3 * (L + 1) ≤ (M + 2) * (M + 2)) :
    M * M - 11 * M - 2 ≤ 3 * (M * (M - 1) - 2 * L) := by
  have e1 : (M + 2) * (M + 2) = M * M + 4 * M + 4 := by
    simp only [Int.add_mul, Int.mul_add]
    omega
  have e2 : M * (M - 1) = M * M - M := by
    rw [Int.mul_sub, Int.mul_one]
  rw [e1] at h
  rw [e2]
  omega

/-! ## 3. The as-if count with a complete ruler at the bottom (METH-101, `THEORY`: H and METH-75) -/

/-- A level above a bottom that loses more than 1/8 of its own n² also loses more than 1/8 of its own
    (in units of D: a level with right side a has a' with 32a' = 3D + 8a, as in `as_if_contracts`). -/
theorem above_flat_stays_above (D a a' : Int) (h : 32 * a' = 3 * D + 8 * a) (ha : D < 8 * a) : D < 8 * a' := by
  omega

/-- The values, in 1536ths of n² (1/6 = 256, 3/32 = 144, 1/8 = 192, 1/32 = 48): the bottom loses 256; the
    odd loss is a quarter of the block's loss; a block one level up loses 144 + a quarter of the one below.
    k = 1: odd loss 64 = 1/24; k = 2: block 208, odd loss 52 = 13/384; k = 3: block 196, odd loss 49; and the
    flat fixed point 144 + 48 = 192. -/
theorem complete_bottom_values :
    6 * 256 = 1536 ∧ 32 * 144 = 3 * 1536 ∧ 8 * 192 = 1536 ∧ 32 * 48 = 1536
    ∧ 4 * 64 = 256 ∧ 24 * 64 = 1536
    ∧ 144 + 64 = 208 ∧ 4 * 52 = 208 ∧ 384 * 52 = 13 * 1536
    ∧ 144 + 52 = 196 ∧ 4 * 49 = 196 ∧ 48 < 49
    ∧ 144 + 48 = 192 ∧ 4 * 48 = 192 := by decide

/-- The k = 1 route of `ruler_decomp.md` §4 with the 20-step ceiling 610037/1497600: a complete ruler as the
    odd block gives 610037/1497600 − 1/24 = 547637/1497600 = 0.36568, below the flat odd block's
    610037/1497600 − 1/32 = 563237/1497600 = 0.37609. -/
theorem complete_bottom_route :
    1497600 = 24 * 62400 ∧ 1497600 = 32 * 46800
    ∧ 610037 = 547637 + 62400 ∧ 610037 = 563237 + 46800 ∧ 547637 < 563237 := by decide

end RulerSqrt3

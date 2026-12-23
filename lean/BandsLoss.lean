/-
  BandsLoss.lean (2026-12-16): the arithmetic of `synthesis/bands.py` (FAM-158).
  The owner's question: why do the mountains and the staircases come up so short; is it holes?

  `e34cells bands` splits T − S for any arrangement into four parts by band of the sum range: forced odd and forced
  even (targets in a band beyond the runs of that parity that land there) and unforced even and unforced odd (runs
  that were there and repeated a sum).  For the 5:3 lane designs with two bands these are the four kinds of
  WORKING_THEORY §4as: parity, shape, tax, odd loss.  What is here is the arithmetic of the exact constants the
  driver fitted (three sizes of one class, the fourth agreeing, for every part): that the four parts add up to
  1/2 − c, and the comparisons the note draws from them.  Not here: the counts themselves (the engine, checked by
  its unit test against a direct count, and by the controls of part A against the stored constants) and the
  mountains, whose counts are not quadratics at the sizes used (MEAS. only).

  Init only; no Mathlib, no `sorry`, no `native_decide`.  Scope (SCOPES.md): `DESIGN`, the arrangements named.
-/

namespace BandsLoss

/-- The four parts add up to 1/2 − c, design by design (forced odd + forced even + unforced even + unforced odd,
    two bands).  4717 and 523 (flat), best1 and the plain two-step (staircases), the odd block in the middle
    (S0 | O | rev(S1), a mountain with the two-step's slopes), the tent with four steps a side (odd m, 5 and 7 not
    dividing m), the snake and two snakes. -/
theorem four_parts_add_up :
    (1 : Rat) / 2 - 4717 / 13824 = 1 / 16 + 1 / 16 + 0 + 467 / 13824
    ∧ (1 : Rat) / 2 - 523 / 1536 = 1 / 16 + 1 / 16 + 0 + 53 / 1536
    ∧ (1 : Rat) / 2 - 503 / 1440 = 1 / 16 + 3 / 64 + 1 / 144 + 11 / 320
    ∧ (1 : Rat) / 2 - 1001 / 2880 = 1 / 16 + 3 / 64 + 5 / 576 + 11 / 320
    ∧ (1 : Rat) / 2 - 2141 / 7200 = 3 / 32 + 1 / 32 + 5 / 96 + 23 / 900
    ∧ (1 : Rat) / 2 - 24042241 / 90316800 = 1 / 16 + 23 / 800 + 4170557 / 45158400 + 4533637 / 90316800
    ∧ (1 : Rat) / 2 - 1 / 4 = 5 / 64 + 3 / 64 + 5 / 64 + 3 / 64
    ∧ (1 : Rat) / 2 - 173 / 576 = 1 / 16 + 1 / 16 + 5 / 128 + 41 / 1152 := by decide +kernel

/-- The caps 1/2 − forced: the staircases' 25/64; the tent's (two bands) 327/800, above it by 29/1600; the odd
    block in the middle 3/8, below it.  So the tent's shape is the better one and the middle's the worse. -/
theorem caps :
    (1 : Rat) / 2 - (1 / 16 + 3 / 64) = 25 / 64
    ∧ (1 : Rat) / 2 - (1 / 16 + 23 / 800) = 327 / 800 ∧ (327 : Rat) / 800 - 25 / 64 = 29 / 1600
    ∧ (1 : Rat) / 2 - (3 / 32 + 1 / 32) = 3 / 8 ∧ (3 : Rat) / 8 < 25 / 64 := by decide +kernel

/-- The holes' share of the shortfall below the cap: at most 21/100 for the staircases (best1 1/144 of 1/144 + 11/320,
    the plain two-step 5/576 of 5/576 + 11/320), more than 3/5 for the tent and for the odd block in the middle. -/
theorem holes_share :
    100 * ((1 : Rat) / 144) < 21 * (1 / 144 + 11 / 320)
    ∧ 100 * ((5 : Rat) / 576) < 21 * (5 / 576 + 11 / 320)
    ∧ 3 * ((4170557 : Rat) / 45158400 + 4533637 / 90316800) < 5 * (4170557 / 45158400)
    ∧ 3 * ((5 : Rat) / 96 + 23 / 900) < 5 * (5 / 96) := by decide +kernel

/-- The holes against the staircase's: the tent's unforced even loss is more than ten times best1's 1/144, and the
    odd block in the middle's 5/96 is six times the plain two-step's 5/576 with the same slopes. -/
theorem holes_against_staircase :
    10 * ((1 : Rat) / 144) < 4170557 / 45158400 ∧ (5 : Rat) / 96 = 6 * (5 / 576) := by decide +kernel

end BandsLoss

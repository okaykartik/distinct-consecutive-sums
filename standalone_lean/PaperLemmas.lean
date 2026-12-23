/-
PaperLemmas.lean -- the arithmetic that written proofs of "Distinct consecutive sums of permutations" use.

Standalone Lean 4.37.0 file.  It imports nothing (Init only): no Mathlib, no `sorry`,
no `native_decide`, no added axiom.  Everything is a statement about natural numbers.

What is here: the finite arithmetic on which the paper's limit lemmas rest, and the inequalities between
integers at the end of three written proofs.
What is NOT here: the limits themselves (limsup / liminf statements), and none of the theorems of the paper.
-/

namespace PaperLemmas

/-! ## 1. Limit lemmas in the form epsilon = 1/m -/

/-- General upper form.  If `a*S ≤ b*n^2 + C*n` and `n ≥ m*C`, then
`a*m*S ≤ (b*m + 1)*n^2`, that is `S/n^2 ≤ b/a + 1/(a*m)`. -/
theorem upper_eps_general (a b C S n m : Nat)
    (h : a * S ≤ b * n ^ 2 + C * n) (hn : m * C ≤ n) :
    a * m * S ≤ (b * m + 1) * n ^ 2 := by
  rw [Nat.pow_two] at h ⊢
  have h1 : m * (a * S) ≤ m * (b * (n * n) + C * n) := Nat.mul_le_mul_left m h
  have h2 : m * C * n ≤ n * n := Nat.mul_le_mul_right n hn
  have e1 : m * (a * S) = a * m * S := by
    rw [← Nat.mul_assoc, Nat.mul_comm m a]
  have e2 : m * (b * (n * n) + C * n) = b * m * (n * n) + m * C * n := by
    rw [Nat.mul_add, Nat.mul_assoc m C n, Nat.mul_assoc b m, Nat.mul_left_comm m b]
  have e3 : (b * m + 1) * (n * n) = b * m * (n * n) + n * n := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [e1, e2] at h1
  rw [e3]
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

/-- General lower form.  If `a*S + K*n ≥ b*n^2` and `n ≥ m*K`, then
`a*m*S + n^2 ≥ b*m*n^2`, that is `S/n^2 ≥ b/a - 1/(a*m)`. -/
theorem lower_eps_general (a b K S n m : Nat)
    (h : b * n ^ 2 ≤ a * S + K * n) (hn : m * K ≤ n) :
    b * m * n ^ 2 ≤ a * m * S + n ^ 2 := by
  rw [Nat.pow_two] at h ⊢
  have h1 : m * (b * (n * n)) ≤ m * (a * S + K * n) := Nat.mul_le_mul_left m h
  have h2 : m * K * n ≤ n * n := Nat.mul_le_mul_right n hn
  have e1 : m * (b * (n * n)) = b * m * (n * n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm m b]
  have e2 : m * (a * S + K * n) = a * m * S + m * K * n := by
    rw [Nat.mul_add, Nat.mul_assoc m K n, Nat.mul_assoc a m, Nat.mul_left_comm m a]
  rw [e1, e2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

/-- Upper bound, constants of the upper bound for the maximum (0.43785).  From `10^7 * S ≤ 4378500 * n^2 + C * n`:
for every `m ≥ 1` and every `n ≥ m*C`, `10^7 * m * S ≤ (4378500*m + 1) * n^2`.
(The hypothesis `m ≥ 1` is not needed for the inequality; it is kept so that the
statement reads as "epsilon = 1/m".) -/
theorem limsupA_finite (C S n m : Nat) (_hm : 1 ≤ m)
    (h : 10 ^ 7 * S ≤ 4378500 * n ^ 2 + C * n) (hn : m * C ≤ n) :
    10 ^ 7 * m * S ≤ (4378500 * m + 1) * n ^ 2 :=
  upper_eps_general (10 ^ 7) 4378500 C S n m h hn

/-- Lower bound, constants of the lower bound for the maximum (0.3548312).  From
`358318080000 * S + 10^26 * n ≥ 127142465567 * n^2`: for every `m ≥ 1` and every
`n ≥ m * 10^26`, `358318080000 * m * S + n^2 ≥ 127142465567 * m * n^2`. -/
theorem liminfB_finite (S n m : Nat) (_hm : 1 ≤ m)
    (h : 127142465567 * n ^ 2 ≤ 358318080000 * S + 10 ^ 26 * n)
    (hn : m * 10 ^ 26 ≤ n) :
    127142465567 * m * n ^ 2 ≤ 358318080000 * m * S + n ^ 2 :=
  lower_eps_general 358318080000 127142465567 (10 ^ 26) S n m h hn

/-! ## 2. Rational comparisons, cross-multiplied -/

/-- `4378500 / 10^7 = 8757 / 20000`. -/
theorem upper_constant_reduced : 4378500 * 20000 = 8757 * 10 ^ 7 := by decide

/-- `1/2 - 8757/20000 = 1243/20000`. -/
theorem complement_constant : 8757 + 1243 = 20000 / 2 := by decide

/-- `3178450927 / 7210083528 > 8757 / 20000`. -/
theorem odd_constant_gt_upper : 8757 * 7210083528 < 3178450927 * 20000 := by decide

/-- `3178450927 / 7210083528 > 0.4408341`. -/
theorem odd_constant_gt_decimal : 4408341 * 7210083528 < 3178450927 * 10 ^ 7 := by decide

/-- `(10006/10007)^2 * (127/288 - 1/20012) = 3178450927 / 7210083528`, cleared of
denominators and with the subtraction moved to the other side. -/
theorem odd_constant_identity :
    10006 ^ 2 * 127 * 20012 * 7210083528
      = 3178450927 * 10007 ^ 2 * 288 * 20012 + 10006 ^ 2 * 288 * 7210083528 := by decide

/-- `127142465567 / 358318080000 > 0.3548312`. -/
theorem lower_constant_gt_decimal :
    3548312 * 358318080000 < 127142465567 * 10 ^ 7 := by decide

/-! ## 3. The exponent of the minimum problem -/

set_option exponentiation.threshold 8000 in
/-- `132.8647^2000 < 16^3527`, that is `log_16 132.8647 < 3527/2000 = 1.7635`. -/
theorem exponent_certificate : 1328647 ^ 2000 < 10 ^ 8000 * 16 ^ 3527 := by decide

/-- `log_16 132.8647 < 881727/500000 = 1.763454`. -/
theorem exponent16_upper : 1328647 ^ 500000 < 10 ^ 2000000 * 16 ^ 881727 := by decide +kernel

/-- `log_16 132.8647 > 1.763453`. -/
theorem exponent16_lower : 10 ^ 4000000 * 16 ^ 1763453 < 1328647 ^ 1000000 := by decide +kernel

/-- `7.37228^10000 > 3^18184`: with `7.37228 < (9 + sqrt 33)/2` this gives `log_3 ((9 + sqrt 33)/2) > 1.8184`. -/
theorem exponent3_lower : 3 ^ 18184 * 10 ^ 50000 < 737228 ^ 10000 := by decide +kernel

/-- `7.37229^10000 < 3^18185`: with `(9 + sqrt 33)/2 < 7.37229` this gives `log_3 ((9 + sqrt 33)/2) < 1.8185`. -/
theorem exponent3_upper : 737229 ^ 10000 < 3 ^ 18185 * 10 ^ 50000 := by decide +kernel

/-- `6.82842^10000 > 3^17486`: with `6.82842 < 4 + 2 sqrt 2` this gives `log_3 (4 + 2 sqrt 2) > 1.7486`. -/
theorem sumexponent3_lower : 3 ^ 17486 * 10 ^ 50000 < 682842 ^ 10000 := by decide +kernel

/-- `6.82843^10000 < 3^17487`: with `4 + 2 sqrt 2 < 6.82843` this gives `log_3 (4 + 2 sqrt 2) < 1.7487`. -/
theorem sumexponent3_upper : 682843 ^ 10000 < 3 ^ 17487 * 10 ^ 50000 := by decide +kernel

/-- The enclosures of the two irrational numbers: `7.37228 < (9 + sqrt 33)/2 < 7.37229`, that is
`5.74456 < sqrt 33 < 5.74458`, and `6.82842 < 4 + 2 sqrt 2 < 6.82843`, that is `1.41421 < sqrt 2 < 1.414215`. -/
theorem sqrt33_enclosure : 574456 ^ 2 < 33 * 10 ^ 10 ∧ 33 * 10 ^ 10 < 574458 ^ 2 := by decide
theorem sqrt2_enclosure : 141421 ^ 2 < 2 * 10 ^ 10 ∧ 2 * 10 ^ 12 < 1414215 ^ 2 := by decide

/-! ## 4. Scope of the certificate barrier -/

/-- Indicator of `k ≥ 1`. -/
def ind (k : Nat) : Nat := if 1 ≤ k then 1 else 0

/-- The certificate inequality at one value: `D * [k ≥ 1] ≤ α + β * k` for all `k`. -/
def CertIneq (D α β : Nat) : Prop := ∀ k : Nat, D * ind k ≤ α + β * k

/-- The choice adapted to a multiplicity `r`: `α = D` if `r ≥ 1`, else `α = 0`. -/
def alphaOf (D r : Nat) : Nat := if 1 ≤ r then D else 0

/-- The choice adapted to a multiplicity `r`: `β = 0` if `r ≥ 1`, else `β = D`. -/
def betaOf (D r : Nat) : Nat := if 1 ≤ r then 0 else D

/-- The adapted choice satisfies the certificate inequality for every `k`. -/
theorem adapted_is_certificate (D r : Nat) : CertIneq D (alphaOf D r) (betaOf D r) := by
  intro k
  unfold alphaOf betaOf ind
  by_cases hr : 1 ≤ r
  · by_cases hk : 1 ≤ k
    · simp [hr, hk]
    · simp [hr, hk]
  · by_cases hk : 1 ≤ k
    · simp only [hr, hk, ite_true, ite_false, Nat.mul_one, Nat.zero_add]
      exact Nat.le_mul_of_pos_right D hk
    · simp [hr, hk]

/-- The adapted choice is tight at `r`: `α + β * r = D * [r ≥ 1]`. -/
theorem adapted_is_tight (D r : Nat) :
    alphaOf D r + betaOf D r * r = D * ind r := by
  unfold alphaOf betaOf ind
  by_cases hr : 1 ≤ r
  · simp [hr]
  · have h0 : r = 0 := by omega
    simp [h0]

end PaperLemmas

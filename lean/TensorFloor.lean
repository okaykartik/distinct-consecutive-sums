/-
  Erdős Problem #34, minimum side: the tensor-power floor for one digit level (2026-12-16, CNT-25, METH-110).

  Scope `MIN-DESIGN` (`SCOPES.md` §6): one level pattern (π, e) of the digit-additive permutations of METH-43.
  Put the same pattern on k levels (n = 2b^k).  Two facts about the count S_k of distinct run sums are used as
  hypotheses here, because they are proved elsewhere:
    * the per-level upper bound of BND-25 (from METH-43): S_k ≤ (FF^k − 1)/2 + (GG^k − 1)/2 + GF^k + 2b^k, so
      S_k ≤ 2m^k + 2b^k with m = max(FF, GG, GF);
    * the floor of BND-24 for every permutation: S > n√(n − 1)/4, i.e. 16·S² > n²(n − 1), here
      16·S_k² > 4·b^(2k)·(2b^k − 1).
  From them, for every k, b^(3k) < 16·m^(2k) + 17·b^(2k) (`level_inequality`), and that for every k forces
  b³ ≤ m² (`tensor_floor`): max(FF, GG, GF) ≥ b^(3/2), a statement about one level alone.

  Core Lean 4.37 only, standalone (no imports), no `sorry`, no `native_decide`.  Every theorem depends only on
  [propext, Classical.choice, Quot.sound].  Check: `lean -M 4000 TensorFloor.lean`.
-/

namespace E34TensorFloor

/-- Bernoulli in Nat form: x·(x + 1)^k ≥ x^k·(x + k) -/
theorem bernoulli (x : Nat) : ∀ k, x ^ k * (x + k) ≤ x * (x + 1) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli x k
    have h1 : x ^ (k + 1) * (x + (k + 1)) ≤ x ^ k * (x + k) * (x + 1) := by
      rw [Nat.pow_succ]
      have : x * (x + (k + 1)) ≤ (x + k) * (x + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        rw [Nat.mul_comm k x]; omega
      calc x ^ k * x * (x + (k + 1)) = x ^ k * (x * (x + (k + 1))) := by rw [Nat.mul_assoc]
        _ ≤ x ^ k * ((x + k) * (x + 1)) := Nat.mul_le_mul_left _ this
        _ = x ^ k * (x + k) * (x + 1) := by rw [Nat.mul_assoc]
    calc x ^ (k + 1) * (x + (k + 1)) ≤ x ^ k * (x + k) * (x + 1) := h1
      _ ≤ x * (x + 1) ^ k * (x + 1) := Nat.mul_le_mul_right _ ih
      _ = x * (x + 1) ^ (k + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- if 1 ≤ x and x + 1 ≤ y then 32·x^k ≤ y^k for k = 32x -/
theorem pow_gap (x y : Nat) (hx : 1 ≤ x) (hxy : x + 1 ≤ y) : 32 * x ^ (32 * x) ≤ y ^ (32 * x) := by
  have hb := bernoulli x (32 * x)
  have h1 : x * (32 * x ^ (32 * x)) ≤ x * (x + 1) ^ (32 * x) := by
    have e : x * (32 * x ^ (32 * x)) = x ^ (32 * x) * (32 * x) := by
      simp only [Nat.mul_comm, Nat.mul_assoc]
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hb
  have h2 : 32 * x ^ (32 * x) ≤ (x + 1) ^ (32 * x) := Nat.le_of_mul_le_mul_left h1 (by omega)
  exact Nat.le_trans h2 (Nat.pow_le_pow_left hxy _)

/-- the limit step: if b^(3k) < 16·m^(2k) + 17·b^(2k) for every k, then b³ ≤ m² -/
theorem tensor_floor (b m : Nat) (hb : 2 ≤ b) (h : ∀ k, b ^ (3 * k) < 16 * m ^ (2 * k) + 17 * b ^ (2 * k)) :
    b ^ 3 ≤ m ^ 2 := by
  apply Nat.le_of_not_lt
  intro hlt
  -- with x = m², y = b³ ≥ x + 1, take k = 32x + 6
  have hxy : m ^ 2 + 1 ≤ b ^ 3 := hlt
  have hk := h (32 * m ^ 2 + 6)
  -- the b^(2k) part: 34·b^(2k) ≤ b^(3k), since b^k ≥ 2^k ≥ 64
  have hk6 : 64 ≤ b ^ (32 * m ^ 2 + 6) := by
    have : 2 ^ 6 ≤ 2 ^ (32 * m ^ 2 + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (32 * m ^ 2 + 6) ≤ b ^ (32 * m ^ 2 + 6) := Nat.pow_le_pow_left hb _
    simp at this; omega
  have e3 : b ^ (3 * (32 * m ^ 2 + 6)) = b ^ (2 * (32 * m ^ 2 + 6)) * b ^ (32 * m ^ 2 + 6) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hB : 34 * b ^ (2 * (32 * m ^ 2 + 6)) ≤ b ^ (3 * (32 * m ^ 2 + 6)) / 2 + b ^ (3 * (32 * m ^ 2 + 6)) / 2 := by
    rw [e3]
    have := Nat.mul_le_mul_left (b ^ (2 * (32 * m ^ 2 + 6))) hk6
    omega
  -- the m part: 32·m^(2k) ≤ b^(3k)
  have hM : 32 * m ^ (2 * (32 * m ^ 2 + 6)) ≤ b ^ (3 * (32 * m ^ 2 + 6)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    have hp := pow_gap (m ^ 2) (b ^ 3) hm2 hxy
    have e1 : m ^ (2 * (32 * m ^ 2 + 6)) = (m ^ 2) ^ (32 * m ^ 2) * (m ^ 2) ^ 6 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1
    have e2 : b ^ (3 * (32 * m ^ 2 + 6)) = (b ^ 3) ^ (32 * m ^ 2) * (b ^ 3) ^ 6 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1
    rw [e1, e2]
    have h6 : (m ^ 2) ^ 6 ≤ (b ^ 3) ^ 6 := Nat.pow_le_pow_left (by omega) _
    calc 32 * ((m ^ 2) ^ (32 * m ^ 2) * (m ^ 2) ^ 6) = 32 * (m ^ 2) ^ (32 * m ^ 2) * (m ^ 2) ^ 6 := by
          rw [Nat.mul_assoc]
      _ ≤ (b ^ 3) ^ (32 * m ^ 2) * (b ^ 3) ^ 6 := Nat.mul_le_mul hp h6
  omega

/-- (2A + 2B)² ≤ 8A² + 8B² -/
theorem sq_two_sum (A B : Nat) : (2 * A + 2 * B) * (2 * A + 2 * B) ≤ 8 * (A * A) + 8 * (B * B) := by
  have hamgm : 2 * (A * B) ≤ A * A + B * B := by
    rcases Nat.le_total A B with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm t A]
      have := Nat.zero_le (t * t); omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm t B]
      have := Nat.zero_le (t * t); omega
  have e : (2 * A + 2 * B) * (2 * A + 2 * B) = 4 * (A * A) + 8 * (A * B) + 4 * (B * B) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_mul_mul_comm 2 A 2 A, Nat.mul_mul_mul_comm 2 A 2 B,
      Nat.mul_mul_mul_comm 2 B 2 A, Nat.mul_mul_mul_comm 2 B 2 B, Nat.mul_comm B A]
    omega
  omega

/-- BND-24's floor and BND-25's upper bound at n = 2b^k give the level inequality -/
theorem level_inequality (b m k S : Nat) (hup : S ≤ 2 * m ^ k + 2 * b ^ k)
    (hfloor : 4 * b ^ (2 * k) * (2 * b ^ k - 1) < 16 * (S * S)) :
    b ^ (3 * k) < 16 * m ^ (2 * k) + 17 * b ^ (2 * k) := by
  have e3 : b ^ (3 * k) = b ^ k * b ^ k * b ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have e2 : b ^ (2 * k) = b ^ k * b ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have em : m ^ (2 * k) = m ^ k * m ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [e3, e2, em]
  rw [e2] at hfloor
  generalize b ^ k = B at hup hfloor ⊢
  generalize m ^ k = A at hup hfloor ⊢
  have hS : S * S ≤ (2 * A + 2 * B) * (2 * A + 2 * B) := Nat.mul_le_mul hup hup
  have hq := sq_two_sum A B
  have hf : 4 * (B * B) * (2 * B - 1) + 4 * (B * B) = 8 * (B * B * B) := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    have : 2 * B - 1 + 1 = 2 * B := by omega
    calc 4 * (B * B) * (2 * B - 1) + 4 * (B * B) = 4 * (B * B) * (2 * B - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 8 * (B * B * B) := by rw [this]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- **CNT-25.** If the level counts S_k satisfy BND-25's bound with m = max(FF, GG, GF) and BND-24's floor at every
    k, then m² ≥ b³: the largest of the three classes of one level has at least b^(3/2) elements. -/
theorem level_class_floor (b m : Nat) (hb : 2 ≤ b) (S : Nat → Nat)
    (hup : ∀ k, S k ≤ 2 * m ^ k + 2 * b ^ k)
    (hfloor : ∀ k, 4 * b ^ (2 * k) * (2 * b ^ k - 1) < 16 * (S k * S k)) :
    b ^ 3 ≤ m ^ 2 :=
  tensor_floor b m hb (fun k => level_inequality b m k (S k) (hup k) (hfloor k))

end E34TensorFloor

#print axioms E34TensorFloor.tensor_floor
#print axioms E34TensorFloor.level_class_floor

/-
# The rigid even-length term of the delay-`d` antipodal Welch chain at a cancelling root

Scope: `AFFINE-DESIGN` (`SCOPES.md` §1): one named construction, the delay-`d` antipodal Welch chain at a
cancelling root, at its sizes `n = 2(p - 1)`, in every reading `A·v + B`.  Claim `CNT-68`.  Nothing here bounds `c`,
`c_odd` or the best count of any reading over every permutation.

Core Lean 4 only (no Mathlib, no `sorry`, no `native_decide`, no new axioms).  Companion of
`review/grad_review_2026-12-20/reviewer_2/BOOK_PROOF.md` (reviewer 2, graduate review 2026-12-20).  Run as
`lean -M 4000 RigidTerm.lean` (Lean 4.37.0).

What is proved here:

* `wide_eq_narrow_shift`, `wide_eq_narrow_shift_back`: Lemma 3 of the book proof in abstract form.  If the
  narrow strand is `N b = b*C + K₂ + σ b`, the wide strand is `W a = a*C + K₁ + p*c a - σ a`, and the window
  sums satisfy `σ (a + h) = D - σ a`, then the wide strand is the narrow strand half a cycle later plus a
  constant plus the staircase `p * c`.
* `rigid_pair_iff`, `rigid_pair_iff_back`: Theorem A part 3, the equality step.  A wide-wide run and its narrow-narrow partner have the
  same sum exactly when the staircase takes the same value at both ends.
* `staircase_is_ceiling`: Lemma 2, `c = ⌈2σ/p⌉`.
* `theoremA_instances`, `theoremA_instance_37`, `theoremA_instance_53`: Theorem A part 4 checked by the kernel
  on thirteen chains (`p = 13, 17, 29, 37, 53`, delays `1, 2, 3`, both starting units): the number of distinct
  (length, sum) among the even-length runs between full-window prefixes, counted directly from the
  arrangement, equals `(m - d)² - N_E` with `N_E` computed from the staircase alone.

What is NOT proved here: the general statement of Theorem A for every prime (the uniqueness of the
partner uses the primitive root modulo `p`; that step is a paper proof in `BOOK_PROOF.md`, tested by
`rigid_exact_check.py` on 578 chains), and nothing about limits (Theorem B).
-/

set_option autoImplicit false

namespace E34RigidTerm

/-! ## 1. The abstract strand lemmas -/

/-- **Lemma 3 (abstract).** Narrow strand `N b = b*C + K₂ + σ b`, wide strand
    `W a = a*C + K₁ + p*c a - σ a`, and `σ (a + h) = D - σ a`.  Then
    `W a = N (a + h) + (K₁ - K₂ - h*C - D) + p * c a`. -/
theorem wide_eq_narrow_shift (p C K₁ K₂ D : Int) (h : Nat) (W N σ c : Nat → Int) (a : Nat)
    (hN : N (a + h) = ((a + h : Nat) : Int) * C + K₂ + σ (a + h))
    (hW : W a = (a : Int) * C + K₁ + p * c a - σ a)
    (hσ : σ (a + h) = D - σ a) :
    W a = N (a + h) + (K₁ - K₂ - (h : Int) * C - D) + p * c a := by
  have e : ((a + h : Nat) : Int) * C = (a : Int) * C + (h : Int) * C := by
    rw [Int.natCast_add, Int.add_mul]
  rw [hN, hW, hσ, e]
  omega

/-- **Lemma 3, second half (abstract).** With also `c (a + h) = M - c a`, a wide prefix in the second
    half-cycle is the narrow prefix half a cycle EARLIER, plus a constant, MINUS the staircase. -/
theorem wide_eq_narrow_shift_back (p C K₁ K₂ D M : Int) (h : Nat) (W N σ c : Nat → Int) (a : Nat)
    (hN : N a = (a : Int) * C + K₂ + σ a)
    (hW : W (a + h) = ((a + h : Nat) : Int) * C + K₁ + p * c (a + h) - σ (a + h))
    (hσ : σ (a + h) = D - σ a)
    (hc : c (a + h) = M - c a) :
    W (a + h) = N a + (K₁ - K₂ + (h : Int) * C - D + p * M) - p * c a := by
  have e : ((a + h : Nat) : Int) * C = (a : Int) * C + (h : Int) * C := by
    rw [Int.natCast_add, Int.add_mul]
  have e2 : p * (M - c a) = p * M - p * c a := Int.mul_sub p M (c a)
  rw [hN, hW, hσ, hc, e, e2]
  omega

/-- **Theorem A part 3, the equality step.** If `W a = N (a + h) + K + p * c a` at both ends, the wide-wide
    run `(a, b)` and the narrow-narrow run `(a + h, b + h)` have the same sum exactly when `c a = c b`. -/
theorem rigid_pair_iff (p K : Int) (hp : p ≠ 0) (h : Nat) (W N c : Nat → Int) (a b : Nat)
    (ha : W a = N (a + h) + K + p * c a) (hb : W b = N (b + h) + K + p * c b) :
    W b - W a = N (b + h) - N (a + h) ↔ c a = c b := by
  constructor
  · intro e
    have e2 : p * c a = p * c b := by rw [ha, hb] at e; omega
    exact Int.eq_of_mul_eq_mul_left hp e2
  · intro e
    rw [ha, hb, e]
    omega

/-- The same for a pair in the second half-cycle, where the staircase enters with a minus sign. -/
theorem rigid_pair_iff_back (p K : Int) (hp : p ≠ 0) (h : Nat) (W N c : Nat → Int) (a b : Nat)
    (ha : W (a + h) = N a + K - p * c a) (hb : W (b + h) = N b + K - p * c b) :
    W (b + h) - W (a + h) = N b - N a ↔ c a = c b := by
  constructor
  · intro e
    have e2 : p * c a = p * c b := by rw [ha, hb] at e; omega
    exact Int.eq_of_mul_eq_mul_left hp e2
  · intro e
    rw [ha, hb, e]
    omega

/-- **Lemma 2.** If `2σ + w = p * c` with `0 < w < p`, then `c = ⌈2σ/p⌉`: `p (c - 1) < 2σ < p c`. -/
theorem staircase_is_ceiling (p σ w c : Int) (hw0 : 0 < w) (hwp : w < p) (hc : 2 * σ + w = p * c) :
    p * (c - 1) < 2 * σ ∧ 2 * σ < p * c := by
  have e : p * (c - 1) = p * c - p := by rw [Int.mul_sub, Int.mul_one]
  rw [e]
  omega

/-! ## 2. The chain itself, and Theorem A part 4 on concrete primes -/

/-- Welch power `w_k = u * g^k mod p`. -/
def wp (p g u k : Nat) : Nat := (u * g ^ k) % p

/-- The delay-`d` antipodal Welch chain at 0-based position `k < 2(p-1)`, exactly as `synthesis/a3_crack.c`
    builds it (`u = 1`) and as `lean_oe/DelayWelchAffineChains.lean` defines `delayWelchPerm` (`u = g`). -/
def chain (p g d u k : Nat) : Nat :=
  if k < d + 1 then (p - 1) + wp p g u k
  else if k < 2 * (p - 1) - d - 1 then
    if (k - (d + 1)) % 2 = 0 then (p - 1) + 1 - wp p g u ((k - (d + 1)) / 2)
    else (p - 1) + wp p g u ((k - (d + 1)) / 2 + d + 1)
  else (p - 1) + 1 - wp p g u (k - (p - 1))

/-- Prefix sum `P(k)` of the chain. -/
def pre (p g d u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pre p g d u k + chain p g d u k

/-- Number of distinct entries of a list. -/
def distinctCount : List Nat → Nat
  | [] => 0
  | x :: xs => if xs.contains x then distinctCount xs else distinctCount xs + 1

/-- Number of pairs `i < j` of equal entries of a list. -/
def equalPairs : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y == x)).length + equalPairs xs

/-- Sums of the even-length runs of block distance `D` between two full-window prefixes: the wide-wide runs
    `P(d+1+2(a+D)) - P(d+1+2a)`, `a + D ≤ m-d-1`, then the narrow-narrow runs `P(d+2(s+D)) - P(d+2s)`,
    `s + D ≤ m-d`. -/
def runSums (p g d u D : Nat) : List Nat :=
  ((List.range (p - 1 - d - D)).map
      (fun a => pre p g d u (d + 1 + 2 * (a + D)) - pre p g d u (d + 1 + 2 * a))) ++
  ((List.range (p - 1 - d + 1 - D)).map
      (fun s => pre p g d u (d + 2 * (s + D)) - pre p g d u (d + 2 * s)))

/-- Distinct (length, sum) among the even-length runs between full-window prefixes. -/
def distinctEven (p g d u : Nat) : Nat :=
  ((List.range (p - 1 - d)).map (fun i => distinctCount (runSums p g d u (i + 1)))).foldl (· + ·) 0

/-- Window sum `σ_k = w_k + … + w_(k+d-1)`. -/
def sigma (p g u k : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sigma p g u k j + wp p g u (k + j)

/-- The staircase `c_k = (2σ_k + w_(k+d)) / p`. -/
def stair (p g d u k : Nat) : Nat := (2 * sigma p g u k d + wp p g u (k + d)) / p

/-- `p` divides `2σ_k + w_(k+d)` for every `k < p - 1` (the cancelling-root property, checked). -/
def stairExact (p g d u : Nat) : Bool :=
  (List.range (p - 1)).all (fun k => (2 * sigma p g u k d + wp p g u (k + d)) % p == 0)

/-- `N_E = Σ_i C(n_i, 2) + C(n'_i, 2)`: equal pairs of the staircase on `0..h-d` and on `0..h-d-1`. -/
def rigidCount (p g d u : Nat) : Nat :=
  equalPairs ((List.range ((p - 1) / 2 - d + 1)).map (stair p g d u)) +
  equalPairs ((List.range ((p - 1) / 2 - d)).map (stair p g d u))

/-- Theorem A part 4 for one chain, as a decidable statement (with the cancelling-root property checked). -/
def TheoremA (p g d u : Nat) : Prop :=
  stairExact p g d u = true ∧
  distinctEven p g d u + rigidCount p g d u = (p - 1 - d) * (p - 1 - d)

instance (p g d u : Nat) : Decidable (TheoremA p g d u) := by
  unfold TheoremA; exact inferInstance

/-- **Theorem A part 4, kernel-checked instances.** Delay 1 (`g = -2`), delay 2 (`(g+1)² = -1`), delay 3
    (`g³ + 2g² + 2g + 2 = 0`), with the starting unit `u = 1` (a3_crack.c) and `u = g` (the Lean file's
    `welchOrbitIdx`). -/
theorem theoremA_instances :
    TheoremA 13 11 1 1 ∧ TheoremA 13 11 1 11 ∧ TheoremA 13 7 2 1 ∧ TheoremA 13 7 2 7 ∧
    TheoremA 17 3 2 1 ∧ TheoremA 17 5 3 1 ∧ TheoremA 29 11 2 1 ∧ TheoremA 29 15 3 15 := by
  decide +kernel

theorem theoremA_instance_37 : TheoremA 37 35 1 1 ∧ TheoremA 37 5 2 1 := by
  decide +kernel

theorem theoremA_instance_53 : TheoremA 53 51 1 1 ∧ TheoremA 53 22 2 1 ∧ TheoremA 53 3 3 3 := by
  decide +kernel

end E34RigidTerm

#print axioms E34RigidTerm.wide_eq_narrow_shift
#print axioms E34RigidTerm.wide_eq_narrow_shift_back
#print axioms E34RigidTerm.rigid_pair_iff
#print axioms E34RigidTerm.rigid_pair_iff_back
#print axioms E34RigidTerm.staircase_is_ceiling
#print axioms E34RigidTerm.theoremA_instances
#print axioms E34RigidTerm.theoremA_instance_37
#print axioms E34RigidTerm.theoremA_instance_53

import OEUpper
import TwoAxisAndAffineViews
import OpenChainAllViews
import BundleA

/-!
# Delay-$d$ Antipodal Welch Chains, Universal $A \ge 2d + 2$ Affine Freeze,
# Interior Mod-$p$ Zero-Collision Theorem, & Exact Polar Multiplicity Laws

Pure Init-only Core Lean 4 (`v4.37.0`) formalization (ZERO Mathlib, ZERO `Real`,
ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings).

## Main Theorems (`E34DelayPolar`)

1. **Universal Polar Multiplicity Identity & Concave Cauchy-Schwarz Bound (`ALL`, `ALL-AFFINE`):**
   - `polar_mult_exact_identity`: for every finite support `S` and multiplicity function `mult`,
     `2 * sumLost S mult + sumDepth4 S mult = sumPairs S mult + sumRep S mult`
     where `sumLost = ∑ (k - 1)`, `sumPairs = ∑ k(k - 1)/2 = G`, `sumRep = ∑ 1_{k ≥ 2} = H`,
     and `sumDepth4 = ∑_{k ≥ 4} (k - 2)(k - 3)/2`.
   - `polar_mult_exact_of_maxdepth_le_3`: whenever `∀ s ∈ S, mult s ≤ 3`, exact
     `2 * sumLost S mult = sumPairs S mult + sumRep S mult` (zero depth-4 error).
   - `polar_mult_cauchy_schwarz_bound`: pure-`Nat` universal concave polar bound
     `sumLost S mult * sumLost S mult + sumRep S mult * sumLost S mult ≤ 2 * sumRep S mult * sumPairs S mult`
     (equivalent over `ℝ` to `L ≤ (H/2)(√(1 + 8G/H) - 1)`), with `polar_mult_cauchy_schwarz_eq_of_const_mult`.
   - `list_sumLost_eq`, `list_polar_exact_identity`, `list_polar_cauchy_schwarz_bound`: lifts
     directly to ANY list `xs : List Nat` (in particular odd/even run sums of any permutation
     under any affine reading), with `sumLost = xs.length - S.length`.

2. **General Delay-$d$ Antipodal Chain `delayChainPerm m d idx` & Universal $A \ge 2d + 2$ Freeze (`ALL-AFFINE`, `PAIRED`):**
   - Unifies `d = 0` (`delayChainPerm_zero_constPairSum`: constant pair sum `2m + 1`, covering
     divisor-snakes and Welch pairs) and `d = 1` (`delayChainPerm_one_eq_openChain`: exact `openChainPerm`).
   - `delayChain_isPerm`: valid permutation `IsPerm (2 * m)` for every `0 < m`, `d < m`, `IsPerm m idx`.
   - `delayChain_prefix_head`, `delayChain_prefix_interior_hi`, `delayChain_prefix_interior_lo`,
     `delayChain_prefix_tail`: exact closed-form prefix sums across all four regions.
   - `delayChain_spread_bound`: universal one-sided prefix spread
     `0 ≤ 2 * P(k) - k * (2m + 1) ≤ (d + 1) * (2m - 1)` for EVERY `0 ≤ k ≤ 2m` and EVERY `IsPerm m idx`.
   - `delayChain_affine_eq_sameLen_ge` & `delayChain_colour_eq_sameLen_ge`: unconditional global and
     colour-resolved freeze to `sameLenCount` for EVERY coprime `(A, B)` with `2 * d + 2 ≤ A`.

3. **Exact Interior Mod-$p$ Zero-Collision Theorem for Delay-$d$ Welch Antipodal Chains (`ALL-AFFINE`, `ODD-ALL`, `DESIGN`):**
   - `welchIdx_isPerm`: `k ↦ g ^ k % p` is `IsPerm (p - 1)` for every prime `p` and primitive root `g`.
   - `geomSum_mul_pred` & `welch_moving_sum_mod`: `rangeSum (welchIdx p g) k w % p = (g ^ k * geomSum g w) % p`.
   - `delayChain_welch_interior_EE_zero_coll` & `delayChain_welch_interior_OO_zero_coll`:
     whenever `1 ≤ d`, `d + 1 < p - 1`, for EVERY even length `2 * r` (`0 < r < p - 1`),
     interior even-start (`EE`) and interior odd-start (`OO`) runs are **pairwise distinct mod `p`**
     (literally ZERO same-sector collisions for all delays `d`!).
   - `delayChain_welch_interior_EO_zero_coll_nonresonant`, `delayChain_welch_EO_resonant_len_unique`,
     `delayChain_welch_interior_OE_zero_coll_nonresonant`, `delayChain_welch_OE_resonant_len_unique`:
     for EVERY odd length `2 * r + 1`, interior `EO` (resp. `OE`) runs are pairwise distinct mod `p`
     except at AT MOST ONE resonant odd length each.
-/

namespace E34DelayPolar

open E34OE E34TwoAxis E34OpenChain E34BundleA

/-! ============================================================================
    Section 1: Universal Polar Multiplicity Identity & Concave Cauchy-Schwarz
    ============================================================================ -/

/-- Lost sums `∑_{s ∈ S} (mult s - 1)`. -/
def sumLost (S : List Nat) (mult : Nat → Nat) : Nat :=
  (S.map (fun s => mult s - 1)).sum

/-- Total colliding pairs `G = ∑_{s ∈ S} mult(s) * (mult(s) - 1) / 2`. -/
def sumPairs (S : List Nat) (mult : Nat → Nat) : Nat :=
  (S.map (fun s => mult s * (mult s - 1) / 2)).sum

/-- Total repeated sums `H = ∑_{s ∈ S} 1_{mult(s) ≥ 2}`. -/
def sumRep (S : List Nat) (mult : Nat → Nat) : Nat :=
  (S.map (fun s => if 2 ≤ mult s then 1 else 0)).sum

/-- Depth-`≥ 4` excess `E_4 = ∑_{s ∈ S, mult(s) ≥ 4} (mult(s) - 2) * (mult(s) - 3) / 2`. -/
def sumDepth4 (S : List Nat) (mult : Nat → Nat) : Nat :=
  (S.map (fun s => if 4 ≤ mult s then (mult s - 2) * (mult s - 3) / 2 else 0)).sum

private theorem two_dvd_mul_succ (n : Nat) : 2 ∣ (n + 1) * n := by
  by_cases h : n % 2 = 0
  · refine ⟨(n + 1) * (n / 2), ?_⟩
    have hn : n = 2 * (n / 2) := by omega
    calc (n + 1) * n = (n + 1) * (2 * (n / 2)) := by rw [← hn]
      _ = 2 * ((n + 1) * (n / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) 2, Nat.mul_assoc]
  · refine ⟨((n + 1) / 2) * n, ?_⟩
    have hn : n + 1 = 2 * ((n + 1) / 2) := by omega
    calc (n + 1) * n = 2 * ((n + 1) / 2) * n := by rw [← hn]
      _ = 2 * (((n + 1) / 2) * n) := Nat.mul_assoc 2 _ n

/-- Pointwise exact multiplicity identity:
    `2 * (k - 1) + (if 4 ≤ k then (k - 2) * (k - 3) / 2 else 0) = k * (k - 1) / 2 + (if 2 ≤ k then 1 else 0)`. -/
private theorem polar_term_identity (k : Nat) :
    2 * (k - 1) + (if 4 ≤ k then (k - 2) * (k - 3) / 2 else 0) =
      k * (k - 1) / 2 + (if 2 ≤ k then 1 else 0) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 =>
    have h4 : 4 ≤ n + 4 := by omega
    have h2 : 2 ≤ n + 4 := by omega
    simp only [h4, h2, ite_true]
    have h1 : n + 4 - 1 = n + 3 := by omega
    have h2' : n + 4 - 2 = n + 2 := by omega
    have h3' : n + 4 - 3 = n + 1 := by omega
    rw [h1, h2', h3']
    rcases two_dvd_mul_succ (n + 1) with ⟨a, ha⟩
    rcases two_dvd_mul_succ (n + 3) with ⟨b, hb⟩
    have hda : (n + 2) * (n + 1) / 2 = a := by
      rw [ha, Nat.mul_div_cancel_left a (by omega)]
    have hdb : (n + 4) * (n + 3) / 2 = b := by
      rw [hb, Nat.mul_div_cancel_left b (by omega)]
    have e1 : (n + 4) * (n + 3) = n * n + 7 * n + 12 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e2 : (n + 2) * (n + 1) = n * n + 3 * n + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hda, hdb]; omega

/-- **Universal Exact Polar Multiplicity Identity (`ALL`, `ALL-AFFINE`):**
    For EVERY finite support `S` and multiplicity function `mult : Nat → Nat`,
    `2 * sumLost S mult + sumDepth4 S mult = sumPairs S mult + sumRep S mult`. -/
theorem polar_mult_exact_identity (S : List Nat) (mult : Nat → Nat) :
    2 * sumLost S mult + sumDepth4 S mult = sumPairs S mult + sumRep S mult := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    simp only [sumLost, sumDepth4, sumPairs, sumRep, List.map_cons, List.sum_cons] at ih ⊢
    have ht := polar_term_identity (mult a)
    omega

/-- **Exact Depth-`≤ 3` Polar Closed Form:**
    Whenever no sum has multiplicity `≥ 4`, `2 * sumLost = sumPairs + sumRep` holds with ZERO error. -/
theorem polar_mult_exact_of_maxdepth_le_3 (S : List Nat) (mult : Nat → Nat)
    (hmax : ∀ s ∈ S, mult s ≤ 3) :
    2 * sumLost S mult = sumPairs S mult + sumRep S mult := by
  have hz : sumDepth4 S mult = 0 := by
    induction S with
    | nil => rfl
    | cons a t ih =>
      simp only [sumDepth4, List.map_cons, List.sum_cons]
      have ha : mult a ≤ 3 := hmax a (List.Mem.head t)
      have hna : ¬ (4 ≤ mult a) := by omega
      have iht : sumDepth4 t mult = 0 := ih (fun s hs => hmax s (List.Mem.tail a hs))
      unfold sumDepth4 at iht
      simp only [hna, ite_false, iht]
  have hid := polar_mult_exact_identity S mult
  omega

/-- Pointwise sum of squares identity for Cauchy-Schwarz:
    `(k - 1)² + (k - 1) = 2 * (k * (k - 1) / 2)`. -/
private theorem sq_add_self_eq_two_choose2 (k : Nat) :
    (k - 1) * (k - 1) + (k - 1) = 2 * (k * (k - 1) / 2) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    have h1 : n + 2 - 1 = n + 1 := by omega
    rw [h1]
    rcases two_dvd_mul_succ (n + 1) with ⟨a, ha⟩
    rw [ha, Nat.mul_div_cancel_left a (by omega), ← ha]
    have e1 : (n + 2) * (n + 1) = (n + 1 + 1) * (n + 1) := rfl
    rw [e1, Nat.add_mul (n + 1) 1 (n + 1), Nat.one_mul]

/-- Auxiliary `2 x y ≤ x² + y²` in `Nat`. -/
private theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  by_cases hle : x ≤ y
  · have e : y = x + (y - x) := (Nat.add_sub_of_le hle).symm
    have e1 : (x + (y - x)) * (x + (y - x)) =
        x * x + 2 * (x * (y - x)) + (y - x) * (y - x) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (y - x) x]; omega
    have e2 : 2 * (x * (x + (y - x))) = 2 * (x * x) + 2 * (x * (y - x)) := by
      rw [Nat.mul_add]; omega
    have h1 : y * y = x * x + 2 * (x * (y - x)) + (y - x) * (y - x) := by
      calc y * y = (x + (y - x)) * (x + (y - x)) := by rw [← e]
        _ = _ := e1
    have h2 : 2 * (x * y) = 2 * (x * x) + 2 * (x * (y - x)) := by
      calc 2 * (x * y) = 2 * (x * (x + (y - x))) := by rw [← e]
        _ = _ := e2
    omega
  · have hlt : y ≤ x := by omega
    have e : x = y + (x - y) := (Nat.add_sub_of_le hlt).symm
    have e1 : (y + (x - y)) * (y + (x - y)) =
        y * y + 2 * (y * (x - y)) + (x - y) * (x - y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x - y) y]; omega
    have e2 : 2 * ((y + (x - y)) * y) = 2 * (y * y) + 2 * (y * (x - y)) := by
      rw [Nat.add_mul, Nat.mul_comm (x - y) y]; omega
    have h1 : x * x = y * y + 2 * (y * (x - y)) + (x - y) * (x - y) := by
      calc x * x = (y + (x - y)) * (y + (x - y)) := by rw [← e]
        _ = _ := e1
    have h2 : 2 * (x * y) = 2 * (y * y) + 2 * (y * (x - y)) := by
      calc 2 * (x * y) = 2 * ((y + (x - y)) * y) := by rw [← e]
        _ = _ := e2
    omega

/-- Auxiliary Cauchy-Schwarz on `0-1` indicator `a(s) ∈ {0, 1}` and `b(s) : Nat` with `a(s) = 0 → b(s) = 0`:
    `(∑ b)² ≤ (∑ a) * (∑ b²)`. -/
private theorem list_cs_ind (S : List Nat) (a b : Nat → Nat)
    (ha0 : ∀ s, a s = 0 → b s = 0) (ha1 : ∀ s, a s = 0 ∨ a s = 1) :
    (S.map b).sum * (S.map b).sum ≤ (S.map a).sum * (S.map (fun s => b s * b s)).sum := by
  induction S with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    let B := (t.map b).sum
    let A := (t.map a).sum
    let Q := (t.map (fun s => b s * b s)).sum
    have hcross : ∀ (L : List Nat),
        2 * (b x * (L.map b).sum) ≤ (L.map a).sum * (b x * b x) + (L.map (fun s => b s * b s)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons y r ihr =>
        simp only [List.map_cons, List.sum_cons]
        have hstep : 2 * (b x * b y) ≤ a y * (b x * b x) + b y * b y := by
          rcases ha1 y with hy0 | hy1
          · have hby : b y = 0 := ha0 y hy0
            rw [hy0, hby]; simp
          · rw [hy1, Nat.one_mul]
            exact two_mul_le_sq_add_sq (b x) (b y)
        have hmul : 2 * (b x * (b y + (r.map b).sum)) = 2 * (b x * b y) + 2 * (b x * (r.map b).sum) := by
          rw [Nat.mul_add, Nat.mul_add]
        have hmul2 : (a y + (r.map a).sum) * (b x * b x) =
            a y * (b x * b x) + (r.map a).sum * (b x * b x) := Nat.add_mul _ _ _
        omega
    rcases ha1 x with hx0 | hx1
    · have hbx : b x = 0 := ha0 x hx0
      rw [hx0, hbx]; simp [ih]
    · rw [hx1]
      have hct := hcross t
      have hlhs : (b x + B) * (b x + B) = b x * b x + 2 * (b x * B) + B * B := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm B (b x)]; omega
      have hrhs : (1 + A) * (b x * b x + Q) = b x * b x + Q + A * (b x * b x) + A * Q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
      change (b x + B) * (b x + B) ≤ (1 + A) * (b x * b x + Q)
      have ih' : B * B ≤ A * Q := ih
      have hct' : 2 * (b x * B) ≤ A * (b x * b x) + Q := hct
      omega

/-- **Universal Concave Polar Bound (`ALL`, `ALL-AFFINE`, Pure `Nat` Form):**
    For EVERY finite support `S` and multiplicity function `mult : Nat → Nat`,
    `L² + H · L ≤ 2 · H · G`, equivalently `L ≤ (H/2)(√(1 + 8G/H) - 1)` over `ℝ`. -/
theorem polar_mult_cauchy_schwarz_bound (S : List Nat) (mult : Nat → Nat) :
    sumLost S mult * sumLost S mult + sumRep S mult * sumLost S mult ≤
      2 * sumRep S mult * sumPairs S mult := by
  let a : Nat → Nat := fun s => if 2 ≤ mult s then 1 else 0
  let b : Nat → Nat := fun s => mult s - 1
  have ha0 : ∀ s, a s = 0 → b s = 0 := by
    intro s hs; dsimp [a, b] at hs ⊢
    by_cases h2 : 2 ≤ mult s
    · simp [h2] at hs
    · omega
  have ha1 : ∀ s, a s = 0 ∨ a s = 1 := by
    intro s; dsimp [a]; by_cases h2 : 2 ≤ mult s <;> simp [h2]
  have hsq : (S.map (fun s => b s * b s)).sum + sumLost S mult = 2 * sumPairs S mult := by
    induction S with
    | nil => rfl
    | cons x t iht =>
      simp only [sumLost, sumPairs, List.map_cons, List.sum_cons] at iht ⊢
      have hx := sq_add_self_eq_two_choose2 (mult x)
      dsimp [b] at iht ⊢
      rw [Nat.mul_add]
      omega
  have hcs := list_cs_ind S a b ha0 ha1
  have hmul : sumRep S mult * ((S.map (fun s => b s * b s)).sum + sumLost S mult) =
      sumRep S mult * (2 * sumPairs S mult) := congrArg (sumRep S mult * ·) hsq
  rw [Nat.mul_add] at hmul
  have hcomm : sumRep S mult * (2 * sumPairs S mult) = 2 * sumRep S mult * sumPairs S mult := by
    rw [← Nat.mul_assoc, Nat.mul_comm (sumRep S mult) 2]
  have hcs' : sumLost S mult * sumLost S mult ≤
      sumRep S mult * (S.map (fun s => b s * b s)).sum := hcs
  omega

/-- Equality in `polar_mult_cauchy_schwarz_bound` whenever every repeated sum has the same
    multiplicity `k ≥ 2` (e.g. uniform multiplicity `k = 2` or `k = 3`, or a single deep sum). -/
theorem polar_mult_cauchy_schwarz_eq_of_const_mult (S : List Nat) (mult : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k) (hconst : ∀ s ∈ S, 2 ≤ mult s → mult s = k) :
    sumLost S mult * sumLost S mult + sumRep S mult * sumLost S mult =
      2 * sumRep S mult * sumPairs S mult := by
  have hkk : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc (k - 1) * (k - 1) + (k - 1) = ((k - 1) + 1) * (k - 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = k * (k - 1) := by rw [← hk1]
  have hL_aux : ∀ (L : List Nat), (∀ s ∈ L, 2 ≤ mult s → mult s = k) →
      sumLost L mult = (k - 1) * sumRep L mult := by
    intro L
    induction L with
    | nil => intro _; simp [sumLost, sumRep]
    | cons x t ih =>
      intro hc
      simp only [sumLost, sumRep, List.map_cons, List.sum_cons]
      have iht := ih (fun s hs => hc s (List.Mem.tail x hs))
      unfold sumLost sumRep at iht
      by_cases h2 : 2 ≤ mult x
      · have hxk := hc x (List.Mem.head t) h2
        simp only [h2, ite_true]
        rw [hxk, iht, Nat.mul_add, Nat.mul_one]
      · have hx0 : mult x - 1 = 0 := by omega
        simp only [h2, ite_false, hx0, iht, Nat.zero_add]
  have hG_aux : ∀ (L : List Nat), (∀ s ∈ L, 2 ≤ mult s → mult s = k) →
      2 * sumPairs L mult = k * (k - 1) * sumRep L mult := by
    intro L
    induction L with
    | nil => intro _; simp [sumPairs, sumRep]
    | cons x t ih =>
      intro hc
      simp only [sumPairs, sumRep, List.map_cons, List.sum_cons]
      have iht := ih (fun s hs => hc s (List.Mem.tail x hs))
      unfold sumPairs sumRep at iht
      by_cases h2 : 2 ≤ mult x
      · have hxk := hc x (List.Mem.head t) h2
        simp only [h2, ite_true]
        rw [hxk, Nat.mul_add, iht, Nat.mul_add, Nat.mul_one]
        have hev := sq_add_self_eq_two_choose2 k
        omega
      · have hx0 : mult x * (mult x - 1) / 2 = 0 := by
          have : mult x - 1 = 0 := by omega
          rw [this]; simp
        simp only [h2, ite_false, hx0, Nat.zero_add]
        exact iht
  have hL := hL_aux S hconst
  have hG := hG_aux S hconst
  rw [hL]
  have h1 : (k - 1) * sumRep S mult * ((k - 1) * sumRep S mult) +
      sumRep S mult * ((k - 1) * sumRep S mult) =
      ((k - 1) * (k - 1) + (k - 1)) * (sumRep S mult * sumRep S mult) := by
    rw [Nat.add_mul]
    have e1 : (k - 1) * sumRep S mult * ((k - 1) * sumRep S mult) =
        (k - 1) * (k - 1) * (sumRep S mult * sumRep S mult) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (sumRep S mult), Nat.mul_comm (sumRep S mult) (k - 1),
          Nat.mul_assoc, ← Nat.mul_assoc]
    have e2 : sumRep S mult * ((k - 1) * sumRep S mult) =
        (k - 1) * (sumRep S mult * sumRep S mult) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (sumRep S mult) (k - 1), Nat.mul_assoc]
    rw [e1, e2]
  have h2 : 2 * sumRep S mult * sumPairs S mult =
      sumRep S mult * (2 * sumPairs S mult) := by
    rw [Nat.mul_comm 2 (sumRep S mult), Nat.mul_assoc]
  rw [h1, h2, hG, hkk]
  calc k * (k - 1) * (sumRep S mult * sumRep S mult)
      = (k * (k - 1) * sumRep S mult) * sumRep S mult := (Nat.mul_assoc _ _ _).symm
    _ = sumRep S mult * (k * (k - 1) * sumRep S mult) := Nat.mul_comm _ _

/-- Exact multiplicity of `s` in a list `xs : List Nat`. -/
def countIn (xs : List Nat) (s : Nat) : Nat :=
  (xs.filter (· == s)).length

private theorem countIn_cons (a s : Nat) (t : List Nat) :
    countIn (a :: t) s = (if a = s then 1 else 0) + countIn t s := by
  unfold countIn
  simp only [List.filter_cons]
  by_cases h : a = s
  · subst h; simp; omega
  · have hb : (a == s) = false := beq_false_of_ne h
    simp [h, hb]

private theorem countIn_pos_of_mem {xs : List Nat} {s : Nat} (hs : s ∈ xs) :
    1 ≤ countIn xs s := by
  induction xs with
  | nil => cases hs
  | cons a t ih =>
    rw [countIn_cons]
    cases hs with
    | head => simp
    | tail _ hm => have := ih hm; omega

private theorem sum_countIn_over_nodup (S xs : List Nat) (hnd : S.Nodup)
    (hcov : ∀ x ∈ xs, x ∈ S) :
    (S.map (countIn xs)).sum = xs.length := by
  induction xs with
  | nil =>
    induction S with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_nil]
      have hz : countIn [] a = 0 := rfl
      have iht := ih (List.nodup_cons.mp hnd).2 (fun _ hx => False.elim (List.not_mem_nil hx))
      simp [hz, iht]
  | cons a t ih =>
    have haS : a ∈ S := hcov a (List.Mem.head t)
    have htS : ∀ x ∈ t, x ∈ S := fun x hx => hcov x (List.Mem.tail a hx)
    have hstep : ∀ (L : List Nat), L.Nodup →
        (L.map (countIn (a :: t))).sum = (if a ∈ L then 1 else 0) + (L.map (countIn t)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons y r ihr =>
        obtain ⟨hyr, hrnd⟩ := List.nodup_cons.mp hL
        simp only [List.map_cons, List.sum_cons, countIn_cons, ihr hrnd]
        by_cases hya : a = y
        · subst hya
          have hmem : a ∈ a :: r := List.Mem.head r
          simp only [hmem, hyr, ite_true, ite_false]; omega
        · have hmem : (a ∈ y :: r) ↔ (a ∈ r) := by
            constructor
            · intro hm; cases hm with | head => exact absurd rfl hya | tail _ h => exact h
            · intro hm; exact List.Mem.tail y hm
          by_cases har : a ∈ r
          · have : a ∈ y :: r := hmem.mpr har
            simp only [hya, har, this, ite_true, ite_false]; omega
          · have : a ∉ y :: r := fun h => har (hmem.mp h)
            simp only [hya, har, this, ite_false]; omega
    rw [hstep S hnd, ih htS, List.length_cons]
    simp only [haS, ite_true]; omega

/-- For any `Nodup` support `S` covering every element of `xs` and contained in `xs`,
    `sumLost S (countIn xs) = xs.length - S.length`. -/
theorem list_sumLost_eq (S xs : List Nat) (hnd : S.Nodup)
    (hcov : ∀ x ∈ xs, x ∈ S) (hsub : ∀ s ∈ S, s ∈ xs) :
    sumLost S (countIn xs) = xs.length - S.length := by
  have hsum := sum_countIn_over_nodup S xs hnd hcov
  have hsub_len : ∀ (L : List Nat), (∀ s ∈ L, s ∈ xs) →
      (L.map (fun s => countIn xs s - 1)).sum + L.length = (L.map (countIn xs)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpos : 1 ≤ countIn xs a := countIn_pos_of_mem (hL a (List.Mem.head t))
      have iht := ih (fun s hs => hL s (List.Mem.tail a hs))
      omega
  have hl := hsub_len S hsub
  unfold sumLost
  omega

/-- Direct list-level exact polar identity for any finite list of run sums `xs` and its
    deduplicated support `S` (`S.length = distinct`, `xs.length - S.length = lostSums`). -/
theorem list_polar_exact_identity (S xs : List Nat) (hnd : S.Nodup)
    (hcov : ∀ x ∈ xs, x ∈ S) (hsub : ∀ s ∈ S, s ∈ xs) :
    2 * (xs.length - S.length) + sumDepth4 S (countIn xs) =
      sumPairs S (countIn xs) + sumRep S (countIn xs) := by
  rw [← list_sumLost_eq S xs hnd hcov hsub]
  exact polar_mult_exact_identity S (countIn xs)

/-- Direct list-level universal concave polar bound `L² + H·L ≤ 2·H·G` for any list of run sums `xs`. -/
theorem list_polar_cauchy_schwarz_bound (S xs : List Nat) (hnd : S.Nodup)
    (hcov : ∀ x ∈ xs, x ∈ S) (hsub : ∀ s ∈ S, s ∈ xs) :
    (xs.length - S.length) * (xs.length - S.length) + sumRep S (countIn xs) * (xs.length - S.length) ≤
      2 * sumRep S (countIn xs) * sumPairs S (countIn xs) := by
  rw [← list_sumLost_eq S xs hnd hcov hsub]
  exact polar_mult_cauchy_schwarz_bound S (countIn xs)

/-! ============================================================================
    Section 2: General Delay-$d$ Antipodal Chain & Universal $A \ge 2d + 2$ Freeze
    ============================================================================ -/

/-- General delay-`d` antipodal chain on `{1, …, 2m}` (`d < m`):
    emits `H(0), …, H(d)`, then alternates `L(t), H(t + d + 1)` for `0 ≤ t < m - d - 1`,
    and finishes with `L(m - d - 1), …, L(m - 1)`, where `H(u) = m + idx u` and
    `L(u) = m + 1 - idx u` (`H(u) + L(u) = 2m + 1`).
    Special cases: `d = 0` gives constant-pair-sum antipodal pairs (divisor-snakes & Welch pairs);
    `d = 1` equals `openChainPerm m idx` verbatim. -/
def delayChainPerm (m d : Nat) (idx : Nat → Nat) (k : Nat) : Nat :=
  if k ≤ d then m + idx k
  else if 2 * m ≤ k + d + 1 then m + 1 - idx (k - m)
  else if (k - d) % 2 = 1 then m + 1 - idx ((k - d - 1) / 2)
  else m + idx ((k - d) / 2 + d)

/-- At `d = 0`, `delayChainPerm m 0 idx` has exact constant adjacent pair sum `2m + 1`. -/
theorem delayChainPerm_zero_constPairSum (m : Nat) (hm : 0 < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t : Nat) (ht : t < m) :
    delayChainPerm m 0 idx (2 * t) + delayChainPerm m 0 idx (2 * t + 1) = 2 * m + 1 := by
  have hbt := hb t ht
  have hv0 : delayChainPerm m 0 idx (2 * t) = m + idx t := by
    unfold delayChainPerm
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have c1 : ¬ (2 * t ≤ 0) := by omega
      have c2 : ¬ (2 * m ≤ 2 * t + 0 + 1) := by omega
      have c3 : ¬ ((2 * t - 0) % 2 = 1) := by omega
      have c4 : (2 * t - 0) / 2 + 0 = t := by omega
      simp only [c1, c2, c3, c4, ite_false]
  have hv1 : delayChainPerm m 0 idx (2 * t + 1) = m + 1 - idx t := by
    unfold delayChainPerm
    by_cases htm : t + 1 = m
    · have c1 : ¬ (2 * t + 1 ≤ 0) := by omega
      have c2 : 2 * m ≤ 2 * t + 1 + 0 + 1 := by omega
      have c3 : 2 * t + 1 - m = t := by omega
      simp only [c1, c2, c3, ite_false, ite_true]
    · have c1 : ¬ (2 * t + 1 ≤ 0) := by omega
      have c2 : ¬ (2 * m ≤ 2 * t + 1 + 0 + 1) := by omega
      have c3 : (2 * t + 1 - 0) % 2 = 1 := by omega
      have c4 : (2 * t + 1 - 0 - 1) / 2 = t := by omega
      simp only [c1, c2, c3, c4, ite_false, ite_true]
  rw [hv0, hv1]; omega

/-- At `d = 1`, `delayChainPerm m 1 idx` agrees pointwise with `openChainPerm m idx` on `[0, 2m)`. -/
theorem delayChainPerm_one_eq_openChain (m : Nat) (hm : 2 ≤ m) (idx : Nat → Nat)
    (k : Nat) (hk : k < 2 * m) :
    delayChainPerm m 1 idx k = openChainPerm m idx k := by
  unfold delayChainPerm openChainPerm
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      have c1 : ¬ (1 = 0) := by omega
      have c2 : ¬ (1 + 1 = 2 * m) := by omega
      have c3 : 1 % 2 = 1 := by omega
      simp [c1, c2, c3]
    · by_cases hkend : k + 1 = 2 * m
      · have c1 : ¬ (k ≤ 1) := by omega
        have c3 : k - m = m - 1 := by omega
        simp [hk0, hkend, c1, c3]
      · by_cases hke2 : k + 2 = 2 * m
        · have c1 : ¬ (k ≤ 1) := by omega
          have c2 : 2 * m ≤ k + 1 + 1 := by omega
          have c3 : ¬ (k % 2 = 1) := by omega
          have c4 : k - m = k / 2 - 1 := by omega
          simp [hk0, hkend, c1, c2, c3, c4]
        · have c1 : ¬ (k ≤ 1) := by omega
          have c2 : ¬ (2 * m ≤ k + 1 + 1) := by omega
          by_cases hodd : k % 2 = 1
          · have c3 : ¬ ((k - 1) % 2 = 1) := by omega
            have c4 : (k - 1) / 2 + 1 = (k + 1) / 2 := by omega
            simp [hk0, hkend, c1, c2, hodd, c3, c4]
          · have c3 : (k - 1) % 2 = 1 := by omega
            have c4 : (k - 1 - 1) / 2 = k / 2 - 1 := by omega
            simp [hk0, hkend, c1, c2, hodd, c3, c4]

/-- **Universal Permutation Validity:** `delayChainPerm m d idx` is a valid permutation of
    `{1, …, 2m}` for EVERY `d < m` and EVERY `IsPerm m idx`. -/
theorem delayChain_isPerm (m d : Nat) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) :
    IsPerm (2 * m) (delayChainPerm m d idx) := by
  have hval : ∀ k < 2 * m,
      (∃ u, u < m ∧ delayChainPerm m d idx k = m + idx u ∧
        (k ≤ d ∧ u = k ∨ (d < k ∧ k + d + 1 < 2 * m ∧ (k - d) % 2 = 0 ∧ u = (k - d) / 2 + d))) ∨
      (∃ u, u < m ∧ delayChainPerm m d idx k = m + 1 - idx u ∧
        (2 * m ≤ k + d + 1 ∧ u = k - m ∨ (d < k ∧ k + d + 1 < 2 * m ∧ (k - d) % 2 = 1 ∧ u = (k - d - 1) / 2))) := by
    intro k hk
    unfold delayChainPerm
    by_cases c1 : k ≤ d
    · left; exact ⟨k, by omega, by simp [c1], Or.inl ⟨c1, rfl⟩⟩
    · by_cases c2 : 2 * m ≤ k + d + 1
      · right; exact ⟨k - m, by omega, by simp [c1, c2], Or.inl ⟨c2, rfl⟩⟩
      · by_cases c3 : (k - d) % 2 = 1
        · right; exact ⟨(k - d - 1) / 2, by omega, by simp [c1, c2, c3], Or.inr ⟨by omega, by omega, c3, rfl⟩⟩
        · left; exact ⟨(k - d) / 2 + d, by omega, by simp [c1, c2, c3], Or.inr ⟨by omega, by omega, by omega, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases hval k hk with ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
    · have hbu := hp.1 u hu; omega
    · have hbu := hp.1 u hu; omega
  · intro i j hi hj heq
    rcases hval i hi with ⟨ui, hui, hei, hci⟩ | ⟨ui, hui, hei, hci⟩ <;>
    rcases hval j hj with ⟨uj, huj, hej, hcj⟩ | ⟨uj, huj, hej, hcj⟩
    · have hb1 := hp.1 ui hui; have hb2 := hp.1 uj huj
      have hidx : idx ui = idx uj := by omega
      have hu : ui = uj := hp.2.1 ui uj hui huj hidx
      rcases hci with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> rcases hcj with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · have hb1 := hp.1 ui hui; have hb2 := hp.1 uj huj; omega
    · have hb1 := hp.1 ui hui; have hb2 := hp.1 uj huj; omega
    · have hb1 := hp.1 ui hui; have hb2 := hp.1 uj huj
      have hidx : idx ui = idx uj := by omega
      have hu : ui = uj := hp.2.1 ui uj hui huj hidx
      rcases hci with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> rcases hcj with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · intro y hy1 hy2
    by_cases hyle : y ≤ m
    · obtain ⟨u, hu, hidx⟩ := hp.2.2 (m + 1 - y) (by omega) (by omega)
      by_cases htail : m ≤ u + d + 1
      · refine ⟨m + u, by omega, ?_⟩
        unfold delayChainPerm
        have c1 : ¬ (m + u ≤ d) := by omega
        have c2 : 2 * m ≤ m + u + d + 1 := by omega
        have c3 : m + u - m = u := by omega
        simp only [c1, c2, c3, ite_false, ite_true, hidx]; omega
      · refine ⟨d + 1 + 2 * u, by omega, ?_⟩
        unfold delayChainPerm
        have c1 : ¬ (d + 1 + 2 * u ≤ d) := by omega
        have c2 : ¬ (2 * m ≤ d + 1 + 2 * u + d + 1) := by omega
        have c3 : (d + 1 + 2 * u - d) % 2 = 1 := by omega
        have c4 : (d + 1 + 2 * u - d - 1) / 2 = u := by omega
        simp only [c1, c2, c3, c4, ite_false, ite_true, hidx]; omega
    · obtain ⟨u, hu, hidx⟩ := hp.2.2 (y - m) (by omega) (by omega)
      by_cases hhead : u ≤ d
      · refine ⟨u, by omega, ?_⟩
        unfold delayChainPerm
        simp only [hhead, ite_true, hidx]; omega
      · refine ⟨2 * u - d, by omega, ?_⟩
        unfold delayChainPerm
        have c1 : ¬ (2 * u - d ≤ d) := by omega
        have c2 : ¬ (2 * m ≤ 2 * u - d + d + 1) := by omega
        have c3 : ¬ ((2 * u - d - d) % 2 = 1) := by omega
        have c4 : (2 * u - d - d) / 2 + d = u := by omega
        simp only [c1, c2, c3, c4, ite_false, hidx]; omega

/-- Exact prefix sum on the head region `0 ≤ k ≤ d + 1`:
    `P(k) = k * m + rangeSum idx 0 k`. -/
theorem delayChain_prefix_head (m d : Nat) (hd : d < m) (idx : Nat → Nat) :
    ∀ k, k ≤ d + 1 →
      rangeSum (delayChainPerm m d idx) 0 k = k * m + rangeSum idx 0 k
  | 0, _ => by simp [rangeSum]
  | k + 1, hk => by
    have ih := delayChain_prefix_head m d hd idx k (by omega)
    have hstep : rangeSum (delayChainPerm m d idx) 0 (k + 1) =
        rangeSum (delayChainPerm m d idx) 0 k + delayChainPerm m d idx k := by simp [rangeSum]
    have hidx : rangeSum idx 0 (k + 1) = rangeSum idx 0 k + idx k := by simp [rangeSum]
    have hv : delayChainPerm m d idx k = m + idx k := by
      unfold delayChainPerm
      have c1 : k ≤ d := by omega
      simp [c1]
    rw [hstep, ih, hv, hidx, Nat.succ_mul]; omega

/-- Helper: splitting `rangeSum f a (L1 + L2) = rangeSum f a L1 + rangeSum f (a + L1) L2`. -/
private theorem rangeSum_add_len (f : Nat → Nat) (a L1 : Nat) :
    ∀ L2, rangeSum f a (L1 + L2) = rangeSum f a L1 + rangeSum f (a + L1) L2
  | 0 => by simp [rangeSum]
  | L2 + 1 => by
    have ih := rangeSum_add_len f a L1 L2
    have h1 : rangeSum f a (L1 + (L2 + 1)) = rangeSum f a (L1 + L2) + f (a + (L1 + L2)) := by
      have e : L1 + (L2 + 1) = L1 + L2 + 1 := by omega
      rw [e]; simp [rangeSum]
    have h2 : rangeSum f (a + L1) (L2 + 1) = rangeSum f (a + L1) L2 + f (a + L1 + L2) := by
      simp [rangeSum]
    have e3 : a + (L1 + L2) = a + L1 + L2 := by omega
    rw [h1, ih, h2, e3]; omega

/-- Helper: shifting a `rangeSum` window by 1 step. -/
private theorem rangeSum_shift_step (f : Nat → Nat) (t w : Nat) :
    rangeSum f t w + f (t + w) = f t + rangeSum f (t + 1) w := by
  induction w with
  | zero => simp [rangeSum]
  | succ w ih =>
    have h1 : rangeSum f t (w + 1) = rangeSum f t w + f (t + w) := by simp [rangeSum]
    have h2 : rangeSum f (t + 1) (w + 1) = rangeSum f (t + 1) w + f (t + 1 + w) := by simp [rangeSum]
    have h3 : t + (w + 1) = t + 1 + w := by omega
    rw [h1, h2, h3]; omega

/-- Exact interior high-endpoint prefix sum (`k = d + 1 + 2 * t`, `t + d + 1 ≤ m`):
    `P(d + 1 + 2t) = t * (2m + 1) + (d + 1) * m + rangeSum idx t (d + 1)`. -/
theorem delayChain_prefix_interior_hi (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ t, t + d + 1 ≤ m →
      rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * t) =
        t * (2 * m + 1) + (d + 1) * m + rangeSum idx t (d + 1)
  | 0, _ => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    exact delayChain_prefix_head m d hd idx (d + 1) (Nat.le_refl _)
  | t + 1, ht => by
    have ih := delayChain_prefix_interior_hi m d hd idx hb t (by omega)
    have hstep1 : rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * t + 1) =
        rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * t) +
          delayChainPerm m d idx (d + 1 + 2 * t) := by simp [rangeSum]
    have hstep2 : rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * (t + 1)) =
        rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * t + 1) +
          delayChainPerm m d idx (d + 1 + 2 * t + 1) := by
      have e : d + 1 + 2 * (t + 1) = d + 1 + 2 * t + 1 + 1 := by omega
      rw [e]; simp [rangeSum]
    have hv1 : delayChainPerm m d idx (d + 1 + 2 * t) = m + 1 - idx t := by
      unfold delayChainPerm
      have c1 : ¬ (d + 1 + 2 * t ≤ d) := by omega
      have c2 : ¬ (2 * m ≤ d + 1 + 2 * t + d + 1) := by omega
      have c3 : (d + 1 + 2 * t - d) % 2 = 1 := by omega
      have c4 : (d + 1 + 2 * t - d - 1) / 2 = t := by omega
      simp only [c1, c2, c3, c4, ite_false, ite_true]
    have hv2 : delayChainPerm m d idx (d + 1 + 2 * t + 1) = m + idx (t + d + 1) := by
      unfold delayChainPerm
      have c1 : ¬ (d + 1 + 2 * t + 1 ≤ d) := by omega
      have c2 : ¬ (2 * m ≤ d + 1 + 2 * t + 1 + d + 1) := by omega
      have c3 : ¬ ((d + 1 + 2 * t + 1 - d) % 2 = 1) := by omega
      have c4 : (d + 1 + 2 * t + 1 - d) / 2 + d = t + d + 1 := by omega
      simp only [c1, c2, c3, c4, ite_false]
    have hbt := hb t (by omega)
    have hsh := rangeSum_shift_step idx t (d + 1)
    have hmul : (t + 1) * (2 * m + 1) = t * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul t (2 * m + 1)
    have heq : t + (d + 1) = t + d + 1 := by omega
    rw [heq] at hsh
    rw [hstep2, hstep1, ih, hv1, hv2, hmul]
    omega

/-- Exact interior low-endpoint prefix sum (`k = d + 2 + 2 * t`, `t + d + 1 < m`):
    `P(d + 2 + 2t) = (t + 1) * (2m + 1) + d * m + rangeSum idx (t + 1) d`. -/
theorem delayChain_prefix_interior_lo (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t : Nat) (ht : t + d + 1 < m) :
    rangeSum (delayChainPerm m d idx) 0 (d + 2 + 2 * t) =
      (t + 1) * (2 * m + 1) + d * m + rangeSum idx (t + 1) d := by
  have hhi := delayChain_prefix_interior_hi m d hd idx hb t (by omega)
  have hstep : rangeSum (delayChainPerm m d idx) 0 (d + 2 + 2 * t) =
      rangeSum (delayChainPerm m d idx) 0 (d + 1 + 2 * t) +
        delayChainPerm m d idx (d + 1 + 2 * t) := by
    have e : d + 2 + 2 * t = d + 1 + 2 * t + 1 := by omega
    rw [e]; simp [rangeSum]
  have hv : delayChainPerm m d idx (d + 1 + 2 * t) = m + 1 - idx t := by
    unfold delayChainPerm
    have c1 : ¬ (d + 1 + 2 * t ≤ d) := by omega
    have c2 : ¬ (2 * m ≤ d + 1 + 2 * t + d + 1) := by omega
    have c3 : (d + 1 + 2 * t - d) % 2 = 1 := by omega
    have c4 : (d + 1 + 2 * t - d - 1) / 2 = t := by omega
    simp only [c1, c2, c3, c4, ite_false, ite_true]
  have hsplit : rangeSum idx t (d + 1) = idx t + rangeSum idx (t + 1) d := by
    have h0 := rangeSum_shift_step idx t d
    have h1 : rangeSum idx t (d + 1) = rangeSum idx t d + idx (t + d) := by simp [rangeSum]
    omega
  have hbt := hb t (by omega)
  have hmul1 : (t + 1) * (2 * m + 1) = t * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul t (2 * m + 1)
  have hmul2 : (d + 1) * m = d * m + m := Nat.succ_mul d m
  rw [hstep, hhi, hv, hsplit, hmul1, hmul2]; omega

/-- Exact prefix sum on the tail region (`k = 2m - d - 1 + s`, `0 ≤ s ≤ d + 1`). -/
theorem delayChain_prefix_tail (m d : Nat) (hd : d < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ s, s ≤ d + 1 →
      rangeSum (delayChainPerm m d idx) 0 (2 * m - d - 1 + s) =
        (m - d - 1 + s) * (2 * m + 1) + (d + 1 - s) * m +
          rangeSum idx (m - d - 1 + s) (d + 1 - s)
  | 0, _ => by
    have hhi := delayChain_prefix_interior_hi m d hd idx hb (m - d - 1) (by omega)
    have he1 : d + 1 + 2 * (m - d - 1) = 2 * m - d - 1 + 0 := by omega
    have he2 : m - d - 1 + 0 = m - d - 1 := by omega
    have he3 : d + 1 - 0 = d + 1 := by omega
    rw [← he1, he2, he3]; exact hhi
  | s + 1, hs => by
    have ih := delayChain_prefix_tail m d hd idx hb s (by omega)
    have hstep : rangeSum (delayChainPerm m d idx) 0 (2 * m - d - 1 + (s + 1)) =
        rangeSum (delayChainPerm m d idx) 0 (2 * m - d - 1 + s) +
          delayChainPerm m d idx (2 * m - d - 1 + s) := by
      have e : 2 * m - d - 1 + (s + 1) = 2 * m - d - 1 + s + 1 := by omega
      rw [e]; simp [rangeSum]
    have hv : delayChainPerm m d idx (2 * m - d - 1 + s) = m + 1 - idx (m - d - 1 + s) := by
      unfold delayChainPerm
      have c1 : ¬ (2 * m - d - 1 + s ≤ d) := by omega
      have c2 : 2 * m ≤ 2 * m - d - 1 + s + d + 1 := by omega
      have c3 : 2 * m - d - 1 + s - m = m - d - 1 + s := by omega
      simp only [c1, c2, c3, ite_false, ite_true]
    have hsplit : rangeSum idx (m - d - 1 + s) (d + 1 - s) =
        idx (m - d - 1 + s) + rangeSum idx (m - d - 1 + (s + 1)) (d + 1 - (s + 1)) := by
      have hw : d + 1 - s = (d + 1 - (s + 1)) + 1 := by omega
      have h0 := rangeSum_shift_step idx (m - d - 1 + s) (d + 1 - (s + 1))
      have h1 : rangeSum idx (m - d - 1 + s) ((d + 1 - (s + 1)) + 1) =
          rangeSum idx (m - d - 1 + s) (d + 1 - (s + 1)) +
            idx (m - d - 1 + s + (d + 1 - (s + 1))) := by simp [rangeSum]
      have h2 : m - d - 1 + s + 1 = m - d - 1 + (s + 1) := by omega
      rw [hw, h1, h0, h2]
    have hbs := hb (m - d - 1 + s) (by omega)
    have hmul1 : (m - d - 1 + (s + 1)) * (2 * m + 1) =
        (m - d - 1 + s) * (2 * m + 1) + (2 * m + 1) := by
      have e : m - d - 1 + (s + 1) = (m - d - 1 + s) + 1 := by omega
      rw [e, Nat.succ_mul]
    have hmul2 : (d + 1 - s) * m = (d + 1 - (s + 1)) * m + m := by
      have e : d + 1 - s = (d + 1 - (s + 1)) + 1 := by omega
      rw [e, Nat.succ_mul]
    rw [hstep, ih, hv, hsplit, hmul1, hmul2]; omega

/-- Helper: `w ≤ rangeSum idx a w ≤ w * m` whenever `1 ≤ idx u ≤ m` on `[a, a + w)`. -/
private theorem rangeSum_bounds (idx : Nat → Nat) (m a : Nat) :
    ∀ w, (∀ u, a ≤ u → u < a + w → 1 ≤ idx u ∧ idx u ≤ m) →
      w ≤ rangeSum idx a w ∧ rangeSum idx a w ≤ w * m
  | 0, _ => by simp [rangeSum]
  | w + 1, hbw => by
    have ih := rangeSum_bounds idx m a w (fun u h1 h2 => hbw u h1 (by omega))
    have hstep : rangeSum idx a (w + 1) = rangeSum idx a w + idx (a + w) := by simp [rangeSum]
    have hlast := hbw (a + w) (by omega) (by omega)
    rw [hstep, Nat.succ_mul]; omega

/-- Pure-`Nat` prefix-spread step helper: if `P = q * (2m + 1) + w * m + R` with `k = 2*q + w`,
    `w ≤ R ≤ w * m`, and `w ≤ d + 1`, then `0 ≤ 2*P - k*(2m + 1) ≤ (d + 1)*(2m - 1)`. -/
private theorem spread_of_decomp (m d q w R P k : Nat) (hm : 0 < m)
    (hk : k = 2 * q + w) (hP : P = q * (2 * m + 1) + w * m + R)
    (hw : w ≤ d + 1) (hR1 : w ≤ R) (hR2 : R ≤ w * m) :
    (0 : Int) ≤ 2 * (P : Int) - (k : Int) * ((2 * m + 1 : Nat) : Int) ∧
    2 * (P : Int) - (k : Int) * ((2 * m + 1 : Nat) : Int) ≤
      ((d + 1 : Nat) : Int) * (2 * (m : Int) - 1) := by
  have hkC : k * (2 * m + 1) = 2 * (q * (2 * m + 1)) + 2 * (w * m) + w := by
    rw [hk, Nat.add_mul, Nat.mul_assoc]
    have ew : w * (2 * m + 1) = 2 * (w * m) + w := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc]
    omega
  have h2P : 2 * P = 2 * (q * (2 * m + 1)) + 2 * (w * m) + 2 * R := by omega
  have hloN : k * (2 * m + 1) ≤ 2 * P := by omega
  have hhiN : 2 * P - k * (2 * m + 1) ≤ (d + 1) * (2 * m - 1) := by
    have hdiff : 2 * P - k * (2 * m + 1) = 2 * R - w := by omega
    have h1 : 2 * R - w ≤ w * (2 * m - 1) := by
      have e : w * (2 * m - 1) + w = 2 * (w * m) := by
        have e1 : w * (2 * m - 1) + w * 1 = w * ((2 * m - 1) + 1) := (Nat.mul_add w (2 * m - 1) 1).symm
        have e2 : (2 * m - 1) + 1 = 2 * m := by omega
        rw [Nat.mul_one, e2] at e1
        rw [e1, ← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc]
      omega
    have h2 : w * (2 * m - 1) ≤ (d + 1) * (2 * m - 1) := Nat.mul_le_mul_right (2 * m - 1) hw
    omega
  have hD : ((d + 1 : Nat) : Int) * (2 * (m : Int) - 1) = (((d + 1) * (2 * m - 1) : Nat) : Int) := by
    have hm1 : ((2 * m - 1 : Nat) : Int) = 2 * (m : Int) - 1 := by omega
    rw [← hm1]; exact (Int.natCast_mul (d + 1) (2 * m - 1)).symm
  rw [hD]
  have hmulC : (k : Int) * ((2 * m + 1 : Nat) : Int) = ((k * (2 * m + 1) : Nat) : Int) :=
    (Int.natCast_mul k (2 * m + 1)).symm
  rw [hmulC]
  omega

/-- **Universal Prefix Spread for EVERY Delay-`d` Antipodal Chain (ZERO construction assumptions!):**
    For EVERY `0 < m`, `d < m`, and EVERY `IsPerm m idx`,
    `0 ≤ 2·P(k) - k·(2m + 1) ≤ (d + 1)·(2m - 1)` for all `0 ≤ k ≤ 2m`. -/
theorem delayChain_spread_bound (m d : Nat) (hm : 0 < m) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) :
    PrefixSpread (2 * m) (2 * m + 1) 0 (((d + 1 : Nat) : Int) * (2 * (m : Int) - 1))
      (delayChainPerm m d idx) := by
  intro k hk
  have hb_all : ∀ a w, a + w ≤ m → w ≤ rangeSum idx a w ∧ rangeSum idx a w ≤ w * m := by
    intro a w haw
    exact rangeSum_bounds idx m a w (fun u _ h2 => hp.1 u (by omega))
  by_cases hhead : k ≤ d + 1
  · have hP := delayChain_prefix_head m d hd idx k hhead
    have hr := hb_all 0 k (by omega)
    exact spread_of_decomp m d 0 k (rangeSum idx 0 k) (rangeSum (delayChainPerm m d idx) 0 k) k hm
      (by omega) (by rw [hP, Nat.zero_mul, Nat.zero_add]) hhead hr.1 hr.2
  · by_cases htail : 2 * m - d - 1 ≤ k
    · let s := k - (2 * m - d - 1)
      have hkeq : k = 2 * m - d - 1 + s := by omega
      have hs : s ≤ d + 1 := by omega
      have hP := delayChain_prefix_tail m d hd idx hp.1 s hs
      rw [← hkeq] at hP
      have hr := hb_all (m - d - 1 + s) (d + 1 - s) (by omega)
      exact spread_of_decomp m d (m - d - 1 + s) (d + 1 - s)
        (rangeSum idx (m - d - 1 + s) (d + 1 - s)) (rangeSum (delayChainPerm m d idx) 0 k) k hm
        (by omega) hP (by omega) hr.1 hr.2
    · by_cases hpar : (k - (d + 1)) % 2 = 0
      · let t := (k - (d + 1)) / 2
        have hkeq : k = d + 1 + 2 * t := by omega
        have ht : t + d + 1 ≤ m := by omega
        have hP := delayChain_prefix_interior_hi m d hd idx hp.1 t ht
        rw [← hkeq] at hP
        have hr := hb_all t (d + 1) (by omega)
        exact spread_of_decomp m d t (d + 1) (rangeSum idx t (d + 1))
          (rangeSum (delayChainPerm m d idx) 0 k) k hm (by omega) hP (Nat.le_refl _) hr.1 hr.2
      · let t := (k - (d + 2)) / 2
        have hkeq : k = d + 2 + 2 * t := by omega
        have ht : t + d + 1 < m := by omega
        have hP := delayChain_prefix_interior_lo m d hd idx hp.1 t ht
        rw [← hkeq] at hP
        have hr := hb_all (t + 1) d (by omega)
        exact spread_of_decomp m d (t + 1) d (rangeSum idx (t + 1) d)
          (rangeSum (delayChainPerm m d idx) 0 k) k hm (by omega) hP (by omega) hr.1 hr.2

/-- Helper inequality `2 * ((d + 1) * (2m - 1) - 0) < (2d + 2) * (2m + 1)`. -/
private theorem delayChain_spread_gap_lt (m d : Nat) :
    2 * ((((d + 1 : Nat) : Int) * (2 * (m : Int) - 1)) - 0) <
      ((2 * d + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
  have h1 : 2 * ((((d + 1 : Nat) : Int) * (2 * (m : Int) - 1)) - 0) =
      ((2 * d + 2 : Nat) : Int) * (2 * (m : Int) - 1) := by
    rw [Int.sub_zero, ← Int.mul_assoc]
    have e : (2 : Int) * ((d + 1 : Nat) : Int) = ((2 * d + 2 : Nat) : Int) := by omega
    rw [e]
  have h2 : ((2 * d + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) =
      ((2 * d + 2 : Nat) : Int) * (2 * (m : Int) - 1) + 2 * ((2 * d + 2 : Nat) : Int) := by
    have em : ((2 * m + 1 : Nat) : Int) = (2 * (m : Int) - 1) + 2 := by omega
    rw [em, Int.mul_add, Int.mul_comm ((2 * d + 2 : Nat) : Int) 2]
  omega

/-- **Universal Construction-Independent `A ≥ 2d + 2` Delay-`d` Freeze Theorem (`ALL-AFFINE`, `PAIRED`):**
    For EVERY `0 < m`, `d < m`, EVERY permutation `IsPerm m idx`, and EVERY coprime `(A, B)` with
    `2 * d + 2 ≤ A`, `delayChainPerm m d idx` freezes identically to `sameLenCount`. -/
theorem delayChain_affine_eq_sameLen_ge (m d A B : Nat) (hm : 0 < m) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCount A B (2 * m) (delayChainPerm m d idx) =
      sameLenCount (2 * m) (delayChainPerm m d idx) :=
  prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B
    0 (((d + 1 : Nat) : Int) * (2 * (m : Int) - 1)) (delayChainPerm m d idx)
    (delayChain_spread_bound m d hm hd idx hp)
    (delayChain_spread_gap_lt m d) hcop hA (by omega)

/-- **Universal Colour-Resolved `A ≥ 2d + 2` Delay-`d` Freeze Theorem (`ALL-AFFINE`, `PAIRED`):**
    Every residue colour class `(q, r)` freezes identically for all coprime `A ≥ 2d + 2`. -/
theorem delayChain_colour_eq_sameLen_ge (m d A B q r : Nat) (hm : 0 < m) (hd : d < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 2 * d + 2 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (delayChainPerm m d idx) =
      sameLenCountMod A B q r (2 * m) (delayChainPerm m d idx) :=
  prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) (2 * d + 2) A B q r
    0 (((d + 1 : Nat) : Int) * (2 * (m : Int) - 1)) (delayChainPerm m d idx)
    (delayChain_spread_bound m d hm hd idx hp)
    (delayChain_spread_gap_lt m d) hcop hA (by omega)

/-! ============================================================================
    Section 3: Exact Interior Mod-$p$ Zero-Collision Theorem for Welch Chains
    ============================================================================ -/

/-- Welch primitive-root orbit index `k ↦ g ^ k % p` on `{0, …, p - 2}`. -/
def welchIdx (p g k : Nat) : Nat := g ^ k % p

/-- Geometric sum `1 + g + g² + … + g^(w - 1)`. -/
def geomSum (g : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => geomSum g w + g ^ w

/-- Exact telescoping identity `(g - 1) * geomSum g w + 1 = g ^ w` for `1 ≤ g`. -/
theorem geomSum_mul_pred (g : Nat) (hg : 1 ≤ g) :
    ∀ w, (g - 1) * geomSum g w + 1 = g ^ w
  | 0 => by simp [geomSum]
  | w + 1 => by
    have ih := geomSum_mul_pred g hg w
    simp only [geomSum, Nat.mul_add, Nat.pow_succ]
    have hmul : (g - 1) * g ^ w + g ^ w = g ^ w * g := by
      have e : g = (g - 1) + 1 := by omega
      calc (g - 1) * g ^ w + g ^ w = g ^ w * (g - 1) + g ^ w * 1 := by
            rw [Nat.mul_comm (g - 1) (g ^ w), Nat.mul_one]
        _ = g ^ w * ((g - 1) + 1) := (Nat.mul_add (g ^ w) (g - 1) 1).symm
        _ = g ^ w * g := by rw [← e]
    omega

/-- Moving sum of the Welch orbit modulo `p`:
    `rangeSum (welchIdx p g) k w % p = (g ^ k * geomSum g w) % p`. -/
theorem welch_moving_sum_mod (p g k : Nat) :
    ∀ w, rangeSum (welchIdx p g) k w % p = (g ^ k * geomSum g w) % p
  | 0 => by simp [rangeSum, geomSum]
  | w + 1 => by
    have ih := welch_moving_sum_mod p g k w
    simp only [rangeSum, geomSum, welchIdx, Nat.mul_add]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod, Nat.pow_add]

/-- Pure-Core Euclid's lemma: if `PrimeNat p` and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
private theorem primeNat_dvd_mul {p a b : Nat} (hp : PrimeNat p) (hdvd : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  by_cases ha : a % p = 0
  · exact Or.inl ha
  · right
    have hp2 : 2 ≤ p := hp.1
    have hgcd1 : Nat.gcd a p = 1 := by
      let d := Nat.gcd a p
      have hdp : p % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a p)
      have hda : a % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a p)
      have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right a (by omega)
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a p)
      by_cases hde : d = p
      · rw [hde] at hda; exact absurd hda ha
      · by_cases hd2 : 2 ≤ d
        · exact absurd hdp (hp.2 d hd2 (by omega))
        · omega
    have hcop : Nat.Coprime p a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd1
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hdvd))

/-- For a prime `p` and primitive root `g`, `g^k % p ≠ 0` for all `k`. -/
private theorem primRoot_pow_ne_zero {p g : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g) :
    ∀ k, g ^ k % p ≠ 0
  | 0 => by
    have hp2 : 2 ≤ p := hp.1
    simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | k + 1 => by
    have ih := primRoot_pow_ne_zero hp hpr k
    intro h0
    rw [Nat.pow_succ] at h0
    rcases primeNat_dvd_mul hp h0 with h1 | h2
    · exact ih h1
    · have := hpr.1; have := hpr.2.1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- Helper: modular additive cancellation `(X + Z) % p = (Y + Z) % p → X % p = Y % p`. -/
private theorem mod_add_cancel_right {p X Y Z : Nat} (hp0 : 0 < p)
    (heq : (X + Z) % p = (Y + Z) % p) : X % p = Y % p := by
  rw [Nat.add_mod X Z, Nat.add_mod Y Z] at heq
  have hX := Nat.mod_lt X hp0; have hY := Nat.mod_lt Y hp0; have hZ := Nat.mod_lt Z hp0
  have hsub : ∀ a b, a < p → b < p → ¬ (a + b < p) → (a + b) % p = a + b - p := by
    intro a b ha hb hge
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases c1 : X % p + Z % p < p <;> by_cases c2 : Y % p + Z % p < p
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
  · rw [Nat.mod_eq_of_lt c1, hsub _ _ hY hZ c2] at heq; omega
  · rw [hsub _ _ hX hZ c1, Nat.mod_eq_of_lt c2] at heq; omega
  · rw [hsub _ _ hX hZ c1, hsub _ _ hY hZ c2] at heq; omega

/-- Distinct exponents `i < j < p - 1` cannot satisfy `g^i % p = g^j % p`. -/
private theorem primRoot_pow_lt_ne {p g i j : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (hlt : i < j) (hj : j < p - 1) (heq : g ^ i % p = g ^ j % p) : False := by
  let diff := j - i
  have hdiff1 : 1 ≤ diff := by omega
  have hdiff2 : diff < p - 1 := by omega
  have hp0 : 0 < p := by have := hp.1; omega
  have hpow : g ^ j = g ^ i * g ^ diff := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : 1 ≤ g ^ diff := Nat.one_le_pow diff g hpr.1
  have hmul : g ^ i * (g ^ diff - 1) + g ^ i = g ^ j := by
    rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right (g ^ i) h1)
  have hmod : (g ^ i * (g ^ diff - 1) + g ^ i) % p = (0 + g ^ i) % p := by
    rw [hmul, Nat.zero_add]; exact heq.symm
  have hsub : (g ^ i * (g ^ diff - 1)) % p = 0 := by
    have := mod_add_cancel_right hp0 hmod
    simpa using this
  rcases primeNat_dvd_mul hp hsub with hgi | hgd
  · exact primRoot_pow_ne_zero hp hpr i hgi
  · have hp2 : 2 ≤ p := hp.1
    have hgd1 : g ^ diff % p = 1 := by
      have e : g ^ diff = (g ^ diff - 1) + 1 := (Nat.sub_add_cancel h1).symm
      rw [e, Nat.add_mod, hgd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    exact hpr.2.2.2 diff hdiff1 hdiff2 hgd1

private theorem primRoot_pow_inj {p g i j : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (hi : i < p - 1) (hj : j < p - 1) (heq : g ^ i % p = g ^ j % p) : i = j := by
  by_cases hlt : i < j
  · exact False.elim (primRoot_pow_lt_ne hp hpr hlt hj heq)
  · by_cases hgt : j < i
    · exact False.elim (primRoot_pow_lt_ne hp hpr hgt hi heq.symm)
    · omega

/-- Helper: mapping an injective function over a `Nodup` list preserves `Nodup`. -/
private theorem nodup_map_of_inj {f : Nat → Nat} :
    ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj t htnd (fun x hx y hy h => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy) h)⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have hba : b = a := hinj b (List.Mem.tail a hb) a (List.Mem.head t) hfb
    exact hat (hba ▸ hb)

/-- `welchIdx p g` (`k ↦ g ^ k % p`) is a valid permutation of `{1, …, p - 1}`. -/
theorem welchIdx_isPerm (p g : Nat) (hp : PrimeNat p) (hpr : IsPrimRoot p g) :
    IsPerm (p - 1) (welchIdx p g) := by
  have hp2 : 2 ≤ p := hp.1
  have hbd : ∀ k < p - 1, 1 ≤ welchIdx p g k ∧ welchIdx p g k ≤ p - 1 := by
    intro k _
    have hne := primRoot_pow_ne_zero hp hpr k
    have hlt := Nat.mod_lt (g ^ k) (by omega : 0 < p)
    unfold welchIdx; omega
  have hinj : ∀ i j, i < p - 1 → j < p - 1 → welchIdx p g i = welchIdx p g j → i = j :=
    fun i j hi hj heq => primRoot_pow_inj hp hpr hi hj heq
  refine ⟨hbd, hinj, ?_⟩
  intro y hy1 hy2
  let img := (List.range (p - 1)).map (welchIdx p g)
  have hnd : img.Nodup :=
    nodup_map_of_inj (List.range (p - 1)) List.nodup_range
      (fun i hi j hj h => hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) h)
  have hsub : ∀ x ∈ img, x ∈ List.range' 1 (p - 1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hbk := hbd k (List.mem_range.mp hk)
    exact List.mem_range'.mpr ⟨welchIdx p g k - 1, by omega, by omega⟩
  have hlen : img.length = (List.range' 1 (p - 1)).length := by simp [img]
  by_cases hy : y ∈ img
  · obtain ⟨k, hk, hkx⟩ := List.mem_map.mp hy
    exact ⟨k, List.mem_range.mp hk, hkx⟩
  · exfalso
    have hnd' : (y :: img).Nodup := List.nodup_cons.mpr ⟨hy, hnd⟩
    have hsub' : ∀ x ∈ y :: img, x ∈ List.range' 1 (p - 1) := by
      intro x hx
      cases hx with
      | head => exact List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩
      | tail _ hm => exact hsub x hm
    have hpig : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as iha =>
        intro B hAB hsubAB
        obtain ⟨han, has⟩ := List.nodup_cons.mp hAB
        have haB : a ∈ B := hsubAB a (List.Mem.head as)
        have hsub2 : ∀ x ∈ as, x ∈ B.erase a := by
          intro x hx
          have hxB := hsubAB x (List.Mem.tail a hx)
          have hxa : x ≠ a := fun h => han (h ▸ hx)
          exact (List.mem_erase_of_ne hxa).mpr hxB
        have hle := iha (B.erase a) has hsub2
        have hlenB : (B.erase a).length + 1 = B.length := by
          rw [List.length_erase_of_mem haB]
          have hpos : 0 < B.length := List.length_pos_of_mem haB
          omega
        simp only [List.length_cons]; omega
    have hbad := hpig (y :: img) (List.range' 1 (p - 1)) hnd' hsub'
    simp only [List.length_cons, hlen] at hbad
    omega

/-- Helper: cancellation of a nonzero factor `c % p ≠ 0` in `(g^t1 * c) % p = (g^t2 * c) % p`. -/
private theorem primRoot_mul_cancel_lt {p g c t1 t2 : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (hlt : t1 < t2) (ht2 : t2 < p - 1) (hc : c % p ≠ 0)
    (heq : (g ^ t1 * c) % p = (g ^ t2 * c) % p) : False := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hpow_le : g ^ t1 ≤ g ^ t2 := Nat.pow_le_pow_right hpr.1 (by omega)
  have hadd : (g ^ t2 - g ^ t1) * c + g ^ t1 * c = g ^ t2 * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpow_le]
  have hmod : ((g ^ t2 - g ^ t1) * c + g ^ t1 * c) % p = (0 + g ^ t1 * c) % p := by
    rw [hadd, Nat.zero_add]; exact heq.symm
  have hdiff : ((g ^ t2 - g ^ t1) * c) % p = 0 := by
    have := mod_add_cancel_right hp0 hmod
    simpa using this
  rcases primeNat_dvd_mul hp hdiff with hpow0 | hc0
  · have hgt : g ^ t2 % p = g ^ t1 % p := by
      have hadd2 : (g ^ t2 - g ^ t1) + g ^ t1 = g ^ t2 := Nat.sub_add_cancel hpow_le
      rw [← hadd2, Nat.add_mod, hpow0, Nat.zero_add, Nat.mod_mod]
    exact primRoot_pow_lt_ne hp hpr hlt ht2 hgt.symm
  · exact hc hc0

private theorem primRoot_mul_cancel {p g c t1 t2 : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (ht1 : t1 < p - 1) (ht2 : t2 < p - 1) (hc : c % p ≠ 0)
    (heq : (g ^ t1 * c) % p = (g ^ t2 * c) % p) : t1 = t2 := by
  by_cases hlt : t1 < t2
  · exact False.elim (primRoot_mul_cancel_lt hp hpr hlt ht2 hc heq)
  · by_cases hgt : t2 < t1
    · exact False.elim (primRoot_mul_cancel_lt hp hpr hgt ht1 hc heq.symm)
    · omega

/-- `geomSum g w % p ≠ 0` whenever `1 ≤ w < p - 1` and `IsPrimRoot p g` (`PrimeNat p`). -/
private theorem geomSum_mod_ne_zero {p g w : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (hw1 : 1 ≤ w) (hw2 : w < p - 1) : geomSum g w % p ≠ 0 := by
  intro h0
  have htel := geomSum_mul_pred g hpr.1 w
  have hp2 : 2 ≤ p := hp.1
  have hpow1 : g ^ w % p = 1 := by
    rw [← htel, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  exact hpr.2.2.2 w hw1 hw2 hpow1

/-- General 2-term Welch cancellation helper:
    if `(g^t1 * A + g^t2 * B) % p = (g^t2 * A + g^t1 * B) % p` with `A % p ≠ B % p`, then `t1 = t2`. -/
private theorem primRoot_cross_cancel {p g A B t1 t2 : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    (ht1 : t1 < p - 1) (ht2 : t2 < p - 1) (hAB_ne : A % p ≠ B % p)
    (heq : (g ^ t1 * A + g ^ t2 * B) % p = (g ^ t2 * A + g ^ t1 * B) % p) : t1 = t2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  by_cases hAB : B ≤ A
  · let C := A - B
    have hC_ne : C % p ≠ 0 := by
      intro h0
      have e : A = C + B := (Nat.sub_add_cancel hAB).symm
      exact hAB_ne (by rw [e, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod])
    have l1 : g ^ t1 * C + (g ^ t1 * B + g ^ t2 * B) = g ^ t1 * A + g ^ t2 * B := by
      have e : g ^ t1 * C + g ^ t1 * B = g ^ t1 * A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hAB]
      omega
    have l2 : g ^ t2 * C + (g ^ t1 * B + g ^ t2 * B) = g ^ t2 * A + g ^ t1 * B := by
      have e : g ^ t2 * C + g ^ t2 * B = g ^ t2 * A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hAB]
      omega
    have hadd : (g ^ t1 * C + (g ^ t1 * B + g ^ t2 * B)) % p =
                (g ^ t2 * C + (g ^ t1 * B + g ^ t2 * B)) % p := by rw [l1, l2]; exact heq
    exact primRoot_mul_cancel hp hpr ht1 ht2 hC_ne (mod_add_cancel_right hp0 hadd)
  · have hBA : A ≤ B := by omega
    let C := B - A
    have hC_ne : C % p ≠ 0 := by
      intro h0
      have e : B = C + A := (Nat.sub_add_cancel hBA).symm
      have hBA_eq : B % p = A % p := by
        rw [e, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
      exact hAB_ne hBA_eq.symm
    have l1 : g ^ t2 * C + (g ^ t1 * A + g ^ t2 * A) = g ^ t1 * A + g ^ t2 * B := by
      have e : g ^ t2 * C + g ^ t2 * A = g ^ t2 * B := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
      omega
    have l2 : g ^ t1 * C + (g ^ t1 * A + g ^ t2 * A) = g ^ t2 * A + g ^ t1 * B := by
      have e : g ^ t1 * C + g ^ t1 * A = g ^ t1 * B := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
      omega
    have hadd : (g ^ t2 * C + (g ^ t1 * A + g ^ t2 * A)) % p =
                (g ^ t1 * C + (g ^ t1 * A + g ^ t2 * A)) % p := by rw [l1, l2]; exact heq
    exact (primRoot_mul_cancel hp hpr ht2 ht1 hC_ne (mod_add_cancel_right hp0 hadd)).symm

/-- **Exact Interior Even-Length (`EE`) Zero-Collision Theorem (`ALL-AFFINE`, `ODD-ALL`, `DESIGN`):**
    For EVERY prime `p ≥ 5`, primitive root `g`, delay `1 ≤ d` with `d + 1 < p - 1`, and EVERY
    even length `2 * r` (`0 < r`), NO two distinct interior `EE` runs (`[d+1+2*t, d+1+2*(t+r))`)
    can have equal sum (they are even distinct modulo `p`!). -/
theorem delayChain_welch_interior_EE_zero_coll (p g d r t1 t2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd1 : 1 ≤ d) (hd2 : d + 1 < p - 1)
    (hr : 0 < r) (ht1 : t1 + r + d + 1 ≤ p - 1) (ht2 : t2 + r + d + 1 ≤ p - 1)
    (hsum : rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t1) (2 * r) =
            rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t2) (2 * r)) :
    t1 = t2 := by
  have hdm : d < p - 1 := by omega
  have hperm := welchIdx_isPerm p g hp hpr
  have hseg : ∀ t, t + r + d + 1 ≤ p - 1 →
      rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t) (2 * r) +
        rangeSum (welchIdx p g) t (d + 1) =
      r * (2 * (p - 1) + 1) + rangeSum (welchIdx p g) (t + r) (d + 1) := by
    intro t ht
    have hadd := rangeSum_add_len (delayChainPerm (p - 1) d (welchIdx p g)) 0 (d + 1 + 2 * t) (2 * r)
    have h1 := delayChain_prefix_interior_hi (p - 1) d hdm (welchIdx p g) hperm.1 t (by omega)
    have h2 := delayChain_prefix_interior_hi (p - 1) d hdm (welchIdx p g) hperm.1 (t + r) (by omega)
    have he : d + 1 + 2 * t + 2 * r = d + 1 + 2 * (t + r) := by omega
    rw [Nat.zero_add, he, h1, h2] at hadd
    have hmul : (t + r) * (2 * (p - 1) + 1) = t * (2 * (p - 1) + 1) + r * (2 * (p - 1) + 1) :=
      Nat.add_mul t r (2 * (p - 1) + 1)
    omega
  have hs1 := hseg t1 ht1
  have hs2 := hseg t2 ht2
  have heq_nat : rangeSum (welchIdx p g) (t1 + r) (d + 1) + rangeSum (welchIdx p g) t2 (d + 1) =
      rangeSum (welchIdx p g) (t2 + r) (d + 1) + rangeSum (welchIdx p g) t1 (d + 1) := by omega
  have heq_mod : (g ^ t1 * (g ^ r * geomSum g (d + 1)) + g ^ t2 * geomSum g (d + 1)) % p =
      (g ^ t2 * (g ^ r * geomSum g (d + 1)) + g ^ t1 * geomSum g (d + 1)) % p := by
    have hm1 : (rangeSum (welchIdx p g) (t1 + r) (d + 1) + rangeSum (welchIdx p g) t2 (d + 1)) % p =
        (g ^ t1 * (g ^ r * geomSum g (d + 1)) + g ^ t2 * geomSum g (d + 1)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          Nat.pow_add, Nat.mul_assoc]
    have hm2 : (rangeSum (welchIdx p g) (t2 + r) (d + 1) + rangeSum (welchIdx p g) t1 (d + 1)) % p =
        (g ^ t2 * (g ^ r * geomSum g (d + 1)) + g ^ t1 * geomSum g (d + 1)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          Nat.pow_add, Nat.mul_assoc]
    rw [← hm1, ← hm2, heq_nat]
  have hAB_ne : (g ^ r * geomSum g (d + 1)) % p ≠ geomSum g (d + 1) % p := by
    intro hAB
    have h1gr : 1 ≤ g ^ r := Nat.one_le_pow r g hpr.1
    have hp0 : 0 < p := by have := hp.1; omega
    have hadd : (g ^ r - 1) * geomSum g (d + 1) + geomSum g (d + 1) = g ^ r * geomSum g (d + 1) := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left (geomSum g (d + 1)) h1gr)
    have hmod : ((g ^ r - 1) * geomSum g (d + 1) + geomSum g (d + 1)) % p =
        (0 + geomSum g (d + 1)) % p := by rw [hadd, Nat.zero_add]; exact hAB
    have h0 : ((g ^ r - 1) * geomSum g (d + 1)) % p = 0 := by
      simpa using mod_add_cancel_right hp0 hmod
    rcases primeNat_dvd_mul hp h0 with hgr0 | hgs0
    · have hp2 : 2 ≤ p := hp.1
      have hgr1 : g ^ r % p = 1 := by
        have e : g ^ r = (g ^ r - 1) + 1 := (Nat.sub_add_cancel h1gr).symm
        rw [e, Nat.add_mod, hgr0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      exact hpr.2.2.2 r (by omega) (by omega) hgr1
    · exact geomSum_mod_ne_zero hp hpr (by omega) hd2 hgs0
  exact primRoot_cross_cancel hp hpr (by omega) (by omega) hAB_ne heq_mod

/-- **Exact Interior Even-Length (`OO`) Zero-Collision Theorem (`ALL-AFFINE`, `ODD-ALL`, `DESIGN`):**
    For EVERY prime `p ≥ 5`, primitive root `g`, delay `1 ≤ d < p - 1`, and EVERY even length
    `2 * r` (`0 < r`), NO two distinct interior `OO` runs (`[d+2+2*t, d+2+2*(t+r))`) can collide. -/
theorem delayChain_welch_interior_OO_zero_coll (p g d r t1 t2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd1 : 1 ≤ d) (hd2 : d < p - 1)
    (hr : 0 < r) (ht1 : t1 + r + d + 1 < p - 1) (ht2 : t2 + r + d + 1 < p - 1)
    (hsum : rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t1) (2 * r) =
            rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t2) (2 * r)) :
    t1 = t2 := by
  have hperm := welchIdx_isPerm p g hp hpr
  have hseg : ∀ t, t + r + d + 1 < p - 1 →
      rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t) (2 * r) +
        rangeSum (welchIdx p g) (t + 1) d =
      r * (2 * (p - 1) + 1) + rangeSum (welchIdx p g) (t + r + 1) d := by
    intro t ht
    have hadd := rangeSum_add_len (delayChainPerm (p - 1) d (welchIdx p g)) 0 (d + 2 + 2 * t) (2 * r)
    have h1 := delayChain_prefix_interior_lo (p - 1) d hd2 (welchIdx p g) hperm.1 t (by omega)
    have h2 := delayChain_prefix_interior_lo (p - 1) d hd2 (welchIdx p g) hperm.1 (t + r) (by omega)
    have he : d + 2 + 2 * t + 2 * r = d + 2 + 2 * (t + r) := by omega
    rw [Nat.zero_add, he, h1, h2] at hadd
    have hmul : (t + r + 1) * (2 * (p - 1) + 1) = (t + 1) * (2 * (p - 1) + 1) + r * (2 * (p - 1) + 1) := by
      have e : t + r + 1 = (t + 1) + r := by omega
      rw [e, Nat.add_mul]
    omega
  have hs1 := hseg t1 ht1
  have hs2 := hseg t2 ht2
  have heq_nat : rangeSum (welchIdx p g) (t1 + r + 1) d + rangeSum (welchIdx p g) (t2 + 1) d =
      rangeSum (welchIdx p g) (t2 + r + 1) d + rangeSum (welchIdx p g) (t1 + 1) d := by omega
  have heq_mod : (g ^ (t1 + 1) * (g ^ r * geomSum g d) + g ^ (t2 + 1) * geomSum g d) % p =
      (g ^ (t2 + 1) * (g ^ r * geomSum g d) + g ^ (t1 + 1) * geomSum g d) % p := by
    have e1 : t1 + r + 1 = (t1 + 1) + r := by omega
    have e2 : t2 + r + 1 = (t2 + 1) + r := by omega
    have hm1 : (rangeSum (welchIdx p g) (t1 + r + 1) d + rangeSum (welchIdx p g) (t2 + 1) d) % p =
        (g ^ (t1 + 1) * (g ^ r * geomSum g d) + g ^ (t2 + 1) * geomSum g d) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e1, Nat.pow_add, Nat.mul_assoc]
    have hm2 : (rangeSum (welchIdx p g) (t2 + r + 1) d + rangeSum (welchIdx p g) (t1 + 1) d) % p =
        (g ^ (t2 + 1) * (g ^ r * geomSum g d) + g ^ (t1 + 1) * geomSum g d) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e2, Nat.pow_add, Nat.mul_assoc]
    rw [← hm1, ← hm2, heq_nat]
  have hAB_ne : (g ^ r * geomSum g d) % p ≠ geomSum g d % p := by
    intro hAB
    have h1gr : 1 ≤ g ^ r := Nat.one_le_pow r g hpr.1
    have hp0 : 0 < p := by have := hp.1; omega
    have hadd : (g ^ r - 1) * geomSum g d + geomSum g d = g ^ r * geomSum g d := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left (geomSum g d) h1gr)
    have hmod : ((g ^ r - 1) * geomSum g d + geomSum g d) % p = (0 + geomSum g d) % p := by
      rw [hadd, Nat.zero_add]; exact hAB
    have h0 : ((g ^ r - 1) * geomSum g d) % p = 0 := by
      simpa using mod_add_cancel_right hp0 hmod
    rcases primeNat_dvd_mul hp h0 with hgr0 | hgs0
    · have hp2 : 2 ≤ p := hp.1
      have hgr1 : g ^ r % p = 1 := by
        have e : g ^ r = (g ^ r - 1) + 1 := (Nat.sub_add_cancel h1gr).symm
        rw [e, Nat.add_mod, hgr0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      exact hpr.2.2.2 r (by omega) (by omega) hgr1
    · exact geomSum_mod_ne_zero hp hpr hd1 hd2 hgs0
  have hres := primRoot_cross_cancel hp hpr (by omega) (by omega) hAB_ne heq_mod
  omega

/-- **Exact Interior Odd-Length (`EO`) Non-Resonant Zero-Collision Theorem (`ALL-AFFINE`, `ODD-ALL`):**
    For EVERY odd length `2 * r + 1` where `(g^(r + 1) * geomSum g d) % p ≠ geomSum g (d + 1) % p`,
    NO two distinct interior `EO` runs (`[d+1+2*t, d+2+2*(t+r))`) can collide! -/
theorem delayChain_welch_interior_EO_zero_coll_nonresonant (p g d r t1 t2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd : d < p - 1)
    (ht1 : t1 + r + d + 1 < p - 1) (ht2 : t2 + r + d + 1 < p - 1)
    (hnonres : (g ^ (r + 1) * geomSum g d) % p ≠ geomSum g (d + 1) % p)
    (hsum : rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t1) (2 * r + 1) =
            rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t2) (2 * r + 1)) :
    t1 = t2 := by
  have hperm := welchIdx_isPerm p g hp hpr
  have hseg : ∀ t, t + r + d + 1 < p - 1 →
      rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 1 + 2 * t) (2 * r + 1) +
        (p - 1) + rangeSum (welchIdx p g) t (d + 1) =
      (r + 1) * (2 * (p - 1) + 1) + rangeSum (welchIdx p g) (t + r + 1) d := by
    intro t ht
    have hadd := rangeSum_add_len (delayChainPerm (p - 1) d (welchIdx p g)) 0 (d + 1 + 2 * t) (2 * r + 1)
    have h1 := delayChain_prefix_interior_hi (p - 1) d hd (welchIdx p g) hperm.1 t (by omega)
    have h2 := delayChain_prefix_interior_lo (p - 1) d hd (welchIdx p g) hperm.1 (t + r) (by omega)
    have he : d + 1 + 2 * t + (2 * r + 1) = d + 2 + 2 * (t + r) := by omega
    rw [Nat.zero_add, he, h1, h2] at hadd
    have hmul1 : (t + r + 1) * (2 * (p - 1) + 1) = t * (2 * (p - 1) + 1) + (r + 1) * (2 * (p - 1) + 1) := by
      have e : t + r + 1 = t + (r + 1) := by omega
      rw [e, Nat.add_mul]
    have hmul2 : (d + 1) * (p - 1) = d * (p - 1) + (p - 1) := Nat.succ_mul d (p - 1)
    omega
  have hs1 := hseg t1 ht1
  have hs2 := hseg t2 ht2
  have heq_nat : rangeSum (welchIdx p g) (t1 + r + 1) d + rangeSum (welchIdx p g) t2 (d + 1) =
      rangeSum (welchIdx p g) (t2 + r + 1) d + rangeSum (welchIdx p g) t1 (d + 1) := by omega
  have heq_mod : (g ^ t1 * (g ^ (r + 1) * geomSum g d) + g ^ t2 * geomSum g (d + 1)) % p =
      (g ^ t2 * (g ^ (r + 1) * geomSum g d) + g ^ t1 * geomSum g (d + 1)) % p := by
    have e1 : t1 + r + 1 = t1 + (r + 1) := by omega
    have e2 : t2 + r + 1 = t2 + (r + 1) := by omega
    have hm1 : (rangeSum (welchIdx p g) (t1 + r + 1) d + rangeSum (welchIdx p g) t2 (d + 1)) % p =
        (g ^ t1 * (g ^ (r + 1) * geomSum g d) + g ^ t2 * geomSum g (d + 1)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e1, Nat.pow_add, Nat.mul_assoc]
    have hm2 : (rangeSum (welchIdx p g) (t2 + r + 1) d + rangeSum (welchIdx p g) t1 (d + 1)) % p =
        (g ^ t2 * (g ^ (r + 1) * geomSum g d) + g ^ t1 * geomSum g (d + 1)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e2, Nat.pow_add, Nat.mul_assoc]
    rw [← hm1, ← hm2, heq_nat]
  exact primRoot_cross_cancel hp hpr (by omega) (by omega) hnonres heq_mod

/-- **Uniqueness of the `EO` Resonant Length:** at most one `r < p - 1` satisfies
    `(g^(r + 1) * geomSum g d) % p = geomSum g (d + 1) % p`. -/
theorem delayChain_welch_EO_resonant_len_unique (p g d r1 r2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd1 : 1 ≤ d) (hd2 : d < p - 1)
    (hr1 : r1 < p - 1) (hr2 : r2 < p - 1)
    (h1 : (g ^ (r1 + 1) * geomSum g d) % p = geomSum g (d + 1) % p)
    (h2 : (g ^ (r2 + 1) * geomSum g d) % p = geomSum g (d + 1) % p) :
    r1 = r2 := by
  have heq : (g ^ r1 * (g * geomSum g d)) % p = (g ^ r2 * (g * geomSum g d)) % p := by
    have e1 : g ^ r1 * (g * geomSum g d) = g ^ (r1 + 1) * geomSum g d := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have e2 : g ^ r2 * (g * geomSum g d) = g ^ (r2 + 1) * geomSum g d := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1, e2, h1, h2]
  have hc : (g * geomSum g d) % p ≠ 0 := by
    intro h0
    rcases primeNat_dvd_mul hp h0 with hg0 | hgs0
    · have := hpr.1; have := hpr.2.1; rw [Nat.mod_eq_of_lt (by omega)] at hg0; omega
    · exact geomSum_mod_ne_zero hp hpr hd1 hd2 hgs0
  exact primRoot_mul_cancel hp hpr hr1 hr2 hc heq

/-- **Exact Interior Odd-Length (`OE`) Non-Resonant Zero-Collision Theorem (`ALL-AFFINE`, `ODD-ALL`):**
    For EVERY odd length `2 * r + 1` where `(g^(r + 1) * geomSum g (d + 1)) % p ≠ (g * geomSum g d) % p`,
    NO two distinct interior `OE` runs (`[d+2+2*t, d+1+2*(t+r+1))`) can collide! -/
theorem delayChain_welch_interior_OE_zero_coll_nonresonant (p g d r t1 t2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd : d < p - 1)
    (ht1 : t1 + r + 1 + d + 1 ≤ p - 1) (ht2 : t2 + r + 1 + d + 1 ≤ p - 1)
    (hnonres : (g ^ (r + 1) * geomSum g (d + 1)) % p ≠ (g * geomSum g d) % p)
    (hsum : rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t1) (2 * r + 1) =
            rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t2) (2 * r + 1)) :
    t1 = t2 := by
  have hperm := welchIdx_isPerm p g hp hpr
  have hseg : ∀ t, t + r + 1 + d + 1 ≤ p - 1 →
      rangeSum (delayChainPerm (p - 1) d (welchIdx p g)) (d + 2 + 2 * t) (2 * r + 1) +
        rangeSum (welchIdx p g) (t + 1) d =
      r * (2 * (p - 1) + 1) + (p - 1) + rangeSum (welchIdx p g) (t + r + 1) (d + 1) := by
    intro t ht
    have hadd := rangeSum_add_len (delayChainPerm (p - 1) d (welchIdx p g)) 0 (d + 2 + 2 * t) (2 * r + 1)
    have h1 := delayChain_prefix_interior_lo (p - 1) d hd (welchIdx p g) hperm.1 t (by omega)
    have h2 := delayChain_prefix_interior_hi (p - 1) d hd (welchIdx p g) hperm.1 (t + r + 1) (by omega)
    have he : d + 2 + 2 * t + (2 * r + 1) = d + 1 + 2 * (t + r + 1) := by omega
    rw [Nat.zero_add, he, h1, h2] at hadd
    have hmul1 : (t + r + 1) * (2 * (p - 1) + 1) = (t + 1) * (2 * (p - 1) + 1) + r * (2 * (p - 1) + 1) := by
      have e : t + r + 1 = (t + 1) + r := by omega
      rw [e, Nat.add_mul]
    have hmul2 : (d + 1) * (p - 1) = d * (p - 1) + (p - 1) := Nat.succ_mul d (p - 1)
    omega
  have hs1 := hseg t1 ht1
  have hs2 := hseg t2 ht2
  have heq_nat : rangeSum (welchIdx p g) (t1 + r + 1) (d + 1) + rangeSum (welchIdx p g) (t2 + 1) d =
      rangeSum (welchIdx p g) (t2 + r + 1) (d + 1) + rangeSum (welchIdx p g) (t1 + 1) d := by omega
  have heq_mod : (g ^ t1 * (g ^ (r + 1) * geomSum g (d + 1)) + g ^ t2 * (g * geomSum g d)) % p =
      (g ^ t2 * (g ^ (r + 1) * geomSum g (d + 1)) + g ^ t1 * (g * geomSum g d)) % p := by
    have e1 : t1 + r + 1 = t1 + (r + 1) := by omega
    have e2 : t2 + r + 1 = t2 + (r + 1) := by omega
    have hm1 : (rangeSum (welchIdx p g) (t1 + r + 1) (d + 1) + rangeSum (welchIdx p g) (t2 + 1) d) % p =
        (g ^ t1 * (g ^ (r + 1) * geomSum g (d + 1)) + g ^ t2 * (g * geomSum g d)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e1, Nat.pow_add g t1 (r + 1), Nat.mul_assoc, Nat.pow_succ g t2, Nat.mul_assoc]
    have hm2 : (rangeSum (welchIdx p g) (t2 + r + 1) (d + 1) + rangeSum (welchIdx p g) (t1 + 1) d) % p =
        (g ^ t2 * (g ^ (r + 1) * geomSum g (d + 1)) + g ^ t1 * (g * geomSum g d)) % p := by
      rw [Nat.add_mod, welch_moving_sum_mod, welch_moving_sum_mod, ← Nat.add_mod,
          e2, Nat.pow_add g t2 (r + 1), Nat.mul_assoc, Nat.pow_succ g t1, Nat.mul_assoc]
    rw [← hm1, ← hm2, heq_nat]
  exact primRoot_cross_cancel hp hpr (by omega) (by omega) hnonres heq_mod

/-- **Uniqueness of the `OE` Resonant Length:** at most one `r < p - 1` satisfies
    `(g^(r + 1) * geomSum g (d + 1)) % p = (g * geomSum g d) % p`. -/
theorem delayChain_welch_OE_resonant_len_unique (p g d r1 r2 : Nat)
    (hp : PrimeNat p) (hpr : IsPrimRoot p g) (hd2 : d + 1 < p - 1)
    (hr1 : r1 < p - 1) (hr2 : r2 < p - 1)
    (h1 : (g ^ (r1 + 1) * geomSum g (d + 1)) % p = (g * geomSum g d) % p)
    (h2 : (g ^ (r2 + 1) * geomSum g (d + 1)) % p = (g * geomSum g d) % p) :
    r1 = r2 := by
  have heq : (g ^ r1 * (g * geomSum g (d + 1))) % p = (g ^ r2 * (g * geomSum g (d + 1))) % p := by
    have e1 : g ^ r1 * (g * geomSum g (d + 1)) = g ^ (r1 + 1) * geomSum g (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have e2 : g ^ r2 * (g * geomSum g (d + 1)) = g ^ (r2 + 1) * geomSum g (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1, e2, h1, h2]
  have hc : (g * geomSum g (d + 1)) % p ≠ 0 := by
    intro h0
    rcases primeNat_dvd_mul hp h0 with hg0 | hgs0
    · have := hpr.1; have := hpr.2.1; rw [Nat.mod_eq_of_lt (by omega)] at hg0; omega
    · exact geomSum_mod_ne_zero hp hpr (by omega) hd2 hgs0
  exact primRoot_mul_cancel hp hpr hr1 hr2 hc heq

end E34DelayPolar

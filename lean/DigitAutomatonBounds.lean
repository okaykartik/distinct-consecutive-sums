/-
DigitAutomatonBounds.lean — Universal Init-only Core Lean 4 planar-expansion reduction,
certified finite-state overlap-automaton verifier (`METH-106 ✓`), rational Lyapunov spectral-radius
bounds, and machine-checked subquadratic minimum-side bounds directly on `E34OE.distinctSumCount`
(`MIN-ALL`, `MIN-5:3`, `MIN-DESIGN`; `BND-35 ✓`, `BND-36 ✓`, `CNT-22 ✓`) (2026-12-16).

Scopes (`SCOPES.md` §6):
  - `MIN-ALL`: `base3_automaton_bound`, `base14_bnd35_automaton_bound` (`BND-35 ✓`),
    `base8_overlap_automaton_bound`, `base12_overlap_automaton_bound` (`BND-36 ✓`)
  - `MIN-5:3`: `base8_overlap_automaton_bound` (`FixedParityZero`), `base12_overlap_automaton_bound`
    (`FixedParityZero`), `five_three_automaton_bound` (`O(n^{1.765014})`, improving `CNT-18 ✓`'s `1.8062`)
  - `MIN-DESIGN`: universal `minDigit_planar_expansion_bound`, `automaton_lyapunov_bound`,
    `minDigit_three_automata_bound`

Init-only (zero Mathlib, zero `sorry`, zero `native_decide`; axioms strictly
`[propext, Classical.choice, Quot.sound]`). Imports `DigitAdditiveDefect`.

Architecture:
  1. **Arbitrary-Base `Int` Box Counting & 2D Shift Invariance:**
     - `sumRInt`, `cnt2D`, `patAt`, `cntPat`, `SuppMargin`
     - `cnt2D_res`: exact residue split modulo any `b ≥ 1`
     - `cntPat_shift`: exact 2D translation invariance for any pattern containing `(0, 0)`
  2. **Universal Inclusion–Exclusion CNF Expansion & Certified Automaton Engine (`METH-106 ✓`):**
     - `nonemptySubsetsSigned`, `evalCNF_eq_expandCNF` (exact pointwise Boolean identity)
     - `checkAutomaton`: pure computable `Bool` certificate verifier for arbitrary base `b`,
       digit set `D`, normalized state list `states`, and integer transfer matrix `M`
     - `accumRow_sound`: proves `cntPat (stepD b D X) S_i (b * lo) (b * w) = ∑_j M_{i,j} cntPat X S_j lo w`
       for EVERY finite `X` with `SuppMargin X lo w margin`
  3. **Universal Integer Lyapunov Spectral-Radius Upper Bound:**
     - `automaton_lyapunov_bound`: proves exact integer power bound `w_min * |P_k(D)| * Q^k ≤ w_0 * P^k`
       for ALL `k ≥ 0` from a decidably checked rational Lyapunov certificate `(w, P, Q)`
  4. **End-to-End Bridge to `E34OE.distinctSumCount`:**
     - `minDigit_planar_expansion_bound`: for EVERY `b ≥ 2, k ≥ 1` and `ValidPattern b pi e`,
         `distinctSumCount (2 * b^k) (minDigitSeq b k pi e) ≤ |P_k(D_GF)| + (|P_k(D_F)| - 1)/2 + (|P_k(D_G)| - 1)/2 + 2 * b^k`
  5. **Concrete Machine-Checked Automaton Bounds (`BND-35 ✓`, `BND-36 ✓`, `CNT-22 ✓`):**
     - `minDigit_three_automata_bound`: universal 3-automaton certificate combinator
     - `base3_automaton_bound` (`digit b=3 Kp=K` / `PATTERNS[3]`, `O(n^{1.818424})`, linking `CNT-20 ✓` to `distinctSumCount`)
     - `base14_bnd35_automaton_bound` (`PATTERNS[14]`, `O(n^{1.767721})`, certifying `BND-35 ✓`)
     - `base8_overlap_automaton_bound` (`digit_ov8`, 2-state, `MIN-ALL` & `MIN-5:3`, `O(n^{1.766655})`)
     - `base12_overlap_automaton_bound` (`digit_ov12`, 4-block, `MIN-ALL` & `MIN-5:3`, `O(n^{1.765014})`, `BND-36 ✓`)
     - `five_three_automaton_bound` (`MIN-5:3` existential `O(n^{1.765014})`)
-/

import DigitAdditiveDefect

set_option autoImplicit false

open E34OE
open E34FiveThreeTuples
open E34QColourMoment
open E34QColourAtomicDefect
open E34DigitAdditiveDefect

namespace E34DigitAutomatonBounds

/-! ## 1. Arbitrary-Base `Int` Box Counting, Residue Splitting, & 2D Shift Invariance -/

/-- `∑_{i < w} f (lo + i)` in `Int`. -/
def sumRInt (f : Int → Int) (lo : Int) : Nat → Int
  | 0 => 0
  | w + 1 => sumRInt f lo w + f (lo + (w : Int))

/-- `∑_{r < n} f r` in `Int`. -/
def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRangeInt k f + f k

theorem sumRInt_zero (lo : Int) : ∀ w, sumRInt (fun _ => 0) lo w = 0
  | 0 => rfl
  | w + 1 => by simp [sumRInt, sumRInt_zero lo w]

theorem sumRInt_congr (f g : Int → Int) (lo : Int) (h : ∀ y, f y = g y) :
    ∀ w, sumRInt f lo w = sumRInt g lo w
  | 0 => rfl
  | w + 1 => by simp [sumRInt, sumRInt_congr f g lo h w, h]

theorem sumRInt_add (f g : Int → Int) (lo : Int) :
    ∀ w, sumRInt (fun y => f y + g y) lo w = sumRInt f lo w + sumRInt g lo w
  | 0 => by simp [sumRInt]
  | w + 1 => by simp [sumRInt, sumRInt_add f g lo w]; omega

theorem sumRInt_mul_left (c : Int) (f : Int → Int) (lo : Int) :
    ∀ w, sumRInt (fun y => c * f y) lo w = c * sumRInt f lo w
  | 0 => by simp [sumRInt]
  | w + 1 => by simp [sumRInt, sumRInt_mul_left c f lo w, Int.mul_add]

theorem sumRInt_nonneg (f : Int → Int) (lo : Int) (h : ∀ y, 0 ≤ f y) :
    ∀ w, 0 ≤ sumRInt f lo w
  | 0 => by simp [sumRInt]
  | w + 1 => by
    simp only [sumRInt]
    have h1 := sumRInt_nonneg f lo h w
    have h2 := h (lo + (w : Int))
    omega

theorem sumRInt_le (f g : Int → Int) (lo : Int) (h : ∀ y, f y ≤ g y) :
    ∀ w, sumRInt f lo w ≤ sumRInt g lo w
  | 0 => by simp [sumRInt]
  | w + 1 => by
    simp only [sumRInt]
    have h1 := sumRInt_le f g lo h w
    have h2 := h (lo + (w : Int))
    omega

theorem sumRInt_front (f : Int → Int) (lo : Int) :
    ∀ w, sumRInt f lo (w + 1) = f lo + sumRInt f (lo + 1) w
  | 0 => by simp [sumRInt]
  | w + 1 => by
    have ih := sumRInt_front f lo w
    simp only [sumRInt] at ih ⊢
    have e : lo + 1 + (w : Int) = lo + ((w + 1 : Nat) : Int) := by omega
    rw [ih, e]; omega

theorem sumRInt_shift_int (f : Int → Int) (lo d : Int) :
    ∀ w, sumRInt (fun z => f (z + d)) lo w = sumRInt f (lo + d) w
  | 0 => rfl
  | w + 1 => by
    simp only [sumRInt, sumRInt_shift_int f lo d w]
    have e : lo + (w : Int) + d = lo + d + (w : Int) := by omega
    rw [e]

theorem sumRInt_window (f : Int → Int) (lo : Int) (w : Nat) (h0 : f lo = 0) (hw : f (lo + (w : Int)) = 0) :
    sumRInt f (lo + 1) w = sumRInt f lo w := by
  have a := sumRInt_front f lo w
  have b : sumRInt f lo (w + 1) = sumRInt f lo w + f (lo + (w : Int)) := rfl
  omega

theorem sumRInt_add_width (f : Int → Int) (lo : Int) (a : Nat) :
    ∀ c, sumRInt f lo (a + c) = sumRInt f lo a + sumRInt f (lo + (a : Int)) c
  | 0 => by simp [sumRInt]
  | c + 1 => by
    rw [← Nat.add_assoc, sumRInt, sumRInt_add_width f lo a c, sumRInt]
    have e : lo + ((a + c : Nat) : Int) = lo + (a : Int) + (c : Int) := by omega
    rw [e]; omega

theorem sumRInt_eq_sumRangeInt (f : Int → Int) (a : Int) :
    ∀ n, sumRInt f a n = sumRangeInt n (fun r => f (a + (r : Int)))
  | 0 => rfl
  | n + 1 => by simp [sumRInt, sumRangeInt, sumRInt_eq_sumRangeInt f a n]

theorem sumRangeInt_zero : ∀ n, sumRangeInt n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumRangeInt, sumRangeInt_zero n]

theorem sumRangeInt_add (f g : Nat → Int) :
    ∀ n, sumRangeInt n (fun r => f r + g r) = sumRangeInt n f + sumRangeInt n g
  | 0 => by simp [sumRangeInt]
  | n + 1 => by simp [sumRangeInt, sumRangeInt_add f g n]; omega

theorem sumRangeInt_congr (f g : Nat → Int) :
    ∀ n, (∀ r, r < n → f r = g r) → sumRangeInt n f = sumRangeInt n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRangeInt]
    rw [sumRangeInt_congr f g n (fun r hr => h r (by omega)), h n (by omega)]

theorem sumRangeInt_front (g : Nat → Int) :
    ∀ k, sumRangeInt (k + 1) g = g 0 + sumRangeInt k (fun i => g (i + 1))
  | 0 => by simp [sumRangeInt]
  | k + 1 => by
    have ih := sumRangeInt_front g k
    simp only [sumRangeInt] at ih ⊢
    omega

/-- Shift by `+k` when `f` vanishes outside `[lo + M, lo + w - M)` and `k ≤ M`. -/
theorem sumRInt_shift_nat_pos (f : Int → Int) (lo : Int) (w M : Nat)
    (hsupp : ∀ y, f y ≠ 0 → lo + (M : Int) ≤ y ∧ y + (M : Int) < lo + (w : Int)) :
    ∀ k, k ≤ M → sumRInt f (lo + (k : Int)) w = sumRInt f lo w
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := sumRInt_shift_nat_pos f lo w M hsupp k (by omega)
    have h0 : f (lo + (k : Int)) = 0 := by
      by_cases h : f (lo + (k : Int)) = 0
      · exact h
      · exfalso; have := hsupp _ h; omega
    have hw : f (lo + (k : Int) + (w : Int)) = 0 := by
      by_cases h : f (lo + (k : Int) + (w : Int)) = 0
      · exact h
      · exfalso; have := hsupp _ h; omega
    have hwin := sumRInt_window f (lo + (k : Int)) w h0 hw
    have e : lo + (k : Int) + 1 = lo + ((k + 1 : Nat) : Int) := by omega
    rw [e] at hwin
    omega

/-- Shift by `-k` when `f` vanishes outside `[lo + M, lo + w - M)` and `k ≤ M`. -/
theorem sumRInt_shift_nat_neg (f : Int → Int) (lo : Int) (w M : Nat)
    (hsupp : ∀ y, f y ≠ 0 → lo + (M : Int) ≤ y ∧ y + (M : Int) < lo + (w : Int)) :
    ∀ k, k ≤ M → sumRInt f (lo - (k : Int)) w = sumRInt f lo w
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := sumRInt_shift_nat_neg f lo w M hsupp k (by omega)
    have h0 : f (lo - ((k + 1 : Nat) : Int)) = 0 := by
      by_cases h : f (lo - ((k + 1 : Nat) : Int)) = 0
      · exact h
      · exfalso; have := hsupp _ h; omega
    have hw : f (lo - ((k + 1 : Nat) : Int) + (w : Int)) = 0 := by
      by_cases h : f (lo - ((k + 1 : Nat) : Int) + (w : Int)) = 0
      · exact h
      · exfalso; have := hsupp _ h; omega
    have hwin := sumRInt_window f (lo - ((k + 1 : Nat) : Int)) w h0 hw
    have e : lo - ((k + 1 : Nat) : Int) + 1 = lo - (k : Int) := by omega
    rw [e] at hwin
    omega

/-- Arbitrary integer shift `d` with `-(M : Int) ≤ d ≤ (M : Int)`. -/
theorem sumRInt_shift_margin (f : Int → Int) (lo : Int) (w M : Nat) (d : Int)
    (hd : -(M : Int) ≤ d ∧ d ≤ (M : Int))
    (hsupp : ∀ y, f y ≠ 0 → lo + (M : Int) ≤ y ∧ y + (M : Int) < lo + (w : Int)) :
    sumRInt (fun z => f (z + d)) lo w = sumRInt f lo w := by
  rw [sumRInt_shift_int]
  by_cases hnonneg : 0 ≤ d
  · obtain ⟨k, hk⟩ : ∃ k : Nat, d = (k : Int) := ⟨d.toNat, by omega⟩
    rw [hk]
    exact sumRInt_shift_nat_pos f lo w M hsupp k (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : Nat, d = -(k : Int) := ⟨(-d).toNat, by omega⟩
    have e : lo + d = lo - (k : Int) := by omega
    rw [e]
    exact sumRInt_shift_nat_neg f lo w M hsupp k (by omega)

/-- Exact 1D residue split modulo ANY `b ≥ 1`. -/
theorem sumRInt_res (b : Nat) (f : Int → Int) (lo : Int) :
    ∀ w, sumRInt f ((b : Int) * lo) (b * w) =
      sumRangeInt b (fun r => sumRInt (fun z => f ((b : Int) * z + (r : Int))) lo w)
  | 0 => by simp [sumRInt, sumRangeInt_zero]
  | w + 1 => by
    have hmul : b * (w + 1) = b * w + b := Nat.mul_succ b w
    rw [hmul, sumRInt_add_width, sumRInt_res b f lo w, sumRInt_eq_sumRangeInt]
    rw [← sumRangeInt_add]
    apply sumRangeInt_congr
    intro r _
    simp only [sumRInt]
    have e : (b : Int) * lo + ((b * w : Nat) : Int) + (r : Int) = (b : Int) * (lo + (w : Int)) + (r : Int) := by
      have hcast : ((b * w : Nat) : Int) = (b : Int) * (w : Int) := by simp [Int.natCast_mul]
      rw [hcast, Int.mul_add]
    rw [e]

/-- 2D box sum over `[lo, lo + w)²`. -/
def cnt2D (F : Int → Int → Int) (lo : Int) (w : Nat) : Int :=
  sumRInt (fun z1 => sumRInt (fun z2 => F z1 z2) lo w) lo w

theorem cnt2D_congr (F G : Int → Int → Int) (lo : Int) (w : Nat) (h : ∀ a b, F a b = G a b) :
    cnt2D F lo w = cnt2D G lo w := by
  unfold cnt2D
  apply sumRInt_congr; intro a
  apply sumRInt_congr; intro b
  exact h a b

theorem cnt2D_add (F G : Int → Int → Int) (lo : Int) (w : Nat) :
    cnt2D (fun a b => F a b + G a b) lo w = cnt2D F lo w + cnt2D G lo w := by
  unfold cnt2D
  have h1 : ∀ a, sumRInt (fun b => F a b + G a b) lo w = sumRInt (fun b => F a b) lo w + sumRInt (fun b => G a b) lo w :=
    fun a => sumRInt_add _ _ lo w
  rw [sumRInt_congr _ _ lo h1 w, sumRInt_add]

theorem cnt2D_mul_left (c : Int) (F : Int → Int → Int) (lo : Int) (w : Nat) :
    cnt2D (fun a b => c * F a b) lo w = c * cnt2D F lo w := by
  unfold cnt2D
  have h1 : ∀ a, sumRInt (fun b => c * F a b) lo w = c * sumRInt (fun b => F a b) lo w :=
    fun a => sumRInt_mul_left c _ lo w
  rw [sumRInt_congr _ _ lo h1 w, sumRInt_mul_left]

theorem cnt2D_zero (lo : Int) (w : Nat) : cnt2D (fun _ _ => 0) lo w = 0 := by
  unfold cnt2D
  have h1 : ∀ a : Int, sumRInt (fun _ => 0) lo w = 0 := fun _ => sumRInt_zero lo w
  rw [sumRInt_congr _ _ lo h1 w, sumRInt_zero]

theorem cnt2D_sum_list {α : Type} (l : List α) (F : α → Int → Int → Int) (lo : Int) (w : Nat) :
    cnt2D (fun z1 z2 => (l.map (fun a => F a z1 z2)).sum) lo w =
      (l.map (fun a => cnt2D (F a) lo w)).sum := by
  induction l with
  | nil => simp [cnt2D_zero]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [cnt2D_add, ih]

theorem sumRInt_sumRangeInt (n : Nat) (F : Nat → Int → Int) (lo : Int) (w : Nat) :
    sumRInt (fun z => sumRangeInt n (fun r => F r z)) lo w =
      sumRangeInt n (fun r => sumRInt (F r) lo w) := by
  induction n with
  | zero => simp [sumRangeInt, sumRInt_zero]
  | succ n ih =>
    simp only [sumRangeInt]
    rw [sumRInt_add, ih]

/-- Exact 2D residue split modulo ANY `b ≥ 1`. -/
theorem cnt2D_res (b : Nat) (F : Int → Int → Int) (lo : Int) (w : Nat) :
    cnt2D F ((b : Int) * lo) (b * w) =
      sumRangeInt b (fun r1 => sumRangeInt b (fun r2 =>
        cnt2D (fun z1 z2 => F ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int))) lo w)) := by
  unfold cnt2D
  rw [sumRInt_res b _ lo w]
  apply sumRangeInt_congr
  intro r1 _
  have hinner : ∀ z1, sumRInt (fun y2 => F ((b : Int) * z1 + (r1 : Int)) y2) ((b : Int) * lo) (b * w) =
      sumRangeInt b (fun r2 => sumRInt (fun z2 => F ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int))) lo w) :=
    fun z1 => sumRInt_res b _ lo w
  rw [sumRInt_congr _ _ lo hinner w, sumRInt_sumRangeInt]

/-- Support of `X` strictly inside `[lo, lo + w)²` with margin `M` on all four sides. -/
def SuppMargin (X : Int → Int → Bool) (lo : Int) (w M : Nat) : Prop :=
  ∀ z1 z2, X z1 z2 = true →
    lo + (M : Int) ≤ z1 ∧ z1 + (M : Int) < lo + (w : Int) ∧
    lo + (M : Int) ≤ z2 ∧ z2 + (M : Int) < lo + (w : Int)

/-- Pattern occurrence indicator: `z + p ∈ X` for every `p ∈ S`. -/
def patAt (X : Int → Int → Bool) (S : List (Int × Int)) (z1 z2 : Int) : Bool :=
  S.all (fun p => X (z1 + p.1) (z2 + p.2))

/-- Count of occurrences of pattern `S` in `X` over box `[lo, lo + w)²`. -/
def cntPat (X : Int → Int → Bool) (S : List (Int × Int)) (lo : Int) (w : Nat) : Int :=
  cnt2D (fun z1 z2 => if patAt X S z1 z2 then 1 else 0) lo w

theorem cntPat_nonneg (X : Int → Int → Bool) (S : List (Int × Int)) (lo : Int) (w : Nat) :
    0 ≤ cntPat X S lo w := by
  unfold cntPat cnt2D
  apply sumRInt_nonneg; intro z1
  apply sumRInt_nonneg; intro z2
  dsimp only
  cases patAt X S z1 z2 <;> omega

theorem cntPat_le_singleton (X : Int → Int → Bool) (S : List (Int × Int)) (h0 : (0, 0) ∈ S)
    (lo : Int) (w : Nat) :
    cntPat X S lo w ≤ cntPat X [(0, 0)] lo w := by
  unfold cntPat cnt2D
  apply sumRInt_le; intro z1
  apply sumRInt_le; intro z2
  dsimp only
  cases h : patAt X S z1 z2
  · cases patAt X [(0, 0)] z1 z2 <;> simp
  · have hx : X z1 z2 = true := by
      have := (List.all_eq_true.mp h) (0, 0) h0
      simpa using this
    simp [patAt, hx]

theorem patAt_congr_mem (X : Int → Int → Bool) (S1 S2 : List (Int × Int))
    (h : ∀ p, p ∈ S1 ↔ p ∈ S2) (z1 z2 : Int) :
    patAt X S1 z1 z2 = patAt X S2 z1 z2 := by
  apply Bool.eq_iff_iff.mpr
  simp only [patAt, List.all_eq_true]
  constructor
  · intro h1 p hp; exact h1 p ((h p).mpr hp)
  · intro h2 p hp; exact h2 p ((h p).mp hp)

theorem cntPat_congr_mem (X : Int → Int → Bool) (S1 S2 : List (Int × Int))
    (h : ∀ p, p ∈ S1 ↔ p ∈ S2) (lo : Int) (w : Nat) :
    cntPat X S1 lo w = cntPat X S2 lo w := by
  apply cnt2D_congr; intro z1 z2
  rw [patAt_congr_mem X S1 S2 h z1 z2]

/-- **2D Translation Invariance:** If `X` has margin `M`, `(0, 0) ∈ S`, and `|dx|, |dy| ≤ M`,
    then shifting every offset in `S` by `(dx, dy)` leaves `cntPat` unchanged. -/
theorem cntPat_shift (X : Int → Int → Bool) (S : List (Int × Int)) (lo : Int) (w M : Nat)
    (dx dy : Int) (hsupp : SuppMargin X lo w M) (h0 : (0, 0) ∈ S)
    (hdx : -(M : Int) ≤ dx ∧ dx ≤ (M : Int)) (hdy : -(M : Int) ≤ dy ∧ dy ≤ (M : Int)) :
    cntPat X (S.map (fun p => (p.1 + dx, p.2 + dy))) lo w = cntPat X S lo w := by
  have hpat_eq : ∀ z1 z2, patAt X (S.map (fun p => (p.1 + dx, p.2 + dy))) z1 z2 =
      patAt X S (z1 + dx) (z2 + dy) := by
    intro z1 z2
    simp only [patAt, List.all_map]
    congr 1; funext p
    dsimp only [Function.comp_def]
    have e1 : z1 + (p.1 + dx) = (z1 + dx) + p.1 := by omega
    have e2 : z2 + (p.2 + dy) = (z2 + dy) + p.2 := by omega
    rw [e1, e2]
  unfold cntPat cnt2D
  have hstep1 : ∀ z1, sumRInt (fun z2 => if patAt X (S.map (fun p => (p.1 + dx, p.2 + dy))) z1 z2 then 1 else 0) lo w =
      sumRInt (fun z2 => if patAt X S (z1 + dx) z2 then 1 else 0) lo w := by
    intro z1
    rw [sumRInt_congr _ (fun z2 => if patAt X S (z1 + dx) (z2 + dy) then 1 else 0) lo (fun z2 => by rw [hpat_eq]) w]
    apply sumRInt_shift_margin (fun u2 => if patAt X S (z1 + dx) u2 then 1 else 0) lo w M dy hdy
    intro u2 hu2
    have hp : patAt X S (z1 + dx) u2 = true := by
      cases h : patAt X S (z1 + dx) u2
      · simp [h] at hu2
      · rfl
    have hx : X (z1 + dx + 0) (u2 + 0) = true := (List.all_eq_true.mp hp) (0, 0) h0
    simp only [Int.add_zero] at hx
    have hs := hsupp (z1 + dx) u2 hx
    exact ⟨hs.2.2.1, hs.2.2.2⟩
  rw [sumRInt_congr _ _ lo hstep1 w]
  apply sumRInt_shift_margin (fun u1 => sumRInt (fun z2 => if patAt X S u1 z2 then 1 else 0) lo w) lo w M dx hdx
  intro u1 hu1
  have hex : ∃ z2, patAt X S u1 z2 = true := Classical.byContradiction fun hno => by
    have hall : ∀ z2, (if patAt X S u1 z2 then (1 : Int) else 0) = 0 := by
      intro z2
      cases h : patAt X S u1 z2
      · rfl
      · exfalso; exact hno ⟨z2, h⟩
    rw [sumRInt_congr _ (fun _ => 0) lo hall w, sumRInt_zero] at hu1
    exact hu1 rfl
  obtain ⟨z2, hz2⟩ := hex
  have hx : X (u1 + 0) (z2 + 0) = true := (List.all_eq_true.mp hz2) (0, 0) h0
  simp only [Int.add_zero] at hx
  have hs := hsupp u1 z2 hx
  exact ⟨hs.1, hs.2.1⟩

/-! ## 2. Universal Inclusion–Exclusion CNF Expansion & Certified Automaton Verifier (`METH-106 ✓`) -/

def b2i (b : Bool) : Int := if b then 1 else 0

theorem b2i_and (p q : Bool) : b2i (p && q) = b2i p * b2i q := by
  cases p <;> cases q <;> rfl

theorem b2i_or (p q : Bool) : b2i (p || q) = b2i p + b2i q - b2i p * b2i q := by
  cases p <;> cases q <;> rfl

/-- Exact signed list of all nonempty subsets of `l`, with sign `(-1)^(|W| + 1)`. -/
def nonemptySubsetsSigned {α : Type} : List α → List (Int × List α)
  | [] => []
  | a :: as =>
    let sub := nonemptySubsetsSigned as
    (1, [a]) :: (sub ++ sub.map (fun x => (-x.1, a :: x.2)))

theorem list_sum_append_int (l1 l2 : List Int) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a as ih => simp [ih]; omega

theorem list_sum_mul_left_int (c : Int) (l : List Int) : (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Int.mul_add]

theorem list_sum_flatMap_int {α : Type} (l : List α) (f : α → List Int) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]

/-- Pointwise inclusion–exclusion identity for a single disjunction `l.any P`. -/
theorem any_eq_nonemptySubsetsSigned {α : Type} (P : α → Bool) :
    ∀ l : List α,
      b2i (l.any P) =
      ((nonemptySubsetsSigned l).map (fun x => x.1 * b2i (x.2.all P))).sum
  | [] => by simp [nonemptySubsetsSigned, b2i]
  | a :: as => by
    have ih := any_eq_nonemptySubsetsSigned P as
    simp only [nonemptySubsetsSigned, List.map_cons, List.sum_cons, List.map_append,
      list_sum_append_int, List.map_map, Function.comp_def, List.all_cons, List.all_nil, Bool.and_true]
    have hmap : ((nonemptySubsetsSigned as).map (fun x => -x.1 * b2i (P a && x.2.all P))).sum =
        -(b2i (P a)) * ((nonemptySubsetsSigned as).map (fun x => x.1 * b2i (x.2.all P))).sum := by
      rw [← list_sum_mul_left_int, List.map_map]
      congr 1; apply List.map_congr_left
      intro x _
      dsimp only [Function.comp_def]
      rw [b2i_and]
      cases P a <;> cases x.2.all P <;> simp [b2i]
    rw [hmap, ← ih]
    simp only [List.any_cons, b2i_or]
    rw [Int.neg_mul]
    omega

/-- CNF evaluation: `∀ cl ∈ clauses, ∃ v ∈ cl, X (z1 + v.1) (z2 + v.2)`. -/
def evalCNF (X : Int → Int → Bool) (z1 z2 : Int) (clauses : List (List (Int × Int))) : Bool :=
  clauses.all (fun cl => cl.any (fun v => X (z1 + v.1) (z2 + v.2)))

/-- Exact formal expansion of a CNF into signed conjunctions `∑ (sg, V)`. -/
def expandCNF : List (List (Int × Int)) → List (Int × List (Int × Int))
  | [] => [(1, [])]
  | cl :: rest =>
    (nonemptySubsetsSigned cl).flatMap (fun x =>
      (expandCNF rest).map (fun y => (x.1 * y.1, x.2 ++ y.2)))

/-- Every pattern `V` produced by `expandCNF` on a nonempty clause list is nonempty. -/
theorem expandCNF_nonempty_of_cons (cl : List (Int × Int)) (rest : List (List (Int × Int))) :
    ∀ x ∈ expandCNF (cl :: rest), x.2 ≠ [] := by
  intro x hx
  simp only [expandCNF, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨u, hu, v, _, rfl⟩ := hx
  have hne : ∀ (l : List (Int × Int)) (u : Int × List (Int × Int)), u ∈ nonemptySubsetsSigned l → u.2 ≠ [] := by
    intro l
    induction l with
    | nil => intro u hu; simp [nonemptySubsetsSigned] at hu
    | cons a as ih =>
      intro u hu
      simp only [nonemptySubsetsSigned, List.mem_cons, List.mem_append, List.mem_map] at hu
      rcases hu with rfl | hu | ⟨w, _, rfl⟩
      · simp
      · exact ih u hu
      · simp
  have := hne cl u hu
  intro heq
  exact this (List.append_eq_nil_iff.mp heq).1

/-- **Exact Pointwise CNF Inclusion–Exclusion Theorem.** -/
theorem evalCNF_eq_expandCNF (X : Int → Int → Bool) (z1 z2 : Int) :
    ∀ clauses : List (List (Int × Int)),
      b2i (evalCNF X z1 z2 clauses) =
      ((expandCNF clauses).map (fun x => x.1 * b2i (patAt X x.2 z1 z2))).sum
  | [] => by simp [evalCNF, expandCNF, patAt, b2i]
  | cl :: rest => by
    have ih := evalCNF_eq_expandCNF X z1 z2 rest
    have hcl := any_eq_nonemptySubsetsSigned (fun v : Int × Int => X (z1 + v.1) (z2 + v.2)) cl
    have hprod : b2i (evalCNF X z1 z2 (cl :: rest)) =
        b2i (cl.any (fun v => X (z1 + v.1) (z2 + v.2))) * b2i (evalCNF X z1 z2 rest) := by
      simp only [evalCNF, List.all_cons, b2i_and]
    rw [hprod, hcl, ih]
    simp only [expandCNF, List.map_flatMap, list_sum_flatMap_int]
    have hdist : ∀ (l : List (Int × List (Int × Int))) (S : Int),
        (l.map (fun x => x.1 * b2i (x.2.all (fun v => X (z1 + v.1) (z2 + v.2))))).sum * S =
        (l.map (fun x => (x.1 * b2i (x.2.all (fun v => X (z1 + v.1) (z2 + v.2)))) * S)).sum := by
      intro l S
      induction l with
      | nil => simp
      | cons a as ihl => simp [Int.add_mul, ihl]
    rw [hdist]
    congr 1; apply List.map_congr_left
    intro x _
    rw [← list_sum_mul_left_int, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro y _
    dsimp only [Function.comp_def]
    simp only [patAt, List.all_append, b2i_and]
    cases x.2.all (fun v => X (z1 + v.1) (z2 + v.2)) <;>
      cases y.2.all (fun v => X (z1 + v.1) (z2 + v.2)) <;>
      simp [b2i]

/-! ### 2.1 Planar Step Operator `stepD b D X` & Residue Table -/

/-- Exact planar digit-expansion step `D + b · X` using Euclidean division `ediv`/`emod`. -/
def stepD (b : Nat) (D : List (Int × Int)) (X : Int → Int → Bool) (y1 y2 : Int) : Bool :=
  D.any (fun d =>
    decide ((y1 - d.1) % (b : Int) = 0) &&
    decide ((y2 - d.2) % (b : Int) = 0) &&
    X ((y1 - d.1) / (b : Int)) ((y2 - d.2) / (b : Int)))

/-- Shifts `t` in residue class `(r1, r2) mod b`: `d = (r1, r2) + b * t` with `d ∈ D`. -/
def shiftsFor (b : Nat) (D : List (Int × Int)) (r1 r2 : Int) : List (Int × Int) :=
  (D.filter (fun d => decide (d.1 % (b : Int) = r1) && decide (d.2 % (b : Int) = r2))).map
    (fun d => ((d.1 - r1) / (b : Int), (d.2 - r2) / (b : Int)))

private theorem coord_mod_shift (b : Int) (hb : 0 < b) (z r d : Int)
    (hr : 0 ≤ r ∧ r < b) (hm : (b * z + r - d) % b = 0) :
    d % b = r ∧ b * z + r - d = b * (z - (d - r) / b) := by
  have h1 : (b * z + r - d) % b = (r - d) % b := by
    have e : b * z + r - d = (r - d) + b * z := by omega
    rw [e, Int.add_mul_emod_self_left]
  rw [h1] at hm
  have hd_rng : 0 ≤ d % b ∧ d % b < b := ⟨Int.emod_nonneg d (by omega), Int.emod_lt_of_pos d hb⟩
  have hmod : (r - d % b) % b = 0 := by
    have e1 : r - d = (r - d % b) + b * (-(d / b)) := by
      have hdm := Int.mul_ediv_add_emod d b
      have hneg : b * (-(d / b)) = -(b * (d / b)) := Int.mul_neg b (d / b)
      omega
    rw [e1, Int.add_mul_emod_self_left] at hm
    exact hm
  have hd_eq : d % b = r := by
    by_cases hle : d % b ≤ r
    · have := Int.emod_eq_of_lt (a := r - d % b) (b := b) (by omega) (by omega); omega
    · have hadd := Int.add_emod_right (r - d % b) b
      have hlt2 := Int.emod_eq_of_lt (a := r - d % b + b) (b := b) (by omega) (by omega)
      omega
  have hm0 : (d - r) % b = 0 := by
    have hdm := Int.mul_ediv_add_emod d b
    have e : d - r = 0 + b * (d / b) := by omega
    rw [e, Int.add_mul_emod_self_left]; simp
  have hrem := Int.mul_ediv_add_emod (d - r) b
  refine ⟨hd_eq, ?_⟩
  rw [Int.mul_sub]; omega

theorem stepD_res (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int)) (X : Int → Int → Bool)
    (r1 r2 : Int) (hr1 : 0 ≤ r1 ∧ r1 < (b : Int)) (hr2 : 0 ≤ r2 ∧ r2 < (b : Int)) (z1 z2 : Int) :
    stepD b D X ((b : Int) * z1 + r1) ((b : Int) * z2 + r2) =
      (shiftsFor b D r1 r2).any (fun t => X (z1 - t.1) (z2 - t.2)) := by
  have hb_pos : (0 : Int) < (b : Int) := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [stepD, shiftsFor, List.any_eq_true, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd, ⟨hm1, hm2⟩, hx⟩
    have ⟨hmod1, hq1⟩ := coord_mod_shift (b : Int) hb_pos z1 r1 d.1 hr1 hm1
    have ⟨hmod2, hq2⟩ := coord_mod_shift (b : Int) hb_pos z2 r2 d.2 hr2 hm2
    refine ⟨((d.1 - r1) / (b : Int), (d.2 - r2) / (b : Int)), ⟨d, ⟨hd, hmod1, hmod2⟩, rfl⟩, ?_⟩
    rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)] at hx
    exact hx
  · rintro ⟨t, ⟨d, ⟨hd, hm1, hm2⟩, rfl⟩, hx⟩
    have hd1 : d.1 - r1 = (b : Int) * ((d.1 - r1) / (b : Int)) := by
      have h1 := Int.mul_ediv_add_emod d.1 (b : Int)
      have h2 := Int.mul_ediv_add_emod (d.1 - r1) (b : Int)
      have hm0 : (d.1 - r1) % (b : Int) = 0 := by
        have e : d.1 - r1 = 0 + (b : Int) * (d.1 / (b : Int)) := by omega
        rw [e, Int.add_mul_emod_self_left]; simp
      omega
    have hd2 : d.2 - r2 = (b : Int) * ((d.2 - r2) / (b : Int)) := by
      have h1 := Int.mul_ediv_add_emod d.2 (b : Int)
      have h2 := Int.mul_ediv_add_emod (d.2 - r2) (b : Int)
      have hm0 : (d.2 - r2) % (b : Int) = 0 := by
        have e : d.2 - r2 = 0 + (b : Int) * (d.2 / (b : Int)) := by omega
        rw [e, Int.add_mul_emod_self_left]; simp
      omega
    have hq1 : (b : Int) * z1 + r1 - d.1 = (b : Int) * (z1 - (d.1 - r1) / (b : Int)) := by
      rw [Int.mul_sub]; omega
    have hq2 : (b : Int) * z2 + r2 - d.2 = (b : Int) * (z2 - (d.2 - r2) / (b : Int)) := by
      rw [Int.mul_sub]; omega
    refine ⟨d, hd, ⟨?_, ?_⟩, ?_⟩
    · rw [hq1]; exact Int.mul_emod_right _ _
    · rw [hq2]; exact Int.mul_emod_right _ _
    · rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
      exact hx

/-- Support preservation under `stepD`: if `∀ d ∈ D, |d.1|, |d.2| ≤ B_d` and `(b - 1) * M ≥ B_d`,
    then `SuppMargin X lo w M → SuppMargin (stepD b D X) (b * lo) (b * w) M`. -/
theorem suppMargin_stepD (b M B_d : Nat) (hb : 1 ≤ b) (hmargin : B_d ≤ (b - 1) * M)
    (D : List (Int × Int))
    (hD : ∀ d ∈ D, -(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧ -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int))
    (X : Int → Int → Bool) (lo : Int) (w : Nat) (hX : SuppMargin X lo w M) :
    SuppMargin (stepD b D X) ((b : Int) * lo) (b * w) M := by
  intro y1 y2 hy
  simp only [stepD, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨d, hd, ⟨hm1, hm2⟩, hx⟩ := hy
  have hdb := hD d hd
  have hxs := hX _ _ hx
  have hy1_eq : y1 = d.1 + (b : Int) * ((y1 - d.1) / (b : Int)) := by
    have := Int.mul_ediv_add_emod (y1 - d.1) (b : Int); omega
  have hy2_eq : y2 = d.2 + (b : Int) * ((y2 - d.2) / (b : Int)) := by
    have := Int.mul_ediv_add_emod (y2 - d.2) (b : Int); omega
  have hbw : ((b * w : Nat) : Int) = (b : Int) * (w : Int) := by simp [Int.natCast_mul]
  have hbm_int : (B_d : Int) ≤ (b : Int) * (M : Int) - (M : Int) := by
    have hsub : (b - 1) * M = b * M - M := by rw [Nat.sub_mul, Nat.one_mul]
    have hle : M ≤ b * M := Nat.le_mul_of_pos_left M (by omega)
    have hcast : ((b * M : Nat) : Int) = (b : Int) * (M : Int) := by simp [Int.natCast_mul]
    omega
  have hmul_lo1 : (b : Int) * (lo + (M : Int)) ≤ (b : Int) * ((y1 - d.1) / (b : Int)) :=
    Int.mul_le_mul_of_nonneg_left hxs.1 (by omega)
  have hmul_hi1 : (b : Int) * (((y1 - d.1) / (b : Int) + (M : Int)) + 1) ≤ (b : Int) * (lo + (w : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hmul_lo2 : (b : Int) * (lo + (M : Int)) ≤ (b : Int) * ((y2 - d.2) / (b : Int)) :=
    Int.mul_le_mul_of_nonneg_left hxs.2.2.1 (by omega)
  have hmul_hi2 : (b : Int) * (((y2 - d.2) / (b : Int) + (M : Int)) + 1) ≤ (b : Int) * (lo + (w : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add] at hmul_lo1 hmul_lo2
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one] at hmul_hi1 hmul_hi2
  rw [hbw]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### 2.2 Canonical Pattern Normalization (`dedupSort` + Lexicographic Shift) -/

def lexLt (p q : Int × Int) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 < q.2))

def insertUnique (p : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [p]
  | q :: qs =>
    if p == q then q :: qs
    else if lexLt p q then p :: q :: qs
    else q :: insertUnique p qs

def dedupSort : List (Int × Int) → List (Int × Int)
  | [] => []
  | p :: ps => insertUnique p (dedupSort ps)

theorem mem_insertUnique (p q : Int × Int) :
    ∀ l : List (Int × Int), q ∈ insertUnique p l ↔ q = p ∨ q ∈ l
  | [] => by simp [insertUnique]
  | a :: as => by
    unfold insertUnique
    by_cases hpa : (p == a) = true
    · have hp_eq : p = a := beq_iff_eq.mp hpa
      simp [hp_eq]
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : lexLt p a = true
      · simp [hlt]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insertUnique p q as]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem mem_dedupSort (q : Int × Int) : ∀ l : List (Int × Int), q ∈ dedupSort l ↔ q ∈ l
  | [] => by simp [dedupSort]
  | p :: ps => by
    simp only [dedupSort, mem_insertUnique, mem_dedupSort q ps, List.mem_cons]

theorem dedupSort_ne_nil {l : List (Int × Int)} (hl : l ≠ []) : dedupSort l ≠ [] := by
  intro heq
  cases l with
  | nil => exact hl rfl
  | cons a as =>
    have hmem : a ∈ dedupSort (a :: as) := (mem_dedupSort a (a :: as)).mpr (List.mem_cons_self ..)
    rw [heq] at hmem
    simp at hmem

/-- Normalize a nonempty pattern `V` into `(shift, V_norm)` with `(0, 0) ∈ V_norm`. -/
def normPat (V : List (Int × Int)) : (Int × Int) × List (Int × Int) :=
  match dedupSort V with
  | [] => ((0, 0), [])
  | m0 :: rest => (m0, (m0 :: rest).map (fun p => (p.1 - m0.1, p.2 - m0.2)))

theorem normPat_spec (X : Int → Int → Bool) (V : List (Int × Int)) (hV : V ≠ [])
    (lo : Int) (w M : Nat) (hsupp : SuppMargin X lo w M)
    (hsh : let m0 := (normPat V).1; -(M : Int) ≤ m0.1 ∧ m0.1 ≤ (M : Int) ∧ -(M : Int) ≤ m0.2 ∧ m0.2 ≤ (M : Int)) :
    cntPat X V lo w = cntPat X (normPat V).2 lo w := by
  have hne := dedupSort_ne_nil hV
  unfold normPat at hsh ⊢
  cases hds : dedupSort V with
  | nil => exact absurd hds hne
  | cons m0 rest =>
    simp only [hds] at hsh ⊢
    let Vnorm := (m0 :: rest).map (fun p => (p.1 - m0.1, p.2 - m0.2))
    have h0_mem : (0, 0) ∈ Vnorm := by
      simp only [Vnorm, List.map_cons, List.mem_cons]
      left; simp
    have hback : Vnorm.map (fun p => (p.1 + m0.1, p.2 + m0.2)) = m0 :: rest := by
      simp only [Vnorm, List.map_map, Function.comp_def]
      have hfid : (fun p : Int × Int => (p.1 - m0.1 + m0.1, p.2 - m0.2 + m0.2)) = id := by
        funext p; cases p; simp
      rw [hfid, List.map_id]
    have hmem : ∀ p, p ∈ V ↔ p ∈ m0 :: rest := by
      intro p; rw [← hds]; exact (mem_dedupSort p V).symm
    have hshift := cntPat_shift X Vnorm lo w M m0.1 m0.2 hsupp h0_mem ⟨hsh.1, hsh.2.1⟩ ⟨hsh.2.2.1, hsh.2.2.2⟩
    rw [hback] at hshift
    rw [cntPat_congr_mem X V (m0 :: rest) hmem lo w]
    exact hshift

/-! ### 2.3 Pure Computable Automaton Verifier & Universal Soundness Theorem -/

/-- Find index of `pat` in `states`. -/
def findStateIdx (states : List (List (Int × Int))) (pat : List (Int × Int)) : Option Nat :=
  let rec go : Nat → List (List (Int × Int)) → Option Nat
    | _, [] => none
    | idx, s :: ss => if s == pat then some idx else go (idx + 1) ss
  go 0 states

theorem findStateIdx_go_sound (pat : List (Int × Int)) :
    ∀ (idx : Nat) (ss : List (List (Int × Int))) (j : Nat),
      findStateIdx.go pat idx ss = some j →
      idx ≤ j ∧ j - idx < ss.length ∧ ss[j - idx]? = some pat
  | _, [], _, h => by simp [findStateIdx.go] at h
  | idx, s :: ss, j, h => by
    unfold findStateIdx.go at h
    by_cases heq : (s == pat) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hsp : s = pat := beq_iff_eq.mp heq
      simp [hsp]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      have ih := findStateIdx_go_sound pat (idx + 1) ss j h
      have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub]; simpa using ih.2.2

theorem findStateIdx_sound (states : List (List (Int × Int))) (pat : List (Int × Int)) (j : Nat)
    (h : findStateIdx states pat = some j) :
    j < states.length ∧ states[j]? = some pat := by
  have hgo := findStateIdx_go_sound pat 0 states j h
  simpa using hgo.2

/-- Add `delta` to position `j` of an `Int` list. -/
def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | a :: as, 0, d => (a + d) :: as
  | a :: as, j + 1, d => a :: addAt as j d

/-- Inner product `∑_j acc[j] * vals[j]`. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, v :: vs => a * v + dotInt as vs

theorem dotInt_zero_left (vals : List Int) : ∀ n, dotInt (List.replicate n (0 : Int)) vals = 0 := by
  intro n
  induction n generalizing vals with
  | zero => simp [dotInt]
  | succ n ih =>
    cases vals with
    | nil => simp [dotInt]
    | cons v vs => simp [List.replicate_succ, dotInt, ih]

theorem dotInt_addAt (acc vals : List Int) (j : Nat) (d : Int) (v : Int)
    (hj : j < acc.length) (hv : vals[j]? = some v) :
    dotInt (addAt acc j d) vals = dotInt acc vals + d * v := by
  induction acc generalizing vals j with
  | nil => simp at hj
  | cons a as ih =>
    cases vals with
    | nil => simp at hv
    | cons w ws =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [addAt, dotInt]
        rw [Int.add_mul]; omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hv
        simp only [List.length_cons] at hj
        simp only [addAt, dotInt]
        rw [ih ws j' (by omega) hv]; omega

theorem addAt_length (acc : List Int) (j : Nat) (d : Int) : (addAt acc j d).length = acc.length := by
  induction acc generalizing j with
  | nil => simp [addAt]
  | cons a as ih =>
    cases j with
    | zero => simp [addAt]
    | succ j' => simp [addAt, ih]

/-- Build CNF clauses for pattern `S` at residue `(r1, r2)` from precomputed residue shift function `resT`. -/
def clausesAt (b : Nat) (resT : Nat → Nat → List (Int × Int)) (S : List (Int × Int)) (r1 r2 : Nat) :
    List (List (Int × Int)) :=
  S.map (fun s =>
    let q1 : Int := (r1 : Int) + s.1
    let q2 : Int := (r2 : Int) + s.2
    let nr1 : Nat := (q1 % (b : Int)).toNat
    let nr2 : Nat := (q2 % (b : Int)).toNat
    let w1 : Int := q1 / (b : Int)
    let w2 : Int := q2 / (b : Int)
    (resT nr1 nr2).map (fun t => (w1 - t.1, w2 - t.2)))

/-- Accumulate a list of signed patterns `(sg, V)` into state-coefficient vector `acc`. -/
def accumTerms (states : List (List (Int × Int))) (M : Nat) :
    List (Int × List (Int × Int)) → List Int → Option (List Int)
  | [], acc => some acc
  | (sg, V) :: rest, acc =>
    let np := normPat V
    let m0 := np.1
    if decide (-(M : Int) ≤ m0.1) && decide (m0.1 ≤ (M : Int)) &&
       decide (-(M : Int) ≤ m0.2) && decide (m0.2 ≤ (M : Int)) then
      match findStateIdx states np.2 with
      | none => none
      | some j => accumTerms states M rest (addAt acc j sg)
    else none

theorem accumTerms_sound (X : Int → Int → Bool) (lo : Int) (w M : Nat) (hsupp : SuppMargin X lo w M)
    (states : List (List (Int × Int)))
    (terms : List (Int × List (Int × Int)))
    (hne : ∀ x ∈ terms, x.2 ≠ [])
    (acc accFinal : List Int) (hlen : acc.length = states.length)
    (hacc : accumTerms states M terms acc = some accFinal) :
    accFinal.length = states.length ∧
    dotInt accFinal (states.map (fun S => cntPat X S lo w)) =
      dotInt acc (states.map (fun S => cntPat X S lo w)) +
      (terms.map (fun x => x.1 * cntPat X x.2 lo w)).sum := by
  induction terms generalizing acc with
  | nil =>
    simp only [accumTerms, Option.some.injEq] at hacc
    subst hacc; simp [hlen]
  | cons term rest ih =>
    rcases term with ⟨sg, V⟩
    simp only [accumTerms] at hacc
    split at hacc
    · rename_i hbox
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
      cases hfind : findStateIdx states (normPat V).2 with
      | none => rw [hfind] at hacc; simp at hacc
      | some j =>
        rw [hfind] at hacc
        have ⟨hj_lt, hj_eq⟩ := findStateIdx_sound states (normPat V).2 j hfind
        have hV_ne : V ≠ [] := hne (sg, V) (List.mem_cons_self ..)
        have hnorm := normPat_spec X V hV_ne lo w M hsupp ⟨hbox.1.1.1, hbox.1.1.2, hbox.1.2, hbox.2⟩
        have ih_res := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
          (addAt acc j sg) (by rw [addAt_length, hlen]) hacc
        have hval_j : (states.map (fun S => cntPat X S lo w))[j]? = some (cntPat X (normPat V).2 lo w) := by
          rw [List.getElem?_map, hj_eq]; rfl
        have hdot := dotInt_addAt acc (states.map (fun S => cntPat X S lo w)) j sg
          (cntPat X (normPat V).2 lo w) (by omega) hval_j
        refine ⟨ih_res.1, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        rw [ih_res.2, hdot, hnorm]; omega
    · simp at hacc

/-- Accumulate all residues `(r1, r2) ∈ [0, b)²` for a single pattern `S`. -/
def accumRow (b : Nat) (resT : Nat → Nat → List (Int × Int))
    (states : List (List (Int × Int))) (M : Nat) (S : List (Int × Int)) : Option (List Int) :=
  let rec go2 (r1 : Nat) : Nat → List Int → Option (List Int)
    | 0, acc => some acc
    | r2 + 1, acc =>
      match go2 r1 r2 acc with
      | none => none
      | some acc1 =>
        let cl := clausesAt b resT S r1 r2
        if cl.any List.isEmpty then some acc1
        else accumTerms states M (expandCNF cl) acc1
  let rec go1 : Nat → List Int → Option (List Int)
    | 0, acc => some acc
    | r1 + 1, acc =>
      match go1 r1 acc with
      | none => none
      | some acc1 => go2 r1 b acc1
  go1 b (List.replicate states.length 0)

theorem patAt_stepD_eq_evalCNF (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int))
    (resT : Nat → Nat → List (Int × Int))
    (hresT : ∀ r1 r2 : Nat, r1 < b → r2 < b → resT r1 r2 = shiftsFor b D (r1 : Int) (r2 : Int))
    (X : Int → Int → Bool) (S : List (Int × Int)) (r1 r2 : Nat) (z1 z2 : Int) :
    patAt (stepD b D X) S ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int)) =
      evalCNF X z1 z2 (clausesAt b resT S r1 r2) := by
  have hb_pos : (0 : Int) < (b : Int) := by omega
  simp only [patAt, evalCNF, clausesAt, List.all_map]
  congr 1; funext s
  let q1 : Int := (r1 : Int) + s.1
  let q2 : Int := (r2 : Int) + s.2
  have hnr1_lt : (q1 % (b : Int)).toNat < b := by
    have h1 := Int.emod_nonneg q1 (by omega : (b : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos q1 hb_pos
    omega
  have hnr2_lt : (q2 % (b : Int)).toNat < b := by
    have h1 := Int.emod_nonneg q2 (by omega : (b : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos q2 hb_pos
    omega
  have hnr1_cast : (((q1 % (b : Int)).toNat : Nat) : Int) = q1 % (b : Int) := by
    have := Int.emod_nonneg q1 (by omega : (b : Int) ≠ 0); omega
  have hnr2_cast : (((q2 % (b : Int)).toNat : Nat) : Int) = q2 % (b : Int) := by
    have := Int.emod_nonneg q2 (by omega : (b : Int) ≠ 0); omega
  have hdecomp1 : (b : Int) * z1 + (r1 : Int) + s.1 =
      (b : Int) * (z1 + q1 / (b : Int)) + (((q1 % (b : Int)).toNat : Nat) : Int) := by
    rw [hnr1_cast, Int.mul_add]
    have := Int.mul_ediv_add_emod q1 (b : Int)
    dsimp [q1] at *; omega
  have hdecomp2 : (b : Int) * z2 + (r2 : Int) + s.2 =
      (b : Int) * (z2 + q2 / (b : Int)) + (((q2 % (b : Int)).toNat : Nat) : Int) := by
    rw [hnr2_cast, Int.mul_add]
    have := Int.mul_ediv_add_emod q2 (b : Int)
    dsimp [q2] at *; omega
  dsimp only [Function.comp_def]
  rw [hdecomp1, hdecomp2,
      stepD_res b hb D X _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
      ← hresT _ _ hnr1_lt hnr2_lt, List.any_map]
  congr 1; funext t
  dsimp only [Function.comp_def]
  have e1 : z1 + q1 / (b : Int) - t.1 = z1 + (q1 / (b : Int) - t.1) := by omega
  have e2 : z2 + q2 / (b : Int) - t.2 = z2 + (q2 / (b : Int) - t.2) := by omega
  rw [e1, e2]

theorem evalCNF_false_of_any_isEmpty (X : Int → Int → Bool) (z1 z2 : Int)
    (cl : List (List (Int × Int))) (hemp : cl.any List.isEmpty = true) :
    evalCNF X z1 z2 cl = false := by
  simp only [List.any_eq_true] at hemp
  obtain ⟨c, hc_mem, hc_emp⟩ := hemp
  cases c with
  | nil =>
    cases h : evalCNF X z1 z2 cl
    · rfl
    · have := (List.all_eq_true.mp h) [] hc_mem; simp at this
  | cons _ _ => simp [List.isEmpty] at hc_emp

theorem accumRow_go2_sound (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int))
    (resT : Nat → Nat → List (Int × Int))
    (hresT : ∀ r1 r2 : Nat, r1 < b → r2 < b → resT r1 r2 = shiftsFor b D (r1 : Int) (r2 : Int))
    (X : Int → Int → Bool) (lo : Int) (w M : Nat) (hsupp : SuppMargin X lo w M)
    (states : List (List (Int × Int))) (S : List (Int × Int)) (hS_ne : S ≠ [])
    (r1 : Nat) :
    ∀ (k : Nat) (acc accFinal : List Int), acc.length = states.length →
      accumRow.go2 b resT states M S r1 k acc = some accFinal →
      accFinal.length = states.length ∧
      dotInt accFinal (states.map (fun T => cntPat X T lo w)) =
        dotInt acc (states.map (fun T => cntPat X T lo w)) +
        sumRangeInt k (fun r2 =>
          cnt2D (fun z1 z2 => if patAt (stepD b D X) S ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int)) then 1 else 0) lo w)
  | 0, acc, accFinal, hlen, hgo => by
    simp only [accumRow.go2, Option.some.injEq] at hgo
    subst hgo; simp [hlen, sumRangeInt]
  | k + 1, acc, accFinal, hlen, hgo => by
    simp only [accumRow.go2] at hgo
    cases hprev : accumRow.go2 b resT states M S r1 k acc with
    | none => rw [hprev] at hgo; simp at hgo
    | some acc1 =>
      rw [hprev] at hgo
      have ih := accumRow_go2_sound b hb D resT hresT X lo w M hsupp states S hS_ne r1 k acc acc1 hlen hprev
      have hcnt_eq : cnt2D (fun z1 z2 => if patAt (stepD b D X) S ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (k : Int)) then 1 else 0) lo w =
          cnt2D (fun z1 z2 => if evalCNF X z1 z2 (clausesAt b resT S r1 k) then 1 else 0) lo w := by
        apply cnt2D_congr; intro z1 z2
        rw [patAt_stepD_eq_evalCNF b hb D resT hresT X S r1 k z1 z2]
      by_cases hemp : (clausesAt b resT S r1 k).any List.isEmpty = true
      · simp only [hemp, ↓reduceIte, Option.some.injEq] at hgo
        subst hgo
        have hzero : cnt2D (fun z1 z2 => if evalCNF X z1 z2 (clausesAt b resT S r1 k) then 1 else 0) lo w = 0 := by
          rw [cnt2D_congr _ (fun _ _ => 0) lo w (fun z1 z2 => by rw [evalCNF_false_of_any_isEmpty _ _ _ _ hemp]; rfl)]
          exact cnt2D_zero lo w
        refine ⟨ih.1, ?_⟩
        simp only [sumRangeInt]
        rw [ih.2, hcnt_eq, hzero]; omega
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hgo
        have hcl_ne : ∃ c rest, clausesAt b resT S r1 k = c :: rest := by
          cases hS : S with
          | nil => exact absurd hS hS_ne
          | cons s ss => rw [clausesAt]; exact ⟨_, _, rfl⟩
        obtain ⟨c, rest, hcl_eq⟩ := hcl_ne
        have hterms_ne : ∀ x ∈ expandCNF (clausesAt b resT S r1 k), x.2 ≠ [] := by
          rw [hcl_eq]; exact expandCNF_nonempty_of_cons c rest
        have hacc := accumTerms_sound X lo w M hsupp states (expandCNF (clausesAt b resT S r1 k))
          hterms_ne acc1 accFinal ih.1 hgo
        have hexp : cnt2D (fun z1 z2 => if evalCNF X z1 z2 (clausesAt b resT S r1 k) then 1 else 0) lo w =
            ((expandCNF (clausesAt b resT S r1 k)).map (fun x => x.1 * cntPat X x.2 lo w)).sum := by
          have hcongr : ∀ z1 z2, (if evalCNF X z1 z2 (clausesAt b resT S r1 k) then (1 : Int) else 0) =
              ((expandCNF (clausesAt b resT S r1 k)).map (fun x => x.1 * (if patAt X x.2 z1 z2 then 1 else 0))).sum := by
            intro z1 z2
            exact evalCNF_eq_expandCNF X z1 z2 (clausesAt b resT S r1 k)
          rw [cnt2D_congr _ _ lo w hcongr, cnt2D_sum_list]
          congr 1; apply List.map_congr_left
          intro x _
          exact cnt2D_mul_left x.1 _ lo w
        refine ⟨hacc.1, ?_⟩
        simp only [sumRangeInt]
        rw [hacc.2, ih.2, hcnt_eq, hexp]; omega

theorem accumRow_go1_sound (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int))
    (resT : Nat → Nat → List (Int × Int))
    (hresT : ∀ r1 r2 : Nat, r1 < b → r2 < b → resT r1 r2 = shiftsFor b D (r1 : Int) (r2 : Int))
    (X : Int → Int → Bool) (lo : Int) (w M : Nat) (hsupp : SuppMargin X lo w M)
    (states : List (List (Int × Int))) (S : List (Int × Int)) (hS_ne : S ≠ []) :
    ∀ (k : Nat) (acc accFinal : List Int), acc.length = states.length →
      accumRow.go1 b resT states M S k acc = some accFinal →
      accFinal.length = states.length ∧
      dotInt accFinal (states.map (fun T => cntPat X T lo w)) =
        dotInt acc (states.map (fun T => cntPat X T lo w)) +
        sumRangeInt k (fun r1 => sumRangeInt b (fun r2 =>
          cnt2D (fun z1 z2 => if patAt (stepD b D X) S ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int)) then 1 else 0) lo w))
  | 0, acc, accFinal, hlen, hgo => by
    simp only [accumRow.go1, Option.some.injEq] at hgo
    subst hgo; simp [hlen, sumRangeInt]
  | k + 1, acc, accFinal, hlen, hgo => by
    simp only [accumRow.go1] at hgo
    cases hprev : accumRow.go1 b resT states M S k acc with
    | none => rw [hprev] at hgo; simp at hgo
    | some acc1 =>
      rw [hprev] at hgo
      have ih := accumRow_go1_sound b hb D resT hresT X lo w M hsupp states S hS_ne k acc acc1 hlen hprev
      have hgo2 := accumRow_go2_sound b hb D resT hresT X lo w M hsupp states S hS_ne k b acc1 accFinal ih.1 hgo
      refine ⟨hgo2.1, ?_⟩
      simp only [sumRangeInt]
      rw [hgo2.2, ih.2]; omega

/-- **Universal Certified Row Identity (`METH-106 ✓`):**
    Whenever `accumRow b resT states M S = some row`, EVERY finite set `X` with margin `M`
    satisfies `cntPat (stepD b D X) S (b * lo) (b * w) = dotInt row (states.map (cntPat X · lo w))`. -/
theorem accumRow_sound (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int))
    (resT : Nat → Nat → List (Int × Int))
    (hresT : ∀ r1 r2 : Nat, r1 < b → r2 < b → resT r1 r2 = shiftsFor b D (r1 : Int) (r2 : Int))
    (X : Int → Int → Bool) (lo : Int) (w M : Nat) (hsupp : SuppMargin X lo w M)
    (states : List (List (Int × Int))) (S : List (Int × Int)) (hS_ne : S ≠ [])
    (row : List Int) (hrow : accumRow b resT states M S = some row) :
    cntPat (stepD b D X) S ((b : Int) * lo) (b * w) =
      dotInt row (states.map (fun T => cntPat X T lo w)) := by
  have h1 := accumRow_go1_sound b hb D resT hresT X lo w M hsupp states S hS_ne
    b (List.replicate states.length 0) row List.length_replicate hrow
  have hres := cnt2D_res b (fun y1 y2 => if patAt (stepD b D X) S y1 y2 then 1 else 0) lo w
  have h1' := h1.2
  rw [dotInt_zero_left] at h1'
  calc cntPat (stepD b D X) S ((b : Int) * lo) (b * w)
      = cnt2D (fun y1 y2 => if patAt (stepD b D X) S y1 y2 then 1 else 0) ((b : Int) * lo) (b * w) := rfl
    _ = sumRangeInt b (fun r1 => sumRangeInt b (fun r2 =>
          cnt2D (fun z1 z2 => if patAt (stepD b D X) S ((b : Int) * z1 + (r1 : Int)) ((b : Int) * z2 + (r2 : Int)) then 1 else 0) lo w)) := hres
    _ = dotInt row (states.map (fun T => cntPat X T lo w)) := by omega

/-- Check a full automaton matrix `mat` against `states` and `resT`. -/
def checkAutomaton (b : Nat) (resT : Nat → Nat → List (Int × Int))
    (states : List (List (Int × Int))) (M : Nat) (mat : List (List Int)) : Bool :=
  decide (states.length = mat.length) &&
  states.all (fun S => !S.isEmpty && decide ((0, 0) ∈ S)) &&
  (List.zip states mat).all (fun p => accumRow b resT states M p.1 == some p.2)

/-- Fast precomputed residue table backed by nested `List`. -/
def buildResTable (b : Nat) (D : List (Int × Int)) : List (List (List (Int × Int))) :=
  (List.range b).map (fun r1 : Nat => (List.range b).map (fun r2 : Nat => shiftsFor b D (r1 : Int) (r2 : Int)))

def lookupResTable (tbl : List (List (List (Int × Int)))) (r1 r2 : Nat) : List (Int × Int) :=
  match tbl[r1]? with
  | none => []
  | some row =>
    match row[r2]? with
    | none => []
    | some xs => xs

theorem lookupResTable_eq (b : Nat) (D : List (Int × Int)) (r1 r2 : Nat) (h1 : r1 < b) (h2 : r2 < b) :
    lookupResTable (buildResTable b D) r1 r2 = shiftsFor b D (r1 : Int) (r2 : Int) := by
  unfold lookupResTable buildResTable
  simp [h1, h2]

/-! ## 3. Universal Integer Lyapunov Spectral-Radius Upper Bound -/

/-- Matrix-vector product `mat * vec`. -/
def matVec (mat : List (List Int)) (vec : List Int) : List Int :=
  mat.map (fun row => dotInt row vec)

/-- Column sum `(mat^T * w)_j`. -/
def colSum (mat : List (List Int)) (w : List Int) (j : Nat) : Int :=
  (List.zip w mat).foldl (fun acc p => acc + p.1 * (p.2[j]?.getD 0)) 0

def wMinOf : List Int → Int
  | [] => 0
  | w0 :: ws => w0 - (ws.map (fun x => if x < 0 then -x else 0)).sum

def checkLyapunov (mat : List (List Int)) (w : List Int) (P Q : Nat) : Bool :=
  decide (1 ≤ Q) &&
  decide (w.length = mat.length) &&
  mat.all (fun row => decide (row.length = w.length)) &&
  decide (0 < wMinOf w) &&
  (List.range w.length).all (fun j =>
    decide ((Q : Int) * colSum mat w j ≤ (P : Int) * (w[j]?.getD 0)))

theorem dotInt_zip_foldl (rows : List (List Int)) (w : List Int) (j : Nat) (init : Int) :
    (List.zip w rows).foldl (fun acc p => acc + p.1 * (p.2[j]?.getD 0)) init =
      init + (List.zip w rows).foldl (fun acc p => acc + p.1 * (p.2[j]?.getD 0)) 0 := by
  induction rows generalizing w init with
  | nil => cases w <;> simp
  | cons r rs ih =>
    cases w with
    | nil => simp
    | cons a as =>
      simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
      rw [ih as (init + a * (r[j]?.getD 0)), ih as (a * (r[j]?.getD 0))]
      omega

theorem dotInt_eq_sumRangeInt_gen :
    ∀ (m : Nat) (u v : List Int), u.length = m → v.length = m →
      dotInt u v = sumRangeInt m (fun j => (u[j]?.getD 0) * (v[j]?.getD 0))
  | 0, [], [], _, _ => by simp [dotInt, sumRangeInt]
  | 0, _ :: _, _, hu, _ => by simp at hu
  | 0, [], _ :: _, _, hv => by simp at hv
  | m + 1, [], _, hu, _ => by simp at hu
  | m + 1, _ :: _, [], _, hv => by simp at hv
  | m + 1, u0 :: us, v0 :: vs, hu, hv => by
    simp only [List.length_cons] at hu hv
    simp only [dotInt, dotInt_eq_sumRangeInt_gen m us vs (by omega) (by omega)]
    rw [sumRangeInt_front]
    simp

theorem dotInt_eq_sumRangeInt (w x : List Int) (h : x.length = w.length) :
    dotInt w x = sumRangeInt w.length (fun j => (w[j]?.getD 0) * (x[j]?.getD 0)) :=
  dotInt_eq_sumRangeInt_gen w.length w x rfl h

theorem dotInt_matVec_eq_colSum (mat : List (List Int)) (w x : List Int)
    (hw : w.length = mat.length) (hx : x.length = w.length)
    (hrows : ∀ row ∈ mat, row.length = w.length) :
    dotInt w (matVec mat x) =
      sumRangeInt w.length (fun j => colSum mat w j * (x[j]?.getD 0)) := by
  have hgen : ∀ (n : Nat) (w' : List Int) (mat' : List (List Int)),
      w'.length = mat'.length →
      (∀ row ∈ mat', row.length = n) →
      x.length = n →
      dotInt w' (matVec mat' x) =
        sumRangeInt n (fun j => colSum mat' w' j * (x[j]?.getD 0)) := by
    intro n w' mat' hlen hrm hxn
    induction w' generalizing mat' with
    | nil =>
      cases mat' with
      | nil =>
        have hz : ∀ j, colSum [] [] j * (x[j]?.getD 0) = 0 := fun _ => by simp [colSum]
        simp [dotInt, sumRangeInt_congr _ (fun _ => 0) n (fun j _ => hz j), sumRangeInt_zero]
      | cons _ _ => simp at hlen
    | cons a as ih =>
      cases mat' with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.length_cons] at hlen
        have hr_len : r.length = n := hrm r (List.mem_cons_self ..)
        have hrs_len : ∀ row ∈ rs, row.length = n := fun row hr => hrm row (List.mem_cons_of_mem _ hr)
        have hih := ih rs (by omega) hrs_len
        simp only [matVec, List.map_cons, dotInt] at hih ⊢
        rw [hih, dotInt_eq_sumRangeInt_gen n r x hr_len hxn]
        have hmul_sr : ∀ (m : Nat) (c : Int) (g : Nat → Int),
            c * sumRangeInt m g = sumRangeInt m (fun j => c * g j) := by
          intro m c g
          induction m with
          | zero => simp [sumRangeInt]
          | succ m ihm => simp [sumRangeInt, Int.mul_add, ihm]
        rw [hmul_sr, ← sumRangeInt_add]
        apply sumRangeInt_congr
        intro j _
        simp only [colSum, List.zip_cons_cons, List.foldl_cons, Int.zero_add]
        rw [dotInt_zip_foldl rs as j (a * (r[j]?.getD 0))]
        rw [Int.add_mul, Int.mul_assoc]
  exact hgen w.length w mat hw hrows hx

theorem sumRangeInt_le_of_le (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j ≤ g j) :
    sumRangeInt n f ≤ sumRangeInt n g := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    omega

theorem wMin_mul_le_dot (w x : List Int) (hx0 : ∀ j, j < x.length → 0 ≤ x[j]?.getD 0)
    (hxle : ∀ j, j < x.length → x[j]?.getD 0 ≤ x[0]?.getD 0)
    (hlen : x.length = w.length) (hne : 0 < w.length) :
    wMinOf w * (x[0]?.getD 0) ≤ dotInt w x := by
  cases w with
  | nil => simp at hne
  | cons w0 ws =>
    cases x with
    | nil => simp at hlen
    | cons x0 xs =>
      simp only [List.length_cons] at hlen
      simp only [wMinOf, dotInt, List.getElem?_cons_zero, Option.getD_some]
      rw [Int.sub_mul]
      have htail : -((ws.map (fun a => if a < 0 then -a else 0)).sum * x0) ≤ dotInt ws xs := by
        have hgen : ∀ (u v : List Int), v.length = u.length →
            (∀ j, j < v.length → 0 ≤ v[j]?.getD 0 ∧ v[j]?.getD 0 ≤ x0) →
            -((u.map (fun a => if a < 0 then -a else 0)).sum * x0) ≤ dotInt u v := by
          intro u
          induction u with
          | nil => intro v hv _; cases v <;> simp_all [dotInt]
          | cons a as iha =>
            intro v hv hvb
            cases v with
            | nil => simp at hv
            | cons b bs =>
              simp only [List.length_cons] at hv
              have hb := hvb 0 (by simp)
              simp only [List.getElem?_cons_zero, Option.getD_some] at hb
              have htail' := iha bs (by omega) (fun j hj => by
                have := hvb (j + 1) (by simp; omega)
                simpa using this)
              simp only [List.map_cons, List.sum_cons, dotInt, Int.add_mul]
              have hterm : -((if a < 0 then -a else 0) * x0) ≤ a * b := by
                by_cases ha : a < 0
                · simp only [ha, ↓reduceIte]
                  have h1 : (-a) * b ≤ (-a) * x0 := Int.mul_le_mul_of_nonneg_left hb.2 (by omega)
                  have h2 : (-a) * b = -(a * b) := Int.neg_mul a b
                  omega
                · simp only [ha, ↓reduceIte, Int.zero_mul, Int.neg_zero]
                  exact Int.mul_nonneg (by omega) hb.1
              omega
        exact hgen ws xs (by omega) (fun j hj => by
          have h1 := hx0 (j + 1) (by simp; omega)
          have h2 := hxle (j + 1) (by simp; omega)
          simpa using ⟨h1, h2⟩)
      omega

/-- **One-step Lyapunov Contraction.** -/
theorem lyapunov_step (mat : List (List Int)) (w : List Int) (P Q : Nat)
    (hchk : checkLyapunov mat w P Q = true)
    (x : List Int) (hx_len : x.length = w.length) (hx_nn : ∀ j, j < x.length → 0 ≤ x[j]?.getD 0) :
    (Q : Int) * dotInt w (matVec mat x) ≤ (P : Int) * dotInt w x := by
  unfold checkLyapunov at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨⟨⟨_, hwlen⟩, hrows⟩, _⟩, hcols⟩ := hchk
  rw [dotInt_matVec_eq_colSum mat w x hwlen hx_len hrows, dotInt_eq_sumRangeInt w x hx_len]
  have hmul_sr : ∀ (m : Nat) (c : Int) (g : Nat → Int),
      c * sumRangeInt m g = sumRangeInt m (fun j => c * g j) := by
    intro m c g; induction m with
    | zero => simp [sumRangeInt]
    | succ m ihm => simp [sumRangeInt, Int.mul_add, ihm]
  rw [hmul_sr, hmul_sr]
  apply sumRangeInt_le_of_le
  intro j hj
  have hcj := hcols j hj
  have hxj := hx_nn j (by omega)
  have hle := Int.mul_le_mul_of_nonneg_right hcj hxj
  simpa [Int.mul_assoc] using hle

/-- Planar digit expansion `P_0 = {(0, 0)}`, `P_{K+1} = D + b · P_K`. -/
def expandP (b : Nat) (D : List (Int × Int)) : Nat → Int → Int → Bool
  | 0 => fun y1 y2 => decide (y1 = 0) && decide (y2 = 0)
  | K + 1 => stepD b D (expandP b D K)

theorem expandP_suppMargin (b M B_d R : Nat) (hb : 2 ≤ b) (hM : B_d ≤ (b - 1) * M) (hR : M < R)
    (D : List (Int × Int))
    (hD : ∀ d ∈ D, -(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧ -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int)) :
    ∀ K, SuppMargin (expandP b D K) (-(R : Int) * ((b : Int) ^ K)) (2 * R * b ^ K) M
  | 0 => by
    intro z1 z2 hz
    simp only [expandP, Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with ⟨rfl, rfl⟩
    simp only [Int.pow_zero, Nat.pow_zero, Int.mul_one, Nat.mul_one]
    omega
  | K + 1 => by
    have ih := expandP_suppMargin b M B_d R hb hM hR D hD K
    have hstep := suppMargin_stepD b M B_d (by omega) hM D hD (expandP b D K)
      (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K) ih
    have elo : (b : Int) * (-(R : Int) * (b : Int) ^ K) = -(R : Int) * (b : Int) ^ (K + 1) := by
      rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (b : Int) (-(R : Int)), Int.mul_assoc,
          Int.mul_comm (b : Int) ((b : Int) ^ K)]
    have ew : b * (2 * R * b ^ K) = 2 * R * b ^ (K + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm b (2 * R), Nat.mul_assoc, Nat.mul_comm b (b ^ K)]
    rw [elo, ew] at hstep
    exact hstep

theorem cntPat_expandP_zero (b R : Nat) (hR : 1 ≤ R) (D : List (Int × Int))
    (S : List (Int × Int)) (h0 : (0, 0) ∈ S) :
    cntPat (expandP b D 0) S (-(R : Int)) (2 * R) =
      if S.all (fun p => decide (p = (0, 0))) then 1 else 0 := by
  have h1d : ∀ (lo : Int) (w : Nat), lo ≤ 0 → 0 < lo + (w : Int) →
      sumRInt (fun z => if decide (z = 0) then (1 : Int) else 0) lo w = 1 := by
    intro lo w
    induction w with
    | zero => intro h1 h2; omega
    | succ w ih =>
      intro h1 h2
      simp only [sumRInt]
      by_cases hlast : lo + (w : Int) = 0
      · have hprev : sumRInt (fun z => if decide (z = 0) then (1 : Int) else 0) lo w = 0 := by
          have hall : ∀ (k : Nat), lo + (k : Int) ≤ 0 →
              sumRInt (fun z => if decide (z = 0) then (1 : Int) else 0) lo k = 0 := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk; simp only [sumRInt, ihk (by omega)]
              have : lo + (k : Int) ≠ 0 := by omega
              simp [this]
          exact hall w (by omega)
        rw [hprev, hlast]; simp
      · have hlt : 0 < lo + (w : Int) := by omega
        rw [ih h1 hlt]; simp [hlast]
  have hzero_pat : ∀ z1 z2, patAt (expandP b D 0) S z1 z2 =
      (decide (z1 = 0) && decide (z2 = 0) && S.all (fun p => decide (p = (0, 0)))) := by
    intro z1 z2
    apply Bool.eq_iff_iff.mpr
    simp only [patAt, expandP, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      have h00 := h (0, 0) h0
      refine ⟨⟨by omega, by omega⟩, fun p hp => ?_⟩
      have := h p hp
      cases p; simp only [Prod.mk.injEq]; omega
    · rintro ⟨⟨rfl, rfl⟩, hall⟩ p hp
      have := hall p hp
      subst this; simp
  unfold cntPat cnt2D
  rw [sumRInt_congr _ (fun z1 => sumRInt (fun z2 =>
        if (decide (z1 = 0) && decide (z2 = 0) && S.all (fun p => decide (p = (0, 0)))) then 1 else 0) (-(R : Int)) (2 * R))
      (-(R : Int)) (fun z1 => sumRInt_congr _ _ _ (fun z2 => by dsimp only; rw [hzero_pat]) _) (2 * R)]
  by_cases hS : S.all (fun p => decide (p = (0, 0))) = true
  · simp only [hS, Bool.and_true, ↓reduceIte]
    have hinner : ∀ z1 : Int, sumRInt (fun z2 => if (decide (z1 = 0) && decide (z2 = 0)) then (1 : Int) else 0) (-(R : Int)) (2 * R) =
        if decide (z1 = 0) then 1 else 0 := by
      intro z1
      by_cases hz1 : z1 = 0
      · subst hz1; simp only [decide_true, Bool.true_and, ↓reduceIte]
        exact h1d (-(R : Int)) (2 * R) (by omega) (by omega)
      · simp only [hz1, decide_false, Bool.false_and]
        exact sumRInt_zero (-(R : Int)) (2 * R)
    rw [sumRInt_congr _ _ (-(R : Int)) hinner (2 * R)]
    exact h1d (-(R : Int)) (2 * R) (by omega) (by omega)
  · simp only [hS, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hinner : ∀ z1 : Int, sumRInt (fun _ => (0 : Int)) (-(R : Int)) (2 * R) = 0 :=
      fun _ => sumRInt_zero _ _
    rw [sumRInt_congr _ _ (-(R : Int)) hinner (2 * R), sumRInt_zero]

private theorem mem_zip_getElem {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length),
      (l1[i], l2[i]) ∈ List.zip l1 l2
  | [], _, _, h1, _ => by simp at h1
  | _, [], _, _, h2 => by simp at h2
  | a :: as, b :: bs, 0, _, _ => by simp
  | a :: as, b :: bs, i + 1, h1, h2 => by
    simp only [List.zip_cons_cons, List.getElem_cons_succ, List.mem_cons]
    right
    exact mem_zip_getElem as bs i (by simp at h1; omega) (by simp at h2; omega)

/-- **Master Automaton Spectral-Radius Theorem (`METH-106 ✓`):**
    If `checkAutomaton` and `checkLyapunov` succeed on `(b, D, states, mat, w, P, Q)`,
    then for EVERY `K ≥ 0`:
      `wMinOf w * cntPat (expandP b D K) [(0, 0)] (-R * b^K) (2 * R * b^K) * (Q : Int)^K ≤ (w[0]?.getD 0) * (P : Int)^K`. -/
theorem automaton_lyapunov_bound (b M B_d R : Nat) (hb : 2 ≤ b) (hM : B_d ≤ (b - 1) * M) (hR : M < R)
    (D : List (Int × Int))
    (hD : ∀ d ∈ D, -(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧ -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int))
    (states : List (List (Int × Int))) (mat : List (List Int)) (w : List Int) (P Q : Nat)
    (hauto : checkAutomaton b (lookupResTable (buildResTable b D)) states M mat = true)
    (hlyap : checkLyapunov mat w P Q = true)
    (hs0 : states[0]? = some [(0, 0)])
    (hinit : (states.map (fun S => if S.all (fun p => decide (p = (0, 0))) then (1 : Int) else 0)) =
             1 :: List.replicate (states.length - 1) 0) :
    ∀ K, wMinOf w * cntPat (expandP b D K) [(0, 0)] (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K) * (Q : Int) ^ K ≤
         (w[0]?.getD 0) * (P : Int) ^ K := by
  have hauto' := hauto
  unfold checkAutomaton at hauto'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hauto'
  obtain ⟨⟨hslen, hs_valid⟩, hzip⟩ := hauto'
  have hlyap' := hlyap
  unfold checkLyapunov at hlyap'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlyap'
  obtain ⟨⟨⟨⟨hQ1, hwlen⟩, _⟩, _⟩, _⟩ := hlyap'
  let vec : Nat → List Int := fun K =>
    states.map (fun S => cntPat (expandP b D K) S (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K))
  have hvec_len : ∀ K, (vec K).length = w.length := fun K => by simp [vec]; omega
  have hvec_step : ∀ K, vec (K + 1) = matVec mat (vec K) := by
    intro K
    apply List.ext_getElem?
    intro i
    by_cases hi : i < states.length
    · have him : i < mat.length := by omega
      have hzip_i : (states[i], mat[i]) ∈ List.zip states mat := mem_zip_getElem states mat i hi him
      have hrow_eq := beq_iff_eq.mp (hzip _ hzip_i)
      have hS_info := hs_valid states[i] (List.getElem_mem hi)
      have hS_ne : states[i] ≠ [] := by
        cases h : states[i] with
        | nil => simp [h] at hS_info
        | cons _ _ => simp
      have hsupp := expandP_suppMargin b M B_d R hb hM hR D hD K
      have hsound := accumRow_sound b (by omega) D (lookupResTable (buildResTable b D))
        (lookupResTable_eq b D) (expandP b D K) (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K) M
        hsupp states states[i] hS_ne mat[i] hrow_eq
      have elo : (b : Int) * (-(R : Int) * (b : Int) ^ K) = -(R : Int) * (b : Int) ^ (K + 1) := by
        rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (b : Int) (-(R : Int)), Int.mul_assoc,
            Int.mul_comm (b : Int) ((b : Int) ^ K)]
      have ew : b * (2 * R * b ^ K) = 2 * R * b ^ (K + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm b (2 * R), Nat.mul_assoc, Nat.mul_comm b (b ^ K)]
      rw [elo, ew] at hsound
      simp only [vec, matVec, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem him,
        Option.map_some, Option.some.injEq]
      exact hsound
    · have him : ¬ i < mat.length := by omega
      simp [vec, matVec, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            List.getElem?_eq_none (Nat.le_of_not_lt him)]
  have hne : 0 < w.length := by
    cases states with
    | nil => simp at hs0
    | cons _ _ => simp at hslen; omega
  have hlyap_ind : ∀ K, dotInt w (vec K) * (Q : Int) ^ K ≤ (w[0]?.getD 0) * (P : Int) ^ K := by
    intro K
    induction K with
    | zero =>
      simp only [Int.pow_zero, Int.mul_one]
      have hvec0 : vec 0 = 1 :: List.replicate (states.length - 1) 0 := by
        rw [← hinit]
        apply List.map_congr_left
        intro S hS
        have h0S : (0, 0) ∈ S := (hs_valid S hS).2
        simpa [Int.pow_zero, Nat.pow_zero, Int.mul_one, Nat.mul_one] using
          cntPat_expandP_zero b R (by omega) D S h0S
      rw [hvec0]
      cases w with
      | nil => simp at hne
      | cons w0 ws =>
        simp only [dotInt, Int.mul_one, List.getElem?_cons_zero, Option.getD_some]
        have hz : dotInt ws (List.replicate (states.length - 1) 0) = 0 := by
          have hgen : ∀ (u : List Int) (n : Nat), dotInt u (List.replicate n (0 : Int)) = 0 := by
            intro u; induction u with
            | nil => intro n; simp [dotInt]
            | cons a as ihu => intro n; cases n with
              | zero => simp [dotInt]
              | succ n => simp [List.replicate_succ, dotInt, ihu]
          exact hgen ws _
        omega
    | succ K ih =>
      have hnn : ∀ j, j < (vec K).length → 0 ≤ (vec K)[j]?.getD 0 := by
        intro j hj
        simp only [vec, List.length_map] at hj
        simp only [vec, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
        exact cntPat_nonneg _ _ _ _
      have hst := lyapunov_step mat w P Q hlyap (vec K) (hvec_len K) hnn
      rw [← hvec_step K] at hst
      have hq_nn : (0 : Int) ≤ (Q : Int) ^ K := Int.pow_nonneg (by omega)
      have hp_nn : (0 : Int) ≤ (P : Int) := by omega
      calc dotInt w (vec (K + 1)) * (Q : Int) ^ (K + 1)
          = ((Q : Int) * dotInt w (vec (K + 1))) * (Q : Int) ^ K := by
            rw [Int.pow_succ, Int.mul_comm ((Q : Int) ^ K) (Q : Int), ← Int.mul_assoc,
                Int.mul_comm (dotInt w (vec (K + 1))) (Q : Int)]
        _ ≤ ((P : Int) * dotInt w (vec K)) * (Q : Int) ^ K := Int.mul_le_mul_of_nonneg_right hst hq_nn
        _ = (P : Int) * (dotInt w (vec K) * (Q : Int) ^ K) := Int.mul_assoc _ _ _
        _ ≤ (P : Int) * ((w[0]?.getD 0) * (P : Int) ^ K) := Int.mul_le_mul_of_nonneg_left ih hp_nn
        _ = (w[0]?.getD 0) * (P : Int) ^ (K + 1) := by
            rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (P : Int) (w[0]?.getD 0), Int.mul_assoc,
                Int.mul_comm (P : Int) ((P : Int) ^ K)]
  intro K
  have hnn : ∀ j, j < (vec K).length → 0 ≤ (vec K)[j]?.getD 0 := by
    intro j hj
    simp only [vec, List.length_map] at hj
    simp only [vec, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    exact cntPat_nonneg _ _ _ _
  have hle0 : ∀ j, j < (vec K).length → (vec K)[j]?.getD 0 ≤ (vec K)[0]?.getD 0 := by
    intro j hj
    simp only [vec, List.length_map] at hj
    simp only [vec, List.getElem?_map, List.getElem?_eq_getElem hj, hs0, Option.map_some, Option.getD_some]
    exact cntPat_le_singleton _ _ (hs_valid states[j] (List.getElem_mem hj)).2 _ _
  have hwmin := wMin_mul_le_dot w (vec K) hnn hle0 (hvec_len K) hne
  have hv0 : (vec K)[0]?.getD 0 = cntPat (expandP b D K) [(0, 0)] (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K) := by
    simp [vec, hs0]
  rw [hv0] at hwmin
  have hq_nn : (0 : Int) ≤ (Q : Int) ^ K := Int.pow_nonneg (by omega)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hwmin hq_nn) (hlyap_ind K)

/-! ## 4. End-to-End Planar Expansion Bound Directly on `E34OE.distinctSumCount` -/

/-- Unimodular shear converting `DigitAdditiveDefect`'s `K = 2*b^k - b + 1` pairs to PR #155's `2*b^k` digit sets. -/
def shear (b : Nat) (p : Int × Int) : Int × Int := (p.1, p.2 - ((b - 1 : Nat) : Int) * p.1)
def ffDigit (b : Nat) (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int := shear b (ffPair pi e d0 d1)
def ggDigit (b : Nat) (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int := shear b (ggPair pi e d0 d1)
def gfDigit (b : Nat) (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int := shear b (gfPair pi e d0 d1)

theorem evalPair_shear (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k) (p : Int × Int) :
    evalPair ((2 * b ^ k : Nat) : Int) (shear b p) =
      evalPair ((2 * b ^ k - b + 1 : Nat) : Int) p := by
  have hpow : b ≤ b ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.pow_succ]
    have h1 : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
    have h2 : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b h1
    omega
  have hK : ((2 * b ^ k - b + 1 : Nat) : Int) = ((2 * b ^ k : Nat) : Int) - ((b - 1 : Nat) : Int) := by
    omega
  simp only [evalPair, shear, hK]
  rw [Int.mul_sub, Int.mul_comm p.1 ((b - 1 : Nat) : Int)]
  omega

/-- 2D base-`b` sum of a digit-pair tuple: `∑_{i<k} b^i · xs[i]`. -/
def sumVec (b : Nat) : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | p :: ps => (p.1 + (b : Int) * (sumVec b ps).1, p.2 + (b : Int) * (sumVec b ps).2)

theorem evalPair_sumVec (b : Nat) (K : Int) :
    ∀ xs : List (Int × Int), evalPair K (sumVec b xs) = evalTuple b K xs
  | [] => by simp [sumVec, evalPair, evalTuple]
  | p :: ps => by
    simp only [sumVec, evalPair, evalTuple, ← evalPair_sumVec b K ps]
    rw [Int.add_mul, Int.mul_assoc, Int.mul_add]
    omega

theorem sumVec_mem_expandP (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int)) :
    ∀ xs : List (Int × Int), (∀ p ∈ xs, p ∈ D) →
      expandP b D xs.length (sumVec b xs).1 (sumVec b xs).2 = true
  | [], _ => by simp [sumVec, expandP]
  | p :: ps, hall => by
    have ih := sumVec_mem_expandP b hb D ps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, expandP, sumVec, stepD, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨p, hall p (List.mem_cons_self ..), ⟨?_, ?_⟩, ?_⟩
    · have e : p.1 + (b : Int) * (sumVec b ps).1 - p.1 = (b : Int) * (sumVec b ps).1 := by omega
      rw [e]; exact Int.mul_emod_right _ _
    · have e : p.2 + (b : Int) * (sumVec b ps).2 - p.2 = (b : Int) * (sumVec b ps).2 := by omega
      rw [e]; exact Int.mul_emod_right _ _
    · have e1 : p.1 + (b : Int) * (sumVec b ps).1 - p.1 = (b : Int) * (sumVec b ps).1 := by omega
      have e2 : p.2 + (b : Int) * (sumVec b ps).2 - p.2 = (b : Int) * (sumVec b ps).2 := by omega
      rw [e1, e2, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
      exact ih

theorem expandP_zero_mem (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int)) (h0 : (0, 0) ∈ D) :
    ∀ k, expandP b D k 0 0 = true
  | 0 => by simp [expandP]
  | k + 1 => by
    simp only [expandP, stepD, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(0, 0), h0, ⟨by simp, by simp⟩, ?_⟩
    simpa using expandP_zero_mem b hb D h0 k

theorem expandP_symm (b : Nat) (hb : 1 ≤ b) (D : List (Int × Int))
    (hneg : ∀ p ∈ D, negPair p ∈ D) :
    ∀ k y1 y2, expandP b D k (-y1) (-y2) = expandP b D k y1 y2
  | 0, y1, y2 => by
    apply Bool.eq_iff_iff.mpr
    simp only [expandP, Bool.and_eq_true, decide_eq_true_eq]; omega
  | k + 1, y1, y2 => by
    have hdir : ∀ u1 u2, expandP b D (k + 1) u1 u2 = true → expandP b D (k + 1) (-u1) (-u2) = true := by
      intro u1 u2 hu
      simp only [expandP, stepD, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
      obtain ⟨d, hd, ⟨hm1, hm2⟩, hx⟩ := hu
      have hq1 : u1 - d.1 = (b : Int) * ((u1 - d.1) / (b : Int)) := by
        have := Int.mul_ediv_add_emod (u1 - d.1) (b : Int); omega
      have hq2 : u2 - d.2 = (b : Int) * ((u2 - d.2) / (b : Int)) := by
        have := Int.mul_ediv_add_emod (u2 - d.2) (b : Int); omega
      have hnq1 : -u1 - (-d.1) = (b : Int) * (-((u1 - d.1) / (b : Int))) := by
        rw [Int.mul_neg]; omega
      have hnq2 : -u2 - (-d.2) = (b : Int) * (-((u2 - d.2) / (b : Int))) := by
        rw [Int.mul_neg]; omega
      refine ⟨negPair d, hneg d hd, ⟨?_, ?_⟩, ?_⟩
      · simp only [negPair]; rw [hnq1]; exact Int.mul_emod_right _ _
      · simp only [negPair]; rw [hnq2]; exact Int.mul_emod_right _ _
      · simp only [negPair]
        rw [hnq1, hnq2, Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega),
            expandP_symm b hb D hneg k]
        exact hx
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; simpa using hdir (-y1) (-y2) h
    · exact hdir y1 y2

/-- List all points `(y1, y2) ∈ [lo, lo + w)²` with `X y1 y2 = true`, matching `sumRInt`'s recursion. -/
def boxRow (X : Int → Int → Bool) (lo : Int) (y1 : Int) : Nat → List (Int × Int)
  | 0 => []
  | w + 1 => boxRow X lo y1 w ++ (if X y1 (lo + (w : Int)) then [(y1, lo + (w : Int))] else [])

def boxPoints (X : Int → Int → Bool) (lo : Int) (w : Nat) : Nat → List (Int × Int)
  | 0 => []
  | h + 1 => boxPoints X lo w h ++ boxRow X lo (lo + (h : Int)) w

theorem mem_boxRow (X : Int → Int → Bool) (lo y1 : Int) (p : Int × Int) :
    ∀ w, p ∈ boxRow X lo y1 w ↔ p.1 = y1 ∧ lo ≤ p.2 ∧ p.2 < lo + (w : Int) ∧ X p.1 p.2 = true
  | 0 => by simp [boxRow]; omega
  | w + 1 => by
    simp only [boxRow, List.mem_append, mem_boxRow X lo y1 p w]
    cases hx : X y1 (lo + (w : Int))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have hne : p.2 ≠ lo + (w : Int) := by
          intro heq; rw [h1, heq, hx] at h4; simp at h4
        exact ⟨h1, h2, by omega, h4⟩
    · simp only [↓reduceIte, List.mem_singleton]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | rfl)
        · exact ⟨h1, h2, by omega, h4⟩
        · exact ⟨rfl, by omega, by omega, hx⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hlast : p.2 = lo + (w : Int)
        · right; cases p; simp only [Prod.mk.injEq]; exact ⟨h1, hlast⟩
        · left; exact ⟨h1, h2, by omega, h4⟩

theorem mem_boxPoints (X : Int → Int → Bool) (lo : Int) (w : Nat) (p : Int × Int) :
    ∀ h, p ∈ boxPoints X lo w h ↔
      lo ≤ p.1 ∧ p.1 < lo + (h : Int) ∧ lo ≤ p.2 ∧ p.2 < lo + (w : Int) ∧ X p.1 p.2 = true
  | 0 => by simp [boxPoints]; omega
  | h + 1 => by
    simp only [boxPoints, List.mem_append, mem_boxPoints X lo w p h, mem_boxRow]
    constructor
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by omega, h3, h4, h5⟩
      · exact ⟨by omega, by omega, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      by_cases hlast : p.1 = lo + (h : Int)
      · right; exact ⟨hlast, h3, h4, h5⟩
      · left; exact ⟨h1, by omega, h3, h4, h5⟩

theorem nodup_boxRow (X : Int → Int → Bool) (lo y1 : Int) : ∀ w, (boxRow X lo y1 w).Nodup
  | 0 => by simp [boxRow]
  | w + 1 => by
    simp only [boxRow]
    rw [List.nodup_append]
    refine ⟨nodup_boxRow X lo y1 w, ?_, ?_⟩
    · cases X y1 (lo + (w : Int)) <;> simp
    · intro a ha b hb heq
      subst heq
      rw [mem_boxRow] at ha
      cases hx : X y1 (lo + (w : Int))
      · simp [hx] at hb
      · simp [hx] at hb; subst hb; omega

theorem nodup_boxPoints (X : Int → Int → Bool) (lo : Int) (w : Nat) : ∀ h, (boxPoints X lo w h).Nodup
  | 0 => by simp [boxPoints]
  | h + 1 => by
    simp only [boxPoints]
    rw [List.nodup_append]
    refine ⟨nodup_boxPoints X lo w h, nodup_boxRow X lo (lo + (h : Int)) w, ?_⟩
    intro a ha b hb heq
    subst heq
    rw [mem_boxPoints] at ha
    rw [mem_boxRow] at hb
    omega

theorem length_boxRow (X : Int → Int → Bool) (lo y1 : Int) :
    ∀ w, ((boxRow X lo y1 w).length : Int) = sumRInt (fun z2 => if X y1 z2 then 1 else 0) lo w
  | 0 => by simp [boxRow, sumRInt]
  | w + 1 => by
    simp only [boxRow, List.length_append, Int.natCast_add, length_boxRow X lo y1 w, sumRInt]
    cases X y1 (lo + (w : Int)) <;> simp

theorem length_boxPoints (X : Int → Int → Bool) (lo : Int) (w : Nat) :
    ∀ h, ((boxPoints X lo w h).length : Int) =
      sumRInt (fun z1 => sumRInt (fun z2 => if X z1 z2 then 1 else 0) lo w) lo h
  | 0 => by simp [boxPoints, sumRInt]
  | h + 1 => by
    simp only [boxPoints, List.length_append, Int.natCast_add, length_boxPoints X lo w h,
      length_boxRow, sumRInt]

theorem length_boxPoints_eq_cntPat (X : Int → Int → Bool) (lo : Int) (w : Nat) :
    ((boxPoints X lo w w).length : Int) = cntPat X [(0, 0)] lo w := by
  rw [length_boxPoints]
  unfold cntPat cnt2D
  apply sumRInt_congr; intro z1
  apply sumRInt_congr; intro z2
  simp [patAt]

/-- Half-bound for symmetric `X` supported strictly inside `[-L, L)²` with `(0, 0) ∈ X`. -/
theorem boxPoints_pos_bound (X : Int → Int → Bool) (L : Nat) (K : Int)
    (hsupp : SuppMargin X (-(L : Int)) (2 * L) 1)
    (h0 : X 0 0 = true)
    (hsym : ∀ y1 y2, X (-y1) (-y2) = X y1 y2) :
    let pts := boxPoints X (-(L : Int)) (2 * L) (2 * L)
    (pts.filter (fun p => decide (0 < evalPair K p))).length ≤ (pts.length - 1) / 2 := by
  intro pts
  let pos := pts.filter (fun p => decide (0 < evalPair K p))
  let neg := pts.filter (fun p => decide (evalPair K p < 0))
  have hnd : pts.Nodup := nodup_boxPoints X (-(L : Int)) (2 * L) (2 * L)
  have h0_mem : (0, 0) ∈ pts := by
    rw [mem_boxPoints]
    have h0s := hsupp 0 0 h0
    refine ⟨by omega, by omega, by omega, by omega, h0⟩
  have hpos_le_neg : pos.length ≤ neg.length := by
    have hnd_pos : pos.Nodup := List.Nodup.sublist List.filter_sublist hnd
    have hmap_nd : (pos.map negPair).Nodup := by
      apply nodup_map_on_gen negPair hnd_pos
      intro a b _ _ heq
      cases a; cases b; simp [negPair] at heq; simp only [Prod.mk.injEq]; omega
    have hsub : ∀ q ∈ pos.map negPair, q ∈ neg := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [List.mem_filter] at hp ⊢
      have hp_box := (mem_boxPoints X (-(L : Int)) (2 * L) p (2 * L)).mp hp.1
      have hps := hsupp p.1 p.2 hp_box.2.2.2.2
      have hpos_ev : 0 < evalPair K p := of_decide_eq_true hp.2
      refine ⟨(mem_boxPoints X (-(L : Int)) (2 * L) (negPair p) (2 * L)).mpr ?_, ?_⟩
      · simp only [negPair]
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rw [hsym]; exact hp_box.2.2.2.2
      · apply decide_eq_true
        simp only [negPair, evalPair] at hpos_ev ⊢
        rw [Int.neg_mul]; omega
    have hle := length_le_of_nodup_subset hmap_nd hsub
    simpa using hle
  have hnd_union : ((0, 0) :: (pos ++ neg)).Nodup := by
    have hnd_pos : pos.Nodup := List.Nodup.sublist List.filter_sublist hnd
    have hnd_neg : neg.Nodup := List.Nodup.sublist List.filter_sublist hnd
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_pos, hnd_neg, ?_⟩⟩
    · intro hm
      rw [List.mem_append] at hm
      rcases hm with hp | hn
      · rw [List.mem_filter] at hp
        have : 0 < evalPair K (0, 0) := of_decide_eq_true hp.2
        simp [evalPair] at this
      · rw [List.mem_filter] at hn
        have : evalPair K (0, 0) < 0 := of_decide_eq_true hn.2
        simp [evalPair] at this
    · intro a ha c hc heq
      subst heq
      rw [List.mem_filter] at ha hc
      have h1 : 0 < evalPair K a := of_decide_eq_true ha.2
      have h2 : evalPair K a < 0 := of_decide_eq_true hc.2
      omega
  have hsub_all : ∀ p ∈ ((0, 0) : Int × Int) :: (pos ++ neg), p ∈ pts := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact h0_mem
    · rw [List.mem_append] at hrest
      rcases hrest with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · exact (List.mem_filter.mp h2).1
  have hle := length_le_of_nodup_subset hnd_union hsub_all
  simp only [List.length_cons, List.length_append] at hle
  change pos.length ≤ (pts.length - 1) / 2
  omega

/-- **Theorem 4 (`minDigit_planar_expansion_bound` — End-to-End Core Lean 4 Reduction for `BND-35`):**
    For EVERY `b ≥ 2, k ≥ 1`, valid `(π, e)`, sheared digit sets `D_FF, D_GG, D_GF` covering
    `ffDigit`, `ggDigit`, `gfDigit` (`D_FF, D_GG` containing `(0, 0)` and negation-closed), and
    symmetric box half-widths `L_F, L_G, L_GF` supporting `expandP b D k` with margin `≥ 1`:
      `distinctSumCount (2 * b^k) (minDigitSeq b k pi e) ≤
        (|P_k(D_FF)| - 1) / 2 + (|P_k(D_GG)| - 1) / 2 + |P_k(D_GF)| + 2 * b ^ k`. -/
theorem minDigit_planar_expansion_bound (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e)
    (D_FF D_GG D_GF : List (Int × Int))
    (hFF_0 : (0, 0) ∈ D_FF) (hFF_neg : ∀ p ∈ D_FF, negPair p ∈ D_FF)
    (hFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffDigit b pi e d0 d1 ∈ D_FF)
    (hGG_0 : (0, 0) ∈ D_GG) (hGG_neg : ∀ p ∈ D_GG, negPair p ∈ D_GG)
    (hGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggDigit b pi e d0 d1 ∈ D_GG)
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfDigit b pi e d0 d1 ∈ D_GF)
    (L_F L_G L_GF : Nat)
    (hsupp_F : SuppMargin (expandP b D_FF k) (-(L_F : Int)) (2 * L_F) 1)
    (hsupp_G : SuppMargin (expandP b D_GG k) (-(L_G : Int)) (2 * L_G) 1)
    (hsupp_GF : SuppMargin (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) 1) :
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤
      ((cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F)).toNat - 1) / 2 +
      ((cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G)).toNat - 1) / 2 +
      (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat +
      2 * b ^ k := by
  have hb : 2 ≤ b := hpat.1
  let seq := minDigitSeq b k pi e
  let n := 2 * b ^ k
  let K : Int := ((2 * b ^ k : Nat) : Int)
  let ptsFF := boxPoints (expandP b D_FF k) (-(L_F : Int)) (2 * L_F) (2 * L_F)
  let ptsGG := boxPoints (expandP b D_GG k) (-(L_G : Int)) (2 * L_G) (2 * L_G)
  let ptsGF := boxPoints (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) (2 * L_GF)
  let covFF : List Nat := (ptsFF.filter (fun p => decide (0 < evalPair K p))).map (fun p => (evalPair K p).natAbs)
  let covGG : List Nat := (ptsGG.filter (fun p => decide (0 < evalPair K p))).map (fun p => (evalPair K p).natAbs)
  let covGF : List Nat := ptsGF.map (fun p => (1 + evalPair K p).natAbs)
  let covT : List Nat := (List.range n).map (fun u => rangeSum seq 0 n - rangeSum seq 0 u)
  let cover : List Nat := covFF ++ covGG ++ covGF ++ covT
  have hev_FF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ffDigit b pi e d0 d1) = (wF b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
    intro d0 d1 _ _
    change evalPair ((2 * b ^ k : Nat) : Int) (shear b (ffPair pi e d0 d1)) = _
    rw [evalPair_shear b k hb hk]
    simp only [evalPair, ffPair, wF, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hev_GG : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ggDigit b pi e d0 d1) = (wG b k pi e d1 : Int) - (wG b k pi e d0 : Int) := by
    intro d0 d1 _ _
    change evalPair ((2 * b ^ k : Nat) : Int) (shear b (ggPair pi e d0 d1)) = _
    rw [evalPair_shear b k hb hk]
    simp only [evalPair, ggPair, wG, wF, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hev_GF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (gfDigit b pi e d0 d1) = (wG b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
    intro d0 d1 _ _
    change evalPair ((2 * b ^ k : Nat) : Int) (shear b (gfPair pi e d0 d1)) = _
    rw [evalPair_shear b k hb hk]
    simp only [evalPair, gfPair, wG, wF, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hdp_len : ∀ (f : Nat → Nat → Int × Int) (m a c : Nat), (digitPairs b f m a c).length = m := by
    intro f m
    induction m with
    | zero => intro _ _; simp [digitPairs]
    | succ m ih => intro a c; simp [digitPairs, ih]
  have hdp_all : ∀ (f : Nat → Nat → Int × Int) (D : List (Int × Int))
      (hcov : ∀ d0 d1, d0 < b → d1 < b → f d0 d1 ∈ D) (m a c : Nat),
      ∀ p ∈ digitPairs b f m a c, p ∈ D := by
    intro f D hcov m
    induction m with
    | zero => intro _ _ p hp; simp [digitPairs] at hp
    | succ m ih =>
      intro a c p hp
      simp only [digitPairs, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact hcov _ _ (Nat.mod_lt a (by omega)) (Nat.mod_lt c (by omega))
      · exact ih _ _ p htail
  have hsub : ∀ s ∈ (allConsecSums n seq).eraseDups, s ∈ cover := by
    intro s hs
    have hm := List.mem_eraseDups.mp hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n seq s hm
    have hperm := minDigit_isPerm b k pi e hpat
    have hs_pos : 1 ≤ segSum seq u (u + d) := seg_pos seq u d (hperm.1 _ (by omega)).1
    have hseg := seg_eq seq u d
    let v := u + (d + 1)
    have hv_def : v = u + (d + 1) := rfl
    have hseg_v : rangeSum seq 0 v = rangeSum seq 0 u + segSum seq u (u + d) := by
      rw [hv_def]; exact hseg
    have hdiff : (segSum seq u (u + d) : Int) = (rangeSum seq 0 v : Int) - (rangeSum seq 0 u : Int) := by omega
    by_cases hv_end : v = n
    · have hmemT : segSum seq u (u + d) ∈ covT := by
        simp only [covT, List.mem_map, List.mem_range]
        refine ⟨u, hu, ?_⟩
        rw [hv_end] at hseg_v; omega
      simp only [cover, List.mem_append]; exact Or.inr hmemT
    · have hv_lt : v < n := by omega
      let a := u / 2
      let c := v / 2
      have ha : a < b ^ k := by omega
      have hc : c < b ^ k := by omega
      by_cases eu : u % 2 = 0 <;> by_cases ev : v % 2 = 0
      · have hu_eq : u = 2 * a := by omega
        have hv_eq : v = 2 * c := by omega
        have hF_u := minDigit_prefix_F b pi e hpat k a ha
        have hF_v := minDigit_prefix_F b pi e hpat k c hc
        rw [← hu_eq] at hF_u; rw [← hv_eq] at hF_v
        let xs := digitPairs b (ffDigit b pi e) k a c
        let pt := sumVec b xs
        have hpt_ex : expandP b D_FF k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_FF xs (hdp_all _ D_FF hFF_cov k a c)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsFF := by
          have hs' := hsupp_F pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_ev : evalPair K pt = (segSum seq u (u + d) : Int) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wF b k pi e) (wF b k pi e) (ffDigit b pi e) K hev_FF hb k a c,
              ← hF_u, ← hF_v]
          exact hdiff.symm
        have hmemFF : segSum seq u (u + d) ∈ covFF := by
          simp only [covFF, List.mem_map, List.mem_filter]
          refine ⟨pt, ⟨hpt_box, decide_eq_true (by omega)⟩, ?_⟩
          rw [hpt_ev]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl hmemFF))
      · have hu_eq : u = 2 * a := by omega
        have hv_eq : v = 2 * c + 1 := by omega
        have hF_u := minDigit_prefix_F b pi e hpat k a ha
        have hG_v := minDigit_prefix_G b k pi e hpat c hc
        rw [← hu_eq] at hF_u; rw [← hv_eq] at hG_v
        let xs := digitPairs b (gfDigit b pi e) k a c
        let pt := sumVec b xs
        have hpt_ex : expandP b D_GF k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_GF xs (hdp_all _ D_GF hGF_cov k a c)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsGF := by
          have hs' := hsupp_GF pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_ev : 1 + evalPair K pt = (segSum seq u (u + d) : Int) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfDigit b pi e) K hev_GF hb k a c]
          have hF_int : (rangeSum seq 0 u : Int) = (digitSum b (wF b k pi e) k a : Int) :=
            congrArg (fun x : Nat => (x : Int)) hF_u
          have hG_int : (rangeSum seq 0 v : Int) = 1 + (digitSum b (wG b k pi e) k c : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_v; simpa [Int.natCast_add] using this
          omega
        have hmemGF : segSum seq u (u + d) ∈ covGF := by
          simp only [covGF, List.mem_map]
          refine ⟨pt, hpt_box, ?_⟩
          rw [hpt_ev]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inr hmemGF)
      · have hu_eq : u = 2 * a + 1 := by omega
        have hv_eq : v = 2 * c := by omega
        have hG_u := minDigit_prefix_G b k pi e hpat a ha
        have hF_v := minDigit_prefix_F b pi e hpat k c hc
        rw [← hu_eq] at hG_u; rw [← hv_eq] at hF_v
        let xs := digitPairs b (gfDigit b pi e) k c a
        let pt := sumVec b xs
        have hpt_ex : expandP b D_GF k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_GF xs (hdp_all _ D_GF hGF_cov k c a)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsGF := by
          have hs' := hsupp_GF pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_ev : 1 + evalPair K pt = -((segSum seq u (u + d) : Int)) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfDigit b pi e) K hev_GF hb k c a]
          have hF_int : (rangeSum seq 0 v : Int) = (digitSum b (wF b k pi e) k c : Int) :=
            congrArg (fun x : Nat => (x : Int)) hF_v
          have hG_int : (rangeSum seq 0 u : Int) = 1 + (digitSum b (wG b k pi e) k a : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_u; simpa [Int.natCast_add] using this
          omega
        have hmemGF : segSum seq u (u + d) ∈ covGF := by
          simp only [covGF, List.mem_map]
          refine ⟨pt, hpt_box, ?_⟩
          rw [hpt_ev]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inr hmemGF)
      · have hu_eq : u = 2 * a + 1 := by omega
        have hv_eq : v = 2 * c + 1 := by omega
        have hG_u := minDigit_prefix_G b k pi e hpat a ha
        have hG_v := minDigit_prefix_G b k pi e hpat c hc
        rw [← hu_eq] at hG_u; rw [← hv_eq] at hG_v
        let xs := digitPairs b (ggDigit b pi e) k a c
        let pt := sumVec b xs
        have hpt_ex : expandP b D_GG k pt.1 pt.2 = true := by
          have := sumVec_mem_expandP b (by omega) D_GG xs (hdp_all _ D_GG hGG_cov k a c)
          rwa [hdp_len] at this
        have hpt_box : pt ∈ ptsGG := by
          have hs' := hsupp_G pt.1 pt.2 hpt_ex
          exact (mem_boxPoints _ _ _ pt _).mpr ⟨by omega, by omega, by omega, by omega, hpt_ex⟩
        have hpt_ev : evalPair K pt = (segSum seq u (u + d) : Int) := by
          rw [evalPair_sumVec, evalTuple_digitPairs b (wG b k pi e) (wG b k pi e) (ggDigit b pi e) K hev_GG hb k a c]
          have hGu_int : (rangeSum seq 0 u : Int) = 1 + (digitSum b (wG b k pi e) k a : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_u; simpa [Int.natCast_add] using this
          have hGv_int : (rangeSum seq 0 v : Int) = 1 + (digitSum b (wG b k pi e) k c : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_v; simpa [Int.natCast_add] using this
          omega
        have hmemGG : segSum seq u (u + d) ∈ covGG := by
          simp only [covGG, List.mem_map, List.mem_filter]
          refine ⟨pt, ⟨hpt_box, decide_eq_true (by omega)⟩, ?_⟩
          rw [hpt_ev]; simp
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inr hmemGG))
  have hle := length_le_of_nodup_subset (nodup_eraseDups (allConsecSums n seq)) hsub
  have hFF_len := boxPoints_pos_bound (expandP b D_FF k) L_F K hsupp_F
    (expandP_zero_mem b (by omega) D_FF hFF_0 k) (expandP_symm b (by omega) D_FF hFF_neg k)
  have hGG_len := boxPoints_pos_bound (expandP b D_GG k) L_G K hsupp_G
    (expandP_zero_mem b (by omega) D_GG hGG_0 k) (expandP_symm b (by omega) D_GG hGG_neg k)
  have hpF_eq : ptsFF.length = (cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F)).toNat := by
    have h : (ptsFF.length : Int) = cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F) :=
      length_boxPoints_eq_cntPat (expandP b D_FF k) (-(L_F : Int)) (2 * L_F)
    omega
  have hpG_eq : ptsGG.length = (cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G)).toNat := by
    have h : (ptsGG.length : Int) = cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G) :=
      length_boxPoints_eq_cntPat (expandP b D_GG k) (-(L_G : Int)) (2 * L_G)
    omega
  have hpGF_eq : ptsGF.length = (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat := by
    have h : (ptsGF.length : Int) = cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF) :=
      length_boxPoints_eq_cntPat (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF)
    omega
  have hlen_cov : cover.length = covFF.length + covGG.length + covGF.length + covT.length := by
    simp [cover, List.length_append]; omega
  have hcovFF : covFF.length ≤ ((cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F)).toNat - 1) / 2 := by
    simp only [covFF, List.length_map]; rw [← hpF_eq]; exact hFF_len
  have hcovGG : covGG.length ≤ ((cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G)).toNat - 1) / 2 := by
    simp only [covGG, List.length_map]; rw [← hpG_eq]; exact hGG_len
  have hcovGF : covGF.length = (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat := by
    simp only [covGF, List.length_map]; exact hpGF_eq
  have hcovT : covT.length = 2 * b ^ k := by simp [covT, n]
  unfold distinctSumCount
  change (allConsecSums n seq).eraseDups.length ≤ _
  omega

/-! ## 5. Universal 3-Automaton Combinator & Concrete Certified Bounds (`MIN-ALL`, `MIN-5:3`, `MIN-DESIGN`; `BND-35 ✓`, `BND-36 ✓`, `CNT-22 ✓`) -/

theorem suppMargin_mono (X : Int → Int → Bool) (lo : Int) (w M1 M2 : Nat)
    (hM : M1 ≤ M2) (h : SuppMargin X lo w M2) : SuppMargin X lo w M1 := by
  intro x y hxy
  have ⟨h1, h2, h3, h4⟩ := h x y hxy
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem all_range_cov (b : Nat) (f : Nat → Nat → Int × Int) (D : List (Int × Int))
    (h : (List.range b).all (fun d0 => (List.range b).all (fun d1 => decide (f d0 d1 ∈ D))) = true) :
    ∀ d0 d1, d0 < b → d1 < b → f d0 d1 ∈ D := by
  intro d0 d1 h0 h1
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h d0 h0 d1 h1

theorem all_D_bounds (B_d : Nat) (D : List (Int × Int))
    (h : D.all (fun d => decide (-(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧
      -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int))) = true) :
    ∀ d ∈ D, -(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧ -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int) := by
  intro d hd
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h d hd

theorem all_D_neg (D : List (Int × Int))
    (h : D.all (fun p => decide (negPair p ∈ D)) = true) :
    ∀ p ∈ D, negPair p ∈ D := by
  intro p hp
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

theorem automaton_lyapunov_toNat (b M B_d R : Nat) (hb : 2 ≤ b) (hM : B_d ≤ (b - 1) * M) (hR : M < R)
    (D : List (Int × Int))
    (hD : ∀ d ∈ D, -(B_d : Int) ≤ d.1 ∧ d.1 ≤ (B_d : Int) ∧ -(B_d : Int) ≤ d.2 ∧ d.2 ≤ (B_d : Int))
    (resTbl : List (List (List (Int × Int)))) (htbl : buildResTable b D = resTbl)
    (states : List (List (Int × Int))) (mat : List (List Int)) (w : List Int) (P Q : Nat)
    (hauto : checkAutomaton b (lookupResTable resTbl) states M mat = true)
    (hlyap : checkLyapunov mat w P Q = true)
    (hwpos : 0 < wMinOf w) (hw2 : w[0]?.getD 0 ≤ 2 * wMinOf w)
    (hs0 : states[0]? = some [(0, 0)])
    (hinit : (states.map (fun S => if S.all (fun p => decide (p = (0, 0))) then (1 : Int) else 0)) =
             1 :: List.replicate (states.length - 1) 0) :
    ∀ K, (cntPat (expandP b D K) [(0, 0)] (-((R * b ^ K : Nat) : Int)) (2 * (R * b ^ K))).toNat * Q ^ K ≤
         2 * P ^ K := by
  have hauto' : checkAutomaton b (lookupResTable (buildResTable b D)) states M mat = true := by
    rw [htbl]; exact hauto
  have hbd := automaton_lyapunov_bound b M B_d R hb hM hR D hD states mat w P Q hauto' hlyap hs0 hinit
  intro K
  have hK := hbd K
  have hlo : -((R * b ^ K : Nat) : Int) = -(R : Int) * (b : Int) ^ K := by
    rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
  have hw : 2 * (R * b ^ K) = 2 * R * b ^ K := (Nat.mul_assoc 2 R (b ^ K)).symm
  rw [hlo, hw]
  let c := cntPat (expandP b D K) [(0, 0)] (-(R : Int) * (b : Int) ^ K) (2 * R * b ^ K)
  have hc_nn : 0 ≤ c := cntPat_nonneg _ _ _ _
  have hc_cast : (c.toNat : Int) = c := Int.toNat_of_nonneg hc_nn
  have h1 : wMinOf w * (c * (Q : Int) ^ K) ≤ wMinOf w * (2 * (P : Int) ^ K) := by
    have hmul : (w[0]?.getD 0) * (P : Int) ^ K ≤ (2 * wMinOf w) * (P : Int) ^ K :=
      Int.mul_le_mul_of_nonneg_right hw2 (Int.pow_nonneg (by omega))
    have e1 : wMinOf w * (c * (Q : Int) ^ K) = wMinOf w * c * (Q : Int) ^ K := (Int.mul_assoc _ _ _).symm
    have e2 : (2 * wMinOf w) * (P : Int) ^ K = wMinOf w * (2 * (P : Int) ^ K) := by
      rw [Int.mul_comm 2 (wMinOf w), Int.mul_assoc]
    rw [e1, ← e2]
    exact Int.le_trans hK hmul
  have h2 : c * (Q : Int) ^ K ≤ 2 * (P : Int) ^ K := Int.le_of_mul_le_mul_left h1 hwpos
  have h3 : ((c.toNat * Q ^ K : Nat) : Int) ≤ ((2 * P ^ K : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow, hc_cast, Int.natCast_mul, Int.natCast_pow]
    exact h2
  exact Int.ofNat_le.mp h3

private theorem half_mul_le_of_mul_le_two {a Qk Pk : Nat} (h : a * Qk ≤ 2 * Pk) :
    ((a - 1) / 2) * Qk ≤ Pk := by
  have h2a : 2 * ((a - 1) / 2) ≤ a := by omega
  have h1 : 2 * (((a - 1) / 2) * Qk) ≤ 2 * Pk := by
    calc 2 * (((a - 1) / 2) * Qk) = (2 * ((a - 1) / 2)) * Qk := (Nat.mul_assoc _ _ _).symm
      _ ≤ a * Qk := Nat.mul_le_mul_right Qk h2a
      _ ≤ 2 * Pk := h
  omega

/-- **Universal 3-Automaton Combinator (`minDigit_three_automata_bound`):**
    Combines `minDigit_planar_expansion_bound` with three certified overlap automata (`FF`, `GG`, `GF`)
    into an explicit all-`k` integer power bound directly on `E34OE.distinctSumCount`. -/
theorem minDigit_three_automata_bound (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (Q P_top : Nat)
    (D_F : List (Int × Int)) (B_F M_F R_F : Nat) (tbl_F : List (List (List (Int × Int))))
    (st_F : List (List (Int × Int))) (mat_F : List (List Int)) (w_F : List Int) (P_F : Nat)
    (D_G : List (Int × Int)) (B_G M_G R_G : Nat) (tbl_G : List (List (List (Int × Int))))
    (st_G : List (List (Int × Int))) (mat_G : List (List Int)) (w_G : List Int) (P_G : Nat)
    (D_GF : List (Int × Int)) (B_GF M_GF R_GF : Nat) (tbl_GF : List (List (List (Int × Int))))
    (st_GF : List (List (Int × Int))) (mat_GF : List (List Int)) (w_GF : List Int) (P_GF : Nat)
    (hMF1 : 1 ≤ M_F) (hMG1 : 1 ≤ M_G) (hMGF1 : 1 ≤ M_GF)
    (hMF : B_F ≤ (b - 1) * M_F) (hMG : B_G ≤ (b - 1) * M_G) (hMGF : B_GF ≤ (b - 1) * M_GF)
    (hRF : M_F < R_F) (hRG : M_G < R_G) (hRGF : M_GF < R_GF)
    (hPF : P_F ≤ P_top) (hPG : P_G ≤ P_top) (hPGF : P_GF ≤ P_top)
    (hFF_0 : (0, 0) ∈ D_F) (hGG_0 : (0, 0) ∈ D_G)
    (hFF_neg : ∀ p ∈ D_F, negPair p ∈ D_F) (hGG_neg : ∀ p ∈ D_G, negPair p ∈ D_G)
    (hFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffDigit b pi e d0 d1 ∈ D_F)
    (hGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggDigit b pi e d0 d1 ∈ D_G)
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfDigit b pi e d0 d1 ∈ D_GF)
    (hDF : ∀ d ∈ D_F, -(B_F : Int) ≤ d.1 ∧ d.1 ≤ (B_F : Int) ∧ -(B_F : Int) ≤ d.2 ∧ d.2 ≤ (B_F : Int))
    (hDG : ∀ d ∈ D_G, -(B_G : Int) ≤ d.1 ∧ d.1 ≤ (B_G : Int) ∧ -(B_G : Int) ≤ d.2 ∧ d.2 ≤ (B_G : Int))
    (hDGF : ∀ d ∈ D_GF, -(B_GF : Int) ≤ d.1 ∧ d.1 ≤ (B_GF : Int) ∧ -(B_GF : Int) ≤ d.2 ∧ d.2 ≤ (B_GF : Int))
    (htbl_F : buildResTable b D_F = tbl_F) (htbl_G : buildResTable b D_G = tbl_G) (htbl_GF : buildResTable b D_GF = tbl_GF)
    (hauto_F : checkAutomaton b (lookupResTable tbl_F) st_F M_F mat_F = true)
    (hauto_G : checkAutomaton b (lookupResTable tbl_G) st_G M_G mat_G = true)
    (hauto_GF : checkAutomaton b (lookupResTable tbl_GF) st_GF M_GF mat_GF = true)
    (hlyap_F : checkLyapunov mat_F w_F P_F Q = true)
    (hlyap_G : checkLyapunov mat_G w_G P_G Q = true)
    (hlyap_GF : checkLyapunov mat_GF w_GF P_GF Q = true)
    (hwpos_F : 0 < wMinOf w_F) (hwpos_G : 0 < wMinOf w_G) (hwpos_GF : 0 < wMinOf w_GF)
    (hw2_F : w_F[0]?.getD 0 ≤ 2 * wMinOf w_F)
    (hw2_G : w_G[0]?.getD 0 ≤ 2 * wMinOf w_G)
    (hw2_GF : w_GF[0]?.getD 0 ≤ 2 * wMinOf w_GF)
    (hs0_F : st_F[0]? = some [(0, 0)]) (hs0_G : st_G[0]? = some [(0, 0)]) (hs0_GF : st_GF[0]? = some [(0, 0)])
    (hinit_F : (st_F.map (fun S => if S.all (fun p => decide (p = (0, 0))) then (1 : Int) else 0)) =
               1 :: List.replicate (st_F.length - 1) 0)
    (hinit_G : (st_G.map (fun S => if S.all (fun p => decide (p = (0, 0))) then (1 : Int) else 0)) =
               1 :: List.replicate (st_G.length - 1) 0)
    (hinit_GF : (st_GF.map (fun S => if S.all (fun p => decide (p = (0, 0))) then (1 : Int) else 0)) =
                1 :: List.replicate (st_GF.length - 1) 0) :
    IsPerm (2 * b ^ k) (minDigitSeq b k pi e) ∧
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) * Q ^ k ≤
      P_F ^ k + P_G ^ k + 2 * P_GF ^ k + 2 * b ^ k * Q ^ k ∧
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) * Q ^ k ≤
      4 * P_top ^ k + 2 * b ^ k * Q ^ k := by
  have hb : 2 ≤ b := hpat.1
  have hperm := minDigit_isPerm b k pi e hpat
  have hsupp_F : SuppMargin (expandP b D_F k) (-((R_F * b ^ k : Nat) : Int)) (2 * (R_F * b ^ k)) 1 := by
    have h := expandP_suppMargin b M_F B_F R_F hb hMF hRF D_F hDF k
    have hlo : -(R_F : Int) * (b : Int) ^ k = -((R_F * b ^ k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
    have hw : 2 * R_F * b ^ k = 2 * (R_F * b ^ k) := Nat.mul_assoc 2 R_F (b ^ k)
    rw [hlo, hw] at h
    exact suppMargin_mono _ _ _ 1 M_F hMF1 h
  have hsupp_G : SuppMargin (expandP b D_G k) (-((R_G * b ^ k : Nat) : Int)) (2 * (R_G * b ^ k)) 1 := by
    have h := expandP_suppMargin b M_G B_G R_G hb hMG hRG D_G hDG k
    have hlo : -(R_G : Int) * (b : Int) ^ k = -((R_G * b ^ k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
    have hw : 2 * R_G * b ^ k = 2 * (R_G * b ^ k) := Nat.mul_assoc 2 R_G (b ^ k)
    rw [hlo, hw] at h
    exact suppMargin_mono _ _ _ 1 M_G hMG1 h
  have hsupp_GF : SuppMargin (expandP b D_GF k) (-((R_GF * b ^ k : Nat) : Int)) (2 * (R_GF * b ^ k)) 1 := by
    have h := expandP_suppMargin b M_GF B_GF R_GF hb hMGF hRGF D_GF hDGF k
    have hlo : -(R_GF : Int) * (b : Int) ^ k = -((R_GF * b ^ k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
    have hw : 2 * R_GF * b ^ k = 2 * (R_GF * b ^ k) := Nat.mul_assoc 2 R_GF (b ^ k)
    rw [hlo, hw] at h
    exact suppMargin_mono _ _ _ 1 M_GF hMGF1 h
  have hplan := minDigit_planar_expansion_bound b k hk pi e hpat D_F D_G D_GF
    hFF_0 hFF_neg hFF_cov hGG_0 hGG_neg hGG_cov hGF_cov
    (R_F * b ^ k) (R_G * b ^ k) (R_GF * b ^ k) hsupp_F hsupp_G hsupp_GF
  have hF_bd := automaton_lyapunov_toNat b M_F B_F R_F hb hMF hRF D_F hDF tbl_F htbl_F
    st_F mat_F w_F P_F Q hauto_F hlyap_F hwpos_F hw2_F hs0_F hinit_F k
  have hG_bd := automaton_lyapunov_toNat b M_G B_G R_G hb hMG hRG D_G hDG tbl_G htbl_G
    st_G mat_G w_G P_G Q hauto_G hlyap_G hwpos_G hw2_G hs0_G hinit_G k
  have hGF_bd := automaton_lyapunov_toNat b M_GF B_GF R_GF hb hMGF hRGF D_GF hDGF tbl_GF htbl_GF
    st_GF mat_GF w_GF P_GF Q hauto_GF hlyap_GF hwpos_GF hw2_GF hs0_GF hinit_GF k
  have hF_half := half_mul_le_of_mul_le_two hF_bd
  have hG_half := half_mul_le_of_mul_le_two hG_bd
  have hmul := Nat.mul_le_mul_right (Q ^ k) hplan
  simp only [Nat.add_mul] at hmul
  have htight : distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) * Q ^ k ≤
      P_F ^ k + P_G ^ k + 2 * P_GF ^ k + 2 * b ^ k * Q ^ k := by omega
  have htop_F : P_F ^ k ≤ P_top ^ k := Nat.pow_le_pow_left hPF k
  have htop_G : P_G ^ k ≤ P_top ^ k := Nat.pow_le_pow_left hPG k
  have htop_GF : P_GF ^ k ≤ P_top ^ k := Nat.pow_le_pow_left hPGF k
  exact ⟨hperm, htight, by omega⟩

/-! ### 5.1 Base-3 `PATTERNS[3]` (`CNT-20 ✓` end-to-end on `E34OE.distinctSumCount`, `O(n^{1.818424})`) -/

def base3_pi : Nat → Nat | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0
def base3_e  : Nat → Nat | 0 => 1 | 1 => 2 | _ => 0
private theorem base3_valid : ValidPattern 3 base3_pi base3_e :=
  validPattern_of_check 3 base3_pi base3_e (by decide)

private def base3_D_FF : List (Int × Int) := [(-2, -1), (-1, -1), (-1, 0), (0, 0), (1, 0), (1, 1), (2, 1)]
private def base3_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], []],
  [[(0, 0)], [(0, 0)], [(-1, -1)]],
  [[(-1, 0)], [(0, 0)], [(-1, -1)]]
]
private def base3_st_FF : List (List (Int × Int)) := [[(0, 0)]]
private def base3_mat_FF : List (List Int) := [[7]]
private def base3_w_FF : List Int := [1]

private def base3_D_GG : List (Int × Int) := [(-2, 0), (-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1), (2, 0)]
private def base3_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], []],
  [[(-1, 0)], [(0, 0)], [(0, -1)]],
  [[(0, 0)], [(-1, 0)], [(-1, -1)]]
]
private def base3_st_GG : List (List (Int × Int)) := [[(0, 0)]]
private def base3_mat_GG : List (List Int) := [[7]]
private def base3_w_GG : List Int := [1]

private def base3_D_GF : List (Int × Int) := [(-2, 1), (-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, 1), (2, 2)]
private def base3_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0), (0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def base3_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 0)]]
private def base3_mat_GF : List (List Int) := [[8, -1], [4, 1]]
private def base3_w_GF : List Int := [10000, -1569]

/-- Base-3 `PATTERNS[3]` (`CNT-20 ✓` end-to-end on `E34OE.distinctSumCount`, `O(n^{1.818424})`) -/
theorem base3_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 3 ^ k) (minDigitSeq 3 k base3_pi base3_e) ∧
    distinctSumCount (2 * 3 ^ k) (minDigitSeq 3 k base3_pi base3_e) * 10000 ^ k ≤
      70000 ^ k + 70000 ^ k + 2 * 73724 ^ k + 2 * 3 ^ k * 10000 ^ k ∧
    distinctSumCount (2 * 3 ^ k) (minDigitSeq 3 k base3_pi base3_e) * 10000 ^ k ≤
      4 * 73724 ^ k + 2 * 3 ^ k * 10000 ^ k := by
  exact minDigit_three_automata_bound 3 k hk base3_pi base3_e base3_valid 10000 73724
    base3_D_FF 2 1 2 base3_tbl_FF base3_st_FF base3_mat_FF base3_w_FF 70000
    base3_D_GG 2 1 2 base3_tbl_GG base3_st_GG base3_mat_GG base3_w_GG 70000
    base3_D_GF 2 1 2 base3_tbl_GF base3_st_GF base3_mat_GF base3_w_GF 73724
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)
    (all_D_neg _ (by decide)) (all_D_neg _ (by decide))
    (all_range_cov 3 _ _ (by decide)) (all_range_cov 3 _ _ (by decide)) (all_range_cov 3 _ _ (by decide))
    (all_D_bounds 2 _ (by decide)) (all_D_bounds 2 _ (by decide)) (all_D_bounds 2 _ (by decide))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 5.2 Base-14 `PATTERNS[14]` (`BND-35 ✓` certified end-to-end on `E34OE.distinctSumCount`, `O(n^{1.767721})`) -/

private theorem base14_bnd35_valid : ValidPattern 14 pat14_pi pat14_e :=
  validPattern_of_check 14 pat14_pi pat14_e (by decide)

private def base14_bnd35_D_FF : List (Int × Int) := [(-13, -11), (-12, -11), (-12, -10), (-11, -11), (-11, -10), (-11, -9), (-10, -11), (-10, -10), (-10, -9), (-9, -11), (-9, -9), (-8, -11), (-8, -8), (-7, -11), (-7, -10), (-7, -7), (-7, -1), (-6, -11), (-6, -10), (-6, -9), (-6, -6), (-6, 0), (-5, -11), (-5, -10), (-5, -9), (-5, -8), (-5, -3), (-5, 0), (-5, 1), (-4, -10), (-4, -9), (-4, -8), (-4, -3), (-4, -2), (-4, -1), (-4, 0), (-4, 1), (-4, 2), (-3, -9), (-3, -8), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -8), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -7), (-1, -1), (-1, 0), (-1, 2), (0, 0), (1, -2), (1, 0), (1, 1), (1, 7), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 8), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 8), (3, 9), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (4, 3), (4, 8), (4, 9), (4, 10), (5, -1), (5, 0), (5, 3), (5, 8), (5, 9), (5, 10), (5, 11), (6, 0), (6, 6), (6, 9), (6, 10), (6, 11), (7, 1), (7, 7), (7, 10), (7, 11), (8, 8), (8, 11), (9, 9), (9, 11), (10, 9), (10, 10), (10, 11), (11, 9), (11, 10), (11, 11), (12, 10), (12, 11), (13, 11)]
private def base14_bnd35_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [], [(-1, -1)], [], [], [], [(0, 0)], [], [], [], [], [(0, -1)], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [], [], [(0, 0)], [], [], [], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [], [], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [], [], [(-1, -1), (0, 0)], [], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, -1)]],
  [[(0, 0)], [], [], [(-1, -1)], [], [], [(-1, -1), (0, 0)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [], []],
  [[], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [], [(-1, -1), (0, 0)], [], [], [(0, 0)], [(0, 0)], [], [(-1, -1)]],
  [[(-1, 0)], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [(-1, -1), (0, 0)], [], [], [(0, 0)], [], []],
  [[(-1, 0)], [(-1, 0)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [], [(-1, -1), (0, 0)], [], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(-1, -1)], [], [], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [], [], [(-1, -1)], [], [], [], [(0, 0)], [], [(-1, -1)]]
]
private def base14_bnd35_st_FF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
private def base14_bnd35_mat_FF : List (List Int) := [[113, -9], [82, -2]]
private def base14_bnd35_w_FF : List Int := [1000000, -83195]

private def base14_bnd35_D_GG : List (Int × Int) := [(-13, -5), (-12, -5), (-12, -4), (-11, -5), (-11, -4), (-11, -3), (-10, -5), (-10, -4), (-10, -3), (-9, -5), (-9, -3), (-8, -5), (-8, -2), (-7, -5), (-7, -4), (-7, -1), (-7, 0), (-6, -5), (-6, -4), (-6, -3), (-6, 0), (-6, 1), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, 0), (-5, 1), (-5, 2), (-4, -5), (-4, -4), (-4, -3), (-4, -2), (-4, 0), (-4, 1), (-4, 2), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -2), (-1, -1), (-1, 0), (-1, 2), (0, 0), (1, -2), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, -2), (4, -1), (4, 0), (4, 2), (4, 3), (4, 4), (4, 5), (5, -2), (5, -1), (5, 0), (5, 2), (5, 3), (5, 4), (5, 5), (6, -1), (6, 0), (6, 3), (6, 4), (6, 5), (7, 0), (7, 1), (7, 4), (7, 5), (8, 2), (8, 5), (9, 3), (9, 5), (10, 3), (10, 4), (10, 5), (11, 3), (11, 4), (11, 5), (12, 4), (12, 5), (13, 5)]
private def base14_bnd35_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [], [], [(-1, -1)], [], [], [(0, -1)], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [], [(-1, -1)], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [], [], [(-1, -1)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(0, 0)], [], [], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [], [], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [(0, 0)], [], [], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)], [], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(0, 0)], [(0, 0)], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [(0, 0)], [], [], [], [], [], [], [(-1, -1)], [(-1, -1)]]
]
private def base14_bnd35_st_GG : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 0)]]
private def base14_bnd35_mat_GG : List (List Int) := [[107, -1], [84, 4]]
private def base14_bnd35_w_GG : List Int := [1000000, -9786]

private def base14_bnd35_D_GF : List (Int × Int) := [(-13, -3), (-12, -3), (-11, -3), (-10, -3), (-10, -2), (-9, -3), (-9, -2), (-9, -1), (-8, -2), (-8, -1), (-8, 0), (-7, -1), (-7, 0), (-7, 2), (-7, 7), (-6, 0), (-6, 2), (-6, 7), (-6, 8), (-5, 1), (-5, 2), (-5, 7), (-5, 8), (-4, 2), (-4, 3), (-4, 8), (-3, 2), (-3, 3), (-3, 4), (-3, 8), (-3, 9), (-2, 0), (-2, 2), (-2, 3), (-2, 4), (-2, 5), (-2, 6), (-2, 8), (-2, 9), (-2, 10), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (-1, 9), (-1, 10), (-1, 11), (-1, 12), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (1, 1), (1, 2), (1, 4), (1, 5), (1, 7), (1, 8), (1, 10), (1, 11), (1, 12), (1, 13), (2, 2), (2, 5), (2, 8), (2, 11), (2, 12), (2, 13), (3, 3), (3, 9), (3, 12), (3, 13), (4, 4), (4, 10), (4, 11), (4, 13), (5, 5), (5, 11), (5, 12), (5, 13), (6, 11), (6, 12), (6, 13), (7, 11), (7, 12), (7, 13), (8, 11), (8, 12), (8, 13), (9, 9), (9, 12), (9, 13), (10, 10), (10, 13), (11, 11), (12, 12), (13, 13)]
private def base14_bnd35_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [(0, 0)], [], [], [(0, 0)], [], [], [(0, 0)], [], [], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [(0, 0)], [], [], [], [], [], [(0, 0)], [], [(-1, -1)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [(0, 0)], [], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(0, 0)]],
  [[], [], [], [], [], [(0, 0)], [], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [], [], [], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [], [], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [(-1, 0)], [], [], [], [], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, 0)], [(-1, 0)], [(0, 0)], [], [], [(0, 0)], [(0, 0)]],
  [[], [], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, 0)], [], [(0, 0)], [], [], [(0, 0)]],
  [[], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(-1, 0)], [(-1, 0)], [], [(0, 0)], [], []],
  [[(-1, 0)], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def base14_bnd35_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)]]
private def base14_bnd35_mat_GF : List (List Int) := [[112, -9, 0], [84, -3, 1], [80, -4, 2]]
private def base14_bnd35_w_GF : List Int := [1000000, -83354, -809]

set_option maxRecDepth 4096 in
/-- Scope `MIN-ALL` / `MIN-DESIGN`: Base-14 `PATTERNS[14]` (`BND-35 ✓` certified end-to-end on `E34OE.distinctSumCount`, `O(n^{1.767721})`). -/
theorem base14_bnd35_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) ∧
    distinctSumCount (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) * 10000 ^ k ≤
      1061781 ^ k + 1061781 ^ k + 2 * 1049336 ^ k + 2 * 14 ^ k * 10000 ^ k ∧
    distinctSumCount (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) * 10000 ^ k ≤
      4 * 1061781 ^ k + 2 * 14 ^ k * 10000 ^ k := by
  exact minDigit_three_automata_bound 14 k hk pat14_pi pat14_e base14_bnd35_valid 10000 1061781
    base14_bnd35_D_FF 13 1 2 base14_bnd35_tbl_FF base14_bnd35_st_FF base14_bnd35_mat_FF base14_bnd35_w_FF 1061781
    base14_bnd35_D_GG 13 1 2 base14_bnd35_tbl_GG base14_bnd35_st_GG base14_bnd35_mat_GG base14_bnd35_w_GG 1061781
    base14_bnd35_D_GF 13 1 2 base14_bnd35_tbl_GF base14_bnd35_st_GF base14_bnd35_mat_GF base14_bnd35_w_GF 1049336
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)
    (all_D_neg _ (by decide)) (all_D_neg _ (by decide))
    (all_range_cov 14 _ _ (by decide)) (all_range_cov 14 _ _ (by decide)) (all_range_cov 14 _ _ (by decide))
    (all_D_bounds 13 _ (by decide)) (all_D_bounds 13 _ (by decide)) (all_D_bounds 13 _ (by decide))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 5.3 `digit_ov8`: Base-8 overlap-optimized 2-state construction (`MIN-ALL`, `MIN-5:3`, `O(n^{1.766655})`) -/

def base8_overlap_pi : Nat → Nat | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7 | _ => 0
def base8_overlap_e  : Nat → Nat | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | _ => 0
private theorem base8_overlap_valid : ValidPattern 8 base8_overlap_pi base8_overlap_e :=
  validPattern_of_check 8 base8_overlap_pi base8_overlap_e (by decide)

private def base8_overlap_D_FF : List (Int × Int) := [(-7, 0), (-6, 0), (-6, 1), (-5, -1), (-5, 1), (-5, 2), (-4, 0), (-4, 2), (-3, -2), (-3, 0), (-3, 1), (-3, 2), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (3, -2), (3, -1), (3, 0), (3, 2), (4, -2), (4, 0), (5, -2), (5, -1), (5, 1), (6, -1), (6, 0), (7, 0)]
private def base8_overlap_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], []],
  [[(-1, 0), (0, 0)], [(0, 0)], [], [], [], [], [(0, -1)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0), (0, 0)], [(0, 0)], [], [], [], [(0, -1)], [(0, -1)]],
  [[(0, 0)], [(-1, 0)], [(-1, 0), (0, 0)], [], [], [], [(0, -1)], [(-1, -1), (0, -1)]],
  [[(-1, 0), (0, 0)], [], [(-1, 0)], [], [], [], [(0, -1)], []],
  [[(-1, 0)], [(-1, 0), (0, 0)], [(-1, 0)], [], [], [], [(-1, -1), (0, -1)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(-1, -1)], [(-1, -1), (0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, -1)]]
]
private def base8_overlap_st_FF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 0)]]
private def base8_overlap_mat_FF : List (List Int) := [[43, -11], [28, -2]]
private def base8_overlap_w_FF : List Int := [1000000, -300706]

private def base8_overlap_D_GG : List (Int × Int) := [(-7, -4), (-6, -4), (-6, -3), (-5, -5), (-5, -3), (-5, -2), (-4, -4), (-4, -2), (-3, -3), (-3, -2), (-3, 0), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2), (3, 3), (4, 2), (4, 4), (5, 2), (5, 3), (5, 5), (6, 3), (6, 4), (7, 4)]
private def base8_overlap_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [], [(-1, -1)], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [(-1, -1), (0, 0)], [], [(-1, -1)], [(-1, -1)], []],
  [[], [], [(0, 0)], [], [(-1, -1), (0, 0)], [], [(-1, -1)], []],
  [[(-1, 0)], [], [(0, 0)], [(0, 0)], [], [(-1, -1), (0, 0)], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [], [(-1, -1)], [(-1, -1)]]
]
private def base8_overlap_st_GG : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
private def base8_overlap_mat_GG : List (List Int) := [[41, -3], [28, -2]]
private def base8_overlap_w_GG : List Int := [100000, -7326]

private def base8_overlap_D_GF : List (Int × Int) := [(-7, 3), (-6, 3), (-5, 2), (-5, 3), (-4, 2), (-4, 3), (-3, 1), (-3, 3), (-3, 5), (-2, 1), (-2, 2), (-2, 5), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 1), (1, 3), (1, 5), (1, 7), (2, 2), (2, 3), (2, 6), (3, 3), (3, 4), (3, 7), (4, 4), (4, 5), (5, 5), (6, 6), (7, 7)]
private def base8_overlap_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [], [(-1, 0), (0, 0)], [], [(0, 0)], [], [(0, 0)]],
  [[], [], [(0, 0)], [(-1, 0), (0, 0)], [], [], [(0, 0)], []],
  [[], [], [(-1, 0)], [(-1, 0), (0, 0)], [(0, 0)], [], [], [(0, 0)]],
  [[], [], [(-1, 0)], [(-1, 0)], [(0, 0)], [(0, 0)], [], []],
  [[], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0), (0, 0)], [], []],
  [[], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def base8_overlap_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 0)]]
private def base8_overlap_mat_GF : List (List Int) := [[42, -4], [25, 1]]
private def base8_overlap_w_GF : List Int := [1000000, -104176]

/-- Scope `MIN-ALL` / `MIN-5:3` / `MIN-DESIGN`: `digit_ov8`, 2-state overlap-optimized base-8 construction (`O(n^{1.766655})`, strictly `5:3`). -/
theorem base8_overlap_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) ∧
    FixedParityZero (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) ∧
    pairDefect 2 (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) = 0 ∧
    distinctSumCount (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) * 10000 ^ k ≤
      345803 ^ k + 389488 ^ k + 2 * 393957 ^ k + 2 * 8 ^ k * 10000 ^ k ∧
    distinctSumCount (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) * 10000 ^ k ≤
      4 * 393957 ^ k + 2 * 8 ^ k * 10000 ^ k := by
  have ⟨hperm, htight, htop⟩ := minDigit_three_automata_bound 8 k hk base8_overlap_pi base8_overlap_e base8_overlap_valid 10000 393957
    base8_overlap_D_FF 7 1 2 base8_overlap_tbl_FF base8_overlap_st_FF base8_overlap_mat_FF base8_overlap_w_FF 345803
    base8_overlap_D_GG 7 1 2 base8_overlap_tbl_GG base8_overlap_st_GG base8_overlap_mat_GG base8_overlap_w_GG 389488
    base8_overlap_D_GF 7 1 2 base8_overlap_tbl_GF base8_overlap_st_GF base8_overlap_mat_GF base8_overlap_w_GF 393957
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)
    (all_D_neg _ (by decide)) (all_D_neg _ (by decide))
    (all_range_cov 8 _ _ (by decide)) (all_range_cov 8 _ _ (by decide)) (all_range_cov 8 _ _ (by decide))
    (all_D_bounds 7 _ (by decide)) (all_D_bounds 7 _ (by decide)) (all_D_bounds 7 _ (by decide))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hd2_1 : pairDefect 2 (2 * 8) (minDigitSeq 8 1 base8_overlap_pi base8_overlap_e) = 0 := by decide
  have hd2 : pairDefect 2 (2 * 8 ^ k) (minDigitSeq 8 k base8_overlap_pi base8_overlap_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 8 k 2 hk (by omega) (by decide) base8_overlap_pi base8_overlap_e base8_overlap_valid).2.2.2.2
    rw [hsc, hd2_1, Nat.mul_zero]
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 8 ^ k) _ hd2
  exact ⟨hperm, h53, hd2, htight, htop⟩

/-! ### 5.4 `digit_ov12`: Base-12 overlap-optimized 4-block construction (`MIN-ALL`, `MIN-5:3`, `BND-36 ✓`, `O(n^{1.765014})`) -/

def base12_overlap_pi : Nat → Nat | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 7 | 4 => 9 | 5 => 8 | 6 => 10 | 7 => 11 | 8 => 3 | 9 => 2 | 10 => 0 | 11 => 1 | _ => 0
def base12_overlap_e  : Nat → Nat | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 11 | _ => 0
private theorem base12_overlap_valid : ValidPattern 12 base12_overlap_pi base12_overlap_e :=
  validPattern_of_check 12 base12_overlap_pi base12_overlap_e (by decide)

private def base12_overlap_D_FF : List (Int × Int) := [(-11, -10), (-10, -10), (-10, -9), (-9, -10), (-9, -9), (-8, -10), (-8, -8), (-7, -10), (-7, -9), (-7, -7), (-7, 0), (-6, -10), (-6, -9), (-6, -8), (-6, 0), (-6, 1), (-5, -10), (-5, -9), (-5, -8), (-5, -1), (-5, 0), (-5, 1), (-4, -10), (-4, -8), (-4, 0), (-3, -10), (-3, -9), (-3, -7), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -9), (-2, -8), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -8), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 8), (2, -1), (2, 0), (2, 1), (2, 2), (2, 8), (2, 9), (3, -1), (3, 0), (3, 1), (3, 2), (3, 7), (3, 9), (3, 10), (4, 0), (4, 8), (4, 10), (5, -1), (5, 0), (5, 1), (5, 8), (5, 9), (5, 10), (6, -1), (6, 0), (6, 8), (6, 9), (6, 10), (7, 0), (7, 7), (7, 9), (7, 10), (8, 8), (8, 10), (9, 9), (9, 10), (10, 9), (10, 10), (11, 10)]
private def base12_overlap_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(-1, -1)], [], [], [], [], [], [(0, 0)], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [], [], [], [], [(0, 0)], [(0, 0)], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(0, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], []],
  [[(-1, 0), (0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)]],
  [[(-1, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [(-1, -1)], [(-1, -1)], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [(-1, -1)], [], [], [], [], [], [(0, 0)], [(-1, -1)]]
]
private def base12_overlap_st_FF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)], [(0, 0), (0, 1)]]
private def base12_overlap_mat_FF : List (List Int) := [[85, -4, -3, 0], [52, 4, 0, 4], [56, -2, 0, 0], [40, 4, 0, 6]]
private def base12_overlap_w_FF : List Int := [1000000, -51723, -37452, -2791]

private def base12_overlap_D_GG : List (Int × Int) := [(-11, -6), (-10, -6), (-10, -5), (-9, -6), (-9, -5), (-8, -6), (-8, -4), (-7, -6), (-7, -5), (-7, -3), (-7, -2), (-6, -6), (-6, -5), (-6, -4), (-6, -2), (-6, -1), (-5, -5), (-5, -4), (-5, -2), (-5, -1), (-4, -4), (-4, -2), (-4, 0), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (5, 1), (5, 2), (5, 4), (5, 5), (6, 1), (6, 2), (6, 4), (6, 5), (6, 6), (7, 2), (7, 3), (7, 5), (7, 6), (8, 4), (8, 6), (9, 5), (9, 6), (10, 5), (10, 6), (11, 6)]
private def base12_overlap_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [(-1, -1)], [(-1, -1)], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [], [], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], []],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], []],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)]],
  [[], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [], [], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1)], [], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)]]
]
private def base12_overlap_st_GG : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
private def base12_overlap_mat_GG : List (List Int) := [[77, -1], [54, 0]]
private def base12_overlap_w_GG : List Int := [1000000, -13107]

private def base12_overlap_D_GF : List (Int × Int) := [(-11, -5), (-10, -5), (-9, -5), (-9, -4), (-8, -4), (-8, -3), (-7, -3), (-7, -1), (-7, 5), (-6, -2), (-6, -1), (-6, 5), (-5, -1), (-5, 0), (-5, 4), (-5, 5), (-5, 6), (-4, 0), (-4, 1), (-4, 4), (-4, 5), (-4, 6), (-4, 7), (-3, 1), (-3, 5), (-3, 7), (-3, 9), (-2, 1), (-2, 2), (-2, 5), (-2, 6), (-2, 9), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (-1, 9), (-1, 10), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 1), (1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (2, 2), (2, 6), (2, 9), (2, 10), (2, 11), (3, 3), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 8), (4, 9), (4, 10), (4, 11), (5, 9), (5, 11), (6, 10), (6, 11), (7, 10), (7, 11), (8, 10), (8, 11), (9, 9), (9, 11), (10, 10), (11, 11)]
private def base12_overlap_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1), (0, 0)], [], [(0, 0)], [], [(0, 0)]],
  [[], [], [(0, 0)], [], [], [], [(0, 0)], [(-1, -1)], [], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [(0, 0)], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [], [(-1, 0)], [], [], [], [(-1, -1), (0, 0)], [], [(-1, -1), (0, 0)]],
  [[], [], [], [], [], [(-1, 0)], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [], [], [], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0), (0, 0)], [], [(0, 0)]],
  [[], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def base12_overlap_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)]]
private def base12_overlap_mat_GF : List (List Int) := [[88, -10, -1], [59, -4, 0], [57, -4, 2]]
private def base12_overlap_w_GF : List Int := [1000000, -118004, -12769]

/-- Scope `MIN-ALL` / `MIN-5:3` / `MIN-DESIGN`: `digit_ov12`, 4-block overlap-optimized base-12 construction (`BND-36 ✓`, `O(n^{1.765014})`, strictly `5:3`). -/
theorem base12_overlap_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) ∧
    FixedParityZero (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) ∧
    pairDefect 2 (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) = 0 ∧
    distinctSumCount (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) * 10000 ^ k ≤
      801015 ^ k + 762923 ^ k + 2 * 803100 ^ k + 2 * 12 ^ k * 10000 ^ k ∧
    distinctSumCount (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) * 10000 ^ k ≤
      4 * 803100 ^ k + 2 * 12 ^ k * 10000 ^ k := by
  have ⟨hperm, htight, htop⟩ := minDigit_three_automata_bound 12 k hk base12_overlap_pi base12_overlap_e base12_overlap_valid 10000 803100
    base12_overlap_D_FF 11 1 2 base12_overlap_tbl_FF base12_overlap_st_FF base12_overlap_mat_FF base12_overlap_w_FF 801015
    base12_overlap_D_GG 11 1 2 base12_overlap_tbl_GG base12_overlap_st_GG base12_overlap_mat_GG base12_overlap_w_GG 762923
    base12_overlap_D_GF 11 1 2 base12_overlap_tbl_GF base12_overlap_st_GF base12_overlap_mat_GF base12_overlap_w_GF 803100
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide)
    (all_D_neg _ (by decide)) (all_D_neg _ (by decide))
    (all_range_cov 12 _ _ (by decide)) (all_range_cov 12 _ _ (by decide)) (all_range_cov 12 _ _ (by decide))
    (all_D_bounds 11 _ (by decide)) (all_D_bounds 11 _ (by decide)) (all_D_bounds 11 _ (by decide))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hd2_1 : pairDefect 2 (2 * 12) (minDigitSeq 12 1 base12_overlap_pi base12_overlap_e) = 0 := by decide
  have hd2 : pairDefect 2 (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 12 k 2 hk (by omega) (by decide) base12_overlap_pi base12_overlap_e base12_overlap_valid).2.2.2.2
    rw [hsc, hd2_1, Nat.mul_zero]
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 12 ^ k) _ hd2
  exact ⟨hperm, h53, hd2, htight, htop⟩

/-- Scope `MIN-5:3`: For every `k ≥ 1`, there exists a strictly `5:3` (`FixedParityZero`, `z_0 = 3h + 1`)
    permutation of `{1, …, 2·12^k}` with `S * 10000^k ≤ 4 * 803100^k + 2·12^k * 10000^k = O(n^{1.765014})`,
    tightening `CNT-18 ✓`'s `five_three_no_quadratic_floor` (`1.8062`) to match `BND-36 ✓` (`MIN-ALL`). -/
theorem five_three_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    ∃ π : Nat → Nat,
      let h := 6 * 12 ^ (k - 1)
      IsPerm (4 * h) π ∧
      FixedParityZero (4 * h) π ∧
      clsQ 2 π 0 (4 * h + 1) = 3 * h + 1 ∧
      distinctSumCount (4 * h) π * 10000 ^ k ≤ 4 * 803100 ^ k + (4 * h) * 10000 ^ k := by
  have ⟨hperm, h53, hd2, _, htop⟩ := base12_overlap_automaton_bound k hk
  have hn : 2 * 12 ^ k = 4 * (6 * 12 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega
  refine ⟨minDigitSeq 12 k base12_overlap_pi base12_overlap_e, ?_, ?_, ?_, ?_⟩
  · simpa [hn] using hperm
  · simpa [hn] using h53
  · have hdef_id := defect_add_two_cls0 2 (by omega) (2 * 12 ^ k) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e)
    have hkt := keepTotal_perm_mul 2 (12 ^ k) (by omega) (minDigitSeq 12 k base12_overlap_pi base12_overlap_e) hperm
    rw [hd2, hkt, hn] at hdef_id
    have hpow : 12 ^ k = 2 * (6 * 12 ^ (k - 1)) := by omega
    omega
  · simpa [hn] using htop

/-! ## Axiom Audit -/

#print axioms accumRow_sound
#print axioms automaton_lyapunov_bound
#print axioms minDigit_planar_expansion_bound
#print axioms minDigit_three_automata_bound
#print axioms base3_automaton_bound
#print axioms base14_bnd35_automaton_bound
#print axioms base8_overlap_automaton_bound
#print axioms base12_overlap_automaton_bound
#print axioms five_three_automaton_bound

end E34DigitAutomatonBounds

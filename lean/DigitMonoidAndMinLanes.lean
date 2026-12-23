/-
DigitMonoidAndMinLanes.lean — Init-only Core Lean 4.37.0 formalization of:
  1. Exact Tensor-Product Monoid Law on `ValidPattern` (`validPattern_tensor`, `tensorPi_assoc`,
     `tensorE_assoc`), Exact Structural Collapse of 2-Periodic and `p`-Periodic Alternating-Level
     `METH-43` Constructions (`alt2MinDigitSeq_eq_tensor_minDigitSeq`,
     `periodicMinDigitSeq_eq_foldTensor_minDigitSeq`, settling `METH-108`'s periodic alternating-level
     question), and Right-Ideal `q`-Colour / `5:3` Heredity (`tensor_defect_right_scale`,
     `tensor_preserves_fixedParityZero`).
  2. Sharp `triSqrt` (`16/9`) Planar Bichromatic Floor Completion (`digit_single_level_FF_GF_triSqrt`,
     `digit_single_level_GG_GF_triSqrt`, `digit_single_level_max_triSqrt`,
     `digit_multilevel_GG_GF_triSqrt`).
  3. First Explicit Quantitative `MIN-LANES` Balanced Floor per `N` Settling `METH-93 (3)` and
     `minimum_working_theory.md` §2 / §6 (3) / §9 / §11 (`balanced_block_intra_lane_floor`,
     `one_block_balanced_lane_floor`, `meth91_multiblock_balanced_lane_floor`,
     `general_unequal_multiblock_balanced_lane_floor`, `max_width_two_multiblock_balanced_lane_floor`),
     plus Exact `1/4` Optimum for `N = 2` Balanced Designs (`two_lane_balanced_block_floor`,
     `two_lane_balanced_exact_quarter_floor`, settling `N = 2` of `minimum_working_theory.md` §6 (4)
     across `#34`, `2v + 1`, and all affine readings `A0 * v + B0`).
  4. New Base-16 Counter-Sloped 2-State Champion `digit_ov16c` Breaking `BND-36 ✓` (`digit_ov12`,
     `1.765014`) and `CNT-39 ✓` (`base16_overlap_automaton_bound`, `five_three_base16_automaton_bound`,
     `base16_design_bound`, `base16_every_n_bound`, `base16_fiveThree_every_n_bound`): certified
     `O(n^{1.763454})` (`log_{16}(1328647/10000) ≈ 1.76345351`, exact `log_{16}((133 + √17617)/2) ≈
     1.76345303`) along `n = 2 · 16^k`, at every `n ≥ 32` in `#34` and `2v + 1`, and at every
     `n ≡ 0, 1 (mod 4)` (`n ≥ 64`) in `MIN-5:3`.

Scopes (`SCOPES.md` §§1, 6):
  - `MIN-DESIGN`, `MIN-ALL`, `MIN-5:3`: Section 1 (`ValidPattern` tensor monoid, alternating-level
    collapse, right-ideal `q`-colour and `FixedParityZero` heredity) & Section 2 (`triSqrt` floors).
  - `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`: Section 3 (explicit `1/(2 N²)` floor
    for all 1-block and multi-block balanced `N`-lane designs, `1/N²` floor for width-`≤ 2` blocks,
    and sharp `1/4` floor at `N = 2`).
  - `MIN-ALL`, `MIN-ODD-ALL`, `MIN-5:3`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`: Section 4
    (`digit_ov16c` overlap-automaton and every-`n` variable-lane `O(n^{1.763454})` upper bounds).

Standard (`COLLABORATING.md` §11):
  Init-only Core Lean `v4.37.0`, ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`, ZERO `AnalyticBridge`,
  ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings.
-/

import BichromaticMinFloor
import VarLaneCount

set_option autoImplicit false

namespace E34DigitMonoidAndMinLanes

open E34OE
open E34FiveThreeTuples
open E34QColourMoment
open E34QColourAtomicDefect
open E34DigitAdditiveDefect
open E34DigitAutomatonBounds
open E34BichromaticMinFloor

/-! ## Preliminary Init-Only Polymorphic List & Prefix-Sum Helpers -/

private theorem nodup_map_on' {α β : Type} (f : α → β) (L : List α) (hnd : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun u hu v hv => hinj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv))⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfeq⟩ := hm
    have heq := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hfeq.symm
    exact hnd.1 (heq ▸ hb)

private theorem nodup_append_of_disjoint' {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2 → False) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => by simpa using h2
  | a :: as, l2, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, nodup_append_of_disjoint' h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rintro (h_as | h_l2)
    · exact h1.1 h_as
    · exact hdisj a (List.mem_cons_self ..) h_l2

private def removeFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => if b = a then bs else b :: removeFirst a bs

private theorem removeFirst_length_add_one (a : Nat) :
    ∀ (xs : List Nat), a ∈ xs → (removeFirst a xs).length + 1 = xs.length
  | [], h => by simp at h
  | b :: bs, hm => by
    unfold removeFirst
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, List.length_cons]
    · simp only [hba, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | htail
      · exact absurd rfl hba
      · have ih := removeFirst_length_add_one a bs htail
        omega

private theorem mem_removeFirst_of_ne (a x : Nat) (hne : x ≠ a) :
    ∀ (xs : List Nat), x ∈ xs → x ∈ removeFirst a xs
  | [], h => by simp at h
  | b :: bs, hm => by
    unfold removeFirst
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte]
      rcases List.mem_cons.mp hm with rfl | htail
      · exact absurd hba hne
      · exact htail
    · simp only [hba, ↓reduceIte]
      rcases List.mem_cons.mp hm with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem b (mem_removeFirst_of_ne a x hne bs htail)

private theorem nodup_length_le_of_subset' :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ removeFirst a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_removeFirst_of_ne a x hne l2 (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset' as (removeFirst a l2) hnd.2 hsub'
    have her := removeFirst_length_add_one a l2 ha
    simp only [List.length_cons]
    omega

private theorem mem_eraseDups_of_mem' {x : Nat} {l : List Nat} (hx : x ∈ l) : x ∈ l.eraseDups := by
  have haux : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n → x ∈ xs → x ∈ xs.eraseDups := by
    intro n
    induction n with
    | zero =>
      intro xs hlen hm
      cases xs with
      | nil => simp at hm
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hm
      cases xs with
      | nil => simp at hm
      | cons a as =>
        rw [List.eraseDups_cons]
        rcases List.mem_cons.mp hm with rfl | htail
        · exact List.mem_cons_self ..
        · by_cases hxa : x = a
          · subst hxa; exact List.mem_cons_self ..
          · apply List.mem_cons_of_mem
            have hflen : (as.filter (fun b => !b == a)).length ≤ n := by
              have hle := List.length_filter_le (fun b => !b == a) as
              simp only [List.length_cons] at hlen
              omega
            apply ih _ hflen
            exact List.mem_filter.mpr ⟨htail, by simp [BEq.beq, hxa]⟩
  exact haux l.length l (Nat.le_refl _) hx

private theorem sumTo_split' (f : Nat → Nat) (a : Nat) :
    ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b
  | 0 => by simp [sumTo]
  | b + 1 => by
    rw [← Nat.add_assoc a b 1]
    simp only [sumTo]
    rw [sumTo_split' f a b]
    omega

private theorem sumTo_const' (c : Nat) : ∀ m, sumTo (fun _ => c) m = m * c
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, sumTo_const' c m, Nat.add_mul, Nat.one_mul]

private theorem natCast_add' (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  omega

private theorem natCast_mul' : ∀ (a b : Nat), ((a * b : Nat) : Int) = (a : Int) * (b : Int)
  | _, 0 => by simp
  | a, b + 1 => by
    rw [Nat.mul_succ, natCast_add', natCast_mul' a b]
    have hb1 : ((b + 1 : Nat) : Int) = (b : Int) + 1 := by omega
    rw [hb1, Int.mul_add, Int.mul_one]

/-! ## Section 1: Exact Tensor-Product Monoid Law on `ValidPattern`, Periodic Alternating-Level
    Collapse (`METH-108`), & Right-Ideal `q`-Colour / `5:3` Heredity -/

/-- Tensor composition of lower-digit permutations `pi1` (base `b1`, upper digit `u / b2`) and
    `pi2` (base `b2`, lower digit `u % b2`). -/
def tensorPi (b2 : Nat) (pi1 pi2 : Nat → Nat) (u : Nat) : Nat :=
  b2 * pi1 (u / b2) + pi2 (u % b2)

/-- Tensor composition of upper-carry maps `e1` (base `b1`) and `e2` (base `b2`):
    has `b1` counter-sloped `b2`-plateaus `b2 * (b1 - 1 - pi1(u1)) + e2(u0)` for `u0 < b2 - 1`,
    punctuated by `b1 - 1` carry steps `b2 * e1(u1)` at `u0 = b2 - 1` (`u1 < b1 - 1`). -/
def tensorE (b1 b2 : Nat) (pi1 e1 e2 : Nat → Nat) (u : Nat) : Nat :=
  if u % b2 = b2 - 1 then
    b2 * e1 (u / b2)
  else
    b2 * (b1 - 1 - pi1 (u / b2)) + e2 (u % b2)

private theorem div_lt_of_lt_mul_comm {u b1 b2 : Nat} (hb2 : 0 < b2) (hu : u < b1 * b2) :
    u / b2 < b1 :=
  (Nat.div_lt_iff_lt_mul hb2).mpr hu

private theorem mul_add_lt_mul {b1 b2 q r : Nat} (hq : q < b1) (hr : r < b2) :
    b2 * q + r < b1 * b2 := by
  have h1 : b2 * (q + 1) ≤ b2 * b1 := Nat.mul_le_mul_left b2 hq
  have h2 : b2 * q + b2 = b2 * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : b2 * b1 = b1 * b2 := Nat.mul_comm b2 b1
  omega

/-- **Theorem 1a (`validPattern_tensor` — Scope `MIN-DESIGN`):**
    Valid `METH-43` digit patterns are closed under arbitrary mixed-base tensor composition:
    if `ValidPattern b1 pi1 e1` and `ValidPattern b2 pi2 e2`, then
    `ValidPattern (b1 * b2) (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)`. -/
theorem validPattern_tensor (b1 b2 : Nat) (pi1 e1 pi2 e2 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    ValidPattern (b1 * b2) (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  have hB : 2 ≤ b1 * b2 := by
    have : 2 * 2 ≤ b1 * b2 := Nat.mul_le_mul hb1 hb2
    omega
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `tensorPi u < b1 * b2`
    intro u hu
    unfold tensorPi
    have hq : u / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu
    have hr : u % b2 < b2 := Nat.mod_lt u (by omega)
    exact mul_add_lt_mul (h1.2.1 _ hq) (h2.2.1 _ hr)
  · -- `tensorPi` injective on `[0, b1 * b2)`
    intro u1 u2 hu1 hu2 heq
    unfold tensorPi at heq
    have hq1 : u1 / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu1
    have hq2 : u2 / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu2
    have hr1 : u1 % b2 < b2 := Nat.mod_lt u1 (by omega)
    have hr2 : u2 % b2 < b2 := Nat.mod_lt u2 (by omega)
    have hp1 : pi2 (u1 % b2) < b2 := h2.2.1 _ hr1
    have hp2 : pi2 (u2 % b2) < b2 := h2.2.1 _ hr2
    have hm1 : (b2 * pi1 (u1 / b2) + pi2 (u1 % b2)) % b2 = pi2 (u1 % b2) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
    have hm2 : (b2 * pi1 (u2 / b2) + pi2 (u2 % b2)) % b2 = pi2 (u2 % b2) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
    have hpi2_eq : pi2 (u1 % b2) = pi2 (u2 % b2) := by rw [← hm1, ← hm2, heq]
    have hrem : u1 % b2 = u2 % b2 := h2.2.2.1 _ _ hr1 hr2 hpi2_eq
    rw [hpi2_eq] at heq
    have hmul : b2 * pi1 (u1 / b2) = b2 * pi1 (u2 / b2) := Nat.add_right_cancel heq
    have hquot : u1 / b2 = u2 / b2 :=
      h1.2.2.1 _ _ hq1 hq2 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b2) hmul)
    have d1 := Nat.div_add_mod u1 b2
    have d2 := Nat.div_add_mod u2 b2
    rw [hquot, hrem] at d1
    omega
  · -- `tensorPi` surjective onto `[0, b1 * b2)`
    intro v hv
    have hvq : v / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hv
    have hvr : v % b2 < b2 := Nat.mod_lt v (by omega)
    obtain ⟨q, hq, hpq⟩ := h1.2.2.2.1 (v / b2) hvq
    obtain ⟨r, hr, hpr⟩ := h2.2.2.2.1 (v % b2) hvr
    refine ⟨b2 * q + r, mul_add_lt_mul hq hr, ?_⟩
    unfold tensorPi
    have hd : (b2 * q + r) / b2 = q := by
      rw [Nat.mul_add_div (by omega : 0 < b2), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hm : (b2 * q + r) % b2 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [hd, hm, hpq, hpr]
    exact Nat.div_add_mod v b2
  · -- `1 ≤ tensorE u ∧ tensorE u < b1 * b2` for `u < b1 * b2 - 1`
    intro u hu
    unfold tensorE
    have hq : u / b2 < b1 := div_lt_of_lt_mul_comm (by omega) (by omega)
    have hr : u % b2 < b2 := Nat.mod_lt u (by omega)
    by_cases hlast : u % b2 = b2 - 1
    · simp only [hlast, ↓reduceIte]
      have hq_lt : u / b2 < b1 - 1 := by
        by_cases hok : u / b2 < b1 - 1
        · exact hok
        · exfalso
          have hq_eq : u / b2 = b1 - 1 := by omega
          have hdiv := Nat.div_add_mod u b2
          rw [hq_eq, hlast] at hdiv
          have hprod : b2 * (b1 - 1) + b2 = b1 * b2 := by
            calc b2 * (b1 - 1) + b2 = b2 * ((b1 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = b2 * b1 := by congr 1; omega
              _ = b1 * b2 := Nat.mul_comm b2 b1
          omega
      have he1 := h1.2.2.2.2.1 (u / b2) hq_lt
      have hlo : 2 * 1 ≤ b2 * e1 (u / b2) := Nat.mul_le_mul hb2 he1.1
      have hhi : b2 * e1 (u / b2) < b2 * b1 :=
        (Nat.mul_lt_mul_left (by omega : 0 < b2)).mpr he1.2
      have hcomm : b2 * b1 = b1 * b2 := Nat.mul_comm b2 b1
      omega
    · simp only [hlast, ↓reduceIte]
      have he2 := h2.2.2.2.2.1 (u % b2) (by omega)
      have hpi1 := h1.2.1 (u / b2) hq
      have hhi := mul_add_lt_mul (show b1 - 1 - pi1 (u / b2) < b1 by omega) he2.2
      omega
  · -- `tensorE` injective on `[0, b1 * b2 - 1)`
    intro u1 u2 hu1 hu2 heq
    unfold tensorE at heq
    have hq1 : u1 / b2 < b1 := div_lt_of_lt_mul_comm (by omega) (by omega)
    have hq2 : u2 / b2 < b1 := div_lt_of_lt_mul_comm (by omega) (by omega)
    have hr1 : u1 % b2 < b2 := Nat.mod_lt u1 (by omega)
    have hr2 : u2 % b2 < b2 := Nat.mod_lt u2 (by omega)
    by_cases c1 : u1 % b2 = b2 - 1 <;> by_cases c2 : u2 % b2 = b2 - 1
    · simp only [c1, c2, ↓reduceIte] at heq
      have hprod : b2 * (b1 - 1) + b2 = b1 * b2 := by
        calc b2 * (b1 - 1) + b2 = b2 * ((b1 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = b1 * b2 := by rw [show b1 - 1 + 1 = b1 by omega, Nat.mul_comm]
      have hq1_lt : u1 / b2 < b1 - 1 := by
        by_cases hok : u1 / b2 < b1 - 1
        · exact hok
        · exfalso
          have hq1_eq : u1 / b2 = b1 - 1 := by omega
          have hdiv := Nat.div_add_mod u1 b2
          rw [hq1_eq, c1] at hdiv
          omega
      have hq2_lt : u2 / b2 < b1 - 1 := by
        by_cases hok : u2 / b2 < b1 - 1
        · exact hok
        · exfalso
          have hq2_eq : u2 / b2 = b1 - 1 := by omega
          have hdiv := Nat.div_add_mod u2 b2
          rw [hq2_eq, c2] at hdiv
          omega
      have he1_eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b2) heq
      have hq_eq := h1.2.2.2.2.2.1 _ _ hq1_lt hq2_lt he1_eq
      have d1 := Nat.div_add_mod u1 b2
      have d2 := Nat.div_add_mod u2 b2
      rw [hq_eq, c1] at d1
      rw [c2] at d2
      omega
    · simp only [c1, c2, ↓reduceIte] at heq
      have he2 := h2.2.2.2.2.1 (u2 % b2) (by omega)
      have hm1 : (b2 * e1 (u1 / b2)) % b2 = 0 := Nat.mul_mod_right b2 _
      have hm2 : (b2 * (b1 - 1 - pi1 (u2 / b2)) + e2 (u2 % b2)) % b2 = e2 (u2 % b2) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he2.2]
      rw [heq] at hm1
      omega
    · simp only [c1, c2, ↓reduceIte] at heq
      have he1 := h2.2.2.2.2.1 (u1 % b2) (by omega)
      have hm1 : (b2 * (b1 - 1 - pi1 (u1 / b2)) + e2 (u1 % b2)) % b2 = e2 (u1 % b2) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he1.2]
      have hm2 : (b2 * e1 (u2 / b2)) % b2 = 0 := Nat.mul_mod_right b2 _
      rw [heq] at hm1
      omega
    · simp only [c1, c2, ↓reduceIte] at heq
      have he1 := h2.2.2.2.2.1 (u1 % b2) (by omega)
      have he2 := h2.2.2.2.2.1 (u2 % b2) (by omega)
      have hm1 : (b2 * (b1 - 1 - pi1 (u1 / b2)) + e2 (u1 % b2)) % b2 = e2 (u1 % b2) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he1.2]
      have hm2 : (b2 * (b1 - 1 - pi1 (u2 / b2)) + e2 (u2 % b2)) % b2 = e2 (u2 % b2) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he2.2]
      have he2_eq : e2 (u1 % b2) = e2 (u2 % b2) := by rw [← hm1, ← hm2, heq]
      have hr_eq : u1 % b2 = u2 % b2 :=
        h2.2.2.2.2.2.1 _ _ (by omega) (by omega) he2_eq
      rw [he2_eq] at heq
      have hmul : b2 * (b1 - 1 - pi1 (u1 / b2)) = b2 * (b1 - 1 - pi1 (u2 / b2)) :=
        Nat.add_right_cancel heq
      have hsub : b1 - 1 - pi1 (u1 / b2) = b1 - 1 - pi1 (u2 / b2) := by
        by_cases hlt : b1 - 1 - pi1 (u1 / b2) < b1 - 1 - pi1 (u2 / b2)
        · have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < b2); omega
        · by_cases hgt : b1 - 1 - pi1 (u2 / b2) < b1 - 1 - pi1 (u1 / b2)
          · have := Nat.mul_lt_mul_of_pos_left hgt (by omega : 0 < b2); omega
          · omega
      have hp1 := h1.2.1 (u1 / b2) hq1
      have hp2 := h1.2.1 (u2 / b2) hq2
      have hq_eq := h1.2.2.1 _ _ hq1 hq2 (by omega)
      have d1 := Nat.div_add_mod u1 b2
      have d2 := Nat.div_add_mod u2 b2
      rw [hq_eq, hr_eq] at d1
      omega
  · -- `tensorE` surjective onto `[1, b1 * b2)`
    intro v hv1 hv2
    by_cases hdiv : v % b2 = 0
    · let w := v / b2
      have hw_eq : b2 * w = v := by
        have h := Nat.div_add_mod v b2
        change b2 * w + v % b2 = v at h
        omega
      have hw1 : 1 ≤ w := by
        cases hw0 : w with
        | zero => rw [hw0, Nat.mul_zero] at hw_eq; omega
        | succ w' => exact Nat.succ_pos w'
      have hw2 : w < b1 := div_lt_of_lt_mul_comm (by omega) hv2
      obtain ⟨q, hq, heq⟩ := h1.2.2.2.2.2.2 w hw1 hw2
      have hu_lt : b2 * q + (b2 - 1) < b1 * b2 - 1 := by
        have hle : b2 * (q + 1) ≤ b2 * (b1 - 1) := Nat.mul_le_mul_left b2 hq
        have hexp1 : b2 * q + b2 = b2 * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have hexp2 : b2 * (b1 - 1) + b2 = b1 * b2 := by
          calc b2 * (b1 - 1) + b2 = b2 * ((b1 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = b1 * b2 := by rw [show b1 - 1 + 1 = b1 by omega, Nat.mul_comm]
        omega
      refine ⟨b2 * q + (b2 - 1), hu_lt, ?_⟩
      unfold tensorE
      have hd : (b2 * q + (b2 - 1)) / b2 = q := by
        rw [Nat.mul_add_div (by omega : 0 < b2), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm : (b2 * q + (b2 - 1)) % b2 = b2 - 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hm, hd, ↓reduceIte, heq, hw_eq]
    · let w := v / b2
      have hw : w < b1 := div_lt_of_lt_mul_comm (by omega) hv2
      have hvr : v % b2 < b2 := Nat.mod_lt v (by omega)
      have hsub_lt : b1 - 1 - w < b1 :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega : b1 - 1 < b1)
      obtain ⟨q, hq, hpq⟩ := h1.2.2.2.1 (b1 - 1 - w) hsub_lt
      obtain ⟨r, hr, her⟩ := h2.2.2.2.2.2.2 (v % b2) (by omega) hvr
      have hu_lt : b2 * q + r < b1 * b2 - 1 := by
        have hle : b2 * (q + 1) ≤ b2 * b1 := Nat.mul_le_mul_left b2 hq
        have hexp1 : b2 * q + b2 = b2 * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have hcomm : b2 * b1 = b1 * b2 := Nat.mul_comm b2 b1
        omega
      refine ⟨b2 * q + r, hu_lt, ?_⟩
      unfold tensorE
      have hd : (b2 * q + r) / b2 = q := by
        rw [Nat.mul_add_div (by omega : 0 < b2), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm : (b2 * q + r) % b2 = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hne : r ≠ b2 - 1 := by omega
      simp only [hm, hd, hne, ↓reduceIte, hpq, her]
      have hsub : b1 - 1 - (b1 - 1 - w) = w := by omega
      rw [hsub]
      exact Nat.div_add_mod v b2

/-! ### 1.1 One-Step Mixed-Base Composition & True Semigroup/Monoid Associativity -/

/-- One mixed-base lower-digit step `j ↦ b * V (j / b) + pi (j % b)` on top of an upper `V`. -/
def stepDigitVal (b : Nat) (pi V : Nat → Nat) (j : Nat) : Nat :=
  b * V (j / b) + pi (j % b)

/-- One mixed-base upper-carry step on top of `(B, V, Y)`. -/
def stepYVal (B b : Nat) (_pi e V Y : Nat → Nat) (j : Nat) : Nat :=
  if j % b = b - 1 then
    b * Y (j / b)
  else
    2 * B * b - (b - e (j % b)) - b * V (j / b)

private theorem div_mod_decomp (j b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    (j / b2) / b1 = j / (b1 * b2) ∧
    (j / b2) % b1 = (j % (b1 * b2)) / b2 ∧
    j % b2 = (j % (b1 * b2)) % b2 := by
  have hB : 0 < b1 * b2 := Nat.mul_pos hb1 hb2
  let q := j / (b1 * b2)
  let u := j % (b1 * b2)
  have hu : u < b1 * b2 := Nat.mod_lt j hB
  let u1 := u / b2
  let u0 := u % b2
  have hu1 : u1 < b1 := div_lt_of_lt_mul_comm hb2 hu
  have hu0 : u0 < b2 := Nat.mod_lt u hb2
  have hj_eq : j = b2 * (b1 * q + u1) + u0 := by
    have h1 : (b1 * b2) * q + u = j := Nat.div_add_mod j (b1 * b2)
    have h2 : b2 * u1 + u0 = u := Nat.div_add_mod u b2
    have h3 : (b1 * b2) * q = b2 * (b1 * q) := by
      rw [Nat.mul_comm b1 b2, Nat.mul_assoc]
    rw [Nat.mul_add]; omega
  have hjb2_div : j / b2 = b1 * q + u1 := by
    rw [hj_eq, Nat.mul_add_div hb2, Nat.div_eq_of_lt hu0, Nat.add_zero]
  have hjb2_mod : j % b2 = u0 := by
    rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu0]
  refine ⟨?_, ?_, hjb2_mod⟩
  · rw [hjb2_div, Nat.mul_add_div hb1, Nat.div_eq_of_lt hu1, Nat.add_zero]
  · rw [hjb2_div, Nat.mul_add_mod, Nat.mod_eq_of_lt hu1]

private theorem mod_prod_eq_pred_iff (u b1 b2 : Nat) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2)
    (hu : u < b1 * b2) :
    u = b1 * b2 - 1 ↔ (u / b2 = b1 - 1 ∧ u % b2 = b2 - 1) := by
  have hu1 : u / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu
  have hu0 : u % b2 < b2 := Nat.mod_lt u (by omega)
  have hdiv := Nat.div_add_mod u b2
  have hprod : b2 * (b1 - 1) + (b2 - 1) = b1 * b2 - 1 := by
    have h1 : b2 * (b1 - 1) + b2 = b1 * b2 := by
      calc b2 * (b1 - 1) + b2 = b2 * ((b1 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = b1 * b2 := by rw [show b1 - 1 + 1 = b1 by omega, Nat.mul_comm]
    omega
  constructor
  · intro heq
    have hle1 : b2 * (u / b2) ≤ b2 * (b1 - 1) := Nat.mul_le_mul_left b2 (by omega)
    by_cases hq : u / b2 = b1 - 1
    · exact ⟨hq, by omega⟩
    · exfalso
      have hlt : b2 * (u / b2 + 1) ≤ b2 * (b1 - 1) := Nat.mul_le_mul_left b2 (by omega)
      have hexp : b2 * (u / b2) + b2 = b2 * (u / b2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
  · rintro ⟨hq, hr⟩
    rw [hq, hr] at hdiv
    omega

theorem stepDigitVal_comp (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (pi1 pi2 V : Nat → Nat) (j : Nat) :
    stepDigitVal b2 pi2 (stepDigitVal b1 pi1 V) j =
      stepDigitVal (b1 * b2) (tensorPi b2 pi1 pi2) V j := by
  obtain ⟨hd1, hd2, hd3⟩ := div_mod_decomp j b1 b2 hb1 hb2
  unfold stepDigitVal tensorPi
  rw [hd1, hd2, hd3, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b2 b1]
  omega

theorem stepYVal_comp (B b1 b2 : Nat) (_hB : 1 ≤ B) (pi1 e1 pi2 e2 V Y : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2)
    (hV : ∀ q, q < B → V q < B) (j : Nat) (hj : j < B * (b1 * b2)) :
    stepYVal (B * b1) b2 pi2 e2 (stepDigitVal b1 pi1 V) (stepYVal B b1 pi1 e1 V Y) j =
      stepYVal B (b1 * b2) (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) V Y j := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  have hBprod : 0 < b1 * b2 := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hd1, hd2, hd3⟩ := div_mod_decomp j b1 b2 (by omega) (by omega)
  let q := j / (b1 * b2)
  let u := j % (b1 * b2)
  have hq : q < B := (Nat.div_lt_iff_lt_mul hBprod).mpr hj
  have hu : u < b1 * b2 := Nat.mod_lt j hBprod
  have hVq : V q < B := hV q hq
  have hu1 : u / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu
  have hu0 : u % b2 < b2 := Nat.mod_lt u (by omega)
  have hiff := mod_prod_eq_pred_iff u b1 b2 hb1 hb2 hu
  unfold stepYVal stepDigitVal tensorE
  change (if j % b2 = b2 - 1 then
      b2 * (if (j / b2) % b1 = b1 - 1 then b1 * Y ((j / b2) / b1)
            else 2 * B * b1 - (b1 - e1 ((j / b2) % b1)) - b1 * V ((j / b2) / b1))
    else
      2 * (B * b1) * b2 - (b2 - e2 (j % b2)) - b2 * (b1 * V ((j / b2) / b1) + pi1 ((j / b2) % b1))) =
    if u = b1 * b2 - 1 then (b1 * b2) * Y q
    else 2 * B * (b1 * b2) - (b1 * b2 - (if u % b2 = b2 - 1 then b2 * e1 (u / b2)
      else b2 * (b1 - 1 - pi1 (u / b2)) + e2 (u % b2))) - (b1 * b2) * V q
  rw [hd1, hd2, hd3]
  change (if u % b2 = b2 - 1 then
      b2 * (if u / b2 = b1 - 1 then b1 * Y q
            else 2 * B * b1 - (b1 - e1 (u / b2)) - b1 * V q)
    else
      2 * (B * b1) * b2 - (b2 - e2 (u % b2)) - b2 * (b1 * V q + pi1 (u / b2))) = _
  have h2Bb : 2 * (B * b1) * b2 = 2 * B * (b1 * b2) := by
    rw [← Nat.mul_assoc 2 B b1, Nat.mul_assoc (2 * B) b1 b2]
  by_cases c0 : u % b2 = b2 - 1
  · by_cases c1 : u / b2 = b1 - 1
    · have hu_last : u = b1 * b2 - 1 := hiff.mpr ⟨c1, c0⟩
      simp only [c0, c1, ↓reduceIte]
      simp only [hu_last, ↓reduceIte]
      rw [← Nat.mul_assoc, Nat.mul_comm b2 b1]
    · have hu_nlast : u ≠ b1 * b2 - 1 := fun h => c1 (hiff.mp h).1
      simp only [c0, c1, hu_nlast, ↓reduceIte]
      have he1 := h1.2.2.2.2.1 (u / b2) (by omega)
      have hVle : b1 * (V q + 1) ≤ b1 * B := Nat.mul_le_mul_left b1 hVq
      have hBcomm : b1 * B = B * b1 := Nat.mul_comm b1 B
      have h1_exp : b1 * V q + b1 = b1 * (V q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hbig : (b1 - e1 (u / b2)) + b1 * V q ≤ 2 * B * b1 := by
        have : B * b1 ≤ 2 * B * b1 := by rw [Nat.mul_assoc 2]; omega
        omega
      rw [Nat.sub_sub, Nat.mul_sub_left_distrib]
      rw [Nat.mul_add, Nat.mul_sub_left_distrib]
      have hm1 : b2 * (2 * B * b1) = 2 * B * (b1 * b2) := by
        calc b2 * (2 * B * b1) = (2 * B * b1) * b2 := Nat.mul_comm _ _
          _ = 2 * B * (b1 * b2) := Nat.mul_assoc _ _ _
      have hm2 : b2 * b1 = b1 * b2 := Nat.mul_comm b2 b1
      have hm3 : b2 * (b1 * V q) = (b1 * b2) * V q := by
        rw [← Nat.mul_assoc, Nat.mul_comm b2 b1]
      rw [hm1, hm2, hm3, ← Nat.sub_sub]
  · have hu_nlast : u ≠ b1 * b2 - 1 := fun h => c0 (hiff.mp h).2
    simp only [c0, hu_nlast, ↓reduceIte]
    have he2 := h2.2.2.2.2.1 (u % b2) (by omega)
    have hpi1 := h1.2.1 (u / b2) hu1
    rw [h2Bb, Nat.mul_add, ← Nat.mul_assoc b2 b1, Nat.mul_comm b2 b1]
    have hsub_id : b1 * b2 - (b2 * (b1 - 1 - pi1 (u / b2)) + e2 (u % b2)) =
        (b2 - e2 (u % b2)) + b2 * pi1 (u / b2) := by
      have hsum : b2 * (b1 - 1 - pi1 (u / b2)) + b2 + b2 * pi1 (u / b2) = b1 * b2 := by
        have hs : (b1 - 1 - pi1 (u / b2)) + 1 + pi1 (u / b2) = b1 := by omega
        calc b2 * (b1 - 1 - pi1 (u / b2)) + b2 + b2 * pi1 (u / b2)
            = b2 * ((b1 - 1 - pi1 (u / b2)) + 1 + pi1 (u / b2)) := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = b2 * b1 := by rw [hs]
          _ = b1 * b2 := Nat.mul_comm b2 b1
      omega
    rw [hsub_id]
    omega

/-- **Theorem 1b (`tensorPi_assoc` & `tensorE_assoc` — Scope `MIN-DESIGN`):**
    Tensor composition of `ValidPattern` is strictly associative on its domain (`[0, b1*b2*b3)` for
    `tensorPi` and `[0, b1*b2*b3 - 1)` for `tensorE`), forming an exact mixed-base semigroup. -/
theorem tensorPi_assoc (b2 b3 : Nat) (hb2 : 0 < b2) (hb3 : 0 < b3)
    (pi1 pi2 pi3 : Nat → Nat) (u : Nat) :
    tensorPi b3 (tensorPi b2 pi1 pi2) pi3 u =
      tensorPi (b2 * b3) pi1 (tensorPi b3 pi2 pi3) u := by
  obtain ⟨hd1, hd2, hd3⟩ := div_mod_decomp u b2 b3 hb2 hb3
  unfold tensorPi
  rw [hd1, hd2, hd3, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b3 b2]
  omega

theorem tensorE_assoc (b1 b2 b3 : Nat) (pi1 e1 pi2 e2 pi3 e3 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) (h3 : ValidPattern b3 pi3 e3)
    (u : Nat) (hu : u < b1 * b2 * b3 - 1) :
    tensorE (b1 * b2) b3 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) e3 u =
      tensorE b1 (b2 * b3) pi1 e1 (tensorE b2 b3 pi2 e2 e3) u := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  have hb3 : 2 ≤ b3 := h3.1
  obtain ⟨hd1, hd2, hd3⟩ := div_mod_decomp u b2 b3 (by omega) (by omega)
  let r23 := u % (b2 * b3)
  have hr23 : r23 < b2 * b3 := Nat.mod_lt u (Nat.mul_pos (by omega) (by omega))
  have hiff23 := mod_prod_eq_pred_iff r23 b2 b3 hb2 hb3 hr23
  unfold tensorE tensorPi
  rw [hd1, hd2, hd3]
  change (if r23 % b3 = b3 - 1 then
      b3 * (if r23 / b3 = b2 - 1 then b2 * e1 (u / (b2 * b3))
            else b2 * (b1 - 1 - pi1 (u / (b2 * b3))) + e2 (r23 / b3))
    else
      b3 * (b1 * b2 - 1 - (b2 * pi1 (u / (b2 * b3)) + pi2 (r23 / b3))) + e3 (r23 % b3)) =
    if r23 = b2 * b3 - 1 then (b2 * b3) * e1 (u / (b2 * b3))
    else (b2 * b3) * (b1 - 1 - pi1 (u / (b2 * b3))) +
      (if r23 % b3 = b3 - 1 then b3 * e2 (r23 / b3)
       else b3 * (b2 - 1 - pi2 (r23 / b3)) + e3 (r23 % b3))
  have hq1 : u / (b2 * b3) < b1 :=
    div_lt_of_lt_mul_comm (Nat.mul_pos (by omega) (by omega))
      (by rw [← Nat.mul_assoc]; omega)
  have hq2 : r23 / b3 < b2 := div_lt_of_lt_mul_comm (by omega) hr23
  have hp1 := h1.2.1 _ hq1
  have hp2 := h2.2.1 _ hq2
  by_cases c3 : r23 % b3 = b3 - 1
  · by_cases c2 : r23 / b3 = b2 - 1
    · have hlast : r23 = b2 * b3 - 1 := hiff23.mpr ⟨c2, c3⟩
      simp only [c3, c2, ↓reduceIte]
      simp only [hlast, ↓reduceIte]
      rw [← Nat.mul_assoc, Nat.mul_comm b3 b2]
    · have hnlast : r23 ≠ b2 * b3 - 1 := fun h => c2 (hiff23.mp h).1
      simp only [c3, c2, hnlast, ↓reduceIte]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b3 b2]
  · have hnlast : r23 ≠ b2 * b3 - 1 := fun h => c3 (hiff23.mp h).2
    simp only [c3, hnlast, ↓reduceIte]
    have hid : b1 * b2 - 1 - (b2 * pi1 (u / (b2 * b3)) + pi2 (r23 / b3)) =
        b2 * (b1 - 1 - pi1 (u / (b2 * b3))) + (b2 - 1 - pi2 (r23 / b3)) := by
      have hs1 : b2 * (b1 - 1 - pi1 (u / (b2 * b3))) + b2 + b2 * pi1 (u / (b2 * b3)) = b1 * b2 := by
        have hs : (b1 - 1 - pi1 (u / (b2 * b3))) + 1 + pi1 (u / (b2 * b3)) = b1 := by omega
        calc b2 * (b1 - 1 - pi1 (u / (b2 * b3))) + b2 + b2 * pi1 (u / (b2 * b3))
            = b2 * ((b1 - 1 - pi1 (u / (b2 * b3))) + 1 + pi1 (u / (b2 * b3))) := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = b2 * b1 := by rw [hs]
          _ = b1 * b2 := Nat.mul_comm b2 b1
      omega
    rw [hid, Nat.mul_add, ← Nat.mul_assoc b3 b2, Nat.mul_comm b3 b2, Nat.add_assoc]

/-! ### 1.2 Exact Structural Collapse of 2-Periodic & `p`-Periodic Alternating Levels (`METH-108`) -/

/-- Lower-digit recursion for 2-periodic alternating levels: `(b1, pi1, e1)` on upper steps and
    `(b2, pi2, e2)` on lower steps across `2 * k` levels (total pairs `(b1 * b2) ^ k`). -/
def alt2DigitVal (b1 : Nat) (pi1 : Nat → Nat) (b2 : Nat) (pi2 : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, j => stepDigitVal b2 pi2 (stepDigitVal b1 pi1 (alt2DigitVal b1 pi1 b2 pi2 k)) j

/-- Upper-carry recursion for 2-periodic alternating levels across `2 * k` levels. -/
def alt2YVal (b1 : Nat) (pi1 e1 : Nat → Nat) (b2 : Nat) (pi2 e2 : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 2
  | k + 1, j =>
    let V := alt2DigitVal b1 pi1 b2 pi2 k
    let Y := alt2YVal b1 pi1 e1 b2 pi2 e2 k
    stepYVal ((b1 * b2) ^ k * b1) b2 pi2 e2 (stepDigitVal b1 pi1 V)
      (stepYVal ((b1 * b2) ^ k) b1 pi1 e1 V Y) j

/-- The 2-periodic alternating-level `METH-43` digit sequence of length `2 * (b1 * b2) ^ k`. -/
def alt2MinDigitSeq (b1 : Nat) (pi1 e1 : Nat → Nat) (b2 : Nat) (pi2 e2 : Nat → Nat)
    (k idx : Nat) : Nat :=
  if idx % 2 = 0 then
    1 + alt2DigitVal b1 pi1 b2 pi2 k (idx / 2)
  else
    alt2YVal b1 pi1 e1 b2 pi2 e2 k (idx / 2)

theorem alt2DigitVal_eq_tensor (b1 b2 : Nat) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (pi1 pi2 : Nat → Nat) :
    ∀ k j, alt2DigitVal b1 pi1 b2 pi2 k j = digitVal (b1 * b2) k (tensorPi b2 pi1 pi2) j
  | 0, _ => rfl
  | k + 1, j => by
    simp only [alt2DigitVal, stepDigitVal_comp b1 b2 hb1 hb2]
    unfold stepDigitVal
    rw [alt2DigitVal_eq_tensor b1 b2 hb1 hb2 pi1 pi2 k (j / (b1 * b2))]
    rfl

theorem alt2YVal_eq_tensor (b1 b2 : Nat) (pi1 e1 pi2 e2 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    ∀ k j, j < (b1 * b2) ^ k →
      alt2YVal b1 pi1 e1 b2 pi2 e2 k j =
        yVal (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) j
  | 0, _, _ => rfl
  | k + 1, j, hj => by
    have hb1 : 2 ≤ b1 := h1.1
    have hb2 : 2 ≤ b2 := h2.1
    have hpatT := validPattern_tensor b1 b2 pi1 e1 pi2 e2 h1 h2
    have hBk : 1 ≤ (b1 * b2) ^ k := pow_pos_of_ge2 (b1 * b2) k hpatT.1
    have hj' : j < (b1 * b2) ^ k * (b1 * b2) := by rwa [Nat.pow_succ] at hj
    have hVeq : alt2DigitVal b1 pi1 b2 pi2 k = digitVal (b1 * b2) k (tensorPi b2 pi1 pi2) := by
      funext x; exact alt2DigitVal_eq_tensor b1 b2 (by omega) (by omega) pi1 pi2 k x
    have hVlt : ∀ q, q < (b1 * b2) ^ k → alt2DigitVal b1 pi1 b2 pi2 k q < (b1 * b2) ^ k := by
      intro q hq; rw [hVeq]; exact digitVal_lt (b1 * b2) _ _ hpatT k q hq
    simp only [alt2YVal]
    rw [stepYVal_comp ((b1 * b2) ^ k) b1 b2 hBk pi1 e1 pi2 e2 _ _ h1 h2 hVlt j hj']
    unfold stepYVal
    have hq_lt : j / (b1 * b2) < (b1 * b2) ^ k :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr hj'
    rw [alt2YVal_eq_tensor b1 b2 pi1 e1 pi2 e2 h1 h2 k (j / (b1 * b2)) hq_lt, hVeq]
    simp only [yVal]
    have h2pow : 2 * (b1 * b2) ^ k * (b1 * b2) = 2 * (b1 * b2) ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h2pow]

/-- **Theorem 1c (`alt2MinDigitSeq_same_eq_minDigitSeq` — Homogeneous Sanity Identity):**
    When `(b1, pi1, e1) = (b2, pi2, e2) = (b, pi, e)`, `alt2MinDigitSeq` agrees identically with
    `minDigitSeq b (2 * k) pi e`. -/
theorem alt2MinDigitSeq_same_eq_minDigitSeq (b : Nat) (pi e : Nat → Nat)
    (_hpat : ValidPattern b pi e) (k : Nat) :
    ∀ idx, idx < 2 * (b * b) ^ k →
      alt2MinDigitSeq b pi e b pi e k idx = minDigitSeq b (2 * k) pi e idx := by
  have hpow_eq : ∀ m, (b * b) ^ m = b ^ (2 * m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  have hV : ∀ m j, alt2DigitVal b pi b pi m j = digitVal b (2 * m) pi j := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro j
      simp only [alt2DigitVal, stepDigitVal, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, digitVal]
      rw [ih (j / b / b)]
  have hY : ∀ m j, alt2YVal b pi e b pi e m j = yVal b (2 * m) pi e j := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro j
      simp only [alt2YVal, stepYVal, stepDigitVal, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, yVal]
      rw [ih (j / b / b), hV m (j / b / b), hpow_eq m]
      have hp1 : 2 * b ^ (2 * m) * b = 2 * b ^ (2 * m + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hp2 : 2 * (b ^ (2 * m) * b) * b = 2 * b ^ (2 * m + 1 + 1) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      have hdv : digitVal b (2 * m + 1) pi (j / b) =
          b * digitVal b (2 * m) pi (j / b / b) + pi (j / b % b) := rfl
      rw [hp1, hp2, hdv]
  intro idx _
  unfold alt2MinDigitSeq minDigitSeq xVal
  rw [hV k (idx / 2), hY k (idx / 2)]

/-- **Theorem 1d (`alt2MinDigitSeq_eq_tensor_minDigitSeq` — Exact Structural Collapse of 2-Periodic
    Alternating Levels, Settling `METH-108`'s Alternating-Level Route; Scopes `MIN-DESIGN`, `MIN-ALL`):**
    For ANY `ValidPattern b1 pi1 e1`, ANY `ValidPattern b2 pi2 e2`, and ANY `k : Nat`:
    1. `alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k` is a permutation of `{1, …, 2 * (b1 * b2) ^ k}`;
    2. It is **pointwise identical** on `[0, 2 * (b1 * b2) ^ k)` to the single homogeneous base-`(b1 * b2)`
       digit sequence `minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)`;
    3. Hence both sequences have identical `distinctSumCount` in `#34`, `2v + 1`, and every affine
       reading `A0 * v + B0`. -/
theorem alt2MinDigitSeq_eq_tensor_minDigitSeq (b1 b2 k : Nat) (pi1 e1 pi2 e2 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    (∀ i, i < 2 * (b1 * b2) ^ k →
      alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k i =
        minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) i) ∧
    IsPerm (2 * (b1 * b2) ^ k) (alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k) ∧
    (∀ A0 B0,
      distinctSumCount (2 * (b1 * b2) ^ k)
        (fun i => A0 * alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k i + B0) =
      distinctSumCount (2 * (b1 * b2) ^ k)
        (fun i => A0 * minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) i + B0)) := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  have hpatT := validPattern_tensor b1 b2 pi1 e1 pi2 e2 h1 h2
  have hpt : ∀ i, i < 2 * (b1 * b2) ^ k →
      alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k i =
        minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) i := by
    intro i hi
    unfold alt2MinDigitSeq minDigitSeq xVal
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [alt2DigitVal_eq_tensor b1 b2 (by omega) (by omega) pi1 pi2 k (i / 2)]
    · simp only [hev, ↓reduceIte]
      exact alt2YVal_eq_tensor b1 b2 pi1 e1 pi2 e2 h1 h2 k (i / 2) (by omega)
  have hpermT := minDigit_isPerm (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) hpatT
  have hpermA : IsPerm (2 * (b1 * b2) ^ k) (alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; rw [hpt i hi]; exact hpermT.1 i hi
    · intro i1 i2 hi1 hi2 heq
      rw [hpt i1 hi1, hpt i2 hi2] at heq
      exact hpermT.2.1 i1 i2 hi1 hi2 heq
    · intro y hy1 hy2
      obtain ⟨i, hi, hy⟩ := hpermT.2.2 y hy1 hy2
      exact ⟨i, hi, by rw [hpt i hi, hy]⟩
  refine ⟨hpt, hpermA, ?_⟩
  intro A0 B0
  exact E34VarLaneCount.distinctSumCount_congr' (2 * (b1 * b2) ^ k) _ _
    (fun i hi => by rw [hpt i hi])

/-- Level specification `(b, pi, e)` for arbitrary `p`-periodic mixed-base digit towers. -/
structure LevelSpec where
  b  : Nat
  pi : Nat → Nat
  e  : Nat → Nat

/-- Validity predicate for a `LevelSpec`. -/
def LevelSpec.Valid (L : LevelSpec) : Prop :=
  ValidPattern L.b L.pi L.e

/-- Tensor product `L1 ⊗ L2` (`L1` upper, `L2` lower). -/
def LevelSpec.tensor (L1 L2 : LevelSpec) : LevelSpec :=
  { b  := L1.b * L2.b
    pi := tensorPi L2.b L1.pi L2.pi
    e  := tensorE L1.b L2.b L1.pi L1.e L2.e }

/-- Folded tensor product of a non-empty period `L0 :: rest` (top-down left fold). -/
def foldTensorLevels (L0 : LevelSpec) : List LevelSpec → LevelSpec
  | [] => L0
  | L :: Ls => foldTensorLevels (L0.tensor L) Ls

theorem foldTensorLevels_valid (L0 : LevelSpec) (h0 : L0.Valid) :
    ∀ Ls, (∀ L ∈ Ls, L.Valid) → (foldTensorLevels L0 Ls).Valid
  | [], _ => h0
  | L :: Ls, hLs =>
    foldTensorLevels_valid (L0.tensor L)
      (validPattern_tensor L0.b L.b L0.pi L0.e L.pi L.e h0 (hLs L (List.mem_cons_self ..)))
      Ls (fun M hM => hLs M (List.mem_cons_of_mem L hM))

/-- Mixed-base product of bases along a list of `LevelSpec`s (top-down left fold from `B0`). -/
def prodBasesFrom (B0 : Nat) : List LevelSpec → Nat
  | [] => B0
  | L :: Ls => prodBasesFrom (B0 * L.b) Ls

/-- Apply a list of mixed-base levels top-down to an upper `(B0, V0, Y0)` state. -/
def applyLevelsV (V0 : Nat → Nat) : List LevelSpec → Nat → Nat
  | [] => V0
  | L :: Ls => applyLevelsV (stepDigitVal L.b L.pi V0) Ls

def applyLevelsY (B0 : Nat) (V0 Y0 : Nat → Nat) : List LevelSpec → Nat → Nat
  | [] => Y0
  | L :: Ls =>
    applyLevelsY (B0 * L.b) (stepDigitVal L.b L.pi V0) (stepYVal B0 L.b L.pi L.e V0 Y0) Ls

/-- `p`-periodic mixed-base `METH-43` sequence repeating the non-empty period `L0 :: rest` for `k`
    periods (`p * k` levels total). -/
def periodicDigitVal (L0 : LevelSpec) (rest : List LevelSpec) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, j => applyLevelsV (periodicDigitVal L0 rest k) (L0 :: rest) j

def periodicYVal (L0 : LevelSpec) (rest : List LevelSpec) : Nat → Nat → Nat
  | 0, _ => 2
  | k + 1, j =>
    let B := (foldTensorLevels L0 rest).b ^ k
    applyLevelsY B (periodicDigitVal L0 rest k) (periodicYVal L0 rest k) (L0 :: rest) j

def periodicMinDigitSeq (L0 : LevelSpec) (rest : List LevelSpec) (k idx : Nat) : Nat :=
  if idx % 2 = 0 then
    1 + periodicDigitVal L0 rest k (idx / 2)
  else
    periodicYVal L0 rest k (idx / 2)

private theorem prodBasesFrom_zero : ∀ (Ks : List LevelSpec), prodBasesFrom 0 Ks = 0
  | [] => rfl
  | _ :: Ks => by dsimp only [prodBasesFrom]; rw [Nat.zero_mul]; exact prodBasesFrom_zero Ks

private theorem applyLevels_eq_foldTensor (B0 : Nat) (hB0 : 1 ≤ B0) (V0 Y0 : Nat → Nat)
    (hV0 : ∀ q, q < B0 → V0 q < B0) (L0 : LevelSpec) (h0 : L0.Valid) :
    ∀ (rest : List LevelSpec) (_hrest : ∀ L ∈ rest, L.Valid),
      let F := foldTensorLevels L0 rest
      prodBasesFrom (B0 * L0.b) rest = B0 * F.b ∧
      (∀ j, applyLevelsV (stepDigitVal L0.b L0.pi V0) rest j =
        stepDigitVal F.b F.pi V0 j) ∧
      (∀ j, j < B0 * F.b →
        applyLevelsY (B0 * L0.b) (stepDigitVal L0.b L0.pi V0)
          (stepYVal B0 L0.b L0.pi L0.e V0 Y0) rest j =
        stepYVal B0 F.b F.pi F.e V0 Y0 j)
  | [], _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  | L1 :: Ls, hLs => by
    have h1 : L1.Valid := hLs L1 (List.mem_cons_self ..)
    have hLs' : ∀ M ∈ Ls, M.Valid := fun M hM => hLs M (List.mem_cons_of_mem L1 hM)
    have h01 : (L0.tensor L1).Valid := validPattern_tensor L0.b L1.b L0.pi L0.e L1.pi L1.e h0 h1
    have ih := applyLevels_eq_foldTensor B0 hB0 V0 Y0 hV0 (L0.tensor L1) h01 Ls hLs'
    dsimp only [foldTensorLevels, prodBasesFrom, applyLevelsV, applyLevelsY] at ih ⊢
    have hb0 : 2 ≤ L0.b := h0.1
    have hb1 : 2 ≤ L1.b := h1.1
    have hB_assoc : B0 * L0.b * L1.b = B0 * (L0.b * L1.b) := Nat.mul_assoc B0 L0.b L1.b
    have hV_step : stepDigitVal L1.b L1.pi (stepDigitVal L0.b L0.pi V0) =
        stepDigitVal (L0.b * L1.b) (tensorPi L1.b L0.pi L1.pi) V0 := by
      funext x
      exact stepDigitVal_comp L0.b L1.b (by omega) (by omega) L0.pi L1.pi V0 x
    refine ⟨?_, ?_, ?_⟩
    · rw [hB_assoc]; exact ih.1
    · intro j; rw [hV_step]; exact ih.2.1 j
    · intro j hj
      let F := foldTensorLevels (L0.tensor L1) Ls
      have hY_congr : ∀ (B : Nat) (V Y1 Y2 : Nat → Nat),
          (∀ q, q < B → Y1 q = Y2 q) →
          ∀ (Ms : List LevelSpec) (x : Nat), x < prodBasesFrom B Ms →
            applyLevelsY B V Y1 Ms x = applyLevelsY B V Y2 Ms x := by
        intro B V Y1 Y2 hYeq Ms
        induction Ms generalizing B V Y1 Y2 with
        | nil => intro x hx; exact hYeq x hx
        | cons M Ms' ihM =>
          intro x hx
          dsimp only [applyLevelsY, prodBasesFrom] at hx ⊢
          apply ihM (B * M.b) (stepDigitVal M.b M.pi V)
            (stepYVal B M.b M.pi M.e V Y1) (stepYVal B M.b M.pi M.e V Y2) _ x hx
          intro q hq
          unfold stepYVal
          by_cases hc : q % M.b = M.b - 1
          · simp only [hc, ↓reduceIte]
            have hMb : 0 < M.b := by
              by_cases hM0 : M.b = 0
              · exfalso
                rw [hM0, Nat.mul_zero, prodBasesFrom_zero Ms'] at hx
                omega
              · omega
            have hqdiv : q / M.b < B := (Nat.div_lt_iff_lt_mul hMb).mpr hq
            rw [hYeq (q / M.b) hqdiv]
          · simp only [hc, ↓reduceIte]
      rw [hB_assoc, hV_step]
      have hprod_eq : prodBasesFrom (B0 * (L0.b * L1.b)) Ls = B0 * F.b := ih.1
      have hcong := hY_congr (B0 * (L0.b * L1.b))
        (stepDigitVal (L0.b * L1.b) (tensorPi L1.b L0.pi L1.pi) V0)
        (stepYVal (B0 * L0.b) L1.b L1.pi L1.e
          (stepDigitVal L0.b L0.pi V0)
          (stepYVal B0 L0.b L0.pi L0.e V0 Y0))
        (stepYVal B0 (L0.b * L1.b) (tensorPi L1.b L0.pi L1.pi)
          (tensorE L0.b L1.b L0.pi L0.e L1.e) V0 Y0)
        (fun q hq =>
          stepYVal_comp B0 L0.b L1.b hB0 L0.pi L0.e L1.pi L1.e V0 Y0 h0 h1 hV0 q hq)
        Ls j (by rw [hprod_eq]; exact hj)
      rw [hcong]
      exact ih.2.2 j hj

/-- **Theorem 1e (`periodicMinDigitSeq_eq_foldTensor_minDigitSeq` — General `p`-Periodic Alternating
    Levels Collapse to a Single Homogeneous `ValidPattern`, Scopes `MIN-DESIGN`, `MIN-ALL`):**
    For ANY non-empty list `L0 :: rest` of valid patterns and ANY period count `k : Nat`,
    `periodicMinDigitSeq L0 rest k` is pointwise equal on `[0, 2 * F.b ^ k)` to the single
    homogeneous digit sequence `minDigitSeq F.b k F.pi F.e` where `F = foldTensorLevels L0 rest`. -/
theorem periodicMinDigitSeq_eq_foldTensor_minDigitSeq (L0 : LevelSpec) (rest : List LevelSpec)
    (h0 : L0.Valid) (hrest : ∀ L ∈ rest, L.Valid) (k : Nat) :
    let F := foldTensorLevels L0 rest
    F.Valid ∧
    (∀ i, i < 2 * F.b ^ k →
      periodicMinDigitSeq L0 rest k i = minDigitSeq F.b k F.pi F.e i) ∧
    IsPerm (2 * F.b ^ k) (periodicMinDigitSeq L0 rest k) := by
  intro F
  have hF : F.Valid := foldTensorLevels_valid L0 h0 rest hrest
  have hV : ∀ m j, periodicDigitVal L0 rest m j = digitVal F.b m F.pi j := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro j
      have hBm : 1 ≤ F.b ^ m := pow_pos_of_ge2 F.b m hF.1
      have hVm : periodicDigitVal L0 rest m = digitVal F.b m F.pi :=
        funext (fun x => ih x)
      simp only [periodicDigitVal, applyLevelsV]
      rw [hVm]
      exact (applyLevels_eq_foldTensor (F.b ^ m) hBm
        (digitVal F.b m F.pi) (yVal F.b m F.pi F.e)
        (fun q hq => digitVal_lt F.b F.pi F.e hF m q hq) L0 h0 rest hrest).2.1 j
  have hY : ∀ m j, j < F.b ^ m → periodicYVal L0 rest m j = yVal F.b m F.pi F.e j := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro j hj
      have hBm : 1 ≤ F.b ^ m := pow_pos_of_ge2 F.b m hF.1
      have hj' : j < F.b ^ m * F.b := by rwa [Nat.pow_succ] at hj
      have hVm : periodicDigitVal L0 rest m = digitVal F.b m F.pi :=
        funext (fun x => hV m x)
      simp only [periodicYVal, applyLevelsY]
      rw [hVm]
      have hstep_base := applyLevels_eq_foldTensor (F.b ^ m) hBm
        (digitVal F.b m F.pi) (periodicYVal L0 rest m)
        (fun q hq => digitVal_lt F.b F.pi F.e hF m q hq) L0 h0 rest hrest
      have hrw := hstep_base.2.2 j hj'
      change applyLevelsY (F.b ^ m * L0.b) (stepDigitVal L0.b L0.pi (digitVal F.b m F.pi))
        (stepYVal (F.b ^ m) L0.b L0.pi L0.e (digitVal F.b m F.pi) (periodicYVal L0 rest m))
        rest j = _ at hrw
      change applyLevelsY (F.b ^ m * L0.b) (stepDigitVal L0.b L0.pi (digitVal F.b m F.pi))
        (stepYVal (F.b ^ m) L0.b L0.pi L0.e (digitVal F.b m F.pi) (periodicYVal L0 rest m))
        rest j = yVal F.b (m + 1) F.pi F.e j
      rw [hrw]
      unfold stepYVal
      have hq_lt : j / F.b < F.b ^ m := (Nat.div_lt_iff_lt_mul (by have := hF.1; omega)).mpr hj'
      rw [ih (j / F.b) hq_lt]
      simp only [yVal]
      have h2pow : 2 * F.b ^ m * F.b = 2 * F.b ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [h2pow]
  have hpt : ∀ i, i < 2 * F.b ^ k →
      periodicMinDigitSeq L0 rest k i = minDigitSeq F.b k F.pi F.e i := by
    intro i hi
    unfold periodicMinDigitSeq minDigitSeq xVal
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceIte, hV k (i / 2)]
    · simp only [hev, ↓reduceIte]; exact hY k (i / 2) (by omega)
  have hpermF := minDigit_isPerm F.b k F.pi F.e hF
  refine ⟨hF, hpt, ?_, ?_, ?_⟩
  · intro i hi; rw [hpt i hi]; exact hpermF.1 i hi
  · intro i1 i2 hi1 hi2 heq
    rw [hpt i1 hi1, hpt i2 hi2] at heq
    exact hpermF.2.1 i1 i2 hi1 hi2 heq
  · intro y hy1 hy2
    obtain ⟨i, hi, hy⟩ := hpermF.2.2 y hy1 hy2
    exact ⟨i, hi, by rw [hpt i hi, hy]⟩

/-! ### 1.3 Right-Ideal `q`-Colour Defect Scaling & `MIN-5:3` Heredity Under Tensor Composition -/

private theorem tensor_level1_mod_b2 (b1 b2 : Nat) (pi1 e1 pi2 e2 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    ∀ idx, idx < 2 * (b1 * b2) →
      minDigitSeq (b1 * b2) 1 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) idx % b2 =
        minDigitSeq b2 1 pi2 e2 (idx % (2 * b2)) % b2 := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  intro idx hidx
  have hpar : (idx % (2 * b2)) % 2 = idx % 2 :=
    Nat.mod_mod_of_dvd idx ⟨b2, rfl⟩
  have hdiv : (idx % (2 * b2)) / 2 = (idx / 2) % b2 := by
    have hexp : idx = 2 * b2 * ((idx / 2) / b2) + (2 * ((idx / 2) % b2) + idx % 2) := by
      have h_a := Nat.div_add_mod idx 2
      have h_b := Nat.div_add_mod (idx / 2) b2
      have h_c : 2 * b2 * ((idx / 2) / b2) = 2 * (b2 * ((idx / 2) / b2)) := Nat.mul_assoc 2 b2 _
      have hlt_b : (idx / 2) % b2 < b2 := Nat.mod_lt _ (by omega)
      omega
    have hlt2 : 2 * ((idx / 2) % b2) + idx % 2 < 2 * b2 := by
      have := Nat.mod_lt (idx / 2) (by omega : 0 < b2); omega
    have hm : idx % (2 * b2) = 2 * ((idx / 2) % b2) + idx % 2 := by
      calc idx % (2 * b2)
          = (2 * b2 * ((idx / 2) / b2) + (2 * ((idx / 2) % b2) + idx % 2)) % (2 * b2) :=
              congrArg (· % (2 * b2)) hexp
        _ = (2 * ((idx / 2) % b2) + idx % 2) % (2 * b2) := Nat.mul_add_mod _ _ _
        _ = 2 * ((idx / 2) % b2) + idx % 2 := Nat.mod_eq_of_lt hlt2
    rw [hm]; omega
  let u := idx / 2
  have hu : u < b1 * b2 := by omega
  have hu_mod : u % (b1 * b2) = u := Nat.mod_eq_of_lt hu
  have hr_lt : u % b2 < b2 := Nat.mod_lt u (by omega)
  have hr_mod : (u % b2) % b2 = u % b2 := Nat.mod_eq_of_lt hr_lt
  unfold minDigitSeq
  rw [hpar, hdiv]
  change (if idx % 2 = 0 then xVal (b1 * b2) 1 (tensorPi b2 pi1 pi2) u
          else yVal (b1 * b2) 1 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2) u) % b2 =
         (if idx % 2 = 0 then xVal b2 1 pi2 (u % b2) else yVal b2 1 pi2 e2 (u % b2)) % b2
  by_cases hev : idx % 2 = 0
  · simp only [hev, ↓reduceIte, xVal, digitVal, Nat.mul_zero, Nat.zero_add, hu_mod, hr_mod]
    unfold tensorPi
    have he1 : 1 + (b2 * pi1 (u / b2) + pi2 (u % b2)) =
        b2 * pi1 (u / b2) + (1 + pi2 (u % b2)) := by omega
    rw [he1, Nat.mul_add_mod]
  · simp only [hev, ↓reduceIte, yVal, digitVal, Nat.mul_zero, Nat.sub_zero, hu_mod, hr_mod]
    have hpB : (b1 * b2) ^ (0 + 1) = b1 * b2 := Nat.pow_one (b1 * b2)
    have hp2 : b2 ^ (0 + 1) = b2 := Nat.pow_one b2
    rw [hpB, hp2]
    by_cases hlast2 : u % b2 = b2 - 1
    · simp only [hlast2, ↓reduceIte, Nat.mul_mod_right]
      by_cases hlastB : u = b1 * b2 - 1
      · simp only [hlastB, ↓reduceIte]
        have heq : b1 * b2 * 2 = b2 * (2 * b1) := by
          calc b1 * b2 * 2 = b2 * b1 * 2 := by rw [Nat.mul_comm b1 b2]
            _ = b2 * (b1 * 2) := Nat.mul_assoc b2 b1 2
            _ = b2 * (2 * b1) := by rw [Nat.mul_comm b1 2]
        rw [heq, Nat.mul_mod_right]
      · simp only [hlastB, ↓reduceIte]
        unfold tensorE
        simp only [hlast2, ↓reduceIte]
        have hu1_lt : u / b2 < b1 - 1 := by
          have hiff := mod_prod_eq_pred_iff u b1 b2 hb1 hb2 hu
          have := div_lt_of_lt_mul_comm (by omega : 0 < b2) hu
          by_cases hq : u / b2 = b1 - 1
          · exfalso; exact hlastB (hiff.mpr ⟨hq, hlast2⟩)
          · omega
        have he1 := h1.2.2.2.2.1 (u / b2) hu1_lt
        have hsub : 2 * (b1 * b2) - (b1 * b2 - b2 * e1 (u / b2)) =
            b2 * (b1 + e1 (u / b2)) := by
          have hlt : b2 * e1 (u / b2) < b1 * b2 := by
            rw [Nat.mul_comm b1 b2]; exact (Nat.mul_lt_mul_left (by omega)).mpr he1.2
          rw [Nat.mul_add, Nat.mul_comm b2 b1]
          omega
        rw [hsub, Nat.mul_mod_right]
    · have hnlastB : u ≠ b1 * b2 - 1 :=
        fun h => hlast2 ((mod_prod_eq_pred_iff u b1 b2 hb1 hb2 hu).mp h).2
      simp only [hnlastB, hlast2, ↓reduceIte]
      unfold tensorE
      simp only [hlast2, ↓reduceIte]
      have hu1 : u / b2 < b1 := div_lt_of_lt_mul_comm (by omega) hu
      have hp1 := h1.2.1 (u / b2) hu1
      have he2 := h2.2.2.2.2.1 (u % b2) (by omega)
      have hsub1 : 2 * (b1 * b2) - (b1 * b2 - (b2 * (b1 - 1 - pi1 (u / b2)) + e2 (u % b2))) =
          b2 * (2 * b1 - 1 - pi1 (u / b2)) + e2 (u % b2) := by
        have hlt := mul_add_lt_mul (show b1 - 1 - pi1 (u / b2) < b1 by omega) he2.2
        have hexp : b2 * (2 * b1 - 1 - pi1 (u / b2)) =
            b1 * b2 + b2 * (b1 - 1 - pi1 (u / b2)) := by
          have hs : 2 * b1 - 1 - pi1 (u / b2) = b1 + (b1 - 1 - pi1 (u / b2)) := by omega
          rw [hs, Nat.mul_add, Nat.mul_comm b2 b1]
        omega
      have hsub2 : 2 * b2 - (b2 - e2 (u % b2)) = b2 + e2 (u % b2) := by omega
      rw [hsub1, hsub2, Nat.mul_add_mod, Nat.add_mod b2, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

private theorem tensor_level1_prefix_mod_b2 (b1 b2 : Nat) (pi1 e1 pi2 e2 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    ∀ idx, idx ≤ 2 * (b1 * b2) →
      rangeSum (minDigitSeq (b1 * b2) 1 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) 0 idx % b2 =
        rangeSum (minDigitSeq b2 1 pi2 e2) 0 (idx % (2 * b2)) % b2 := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  let seqT := minDigitSeq (b1 * b2) 1 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)
  let seq2 := minDigitSeq b2 1 pi2 e2
  have h2b0 : rangeSum seq2 0 (2 * b2) % b2 = 0 := by
    have hblk := minDigit_prefix_block_mod_b b2 1 (by omega) pi2 e2 h2 1 (by simp)
    simpa [seq2, Nat.mul_one] using hblk
  have hstep_mod : ∀ q t, q < b1 → t ≤ 2 * b2 →
      rangeSum seqT 0 (q * (2 * b2) + t) % b2 = rangeSum seq2 0 t % b2 := by
    intro q
    induction q with
    | zero =>
      intro t _ht htb
      simp only [Nat.zero_mul, Nat.zero_add]
      induction t with
      | zero => simp [rangeSum]
      | succ t iht =>
        rw [rangeSum_succ_zero, rangeSum_succ_zero, Nat.add_mod, Nat.add_mod (rangeSum seq2 0 t)]
        rw [iht (by omega)]
        have hm := tensor_level1_mod_b2 b1 b2 pi1 e1 pi2 e2 h1 h2 t (by
          have h12 : 1 * (2 * b2) ≤ b1 * (2 * b2) := Nat.mul_le_mul_right _ (by omega : 1 ≤ b1)
          have hcomm : b1 * (2 * b2) = 2 * (b1 * b2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm b1 2, Nat.mul_assoc]
          omega)
        rw [Nat.mod_eq_of_lt (by omega : t < 2 * b2)] at hm
        rw [hm]
    | succ q ihq =>
      intro t hq1 ht
      have hbase := ihq (2 * b2) (by omega) (Nat.le_refl _)
      rw [h2b0] at hbase
      induction t with
      | zero =>
        simp only [Nat.add_zero]
        have heq : (q + 1) * (2 * b2) = q * (2 * b2) + 2 * b2 := by rw [Nat.add_mul, Nat.one_mul]
        rw [heq, hbase]; simp [rangeSum]
      | succ t iht =>
        rw [← Nat.add_assoc, rangeSum_succ_zero, rangeSum_succ_zero]
        rw [Nat.add_mod, Nat.add_mod (rangeSum seq2 0 t), iht (by omega)]
        have hlt : (q + 1) * (2 * b2) + t < 2 * (b1 * b2) := by
          have hle : (q + 2) * (2 * b2) ≤ b1 * (2 * b2) := Nat.mul_le_mul_right _ hq1
          have hexp : (q + 2) * (2 * b2) = (q + 1) * (2 * b2) + 2 * b2 := by
            rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          have hcomm : b1 * (2 * b2) = 2 * (b1 * b2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm b1 2, Nat.mul_assoc]
          omega
        have hm := tensor_level1_mod_b2 b1 b2 pi1 e1 pi2 e2 h1 h2 ((q + 1) * (2 * b2) + t) hlt
        have hrem : ((q + 1) * (2 * b2) + t) % (2 * b2) = t := by
          rw [Nat.mul_comm (q + 1) (2 * b2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hrem] at hm
        rw [hm]
  intro idx hidx
  by_cases hfull : idx = 2 * (b1 * b2)
  · subst hfull
    have hrem : (2 * (b1 * b2)) % (2 * b2) = 0 := by
      have heq : 2 * (b1 * b2) = (2 * b2) * b1 := by
        calc 2 * (b1 * b2) = 2 * (b2 * b1) := by rw [Nat.mul_comm b1 b2]
          _ = (2 * b2) * b1 := (Nat.mul_assoc 2 b2 b1).symm
      rw [heq, Nat.mul_mod_right]
    have hlast := hstep_mod (b1 - 1) (2 * b2) (by omega) (Nat.le_refl _)
    have heq2 : (b1 - 1) * (2 * b2) + 2 * b2 = 2 * (b1 * b2) := by
      calc (b1 - 1) * (2 * b2) + 2 * b2
          = ((b1 - 1) + 1) * (2 * b2) := by rw [Nat.add_mul, Nat.one_mul]
        _ = b1 * (2 * b2) := by rw [show b1 - 1 + 1 = b1 by omega]
        _ = 2 * (b1 * b2) := by rw [← Nat.mul_assoc, Nat.mul_comm b1 2, Nat.mul_assoc]
    rw [heq2, h2b0] at hlast
    rw [hrem, hlast]; simp [rangeSum]
  · have hlt : idx < b1 * (2 * b2) := by
      have : b1 * (2 * b2) = 2 * (b1 * b2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b1 2, Nat.mul_assoc]
      omega
    let q := idx / (2 * b2)
    let r := idx % (2 * b2)
    have hq : q < b1 := div_lt_of_lt_mul_comm (by omega) hlt
    have hr : r < 2 * b2 := Nat.mod_lt idx (by omega)
    have hqr : q * (2 * b2) + r = idx := by
      rw [Nat.mul_comm q (2 * b2)]; exact Nat.div_add_mod idx (2 * b2)
    have hres := hstep_mod q r hq (by omega)
    rwa [hqr] at hres

/-- **Theorem 1f (`tensor_defect_right_scale` — Right-Ideal `q`-Colour Defect Scaling Under `⊗`,
    Scopes `MIN-DESIGN`, `MIN-5:3`):**
    For EVERY `ValidPattern b1 pi1 e1` (with **zero** parity or defect restriction on `b1, pi1, e1`),
    EVERY `ValidPattern b2 pi2 e2`, EVERY `k ≥ 1`, and EVERY divisor `d ∣ b2` (`1 ≤ d`):
      `pairDefect d (2 * (b1 * b2)^k) (minDigitSeq (b1 * b2) k tensorPi tensorE)`
      `= (b1 * b2)^(k - 1) * b1 * pairDefect d (2 * b2) (minDigitSeq b2 1 pi2 e2)`. -/
theorem tensor_defect_right_scale (b1 b2 k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) (hdb2 : d ∣ b2)
    (pi1 e1 pi2 e2 : Nat → Nat) (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    pairDefect d (2 * (b1 * b2) ^ k)
      (minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) =
      (b1 * b2) ^ (k - 1) * b1 * pairDefect d (2 * b2) (minDigitSeq b2 1 pi2 e2) := by
  have hb1 : 2 ≤ b1 := h1.1
  have hb2 : 2 ≤ b2 := h2.1
  have hpatT := validPattern_tensor b1 b2 pi1 e1 pi2 e2 h1 h2
  have hdB : d ∣ b1 * b2 := by
    obtain ⟨m, hm⟩ := hdb2
    refine ⟨b1 * m, ?_⟩
    rw [hm, ← Nat.mul_assoc, Nat.mul_comm b1 d, Nat.mul_assoc]
  have hsc := (minDigit_defect_period_scale (b1 * b2) k d hk hd hdB _ _ hpatT).2.2.2.2
  rw [hsc, Nat.mul_assoc]
  congr 1
  let seqT := minDigitSeq (b1 * b2) 1 (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)
  let seq2 := minDigitSeq b2 1 pi2 e2
  have hmod_d : ∀ x y, x % b2 = y % b2 → x % d = y % d := by
    intro x y hxy
    rw [← Nat.mod_mod_of_dvd x hdb2, ← Nat.mod_mod_of_dvd y hdb2, hxy]
  have hlen : 2 * (b1 * b2) = b1 * (2 * b2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 b1, Nat.mul_assoc]
  have hper_sum : ∀ (f g : Nat → Nat) (M : Nat),
      (∀ q r, q < M → r < 2 * b2 → f (q * (2 * b2) + r) = g r) →
      sumTo f (M * (2 * b2)) = M * sumTo g (2 * b2) := by
    intro f g M hfg
    induction M with
    | zero => simp [sumTo]
    | succ M ih =>
      rw [Nat.add_mul, Nat.one_mul, sumTo_split', ih (fun q r hq hr => hfg q r (by omega) hr)]
      have hblk : sumTo (fun i => f (M * (2 * b2) + i)) (2 * b2) = sumTo g (2 * b2) :=
        sumTo_ext _ _ (2 * b2) (fun r hr => hfg M r (by omega) hr)
      rw [hblk, Nat.add_mul, Nat.one_mul]
  have hval_eq : ∀ q r, q < b1 → r < 2 * b2 → seqT (q * (2 * b2) + r) % d = seq2 r % d := by
    intro q r hq hr
    apply hmod_d
    have hlt : q * (2 * b2) + r < 2 * (b1 * b2) := by
      have hle : (q + 1) * (2 * b2) ≤ b1 * (2 * b2) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    have hm := tensor_level1_mod_b2 b1 b2 pi1 e1 pi2 e2 h1 h2 (q * (2 * b2) + r) hlt
    have hrem : (q * (2 * b2) + r) % (2 * b2) = r := by
      rw [Nat.mul_comm q (2 * b2), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rwa [hrem] at hm
  have hpre_eq : ∀ q r, q < b1 → r ≤ 2 * b2 →
      rangeSum seqT 0 (q * (2 * b2) + r) % d = rangeSum seq2 0 r % d := by
    intro q r hq hr
    apply hmod_d
    have hle : q * (2 * b2) + r ≤ 2 * (b1 * b2) := by
      have hle1 : (q + 1) * (2 * b2) ≤ b1 * (2 * b2) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at hle1; omega
    have hm := tensor_level1_prefix_mod_b2 b1 b2 pi1 e1 pi2 e2 h1 h2 (q * (2 * b2) + r) hle
    by_cases hlt : r < 2 * b2
    · have hrem : (q * (2 * b2) + r) % (2 * b2) = r := by
        rw [Nat.mul_comm q (2 * b2), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rwa [hrem] at hm
    · have hreq : r = 2 * b2 := by omega
      subst hreq
      have hrem : (q * (2 * b2) + 2 * b2) % (2 * b2) = 0 := by
        have : q * (2 * b2) + 2 * b2 = (q + 1) * (2 * b2) := by rw [Nat.add_mul, Nat.one_mul]
        rw [this, Nat.mul_mod_left]
      rw [hrem] at hm
      have h2b0 : rangeSum seq2 0 (2 * b2) % b2 = 0 := by
        have hblk := minDigit_prefix_block_mod_b b2 1 (by omega) pi2 e2 h2 1 (by simp)
        simpa [seq2, Nat.mul_one] using hblk
      rw [hm, h2b0]; simp [rangeSum]
  have hko : keepOut d (2 * (b1 * b2)) seqT = b1 * keepOut d (2 * b2) seq2 := by
    unfold keepOut; rw [hlen]
    exact hper_sum _ _ b1 (fun q r hq hr => by rw [hpre_eq q r hq (by omega), hval_eq q r hq hr])
  have hma : movArr d (2 * (b1 * b2)) seqT = b1 * movArr d (2 * b2) seq2 := by
    unfold movArr; rw [hlen]
    exact hper_sum _ _ b1 (fun q r hq hr => by
      have e1 : q * (2 * b2) + r + 1 = q * (2 * b2) + (r + 1) := by omega
      rw [e1, hpre_eq q r hq (by omega), hpre_eq q (r + 1) hq (by omega)])
  have hmt : movTotal d (2 * (b1 * b2)) seqT = b1 * movTotal d (2 * b2) seq2 := by
    unfold movTotal; rw [hlen]
    exact hper_sum _ _ b1 (fun q r hq hr => by rw [hval_eq q r hq hr])
  unfold pairDefect movExcess
  rw [hko, hmt, hma]
  have hmul_sub : b1 * (movTotal d (2 * b2) seq2 - 2 * movArr d (2 * b2) seq2) =
      b1 * movTotal d (2 * b2) seq2 - 2 * (b1 * movArr d (2 * b2) seq2) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_left_comm b1 2]
  rw [Nat.mul_add, hmul_sub, Nat.mul_left_comm b1 2]

/-- **Corollary 1g (`tensor_preserves_fixedParityZero` — Exact `MIN-5:3` Right-Ideal IFF & Heredity,
    Scopes `MIN-5:3`, `MIN-DESIGN`):**
    When `2 ∣ b2`:
    1. `pairDefect 2 (2 * (b1 * b2)^k) (P1 ⊗ P2) = 0 ↔ pairDefect 2 (2 * b2) P2 = 0` (independent of `P1`!);
    2. Whenever `pairDefect 2 (2 * b2) (minDigitSeq b2 1 pi2 e2) = 0`, BOTH `minDigitSeq (b1 * b2) k`
       AND the 2-periodic alternating sequence `alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k` satisfy
       `pairDefect 2 = 0` and `FixedParityZero (2 * (b1 * b2)^k)` for EVERY `k ≥ 1` and EVERY valid
       upper pattern `(b1, pi1, e1)` (even when `b1` is odd or non-`5:3`). -/
theorem tensor_preserves_fixedParityZero (b1 b2 k : Nat) (hk : 1 ≤ k) (hev2 : 2 ∣ b2)
    (pi1 e1 pi2 e2 : Nat → Nat) (h1 : ValidPattern b1 pi1 e1) (h2 : ValidPattern b2 pi2 e2) :
    (pairDefect 2 (2 * (b1 * b2) ^ k)
      (minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) = 0 ↔
      pairDefect 2 (2 * b2) (minDigitSeq b2 1 pi2 e2) = 0) ∧
    (pairDefect 2 (2 * b2) (minDigitSeq b2 1 pi2 e2) = 0 →
      FixedParityZero (2 * (b1 * b2) ^ k)
        (minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) ∧
      FixedParityZero (2 * (b1 * b2) ^ k)
        (alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k)) := by
  have hb1 : 2 ≤ b1 := h1.1
  have hpatT := validPattern_tensor b1 b2 pi1 e1 pi2 e2 h1 h2
  have hsc := tensor_defect_right_scale b1 b2 k 2 hk (by omega) hev2 pi1 e1 pi2 e2 h1 h2
  have hpos : 1 ≤ (b1 * b2) ^ (k - 1) * b1 := by
    have hp := pow_pos_of_ge2 (b1 * b2) (k - 1) hpatT.1
    have : 1 * 2 ≤ (b1 * b2) ^ (k - 1) * b1 := Nat.mul_le_mul hp hb1
    omega
  have hiff : pairDefect 2 (2 * (b1 * b2) ^ k)
      (minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) = 0 ↔
      pairDefect 2 (2 * b2) (minDigitSeq b2 1 pi2 e2) = 0 := by
    rw [hsc]
    constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with h0 | h0
      · omega
      · exact h0
    · intro h; rw [h, Nat.mul_zero]
  refine ⟨hiff, ?_⟩
  intro hd2
  have hdT := hiff.mpr hd2
  have h53T := fixedParityZero_of_pairDefect_two_zero (2 * (b1 * b2) ^ k) _ hdT
  have hpt := (alt2MinDigitSeq_eq_tensor_minDigitSeq b1 b2 k pi1 e1 pi2 e2 h1 h2).1
  have h53A : FixedParityZero (2 * (b1 * b2) ^ k) (alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k) := by
    intro i hi hev_val
    rw [hpt i hi] at hev_val
    have hpre : rangeSum (alt2MinDigitSeq b1 pi1 e1 b2 pi2 e2 k) 0 i =
        rangeSum (minDigitSeq (b1 * b2) k (tensorPi b2 pi1 pi2) (tensorE b1 b2 pi1 e1 e2)) 0 i :=
      E34VarLaneCount.rangeSum_congr_from _ _ (2 * (b1 * b2) ^ k) hpt 0 i (by omega)
    rw [hpre]
    exact h53T i hi hev_val
  exact ⟨h53T, h53A⟩

/-! ## Section 2: Sharp `triSqrt` (`16/9`) Planar Bichromatic Floor Completion (`MIN-DESIGN`) -/

/-- **Theorem 2a (`digit_single_level_FF_GF_triSqrt` — Scope `MIN-DESIGN`):**
    Single-level sharp `triSqrt b` (`~ (4/3) b^{3/2}`) floor on `|FF| · |GF|` for EVERY `b ≥ 2`
    and `ValidPattern b pi e`. -/
theorem digit_single_level_FF_GF_triSqrt (b : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    triSqrt b * triSqrt b ≤
      (tablePairs b (ffPair pi e)).length * (tablePairs b (gfPair pi e)).length := by
  have hb : 2 ≤ b := hpat.1
  let F : Nat → Int := fun d => (prefPE pi e d : Int)
  let G : Nat → Int := fun d => ((prefPE pi e d + pi d : Nat) : Int)
  have hinj : ∀ j1 j2, j1 < b → j2 < b → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    dsimp [F, G] at heq
    exact hpat.2.2.1 j1 j2 h1 h2 (by omega)
  exact planar_bichromatic_triSqrt_floor b (by omega) F G hinj
    (tablePairs b (ffPair pi e)) (tablePairs b (gfPair pi e))
    (fun j0 j1 h0 h1 => mem_tablePairs b (ffPair pi e) j0 j1 h0 h1)
    (fun j0 j1 h0 h1 => mem_tablePairs b (gfPair pi e) j0 j1 h0 h1)

/-- **Theorem 2b (`digit_single_level_GG_GF_triSqrt` — Scope `MIN-DESIGN`):**
    Single-level sharp `triSqrt b` (`~ (4/3) b^{3/2}`) floor on `|GG| · |GF|` for EVERY `b ≥ 2`
    and `ValidPattern b pi e`. -/
theorem digit_single_level_GG_GF_triSqrt (b : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    triSqrt b * triSqrt b ≤
      (tablePairs b (ggPair pi e)).length * (tablePairs b (gfPair pi e)).length := by
  have hb : 2 ≤ b := hpat.1
  let F : Nat → Int := fun d => -((prefPE pi e d + pi d : Nat) : Int)
  let G : Nat → Int := fun d => -(prefPE pi e d : Int)
  have hinj : ∀ j1 j2, j1 < b → j2 < b → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    dsimp [F, G] at heq
    exact hpat.2.2.1 j1 j2 h1 h2 (by omega)
  let P_GG_neg := (tablePairs b (ggPair pi e)).map (fun p => (p.1, -p.2))
  let P_GF_swap := (tablePairs b (gfPair pi e)).map (fun p => (-p.1, p.2))
  have h1 := planar_bichromatic_triSqrt_floor b (by omega) F G hinj P_GG_neg P_GF_swap
    (fun j0 j1 h0 h1 => by
      dsimp [P_GG_neg, F]; rw [List.mem_map]
      refine ⟨ggPair pi e j0 j1, mem_tablePairs b (ggPair pi e) j0 j1 h0 h1, ?_⟩
      simp only [ggPair, Prod.mk.injEq]; exact ⟨trivial, by omega⟩)
    (fun j0 j1 h0 h1 => by
      dsimp [P_GF_swap, F, G]; rw [List.mem_map]
      refine ⟨gfPair pi e j1 j0, mem_tablePairs b (gfPair pi e) j1 j0 h1 h0, ?_⟩
      simp only [gfPair, Prod.mk.injEq]; exact ⟨by omega, by omega⟩)
  simp only [P_GG_neg, P_GF_swap, List.length_map] at h1
  exact h1

/-- **Corollary 2c (`digit_single_level_max_triSqrt` — Scope `MIN-DESIGN`):**
    Strengthening `CNT-25 ✓` (`b³ ≤ max²`) at `k = 1` to `triSqrt b ≤ max(|FF|, |GG|, |GF|)`
    (`(4/3) b^{3/2} - O(b) ≤ max`). -/
theorem digit_single_level_max_triSqrt (b : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    triSqrt b ≤ max (tablePairs b (ffPair pi e)).length
      (max (tablePairs b (ggPair pi e)).length (tablePairs b (gfPair pi e)).length) := by
  let m := max (tablePairs b (ffPair pi e)).length
    (max (tablePairs b (ggPair pi e)).length (tablePairs b (gfPair pi e)).length)
  have h1 := digit_single_level_FF_GF_triSqrt b pi e hpat
  have hle1 : (tablePairs b (ffPair pi e)).length ≤ m := Nat.le_max_left _ _
  have hle2 : (tablePairs b (gfPair pi e)).length ≤ m :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hsq : triSqrt b * triSqrt b ≤ m * m := Nat.le_trans h1 (Nat.mul_le_mul hle1 hle2)
  by_cases hok : triSqrt b ≤ m
  · exact hok
  · exfalso
    have : (m + 1) * (m + 1) ≤ triSqrt b * triSqrt b := Nat.mul_le_mul (by omega) (by omega)
    have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega

/-- **Theorem 2d (`digit_multilevel_GG_GF_triSqrt` — Scope `MIN-DESIGN`):**
    Multi-level sharp `(16/9) b^{3k}` floor `triSqrt(b^k)² ≤ |P_k(GG)| · |P_k(GF)|` for EVERY
    `b ≥ 2, k : Nat` and `ValidPattern b pi e`, completing `BichromaticMinFloor`'s `FF · GF`
    `triSqrt` theorem symmetrically for `GG · GF`. -/
theorem digit_multilevel_GG_GF_triSqrt (b k : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (P_GG P_GF : List (Int × Int))
    (hGG_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0 + 1) : Int)) ∈ P_GG)
    (hGF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_GF) :
    triSqrt (b ^ k) * triSqrt (b ^ k) ≤ P_GG.length * P_GF.length := by
  have hb : 2 ≤ b := hpat.1
  have hM : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  let seq := minDigitSeq b k pi e
  let F : Nat → Int := fun j => -(rangeSum seq 0 (2 * j + 1) : Int)
  let G : Nat → Int := fun j => -(rangeSum seq 0 (2 * j) : Int)
  have hinj : ∀ j1 j2, j1 < b ^ k → j2 < b ^ k → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have hg1 : rangeSum seq 0 (2 * j1 + 1) = rangeSum seq 0 (2 * j1) + seq (2 * j1) := by
      simp [rangeSum]
    have hg2 : rangeSum seq 0 (2 * j2 + 1) = rangeSum seq 0 (2 * j2) + seq (2 * j2) := by
      simp [rangeSum]
    have hx1 : seq (2 * j1) = 1 + digitVal b k pi j1 := by
      dsimp [seq, minDigitSeq]
      have hm : 2 * j1 % 2 = 0 := Nat.mul_mod_right 2 j1
      have hd : 2 * j1 / 2 = j1 := Nat.mul_div_right j1 (by omega)
      simp only [hm, hd, ↓reduceIte, xVal]
    have hx2 : seq (2 * j2) = 1 + digitVal b k pi j2 := by
      dsimp [seq, minDigitSeq]
      have hm : 2 * j2 % 2 = 0 := Nat.mul_mod_right 2 j2
      have hd : 2 * j2 / 2 = j2 := Nat.mul_div_right j2 (by omega)
      simp only [hm, hd, ↓reduceIte, xVal]
    dsimp [F, G] at heq
    rw [hg1, hg2, hx1, hx2] at heq
    exact digitVal_inj b pi e hpat k j1 j2 h1 h2 (by omega)
  let P_GG_neg := P_GG.map (fun p => (p.1, -p.2))
  let P_GF_swap := P_GF.map (fun p => (-p.1, p.2))
  have htri := planar_bichromatic_triSqrt_floor (b ^ k) hM F G hinj P_GG_neg P_GF_swap
    (fun j0 j1 h0 h1 => by
      dsimp [P_GG_neg, F]; rw [List.mem_map]
      refine ⟨((j1 : Int) - (j0 : Int),
        (rangeSum seq 0 (2 * j1 + 1) : Int) - (rangeSum seq 0 (2 * j0 + 1) : Int)),
        hGG_cov j0 j1 h0 h1, ?_⟩
      simp only [Prod.mk.injEq]; exact ⟨trivial, by omega⟩)
    (fun j0 j1 h0 h1 => by
      dsimp [P_GF_swap, F, G]; rw [List.mem_map]
      refine ⟨((j0 : Int) - (j1 : Int),
        (rangeSum seq 0 (2 * j0 + 1) : Int) - (rangeSum seq 0 (2 * j1) : Int)),
        hGF_cov j1 j0 h1 h0, ?_⟩
      simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩)
  simp only [P_GG_neg, P_GF_swap, List.length_map] at htri
  exact htri

/-! ## Section 3: First Explicit Quantitative `MIN-LANES` Balanced Floor per `N` Settling
    `METH-93 (3)` & Exact `1/4` Optimum for `N = 2` (`MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`,
    `ALL-AFFINE`) -/

/-- A contiguous balanced `k`-lane block of `m` periods starting at `start` (`METH-91 ✓` /
    `DEFINITIONS.md` §11 / `cells_lanes.py`):
    in period `t < m`, lane `r < k` outputs `g(start + r) + c(r) * t`, and the lane slopes are
    balanced (`∑_{r < k} c(r) = 0`). -/
def IsBalancedLaneBlock (g : Nat → Nat) (start k m : Nat) (c : Nat → Int) : Prop :=
  1 ≤ k ∧
  (∀ t, t < m → ∀ r, r < k →
    (g (start + k * t + r) : Int) = (g (start + r) : Int) + c r * (t : Int)) ∧
  sumRangeInt k c = 0

private def posPart (z : Int) : Nat := z.toNat
private def negPart (z : Int) : Nat := (-z).toNat

private theorem int_eq_posPart_sub_negPart (z : Int) :
    z = (posPart z : Int) - (negPart z : Int) := by
  unfold posPart negPart; omega

private theorem sumRangeInt_pos_sub_neg (c : Nat → Int) :
    ∀ k, sumRangeInt k c = (sumTo (fun r => posPart (c r)) k : Int) -
      (sumTo (fun r => negPart (c r)) k : Int)
  | 0 => by simp [sumRangeInt, sumTo]
  | k + 1 => by
    simp only [sumRangeInt, sumTo, sumRangeInt_pos_sub_neg c k]
    have h := int_eq_posPart_sub_negPart (c k)
    omega

private theorem posPart_le_sumTo (c : Nat → Int) :
    ∀ k r, r < k → posPart (c r) ≤ sumTo (fun u => posPart (c u)) k
  | 0, _, hr => absurd hr (by omega)
  | k + 1, r, hr => by
    simp only [sumTo]
    by_cases heq : r = k
    · subst heq; omega
    · have := posPart_le_sumTo c k r (by omega); omega

private theorem negPart_le_sumTo (c : Nat → Int) :
    ∀ k r, r < k → negPart (c r) ≤ sumTo (fun u => negPart (c u)) k
  | 0, _, hr => absurd hr (by omega)
  | k + 1, r, hr => by
    simp only [sumTo]
    by_cases heq : r = k
    · subst heq; omega
    · have := negPart_le_sumTo c k r (by omega); omega

private theorem natAbs_le_sum_negPart_of_balanced (k : Nat) (_hk : 1 ≤ k) (c : Nat → Int)
    (hbal : sumRangeInt k c = 0) (r : Nat) (hr : r < k) :
    (c r).natAbs ≤ sumTo (fun u => negPart (c u)) k := by
  have hdiff := sumRangeInt_pos_sub_neg c k
  rw [hbal] at hdiff
  have heq : sumTo (fun u => posPart (c u)) k = sumTo (fun u => negPart (c u)) k := by omega
  by_cases hnonneg : 0 ≤ c r
  · have ha : (c r).natAbs = posPart (c r) := by unfold posPart; omega
    rw [ha, ← heq]
    exact posPart_le_sumTo c k r hr
  · have ha : (c r).natAbs = negPart (c r) := by unfold negPart; omega
    rw [ha]
    exact negPart_le_sumTo c k r hr

private theorem rangeSum_eq_sumTo (f : Nat → Nat) (a : Nat) :
    ∀ len, rangeSum f a len = sumTo (fun r => f (a + r)) len
  | 0 => rfl
  | len + 1 => by simp only [rangeSum, sumTo, rangeSum_eq_sumTo f a len]

private theorem sumTo_le_sumTo (f g : Nat → Nat) :
    ∀ m, (∀ r, r < m → f r ≤ g r) → sumTo f m ≤ sumTo g m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    simp only [sumTo]
    have ih := sumTo_le_sumTo f g m (fun r hr => h r (by omega))
    have hm := h m (by omega)
    omega

private theorem sumTo_add' (f1 f2 : Nat → Nat) :
    ∀ m, sumTo (fun r => f1 r + f2 r) m = sumTo f1 m + sumTo f2 m
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, sumTo_add' f1 f2 m]; omega

private theorem sumTo_mul_right (f : Nat → Nat) (C : Nat) :
    ∀ m, sumTo (fun r => f r * C) m = sumTo f m * C
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, sumTo_mul_right f C m, Nat.add_mul]

private theorem balanced_block_period_const_sum (g : Nat → Nat) (A0 B0 start k m : Nat)
    (c : Nat → Int) (hblk : IsBalancedLaneBlock g start k m c) :
    ∀ t, t < m →
      rangeSum (fun i => A0 * g i + B0) (start + k * t) k =
        rangeSum (fun i => A0 * g i + B0) start k := by
  intro t ht
  let g_aff := fun i => A0 * g i + B0
  have hcast : ∀ a, ∀ s ≤ k,
      (rangeSum g_aff a s : Int) = sumRangeInt s (fun r => (g_aff (a + r) : Int)) := by
    intro a s
    induction s with
    | zero => intro _; simp [rangeSum, sumRangeInt]
    | succ s ih =>
      intro hs
      simp only [rangeSum, sumRangeInt]
      rw [← ih (by omega), natCast_add']
  have h1 := hcast (start + k * t) k (Nat.le_refl k)
  have h2 := hcast start k (Nat.le_refl k)
  have hlin : ∀ s, s ≤ k →
      sumRangeInt s (fun r => (g_aff (start + k * t + r) : Int)) =
        sumRangeInt s (fun r => (g_aff (start + r) : Int)) +
          (A0 : Int) * (t : Int) * sumRangeInt s c := by
    intro s
    induction s with
    | zero => intro _; simp [sumRangeInt]
    | succ s ih =>
      intro hs
      simp only [sumRangeInt]
      rw [ih (by omega)]
      have hval := hblk.2.1 t ht s (by omega)
      dsimp only [g_aff]
      have h_cast : ∀ idx : Nat,
          ((A0 * g idx + B0 : Nat) : Int) = (A0 : Int) * (g idx : Int) + (B0 : Int) := by
        intro idx
        rw [natCast_add', natCast_mul']
      rw [h_cast (start + k * t + s), h_cast (start + s), hval]
      rw [Int.mul_add (A0 : Int), Int.mul_add ((A0 : Int) * (t : Int))]
      have hmul : (A0 : Int) * (c s * (t : Int)) = (A0 : Int) * (t : Int) * c s := by
        rw [Int.mul_comm (c s) (t : Int), ← Int.mul_assoc (A0 : Int) (t : Int) (c s)]
      rw [hmul]
      omega
  have hfull := hlin k (Nat.le_refl k)
  rw [hblk.2.2, Int.mul_zero, Int.add_zero] at hfull
  rw [← h1, ← h2] at hfull
  exact Int.ofNat.inj hfull

private theorem balanced_block_period_sum_gt_slope (g : Nat → Nat) (A0 B0 start k m : Nat)
    (hA0 : 1 ≤ A0) (hm : 1 ≤ m) (c : Nat → Int) (hblk : IsBalancedLaneBlock g start k m c)
    (hpos : ∀ i, i < start + k * m → 1 ≤ g i) (r0 : Nat) (hr0 : r0 < k) :
    A0 * (c r0).natAbs * (m - 1) < rangeSum (fun i => A0 * g i + B0) start k := by
  have hk : 1 ≤ k := hblk.1
  have hbase_r : ∀ r, r < k → 1 + negPart (c r) * (m - 1) ≤ g (start + r) := by
    intro r hr
    have hp0 : 1 ≤ g (start + r) := by
      have hlt : start + r < start + k * m := by
        have : k * 1 ≤ k * m := Nat.mul_le_mul_left k hm
        omega
      exact hpos (start + r) hlt
    have hpm : 1 ≤ g (start + k * (m - 1) + r) := by
      have hlt : start + k * (m - 1) + r < start + k * m := by
        have : k * (m - 1) + k = k * m := by
          calc k * (m - 1) + k = k * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = k * m := by congr 1; omega
        omega
      exact hpos _ hlt
    have hstep := hblk.2.1 (m - 1) (by omega) r hr
    by_cases hc_nonneg : 0 ≤ c r
    · have hnp : negPart (c r) = 0 := by unfold negPart; omega
      rw [hnp, Nat.zero_mul]
      omega
    · have hcr : c r = - (negPart (c r) : Int) := by unfold negPart; omega
      rw [hcr, Int.neg_mul, ← natCast_mul'] at hstep
      omega
  have hsum_g : k + (c r0).natAbs * (m - 1) ≤ rangeSum g start k := by
    rw [rangeSum_eq_sumTo]
    have hle := sumTo_le_sumTo (fun r => 1 + negPart (c r) * (m - 1)) (fun r => g (start + r)) k hbase_r
    rw [sumTo_add', sumTo_const', Nat.mul_one, sumTo_mul_right] at hle
    have habs := natAbs_le_sum_negPart_of_balanced k hk c hblk.2.2 r0 hr0
    have hmul := Nat.mul_le_mul_right (m - 1) habs
    omega
  have haff_ge : ∀ s, A0 * rangeSum g start s ≤ rangeSum (fun i => A0 * g i + B0) start s := by
    intro s
    induction s with
    | zero => simp [rangeSum]
    | succ s ih =>
      simp only [rangeSum, Nat.mul_add]
      omega
  have haff_k := haff_ge k
  have h1 : A0 * (k + (c r0).natAbs * (m - 1)) ≤ A0 * rangeSum g start k :=
    Nat.mul_le_mul_left A0 hsum_g
  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
  have h2 : 1 ≤ A0 * k := Nat.mul_le_mul hA0 hk
  omega

private theorem balanced_block_run_formula (g : Nat → Nat) (A0 B0 start k m : Nat)
    (c : Nat → Int) (hblk : IsBalancedLaneBlock g start k m c) :
    ∀ d t1, t1 + d < m →
      rangeSum (fun i => A0 * g i + B0) (start + k * t1) (k * d + 1) =
        d * rangeSum (fun i => A0 * g i + B0) start k +
          (A0 * g (start + k * (t1 + d)) + B0)
  | 0, t1, _ => by simp [rangeSum]
  | d + 1, t1, hlt => by
    have hlen : k * (d + 1) + 1 = k + (k * d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hlen, E34OE.rangeSum_add]
    have hper := balanced_block_period_const_sum g A0 B0 start k m c hblk t1 (by omega)
    have hstart_next : start + k * t1 + k = start + k * (t1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [hper, hstart_next]
    have ih := balanced_block_run_formula g A0 B0 start k m c hblk d (t1 + 1) (by omega)
    rw [ih]
    have hidx : t1 + 1 + d = t1 + (d + 1) := by omega
    rw [hidx, Nat.add_mul, Nat.one_mul]
    omega

/-- Triangle list `[(t1, d) : d < m, t1 < m - d]` of length `m * (m + 1) / 2`. -/
private def triPairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap (fun d => (List.range (m - d)).map (fun t1 => (t1, d)))

private theorem two_mul_triPairs_length : ∀ m, 2 * (triPairs m).length = m * (m + 1) := by
  have haux : ∀ r C, (∀ d, d < r → d ≤ C) →
      2 * ((List.range r).flatMap (fun d => (List.range (C - d)).map (fun t1 => (t1, d)))).length =
        r * (2 * C + 1 - r) := by
    intro r
    induction r with
    | zero => intros; simp
    | succ r ih =>
      intro C hle
      rw [List.range_succ, List.flatMap_append, List.length_append, Nat.mul_add]
      rw [ih C (fun d hd => hle d (by omega))]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.length_range]
      have hrC : r ≤ C := hle r (by omega)
      have h1 : (r + 1) * (2 * C + 1 - (r + 1)) = r * (2 * C + 1 - r) + 2 * (C - r) := by
        have e1 : 2 * C + 1 - (r + 1) = 2 * C - r := by omega
        have e2 : 2 * C + 1 - r = (2 * C - r) + 1 := by omega
        rw [e1, e2, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega
  intro m
  unfold triPairs
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have h := haux m m (fun _ hd => by omega)
    have hrhs : m * (2 * m + 1 - m) = m * (m + 1) := by congr 1; omega
    rw [h, hrhs]

private theorem mem_triPairs_iff (m t1 d : Nat) :
    (t1, d) ∈ triPairs m ↔ d < m ∧ t1 < m - d := by
  unfold triPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d', hd', t1', ht1', rfl, rfl⟩
    exact ⟨hd', ht1'⟩
  · rintro ⟨hd, ht1⟩
    exact ⟨d, hd, t1, ht1, rfl, rfl⟩

private theorem triPairs_nodup (m : Nat) : (triPairs m).Nodup := by
  unfold triPairs
  have hgen : ∀ (L : List Nat), L.Nodup →
      (L.flatMap (fun d => (List.range (m - d)).map (fun t1 => (t1, d)))).Nodup := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons d ds ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine nodup_append_of_disjoint' ?_ (ih hnd.2) ?_
      · exact nodup_map_on' (fun t1 => (t1, d)) _ List.nodup_range
          (fun a _ b _ h => by injection h)
      · intro p hp1 hp2
        rw [List.mem_map] at hp1
        obtain ⟨t1, _, rfl⟩ := hp1
        rw [List.mem_flatMap] at hp2
        obtain ⟨d', hd', hmem⟩ := hp2
        rw [List.mem_map] at hmem
        obtain ⟨t1', _, heq⟩ := hmem
        have hd_eq : d' = d := by injection heq
        exact hnd.1 (hd_eq ▸ hd')
  exact hgen (List.range m) List.nodup_range

private theorem rangeSum_mem_allConsecSums_eraseDups (n u d : Nat) (π : Nat → Nat)
    (hu : u < n) (hd : d < n - u) :
    rangeSum π u (d + 1) ∈ (allConsecSums n π).eraseDups := by
  apply mem_eraseDups_of_mem'
  unfold allConsecSums
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, ?_⟩⟩
  unfold segSum
  congr 1
  omega

private theorem mul_left_cancel_pos {A0 x y : Nat} (hA0 : 1 ≤ A0) (heq : A0 * x = A0 * y) :
    x = y := by
  by_cases hxy : x < y
  · exfalso
    have hlt := Nat.mul_lt_mul_of_pos_left hxy (by omega : 0 < A0)
    omega
  · by_cases hyx : y < x
    · exfalso
      have hlt := Nat.mul_lt_mul_of_pos_left hyx (by omega : 0 < A0)
      omega
    · omega

/-- **Theorem 3a (`balanced_block_intra_lane_floor` — Master Balanced-Block Book Lemma,
    Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    Inside ANY positive sequence `g` containing ONE balanced `k`-lane block `(start, k, m)`
    (`start + k * m ≤ n`, `1 ≤ m`, `c 0 ≠ 0` when `2 ≤ m`), the `m(m + 1)/2` intra-lane `0 → 0`
    runs inside that single block produce pairwise distinct sums in EVERY affine reading
    `A0 * g + B0` (`1 ≤ A0`), giving:
      `m * (m + 1) ≤ 2 * distinctSumCount n (fun i => A0 * g i + B0)`. -/
theorem balanced_block_intra_lane_floor (g : Nat → Nat) (n start k m A0 B0 : Nat)
    (hA0 : 1 ≤ A0) (hm : 1 ≤ m) (hfit : start + k * m ≤ n)
    (c : Nat → Int) (hblk : IsBalancedLaneBlock g start k m c)
    (hpos : ∀ i, i < start + k * m → 1 ≤ g i)
    (hc0 : 2 ≤ m → c 0 ≠ 0) :
    m * (m + 1) ≤ 2 * distinctSumCount n (fun i => A0 * g i + B0) := by
  let g_aff := fun i => A0 * g i + B0
  have hk : 1 ≤ k := hblk.1
  by_cases hm2 : 2 ≤ m
  · have hc_ne : c 0 ≠ 0 := hc0 hm2
    let A := rangeSum g_aff start k
    have hA_gt : A0 * (c 0).natAbs * (m - 1) < A :=
      balanced_block_period_sum_gt_slope g A0 B0 start k m hA0 hm c hblk hpos 0 (by omega)
    let f : Nat × Nat → Nat := fun p => rangeSum g_aff (start + k * p.1) (k * p.2 + 1)
    have hval_f : ∀ p ∈ triPairs m,
        f p = p.2 * A + (A0 * g (start + k * (p.1 + p.2)) + B0) := by
      intro p hp
      obtain ⟨hd, ht1⟩ := (mem_triPairs_iff m p.1 p.2).mp hp
      exact balanced_block_run_formula g A0 B0 start k m c hblk p.2 p.1 (by omega)
    have hinj_f : ∀ p1 ∈ triPairs m, ∀ p2 ∈ triPairs m, f p1 = f p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      rw [hval_f p1 hp1, hval_f p2 hp2] at heq
      obtain ⟨hd1, ht1⟩ := (mem_triPairs_iff m p1.1 p1.2).mp hp1
      obtain ⟨hd2, ht2⟩ := (mem_triPairs_iff m p2.1 p2.2).mp hp2
      let s1 := p1.1 + p1.2
      let s2 := p2.1 + p2.2
      have hs1 : s1 < m := by omega
      have hs2 : s2 < m := by omega
      have hg1 := hblk.2.1 s1 hs1 0 (by omega)
      have hg2 := hblk.2.1 s2 hs2 0 (by omega)
      simp only [Nat.add_zero] at hg1 hg2
      have hint : ((p1.2 : Int) - (p2.2 : Int)) * (A : Int) =
          (A0 : Int) * c 0 * ((s2 : Int) - (s1 : Int)) := by
        have hcast : ((p1.2 * A + (A0 * g (start + k * s1) + B0) : Nat) : Int) =
            ((p2.2 * A + (A0 * g (start + k * s2) + B0) : Nat) : Int) :=
          congrArg (fun x : Nat => (x : Int)) heq
        simp only [natCast_add', natCast_mul'] at hcast
        rw [hg1, hg2] at hcast
        rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_add] at *
        have hm1 : (A0 : Int) * (c 0 * (s1 : Int)) = (A0 : Int) * c 0 * (s1 : Int) :=
          (Int.mul_assoc _ _ _).symm
        have hm2 : (A0 : Int) * (c 0 * (s2 : Int)) = (A0 : Int) * c 0 * (s2 : Int) :=
          (Int.mul_assoc _ _ _).symm
        rw [hm1, hm2] at hcast
        omega
      have habs := congrArg Int.natAbs hint
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at habs
      have hA_abs : (A : Int).natAbs = A := Int.natAbs_natCast A
      have hA0_abs : (A0 : Int).natAbs = A0 := Int.natAbs_natCast A0
      rw [hA_abs, hA0_abs] at habs
      have hs_diff : ((s2 : Int) - (s1 : Int)).natAbs ≤ m - 1 := by omega
      have hrhs_lt : A0 * (c 0).natAbs * ((s2 : Int) - (s1 : Int)).natAbs < A :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hs_diff) hA_gt
      have hd_zero : ((p1.2 : Int) - (p2.2 : Int)).natAbs = 0 := by
        by_cases hz : ((p1.2 : Int) - (p2.2 : Int)).natAbs = 0
        · exact hz
        · exfalso
          have : 1 * A ≤ ((p1.2 : Int) - (p2.2 : Int)).natAbs * A :=
            Nat.mul_le_mul_right A (by omega)
          omega
      have hd_eq : p1.2 = p2.2 := by omega
      rw [hd_eq, Int.sub_self, Int.zero_mul] at hint
      have hs_zero : (s2 : Int) - (s1 : Int) = 0 := by
        rcases Int.mul_eq_zero.mp hint.symm with h0 | h0
        · rcases Int.mul_eq_zero.mp h0 with ha0 | hc0'
          · omega
          · exact absurd hc0' hc_ne
        · exact h0
      have ht_eq : p1.1 = p2.1 := by omega
      cases p1; cases p2; simp only [Prod.mk.injEq] at *; exact ⟨ht_eq, hd_eq⟩
    have hmem_all : ∀ s ∈ (triPairs m).map f, s ∈ (allConsecSums n g_aff).eraseDups := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hd, ht1⟩ := (mem_triPairs_iff m p.1 p.2).mp hp
      have hu_lt : start + k * p.1 < n := by
        have h1 : k * (p.1 + 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
        have h2 : k * p.1 + k = k * (p.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlen_lt : k * p.2 < n - (start + k * p.1) := by
        have h1 : k * (p.1 + p.2 + 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
        have h2 : k * p.1 + k * p.2 + k = k * (p.1 + p.2 + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      exact rangeSum_mem_allConsecSums_eraseDups n (start + k * p.1) (k * p.2) g_aff hu_lt hlen_lt
    have hnd_map : ((triPairs m).map f).Nodup :=
      nodup_map_on' f (triPairs m) (triPairs_nodup m) hinj_f
    have hlen_le : ((triPairs m).map f).length ≤ distinctSumCount n g_aff := by
      unfold distinctSumCount
      exact nodup_length_le_of_subset' _ _ hnd_map hmem_all
    rw [List.length_map] at hlen_le
    have hmul := Nat.mul_le_mul_left 2 hlen_le
    rwa [two_mul_triPairs_length m] at hmul
  · have hm1 : m = 1 := by omega
    subst hm1
    have hn1 : 1 ≤ n := by
      have : k * 1 = k := Nat.mul_one k
      omega
    have hmem0 := rangeSum_mem_allConsecSums_eraseDups n 0 0 g_aff (by omega) (by omega)
    have hS1 : 1 ≤ distinctSumCount n g_aff := by
      unfold distinctSumCount
      cases h : (allConsecSums n g_aff).eraseDups with
      | nil => rw [h] at hmem0; simp at hmem0
      | cons _ _ => simp
    dsimp only [g_aff] at hS1
    omega

private theorem slope_ne_zero_of_isPerm {n start k m : Nat} {g : Nat → Nat} {c : Nat → Int}
    (hp : IsPerm n g) (hfit : start + k * m ≤ n) (hblk : IsBalancedLaneBlock g start k m c)
    (hm2 : 2 ≤ m) (r : Nat) (hr : r < k) :
    c r ≠ 0 := by
  intro hc0
  have hk : 1 ≤ k := hblk.1
  have h1 := hblk.2.1 1 (by omega) r hr
  rw [hc0, Int.zero_mul, Int.add_zero] at h1
  have hge : k * 2 ≤ k * m := Nat.mul_le_mul_left k hm2
  have hi0 : start + r < n := by omega
  have hi1 : start + k * 1 + r < n := by omega
  have heq : g (start + k * 1 + r) = g (start + r) := by omega
  have hinj := hp.2.1 _ _ hi1 hi0 heq
  omega

/-- **Corollary 3b (`one_block_balanced_lane_floor` — Settling `minimum_working_theory.md` §9
    Line 166 & `cross_links.md` §5 Across All `N ≥ 1, m ≥ 1` and All Affine Readings `A0 v + B0`;
    Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    Every 1-block balanced `N`-lane permutation `IsPerm (N * m) g` (`N ≥ 1, m ≥ 1`) satisfies:
      `m * (m + 1) ≤ 2 * distinctSumCount (N * m) (fun i => A0 * g i + B0)`
    and hence `(N * m)² + N * (N * m) ≤ 2 * N² * S(A0 g + B0)` (`S ≥ n²/(2N²) + n/(2N)`). -/
theorem one_block_balanced_lane_floor (N m A0 B0 : Nat) (hN : 1 ≤ N) (hm : 1 ≤ m) (hA0 : 1 ≤ A0)
    (g : Nat → Nat) (c : Nat → Int) (hp : IsPerm (N * m) g)
    (hblk : IsBalancedLaneBlock g 0 N m c) :
    m * (m + 1) ≤ 2 * distinctSumCount (N * m) (fun i => A0 * g i + B0) ∧
    (N * m) * (N * m) + N * (N * m) ≤
      2 * (N * N) * distinctSumCount (N * m) (fun i => A0 * g i + B0) := by
  have hbase := balanced_block_intra_lane_floor g (N * m) 0 N m A0 B0 hA0 hm (by omega) c hblk
    (fun i hi => (hp.1 i (by omega)).1)
    (fun hm2 => slope_ne_zero_of_isPerm hp (by omega) hblk hm2 0 hN)
  refine ⟨hbase, ?_⟩
  have hmul := Nat.mul_le_mul_left (N * N) hbase
  have hlhs : N * N * (m * (m + 1)) = (N * m) * (N * m) + N * (N * m) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have e1 : N * N * (m * m) = (N * m) * (N * m) := by
      calc N * N * (m * m) = N * (N * (m * m)) := Nat.mul_assoc N N (m * m)
        _ = N * ((N * m) * m) := by rw [← Nat.mul_assoc N m m]
        _ = N * (m * (N * m)) := by rw [Nat.mul_comm (N * m) m]
        _ = (N * m) * (N * m) := (Nat.mul_assoc N m (N * m)).symm
    have e2 : N * N * m = N * (N * m) := Nat.mul_assoc N N m
    rw [e1, e2]
  have hrhs : N * N * (2 * distinctSumCount (N * m) (fun i => A0 * g i + B0)) =
      2 * (N * N) * distinctSumCount (N * m) (fun i => A0 * g i + B0) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (N * N) 2]
  omega

/-- Specification of one balanced long block inside a multi-block lane design (`METH-91 ✓`). -/
structure BalancedBlockSpec where
  start : Nat
  k     : Nat
  m     : Nat
  c     : Nat → Int

/-- General multi-block balanced `N`-lane design (`METH-91 ✓` / `cells_lanes.py` / `digit_lanes.py`,
    allowing arbitrary equal or unequal block period counts `b.m` and `N0 ≥ 0` one-period elements):
    `g` is a permutation of `1 .. n`, the block lane counts sum to `N`, the block positions plus
    `N0` one-period positions sum to `n`, and every block is balanced inside `[0, n)`. -/
def IsMultiBlockBalancedLaneDesign (N N0 n : Nat) (blocks : List BalancedBlockSpec)
    (g : Nat → Nat) : Prop :=
  IsPerm n g ∧
  1 ≤ N ∧
  (blocks.map (fun b => b.k)).sum = N ∧
  (blocks.map (fun b => b.k * b.m)).sum + N0 = n ∧
  (∀ b ∈ blocks, b.start + b.k * b.m ≤ n ∧ IsBalancedLaneBlock g b.start b.k b.m b.c)

/-- **Theorem 3c (`general_unequal_multiblock_balanced_lane_floor` — Unconditional Quantitative
    `MIN-LANES` Floor `1 / (2 N²)` Settling `METH-93 (3)` and `minimum_working_theory.md`
    §2 / §6 (3) / §9 / §11; Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    For EVERY `N ≥ 1`, EVERY `N0 ≥ 0`, EVERY `n ≥ 1`, EVERY `A0 ≥ 1, B0 ≥ 0`, and EVERY multi-block
    balanced `N`-lane design `IsMultiBlockBalancedLaneDesign N N0 n blocks g` (covering 1-block and
    multi-block designs, equal-period `METH-91 ✓` / `cells_lanes.py` designs, `digit_lanes.py`
    designs with `N0 = N` one-period elements, AND unequal-period designs, with ZERO finiteness
    assumption and ZERO size threshold `n₀`):
      `(n - N0) * (n - N0 + N) ≤ 2 * (N * N) * distinctSumCount n (fun i => A0 * g i + B0)`.
    In particular, when `N0 = 0` (`n = ∑ k_q m_q`):
      `n * n + N * n ≤ 2 * (N * N) * distinctSumCount n (fun i => A0 * g i + B0)` (`S / n² ≥ 1 / (2 N²)`),
    and for any fixed `N, N0`, `lim inf_{n → ∞} S(A0 g + B0) / n² ≥ 1 / (2 N²)`. -/
theorem general_unequal_multiblock_balanced_lane_floor (N N0 n A0 B0 : Nat)
    (_hn : 1 ≤ n) (hA0 : 1 ≤ A0) (blocks : List BalancedBlockSpec) (g : Nat → Nat)
    (hdes : IsMultiBlockBalancedLaneDesign N N0 n blocks g) :
    (n - N0) * (n - N0 + N) ≤
      2 * (N * N) * distinctSumCount n (fun i => A0 * g i + B0) := by
  obtain ⟨hp, hN, hksum, hnsum, hblks⟩ := hdes
  let g_aff := fun i => A0 * g i + B0
  have hex_max : ∀ (L : List BalancedBlockSpec), L ≠ [] →
      ∃ b ∈ L, ∀ x ∈ L, x.m ≤ b.m := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil =>
        refine ⟨a, List.mem_cons_self .., ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact Nat.le_refl _
        · simp at htail
      | cons a1 as1 =>
        obtain ⟨b, hb_mem, hb_max⟩ := ih (by simp)
        by_cases hab : b.m ≤ a.m
        · refine ⟨a, List.mem_cons_self .., ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact Nat.le_refl _
          · exact Nat.le_trans (hb_max x htail) hab
        · refine ⟨b, List.mem_cons_of_mem a hb_mem, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · omega
          · exact hb_max x htail
  have hne : blocks ≠ [] := by
    intro hempty
    subst hempty; simp at hksum; omega
  obtain ⟨bstar, hb_mem, hb_max⟩ := hex_max blocks hne
  have hsum_le : ∀ (L : List BalancedBlockSpec) (M : Nat),
      (∀ x ∈ L, x.m ≤ M) → (L.map (fun x => x.k * x.m)).sum ≤ (L.map (fun x => x.k)).sum * M := by
    intro L M
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hM
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have h1 : a.k * a.m ≤ a.k * M := Nat.mul_le_mul_left a.k (hM a (List.mem_cons_self ..))
      have h2 := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      omega
  have hn_le_Nm : n - N0 ≤ N * bstar.m := by
    have h1 := hsum_le blocks bstar.m hb_max
    rw [hksum] at h1
    omega
  by_cases hm1 : 1 ≤ bstar.m
  · obtain ⟨hfit, hblk⟩ := hblks bstar hb_mem
    have hintra := balanced_block_intra_lane_floor g n bstar.start bstar.k bstar.m A0 B0
      hA0 hm1 hfit bstar.c hblk
      (fun i hi => (hp.1 i (by omega)).1)
      (fun hm2 => slope_ne_zero_of_isPerm hp hfit hblk hm2 0 hblk.1)
    have hmul := Nat.mul_le_mul_left (N * N) hintra
    have hlhs : (N * bstar.m) * (N * bstar.m + N) = N * N * (bstar.m * (bstar.m + 1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have e1 : (N * bstar.m) * (N * bstar.m) = N * N * (bstar.m * bstar.m) := by
        calc (N * bstar.m) * (N * bstar.m) = N * (bstar.m * (N * bstar.m)) := Nat.mul_assoc _ _ _
          _ = N * (N * (bstar.m * bstar.m)) := by
              rw [← Nat.mul_assoc bstar.m N, Nat.mul_comm bstar.m N, Nat.mul_assoc]
          _ = N * N * (bstar.m * bstar.m) := (Nat.mul_assoc _ _ _).symm
      have e2 : (N * bstar.m) * N = N * N * bstar.m := by
        rw [Nat.mul_comm (N * bstar.m) N, Nat.mul_assoc]
      rw [e1, e2, ← Nat.mul_add]
    have hrhs : N * N * (2 * distinctSumCount n g_aff) = 2 * (N * N) * distinctSumCount n g_aff := by
      rw [← Nat.mul_assoc, Nat.mul_comm (N * N) 2]
    have hstep1 : (n - N0) * (n - N0 + N) ≤ (N * bstar.m) * (N * bstar.m + N) :=
      Nat.mul_le_mul hn_le_Nm (by omega)
    dsimp only [g_aff] at *
    omega
  · have hm0 : bstar.m = 0 := by omega
    rw [hm0, Nat.mul_zero] at hn_le_Nm
    have hzero : n - N0 = 0 := by omega
    rw [hzero, Nat.zero_mul]
    exact Nat.zero_le _

/-- **Corollary 3d (`meth91_multiblock_balanced_lane_floor` — Equal-Period `METH-91 ✓` /
    `cells_lanes.py` Specialization, Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    When every long block runs for the same period count `m ≥ 1` (`n = N * m + N0`),
      `m * (m + 1) ≤ 2 * distinctSumCount n (fun i => A0 * g i + B0)`
    and `(N * m)² + N * (N * m) ≤ 2 * N² * distinctSumCount n (fun i => A0 * g i + B0)`. -/
theorem meth91_multiblock_balanced_lane_floor (N N0 m n A0 B0 : Nat)
    (hm : 1 ≤ m) (hA0 : 1 ≤ A0) (hn_eq : N * m + N0 = n)
    (blocks : List BalancedBlockSpec) (g : Nat → Nat)
    (hdes : IsMultiBlockBalancedLaneDesign N N0 n blocks g)
    (heq_m : ∀ b ∈ blocks, b.m = m) :
    m * (m + 1) ≤ 2 * distinctSumCount n (fun i => A0 * g i + B0) ∧
    (N * m) * (N * m) + N * (N * m) ≤
      2 * (N * N) * distinctSumCount n (fun i => A0 * g i + B0) := by
  cases hblk_eq : blocks with
  | nil =>
    have hN := hdes.2.1
    have hksum := hdes.2.2.1
    rw [hblk_eq] at hksum
    simp at hksum
    omega
  | cons b0 bs =>
    have hp := hdes.1
    have hN := hdes.2.1
    have hblks := hdes.2.2.2.2
    have hb0 : b0 ∈ blocks := by rw [hblk_eq]; exact List.mem_cons_self ..
    obtain ⟨hfit, hblk⟩ := hblks b0 hb0
    have hbm : b0.m = m := heq_m b0 hb0
    rw [hbm] at hfit hblk
    have hintra := balanced_block_intra_lane_floor g n b0.start b0.k m A0 B0
      hA0 hm hfit b0.c hblk
      (fun i hi => (hp.1 i (by omega)).1)
      (fun hm2 => slope_ne_zero_of_isPerm hp hfit hblk hm2 0 hblk.1)
    refine ⟨hintra, ?_⟩
    have hn1 : 1 ≤ n := by
      have : 1 * 1 ≤ N * m := Nat.mul_le_mul hN hm
      omega
    have hgen := general_unequal_multiblock_balanced_lane_floor N N0 n A0 B0 hn1 hA0 blocks g hdes
    have hsub : n - N0 = N * m := by omega
    rw [hsub, Nat.mul_add, Nat.mul_comm (N * m) N] at hgen
    exact hgen

/-! ### 3.2 Sharp `1/4` Optimum for `N = 2` Balanced Designs (Settling `N = 2` of `minimum_working_theory.md` §6 (4)) -/

/-- **Theorem 3e (`two_lane_balanced_block_floor` — Scope `MIN-LANES`, `ALL-AFFINE`):**
    Inside ANY `2`-lane balanced block `(start, 2, m)` (`start + 2 * m ≤ n`, `1 ≤ m`) of `IsPerm n g`,
    combining the `m(m + 1)/2` `0 → 0` runs and the `m(m + 1)/2` `1 → 1` runs (which are strictly
    disjoint because every `2`-period has constant sum `A = g_aff(start) + g_aff(start + 1)` and
    `g_aff` is injective across even vs. odd block offsets) yields TWICE the general `k`-lane bound:
      `m * (m + 1) ≤ distinctSumCount n (fun i => A0 * g i + B0)`. -/
theorem two_lane_balanced_block_floor (g : Nat → Nat) (n start m A0 B0 : Nat)
    (hA0 : 1 ≤ A0) (_hm : 1 ≤ m) (hfit : start + 2 * m ≤ n)
    (c : Nat → Int) (hblk : IsBalancedLaneBlock g start 2 m c) (hp : IsPerm n g) :
    m * (m + 1) ≤ distinctSumCount n (fun i => A0 * g i + B0) := by
  let g_aff := fun i => A0 * g i + B0
  let A := rangeSum g_aff start 2
  have hpair_sum : ∀ t, t < m → g_aff (start + 2 * t) + g_aff (start + 2 * t + 1) = A := by
    intro t ht
    have hper := balanced_block_period_const_sum g A0 B0 start 2 m c hblk t ht
    change rangeSum g_aff (start + 2 * t) 2 = A at hper
    dsimp [A] at hper ⊢
    simp only [rangeSum, Nat.add_zero] at hper ⊢
    omega
  have hg_pos : ∀ i, i < start + 2 * m → 1 ≤ g_aff i := by
    intro i hi
    have h1 := (hp.1 i (by omega)).1
    have : 1 * 1 ≤ A0 * g i := Nat.mul_le_mul hA0 h1
    dsimp [g_aff]; omega
  have hg_inj : ∀ i1 i2, i1 < start + 2 * m → i2 < start + 2 * m → g_aff i1 = g_aff i2 → i1 = i2 := by
    intro i1 i2 h1 h2 heq
    dsimp [g_aff] at heq
    have hmul_eq : A0 * g i1 = A0 * g i2 := by omega
    have hg_eq : g i1 = g i2 := mul_left_cancel_pos hA0 hmul_eq
    exact hp.2.1 i1 i2 (by omega) (by omega) hg_eq
  have hrun0 : ∀ d t1, t1 + d < m →
      rangeSum g_aff (start + 2 * t1) (2 * d + 1) = d * A + g_aff (start + 2 * (t1 + d)) :=
    balanced_block_run_formula g A0 B0 start 2 m c hblk
  have hrun1 : ∀ d t1, t1 + d < m →
      rangeSum g_aff (start + 2 * t1 + 1) (2 * d + 1) = d * A + g_aff (start + 2 * t1 + 1) := by
    intro d
    induction d with
    | zero => intro t1 _; simp [rangeSum]
    | succ d ih =>
      intro t1 hlt
      have hlen : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
      rw [hlen, E34OE.rangeSum_add, ih t1 (by omega)]
      have hend : start + 2 * t1 + 1 + (2 * d + 1) = start + 2 * (t1 + d + 1) := by omega
      rw [hend]
      have hper := balanced_block_period_const_sum g A0 B0 start 2 m c hblk (t1 + d + 1) (by omega)
      change rangeSum g_aff (start + 2 * (t1 + d + 1)) 2 = A at hper
      rw [hper, Nat.add_mul, Nat.one_mul]
      omega
  let allRuns : List (Bool × (Nat × Nat)) :=
    (triPairs m).map (fun p => (false, p)) ++ (triPairs m).map (fun p => (true, p))
  have hall_len : allRuns.length = m * (m + 1) := by
    dsimp [allRuns]
    rw [List.length_append, List.length_map, List.length_map, ← Nat.two_mul]
    exact two_mul_triPairs_length m
  have hall_nd : allRuns.Nodup := by
    dsimp [allRuns]
    have hnd0 : ((triPairs m).map (fun p => (false, p))).Nodup :=
      nodup_map_on' _ _ (triPairs_nodup m) (fun a _ b _ h => by injection h)
    have hnd1 : ((triPairs m).map (fun p => (true, p))).Nodup :=
      nodup_map_on' _ _ (triPairs_nodup m) (fun a _ b _ h => by injection h)
    refine nodup_append_of_disjoint' hnd0 hnd1 ?_
    intro q hq0 hq1
    obtain ⟨p0, _, rfl⟩ := List.mem_map.mp hq0
    obtain ⟨p1, _, heq⟩ := List.mem_map.mp hq1
    injection heq with hbf _
    cases hbf
  let evalRun : Bool × (Nat × Nat) → Nat := fun q =>
    match q.1 with
    | false => rangeSum g_aff (start + 2 * q.2.1) (2 * q.2.2 + 1)
    | true  => rangeSum g_aff (start + 2 * q.2.1 + 1) (2 * q.2.2 + 1)
  have hmem_q : ∀ q ∈ allRuns, q.2 ∈ triPairs m := by
    intro q hq
    dsimp [allRuns] at hq
    rw [List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact hp
  have hinj_eval : ∀ q1 ∈ allRuns, ∀ q2 ∈ allRuns, evalRun q1 = evalRun q2 → q1 = q2 := by
    intro q1 hq1 q2 hq2 heq
    have hp1 := hmem_q q1 hq1
    have hp2 := hmem_q q2 hq2
    let idxOf : Bool × (Nat × Nat) → Nat := fun q =>
      match q.1 with
      | false => start + 2 * (q.2.1 + q.2.2)
      | true  => start + 2 * q.2.1 + 1
    have hidx_lt : ∀ q, q.2 ∈ triPairs m → idxOf q < start + 2 * m := by
      rintro ⟨false | true, t1, d⟩ hp_q <;>
      · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
        dsimp only [idxOf]; omega
    have hrem_bounds : ∀ q, q.2 ∈ triPairs m → 1 ≤ g_aff (idxOf q) ∧ g_aff (idxOf q) < A := by
      rintro ⟨false | true, t1, d⟩ hp_q
      · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
        dsimp only [idxOf]
        have hps := hpair_sum (t1 + d) (by omega)
        have hp_a := hg_pos (start + 2 * (t1 + d)) (by omega)
        have hp_b := hg_pos (start + 2 * (t1 + d) + 1) (by omega)
        dsimp only [A] at hps ⊢
        omega
      · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
        dsimp only [idxOf]
        have hps := hpair_sum t1 (by omega)
        have hp_a := hg_pos (start + 2 * t1) (by omega)
        have hp_b := hg_pos (start + 2 * t1 + 1) (by omega)
        dsimp only [A] at hps ⊢
        omega
    have heval_eq : ∀ q, q.2 ∈ triPairs m → evalRun q = q.2.2 * A + g_aff (idxOf q) := by
      rintro ⟨false | true, t1, d⟩ hp_q
      · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
        dsimp only [evalRun, idxOf]
        exact hrun0 d t1 (by omega)
      · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
        dsimp only [evalRun, idxOf]
        exact hrun1 d t1 (by omega)
    rw [heval_eq q1 hp1, heval_eq q2 hp2] at heq
    have hb1 := hrem_bounds q1 hp1
    have hb2 := hrem_bounds q2 hp2
    have hA_pos : 0 < A := by dsimp only [A] at hb1 ⊢; omega
    have hdiv1 : (q1.2.2 * A + g_aff (idxOf q1)) / A = q1.2.2 := by
      rw [Nat.mul_comm q1.2.2 A, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt hb1.2, Nat.add_zero]
    have hdiv2 : (q2.2.2 * A + g_aff (idxOf q2)) / A = q2.2.2 := by
      rw [Nat.mul_comm q2.2.2 A, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt hb2.2, Nat.add_zero]
    have hd_eq : q1.2.2 = q2.2.2 := by rw [← hdiv1, ← hdiv2, heq]
    have hg_eq : g_aff (idxOf q1) = g_aff (idxOf q2) := by
      rw [hd_eq] at heq
      exact Nat.add_left_cancel heq
    have hidx_eq : idxOf q1 = idxOf q2 := hg_inj _ _ (hidx_lt q1 hp1) (hidx_lt q2 hp2) hg_eq
    cases q1 with
    | mk b_1 p_1 =>
      cases q2 with
      | mk b_2 p_2 =>
        cases p_1 with
        | mk t_1 d_1 =>
          cases p_2 with
          | mk t_2 d_2 =>
            dsimp only at hd_eq
            cases b_1 <;> cases b_2 <;> dsimp only [idxOf] at hidx_eq
            · rw [hd_eq] at hidx_eq
              have ht_eq : t_1 = t_2 := by omega
              subst ht_eq hd_eq; rfl
            · omega
            · omega
            · have ht_eq : t_1 = t_2 := by omega
              subst ht_eq hd_eq; rfl
  have hmem_all : ∀ s ∈ allRuns.map evalRun, s ∈ (allConsecSums n g_aff).eraseDups := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    have hp_q := hmem_q q hq
    rcases q with ⟨false | true, t1, d⟩
    · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
      dsimp only [evalRun]
      exact rangeSum_mem_allConsecSums_eraseDups n (start + 2 * t1) (2 * d) g_aff
        (by omega) (by omega)
    · obtain ⟨hd, ht⟩ := (mem_triPairs_iff m t1 d).mp hp_q
      dsimp only [evalRun]
      exact rangeSum_mem_allConsecSums_eraseDups n (start + 2 * t1 + 1) (2 * d) g_aff
        (by omega) (by omega)
  have hnd_eval : (allRuns.map evalRun).Nodup := nodup_map_on' evalRun allRuns hall_nd hinj_eval
  have hle : (allRuns.map evalRun).length ≤ distinctSumCount n g_aff := by
    unfold distinctSumCount
    exact nodup_length_le_of_subset' _ _ hnd_eval hmem_all
  rwa [List.length_map, hall_len] at hle

/-- **Corollary 3f (`two_lane_balanced_exact_quarter_floor` — Exact `1/4` `MIN-LANES` Minimum for
    `N = 2`, Settling `N = 2` of `minimum_working_theory.md` §6 (4) Across All Affine Readings;
    Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    For EVERY balanced `2`-lane design `IsMultiBlockBalancedLaneDesign 2 N0 n blocks g` (`N = 2`)
    and EVERY affine reading `A0 * g + B0` (`A0 ≥ 1`, covering `#34` and `2v + 1`):
    1. When `n > 2 + N0` (any `N0 ≥ 0`; note no `1`-lane balanced block can have `m ≥ 2` by
       injectivity, so `blocks` is forced to be a single `2`-lane block!):
         `(n - N0) * (n - N0 + 2) ≤ 4 * distinctSumCount n (fun i => A0 * g i + B0)`.
    2. When `N0 = 0`, for EVERY `n ≥ 1` (`zero` threshold `n₀`!):
         `n * n + 2 * n ≤ 4 * distinctSumCount n (fun i => A0 * g i + B0)`
       (`S ≥ n²/4 + n/2`, attained up to `O(n)` by `the snake`, proving the exact `MIN-LANES`
       constant at `N = 2` is `1/4 = 0.250000` at the square level in both `#34` and `2v + 1`). -/
theorem two_lane_balanced_exact_quarter_floor (N0 n A0 B0 : Nat) (hA0 : 1 ≤ A0)
    (blocks : List BalancedBlockSpec) (g : Nat → Nat)
    (hdes : IsMultiBlockBalancedLaneDesign 2 N0 n blocks g) :
    (2 + N0 < n →
      (n - N0) * (n - N0 + 2) ≤ 4 * distinctSumCount n (fun i => A0 * g i + B0)) ∧
    (N0 = 0 → 1 ≤ n →
      n * n + 2 * n ≤ 4 * distinctSumCount n (fun i => A0 * g i + B0)) := by
  obtain ⟨hp, _, hksum, hnsum, hblks⟩ := hdes
  let g_aff := fun i => A0 * g i + B0
  have hcore : 2 + N0 < n →
      (n - N0) * (n - N0 + 2) ≤ 4 * distinctSumCount n g_aff := by
    intro hgt
    have h1_le1 : ∀ b ∈ blocks, b.k = 1 → b.m ≤ 1 := by
      intro b hb hk1
      by_cases hm2 : 2 ≤ b.m
      · exfalso
        obtain ⟨hfit, hblk⟩ := hblks b hb
        have hc_ne := slope_ne_zero_of_isPerm hp hfit hblk hm2 0 (by omega)
        have hbal := hblk.2.2
        rw [hk1] at hbal
        simp only [sumRangeInt] at hbal
        exact hc_ne (by omega)
      · omega
    have hk_pos : ∀ b ∈ blocks, 1 ≤ b.k := fun b hb => (hblks b hb).2.1
    cases blocks with
    | nil => simp at hksum
    | cons b0 bs =>
      have hk0 : 1 ≤ b0.k := hk_pos b0 (List.mem_cons_self ..)
      cases bs with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hksum hnsum
        obtain ⟨hfit, hblk⟩ := hblks b0 (List.mem_cons_self ..)
        rw [hksum] at hfit hblk hnsum
        have hm1 : 1 ≤ b0.m := by omega
        have hfl := two_lane_balanced_block_floor g n b0.start b0.m A0 B0 hA0 hm1 hfit b0.c hblk hp
        have hmul := Nat.mul_le_mul_left 4 hfl
        have hsub : n - N0 = 2 * b0.m := by omega
        rw [hsub]
        have hlhs : (2 * b0.m) * (2 * b0.m + 2) = 4 * (b0.m * (b0.m + 1)) := by
          calc (2 * b0.m) * (2 * b0.m + 2)
              = (2 * b0.m) * (2 * (b0.m + 1)) := by rw [Nat.mul_add 2 b0.m 1]
            _ = 2 * (b0.m * (2 * (b0.m + 1))) := Nat.mul_assoc 2 b0.m _
            _ = 2 * (2 * (b0.m * (b0.m + 1))) := by
                rw [← Nat.mul_assoc b0.m 2, Nat.mul_comm b0.m 2, Nat.mul_assoc 2 b0.m]
            _ = 4 * (b0.m * (b0.m + 1)) := (Nat.mul_assoc 2 2 _).symm
        dsimp only [g_aff] at *
        omega
      | cons b1 bs1 =>
        have hk1 : 1 ≤ b1.k := hk_pos b1 (List.mem_cons_of_mem b0 (List.mem_cons_self ..))
        cases bs1 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hksum hnsum
          have hb0k : b0.k = 1 := by omega
          have hb1k : b1.k = 1 := by omega
          have hm0 : b0.m ≤ 1 := h1_le1 b0 (List.mem_cons_self ..) hb0k
          have hm1' : b1.m ≤ 1 := h1_le1 b1 (List.mem_cons_of_mem b0 (List.mem_cons_self ..)) hb1k
          rw [hb0k, hb1k] at hnsum
          omega
        | cons b2 bs2 =>
          have hk2 : 1 ≤ b2.k :=
            hk_pos b2 (List.mem_cons_of_mem b0 (List.mem_cons_of_mem b1 (List.mem_cons_self ..)))
          simp only [List.map_cons, List.sum_cons] at hksum
          omega
  refine ⟨hcore, ?_⟩
  intro hN0 hn1
  subst hN0
  by_cases hgt2 : 2 < n
  · have h := hcore (by omega)
    rw [Nat.sub_zero, Nat.mul_add, Nat.mul_comm n 2] at h
    exact h
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · have hmem0 := rangeSum_mem_allConsecSums_eraseDups 1 0 0 g_aff (by omega) (by omega)
      have hS1 : 1 ≤ distinctSumCount 1 g_aff := by
        unfold distinctSumCount
        cases h : (allConsecSums 1 g_aff).eraseDups with
        | nil => rw [h] at hmem0; simp at hmem0
        | cons _ _ => simp
      dsimp only [g_aff] at hS1
      omega
    · have hg0_pos : 1 ≤ g_aff 0 := by
        have h := (hp.1 0 (by omega)).1; dsimp [g_aff]; have := Nat.mul_le_mul hA0 h; omega
      have hg1_pos : 1 ≤ g_aff 1 := by
        have h := (hp.1 1 (by omega)).1; dsimp [g_aff]; have := Nat.mul_le_mul hA0 h; omega
      have hg_ne : g_aff 0 ≠ g_aff 1 := by
        intro heq; dsimp [g_aff] at heq
        have hmul01 : A0 * g 0 = A0 * g 1 := by omega
        have hgeq : g 0 = g 1 := mul_left_cancel_pos hA0 hmul01
        have := hp.2.1 0 1 (by omega) (by omega) hgeq
        omega
      let L3 : List Nat := [g_aff 0, g_aff 1, g_aff 0 + g_aff 1]
      have hnd3 : L3.Nodup := by
        dsimp [L3]
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ?_, List.nodup_nil⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · simp
      have hsub3 : ∀ x ∈ L3, x ∈ (allConsecSums 2 g_aff).eraseDups := by
        intro x hx
        dsimp [L3] at hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · have h0 := rangeSum_mem_allConsecSums_eraseDups 2 0 0 g_aff (by omega) (by omega)
          simpa [rangeSum] using h0
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · have h1 := rangeSum_mem_allConsecSums_eraseDups 2 1 0 g_aff (by omega) (by omega)
            simpa [rangeSum] using h1
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · have h2 := rangeSum_mem_allConsecSums_eraseDups 2 0 1 g_aff (by omega) (by omega)
              simpa [rangeSum] using h2
            · simp at hx3
      have hS3 : 3 ≤ distinctSumCount 2 g_aff := by
        unfold distinctSumCount
        exact nodup_length_le_of_subset' L3 _ hnd3 hsub3
      dsimp only [g_aff] at hS3
      omega

/-- **Theorem 3g (`max_width_two_multiblock_balanced_lane_floor` — Twice-Stronger `1 / N²` Floor for
    `2`-Lane-Block Designs Including `two snakes`, `min53_8`, `min53_16`, & All `digit_lanes.py`
    Mixed-Radix Families; Scopes `MIN-LANES`, `MIN-DESIGN`, `MIN-ODD-DESIGN`, `ALL-AFFINE`):**
    Whenever every block in `IsMultiBlockBalancedLaneDesign N N0 n blocks g` has width `b.k ≤ 2`
    (which holds for every paired-snake design and every `METH-43` mixed-radix lane design in
    `digit_lanes.py` where `N = N0 = 2 * b^{K_p}`) and `N + N0 < n`:
      `(n - N0) * (n - N0 + N) ≤ (N * N) * distinctSumCount n (fun i => A0 * g i + B0)`
    (`S / n² ≥ 1 / N²`, strictly twice the general `1 / (2 N²)` multi-block floor!). -/
theorem max_width_two_multiblock_balanced_lane_floor (N N0 n A0 B0 : Nat)
    (hgt : N + N0 < n) (hA0 : 1 ≤ A0) (blocks : List BalancedBlockSpec) (g : Nat → Nat)
    (hdes : IsMultiBlockBalancedLaneDesign N N0 n blocks g)
    (hw2 : ∀ b ∈ blocks, b.k ≤ 2) :
    (n - N0) * (n - N0 + N) ≤
      (N * N) * distinctSumCount n (fun i => A0 * g i + B0) := by
  obtain ⟨hp, hN, hksum, hnsum, hblks⟩ := hdes
  have hex_max : ∀ (L : List BalancedBlockSpec), L ≠ [] →
      ∃ b ∈ L, ∀ x ∈ L, x.m ≤ b.m := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil =>
        refine ⟨a, List.mem_cons_self .., ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact Nat.le_refl _
        · simp at htail
      | cons a1 as1 =>
        obtain ⟨b, hb_mem, hb_max⟩ := ih (by simp)
        by_cases hab : b.m ≤ a.m
        · refine ⟨a, List.mem_cons_self .., ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact Nat.le_refl _
          · exact Nat.le_trans (hb_max x htail) hab
        · refine ⟨b, List.mem_cons_of_mem a hb_mem, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · omega
          · exact hb_max x htail
  have hne : blocks ≠ [] := by
    intro hempty; subst hempty; simp at hksum; omega
  obtain ⟨bstar, hb_mem, hb_max⟩ := hex_max blocks hne
  have hsum_le : ∀ (L : List BalancedBlockSpec) (M : Nat),
      (∀ x ∈ L, x.m ≤ M) → (L.map (fun x => x.k * x.m)).sum ≤ (L.map (fun x => x.k)).sum * M := by
    intro L M
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hM
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have h1 : a.k * a.m ≤ a.k * M := Nat.mul_le_mul_left a.k (hM a (List.mem_cons_self ..))
      have h2 := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      omega
  have hn_le_Nm : n - N0 ≤ N * bstar.m := by
    have h1 := hsum_le blocks bstar.m hb_max
    rw [hksum] at h1; omega
  have hm2 : 2 ≤ bstar.m := by
    by_cases hlt2 : bstar.m ≤ 1
    · exfalso
      have : N * bstar.m ≤ N * 1 := Nat.mul_le_mul_left N hlt2
      rw [Nat.mul_one] at this; omega
    · omega
  obtain ⟨hfit, hblk⟩ := hblks bstar hb_mem
  have hk_le2 : bstar.k ≤ 2 := hw2 bstar hb_mem
  have hk_ge1 : 1 ≤ bstar.k := hblk.1
  have hk_eq2 : bstar.k = 2 := by
    by_cases hk1 : bstar.k = 1
    · exfalso
      have hc_ne := slope_ne_zero_of_isPerm hp hfit hblk hm2 0 (by omega)
      have hbal := hblk.2.2
      rw [hk1] at hbal
      simp only [sumRangeInt] at hbal
      exact hc_ne (by omega)
    · omega
  rw [hk_eq2] at hfit hblk
  have hfl := two_lane_balanced_block_floor g n bstar.start bstar.m A0 B0 hA0 (by omega) hfit bstar.c hblk hp
  have hmul := Nat.mul_le_mul_left (N * N) hfl
  have hlhs : (N * bstar.m) * (N * bstar.m + N) = N * N * (bstar.m * (bstar.m + 1)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e1 : (N * bstar.m) * (N * bstar.m) = N * N * (bstar.m * bstar.m) := by
      calc (N * bstar.m) * (N * bstar.m) = N * (bstar.m * (N * bstar.m)) := Nat.mul_assoc _ _ _
        _ = N * (N * (bstar.m * bstar.m)) := by
            rw [← Nat.mul_assoc bstar.m N, Nat.mul_comm bstar.m N, Nat.mul_assoc]
        _ = N * N * (bstar.m * bstar.m) := (Nat.mul_assoc _ _ _).symm
    have e2 : (N * bstar.m) * N = N * N * bstar.m := by
      rw [Nat.mul_comm (N * bstar.m) N, Nat.mul_assoc]
    rw [e1, e2, ← Nat.mul_add]
  have hstep1 : (n - N0) * (n - N0 + N) ≤ (N * bstar.m) * (N * bstar.m + N) :=
    Nat.mul_le_mul hn_le_Nm (by omega)
  omega

/-- **Corollary 4a (`alt2_with_base12_fixedParityZero` — Concrete Right-Ideal `MIN-5:3` Alternating-Level
    Instantiation with `digit_ov12`; Scopes `MIN-DESIGN`, `MIN-5:3`, `MIN-ALL`):**
    For ANY `ValidPattern b1 pi1 e1` (including odd bases `b1 = 3, 5, 7, …` with zero `5:3` structure
    of their own!) and ANY `k ≥ 1`, alternating `(b1, pi1, e1)` on upper levels with `digit_ov12`
    (`base12_overlap_pi`, `base12_overlap_e`) on lower levels produces a valid `FixedParityZero`
    (`MIN-5:3`) permutation of `{1, …, 2 * (b1 * 12) ^ k}` that is pointwise identical to the single
    homogeneous base-`(12 * b1)` digit sequence. -/
theorem alt2_with_base12_fixedParityZero (b1 k : Nat) (hk : 1 ≤ k) (pi1 e1 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) :
    IsPerm (2 * (b1 * 12) ^ k)
      (alt2MinDigitSeq b1 pi1 e1 12 base12_overlap_pi base12_overlap_e k) ∧
    FixedParityZero (2 * (b1 * 12) ^ k)
      (alt2MinDigitSeq b1 pi1 e1 12 base12_overlap_pi base12_overlap_e k) ∧
    (∀ i, i < 2 * (b1 * 12) ^ k →
      alt2MinDigitSeq b1 pi1 e1 12 base12_overlap_pi base12_overlap_e k i =
        minDigitSeq (b1 * 12) k (tensorPi 12 pi1 base12_overlap_pi)
          (tensorE b1 12 pi1 e1 base12_overlap_e) i) := by
  have h12 : ValidPattern 12 base12_overlap_pi base12_overlap_e :=
    validPattern_of_check 12 base12_overlap_pi base12_overlap_e (by decide)
  have hd2_12 : pairDefect 2 (2 * 12) (minDigitSeq 12 1 base12_overlap_pi base12_overlap_e) = 0 :=
    by decide
  obtain ⟨hpt, hperm, _⟩ :=
    alt2MinDigitSeq_eq_tensor_minDigitSeq b1 12 k pi1 e1 base12_overlap_pi base12_overlap_e h1 h12
  have h53 :=
    ((tensor_preserves_fixedParityZero b1 12 k hk ⟨6, rfl⟩ pi1 e1 base12_overlap_pi base12_overlap_e
      h1 h12).2 hd2_12).2
  exact ⟨hperm, h53, hpt⟩

/-! ## Section 4: New `b = 16` Counter-Sloped 2-State Champion `digit_ov16c` Breaking `BND-36 ✓`
    and `CNT-39 ✓` (`O(n^{1.763454})` Along `2 · 16^k`, at Every `n`, and in `MIN-5:3`) -/

section Base16Champion

open E34VarLane
open E34VarLaneParity
open E34VarLaneCount

def base16_overlap_pi : Nat → Nat | 0 => 8 | 1 => 9 | 2 => 11 | 3 => 10 | 4 => 12 | 5 => 13 | 6 => 15 | 7 => 14 | 8 => 6 | 9 => 7 | 10 => 5 | 11 => 4 | 12 => 2 | 13 => 3 | 14 => 1 | 15 => 0 | _ => 0
def base16_overlap_e  : Nat → Nat | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 12 | 12 => 13 | 13 => 14 | 14 => 15 | _ => 0

theorem base16_overlap_valid : ValidPattern 16 base16_overlap_pi base16_overlap_e :=
  validPattern_of_check 16 base16_overlap_pi base16_overlap_e (by decide)

private def ov16c_D_FF : List (Int × Int) := [(-15, -15), (-14, -15), (-14, -14), (-13, -15), (-13, -14), (-13, -12), (-12, -14), (-12, -12), (-11, -15), (-11, -13), (-11, -12), (-11, -11), (-10, -15), (-10, -14), (-10, -12), (-10, -11), (-10, -10), (-9, -15), (-9, -14), (-9, -12), (-9, -11), (-9, -10), (-9, -8), (-8, -14), (-8, -12), (-8, -10), (-8, -8), (-7, -13), (-7, -12), (-7, -11), (-7, -9), (-7, -8), (-7, -7), (-7, -1), (-6, -12), (-6, -11), (-6, -10), (-6, -8), (-6, -7), (-6, -6), (-6, -1), (-6, 0), (-5, -11), (-5, -10), (-5, -8), (-5, -7), (-5, -6), (-5, -5), (-5, -4), (-5, -1), (-5, 0), (-4, -10), (-4, -8), (-4, -4), (-4, 0), (-3, -9), (-3, -8), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -8), (-2, -7), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -7), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 7), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 7), (2, 8), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 8), (3, 9), (4, 0), (4, 4), (4, 8), (4, 10), (5, 0), (5, 1), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 10), (5, 11), (6, 0), (6, 1), (6, 6), (6, 7), (6, 8), (6, 10), (6, 11), (6, 12), (7, 1), (7, 7), (7, 8), (7, 9), (7, 11), (7, 12), (7, 13), (8, 8), (8, 10), (8, 12), (8, 14), (9, 8), (9, 10), (9, 11), (9, 12), (9, 14), (9, 15), (10, 10), (10, 11), (10, 12), (10, 14), (10, 15), (11, 11), (11, 12), (11, 13), (11, 15), (12, 12), (12, 14), (13, 12), (13, 14), (13, 15), (14, 14), (14, 15), (15, 15)]
private def ov16c_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [], [], [], [], [(0, 0)], [], [], [], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [], [(-1, -1)], [], [(-1, -1), (0, 0)], [], [], [], [(0, 0)], [], [(0, 0)], [], [], [], [], []],
  [[(0, 0)], [(-1, -1), (0, 0)], [], [(-1, -1)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [], [], []],
  [[(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [], []],
  [[], [(-1, -1), (0, 0)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [], []],
  [[], [], [(-1, -1)], [], [(-1, -1)], [], [(-1, -1)], [], [(-1, -1), (0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(0, 0)], []],
  [[], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1), (0, 0)], [(-1, -1)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [], [], [(-1, -1)], [], [(-1, -1)], [], [], [], [(-1, -1), (0, 0)], [], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [], [], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [], [], [(-1, -1)], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [], [], [], [(-1, -1)], [], [], [], [], [(-1, -1)], [(-1, -1), (0, 0)]]
]
private def ov16c_st_FF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
private def ov16c_mat_FF : List (List Int) := [[151, -29], [100, -8]]
private def ov16c_w_FF : List Int := [100000, -21017]

private def ov16c_D_GG : List (Int × Int) := [(-15, -7), (-14, -7), (-14, -6), (-13, -7), (-13, -6), (-13, -4), (-12, -6), (-12, -4), (-11, -7), (-11, -5), (-11, -4), (-11, -3), (-10, -7), (-10, -6), (-10, -4), (-10, -3), (-10, -2), (-9, -7), (-9, -6), (-9, -4), (-9, -3), (-9, -2), (-9, 0), (-8, -6), (-8, -4), (-8, -2), (-8, 0), (-7, -7), (-7, -5), (-7, -4), (-7, -3), (-7, -1), (-7, 0), (-6, -7), (-6, -6), (-6, -4), (-6, -3), (-6, -2), (-6, -1), (-6, 0), (-6, 1), (-5, -6), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-4, -4), (-4, -2), (-4, 0), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (5, -1), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, -1), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 6), (6, 7), (7, 0), (7, 1), (7, 3), (7, 4), (7, 5), (7, 7), (8, 0), (8, 2), (8, 4), (8, 6), (9, 0), (9, 2), (9, 3), (9, 4), (9, 6), (9, 7), (10, 2), (10, 3), (10, 4), (10, 6), (10, 7), (11, 3), (11, 4), (11, 5), (11, 7), (12, 4), (12, 6), (13, 4), (13, 6), (13, 7), (14, 6), (14, 7), (15, 7)]
private def ov16c_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [], [], [(-1, -1)], [], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [], [], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [], [], [], [], [(-1, -1)], [], [(-1, -1)], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], []],
  [[(-1, 0), (0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [], [], [(-1, -1)], [], [(-1, -1)], [], [(-1, -1)], []],
  [[(-1, 0), (0, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [(0, 0)], [(0, 0)], [(0, 0)], [], [(0, 0)], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [], [], [], [(0, 0)], [], [(0, 0)], [], [], [], [], [], [(-1, -1)], [], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [], [(0, 0)], [(0, 0)], [], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [(0, 0)], [(0, 0)], [], [], [], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [], [(0, 0)], [], [], [], [], [], [], [(-1, -1)], [(-1, -1)]]
]
private def ov16c_st_GG : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 0)]]
private def ov16c_mat_GG : List (List Int) := [[135, -3], [96, -2]]
private def ov16c_w_GG : List Int := [1000000, -22244]

private def ov16c_D_GF : List (Int × Int) := [(-15, -7), (-14, -6), (-13, -5), (-13, -4), (-12, -4), (-12, -3), (-11, -3), (-11, -1), (-10, -2), (-10, -1), (-9, -1), (-9, 0), (-8, 0), (-8, 1), (-7, -1), (-7, 1), (-7, 3), (-7, 7), (-6, 0), (-6, 2), (-6, 3), (-6, 8), (-5, 0), (-5, 1), (-5, 2), (-5, 3), (-5, 4), (-5, 8), (-5, 9), (-5, 10), (-4, 0), (-4, 1), (-4, 2), (-4, 3), (-4, 4), (-4, 5), (-4, 8), (-4, 9), (-4, 10), (-4, 11), (-3, -1), (-3, 1), (-3, 3), (-3, 5), (-3, 7), (-3, 9), (-3, 11), (-2, 0), (-2, 3), (-2, 4), (-2, 7), (-2, 8), (-2, 11), (-2, 12), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (-1, 9), (-1, 10), (-1, 11), (-1, 12), (-1, 13), (-1, 14), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (1, 1), (1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (1, 13), (1, 15), (2, 3), (2, 4), (2, 7), (2, 11), (2, 12), (2, 14), (2, 15), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (4, 4), (4, 5), (4, 6), (4, 7), (4, 12), (4, 13), (4, 14), (4, 15), (5, 5), (5, 7), (5, 13), (5, 15), (6, 7), (6, 14), (6, 15), (7, 7), (7, 14), (7, 15), (8, 14), (8, 15), (9, 13), (9, 15), (10, 14), (10, 15), (11, 14), (11, 15), (12, 14), (12, 15), (13, 15), (14, 15), (15, 15)]
private def ov16c_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1), (0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(0, 0)]],
  [[], [], [], [(0, 0)], [(0, 0)], [], [], [(0, 0)], [], [], [(-1, -1)], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)]],
  [[], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [], [(0, 0)], [], [(0, 0)], [], [], [], [], [], [(-1, -1), (0, 0)], [], [(-1, -1), (0, 0)]],
  [[], [], [], [], [], [], [], [(0, 0)], [], [], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [], [], [], [(0, 0)], [], [], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [], [(-1, 0)], [], [], [], [(-1, 0)], [], [], [], [], [], [(0, 0)], [], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [(-1, 0)], [(-1, 0)], [], [], [], [], [(-1, 0)], [], [], [], [], [], [(0, 0)], [(0, 0)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0)], [], [], [], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)]],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
private def ov16c_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
private def ov16c_mat_GF : List (List Int) := [[141, -12], [93, -1]]
private def ov16c_w_GF : List Int := [1000000, -89786]

set_option maxRecDepth 16384

private theorem ov16c_cov_FF : ∀ d0 d1, d0 < 16 → d1 < 16 →
    ffDigit 16 base16_overlap_pi base16_overlap_e d0 d1 ∈ ov16c_D_FF :=
  all_range_cov 16 _ _ (by decide +kernel)

private theorem ov16c_cov_GG : ∀ d0 d1, d0 < 16 → d1 < 16 →
    ggDigit 16 base16_overlap_pi base16_overlap_e d0 d1 ∈ ov16c_D_GG :=
  all_range_cov 16 _ _ (by decide +kernel)

private theorem ov16c_cov_GF : ∀ d0 d1, d0 < 16 → d1 < 16 →
    gfDigit 16 base16_overlap_pi base16_overlap_e d0 d1 ∈ ov16c_D_GF :=
  all_range_cov 16 _ _ (by decide +kernel)

private theorem ov16c_bds_FF : ∀ d ∈ ov16c_D_FF,
    -((15 : Nat) : Int) ≤ d.1 ∧ d.1 ≤ ((15 : Nat) : Int) ∧
    -((15 : Nat) : Int) ≤ d.2 ∧ d.2 ≤ ((15 : Nat) : Int) :=
  all_D_bounds 15 _ (by decide +kernel)

private theorem ov16c_bds_GG : ∀ d ∈ ov16c_D_GG,
    -((15 : Nat) : Int) ≤ d.1 ∧ d.1 ≤ ((15 : Nat) : Int) ∧
    -((15 : Nat) : Int) ≤ d.2 ∧ d.2 ≤ ((15 : Nat) : Int) :=
  all_D_bounds 15 _ (by decide +kernel)

private theorem ov16c_bds_GF : ∀ d ∈ ov16c_D_GF,
    -((15 : Nat) : Int) ≤ d.1 ∧ d.1 ≤ ((15 : Nat) : Int) ∧
    -((15 : Nat) : Int) ≤ d.2 ∧ d.2 ≤ ((15 : Nat) : Int) :=
  all_D_bounds 15 _ (by decide +kernel)

private theorem ov16c_tbl_eq_FF : buildResTable 16 ov16c_D_FF = ov16c_tbl_FF := by decide +kernel
private theorem ov16c_tbl_eq_GG : buildResTable 16 ov16c_D_GG = ov16c_tbl_GG := by decide +kernel
private theorem ov16c_tbl_eq_GF : buildResTable 16 ov16c_D_GF = ov16c_tbl_GF := by decide +kernel

private theorem ov16c_auto_FF :
    checkAutomaton 16 (lookupResTable ov16c_tbl_FF) ov16c_st_FF 1 ov16c_mat_FF = true := by
  decide +kernel

private theorem ov16c_auto_GG :
    checkAutomaton 16 (lookupResTable ov16c_tbl_GG) ov16c_st_GG 1 ov16c_mat_GG = true := by
  decide +kernel

private theorem ov16c_auto_GF :
    checkAutomaton 16 (lookupResTable ov16c_tbl_GF) ov16c_st_GF 1 ov16c_mat_GF = true := by
  decide +kernel

/-- **Scope `MIN-ALL` / `MIN-5:3` / `MIN-DESIGN` (`digit_ov16c`, Breaking `BND-36 ✓`):**
    Counter-sloped 4-unit 2-state base-16 overlap construction (`O(n^{1.763454})`, exact exponent
    `log_{16}((133 + √17617)/2) ≈ 1.76345303`, strictly `5:3`) along `n = 2 · 16^k`:
      `S · 10000^k ≤ 1299831^k + 1328647^k + 2 · 1326500^k + 2 · 16^k · 10000^k`
      `            ≤ 4 · 1328647^k + 2 · 16^k · 10000^k`. -/
theorem base16_overlap_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) ∧
    FixedParityZero (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) ∧
    pairDefect 2 (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) = 0 ∧
    distinctSumCount (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) * 10000 ^ k ≤
      1299831 ^ k + 1328647 ^ k + 2 * 1326500 ^ k + 2 * 16 ^ k * 10000 ^ k ∧
    distinctSumCount (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) * 10000 ^ k ≤
      4 * 1328647 ^ k + 2 * 16 ^ k * 10000 ^ k := by
  have ⟨hperm, htight, htop⟩ := minDigit_three_automata_bound 16 k hk
    base16_overlap_pi base16_overlap_e base16_overlap_valid 10000 1328647
    ov16c_D_FF 15 1 2 ov16c_tbl_FF ov16c_st_FF ov16c_mat_FF ov16c_w_FF 1299831
    ov16c_D_GG 15 1 2 ov16c_tbl_GG ov16c_st_GG ov16c_mat_GG ov16c_w_GG 1328647
    ov16c_D_GF 15 1 2 ov16c_tbl_GF ov16c_st_GF ov16c_mat_GF ov16c_w_GF 1326500
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide +kernel) (by decide +kernel)
    (all_D_neg _ (by decide +kernel)) (all_D_neg _ (by decide +kernel))
    ov16c_cov_FF ov16c_cov_GG ov16c_cov_GF
    ov16c_bds_FF ov16c_bds_GG ov16c_bds_GF
    ov16c_tbl_eq_FF ov16c_tbl_eq_GG ov16c_tbl_eq_GF
    ov16c_auto_FF ov16c_auto_GG ov16c_auto_GF
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hd2_1 : pairDefect 2 (2 * 16) (minDigitSeq 16 1 base16_overlap_pi base16_overlap_e) = 0 :=
    by decide +kernel
  have hd2 : pairDefect 2 (2 * 16 ^ k) (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 16 k 2 hk (by omega) (by decide)
      base16_overlap_pi base16_overlap_e base16_overlap_valid).2.2.2.2
    rw [hsc, hd2_1, Nat.mul_zero]
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 16 ^ k) _ hd2
  exact ⟨hperm, h53, hd2, htight, htop⟩

/-- **Scope `MIN-5:3` (`five_three_base16_automaton_bound`):**
    For every `k ≥ 1`, `digit_ov16c` gives a strictly `5:3` (`FixedParityZero`, `z_0 = 3h + 1`)
    permutation of `{1, …, 2 · 16^k}` (`4h` with `h = 8 · 16^{k-1}`) satisfying
    `S · 10000^k ≤ 4 · 1328647^k + (4h) · 10000^k = O(n^{1.763454})`. -/
theorem five_three_base16_automaton_bound (k : Nat) (hk : 1 ≤ k) :
    ∃ π : Nat → Nat,
      let h := 8 * 16 ^ (k - 1)
      IsPerm (4 * h) π ∧
      FixedParityZero (4 * h) π ∧
      clsQ 2 π 0 (4 * h + 1) = 3 * h + 1 ∧
      distinctSumCount (4 * h) π * 10000 ^ k ≤ 4 * 1328647 ^ k + (4 * h) * 10000 ^ k := by
  have ⟨hperm, h53, hd2, _, htop⟩ := base16_overlap_automaton_bound k hk
  have hn : 2 * 16 ^ k = 4 * (8 * 16 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega
  refine ⟨minDigitSeq 16 k base16_overlap_pi base16_overlap_e, ?_, ?_, ?_, ?_⟩
  · simpa [hn] using hperm
  · simpa [hn] using h53
  · have hdef_id := defect_add_two_cls0 2 (by omega) (2 * 16 ^ k)
      (minDigitSeq 16 k base16_overlap_pi base16_overlap_e)
    have hkt := keepTotal_perm_mul 2 (16 ^ k) (by omega)
      (minDigitSeq 16 k base16_overlap_pi base16_overlap_e) hperm
    rw [hd2, hkt, hn] at hdef_id
    have hpow : 16 ^ k = 2 * (8 * 16 ^ (k - 1)) := by omega
    omega
  · simpa [hn] using htop

private theorem ov16_supp (D : List (Int × Int))
    (hD : ∀ d ∈ D, -((15 : Nat) : Int) ≤ d.1 ∧ d.1 ≤ ((15 : Nat) : Int) ∧
                   -((15 : Nat) : Int) ≤ d.2 ∧ d.2 ≤ ((15 : Nat) : Int))
    (k : Nat) : SuppMargin (expandP 16 D k) (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k)) 1 := by
  have h := expandP_suppMargin 16 1 15 2 (by omega) (by omega) (by omega) D hD k
  have hlo : -((2 : Nat) : Int) * ((16 : Nat) : Int) ^ k = -((2 * 16 ^ k : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
  have hw : 2 * 2 * 16 ^ k = 2 * (2 * 16 ^ k) := Nat.mul_assoc 2 2 (16 ^ k)
  rw [hlo, hw] at h
  exact h

private theorem ov16_counts (k : Nat) :
    (cntPat (expandP 16 ov16c_D_FF k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat * 10000 ^ k ≤
      2 * 1299831 ^ k ∧
    (cntPat (expandP 16 ov16c_D_GG k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat * 10000 ^ k ≤
      2 * 1328647 ^ k ∧
    (cntPat (expandP 16 ov16c_D_GF k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat * 10000 ^ k ≤
      2 * 1326500 ^ k := by
  refine ⟨?_, ?_, ?_⟩
  · exact automaton_lyapunov_toNat 16 1 15 2 (by omega) (by omega) (by omega) ov16c_D_FF
      ov16c_bds_FF ov16c_tbl_FF ov16c_tbl_eq_FF ov16c_st_FF ov16c_mat_FF ov16c_w_FF 1299831 10000
      ov16c_auto_FF (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) k
  · exact automaton_lyapunov_toNat 16 1 15 2 (by omega) (by omega) (by omega) ov16c_D_GG
      ov16c_bds_GG ov16c_tbl_GG ov16c_tbl_eq_GG ov16c_st_GG ov16c_mat_GG ov16c_w_GG 1328647 10000
      ov16c_auto_GG (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) k
  · exact automaton_lyapunov_toNat 16 1 15 2 (by omega) (by omega) (by omega) ov16c_D_GF
      ov16c_bds_GF ov16c_tbl_GF ov16c_tbl_eq_GF ov16c_st_GF ov16c_mat_GF ov16c_w_GF 1326500 10000
      ov16c_auto_GF (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) k

/-- **Scope `MIN-DESIGN` / `ALL-AFFINE` (`base16_design_bound`):**
    The digit-reversed variable-lane design over `digit_ov16c`, for every level `k ≥ 1`, every
    `M ≥ 1`, `s < 16^k`, every extension step `c`, and every affine reading `A0 * v + B0`:
    `S · 10000^k ≤ 8 · 1328647^k · (2CX + 1)(2CT + 1)(M + c)² + 2(M · 16^k + c · s) · 10000^k`. -/
theorem base16_design_bound (k M c s A0 B0 : Nat) (hk : 1 ≤ k) (hM : 1 ≤ M) (hs : s < 16 ^ k) :
    distinctSumCount (2 * (M * 16 ^ k + c * s))
        (fun t => A0 * varLaneSeq (16 ^ k) (szF 16 k M c s) (digitVal 16 k base16_overlap_pi)
          (Wv 16 k base16_overlap_pi base16_overlap_e) t + B0) * 10000 ^ k ≤
      8 * 1328647 ^ k * ((2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * ((M + c) * (M + c)))) +
        2 * (M * 16 ^ k + c * s) * 10000 ^ k := by
  have h := digitRev_design_planar_bound 16 k M c s A0 B0 hk hM hs
    base16_overlap_pi base16_overlap_e base16_overlap_valid
    ov16c_D_FF ov16c_D_GG ov16c_D_GF ov16c_cov_FF ov16c_cov_GG ov16c_cov_GF
    (2 * 16 ^ k) (2 * 16 ^ k) (2 * 16 ^ k)
    (ov16_supp _ ov16c_bds_FF k) (ov16_supp _ ov16c_bds_GG k) (ov16_supp _ ov16c_bds_GF k)
  obtain ⟨hF, hG, hGF⟩ := ov16_counts k
  have hpF : 1299831 ^ k ≤ 1328647 ^ k := Nat.pow_le_pow_left (by omega) k
  have hpGF : 1326500 ^ k ≤ 1328647 ^ k := Nat.pow_le_pow_left (by omega) k
  generalize (2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * ((M + c) * (M + c))) = K at h ⊢
  generalize (cntPat (expandP 16 ov16c_D_FF k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat = NF at h hF
  generalize (cntPat (expandP 16 ov16c_D_GG k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat = NG at h hG
  generalize (cntPat (expandP 16 ov16c_D_GF k) [(0, 0)] (-((2 * 16 ^ k : Nat) : Int)) (2 * (2 * 16 ^ k))).toNat = NGF at h hGF
  generalize distinctSumCount _ _ = S at h ⊢
  generalize 10000 ^ k = Qk at hF hG hGF ⊢
  generalize 1328647 ^ k = P at hpF hpGF hG ⊢
  generalize 1299831 ^ k = P1 at hpF hF
  generalize 1326500 ^ k = P3 at hpGF hGF
  have h1 : S * Qk ≤ ((NF + NG + 2 * NGF) * K + 2 * (M * 16 ^ k + c * s)) * Qk := Nat.mul_le_mul_right Qk h
  have h2 : ((NF + NG + 2 * NGF) * K + 2 * (M * 16 ^ k + c * s)) * Qk =
      (NF * Qk + NG * Qk + 2 * (NGF * Qk)) * K + 2 * (M * 16 ^ k + c * s) * Qk := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm K Qk]
  have h3 : NF * Qk + NG * Qk + 2 * (NGF * Qk) ≤ 8 * P := by omega
  have h4 := Nat.mul_le_mul_right K h3
  omega

/-- Polynomial log-factor envelope `(2CX + 1)(2CT + 1) · 16²` for the every-`n` bound over `digit_ov16c`. -/
def Kb16 (k : Nat) : Nat := (2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * (16 * 16))

/-- **Scope `MIN-ALL` / `MIN-ODD-ALL` (`base16_every_n_bound`, Breaking `CNT-39 ✓`):**
    For every `n ≥ 32`, there exists a permutation `π` of `{1, …, n}` and level `k ≥ 1` with
    `2 · 16^k ≤ n < 2 · 16^{k+1}` such that BOTH in `#34` and in the odd reading `2v + 1`:
      `S · 10000^k ≤ 8 · 1328647^k · Kb16(k) + 2n · 10000^k`,
    proving `g(n), g_odd(n) = O(n^{log_{16} 132.8647} · (log n)³)` (`log_{16} 132.8647 < 1.763454`)
    for **every** `n`! -/
theorem base16_every_n_bound (n : Nat) (hn : 32 ≤ n) :
    ∃ π : Nat → Nat, ∃ k, 1 ≤ k ∧ 2 * 16 ^ k ≤ n ∧ n < 2 * 16 ^ (k + 1) ∧ IsPerm n π ∧
      distinctSumCount n π * 10000 ^ k ≤ 8 * 1328647 ^ k * Kb16 k + 2 * n * 10000 ^ k ∧
      distinctSumCount n (fun i => 2 * π i + 1) * 10000 ^ k ≤ 8 * 1328647 ^ k * Kb16 k + 2 * n * 10000 ^ k := by
  obtain ⟨k, hk1, hk2⟩ := exists_level 16 (by omega) (n / 2) (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk2; omega
    · exact h0
  have hpos : 0 < 16 ^ k := Nat.one_le_pow k 16 (by omega)
  have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
  let M := n / 2 / 16 ^ k
  let s := n / 2 % 16 ^ k
  have hNs : 16 ^ k * M + s = n / 2 := Nat.div_add_mod (n / 2) (16 ^ k)
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hM15 : M ≤ 15 := by
    have : n / 2 / 16 ^ k < 16 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hpow] at hk2; rw [Nat.mul_comm]; exact hk2)
    omega
  have hs : s < 16 ^ k := Nat.mod_lt _ hpos
  have hN : 2 * (M * 16 ^ k + 1 * s) = 2 * (n / 2) := by rw [Nat.mul_comm M]; omega
  have hlev1 : 2 * 16 ^ k ≤ n := by omega
  have hlev2 : n < 2 * 16 ^ (k + 1) := by omega
  have hKle : (2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * ((M + 1) * (M + 1))) ≤ Kb16 k := by
    unfold Kb16
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  have hKle' := Nat.mul_le_mul_left (8 * 1328647 ^ k) hKle
  let D := varLaneSeq (16 ^ k) (szF 16 k M 1 s) (digitVal 16 k base16_overlap_pi)
    (Wv 16 k base16_overlap_pi base16_overlap_e)
  have hVY := upperVY_of_pattern 16 k base16_overlap_pi base16_overlap_e base16_overlap_valid
  have hsz : szF 16 k M 1 s = fun v => M + (if decide (digitRev 16 k v < s) then 1 else 0) := by
    funext v; simp [szF, ext]
  have hperm : IsPerm (2 * (M * 16 ^ k + s)) D := by
    have := digitRev_design_isPerm 16 k M s (by omega) hM1 (by omega) _ _ hVY
    simp only [D]; rw [hsz]; exact this
  have hb34 := base16_design_bound k M 1 s 1 0 hk hM1 hs
  have hbodd := base16_design_bound k M 1 s 2 1 hk hM1 hs
  have hcongr1 : distinctSumCount (2 * (M * 16 ^ k + 1 * s)) (fun t => 1 * D t + 0) =
      distinctSumCount (2 * (M * 16 ^ k + 1 * s)) D := by
    apply distinctSumCount_congr'; intro i _; simp
  rw [hcongr1] at hb34
  rw [hN] at hb34 hbodd
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · have hn2 : 2 * (n / 2) = n := by omega
    rw [hn2] at hb34 hbodd
    refine ⟨D, k, hk, hlev1, hlev2, ?_, ?_, ?_⟩
    · have : 2 * (M * 16 ^ k + s) = n := by omega
      rw [← this]; exact hperm
    · have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by rw [Nat.mul_assoc 2]; omega
      omega
    · have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by rw [Nat.mul_assoc 2]; omega
      have hD : distinctSumCount n (fun i => 2 * D i + 1) =
          distinctSumCount n (fun t => 2 * varLaneSeq (16 ^ k) (szF 16 k M 1 s)
            (digitVal 16 k base16_overlap_pi) (Wv 16 k base16_overlap_pi base16_overlap_e) t + 1) := rfl
      rw [hD]; omega
  · have hn2 : 2 * (n / 2) + 1 = n := by omega
    let L := varLaneList (16 ^ k) (szF 16 k M 1 s) (digitVal 16 k base16_overlap_pi)
      (Wv 16 k base16_overlap_pi base16_overlap_e)
    have hoffs : offs (szF 16 k M 1 s) (16 ^ k) = M * 16 ^ k + s := by
      have := n_eq 16 k M 1 s (by omega) (by omega); omega
    have hWlt : ∀ u, u < 16 ^ k → Wv 16 k base16_overlap_pi base16_overlap_e u < 16 ^ k :=
      fun u hu => Wv_lt 16 k _ _ base16_overlap_valid u hu
    have hWinj : ∀ u1 u2, u1 < 16 ^ k → u2 < 16 ^ k →
        Wv 16 k base16_overlap_pi base16_overlap_e u1 =
        Wv 16 k base16_overlap_pi base16_overlap_e u2 → u1 = u2 := by
      intro u1 u2 h1 h2 heq
      have y1 := hVY.2.2.2.1 u1 h1; have y2 := hVY.2.2.2.1 u2 h2
      unfold Wv at heq
      exact hVY.2.2.2.2.1 u1 u2 h1 h2 (by omega)
    have hWsurj : ∀ v, v < 16 ^ k → ∃ u, u < 16 ^ k ∧
        Wv 16 k base16_overlap_pi base16_overlap_e u = v := by
      intro v hv
      obtain ⟨u, hu, hy⟩ := hVY.2.2.2.2.2 (2 * 16 ^ k - v) (by omega) (by omega)
      exact ⟨u, hu, by unfold Wv; omega⟩
    have hpermA := varLane_append_isPerm (16 ^ k) (szF 16 k M 1 s) (digitVal 16 k base16_overlap_pi)
      (Wv 16 k base16_overlap_pi base16_overlap_e) (fun v _ => szF_pos 16 k M 1 s v hM1)
      hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
    rw [hoffs] at hpermA
    let π := fun i => (L ++ [2 * (M * 16 ^ k + s) + 1]).getD i 0
    have hLlen : L.length = 2 * (M * 16 ^ k + s) := by
      have hp := varLane_perm (16 ^ k) (szF 16 k M 1 s) (digitVal 16 k base16_overlap_pi)
        (Wv 16 k base16_overlap_pi base16_overlap_e) (fun v _ => szF_pos 16 k M 1 s v hM1)
        hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
      rw [hp.length_eq, List.length_range', hoffs]
    have hagree : ∀ i, i < 2 * (n / 2) → π i = D i := by
      intro i hi
      have hi' : i < L.length := by omega
      show (L ++ [2 * (M * 16 ^ k + s) + 1]).getD i 0 = L.getD i 0
      simp only [List.getD]; rw [List.getElem?_append_left hi']
    have hN0 : 2 * (M * 16 ^ k + s) + 1 = n := by omega
    refine ⟨π, k, hk, hlev1, hlev2, ?_, ?_, ?_⟩
    · rw [← hN0]; exact hpermA
    · have ht := E34AllNMin.append_tail_distinctSumCount_le (2 * (n / 2)) 1 π
      rw [hn2] at ht
      rw [distinctSumCount_congr' _ π D hagree] at ht
      have e1 : (distinctSumCount n π) * 10000 ^ k ≤
          (distinctSumCount (2 * (n / 2)) D + 1 * n) * 10000 ^ k := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul] at e1
      have : 2 * (n / 2) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
    · have ht := E34AllNMin.append_tail_distinctSumCount_le (2 * (n / 2)) 1 (fun i => 2 * π i + 1)
      rw [hn2] at ht
      have hc : distinctSumCount (2 * (n / 2)) (fun i => 2 * π i + 1) =
          distinctSumCount (2 * (n / 2)) (fun t => 2 * varLaneSeq (16 ^ k) (szF 16 k M 1 s)
            (digitVal 16 k base16_overlap_pi) (Wv 16 k base16_overlap_pi base16_overlap_e) t + 1) :=
        distinctSumCount_congr' _ _ _ (fun i hi => by
          show 2 * π i + 1 = 2 * D i + 1
          rw [hagree i hi])
      rw [hc] at ht
      have e1 := Nat.mul_le_mul_right (10000 ^ k) ht
      rw [Nat.add_mul] at e1
      have : 2 * (n / 2) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega

/-- Polynomial log-factor envelope `(2CX + 1)(2CT + 1) · 32²` (`M ≤ 30`, `c = 2`) for `MIN-5:3`. -/
def Kb16f (k : Nat) : Nat := (2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * (32 * 32))

/-- **Scope `MIN-5:3` (`base16_fiveThree_every_n_bound`, Breaking `CNT-39 ✓` in `MIN-5:3`):**
    For every `n ≥ 64` with `n ≡ 0` or `1 (mod 4)`, the two-pair extension (`CNT-36 ✓`) of
    `digit_ov16c` produces a `5:3` permutation (`FixedParityZero`) satisfying
      `S · 10000^k ≤ 8 · 1328647^k · Kb16f(k) + 2n · 10000^k` (`4 · 16^k ≤ n < 64 · 16^k`),
    proving the `5:3` minimum is `O(n^{1.763454 + o(1)})` at every `n ≡ 0, 1 (mod 4)`! -/
theorem base16_fiveThree_every_n_bound (n : Nat) (hn : 64 ≤ n) (h4 : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ π : Nat → Nat, ∃ k, 1 ≤ k ∧ 4 * 16 ^ k ≤ n ∧ n < 64 * 16 ^ k ∧ IsPerm n π ∧ FixedParityZero n π ∧
      distinctSumCount n π * 10000 ^ k ≤ 8 * 1328647 ^ k * Kb16f k + 2 * n * 10000 ^ k := by
  obtain ⟨k, M, s, hMe, hM2, hMb, hs, heq, hperm, h53⟩ :=
    every_size_mod4_fiveThree 16 base16_overlap_pi base16_overlap_e base16_overlap_valid
      (4 * (n / 4)) (by omega) (by omega)
  have hpos : 0 < 16 ^ k := Nat.one_le_pow k 16 (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hs heq; omega
    · exact h0
  have hsz : szF 16 k M 2 s = fun v => M + (if decide (digitRev 16 k v < s) then 2 else 0) := by
    funext v; unfold szF ext; split <;> simp_all
  have hWeq : Wv 16 k base16_overlap_pi base16_overlap_e =
      fun u => 2 * 16 ^ k - yVal 16 k base16_overlap_pi base16_overlap_e u := rfl
  have hb := base16_design_bound k M 2 s 1 0 hk (by omega) hs
  rw [hsz, hWeq] at hb
  rw [← heq] at hb
  have hcongr : distinctSumCount (4 * (n / 4)) (fun t => 1 * varLaneSeq (16 ^ k)
      (fun v => M + (if decide (digitRev 16 k v < s) then 2 else 0)) (digitVal 16 k base16_overlap_pi)
      (fun u => 2 * 16 ^ k - yVal 16 k base16_overlap_pi base16_overlap_e u) t + 0) =
      distinctSumCount (4 * (n / 4)) (varLaneSeq (16 ^ k)
      (fun v => M + (if decide (digitRev 16 k v < s) then 2 else 0)) (digitVal 16 k base16_overlap_pi)
      (fun u => 2 * 16 ^ k - yVal 16 k base16_overlap_pi base16_overlap_e u)) := by
    apply distinctSumCount_congr'; intro i _; simp
  rw [hcongr] at hb
  have hKle : (2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * ((M + 2) * (M + 2))) ≤ Kb16f k := by
    unfold Kb16f
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  have hKle' := Nat.mul_le_mul_left (8 * 1328647 ^ k) hKle
  have hlo : 4 * 16 ^ k ≤ 4 * (n / 4) := by
    have : 2 * 16 ^ k ≤ M * 16 ^ k := Nat.mul_le_mul_right _ hM2
    omega
  have hhi : 4 * (n / 4) + 1 < 64 * 16 ^ k := by
    have : M * 16 ^ k ≤ 30 * 16 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases h4 with h0 | h1
  · have hn0 : 4 * (n / 4) = n := by omega
    rw [hn0] at hb hperm h53 hlo hhi
    refine ⟨_, k, hk, hlo, by omega, hperm, h53, ?_⟩
    have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by rw [Nat.mul_assoc 2]; omega
    omega
  · have hn1 : 4 * (n / 4) + 1 = n := by omega
    have hVY := upperVY_of_pattern 16 k base16_overlap_pi base16_overlap_e base16_overlap_valid
    let size := fun v => M + (if decide (digitRev 16 k v < s) then 2 else 0)
    let W := fun u => 2 * 16 ^ k - yVal 16 k base16_overlap_pi base16_overlap_e u
    have hWlt : ∀ u, u < 16 ^ k → W u < 16 ^ k := fun u hu => Wv_lt 16 k _ _ base16_overlap_valid u hu
    have hWinj : ∀ u1 u2, u1 < 16 ^ k → u2 < 16 ^ k → W u1 = W u2 → u1 = u2 := by
      intro u1 u2 h1' h2' heq'
      have y1 := hVY.2.2.2.1 u1 h1'; have y2 := hVY.2.2.2.1 u2 h2'
      exact hVY.2.2.2.2.1 u1 u2 h1' h2' (by simp only [W] at heq'; omega)
    have hWsurj : ∀ v, v < 16 ^ k → ∃ u, u < 16 ^ k ∧ W u = v := by
      intro v hv
      obtain ⟨u, hu, hy⟩ := hVY.2.2.2.2.2 (2 * 16 ^ k - v) (by omega) (by omega)
      exact ⟨u, hu, by simp only [W]; omega⟩
    have hsize1 : ∀ v, v < 16 ^ k → 1 ≤ size v := fun v _ => by simp only [size]; omega
    have hoffs : offs size (16 ^ k) = M * 16 ^ k + 2 * s := by
      have h := offs_extended_step M 2 (16 ^ k) (fun v => decide (digitRev 16 k v < s))
      rw [digitRev_count 16 k s (by omega) (by omega)] at h
      exact h
    let L := varLaneList (16 ^ k) size (digitVal 16 k base16_overlap_pi) W
    have hLlen : L.length = 4 * (n / 4) := by
      have hp := varLane_perm (16 ^ k) size (digitVal 16 k base16_overlap_pi) W hsize1
        hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
      rw [hp.length_eq, List.length_range', hoffs]; omega
    let π := fun i => (L ++ [n]).getD i 0
    have hpermA := varLane_append_isPerm (16 ^ k) size (digitVal 16 k base16_overlap_pi) W hsize1
      hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
    have hnn : 2 * offs size (16 ^ k) + 1 = n := by omega
    rw [hnn] at hpermA
    have hL53 := varLaneList_fiveThree (16 ^ k) size (digitVal 16 k base16_overlap_pi) W
      (fun v _ => by simp only [size]; split <;> omega) hVY.1 (fun u hu => by have := hWlt u hu; omega)
    have h53A := fiveThree_of_list (L ++ [n]) (fiveThree_append_odd L n (by omega) hL53)
    rw [List.length_append, hLlen, List.length_singleton, hn1] at h53A
    have hagree : ∀ i, i < 4 * (n / 4) → π i = varLaneSeq (16 ^ k) size (digitVal 16 k base16_overlap_pi) W i := by
      intro i hi
      have hi' : i < L.length := by omega
      show (L ++ [n]).getD i 0 = L.getD i 0
      simp only [List.getD]; rw [List.getElem?_append_left hi']
    refine ⟨π, k, hk, by omega, by omega, hpermA, h53A, ?_⟩
    have ht := E34AllNMin.append_tail_distinctSumCount_le (4 * (n / 4)) 1 π
    rw [hn1] at ht
    rw [distinctSumCount_congr' _ π _ hagree] at ht
    have e1 := Nat.mul_le_mul_right (10000 ^ k) ht
    rw [Nat.add_mul] at e1
    have : 4 * (n / 4) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
      rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
    have hb' : distinctSumCount (4 * (n / 4)) (varLaneSeq (16 ^ k) size (digitVal 16 k base16_overlap_pi) W) *
        10000 ^ k ≤ 8 * 1328647 ^ k * ((2 * CXk 16 k + 1) * ((2 * CTk 16 k + 1) * ((M + 2) * (M + 2)))) +
        4 * (n / 4) * 10000 ^ k := hb
    omega

/-- **Right-Ideal `5:3` Heredity into the New Base-16 Champion (`MIN-5:3`, `MIN-DESIGN`):**
    Alternating ANY upper-level `ValidPattern b1 pi1 e1` (including odd bases `b1`) with `digit_ov16c`
    on lower levels produces a strictly `5:3` (`FixedParityZero`) permutation of `{1, …, 2 · (16 b1)^k}`
    pointwise identical to `minDigitSeq (b1 * 16) k`. -/
theorem alt2_with_base16_fixedParityZero (b1 k : Nat) (hk : 1 ≤ k) (pi1 e1 : Nat → Nat)
    (h1 : ValidPattern b1 pi1 e1) :
    IsPerm (2 * (b1 * 16) ^ k)
      (alt2MinDigitSeq b1 pi1 e1 16 base16_overlap_pi base16_overlap_e k) ∧
    FixedParityZero (2 * (b1 * 16) ^ k)
      (alt2MinDigitSeq b1 pi1 e1 16 base16_overlap_pi base16_overlap_e k) ∧
    (∀ i, i < 2 * (b1 * 16) ^ k →
      alt2MinDigitSeq b1 pi1 e1 16 base16_overlap_pi base16_overlap_e k i =
        minDigitSeq (b1 * 16) k (tensorPi 16 pi1 base16_overlap_pi)
          (tensorE b1 16 pi1 e1 base16_overlap_e) i) := by
  have hd2_16 : pairDefect 2 (2 * 16) (minDigitSeq 16 1 base16_overlap_pi base16_overlap_e) = 0 :=
    by decide
  obtain ⟨hpt, hperm, _⟩ :=
    alt2MinDigitSeq_eq_tensor_minDigitSeq b1 16 k pi1 e1 base16_overlap_pi base16_overlap_e
      h1 base16_overlap_valid
  have h53 :=
    ((tensor_preserves_fixedParityZero b1 16 k hk ⟨8, rfl⟩ pi1 e1 base16_overlap_pi base16_overlap_e
      h1 base16_overlap_valid).2 hd2_16).2
  exact ⟨hperm, h53, hpt⟩

end Base16Champion

/-! ## Axiom Verification -/

#print axioms validPattern_tensor
#print axioms tensorPi_assoc
#print axioms tensorE_assoc
#print axioms alt2MinDigitSeq_same_eq_minDigitSeq
#print axioms alt2MinDigitSeq_eq_tensor_minDigitSeq
#print axioms periodicMinDigitSeq_eq_foldTensor_minDigitSeq
#print axioms tensor_defect_right_scale
#print axioms tensor_preserves_fixedParityZero
#print axioms digit_single_level_FF_GF_triSqrt
#print axioms digit_single_level_GG_GF_triSqrt
#print axioms digit_single_level_max_triSqrt
#print axioms digit_multilevel_GG_GF_triSqrt
#print axioms balanced_block_intra_lane_floor
#print axioms one_block_balanced_lane_floor
#print axioms general_unequal_multiblock_balanced_lane_floor
#print axioms meth91_multiblock_balanced_lane_floor
#print axioms two_lane_balanced_block_floor
#print axioms two_lane_balanced_exact_quarter_floor
#print axioms max_width_two_multiblock_balanced_lane_floor
#print axioms alt2_with_base12_fixedParityZero
#print axioms base16_overlap_valid
#print axioms base16_overlap_automaton_bound
#print axioms five_three_base16_automaton_bound
#print axioms base16_design_bound
#print axioms base16_every_n_bound
#print axioms base16_fiveThree_every_n_bound
#print axioms alt2_with_base16_fixedParityZero

end E34DigitMonoidAndMinLanes

/-
  StableLeech.lean — Universal Stable Leech Inequality, Machine-Checked Leech (1956)
  Erdős #170 Sparse-Ruler Bound, and Gap-Blind Erdős #34 Ceiling (0.445691625 n²).

  Pure Core Lean 4 (Init-only, imports OEUpper and FourierKantorovich;
  ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`,
  ZERO custom axioms!).

  Main exported theorems (all pure `Nat` outside the Bochner/Dirichlet lemmas):
    1. `E34SL.bochner_diffMult_identity`:
       For any nodup `A ⊂ {0, ..., N}` and unit-circle `z ∈ Q[i]` (`|z|² = 1`),
         `0 ≤ |A| + 2 ∑_{d=1}^N r_A(d) · Re(z^d)`.
    2. `E34SL.stable_leech_dirichlet`:
       For any nodup `A ⊂ {0, ..., N}` and unit-circle `z ∈ Q[i]`,
         `2 N ≤ |A|² + 4 · holeCount A N + 2 · Re(∑_{d=1}^N z^d)`.
    3. `E34SL.dirichlet_kernel_leech_bound`:
       For every `N : Nat`, there exists a unit-circle `z ∈ Q[i]` with
         `2 · Re(∑_{d=1}^N z^d) ≤ -(434467 / 1000000) · N + 20000`,
       certified by a 13-step Pythagorean stereographic squaring chain (`R = 2^13 = 8192`)
       targeting the first positive root `x₀ ≈ 4.4934094579` of `tan x = x`.
    4. `E34SL.stable_leech_bound` (METH-103 ✓, correcting the upward-rounded `2.43447`
       since `2 + 2 / √(1 + x₀²) = 2.4344672564... < 2.43447`):
         `2434467 · N ≤ 1000000 · (|A|² + 4 · holeCount A N) + 20000000000`.
    5. `E34SL.leech_1956_erdos170_bound` (Erdős #170 complete sparse rulers, `h = 0`):
         `IsCompleteRuler A N → 2434467 · N ≤ 1000000 · |A|² + 20000000000`.
    6. `E34SL.partial_diff_ceiling` (any partial difference basis `A ⊂ {0, ..., N}`):
         `4000000 · posDiffCount A N ≤ 1000000 · |A|² + 1565533 · N + 20000000000`.
    7. `E34SL.gap_blind_erdos34_ceiling` & `E34SL.gap_blind_erdos34_perm_ceiling` (Scope `ALL`):
       For any `n + 1` distinct points in `[0, n(n+1)/2]` (no gap condition), and in
       particular directly on `E34OE.distinctSumCount n π` for any permutation `π` of `{1..n}`,
         `8000000 · S ≤ 3565533 · n² + 5565533 · n + 40002000000`
       (`≤ 0.445691625 n² + O(n) < 0.445692 n² < Konieczny 0.44635 n²`).
-/
import OEUpper
import FourierKantorovich

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace E34SL

open E34FK

/-! ## Section 1: Difference Multiplicities, Positive Differences, and Holes -/

/-- Number of ordered pairs `(a, b) ∈ A × A` with `b < a` and `a - b = d`. -/
def diffMult (A : List Nat) (d : Nat) : Nat :=
  (A.flatMap fun a => A.filter fun b => b < a && a - b == d).length

/-- Number of distinct positive differences `d ∈ {1, ..., N}` achieved by `A`. -/
def posDiffCount (A : List Nat) (N : Nat) : Nat :=
  (List.range N).countP fun i => decide (0 < diffMult A (i + 1))

/-- Number of holes `d ∈ {1, ..., N}` missed by `A - A`. -/
def holeCount (A : List Nat) (N : Nat) : Nat :=
  (List.range N).countP fun i => decide (diffMult A (i + 1) = 0)

/-- `A ⊂ {0, ..., N}` is a complete sparse ruler (difference basis) for `{1, ..., N}` (Erdős #170). -/
def IsCompleteRuler (A : List Nat) (N : Nat) : Prop :=
  A.Nodup ∧ (∀ a ∈ A, a ≤ N) ∧
  (∀ d, 1 ≤ d → d ≤ N → ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = d)

theorem posDiffCount_add_holeCount (A : List Nat) (N : Nat) :
    posDiffCount A N + holeCount A N = N := by
  unfold posDiffCount holeCount
  have hsplit := List.length_eq_countP_add_countP
    (fun i => decide (0 < diffMult A (i + 1))) (l := List.range N)
  have hcomp :
      (List.range N).countP (fun i => decide (¬decide (0 < diffMult A (i + 1)) = true)) =
      (List.range N).countP (fun i => decide (diffMult A (i + 1) = 0)) := by
    congr 1
    funext i
    cases h : diffMult A (i + 1) <;> simp
  rw [hcomp, List.length_range] at hsplit
  omega

theorem diffMult_pos_of_witness {A : List Nat} {a b d : Nat}
    (ha : a ∈ A) (hb : b ∈ A) (hlt : b < a) (heq : a - b = d) :
    0 < diffMult A d := by
  unfold diffMult
  have hmem : b ∈ A.flatMap (fun x => A.filter fun y => y < x && x - y == d) := by
    rw [List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    rw [List.mem_filter]
    refine ⟨hb, ?_⟩
    simp [hlt, heq]
  exact List.length_pos_of_mem hmem

theorem holeCount_eq_zero_of_complete {A : List Nat} {N : Nat} (hr : IsCompleteRuler A N) :
    holeCount A N = 0 := by
  unfold holeCount
  rw [List.countP_eq_zero]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨a, ha, b, hb, hlt, heq⟩ := hr.2.2 (i + 1) (by omega) (by omega)
  have hpos := diffMult_pos_of_witness ha hb hlt heq
  simp [Nat.ne_of_gt hpos]

theorem sum_eq_zero_of_forall {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- Pairs involving the head `a` vs the tail `as` in `diffMult (a :: as) d`. -/
theorem diffMult_cons (a : Nat) (as : List Nat) (d : Nat) :
    diffMult (a :: as) d =
      (as.filter fun b => b < a && a - b == d).length +
      (as.filter fun b => a < b && b - a == d).length +
      diffMult as d := by
  unfold diffMult
  simp only [List.flatMap_cons, List.length_append]
  have hhead : ((a :: as).filter fun b => b < a && a - b == d).length =
      (as.filter fun b => b < a && a - b == d).length := by
    simp [List.filter_cons]
  rw [hhead]
  have hgen : ∀ (L B : List Nat),
      (L.flatMap fun x => (a :: B).filter fun y => y < x && x - y == d).length =
      (L.filter fun x => a < x && x - a == d).length +
      (L.flatMap fun x => B.filter fun y => y < x && x - y == d).length := by
    intro L B
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
      rw [List.filter_cons, List.filter_cons]
      by_cases hcond : (a < x && x - a == d) = true
      · simp only [hcond, ↓reduceIte, List.length_cons]; omega
      · have hf : (a < x && x - a == d) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega
  have htail := hgen as as
  omega

/-- Helper: counting occurrences of a single element `k ∈ {1, ..., N}` across `List.range N`. -/
theorem sum_indicator_range (N k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    ((List.range N).map (fun i => if i + 1 = k then 1 else 0)).sum = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases h : N + 1 = k
    · subst h
      have hzero : ((List.range N).map (fun i => if i + 1 = N + 1 then 1 else 0)).sum = 0 := by
        apply sum_eq_zero_of_forall
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [List.mem_range] at hi
        split
        · omega
        · rfl
      rw [hzero]; simp
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

/-- Counting pairs between a single point `a ≤ N` and a list `as` (`a ∉ as`, all `≤ N`). -/
theorem sum_pair_filters (N a : Nat) (as : List Nat) (ha : a ≤ N)
    (hnot : a ∉ as) (hb : ∀ b ∈ as, b ≤ N) :
    ((List.range N).map fun i =>
      (as.filter fun b => b < a && a - b == i + 1).length +
      (as.filter fun b => a < b && b - a == i + 1).length).sum = as.length := by
  induction as with
  | nil =>
    have h0 : ∀ x ∈ (List.range N).map (fun _ => 0), x = 0 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    simpa using sum_eq_zero_of_forall h0
  | cons b bs ih =>
    have hba_ne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : a ∉ bs := fun h => hnot (List.mem_cons_of_mem b h)
    have hb_le : b ≤ N := hb b List.mem_cons_self
    have hbs_le : ∀ x ∈ bs, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem b hx)
    have hstep : ∀ i : Nat,
        ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
        ((b :: bs).filter fun y => a < y && y - a == i + 1).length =
        (if i + 1 = (if b < a then a - b else b - a) then 1 else 0) +
        ((bs.filter fun y => y < a && a - y == i + 1).length +
         (bs.filter fun y => a < y && y - a == i + 1).length) := by
      intro i
      simp only [List.filter_cons]
      by_cases hlt : b < a
      · have hgt : ¬(a < b) := by omega
        have h1 : (a < b && b - a == i + 1) = false := by simp [hgt]
        simp only [hlt, h1, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
        by_cases heq : a - b = i + 1
        · simp [heq]; omega
        · have hne : (a - b == i + 1) = false := by simp [heq]
          have hne' : i + 1 ≠ a - b := fun h => heq h.symm
          simp [hne, hne']
      · have hgt : a < b := by omega
        have h1 : (b < a && a - b == i + 1) = false := by simp [hlt]
        simp only [hlt, h1, hgt, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
        by_cases heq : b - a = i + 1
        · simp [heq]; omega
        · have hne : (b - a == i + 1) = false := by simp [heq]
          have hne' : i + 1 ≠ b - a := fun h => heq h.symm
          simp [hne, hne']
    have hmap :
        ((List.range N).map fun i =>
          ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
          ((b :: bs).filter fun y => a < y && y - a == i + 1).length) =
        ((List.range N).map fun i =>
          (if i + 1 = (if b < a then a - b else b - a) then 1 else 0) +
          ((bs.filter fun y => y < a && a - y == i + 1).length +
           (bs.filter fun y => a < y && y - a == i + 1).length)) := by
      congr 1; funext i; exact hstep i
    rw [hmap]
    have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
        (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ihl => simp [ihl]; omega
    rw [hsum_add, ih hnot' hbs_le]
    have hdist1 : 1 ≤ (if b < a then a - b else b - a) := by split <;> omega
    have hdist2 : (if b < a then a - b else b - a) ≤ N := by split <;> omega
    rw [sum_indicator_range N _ hdist1 hdist2]
    simp only [List.length_cons]; omega

/-- Exact total-pair identity: `|A| + 2 ∑_{d=1}^N r_A(d) = |A|²` for nodup `A ⊂ {0, ..., N}`. -/
theorem sum_diffMult_eq (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N) :
    A.length + 2 * ((List.range N).map (fun i => diffMult A (i + 1))).sum =
      A.length * A.length := by
  induction A with
  | nil =>
    have h0 : ((List.range N).map (fun i => diffMult [] (i + 1))).sum = 0 := by
      apply sum_eq_zero_of_forall
      intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    simp [h0]
  | cons a as ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ≤ N := hb a List.mem_cons_self
    have hbs : ∀ x ∈ as, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem a hx)
    have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
        (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ihl => simp [ihl]; omega
    have hsplit : ((List.range N).map (fun i => diffMult (a :: as) (i + 1))).sum =
        as.length + ((List.range N).map (fun i => diffMult as (i + 1))).sum := by
      have hmap : ((List.range N).map (fun i => diffMult (a :: as) (i + 1))) =
          ((List.range N).map fun i =>
            ((as.filter fun b => b < a && a - b == i + 1).length +
             (as.filter fun b => a < b && b - a == i + 1).length) +
            diffMult as (i + 1)) := by
        congr 1; funext i; exact diffMult_cons a as (i + 1)
      rw [hmap, hsum_add, sum_pair_filters N a as ha hnot hbs]
    have hih := ih hnd' hbs
    rw [hsplit]
    simp only [List.length_cons]
    have hsq : (as.length + 1) * (as.length + 1) = as.length * as.length + 2 * as.length + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

/-! ## Section 2: Bochner Positivity Identity over `QC` -/

/-- Exponential sum `∑_{a ∈ A} z^a` in `QC`. -/
def expSum (z : QC) : List Nat → QC
  | [] => QC.zero
  | a :: as => QC.pow z a + expSum z as

/-- Real inner product `Re(u · conj v) = u.re * v.re + u.im * v.im`. -/
def innerRe (u v : QC) : Q := u.re * v.re + u.im * v.im

theorem normSq_add_qc (u v : QC) :
    QC.normSq (u + v) ≈ QC.normSq u + QC.normSq v + Q.ofInt 2 * innerRe u v := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def,
    QC.neg_def, QC.normSq, innerRe, QC.add, Q.eq, Q.add, Q.mul, Q.ofInt]
  grind

theorem innerRe_add_right (u v w : QC) :
    innerRe u (v + w) ≈ innerRe u v + innerRe u w := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def,
    QC.neg_def, innerRe, QC.add, Q.eq, Q.add, Q.mul]
  grind

theorem innerRe_zero_right (u : QC) : innerRe u QC.zero ≈ Q.zero := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.mul_def,
    QC.neg_def, innerRe, QC.zero, Q.eq, Q.add, Q.mul, Q.zero, Q.ofInt]
  grind

theorem innerRe_pow_dist (z : QC) (hu : QC.normSq z ≈ Q.one) (a b : Nat) :
    innerRe (QC.pow z a) (QC.pow z b) ≈ (QC.pow z (if b < a then a - b else b - a)).re := by
  by_cases hlt : b < a
  · simp only [hlt, ↓reduceIte]
    exact (QC.re_pow_sub z hu (Nat.le_of_lt hlt)).symm
  · simp only [hlt, ↓reduceIte]
    have hcomm : innerRe (QC.pow z a) (QC.pow z b) ≈ innerRe (QC.pow z b) (QC.pow z a) := by
      simp only [Q.add_def, Q.mul_def, innerRe, Q.eq, Q.add, Q.mul]; grind
    exact Q.eq_trans hcomm (QC.re_pow_sub z hu (by omega)).symm

theorem sumRange_indicator_Q (N k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ N) (f : Nat → Q) :
    Q.sumRange (fun i => Q.ofNat (if i + 1 = k then 1 else 0) * f i) N ≈ f (k - 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [Q.sumRange]
    by_cases h : N + 1 = k
    · subst h
      have hzero : Q.sumRange (fun i => Q.ofNat (if i + 1 = N + 1 then 1 else 0) * f i) N ≈ Q.zero := by
        have hz := Q.sumRange_eq
          (fun i => Q.ofNat (if i + 1 = N + 1 then 1 else 0) * f i) (fun _ => Q.zero) N (by
            intro i hi
            have hne : i + 1 ≠ N + 1 := by omega
            simp only [hne, ↓reduceIte]
            exact Q.zero_mul (f i))
        exact Q.eq_trans hz (Q.eq_trans (Q.sumRange_const Q.zero N) (Q.mul_zero _))
      have hlast : Q.ofNat (if N + 1 = N + 1 then 1 else 0) * f N ≈ f N := by
        simp only [↓reduceIte]; exact Q.one_mul (f N)
      have hsub : N + 1 - 1 = N := by omega
      rw [hsub]
      exact Q.eq_trans (Q.add_eq_add hzero hlast) (Q.zero_add (f N))
    · have hih := ih (by omega)
      have hlast : Q.ofNat (if N + 1 = k then 1 else 0) * f N ≈ Q.zero := by
        simp only [h, ↓reduceIte]; exact Q.zero_mul (f N)
      exact Q.eq_trans (Q.add_eq_add hih hlast) (Q.add_zero _)

theorem innerRe_expSum_eq (z : QC) (hu : QC.normSq z ≈ Q.one) (N a : Nat) (as : List Nat)
    (ha : a ≤ N) (hnot : a ∉ as) (hb : ∀ b ∈ as, b ≤ N) :
    innerRe (QC.pow z a) (expSum z as) ≈
      Q.sumRange (fun i =>
        Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                 (as.filter fun b => a < b && b - a == i + 1).length) *
        (QC.pow z (i + 1)).re) N := by
  induction as with
  | nil =>
    have hr : Q.sumRange (fun i => Q.ofNat 0 * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      have h1 := Q.sumRange_eq (fun i => Q.ofNat 0 * (QC.pow z (i + 1)).re) (fun _ => Q.zero) N
        (fun i _ => Q.zero_mul _)
      exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_const Q.zero N) (Q.mul_zero _))
    exact Q.eq_trans (innerRe_zero_right _) hr.symm
  | cons b bs ih =>
    have hba_ne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : a ∉ bs := fun h => hnot (List.mem_cons_of_mem b h)
    have hb_le : b ≤ N := hb b List.mem_cons_self
    have hbs_le : ∀ x ∈ bs, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem b hx)
    simp only [expSum]
    have hsplit := innerRe_add_right (QC.pow z a) (QC.pow z b) (expSum z bs)
    let d := if b < a then a - b else b - a
    have hd1 : 1 ≤ d := by dsimp [d]; split <;> omega
    have hd2 : d ≤ N := by dsimp [d]; split <;> omega
    have hterm1 : innerRe (QC.pow z a) (QC.pow z b) ≈
        Q.sumRange (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re) N := by
      have h1 := innerRe_pow_dist z hu a b
      have h2 := sumRange_indicator_Q N d hd1 hd2 (fun i => (QC.pow z (i + 1)).re)
      have hd_eq : d - 1 + 1 = d := by omega
      rw [hd_eq] at h2
      exact Q.eq_trans h1 h2.symm
    have hih := ih hnot' hbs_le
    have hcomb := Q.eq_trans hsplit (Q.add_eq_add hterm1 hih)
    have hsum := (Q.sumRange_add
      (fun i => Q.ofNat (if i + 1 = d then 1 else 0) * (QC.pow z (i + 1)).re)
      (fun i => Q.ofNat ((bs.filter fun y => y < a && a - y == i + 1).length +
                         (bs.filter fun y => a < y && y - a == i + 1).length) *
                (QC.pow z (i + 1)).re) N).symm
    refine Q.eq_trans hcomb (Q.eq_trans hsum (Q.sumRange_eq _ _ N fun i _ => ?_))
    have hcnt :
        ((b :: bs).filter fun y => y < a && a - y == i + 1).length +
        ((b :: bs).filter fun y => a < y && y - a == i + 1).length =
        (if i + 1 = d then 1 else 0) +
        ((bs.filter fun y => y < a && a - y == i + 1).length +
         (bs.filter fun y => a < y && y - a == i + 1).length) := by
      simp only [List.filter_cons, d]
      by_cases hlt : b < a
      · have hgt : ¬(a < b) := by omega
        have h1 : (a < b && b - a == i + 1) = false := by simp [hgt]
        simp only [hlt, h1, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
        by_cases heq : a - b = i + 1
        · simp [heq]; omega
        · have hne : (a - b == i + 1) = false := by simp [heq]
          have hne' : i + 1 ≠ a - b := fun h => heq h.symm
          simp [hne, hne']
      · have hgt : a < b := by omega
        have h1 : (b < a && a - b == i + 1) = false := by simp [hlt]
        simp only [hlt, h1, hgt, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and]
        by_cases heq : b - a = i + 1
        · simp [heq]; omega
        · have hne : (b - a == i + 1) = false := by simp [heq]
          have hne' : i + 1 ≠ b - a := fun h => heq h.symm
          simp [hne, hne']
    rw [hcnt]
    have hnat_add : ∀ x y : Nat, Q.ofNat (x + y) ≈ Q.ofNat x + Q.ofNat y := fun x y => by
      simp only [Q.add_def, Q.ofNat, Q.eq, Q.add]; grind
    exact Q.eq_trans (Q.right_distrib _ _ _).symm
      (Q.mul_eq_mul (hnat_add _ _).symm (Q.eq_refl _))

/-- Exact Bochner identity: `|∑_{a ∈ A} z^a|² = |A| + 2 ∑_{d=1}^N r_A(d) · Re(z^d)`. -/
theorem bochner_diffMult_eq (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N)
    (z : QC) (hu : QC.normSq z ≈ Q.one) :
    QC.normSq (expSum z A) ≈
      Q.ofNat A.length +
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N := by
  induction A with
  | nil =>
    have hL : QC.normSq (expSum z []) ≈ Q.zero := by
      simp only [expSum, QC.normSq, QC.zero, Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul, Q.zero, Q.ofInt]
      grind
    have hR0 : Q.sumRange (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      have h1 := Q.sumRange_eq (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re)
        (fun _ => Q.zero) N (fun i _ => Q.zero_mul _)
      exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_const Q.zero N) (Q.mul_zero _))
    have hR : Q.ofNat 0 + Q.ofInt 2 * Q.sumRange
        (fun i => Q.ofNat (diffMult [] (i + 1)) * (QC.pow z (i + 1)).re) N ≈ Q.zero := by
      exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hR0) (Q.mul_zero _)))
        (Q.add_zero _)
    exact Q.eq_trans hL hR.symm
  | cons a as ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ≤ N := hb a List.mem_cons_self
    have hbs : ∀ x ∈ as, x ≤ N := fun x hx => hb x (List.mem_cons_of_mem a hx)
    simp only [expSum]
    have h1 := normSq_add_qc (QC.pow z a) (expSum z as)
    have h2 := QC.normSq_pow z hu a
    have h3 := ih hnd' hbs
    have h4 := innerRe_expSum_eq z hu N a as ha hnot hbs
    have hsum_cons :
        Q.sumRange (fun i => Q.ofNat (diffMult (a :: as) (i + 1)) * (QC.pow z (i + 1)).re) N ≈
        Q.sumRange (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re) N +
        Q.sumRange (fun i => Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N := by
      have heq := Q.sumRange_eq
        (fun i => Q.ofNat (diffMult (a :: as) (i + 1)) * (QC.pow z (i + 1)).re)
        (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re +
          Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N (by
            intro i _
            rw [diffMult_cons]
            have hnat_add : ∀ x y : Nat, Q.ofNat (x + y) ≈ Q.ofNat x + Q.ofNat y := fun x y => by
              simp only [Q.add_def, Q.ofNat, Q.eq, Q.add]; grind
            exact Q.eq_trans (Q.mul_eq_mul (hnat_add _ _) (Q.eq_refl _)) (Q.right_distrib _ _ _))
      exact Q.eq_trans heq (Q.sumRange_add _ _ N)
    have hstep1 := Q.eq_trans h1
      (Q.add_eq_add (Q.add_eq_add h2 h3) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) h4))
    have hlen : Q.ofNat (a :: as).length ≈ Q.one + Q.ofNat as.length := by
      simp only [List.length_cons, Q.add_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add]; grind
    have hrearr :
        (Q.one + (Q.ofNat as.length + Q.ofInt 2 * Q.sumRange
          (fun i => Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N)) +
        Q.ofInt 2 * Q.sumRange (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re) N ≈
        (Q.one + Q.ofNat as.length) +
        Q.ofInt 2 * (Q.sumRange (fun i =>
          Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                   (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re) N +
          Q.sumRange (fun i => Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N) := by
      -- Pure abelian-group + distributivity rearrangement
      let X := Q.ofNat as.length
      let S1 := Q.sumRange (fun i =>
        Q.ofNat ((as.filter fun b => b < a && a - b == i + 1).length +
                 (as.filter fun b => a < b && b - a == i + 1).length) * (QC.pow z (i + 1)).re) N
      let S2 := Q.sumRange (fun i => Q.ofNat (diffMult as (i + 1)) * (QC.pow z (i + 1)).re) N
      show (Q.one + (X + Q.ofInt 2 * S2)) + Q.ofInt 2 * S1 ≈
           (Q.one + X) + Q.ofInt 2 * (S1 + S2)
      have ha1 : (Q.one + (X + Q.ofInt 2 * S2)) + Q.ofInt 2 * S1 ≈
          (Q.one + X) + (Q.ofInt 2 * S2 + Q.ofInt 2 * S1) := by
        exact Q.eq_trans
          (Q.add_eq_add (Q.add_assoc Q.one X (Q.ofInt 2 * S2)).symm (Q.eq_refl _))
          (Q.add_assoc (Q.one + X) (Q.ofInt 2 * S2) (Q.ofInt 2 * S1))
      have ha2 : Q.ofInt 2 * S2 + Q.ofInt 2 * S1 ≈ Q.ofInt 2 * (S1 + S2) :=
        Q.eq_trans (Q.add_comm _ _) (Q.left_distrib (Q.ofInt 2) S1 S2).symm
      exact Q.eq_trans ha1 (Q.add_eq_add (Q.eq_refl _) ha2)
    have hstep2 := Q.eq_trans hstep1 hrearr
    have hstep3 := Q.add_eq_add hlen.symm (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hsum_cons.symm)
    exact Q.eq_trans hstep2 hstep3

/-- **Theorem 1 (`bochner_diffMult_identity`):**
    Bochner positivity for arbitrary finite `A ⊂ {0, ..., N}` on the unit circle `|z|² = 1`. -/
theorem bochner_diffMult_identity (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N)
    (z : QC) (hu : QC.normSq z ≈ Q.one) :
    Q.zero ≤q Q.ofNat A.length +
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N := by
  have hnn : Q.zero ≤q QC.normSq (expSum z A) :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
  exact Q.le_of_le_of_eq hnn (bochner_diffMult_eq A N hnd hb z hu)

/-! ## Section 3: Pointwise Stable Leech Inequality (`stable_leech_dirichlet`) -/

/-- Pointwise Stable Leech inequality: for every `r : Nat` and `-1 ≤ c ≤ 1`,
    `r · c ≤ c + r - 1 + (if r = 0 then 2 else 0)`. -/
theorem pointwise_stable_leech (r : Nat) (c : Q) (hc : Q.abs c ≤q Q.one) :
    Q.ofNat r * c ≤q c + Q.ofNat r - Q.one + (if r = 0 then Q.ofInt 2 else Q.zero) := by
  have ⟨hlo, hhi⟩ := Q.abs_le_iff.mp hc
  cases r with
  | zero =>
    simp only [↓reduceIte]
    have hL : Q.ofNat 0 * c ≈ Q.zero := Q.zero_mul c
    have hR : c + Q.ofNat 0 - Q.one + Q.ofInt 2 ≈ c + Q.one := by
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]
      grind
    have hc1 : Q.zero ≤q c + Q.one := by
      have h1 := Q.add_le_add hlo (Q.le_refl Q.one)
      have h2 : (-Q.one) + Q.one ≈ Q.zero := Q.eq_trans (Q.add_comm _ _) (Q.add_neg_self Q.one)
      exact Q.le_of_eq_of_le h2.symm h1
    exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hc1 hR.symm)
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have h1mc : Q.zero ≤q Q.one - c := by
      have h1 := Q.sub_le_sub (Q.le_refl Q.one) hhi
      exact Q.le_of_eq_of_le (Q.sub_self Q.one).symm h1
    have hk_nn : Q.zero ≤q Q.ofNat k := by
      simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    have hprod : Q.zero ≤q Q.ofNat k * (Q.one - c) :=
      Q.le_of_eq_of_le (Q.mul_zero (Q.ofNat k)).symm (Q.mul_le_mul_of_nonneg_left hk_nn h1mc)
    have hdiff :
        (c + Q.ofNat (k + 1) - Q.one + Q.zero) - Q.ofNat (k + 1) * c ≈
        Q.ofNat k * (Q.one - c) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.one, Q.zero, Q.ofInt,
        Q.eq, Q.add, Q.sub, Q.neg, Q.mul]
      grind
    have hsub_nn := Q.le_of_le_of_eq hprod hdiff.symm
    have h1 := Q.add_le_add hsub_nn (Q.le_refl (Q.ofNat (k + 1) * c))
    have hL : Q.zero + Q.ofNat (k + 1) * c ≈ Q.ofNat (k + 1) * c := Q.zero_add _
    have hR : ((c + Q.ofNat (k + 1) - Q.one + Q.zero) - Q.ofNat (k + 1) * c) +
        Q.ofNat (k + 1) * c ≈ c + Q.ofNat (k + 1) - Q.one + Q.zero := by
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
    exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h1 hR)

theorem sumPow_re_eq_sumRange (z : QC) (N : Nat) :
    (QC.sumPow z N).re ≈ Q.sumRange (fun i => (QC.pow z (i + 1)).re) N := by
  induction N with
  | zero => exact Q.eq_refl Q.zero
  | succ N ih =>
    simp only [QC.sumPow, Q.sumRange]
    exact Q.add_eq_add ih (Q.eq_refl _)

theorem sumRange_ofNat_eq (f : Nat → Nat) (N : Nat) :
    Q.sumRange (fun i => Q.ofNat (f i)) N ≈ Q.ofNat (((List.range N).map f).sum) := by
  induction N with
  | zero => exact Q.eq_refl Q.zero
  | succ N ih =>
    simp only [Q.sumRange]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hnat_add : ∀ x y : Nat, Q.ofNat x + Q.ofNat y ≈ Q.ofNat (x + y) := fun x y => by
      simp only [Q.add_def, Q.ofNat, Q.eq, Q.add]; grind
    exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) (hnat_add _ _)

theorem sumRange_hole_eq (A : List Nat) (N : Nat) :
    Q.sumRange (fun i => if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero) N ≈
      Q.ofNat (2 * holeCount A N) := by
  unfold holeCount
  induction N with
  | zero => exact Q.eq_refl Q.zero
  | succ N ih =>
    simp only [Q.sumRange]
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases h : diffMult A (N + 1) = 0
    · simp only [h, decide_true, ↓reduceIte]
      have h1 : Q.ofNat (2 * ((List.range N).countP (fun i => decide (diffMult A (i + 1) = 0)))) +
          Q.ofInt 2 ≈
          Q.ofNat (2 * ((List.range N).countP (fun i => decide (diffMult A (i + 1) = 0)) + 1)) := by
        simp only [Q.add_def, Q.ofNat, Q.ofInt, Q.eq, Q.add]; grind
      exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) h1
    · simp only [h, decide_false, ↓reduceIte, Nat.add_zero]
      exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) (Q.add_zero _)

/-- **Theorem 2 (`stable_leech_dirichlet`):**
    Universal Stable Leech Dirichlet-kernel inequality for EVERY finite `A ⊂ {0, ..., N}`
    and EVERY unit-circle rational point `z ∈ Q[i]`:
      `2 N ≤ |A|² + 4 · holeCount A N + 2 · Re(∑_{d=1}^N z^d)`. -/
theorem stable_leech_dirichlet (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N)
    (z : QC) (hu : QC.normSq z ≈ Q.one) :
    Q.ofNat (2 * N) ≤q Q.ofNat (A.length * A.length + 4 * holeCount A N) +
      Q.ofInt 2 * (QC.sumPow z N).re := by
  have hboch := bochner_diffMult_identity A N hnd hb z hu
  have hsum_le :
      Q.sumRange (fun i => Q.ofNat (diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N ≤q
      Q.sumRange (fun i =>
        ((QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1))) +
        ((-Q.one) + (if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero))) N := by
    apply Q.sumRange_add_le
    intro i _
    have hc : Q.abs (QC.pow z (i + 1)).re ≤q Q.one :=
      QC.unit_abs_re_le_one _ (QC.normSq_pow z hu (i + 1))
    have hp := pointwise_stable_leech (diffMult A (i + 1)) (QC.pow z (i + 1)).re hc
    have hrearr :
        (QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1)) - Q.one +
          (if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero) ≈
        ((QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1))) +
          ((-Q.one) + (if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero)) := by
      simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
    exact Q.le_of_le_of_eq hp hrearr
  -- Evaluate the four pieces of the RHS sumRange:
  have hsplit_all :
      Q.sumRange (fun i =>
        ((QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1))) +
        ((-Q.one) + (if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero))) N ≈
      ((QC.sumPow z N).re + Q.ofNat (((List.range N).map (fun i => diffMult A (i + 1))).sum)) +
      ((-Q.ofNat N) + Q.ofNat (2 * holeCount A N)) := by
    have s0 := Q.sumRange_add
      (fun i => (QC.pow z (i + 1)).re + Q.ofNat (diffMult A (i + 1)))
      (fun i => (-Q.one) + (if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero)) N
    have s1 := Q.sumRange_add (fun i => (QC.pow z (i + 1)).re)
      (fun i => Q.ofNat (diffMult A (i + 1))) N
    have s2 := Q.sumRange_add (fun _ => -Q.one)
      (fun i => if diffMult A (i + 1) = 0 then Q.ofInt 2 else Q.zero) N
    have e1 := (sumPow_re_eq_sumRange z N).symm
    have e2 := sumRange_ofNat_eq (fun i => diffMult A (i + 1)) N
    have e3 : Q.sumRange (fun _ => -Q.one) N ≈ -Q.ofNat N := by
      have h := Q.sumRange_const (-Q.one) N
      have h2 : Q.ofNat N * (-Q.one) ≈ -Q.ofNat N := by
        simp only [Q.mul_def, Q.neg_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.mul, Q.neg]; grind
      exact Q.eq_trans h h2
    have e4 := sumRange_hole_eq A N
    exact Q.eq_trans s0 (Q.add_eq_add (Q.eq_trans s1 (Q.add_eq_add e1 e2))
                                      (Q.eq_trans s2 (Q.add_eq_add e3 e4)))
  have hsum_eval := Q.le_of_le_of_eq hsum_le hsplit_all
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by
    simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hbound := Q.le_trans hboch
    (Q.add_le_add (Q.le_refl (Q.ofNat A.length)) (Q.mul_le_mul_of_nonneg_left h2_nn hsum_eval))
  have hpair := sum_diffMult_eq A N hnd hb
  -- Simplify: |A| + 2 * (S_re + ∑r - N + 2*h) = |A|² + 4h + 2*S_re - 2N
  have halg :
      Q.ofNat A.length +
        Q.ofInt 2 * (((QC.sumPow z N).re +
          Q.ofNat (((List.range N).map (fun i => diffMult A (i + 1))).sum)) +
          ((-Q.ofNat N) + Q.ofNat (2 * holeCount A N))) ≈
      (Q.ofNat (A.length * A.length + 4 * holeCount A N) + Q.ofInt 2 * (QC.sumPow z N).re) -
        Q.ofNat (2 * N) := by
    have hgen : ∀ (m h_c Rsum n_c : Nat) (s : Q), m + 2 * Rsum = m * m →
        Q.ofNat m + Q.ofInt 2 * ((s + Q.ofNat Rsum) + ((-Q.ofNat n_c) + Q.ofNat (2 * h_c))) ≈
        (Q.ofNat (m * m + 4 * h_c) + Q.ofInt 2 * s) - Q.ofNat (2 * n_c) := by
      intro m h_c Rsum n_c s hp
      have hp' : (m : Int) + 2 * (Rsum : Int) = (m : Int) * (m : Int) := by
        have := congrArg Int.ofNat hp
        push_cast at this
        exact this
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.eq,
        Q.add, Q.sub, Q.neg, Q.mul]
      push_cast
      grind
    exact hgen A.length (holeCount A N) (((List.range N).map (fun i => diffMult A (i + 1))).sum)
      N (QC.sumPow z N).re hpair
  have hsub_nn := Q.le_of_le_of_eq hbound halg
  have hadd := Q.add_le_add hsub_nn (Q.le_refl (Q.ofNat (2 * N)))
  have hL : Q.zero + Q.ofNat (2 * N) ≈ Q.ofNat (2 * N) := Q.zero_add _
  have hR : ((Q.ofNat (A.length * A.length + 4 * holeCount A N) + Q.ofInt 2 * (QC.sumPow z N).re) -
      Q.ofNat (2 * N)) + Q.ofNat (2 * N) ≈
      Q.ofNat (A.length * A.length + 4 * holeCount A N) + Q.ofInt 2 * (QC.sumPow z N).re := by
    simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
  exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)

/-! ## Section 4: Sqrt-Free NormSq Triangle Inequality & 13-Step Pythagorean Squaring Chain -/

/-- Exact sqrt-free norm triangle inequality on `QC`:
    if `|A|² ≤ a²` and `|B|² ≤ b²` (`0 ≤ a, b`), then `|A + B|² ≤ (a + b)²`. -/
theorem normSq_add_le_sq {A B : QC} {a b : Q} (ha : Q.zero ≤q a) (hb : Q.zero ≤q b)
    (hA : QC.normSq A ≤q a * a) (hB : QC.normSq B ≤q b * b) :
    QC.normSq (A + B) ≤q (a + b) * (a + b) := by
  have hap : 0 ≤ a.p := (Q.nonneg_iff a).mp ha
  have hbp : 0 ≤ b.p := (Q.nonneg_iff b).mp hb
  by_cases ha0 : a.p = 0
  · -- a = 0 => A = 0
    have hA0 : QC.normSq A ≤q Q.zero := by
      have ha_zero : a * a ≈ Q.zero := by
        simp only [Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.mul, ha0]; grind
      exact Q.le_of_le_of_eq hA ha_zero
    have hAre : A.re.p = 0 := by
      have hr := Q.le_trans (QC.re_sq_le_normSq A) hA0
      simp only [Q.mul_def, Q.zero, Q.ofInt, Q.le, Q.mul] at hr
      have hsq : A.re.p * A.re.p ≤ 0 := by omega
      by_cases h0 : A.re.p = 0
      · exact h0
      · have hpos : 0 < A.re.p * A.re.p := by
          by_cases hgt : 0 < A.re.p
          · exact Int.mul_pos hgt hgt
          · have hlt : 0 < -A.re.p := by omega
            have heq : (-A.re.p) * (-A.re.p) = A.re.p * A.re.p := Int.neg_mul_neg _ _
            rw [← heq]; exact Int.mul_pos hlt hlt
        omega
    have hAim : A.im.p = 0 := by
      have hi := Q.le_trans (QC.im_sq_le_normSq A) hA0
      simp only [Q.mul_def, Q.zero, Q.ofInt, Q.le, Q.mul] at hi
      have hsq : A.im.p * A.im.p ≤ 0 := by omega
      by_cases h0 : A.im.p = 0
      · exact h0
      · have hpos : 0 < A.im.p * A.im.p := by
          by_cases hgt : 0 < A.im.p
          · exact Int.mul_pos hgt hgt
          · have hlt : 0 < -A.im.p := by omega
            have heq : (-A.im.p) * (-A.im.p) = A.im.p * A.im.p := Int.neg_mul_neg _ _
            rw [← heq]; exact Int.mul_pos hlt hlt
        omega
    have hAB : QC.normSq (A + B) ≈ QC.normSq B := by
      simp only [Q.add_def, Q.mul_def, QC.add_def, QC.normSq, QC.add, Q.eq, Q.add, Q.mul, hAre, hAim]
      grind
    have hab : (a + b) * (a + b) ≈ b * b := by
      simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul, ha0]; grind
    exact Q.le_of_eq_of_le hAB (Q.le_of_le_of_eq hB hab.symm)
  · by_cases hb0 : b.p = 0
    · have hB0 : QC.normSq B ≤q Q.zero := by
        have hb_zero : b * b ≈ Q.zero := by
          simp only [Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.mul, hb0]; grind
        exact Q.le_of_le_of_eq hB hb_zero
      have hBre : B.re.p = 0 := by
        have hr := Q.le_trans (QC.re_sq_le_normSq B) hB0
        simp only [Q.mul_def, Q.zero, Q.ofInt, Q.le, Q.mul] at hr
        by_cases h0 : B.re.p = 0
        · exact h0
        · have hpos : 0 < B.re.p * B.re.p := by
            by_cases hgt : 0 < B.re.p
            · exact Int.mul_pos hgt hgt
            · have hlt : 0 < -B.re.p := by omega
              have heq : (-B.re.p) * (-B.re.p) = B.re.p * B.re.p := Int.neg_mul_neg _ _
              rw [← heq]; exact Int.mul_pos hlt hlt
          omega
      have hBim : B.im.p = 0 := by
        have hi := Q.le_trans (QC.im_sq_le_normSq B) hB0
        simp only [Q.mul_def, Q.zero, Q.ofInt, Q.le, Q.mul] at hi
        by_cases h0 : B.im.p = 0
        · exact h0
        · have hpos : 0 < B.im.p * B.im.p := by
            by_cases hgt : 0 < B.im.p
            · exact Int.mul_pos hgt hgt
            · have hlt : 0 < -B.im.p := by omega
              have heq : (-B.im.p) * (-B.im.p) = B.im.p * B.im.p := Int.neg_mul_neg _ _
              rw [← heq]; exact Int.mul_pos hlt hlt
          omega
      have hAB : QC.normSq (A + B) ≈ QC.normSq A := by
        simp only [Q.add_def, Q.mul_def, QC.add_def, QC.normSq, QC.add, Q.eq, Q.add, Q.mul, hBre, hBim]
        grind
      have hab : (a + b) * (a + b) ≈ a * a := by
        simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul, hb0]; grind
      exact Q.le_of_eq_of_le hAB (Q.le_of_le_of_eq hA hab.symm)
    · -- Both a > 0 and b > 0: use (a+b)(b|A|² + a|B|²) - ab|A+B|² = |b A - a B|² ≥ 0!
      have hcs_id :
          (a + b) * (b * QC.normSq A + a * QC.normSq B) - a * b * QC.normSq (A + B) ≈
          (b * A.re - a * B.re) * (b * A.re - a * B.re) +
          (b * A.im - a * B.im) * (b * A.im - a * B.im) := by
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.normSq, QC.add,
          Q.eq, Q.add, Q.sub, Q.neg, Q.mul]
        grind
      have hnn : Q.zero ≤q
          (b * A.re - a * B.re) * (b * A.re - a * B.re) +
          (b * A.im - a * B.im) * (b * A.im - a * B.im) :=
        Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
      have hsub_nn := Q.le_of_le_of_eq hnn hcs_id.symm
      have hcs : a * b * QC.normSq (A + B) ≤q (a + b) * (b * QC.normSq A + a * QC.normSq B) := by
        have h1 := Q.add_le_add hsub_nn (Q.le_refl (a * b * QC.normSq (A + B)))
        have hL : Q.zero + a * b * QC.normSq (A + B) ≈ a * b * QC.normSq (A + B) := Q.zero_add _
        have hR : ((a + b) * (b * QC.normSq A + a * QC.normSq B) - a * b * QC.normSq (A + B)) +
            a * b * QC.normSq (A + B) ≈ (a + b) * (b * QC.normSq A + a * QC.normSq B) := by
          simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h1 hR)
      have hab_nn : Q.zero ≤q a + b := Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add ha hb)
      have hplug : (a + b) * (b * QC.normSq A + a * QC.normSq B) ≤q
          (a + b) * (b * (a * a) + a * (b * b)) :=
        Q.mul_le_mul_of_nonneg_left hab_nn
          (Q.add_le_add (Q.mul_le_mul_of_nonneg_left hb hA) (Q.mul_le_mul_of_nonneg_left ha hB))
      have hfac : (a + b) * (b * (a * a) + a * (b * b)) ≈ a * b * ((a + b) * (a + b)) := by
        simp only [Q.add_def, Q.mul_def, Q.eq, Q.add, Q.mul]; grind
      have hcomb := Q.le_of_le_of_eq (Q.le_trans hcs hplug) hfac
      -- Cancel a * b > 0
      have hab_pos : 0 < (a * b).p := by
        simp only [Q.mul_def, Q.mul]
        exact Int.mul_pos (by omega) (by omega)
      have hinv_nn : Q.zero ≤q Q.invPos (a * b) hab_pos := by
        have hq := Q.q_pos_int (a * b)
        simp only [Q.zero, Q.ofInt, Q.invPos, Q.le]; omega
      have hcancel := Q.mul_le_mul_of_nonneg_right hinv_nn hcomb
      have hL2 : (a * b * QC.normSq (A + B)) * Q.invPos (a * b) hab_pos ≈ QC.normSq (A + B) := by
        have h1 := Q.mul_comm (a * b) (QC.normSq (A + B))
        have h2 := Q.mul_assoc (QC.normSq (A + B)) (a * b) (Q.invPos (a * b) hab_pos)
        exact Q.eq_trans (Q.mul_eq_mul h1 (Q.eq_refl _))
          (Q.eq_trans h2 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_invPos _ hab_pos)) (Q.mul_one _)))
      have hR2 : (a * b * ((a + b) * (a + b))) * Q.invPos (a * b) hab_pos ≈ (a + b) * (a + b) := by
        have h1 := Q.mul_comm (a * b) ((a + b) * (a + b))
        have h2 := Q.mul_assoc ((a + b) * (a + b)) (a * b) (Q.invPos (a * b) hab_pos)
        exact Q.eq_trans (Q.mul_eq_mul h1 (Q.eq_refl _))
          (Q.eq_trans h2 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_invPos _ hab_pos)) (Q.mul_one _)))
      exact Q.le_of_eq_of_le hL2.symm (Q.le_of_le_of_eq hcancel hR2)

/-- Squaring step on the unit circle: `|z² - w²|² ≤ 4 |z - w|²`. -/
theorem normSq_sq_diff_le (z w : QC) (hz : QC.normSq z ≈ Q.one) (hw : QC.normSq w ≈ Q.one) :
    QC.normSq (z * z - w * w) ≤q Q.ofInt 4 * QC.normSq (z - w) := by
  have hfac : z * z - w * w ≈c (z + w) * (z - w) := by
    constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def,
      QC.sub_def, QC.mul_def, QC.neg_def, QC.add, QC.sub, QC.mul, QC.neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)
  have hpar : QC.normSq (z + w) + QC.normSq (z - w) ≈ Q.ofInt 2 * QC.normSq z + Q.ofInt 2 * QC.normSq w := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.add_def, QC.sub_def, QC.neg_def,
      QC.normSq, QC.add, QC.sub, QC.neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul, Q.ofInt]; grind
  have h4 : QC.normSq (z + w) ≤q Q.ofInt 4 := by
    have hnn : Q.zero ≤q QC.normSq (z - w) :=
      Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
    have h1 : QC.normSq (z + w) ≤q QC.normSq (z + w) + QC.normSq (z - w) :=
      Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)
    have h2 : Q.ofInt 2 * QC.normSq z + Q.ofInt 2 * QC.normSq w ≈ Q.ofInt 4 := by
      have := Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hz)
                           (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hw)
      have h22 : Q.ofInt 2 * Q.one + Q.ofInt 2 * Q.one ≈ Q.ofInt 4 := by
        simp only [Q.add_def, Q.mul_def, Q.one, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
      exact Q.eq_trans this h22
    exact Q.le_of_le_of_eq (Q.le_of_le_of_eq h1 hpar) h2
  have hnn_d : Q.zero ≤q QC.normSq (z - w) :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))
  exact Q.le_of_eq_of_le (Q.eq_trans (QC.normSq_eq hfac) (QC.normSq_mul (z + w) (z - w)))
    (Q.mul_le_mul_of_nonneg_right hnn_d h4)

/-- Inductive squaring-chain propagation:
    if `|z - w|² ≤ E²` and `|w² - w'|² ≤ δ²` on the unit circle, then `|z² - w'|² ≤ (2E + δ)²`. -/
theorem squaring_chain_step {z w w' : QC} {E delta : Q}
    (hz : QC.normSq z ≈ Q.one) (hw : QC.normSq w ≈ Q.one)
    (hE : Q.zero ≤q E) (hd : Q.zero ≤q delta)
    (hzw : QC.normSq (z - w) ≤q E * E)
    (hstep : QC.normSq (w * w - w') ≤q delta * delta) :
    QC.normSq (z * z - w') ≤q (Q.ofInt 2 * E + delta) * (Q.ofInt 2 * E + delta) := by
  have hsplit : z * z - w' ≈c (z * z - w * w) + (w * w - w') := by
    constructor <;> (simp only [Q.add_def, Q.sub_def, Q.neg_def, QC.add_def, QC.sub_def, QC.neg_def,
      QC.add, QC.sub, QC.neg, Q.eq, Q.add, Q.sub, Q.neg]; grind)
  have h4nn : Q.zero ≤q Q.ofInt 4 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hsq_le : QC.normSq (z * z - w * w) ≤q (Q.ofInt 2 * E) * (Q.ofInt 2 * E) := by
    have h1 := Q.le_trans (normSq_sq_diff_le z w hz hw) (Q.mul_le_mul_of_nonneg_left h4nn hzw)
    have h2 : Q.ofInt 4 * (E * E) ≈ (Q.ofInt 2 * E) * (Q.ofInt 2 * E) := by
      simp only [Q.mul_def, Q.ofInt, Q.eq, Q.mul]; grind
    exact Q.le_of_le_of_eq h1 h2
  have h2E_nn : Q.zero ≤q Q.ofInt 2 * E := by
    have h2nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.zero, Q.ofInt, Q.le]; omega
    exact Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h2nn hE)
  exact Q.le_of_eq_of_le (QC.normSq_eq hsplit) (normSq_add_le_sq h2E_nn hd hsq_le hstep)

/-- Compact exact integer verifier for one squaring step `|ψ(s0)² - ψ(s1)|² ≤ (dNum/dDen)²`. -/
theorem psi_sq_step_cert (s0 s1 : Q) (dNum : Int) (dDen : Nat) (hd : 0 < dDen)
    (hcheck :
      let a1 : Int := (s0.q : Int) * s0.q - s0.p * s0.p
      let b1 : Int := 2 * s0.p * s0.q
      let d0 : Int := (s0.q : Int) * s0.q + s0.p * s0.p
      let sr : Int := a1 * a1 - b1 * b1
      let si : Int := 2 * a1 * b1
      let ds : Int := d0 * d0
      let a2 : Int := (s1.q : Int) * s1.q - s1.p * s1.p
      let b2 : Int := 2 * s1.p * s1.q
      let d1 : Int := (s1.q : Int) * s1.q + s1.p * s1.p
      let dr : Int := sr * d1 - a2 * ds
      let di : Int := si * d1 - b2 * ds
      (dr * dr + di * di) * ((dDen : Int) * dDen) ≤ (dNum * dNum) * ((ds * d1) * (ds * d1))) :
    QC.normSq (QC.psi s0 * QC.psi s0 - QC.psi s1) ≤q ⟨dNum, dDen, hd⟩ * ⟨dNum, dDen, hd⟩ := by
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -x := by omega
      have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      rw [← heq]; exact Int.mul_nonneg hn hn
  have hq0 := Q.q_pos_int s0
  have hq1 := Q.q_pos_int s1
  have hd0 : 0 < (s0.q : Int) * s0.q + s0.p * s0.p := by
    have := Int.mul_pos hq0 hq0; have := hsq s0.p; omega
  have hd1 : 0 < (s1.q : Int) * s1.q + s1.p * s1.p := by
    have := Int.mul_pos hq1 hq1; have := hsq s1.p; omega
  have hnat0 : ((((s0.q : Int) * s0.q + s0.p * s0.p).toNat : Nat) : Int) =
      (s0.q : Int) * s0.q + s0.p * s0.p := Int.toNat_of_nonneg (by omega)
  have hnat1 : ((((s1.q : Int) * s1.q + s1.p * s1.p).toNat : Nat) : Int) =
      (s1.q : Int) * s1.q + s1.p * s1.p := Int.toNat_of_nonneg (by omega)
  let a1 : Int := (s0.q : Int) * s0.q - s0.p * s0.p
  let b1 : Int := 2 * s0.p * s0.q
  let d0 : Int := (s0.q : Int) * s0.q + s0.p * s0.p
  let sr : Int := a1 * a1 - b1 * b1
  let si : Int := 2 * a1 * b1
  let ds : Int := d0 * d0
  have hds_pos : 0 < ds := Int.mul_pos hd0 hd0
  have hds_nat : ((ds.toNat : Nat) : Int) = ds := Int.toNat_of_nonneg (by omega)
  let w : QC := ⟨⟨sr, ds.toNat, by omega⟩, ⟨si, ds.toNat, by omega⟩⟩
  have hw_eq : QC.psi s0 * QC.psi s0 ≈c w := by
    constructor <;> (
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.mul_def, QC.psi, QC.mul, w,
        Q.eq, Q.add, Q.sub, Q.neg, Q.mul, a1, b1, d0, sr, si, ds] at hnat0 hds_nat ⊢
      push_cast; rw [hnat0, hds_nat]; grind)
  have hdiff_eq : QC.normSq (QC.psi s0 * QC.psi s0 - QC.psi s1) ≈ QC.normSq (w - QC.psi s1) :=
    QC.normSq_eq ⟨Q.sub_eq_sub hw_eq.1 (Q.eq_refl _), Q.sub_eq_sub hw_eq.2 (Q.eq_refl _)⟩
  refine Q.le_of_eq_of_le hdiff_eq ?_
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.sub_def, QC.normSq, QC.sub, QC.add,
    QC.neg, QC.psi, w, Q.le, Q.add, Q.sub, Q.neg, Q.mul]
  push_cast
  rw [hds_nat, hnat1]
  have hdsd1_pos : 0 < ds * ((s1.q : Int) * s1.q + s1.p * s1.p) := Int.mul_pos hds_pos hd1
  have hmul := Int.mul_le_mul_of_nonneg_right hcheck
    (Int.mul_nonneg (by omega : 0 ≤ ds * ((s1.q : Int) * s1.q + s1.p * s1.p))
                    (by omega : 0 ≤ ds * ((s1.q : Int) * s1.q + s1.p * s1.p)))
  dsimp only [a1, b1, d0, sr, si, ds] at hmul ⊢
  grind

/-! ### Exact 13-Step Witnessed Squaring Chain for `R = 2^13 = 8192`, `x₀ ≈ 4.4934094579` -/

def leechR : Nat := 8192
def leechTw : Q := ⟨17141, 62500000, by omega⟩
def leechDelta : Q := ⟨1, 100000000000, by omega⟩
def leechAlpha : Q := ⟨434467, 1000000, by omega⟩

def s0  : Q := leechTw
def s1  : Q := ⟨13712801, 25000000000, by omega⟩
def s2  : Q := ⟨109702441, 100000000000, by omega⟩
def s3  : Q := ⟨109702573, 50000000000, by omega⟩
def s4  : Q := ⟨109703101, 25000000000, by omega⟩
def s5  : Q := ⟨219410427, 25000000000, by omega⟩
def s6  : Q := ⟨438854657, 25000000000, by omega⟩
def s7  : Q := ⟨877979863, 25000000000, by omega⟩
def s8  : Q := ⟨1758128127, 25000000000, by omega⟩
def s9  : Q := ⟨14134931059, 100000000000, by omega⟩
def s10 : Q := ⟨1442309921, 5000000000, by omega⟩
def s11 : Q := ⟨15732178783, 25000000000, by omega⟩
def s12 : Q := ⟨208374028883, 100000000000, by omega⟩
def s13 : Q := ⟨-24940236443, 20000000000, by omega⟩

theorem step0_cert  : QC.normSq (QC.psi s0  * QC.psi s0  - QC.psi s1)  ≤q leechDelta * leechDelta := psi_sq_step_cert s0  s1  1 100000000000 (by omega) (by decide)
theorem step1_cert  : QC.normSq (QC.psi s1  * QC.psi s1  - QC.psi s2)  ≤q leechDelta * leechDelta := psi_sq_step_cert s1  s2  1 100000000000 (by omega) (by decide)
theorem step2_cert  : QC.normSq (QC.psi s2  * QC.psi s2  - QC.psi s3)  ≤q leechDelta * leechDelta := psi_sq_step_cert s2  s3  1 100000000000 (by omega) (by decide)
theorem step3_cert  : QC.normSq (QC.psi s3  * QC.psi s3  - QC.psi s4)  ≤q leechDelta * leechDelta := psi_sq_step_cert s3  s4  1 100000000000 (by omega) (by decide)
theorem step4_cert  : QC.normSq (QC.psi s4  * QC.psi s4  - QC.psi s5)  ≤q leechDelta * leechDelta := psi_sq_step_cert s4  s5  1 100000000000 (by omega) (by decide)
theorem step5_cert  : QC.normSq (QC.psi s5  * QC.psi s5  - QC.psi s6)  ≤q leechDelta * leechDelta := psi_sq_step_cert s5  s6  1 100000000000 (by omega) (by decide)
theorem step6_cert  : QC.normSq (QC.psi s6  * QC.psi s6  - QC.psi s7)  ≤q leechDelta * leechDelta := psi_sq_step_cert s6  s7  1 100000000000 (by omega) (by decide)
theorem step7_cert  : QC.normSq (QC.psi s7  * QC.psi s7  - QC.psi s8)  ≤q leechDelta * leechDelta := psi_sq_step_cert s7  s8  1 100000000000 (by omega) (by decide)
theorem step8_cert  : QC.normSq (QC.psi s8  * QC.psi s8  - QC.psi s9)  ≤q leechDelta * leechDelta := psi_sq_step_cert s8  s9  1 100000000000 (by omega) (by decide)
theorem step9_cert  : QC.normSq (QC.psi s9  * QC.psi s9  - QC.psi s10) ≤q leechDelta * leechDelta := psi_sq_step_cert s9  s10 1 100000000000 (by omega) (by decide)
theorem step10_cert : QC.normSq (QC.psi s10 * QC.psi s10 - QC.psi s11) ≤q leechDelta * leechDelta := psi_sq_step_cert s10 s11 1 100000000000 (by omega) (by decide)
theorem step11_cert : QC.normSq (QC.psi s11 * QC.psi s11 - QC.psi s12) ≤q leechDelta * leechDelta := psi_sq_step_cert s11 s12 1 100000000000 (by omega) (by decide)
theorem step12_cert : QC.normSq (QC.psi s12 * QC.psi s12 - QC.psi s13) ≤q leechDelta * leechDelta := psi_sq_step_cert s12 s13 1 100000000000 (by omega) (by decide)

theorem pow_double_eq (z : QC) (m : Nat) :
    QC.pow z (2 * m) ≈c QC.pow z m * QC.pow z m := by
  have heq : 2 * m = m + m := by omega
  rw [heq]; exact QC.pow_add z m m

theorem chain_advance (m : Nat) (sPrev sNext : Q) (k : Nat)
    (hprev : QC.normSq (QC.pow (QC.psi leechTw) m - QC.psi sPrev) ≤q
             (Q.ofNat k * leechDelta) * (Q.ofNat k * leechDelta))
    (hstep : QC.normSq (QC.psi sPrev * QC.psi sPrev - QC.psi sNext) ≤q
             leechDelta * leechDelta) :
    QC.normSq (QC.pow (QC.psi leechTw) (2 * m) - QC.psi sNext) ≤q
      (Q.ofNat (2 * k + 1) * leechDelta) * (Q.ofNat (2 * k + 1) * leechDelta) := by
  have hd_nn : Q.zero ≤q leechDelta := by
    simp only [Q.zero, Q.ofInt, leechDelta, Q.le]; omega
  have hE_nn : Q.zero ≤q Q.ofNat k * leechDelta := by
    have hk : Q.zero ≤q Q.ofNat k := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    exact Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left hk hd_nn)
  have h1 := squaring_chain_step
    (QC.normSq_pow (QC.psi leechTw) (QC.normSq_psi leechTw) m)
    (QC.normSq_psi sPrev) hE_nn hd_nn hprev hstep
  have hpow := pow_double_eq (QC.psi leechTw) m
  have hL : QC.normSq (QC.pow (QC.psi leechTw) (2 * m) - QC.psi sNext) ≈
      QC.normSq (QC.pow (QC.psi leechTw) m * QC.pow (QC.psi leechTw) m - QC.psi sNext) :=
    QC.normSq_eq ⟨Q.sub_eq_sub hpow.1 (Q.eq_refl _), Q.sub_eq_sub hpow.2 (Q.eq_refl _)⟩
  have hR : (Q.ofInt 2 * (Q.ofNat k * leechDelta) + leechDelta) *
            (Q.ofInt 2 * (Q.ofNat k * leechDelta) + leechDelta) ≈
            (Q.ofNat (2 * k + 1) * leechDelta) * (Q.ofNat (2 * k + 1) * leechDelta) := by
    have hcoeff : Q.ofInt 2 * (Q.ofNat k * leechDelta) + leechDelta ≈
        Q.ofNat (2 * k + 1) * leechDelta := by
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.add, Q.mul]; grind
    exact Q.mul_eq_mul hcoeff hcoeff
  exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq h1 hR)

/-- Certified 8192-th power bound: `|ψ(tw)^8192 - ψ(s13)|² ≤ (8191 · 10⁻¹¹)²`. -/
theorem psi_tw_8192_approx :
    QC.normSq (QC.pow (QC.psi leechTw) leechR - QC.psi s13) ≤q
      (Q.ofNat 8191 * leechDelta) * (Q.ofNat 8191 * leechDelta) := by
  have c0 : QC.normSq (QC.pow (QC.psi leechTw) 1 - QC.psi s0) ≤q
      (Q.ofNat 0 * leechDelta) * (Q.ofNat 0 * leechDelta) := by
    have h1 : QC.pow (QC.psi leechTw) 1 - QC.psi s0 ≈c QC.zero := by
      have hpow1 := QC.one_mul (QC.psi leechTw)
      constructor
      · have := Q.sub_eq_sub hpow1.1 (Q.eq_refl (QC.psi s0).re)
        exact Q.eq_trans this (Q.sub_self _)
      · have := Q.sub_eq_sub hpow1.2 (Q.eq_refl (QC.psi s0).im)
        exact Q.eq_trans this (Q.sub_self _)
    have hL : QC.normSq (QC.pow (QC.psi leechTw) 1 - QC.psi s0) ≈ Q.zero :=
      Q.eq_trans (QC.normSq_eq h1) (by
        simp only [QC.normSq, QC.zero, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.mul]; grind)
    have hR : (Q.ofNat 0 * leechDelta) * (Q.ofNat 0 * leechDelta) ≈ Q.zero :=
      Q.eq_trans (Q.mul_eq_mul (Q.zero_mul _) (Q.zero_mul _)) (Q.zero_mul _)
    exact Q.le_of_eq (Q.eq_trans hL hR.symm)
  have c1  := chain_advance 1    s0  s1  0    c0  step0_cert
  have c2  := chain_advance 2    s1  s2  1    c1  step1_cert
  have c3  := chain_advance 4    s2  s3  3    c2  step2_cert
  have c4  := chain_advance 8    s3  s4  7    c3  step3_cert
  have c5  := chain_advance 16   s4  s5  15   c4  step4_cert
  have c6  := chain_advance 32   s5  s6  31   c5  step5_cert
  have c7  := chain_advance 64   s6  s7  63   c6  step6_cert
  have c8  := chain_advance 128  s7  s8  127  c7  step7_cert
  have c9  := chain_advance 256  s8  s9  255  c8  step8_cert
  have c10 := chain_advance 512  s9  s10 511  c9  step9_cert
  have c11 := chain_advance 1024 s10 s11 1023 c10 step10_cert
  have c12 := chain_advance 2048 s11 s12 2047 c11 step11_cert
  exact chain_advance 4096 s12 s13 4095 c12 step12_cert

/-- Master concrete rational certificate for `R = 8192`, `α = 434467/1000000`:
    `Im(ψ(s13)) + 8191 · δ + 2 · 8192 · tw³ ≤ -(α · 8192 · tw)`. -/
theorem leech_main_coeff_cert :
    (QC.psi s13).im + Q.ofNat 8191 * leechDelta +
      Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) ≤q
    -(leechAlpha * Q.ofNat leechR * leechTw) := by
  let s13_im : Q := ⟨-997609457720000000000, 1022015393832745292249, by decide⟩
  have hint :
      s13_im + Q.ofNat 8191 * leechDelta +
        Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) ≤q
      -(leechAlpha * Q.ofNat leechR * leechTw) := by
    unfold Q.le; decide
  have hs13_eq : (QC.psi s13).im ≈ s13_im := by
    unfold Q.eq QC.psi s13 s13_im; decide
  have hL : (QC.psi s13).im + Q.ofNat 8191 * leechDelta +
        Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) ≈
      s13_im + Q.ofNat 8191 * leechDelta +
        Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) :=
    Q.add_eq_add (Q.add_eq_add hs13_eq (Q.eq_refl _)) (Q.eq_refl _)
  exact Q.le_of_eq_of_le hL hint

/-! ## Section 5: Dirichlet Kernel Leech Bound (`dirichlet_kernel_leech_bound`) -/

theorem im_le_of_normSq_le_sq {z : QC} {E : Q} (hE : Q.zero ≤q E)
    (h : QC.normSq z ≤q E * E) : z.im ≤q E :=
  Q.le_trans (Q.le_abs_self z.im) (Q.sq_le_sq_abs hE (Q.le_trans (QC.im_sq_le_normSq z) h))

theorem qc_mul_sub_distrib (a b c : QC) : a * (b - c) ≈c a * b - a * c := by
  constructor <;> (simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.neg_def, QC.sub_def,
    QC.mul_def, QC.mul, QC.sub, QC.add, QC.neg, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind)

theorem q_im_telescope_split (a b c d e f : Q) :
    (a - e) - f ≈ (b + (c - b) + (d - c)) + ((a - d) + (-e) + (-f)) := by
  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind

/-- **Theorem 3 (`dirichlet_kernel_leech_bound`):**
    For EVERY `N : Nat`, there exists a rational unit-circle point `z ∈ Q[i]` such that
      `2 · Re(∑_{d=1}^N z^d) ≤ -(434467/1000000) · N + 20000`. -/
theorem dirichlet_kernel_leech_bound (N : Nat) :
    ∃ z : QC, QC.normSq z ≈ Q.one ∧
      Q.ofInt 2 * (QC.sumPow z N).re ≤q -(leechAlpha * Q.ofNat N) + Q.ofNat 20000 := by
  by_cases hsmall : N < leechR
  · -- Small N < 8192: z = 1 gives 2 * Re(sumPow 1 N) = 2 N ≤ -(0.434467) N + 20000
    refine ⟨QC.one, ?_, ?_⟩
    · simp only [QC.normSq, QC.one, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.eq, Q.add, Q.mul]
      grind
    · have hsum1 : ∀ k : Nat, (QC.sumPow QC.one k).re ≈ Q.ofNat k := by
        intro k; induction k with
        | zero => exact Q.eq_refl Q.zero
        | succ k ih =>
          have hp1 : ∀ m : Nat, (QC.pow QC.one m) ≈c QC.one := by
            intro m; induction m with
            | zero => exact QC.eq_refl QC.one
            | succ m ihm => exact QC.eq_trans (QC.mul_eq_mul ihm (QC.eq_refl _)) (QC.mul_one _)
          simp only [QC.sumPow]
          have h1 := Q.add_eq_add ih (hp1 (k + 1)).1
          have h2 : Q.ofNat k + Q.one ≈ Q.ofNat (k + 1) := by
            simp only [Q.add_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add]; grind
          exact Q.eq_trans h1 h2
      have hL : Q.ofInt 2 * (QC.sumPow QC.one N).re ≈ Q.ofNat (2 * N) := by
        have h1 := Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) (hsum1 N)
        have h2 : Q.ofInt 2 * Q.ofNat N ≈ Q.ofNat (2 * N) := by
          simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.eq, Q.mul]; grind
        exact Q.eq_trans h1 h2
      refine Q.le_of_eq_of_le hL ?_
      simp only [Q.add_def, Q.mul_def, Q.neg_def, leechAlpha, leechR, Q.ofNat, Q.le, Q.add, Q.mul, Q.neg] at hsmall ⊢
      omega
  · -- Large N ≥ 8192: write N + 1 = 8192 * B + r with B ≥ 1, 0 ≤ r < 8192
    let B : Nat := (N + 1) / leechR
    let r : Nat := (N + 1) % leechR
    have hB_pos : 0 < B := by dsimp [B, leechR] at hsmall ⊢; omega
    have hr_lt : r < leechR := Nat.mod_lt (N + 1) (by decide : 0 < leechR)
    have hdiv : leechR * B + r = N + 1 := Nat.div_add_mod (N + 1) leechR
    have hBp : 0 < (Q.ofNat B).p := by simp only [Q.ofNat]; omega
    let u : Q := Q.divPos leechTw (Q.ofNat B) hBp
    have hu_pos : 0 < u.p := by
      simp only [u, Q.divPos, Q.invPos, Q.mul, leechTw, Q.ofNat]; omega
    have hu_nn : Q.zero ≤q u := (Q.nonneg_iff u).mpr (by omega)
    have hBu : Q.ofNat B * u ≈ leechTw := by
      have htoNat : (((B : Int).toNat : Nat) : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      simp only [u, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.eq, Q.mul]
      grind
    refine ⟨QC.psi u, QC.normSq_psi u, ?_⟩
    -- Use geom_sum_psi_re: (2 * u) * Re(sumPow (psi u) N) ≈ D.im - u * D.re
    let D : QC := QC.pow (QC.psi u) (N + 1) - QC.psi u
    have hgeom : (Q.ofInt 2 * u) * (QC.sumPow (QC.psi u) N).re ≈ D.im - u * D.re :=
      QC.geom_sum_psi_re u hu_pos N
    -- Piece 1: Im(psi(tw)^R) - Im(psi(s13)) ≤ 8191 * delta
    have hP1 : (QC.pow (QC.psi leechTw) leechR - QC.psi s13).im ≤q Q.ofNat 8191 * leechDelta := by
      have hnn : Q.zero ≤q Q.ofNat 8191 * leechDelta := by
        simp only [Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, leechDelta, Q.le, Q.mul]; omega
      exact im_le_of_normSq_le_sq hnn psi_tw_8192_approx
    -- Piece 2: Im(psi(u)^(R*B)) - Im(psi(tw)^R) ≤ 2 * R * tw^3
    have hP2 : (QC.pow (QC.psi u) (leechR * B) - QC.pow (QC.psi leechTw) leechR).im ≤q
        Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) := by
      have htw_nn : Q.zero ≤q leechTw := by simp only [Q.zero, Q.ofInt, leechTw, Q.le]; omega
      have htw_le : leechTw ≤q ⟨1, 10, by omega⟩ := by
        simp only [leechTw, Q.le]; omega
      have hBapprox : QC.normSq (QC.pow (QC.psi u) B - QC.psi leechTw) ≤q
          Q.ofInt 4 * ((leechTw * (leechTw * leechTw)) * (leechTw * (leechTw * leechTw))) :=
        QC.psi_pow_approx leechTw htw_nn htw_le B hB_pos
      have hpow_RB : QC.pow (QC.psi u) (leechR * B) ≈c QC.pow (QC.pow (QC.psi u) B) leechR := by
        have hc : leechR * B = B * leechR := Nat.mul_comm leechR B
        rw [hc]; exact QC.pow_mul (QC.psi u) B leechR
      have hdiff_eq :
          QC.normSq (QC.pow (QC.psi u) (leechR * B) - QC.pow (QC.psi leechTw) leechR) ≈
          QC.normSq (QC.pow (QC.pow (QC.psi u) B) leechR - QC.pow (QC.psi leechTw) leechR) :=
        QC.normSq_eq ⟨Q.sub_eq_sub hpow_RB.1 (Q.eq_refl _), Q.sub_eq_sub hpow_RB.2 (Q.eq_refl _)⟩
      have hpow_diff := QC.pow_diff_normSq (QC.pow (QC.psi u) B) (QC.psi leechTw)
        (QC.normSq_pow (QC.psi u) (QC.normSq_psi u) B) (QC.normSq_psi leechTw) leechR
      have hR2_nn : Q.zero ≤q Q.ofNat (leechR * leechR) := by
        simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
      have hns := Q.le_of_eq_of_le hdiff_eq
        (Q.le_trans hpow_diff (Q.mul_le_mul_of_nonneg_left hR2_nn hBapprox))
      have hsq_eq :
          Q.ofNat (leechR * leechR) *
            (Q.ofInt 4 * ((leechTw * (leechTw * leechTw)) * (leechTw * (leechTw * leechTw)))) ≈
          (Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw))) *
          (Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw))) := by
        have hgen : ∀ (R : Nat) (x : Q),
            Q.ofNat (R * R) * (Q.ofInt 4 * (x * x)) ≈
            (Q.ofInt 2 * Q.ofNat R * x) * (Q.ofInt 2 * Q.ofNat R * x) := by
          intro R x; simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.eq, Q.mul]; grind
        exact hgen leechR (leechTw * (leechTw * leechTw))
      have hE_nn : Q.zero ≤q Q.ofInt 2 * Q.ofNat leechR * (leechTw * (leechTw * leechTw)) := by
        simp only [Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, leechR, leechTw, Q.le, Q.mul]; omega
      exact im_le_of_normSq_le_sq hE_nn (Q.le_of_le_of_eq hns hsq_eq)
    -- Piece 3: Im(psi(u)^(N+1) - psi(u)^(R*B)) ≤ 2 * r * u
    have hP3 : (QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B)).im ≤q
        Q.ofNat (2 * r) * u := by
      have hfac : QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B) ≈c
          QC.pow (QC.psi u) (leechR * B) * (QC.pow (QC.psi u) r - QC.pow (QC.psi Q.zero) r) := by
        have hadd : QC.pow (QC.psi u) (N + 1) ≈c
            QC.pow (QC.psi u) (leechR * B) * QC.pow (QC.psi u) r := by
          rw [← hdiv]; exact QC.pow_add (QC.psi u) (leechR * B) r
        have hp0 : QC.pow (QC.psi Q.zero) r ≈c QC.one := by
          have hz0 : QC.psi Q.zero ≈c QC.one := by
            constructor <;> (simp only [QC.psi, QC.one, Q.zero, Q.one, Q.ofInt, Q.eq]; grind)
          induction r with
          | zero => exact QC.eq_refl QC.one
          | succ k ihk => exact QC.eq_trans (QC.mul_eq_mul ihk hz0) (QC.mul_one _)
        have hmul1 : QC.pow (QC.psi u) (leechR * B) * QC.pow (QC.psi Q.zero) r ≈c
            QC.pow (QC.psi u) (leechR * B) :=
          QC.eq_trans (QC.mul_eq_mul (QC.eq_refl _) hp0) (QC.mul_one _)
        have hdist := qc_mul_sub_distrib (QC.pow (QC.psi u) (leechR * B))
          (QC.pow (QC.psi u) r) (QC.pow (QC.psi Q.zero) r)
        have hsub : QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B) ≈c
            QC.pow (QC.psi u) (leechR * B) * QC.pow (QC.psi u) r -
            QC.pow (QC.psi u) (leechR * B) * QC.pow (QC.psi Q.zero) r :=
          ⟨Q.sub_eq_sub hadd.1 hmul1.1.symm, Q.sub_eq_sub hadd.2 hmul1.2.symm⟩
        exact QC.eq_trans hsub (QC.eq_symm hdist)
      have hnorm : QC.normSq (QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B)) ≈
          QC.normSq (QC.pow (QC.psi u) r - QC.pow (QC.psi Q.zero) r) :=
        Q.eq_trans (QC.normSq_eq hfac)
          (Q.eq_trans (QC.normSq_mul _ _)
            (Q.eq_trans (Q.mul_eq_mul (QC.normSq_pow (QC.psi u) (QC.normSq_psi u) (leechR * B)) (Q.eq_refl _))
              (Q.one_mul _)))
      have hpd := QC.pow_diff_normSq (QC.psi u) (QC.psi Q.zero)
        (QC.normSq_psi u) (QC.normSq_psi Q.zero) r
      have hpsi0 := QC.psi_diff_normSq Q.zero u
      have hu0 : (u - Q.zero) * (u - Q.zero) ≈ u * u := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]
        grind
      have hr2_nn : Q.zero ≤q Q.ofNat (r * r) := by
        simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
      have h4_nn : Q.zero ≤q Q.ofInt 4 := by
        simp only [Q.zero, Q.ofInt, Q.le]; omega
      have hns := Q.le_of_eq_of_le hnorm
        (Q.le_trans hpd (Q.mul_le_mul_of_nonneg_left hr2_nn
          (Q.le_of_le_of_eq hpsi0 (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 4)) hu0))))
      have hsq_eq : Q.ofNat (r * r) * (Q.ofInt 4 * (u * u)) ≈
          (Q.ofNat (2 * r) * u) * (Q.ofNat (2 * r) * u) := by
        simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; grind
      have h2ru_nn : Q.zero ≤q Q.ofNat (2 * r) * u := by
        have h2r : Q.zero ≤q Q.ofNat (2 * r) := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
        exact Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h2r hu_nn)
      exact im_le_of_normSq_le_sq h2ru_nn (Q.le_of_le_of_eq hns hsq_eq)
    -- Piece 4: -(psi u).im ≤ 0
    have hP4 : -((QC.psi u).im) ≤q Q.zero := by
      have huq := Q.q_pos_int u
      have hpos : 0 ≤ (QC.psi u).im.p := by
        simp only [QC.psi]
        have h1 : 0 < u.p * (u.q : Int) := Int.mul_pos hu_pos huq
        have h2 : 2 * u.p * (u.q : Int) = 2 * (u.p * (u.q : Int)) := by grind
        omega
      simp only [Q.neg_def, Q.zero, Q.ofInt, Q.le, Q.neg]; omega
    -- Piece 5: -u * D.re ≤ 2 * u
    have hP5 : -(u * D.re) ≤q Q.ofInt 2 * u := by
      have hre1 := (Q.abs_le_iff.mp (QC.unit_abs_re_le_one _ (QC.normSq_pow (QC.psi u) (QC.normSq_psi u) (N + 1)))).1
      have hre2 := (Q.abs_le_iff.mp (QC.unit_abs_re_le_one _ (QC.normSq_psi u))).2
      have hDneg : -(D.re) ≤q Q.ofInt 2 := by
        have h1 : -(D.re) ≈ (QC.psi u).re - (QC.pow (QC.psi u) (N + 1)).re := by
          have hgen : ∀ x y : Q, -(x - y) ≈ y - x := fun x y => by
            simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
          exact hgen (QC.pow (QC.psi u) (N + 1)).re (QC.psi u).re
        have h2 := Q.sub_le_sub hre2 hre1
        have h3 : Q.one - (-Q.one) ≈ Q.ofInt 2 := by
          simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
        exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 h3)
      have hmul := Q.mul_le_mul_of_nonneg_left hu_nn hDneg
      have hL : -(u * D.re) ≈ u * (-(D.re)) := (Q.mul_neg u D.re).symm
      have hR : u * Q.ofInt 2 ≈ Q.ofInt 2 * u := Q.mul_comm u (Q.ofInt 2)
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hmul hR)
    -- Combine Pieces 1..5 to bound D.im - u * D.re:
    have hDim_split :
        D.im - u * D.re ≈
        ((QC.psi s13).im +
          (QC.pow (QC.psi leechTw) leechR - QC.psi s13).im +
          (QC.pow (QC.psi u) (leechR * B) - QC.pow (QC.psi leechTw) leechR).im) +
        ((QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B)).im +
          (-((QC.psi u).im)) + (-(u * D.re))) :=
      q_im_telescope_split
        (QC.pow (QC.psi u) (N + 1)).im
        (QC.psi s13).im
        (QC.pow (QC.psi leechTw) leechR).im
        (QC.pow (QC.psi u) (leechR * B)).im
        (QC.psi u).im
        (u * D.re)
    have hmain_part := Q.le_trans
      (Q.add_le_add (Q.add_le_add (Q.le_refl (QC.psi s13).im) hP1) hP2)
      leech_main_coeff_cert
    have htail_part :
        (QC.pow (QC.psi u) (N + 1) - QC.pow (QC.psi u) (leechR * B)).im +
          (-((QC.psi u).im)) + (-(u * D.re)) ≤q
        Q.ofNat (2 * r + 2) * u := by
      have h1 := Q.add_le_add (Q.add_le_add hP3 hP4) hP5
      have h2 : Q.ofNat (2 * r) * u + Q.zero + Q.ofInt 2 * u ≈ Q.ofNat (2 * r + 2) * u := by
        simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.zero, Q.eq, Q.add, Q.mul]; grind
      exact Q.le_of_le_of_eq h1 h2
    have hcomb := Q.le_of_eq_of_le (Q.eq_trans hgeom hDim_split)
      (Q.add_le_add hmain_part htail_part)
    -- Substitute tw ≈ B * u, factor out u > 0, and cancel u:
    have hfactor :
        -(leechAlpha * Q.ofNat leechR * leechTw) + Q.ofNat (2 * r + 2) * u ≈
        u * (-(leechAlpha * Q.ofNat (leechR * B)) + Q.ofNat (2 * r + 2)) := by
      have h1 : leechAlpha * Q.ofNat leechR * leechTw ≈
          leechAlpha * Q.ofNat leechR * (Q.ofNat B * u) :=
        Q.mul_eq_mul (Q.eq_refl _) hBu.symm
      have h2 : -(leechAlpha * Q.ofNat leechR * (Q.ofNat B * u)) + Q.ofNat (2 * r + 2) * u ≈
          u * (-(leechAlpha * Q.ofNat (leechR * B)) + Q.ofNat (2 * r + 2)) := by
        have hgen : ∀ (al u_v : Q) (R_n B_n c_n : Nat),
            -(al * Q.ofNat R_n * (Q.ofNat B_n * u_v)) + Q.ofNat c_n * u_v ≈
            u_v * (-(al * Q.ofNat (R_n * B_n)) + Q.ofNat c_n) := by
          intro al u_v R_n B_n c_n
          simp only [Q.add_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.eq, Q.add, Q.mul, Q.neg]
          push_cast; grind
        exact hgen leechAlpha u leechR B (2 * r + 2)
      exact Q.eq_trans (Q.add_eq_add (Q.neg_eq_neg h1) (Q.eq_refl _)) h2
    have hLHS_fac : (Q.ofInt 2 * u) * (QC.sumPow (QC.psi u) N).re ≈
        u * (Q.ofInt 2 * (QC.sumPow (QC.psi u) N).re) := by
      have hgen : ∀ x y : Q, (Q.ofInt 2 * x) * y ≈ x * (Q.ofInt 2 * y) := fun x y => by
        simp only [Q.mul_def, Q.eq, Q.mul]; grind
      exact hgen u (QC.sumPow (QC.psi u) N).re
    have hu_ineq := Q.le_of_eq_of_le hLHS_fac.symm (Q.le_of_le_of_eq hcomb hfactor)
    -- Cancel u > 0 by multiplying by u⁻¹ ≥ 0:
    have hinv_nn : Q.zero ≤q Q.invPos u hu_pos := by
      have huq := Q.q_pos_int u; simp only [Q.zero, Q.ofInt, Q.invPos, Q.le]; omega
    have hcancel := Q.mul_le_mul_of_nonneg_right hinv_nn hu_ineq
    have hL_can : (u * (Q.ofInt 2 * (QC.sumPow (QC.psi u) N).re)) * Q.invPos u hu_pos ≈
        Q.ofInt 2 * (QC.sumPow (QC.psi u) N).re := by
      exact Q.eq_trans (Q.mul_eq_mul (Q.mul_comm u _) (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc _ u _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_invPos u hu_pos)) (Q.mul_one _)))
    have hR_can : (u * (-(leechAlpha * Q.ofNat (leechR * B)) + Q.ofNat (2 * r + 2))) * Q.invPos u hu_pos ≈
        -(leechAlpha * Q.ofNat (leechR * B)) + Q.ofNat (2 * r + 2) := by
      exact Q.eq_trans (Q.mul_eq_mul (Q.mul_comm u _) (Q.eq_refl _))
        (Q.eq_trans (Q.mul_assoc _ u _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_invPos u hu_pos)) (Q.mul_one _)))
    have hfinal := Q.le_of_eq_of_le hL_can.symm (Q.le_of_le_of_eq hcancel hR_can)
    -- Finally replace leechR * B = N + 1 - r with r < 8192:
    refine Q.le_trans hfinal ?_
    simp only [Q.add_def, Q.mul_def, Q.neg_def, leechAlpha, leechR, Q.ofNat, Q.le, Q.add, Q.mul, Q.neg] at hdiv hr_lt ⊢
    omega

/-! ## Section 6: Pure-`Nat` Exported Theorems (Stable Leech, Erdős #170, Partial Bases, Gap-Blind #34) -/

/-- **Theorem 4 (`stable_leech_bound`, `METH-103 ✓`):**
    Universal Stable Leech Inequality for EVERY finite subset `A ⊂ {0, ..., N}`:
      `2434467 · N ≤ 1000000 · (|A|² + 4 · holeCount A N) + 20000000000`.
    Note: `2 + 2 / √(1 + x₀²) = 2.4344672564... < 2.43447`, so `2.434467` matches all 6
    true decimal places and corrects the upward-rounded `2.43447` in earlier prose. -/
theorem stable_leech_bound (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N) :
    2434467 * N ≤ 1000000 * (A.length * A.length + 4 * holeCount A N) + 20000000000 := by
  obtain ⟨z, hu, hdir⟩ := dirichlet_kernel_leech_bound N
  have hst := stable_leech_dirichlet A N hnd hb z hu
  have hcomb := Q.le_trans hst (Q.add_le_add (Q.le_refl _) hdir)
  simp only [Q.add_def, Q.mul_def, Q.neg_def, leechAlpha, Q.ofNat, Q.le, Q.add, Q.mul, Q.neg] at hcomb
  omega

/-- **Theorem 5 (`leech_1956_erdos170_bound`):**
    Machine-checked Leech (1956) lower bound for Erdős Problem #170 (complete sparse rulers, `h = 0`):
      `2434467 · N ≤ 1000000 · |A|² + 20000000000`,
    i.e., `|A|² / N ≥ 2.434467 - O(1/N)` for EVERY complete sparse ruler `A ⊂ {0, ..., N}`. -/
theorem leech_1956_erdos170_bound (A : List Nat) (N : Nat) (hr : IsCompleteRuler A N) :
    2434467 * N ≤ 1000000 * (A.length * A.length) + 20000000000 := by
  have h := stable_leech_bound A N hr.1 hr.2.1
  rw [holeCount_eq_zero_of_complete hr] at h
  omega

/-- **Theorem 6 (`partial_diff_ceiling`):**
    Universal partial-difference-basis ceiling for EVERY subset `A ⊂ {0, ..., N}`:
      `4000000 · posDiffCount A N ≤ 1000000 · |A|² + 1565533 · N + 20000000000`. -/
theorem partial_diff_ceiling (A : List Nat) (N : Nat)
    (hnd : A.Nodup) (hb : ∀ a ∈ A, a ≤ N) :
    4000000 * posDiffCount A N ≤ 1000000 * (A.length * A.length) + 1565533 * N + 20000000000 := by
  have h1 := stable_leech_bound A N hnd hb
  have h2 := posDiffCount_add_holeCount A N
  omega

/-- **Theorem 7a (`gap_blind_erdos34_ceiling`):**
    Gap-blind ceiling for ANY `n + 1` distinct integers in `[0, n(n+1)/2]` (NO distinct-gap
    assumption!):
      `8000000 · posDiffCount A (n(n+1)/2) ≤ 3565533 · n² + 5565533 · n + 40002000000`
    (`≤ 0.445691625 n² + O(n) < 0.445692 n² < Konieczny 0.44635 n²`). -/
theorem gap_blind_erdos34_ceiling (n : Nat) (A : List Nat)
    (hnd : A.Nodup) (hlen : A.length = n + 1) (hb : ∀ a ∈ A, a ≤ n * (n + 1) / 2) :
    8000000 * posDiffCount A (n * (n + 1) / 2) ≤
      3565533 * (n * n) + 5565533 * n + 40002000000 := by
  have h := partial_diff_ceiling A (n * (n + 1) / 2) hnd hb
  rw [hlen] at h
  have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hT : 2 * (n * (n + 1) / 2) ≤ n * n + n := by
    have h1 : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := Nat.mul_div_le (n * (n + 1)) 2
    have h2 : n * (n + 1) = n * n + n := by rw [Nat.mul_succ]
    omega
  rw [hsq] at h
  omega

/-- Clean 6-decimal-place form of `gap_blind_erdos34_ceiling` (`0.445692 n²`). -/
theorem gap_blind_erdos34_ceiling_6dp (n : Nat) (A : List Nat)
    (hnd : A.Nodup) (hlen : A.length = n + 1) (hb : ∀ a ∈ A, a ≤ n * (n + 1) / 2) :
    1000000 * posDiffCount A (n * (n + 1) / 2) ≤
      445692 * (n * n) + 695692 * n + 5000250000 := by
  have h := gap_blind_erdos34_ceiling n A hnd hlen hb
  omega

/-! ### Direct Bridge to `E34OE.distinctSumCount n π` (Scope `ALL`) -/

theorem rangeSum_strict_mono (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) {i j : Nat} (hij : i < j) (hj : j ≤ n) :
    E34OE.rangeSum π 0 i < E34OE.rangeSum π 0 j := by
  have heq : j = i + (j - i) := by omega
  rw [heq, E34OE.rangeSum_add]
  have hk : j - i = (j - i - 1) + 1 := by omega
  rw [hk, E34OE.rangeSum]
  have hp := hpos (0 + i + (j - i - 1)) (by omega)
  omega

theorem distinctSumCount_eq_posDiffCount_prefix (n : Nat) (π : Nat → Nat) (hp : E34OE.IsPerm n π) :
    E34OE.distinctSumCount n π =
      posDiffCount ((List.range (n + 1)).map (fun j => E34OE.rangeSum π 0 j)) (n * (n + 1) / 2) := by
  let A := (List.range (n + 1)).map (fun j => E34OE.rangeSum π 0 j)
  let T := n * (n + 1) / 2
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have htot : E34OE.rangeSum π 0 n ≤ T := by
    have h := E34OE.total_le n π hp
    dsimp [T]; omega
  -- Construct explicit nodup list of positive differences achieved by A in {1, ..., T}:
  let posList := ((List.range T).filter fun i => decide (0 < diffMult A (i + 1))).map (fun i => i + 1)
  have hposList_len : posList.length = posDiffCount A T := by
    simp [posList, posDiffCount, List.countP_eq_length_filter]
  have hposList_nd : posList.Nodup := by
    apply E34OE.nodup_map_on (fun i => i + 1)
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · intro a _ b _ h; omega
  have hle1 : E34OE.distinctSumCount n π ≤ posDiffCount A T := by
    rw [← hposList_len]
    unfold E34OE.distinctSumCount
    apply E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _)
    intro s hs
    have hmem := List.mem_eraseDups.mp hs
    obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n π s hmem
    obtain ⟨hb1, hb2⟩ := E34OE.sum_bounds n π hpos _ hmem
    have hseg := E34OE.seg_eq π u d
    have haA : E34OE.rangeSum π 0 (u + (d + 1)) ∈ A := by
      simp only [A, List.mem_map, List.mem_range]; exact ⟨u + (d + 1), by omega, rfl⟩
    have hbA : E34OE.rangeSum π 0 u ∈ A := by
      simp only [A, List.mem_map, List.mem_range]; exact ⟨u, by omega, rfl⟩
    have hmult : 0 < diffMult A (E34OE.segSum π u (u + d)) :=
      diffMult_pos_of_witness haA hbA (by omega) (by omega)
    simp only [posList, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨E34OE.segSum π u (u + d) - 1, ⟨by omega, ?_⟩, by omega⟩
    have heq1 : E34OE.segSum π u (u + d) - 1 + 1 = E34OE.segSum π u (u + d) := by omega
    rw [heq1]; simp [hmult]
  have hle2 : posDiffCount A T ≤ E34OE.distinctSumCount n π := by
    rw [← hposList_len]
    unfold E34OE.distinctSumCount
    apply E34OE.length_le_of_nodup_subset hposList_nd
    intro s hs
    simp only [posList, List.mem_map, List.mem_filter, List.mem_range] at hs
    obtain ⟨i, ⟨hi, hmult⟩, rfl⟩ := hs
    simp only [decide_eq_true_eq] at hmult
    unfold diffMult at hmult
    have hne : (A.flatMap fun a => A.filter fun b => b < a && a - b == i + 1) ≠ [] := by
      intro h; rw [h] at hmult; simp at hmult
    obtain ⟨b, hbmem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_flatMap] at hbmem
    obtain ⟨a, haA, hbf⟩ := hbmem
    rw [List.mem_filter] at hbf
    obtain ⟨hbA, hcond⟩ := hbf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨hlt, hdiff⟩ := hcond
    simp only [A, List.mem_map, List.mem_range] at haA hbA
    obtain ⟨v, hv, rfl⟩ := haA
    obtain ⟨u, hu, rfl⟩ := hbA
    have huv : u < v := by
      by_cases hle : v ≤ u
      · rcases Nat.eq_or_lt_of_le hle with rfl | hvu
        · omega
        · have := rangeSum_strict_mono n π hpos hvu (by omega); omega
      · omega
    rw [List.mem_eraseDups]
    simp only [E34OE.allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨u, by omega, v - u - 1, by omega, ?_⟩
    have hseg := E34OE.seg_eq π u (v - u - 1)
    have hv_eq : u + (v - u - 1 + 1) = v := by omega
    rw [hv_eq] at hseg
    omega
  exact Nat.le_antisymm hle1 hle2

/-- **Theorem 7b (`gap_blind_erdos34_perm_ceiling`, Scope `ALL`):**
    Direct unconditional Erdős #34 upper bound via Stable Leech alone (forgetting distinct gaps!):
      `8000000 · distinctSumCount n π ≤ 3565533 · n² + 5565533 · n + 40002000000`
    (`≤ 0.445691625 n² + O(n) < Konieczny 0.44635 n²`). -/
theorem gap_blind_erdos34_perm_ceiling (n : Nat) (π : Nat → Nat) (hp : E34OE.IsPerm n π) :
    8000000 * E34OE.distinctSumCount n π ≤
      3565533 * (n * n) + 5565533 * n + 40002000000 := by
  rw [distinctSumCount_eq_posDiffCount_prefix n π hp]
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have htot : E34OE.rangeSum π 0 n ≤ n * (n + 1) / 2 := by
    have h := E34OE.total_le n π hp; omega
  apply gap_blind_erdos34_ceiling n ((List.range (n + 1)).map (fun j => E34OE.rangeSum π 0 j))
  · apply E34OE.nodup_map_on _ _ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
    · have := rangeSum_strict_mono n π hpos hlt (by omega); omega
    · rfl
    · have := rangeSum_strict_mono n π hpos hgt (by omega); omega
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range] at hj
    have hmono := E34OE.pre_mono π j (n - j)
    have heq : j + (n - j) = n := by omega
    rw [heq] at hmono
    omega

/-- Clean 6-decimal-place corollary directly on `E34OE.distinctSumCount n π` (`0.445692 n²`). -/
theorem gap_blind_erdos34_perm_ceiling_6dp (n : Nat) (π : Nat → Nat) (hp : E34OE.IsPerm n π) :
    1000000 * E34OE.distinctSumCount n π ≤
      445692 * (n * n) + 695692 * n + 5000250000 := by
  have h := gap_blind_erdos34_perm_ceiling n π hp
  omega

end E34SL

#print axioms E34SL.bochner_diffMult_identity
#print axioms E34SL.stable_leech_dirichlet
#print axioms E34SL.dirichlet_kernel_leech_bound
#print axioms E34SL.stable_leech_bound
#print axioms E34SL.leech_1956_erdos170_bound
#print axioms E34SL.partial_diff_ceiling
#print axioms E34SL.gap_blind_erdos34_ceiling
#print axioms E34SL.gap_blind_erdos34_perm_ceiling
#print axioms E34SL.gap_blind_erdos34_perm_ceiling_6dp

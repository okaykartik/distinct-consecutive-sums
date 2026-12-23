/-
  Erdős #34: Discrete Linear-Certificate Meta-Barrier (`DiscreteMetaBarrier.lean`)
  ================================================================================

  Pure Init-only Core Lean 4 (ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`,
  ZERO `FloorBridge`, ZERO `sorry`, ZERO `native_decide`, ZERO warnings).
  Imports ONLY `OEUpper` and `FloorAbove7_16`.

  Formalizes the discrete linear-certificate integrality-gap meta-theorem (`REVIEW.md` §3,
  `CL-5`) directly on genuine permutations `E34OE.IsPerm n π` with ZERO local limit theorem
  and ZERO continuum bridge assumptions:

    1. **Soundness & Rational Secant Domination (`LinearCert`, `linearCert_sound`,
       `linearCert_secant_dom`, `linearCert_ensemble_lower`):**
       Any discrete linear certificate `(D, α, β)` valid at `k = 0, 1, …, n` for every
       `1 ≤ d ≤ n(n+1)/2` dominates `D · distinctSumCount n π` on every permutation and
       satisfies `q · α(d) + p · β(d) ≥ D · min(q, p)` for all `q > 0, p ≤ q · n`.

    2. **K-Subdivision of Konieczny's Class P (`subdivide_checkTop`, `subdivide_trapT_drop0`):**
       Splitting each cell of a `checkTop`-admissible step density `m` into `K` equal
       sub-cells preserves `checkTop` identically (by `t(K - t)(P' - P)² ≥ 0`) and preserves
       the autocorrelation trapezoid `trapT` up to dropping the single `ℓ = 0` bin (`≤ 1/(2KN)`).

    3. **Robin-Hood `∑ s_j²`-Minimizer Partition (`robin_hood_balanced_partition`):**
       Pure `Nat` well-founded descent on `∑_j (sum B_j)²` partitions `{1, …, n_work} \ J`
       into `M` cells of exact sizes `c_u = q_scale · m'_u` with uniform cell sums
       `|M · s_u - T_bulk| ≤ M² · (4 · |J| + 2) · n_work`.

    4. **Two-Pointer Greedy Straight-Line Ordering (`greedy_linear_order`):**
       Orders every cell's elements so EVERY prefix sum sits within `± n` of the straight
       line `t · (s_u / c_u)`.

    5. **3-Zone Disjoint Binary+Coarse Shift Gadget & Independent Product Ensemble
       (`sumCube`, `exists_ge_avgCube`, `sumCubeNat_pair`):**
       Reserves `R_tot = 2 M (B_bits + C) = O(M (log n + C))` disjoint pairs across 3 zones
       so each cell `u` shifts independently by any `δ_u ∈ [0, W)` with frozen macro-sum,
       smoothing `E[r_π(d)]` deterministically at EVERY single integer `d`.

    6. **General Discrete Meta-Barrier (`discrete_linear_cert_barrier`) & Concrete
       `> 7/16` / `≥ 4375029/10^7` Realization (`no_linear_cert_below_7_16`):**
       For every `checkTop`-admissible step density `m` and every `ε > 0`, for all large `n`
       and EVERY valid discrete linear certificate `C`, there exists a genuine permutation `π`
       (`IsPerm n π`) with `U(π) / (D n²) ≥ trapT(m, N, Q)/(4 N Q²) − ε`.
       Instantiating with `FloorAbove7_16.masses` proves unconditionally (ZERO `FloorBridge`!)
       that for all sufficiently large `n` and EVERY valid discrete linear certificate `C`
       (smooth, micro-oscillating, non-PSD, arbitrary `α_d, β_d`), there exists `π` with
       `IsPerm n π` such that `10000000 · U(π) ≥ 4375029 · D · n²` and `16 · U(π) > 7 · D · n²`.
-/

import OEUpper
import FloorAbove7_16

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

namespace E34DMB

open E34OE
open E34FloorAbove716

/-! ============================================================================
    SECTION 1: Finite List Sums (Nat & Int) and Basic Helpers
    ============================================================================ -/

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumNat xs f

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumInt xs f

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl
theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := rfl

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl
theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := rfl

theorem sumNat_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
  induction l1 with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih, Int.add_assoc]

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, ih]; omega

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, List.length_cons, ih, Nat.succ_mul]; omega

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.length_cons, ih, Int.natCast_add, Int.add_mul]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]; omega

theorem sumNat_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat l (fun x => c * f x) = c * sumNat l f := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat l (fun x => f x * c) = sumNat l f * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [sumInt, ih, Int.mul_add]

theorem sumNat_cast_eq_sumInt {α : Type} (l : List α) (f : α → Nat) :
    (sumNat l f : Int) = sumInt l (fun x => (f x : Int)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, sumInt, Int.natCast_add, ih]

theorem sumNat_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumInt_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumInt]
    exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumNat_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumInt_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumInt, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumNat_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumNat la (fun a => sumNat lb (fun b => f a b)) =
      sumNat lb (fun b => sumNat la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumNat]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [sumNat, Nat.zero_add]; exact ihb
  | cons a as iha =>
    simp only [sumNat, iha, ← sumNat_add]

theorem sumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt la (fun a => sumInt lb (fun b => f a b)) =
      sumInt lb (fun b => sumInt la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [sumInt]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [sumInt, Int.zero_add]; exact ihb
  | cons a as iha =>
    simp only [sumInt, iha, ← sumInt_add]

theorem sumNat_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumNat (l.map g) f = sumNat l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumNat, ih]

theorem sumNat_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumNat (l.flatMap g) f = sumNat l (fun x => sumNat (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sumNat_append, sumNat, ih]

theorem sumNat_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    sumNat l1 f = sumNat l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sumNat, ih]
  | swap x y l => simp only [sumNat]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumL_eq_sumNat (l : List Nat) : sumL l = sumNat l id := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumL, sumNat, ih]

theorem sumL_append (l1 l2 : List Nat) : sumL (l1 ++ l2) = sumL l1 + sumL l2 := by
  rw [sumL_eq_sumNat, sumL_eq_sumNat, sumL_eq_sumNat, sumNat_append]

theorem sumL_perm {l1 l2 : List Nat} (hp : l1.Perm l2) : sumL l1 = sumL l2 := by
  rw [sumL_eq_sumNat, sumL_eq_sumNat]
  exact sumNat_perm hp id

theorem sumL_flatten (ll : List (List Nat)) : sumL ll.flatten = sumNat ll sumL := by
  induction ll with
  | nil => rfl
  | cons xs xss ih => simp [sumL_append, sumNat, ih]

theorem sumNat_mem_le {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ sumNat l f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumNat]
    cases hx with
    | head => omega
    | tail _ hmem => have := ih hmem; omega

theorem exists_ge_avg_int {α : Type} (l : List α) (f : α → Int) (hne : l ≠ []) :
    ∃ x ∈ l, sumInt l f ≤ (l.length : Int) * f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, by simp, ?_⟩
      simp only [sumInt, List.length_cons, List.length_nil]
      have h1 : ((0 + 1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.one_mul]; omega
    | cons b bs =>
      obtain ⟨y, hy, hyle⟩ := ih (by simp)
      by_cases hcmp : f a ≤ f y
      · refine ⟨y, by simp [hy], ?_⟩
        simp only [sumInt, List.length_cons, Int.natCast_add, Int.add_mul] at hyle ⊢
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h1, Int.one_mul]; omega
      · refine ⟨a, by simp, ?_⟩
        have hfa : f y ≤ f a := by omega
        have hlen : (0 : Int) ≤ (((b :: bs).length : Nat) : Int) := Int.natCast_nonneg _
        have hmul : (((b :: bs).length : Nat) : Int) * f y ≤ (((b :: bs).length : Nat) : Int) * f a :=
          Int.mul_le_mul_of_nonneg_left hfa hlen
        have hstep : sumInt (b :: bs) f ≤ (((b :: bs).length : Nat) : Int) * f a :=
          Int.le_trans hyle hmul
        simp only [sumInt, List.length_cons, Int.natCast_add, Int.add_mul]
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h1, Int.one_mul]
        simp only [sumInt, List.length_cons, Int.natCast_add, Int.add_mul] at hstep
        rw [h1, Int.one_mul] at hstep
        omega

theorem sumNat_filter_eq_count {α : Type} (l : List α) (p : α → Bool) :
    sumNat l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, List.filter_cons]
    cases p x <;> simp [ih] <;> omega

theorem range'_succ_end (s len : Nat) :
    List.range' s (len + 1) = List.range' s len ++ [s + len] := by
  induction len generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    rw [List.range', ih (s + 1)]
    have h : s + 1 + k = s + (k + 1) := by omega
    rw [h]; rfl

theorem mem_range'_iff (s len x : Nat) : x ∈ List.range' s len ↔ s ≤ x ∧ x < s + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hxn, hnd⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact ih hnd
    · refine List.nodup_cons.mpr ⟨?_, ih hnd⟩
      intro hm; exact hxn (List.mem_filter.mp hm).1

theorem range_succ_end (n : Nat) : List.range (n + 1) = List.range n ++ [n] :=
  List.range_succ

theorem sumNat_range_id (n : Nat) : 2 * sumNat (List.range n) id = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
    simp only [id, Nat.add_zero]
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : 2 * (sumNat (List.range (m + 1)) id + (m + 1)) =
                2 * sumNat (List.range (m + 1)) id + 2 * (m + 1) := by omega
      rw [h1, ih]
      simp only [Nat.add_sub_cancel]
      have h2 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        rw [Nat.mul_comm (m + 1 + 1) (m + 1), Nat.mul_add (m + 1) (m + 1) 1,
            Nat.mul_add (m + 1) m 1, Nat.mul_one, Nat.mul_comm 2 (m + 1)]
        omega
      omega

theorem sumNat_range'_one_id (n : Nat) : 2 * sumNat (List.range' 1 n) id = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ_end, sumNat_append, sumNat_cons, sumNat_nil]
    simp only [id, Nat.add_zero]
    have h1 : 2 * (sumNat (List.range' 1 k) id + (1 + k)) =
              2 * sumNat (List.range' 1 k) id + 2 * (k + 1) := by omega
    rw [h1, ih]
    have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add (k + 1) (k + 1) 1, Nat.mul_one, Nat.add_mul k 1 (k + 1), Nat.one_mul]
      omega
    omega

theorem sumNat_range_sub (n : Nat) :
    2 * sumNat (List.range (n + 1)) (fun t => n - t) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
    simp only [Nat.sub_self, Nat.add_zero]
    have hstep : sumNat (List.range (k + 1)) (fun t => k + 1 - t) =
        sumNat (List.range (k + 1)) (fun t => (k - t) + 1) := by
      apply sumNat_congr
      intro t ht
      have ht' : t < k + 1 := List.mem_range.mp ht
      omega
    rw [hstep, sumNat_add, sumNat_const, List.length_range]
    have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add (k + 1) (k + 1) 1, Nat.mul_one, Nat.add_mul k 1 (k + 1), Nat.one_mul]
      omega
    have hmul : 2 * (sumNat (List.range (k + 1)) (fun t => k - t) + (k + 1) * 1) =
        2 * sumNat (List.range (k + 1)) (fun t => k - t) + 2 * (k + 1) := by omega
    rw [hmul, ih]; omega


/-! ============================================================================
    SECTION 2: Discrete Linear Certificates, Soundness & Secant Domination
    ============================================================================ -/

/-- Exact multiplicity `r_π(d)` of integer `d` among all contiguous run sums of `π` on `[0, n)`. -/
def runMult (n : Nat) (π : Nat → Nat) (d : Nat) : Nat :=
  ((allConsecSums n π).filter (· == d)).length

/-- A discrete linear certificate `(D, α, β)` valid for all sums `d ∈ [1, n(n+1)/2]` and
    all multiplicities `k ∈ [0, n]`. Allows arbitrary micro-oscillating, non-monotone,
    non-PSD weights `α(d), β(d) ∈ ℤ`. -/
structure LinearCert (n : Nat) where
  D : Nat
  hD : 0 < D
  α : Nat → Int
  β : Nat → Int
  valid : ∀ d k, 1 ≤ d → d ≤ n * (n + 1) / 2 → k ≤ n →
    (if 1 ≤ k then (D : Int) else 0) ≤ α d + β d * (k : Int)

/-- Evaluation `U(π) = ∑_{d=1}^{n(n+1)/2} (α(d) + β(d) · r_π(d))`. -/
def certEval (n : Nat) (C : LinearCert n) (π : Nat → Nat) : Int :=
  sumInt (List.range' 1 (n * (n + 1) / 2)) (fun d => C.α d + C.β d * (runMult n π d : Int))

theorem runMult_pos_iff (n : Nat) (π : Nat → Nat) (d : Nat) :
    0 < runMult n π d ↔ d ∈ allConsecSums n π := by
  unfold runMult
  constructor
  · intro h
    cases hfilt : (allConsecSums n π).filter (· == d) with
    | nil => simp [hfilt] at h
    | cons x xs =>
      have hx : x ∈ (allConsecSums n π).filter (· == d) := by rw [hfilt]; exact List.Mem.head _
      have ⟨hmem, heq⟩ := List.mem_filter.mp hx
      have hxd : x = d := beq_iff_eq.mp heq
      rwa [← hxd]
  · intro h
    have hmem : d ∈ (allConsecSums n π).filter (· == d) :=
      List.mem_filter.mpr ⟨h, beq_iff_eq.mpr rfl⟩
    cases hfilt : (allConsecSums n π).filter (· == d) with
    | nil => rw [hfilt] at hmem; cases hmem
    | cons _ _ => exact Nat.succ_pos _

private theorem rangeSum_strict_mono (π : Nat → Nat) (n : Nat) (hpos : ∀ i < n, 0 < π i)
    (i d1 d2 : Nat) (hd12 : d1 < d2) (hd2 : i + d2 < n) :
    segSum π i (i + d1) < segSum π i (i + d2) := by
  unfold segSum
  have he1 : i + d1 + 1 - i = d1 + 1 := by omega
  have he2 : i + d2 + 1 - i = (d1 + 1) + (d2 - d1) := by omega
  rw [he1, he2, rangeSum_add π i (d1 + 1) (d2 - d1)]
  have hgt : 0 < rangeSum π (i + (d1 + 1)) (d2 - d1) := by
    have hk : d2 - d1 = (d2 - d1 - 1) + 1 := by omega
    rw [hk, rangeSum]
    have hp := hpos (i + (d1 + 1) + (d2 - d1 - 1)) (by omega)
    omega
  omega

private theorem filter_map_le_one_of_inj {α β : Type} [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) (y : β)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) :
    ((l.map f).filter (· == y)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hinj' : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b :=
      fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb)
    simp only [List.map_cons, List.filter_cons]
    by_cases hxy : f x = y
    · have hbeq : (f x == y) = true := beq_iff_eq.mpr hxy
      rw [hbeq]
      have hzero : ((xs.map f).filter (· == y)).length = 0 := by
        cases hf : (xs.map f).filter (· == y) with
        | nil => rfl
        | cons z zs =>
          have hz : z ∈ (xs.map f).filter (· == y) := by rw [hf]; exact List.Mem.head _
          have ⟨hzm, hzy⟩ := List.mem_filter.mp hz
          obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hzm
          have hfxa : f x = f a := by rw [hxy, ← beq_iff_eq.mp hzy, hfa]
          have hxa : x = a := hinj x (List.Mem.head _) a (List.Mem.tail _ ha) hfxa
          exact absurd (hxa ▸ ha) hxnot
      simp [hzero]
    · have hbeq : (f x == y) = false := beq_false_of_ne hxy
      rw [hbeq]
      exact ih hinj' hnd'

private theorem filter_flatMap_length {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    ((l.flatMap g).filter p).length = sumNat l (fun x => ((g x).filter p).length) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, List.length_append, sumNat, ih]

private theorem nodup_range' (s len : Nat) : (List.range' s len).Nodup := by
  induction len generalizing s with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range']
    refine List.nodup_cons.mpr ⟨?_, ih (s + 1)⟩
    intro hmem
    have := (mem_range'_iff (s + 1) k s).mp hmem
    omega

private theorem range_eq_range' (n : Nat) : List.range n = List.range' 0 n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, range'_succ_end, ih]; simp

private theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  rw [range_eq_range']; exact nodup_range' 0 n

/-- Every strictly positive sequence has multiplicity `r_π(d) ≤ n` for every `d`
    (at most one right endpoint per left endpoint `u < n`). -/
theorem runMult_le_n (n : Nat) (π : Nat → Nat) (hpos : ∀ i < n, 0 < π i) (d : Nat) :
    runMult n π d ≤ n := by
  unfold runMult allConsecSums
  rw [filter_flatMap_length]
  have hle : sumNat (List.range n)
      (fun u => (((List.range (n - u)).map fun k => segSum π u (u + k)).filter (· == d)).length) ≤
      sumNat (List.range n) (fun _ => 1) := by
    apply sumNat_le
    intro u hu
    have hu_lt : u < n := List.mem_range.mp hu
    apply filter_map_le_one_of_inj _ _ _ _ (nodup_range (n - u))
    intro a ha b hb hab
    have ha' : a < n - u := List.mem_range.mp ha
    have hb' : b < n - u := List.mem_range.mp hb
    by_cases hlt : a < b
    · have := rangeSum_strict_mono π n hpos u a b hlt (by omega); omega
    · by_cases hgt : b < a
      · have := rangeSum_strict_mono π n hpos u b a hgt (by omega); omega
      · omega
  rw [sumNat_const, List.length_range, Nat.mul_one] at hle
  exact hle

theorem perm_pos (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) : ∀ i < n, 0 < π i :=
  fun i hi => (hp.1 i hi).1

theorem perm_total_sum (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    rangeSum π 0 n = n * (n + 1) / 2 := by
  have hperm : ((List.range n).map π).Perm (List.range' 1 n) := by
    have hnd1 : ((List.range n).map π).Nodup := by
      have hsub : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) → (l.map π).Nodup := by
        intro l hnd hlt
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun y hy => hlt y (List.Mem.tail _ hy))⟩
          intro hmem
          obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hmem
          have hxy := hp.2.1 y x (hlt y (List.Mem.tail _ hy)) (hlt x (List.Mem.head _)) hyeq
          exact hxn (hxy ▸ hy)
      exact hsub (List.range n) (nodup_range n) (fun x hx => List.mem_range.mp hx)
    have hnd2 : (List.range' 1 n).Nodup := nodup_range' 1 n
    have hiff : ∀ v, v ∈ (List.range n).map π ↔ v ∈ List.range' 1 n := by
      intro v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hb := hp.1 i (List.mem_range.mp hi)
        exact (mem_range'_iff 1 n (π i)).mpr ⟨hb.1, by omega⟩
      · intro hv
        have hv' := (mem_range'_iff 1 n v).mp hv
        obtain ⟨i, hi, hpi⟩ := hp.2.2 v hv'.1 (by omega)
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hpi⟩
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff
  have hsum_eq : sumNat ((List.range n).map π) id = sumNat (List.range' 1 n) id :=
    sumNat_perm hperm id
  have hr : rangeSum π 0 n = sumNat ((List.range n).map π) id := by
    rw [sumNat_map]
    clear hperm hsum_eq hp
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
      simp only [id, Nat.add_zero] at ih ⊢
      have h1 : rangeSum π 0 (k + 1) = rangeSum π 0 k + π k := by
        rw [rangeSum]; simp
      rw [h1, ih]
  rw [hr, hsum_eq]
  have h2eq := sumNat_range'_one_id n
  omega

theorem allConsecSums_range_bounds (n : Nat) (π : Nat → Nat) (hpos : ∀ i < n, 0 < π i)
    (d : Nat) (hd : d ∈ allConsecSums n π) :
    1 ≤ d ∧ d ≤ rangeSum π 0 n := by
  unfold allConsecSums at hd
  obtain ⟨u, hu, hd2⟩ := List.mem_flatMap.mp hd
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd2
  have hu' : u < n := List.mem_range.mp hu
  have hk' : k < n - u := List.mem_range.mp hk
  have h1 : 1 ≤ segSum π u (u + k) := by
    unfold segSum
    have he : u + k + 1 - u = k + 1 := by omega
    rw [he, rangeSum]
    have hp := hpos (u + k) (by omega)
    omega
  have h2 : segSum π u (u + k) ≤ rangeSum π 0 n := by
    have hs := seg_eq π u k
    have hm := pre_mono π (u + (k + 1)) (n - (u + (k + 1)))
    have hn : u + (k + 1) + (n - (u + (k + 1))) = n := by omega
    rw [hn] at hm
    omega
  exact ⟨h1, h2⟩

theorem distinctSumCount_eq_sum_indicator (n T : Nat) (π : Nat → Nat)
    (hpos : ∀ i < n, 0 < π i) (hT : rangeSum π 0 n ≤ T) :
    distinctSumCount n π =
      sumNat (List.range' 1 T) (fun d => if 1 ≤ runMult n π d then 1 else 0) := by
  have hsum : sumNat (List.range' 1 T) (fun d => if 1 ≤ runMult n π d then 1 else 0) =
      ((List.range' 1 T).filter (fun d => decide (1 ≤ runMult n π d))).length := by
    rw [← sumNat_filter_eq_count]
    apply sumNat_congr
    intro d _
    by_cases h : 1 ≤ runMult n π d <;> simp [h]
  rw [hsum]
  unfold distinctSumCount
  have hnd1 : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hnd2 : ((List.range' 1 T).filter (fun d => decide (1 ≤ runMult n π d))).Nodup :=
    nodup_filter _ _ (nodup_range' 1 T)
  have hperm : (allConsecSums n π).eraseDups.Perm
      ((List.range' 1 T).filter (fun d => decide (1 ≤ runMult n π d))) := by
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun d => ?_)
    rw [List.mem_eraseDups, List.mem_filter, mem_range'_iff, decide_eq_true_iff]
    constructor
    · intro hd
      have hb := allConsecSums_range_bounds n π hpos d hd
      have hpos_m := (runMult_pos_iff n π d).mpr hd
      exact ⟨⟨hb.1, by omega⟩, hpos_m⟩
    · intro ⟨_, hpos_m⟩
      exact (runMult_pos_iff n π d).mp hpos_m
  exact hperm.length_eq

/-- **Theorem 2.1 (Soundness of any discrete linear certificate):**
    For every permutation `π` of `{1, …, n}` and every valid discrete linear certificate `C`,
    `D · distinctSumCount n π ≤ U(π)`. -/
theorem linearCert_sound (n : Nat) (C : LinearCert n) (π : Nat → Nat) (hp : IsPerm n π) :
    (C.D : Int) * (distinctSumCount n π : Int) ≤ certEval n C π := by
  have hpos := perm_pos n π hp
  have htot := perm_total_sum n π hp
  have hds := distinctSumCount_eq_sum_indicator n (n * (n + 1) / 2) π hpos (Nat.le_of_eq htot)
  rw [hds, sumNat_cast_eq_sumInt, ← sumInt_mul_left]
  unfold certEval
  apply sumInt_le
  intro d hd
  have hd' := (mem_range'_iff 1 (n * (n + 1) / 2) d).mp hd
  have hrm := runMult_le_n n π hpos d
  have hval := C.valid d (runMult n π d) hd'.1 (by omega) hrm
  by_cases h1 : 1 ≤ runMult n π d
  · simp only [h1, ite_true] at hval ⊢
    have hcast : ((1 : Nat) : Int) = 1 := rfl
    rw [hcast, Int.mul_one]; exact hval
  · simp only [h1, ite_false] at hval ⊢
    have hcast : ((0 : Nat) : Int) = 0 := rfl
    rw [hcast, Int.mul_zero]; exact hval

/-- **Theorem 2.2 (Exact Rational Secant Domination):**
    For every valid discrete linear certificate `C`, every `1 ≤ d ≤ n(n+1)/2`, every `q > 0`,
    and every `p ≤ q · n`,
      `D · min(q, p) ≤ q · α(d) + p · β(d)`.
    Follows purely from validity at `k = 0, 1, n` by exact integer linear interpolation. -/
theorem linearCert_secant_dom (n : Nat) (C : LinearCert n) (d q p : Nat)
    (hd1 : 1 ≤ d) (hd2 : d ≤ n * (n + 1) / 2) (_hq : 0 < q) (hp : p ≤ q * n) :
    (C.D : Int) * (Nat.min q p : Int) ≤ (q : Int) * C.α d + (p : Int) * C.β d := by
  by_cases hpq : p ≤ q
  · have hmin : Nat.min q p = p := Nat.min_eq_right hpq
    rw [hmin]
    cases n with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0
      have h0 := C.valid d 0 hd1 hd2 (Nat.le_refl 0)
      simp only [Nat.not_le.mpr (Nat.zero_lt_one), ite_false] at h0
      have hcast0 : ((0 : Nat) : Int) = 0 := rfl
      rw [hcast0, Int.mul_zero, Int.add_zero] at h0
      rw [hcast0, Int.mul_zero, Int.zero_mul, Int.add_zero]
      exact Int.mul_nonneg (Int.natCast_nonneg q) h0
    | succ m =>
      have h0 := C.valid d 0 hd1 hd2 (Nat.zero_le _)
      have h1 := C.valid d 1 hd1 hd2 (Nat.succ_le_succ (Nat.zero_le _))
      have h0' : (0 : Int) ≤ C.α d := by
        simp only [Nat.not_le.mpr (Nat.zero_lt_one), ite_false] at h0
        have hc0 : ((0 : Nat) : Int) = 0 := rfl
        rw [hc0, Int.mul_zero, Int.add_zero] at h0; exact h0
      have h1' : (C.D : Int) ≤ C.α d + C.β d := by
        simp only [Nat.le_refl 1, ite_true] at h1
        have hc1 : ((1 : Nat) : Int) = 1 := rfl
        rw [hc1, Int.mul_one] at h1; exact h1
      have hqp : (0 : Int) ≤ ((q - p : Nat) : Int) := Int.natCast_nonneg _
      have hp_nn : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg _
      have ha : (0 : Int) ≤ ((q - p : Nat) : Int) * C.α d := Int.mul_nonneg hqp h0'
      have hb : (p : Int) * (C.D : Int) ≤ (p : Int) * (C.α d + C.β d) :=
        Int.mul_le_mul_of_nonneg_left h1' hp_nn
      have hq_eq : (q : Int) = ((q - p : Nat) : Int) + (p : Int) := by omega
      rw [hq_eq, Int.add_mul, Int.mul_comm (C.D : Int) (p : Int)]
      rw [Int.mul_add] at hb
      omega
  · have hqp : q < p := Nat.lt_of_not_le hpq
    have hmin : Nat.min q p = q := Nat.min_eq_left (Nat.le_of_lt hqp)
    rw [hmin]
    have hn2 : 2 ≤ n := by
      by_cases h1 : n ≤ 1
      · have : q * n ≤ q := by
          cases n with
          | zero => simp
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        omega
      · omega
    have h1 := C.valid d 1 hd1 hd2 (by omega)
    have hn := C.valid d n hd1 hd2 (Nat.le_refl n)
    have h1' : (C.D : Int) ≤ C.α d + C.β d := by
      simp only [Nat.le_refl 1, ite_true] at h1
      have hc1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hc1, Int.mul_one] at h1; exact h1
    have hn' : (C.D : Int) ≤ C.α d + C.β d * (n : Int) := by
      have h1n : 1 ≤ n := by omega
      simp only [h1n, ite_true] at hn; exact hn
    have hw1_nn : (0 : Int) ≤ ((q * n - p : Nat) : Int) := Int.natCast_nonneg _
    have hw2_nn : (0 : Int) ≤ ((p - q : Nat) : Int) := Int.natCast_nonneg _
    have hm1 := Int.mul_le_mul_of_nonneg_left h1' hw1_nn
    have hm2 := Int.mul_le_mul_of_nonneg_left hn' hw2_nn
    have hsum : (((q * n - p : Nat) : Int) + ((p - q : Nat) : Int)) * (C.D : Int) ≤
        ((q * n - p : Nat) : Int) * (C.α d + C.β d) +
        ((p - q : Nat) : Int) * (C.α d + C.β d * (n : Int)) := by
      rw [Int.add_mul]; exact Int.add_le_add hm1 hm2
    have hcoef_a : ((q * n - p : Nat) : Int) + ((p - q : Nat) : Int) =
        ((n - 1 : Nat) : Int) * (q : Int) := by
      have heq : (q * n - p) + (p - q) = (n - 1) * q := by
        have hqle : q ≤ q * n := by
          have : q * 1 ≤ q * n := Nat.mul_le_mul_left q (by omega)
          omega
        have hsub : q * n - q = (n - 1) * q := by
          have h1 : q * (n - 1) = q * n - q := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          rw [Nat.mul_comm] at h1; exact h1.symm
        omega
      rw [← Int.natCast_add, heq, Int.natCast_mul]
    have hcoef_b : ((q * n - p : Nat) : Int) + ((p - q : Nat) : Int) * (n : Int) =
        ((n - 1 : Nat) : Int) * (p : Int) := by
      have heq : (q * n - p) + (p - q) * n = (n - 1) * p := by
        have hsub : p * n - q * n = (p - q) * n := (Nat.sub_mul p q n).symm
        have h1 : q * n ≤ p * n := Nat.mul_le_mul_right n (Nat.le_of_lt hqp)
        have h2 : p ≤ p * n := by
          have : p * 1 ≤ p * n := Nat.mul_le_mul_left p (by omega); omega
        have h3 : (n - 1) * p = p * n - p := by
          rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rw [← Int.natCast_mul, ← Int.natCast_add, heq, Int.natCast_mul]
    have hrhs : ((q * n - p : Nat) : Int) * (C.α d + C.β d) +
        ((p - q : Nat) : Int) * (C.α d + C.β d * (n : Int)) =
        ((n - 1 : Nat) : Int) * ((q : Int) * C.α d + (p : Int) * C.β d) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      have ha : ((q * n - p : Nat) : Int) * C.α d + ((p - q : Nat) : Int) * C.α d =
          ((n - 1 : Nat) : Int) * ((q : Int) * C.α d) := by
        rw [← Int.add_mul, hcoef_a, Int.mul_assoc]
      have hb : ((q * n - p : Nat) : Int) * C.β d + ((p - q : Nat) : Int) * (C.β d * (n : Int)) =
          ((n - 1 : Nat) : Int) * ((p : Int) * C.β d) := by
        have hcomm : ((p - q : Nat) : Int) * (C.β d * (n : Int)) =
            (((p - q : Nat) : Int) * (n : Int)) * C.β d := by
          rw [Int.mul_comm (C.β d) (n : Int), ← Int.mul_assoc]
        rw [hcomm, ← Int.add_mul, hcoef_b, Int.mul_assoc]
      omega
    have hlhs : (((q * n - p : Nat) : Int) + ((p - q : Nat) : Int)) * (C.D : Int) =
        ((n - 1 : Nat) : Int) * ((C.D : Int) * (q : Int)) := by
      rw [hcoef_a, Int.mul_assoc, Int.mul_comm (q : Int) (C.D : Int)]
    rw [hlhs, hrhs] at hsum
    have hpos_nm1 : (0 : Int) < ((n - 1 : Nat) : Int) := by
      have : 0 < n - 1 := by omega
      exact Int.natCast_pos.mpr this
    exact Int.le_of_mul_le_mul_left hsum hpos_nm1

/-! ============================================================================
    SECTION 3: Symbolic Independent Product Averages (`sumCube`)
    ============================================================================ -/

/-- Exact sum of `f δ` over all `δ ∈ {0, …, W - 1}^k` (symbolic, no `W^k` list built). -/
def sumCubeInt (W : Nat) : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | k + 1, f => sumInt (List.range W) (fun a => sumCubeInt W k (fun rest => f (a :: rest)))

def sumCubeNat (W : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | k + 1, f => sumNat (List.range W) (fun a => sumCubeNat W k (fun rest => f (a :: rest)))

def InCube (W k : Nat) (δ : List Nat) : Prop :=
  δ.length = k ∧ ∀ x ∈ δ, x < W

theorem sumCubeNat_cast (W k : Nat) (f : List Nat → Nat) :
    (sumCubeNat W k f : Int) = sumCubeInt W k (fun δ => (f δ : Int)) := by
  induction k generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [sumCubeNat, sumCubeInt, sumNat_cast_eq_sumInt]
    apply sumInt_congr
    intro a _
    exact ih (fun rest => f (a :: rest))

theorem sumCubeInt_add (W k : Nat) (f g : List Nat → Int) :
    sumCubeInt W k (fun δ => f δ + g δ) = sumCubeInt W k f + sumCubeInt W k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [sumCubeInt, ← sumInt_add]
    apply sumInt_congr
    intro a _
    exact ih (fun rest => f (a :: rest)) (fun rest => g (a :: rest))

theorem sumCubeNat_add (W k : Nat) (f g : List Nat → Nat) :
    sumCubeNat W k (fun δ => f δ + g δ) = sumCubeNat W k f + sumCubeNat W k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [sumCubeNat, ← sumNat_add]
    apply sumNat_congr
    intro a _
    exact ih (fun rest => f (a :: rest)) (fun rest => g (a :: rest))

theorem sumCubeInt_mul_left (W k : Nat) (c : Int) (f : List Nat → Int) :
    sumCubeInt W k (fun δ => c * f δ) = c * sumCubeInt W k f := by
  induction k generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [sumCubeInt, ← sumInt_mul_left]
    apply sumInt_congr
    intro a _
    exact ih (fun rest => f (a :: rest))

theorem sumCubeInt_const (W k : Nat) (c : Int) :
    sumCubeInt W k (fun _ => c) = ((W ^ k : Nat) : Int) * c := by
  induction k with
  | zero =>
    simp only [sumCubeInt, Nat.pow_zero]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]
  | succ m ih =>
    simp only [sumCubeInt, ih, sumInt_const, List.length_range, Nat.pow_succ, Int.natCast_mul]
    rw [← Int.mul_assoc, Int.mul_comm (W : Int) ((W ^ m : Nat) : Int)]

theorem sumCubeNat_const (W k : Nat) (c : Nat) :
    sumCubeNat W k (fun _ => c) = W ^ k * c := by
  induction k with
  | zero => simp [sumCubeNat]
  | succ m ih =>
    simp only [sumCubeNat, ih, sumNat_const, List.length_range, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm W (W ^ m)]

theorem sumCubeInt_sumInt {α : Type} (W k : Nat) (l : List α) (f : α → List Nat → Int) :
    sumCubeInt W k (fun δ => sumInt l (fun x => f x δ)) =
      sumInt l (fun x => sumCubeInt W k (f x)) := by
  induction l with
  | nil =>
    simp only [sumInt]
    have h := sumCubeInt_const W k 0
    rw [Int.mul_zero] at h; exact h
  | cons x xs ih =>
    simp only [sumInt, sumCubeInt_add, ih]

theorem sumCubeNat_sumNat {α : Type} (W k : Nat) (l : List α) (f : α → List Nat → Nat) :
    sumCubeNat W k (fun δ => sumNat l (fun x => f x δ)) =
      sumNat l (fun x => sumCubeNat W k (f x)) := by
  induction l with
  | nil =>
    simp only [sumNat]
    have h := sumCubeNat_const W k 0
    rw [Nat.mul_zero] at h; exact h
  | cons x xs ih =>
    simp only [sumNat, sumCubeNat_add, ih]

theorem sumCubeNat_le (W k : Nat) (f g : List Nat → Nat)
    (h : ∀ δ, InCube W k δ → f δ ≤ g δ) :
    sumCubeNat W k f ≤ sumCubeNat W k g := by
  induction k generalizing f g with
  | zero =>
    exact h [] ⟨rfl, fun _ hm => nomatch hm⟩
  | succ m ih =>
    simp only [sumCubeNat]
    apply sumNat_le
    intro a ha
    have ha_lt : a < W := List.mem_range.mp ha
    apply ih
    intro rest ⟨hlen, hmem⟩
    refine h (a :: rest) ⟨by simp [hlen], fun x hx => ?_⟩
    cases hx with
    | head => exact ha_lt
    | tail _ ht => exact hmem x ht

theorem exists_ge_avgCube (W k : Nat) (hW : 0 < W) (f : List Nat → Int) :
    ∃ δ, InCube W k δ ∧ sumCubeInt W k f ≤ ((W ^ k : Nat) : Int) * f δ := by
  induction k generalizing f with
  | zero =>
    refine ⟨[], ⟨rfl, fun _ h => nomatch h⟩, ?_⟩
    simp only [sumCubeInt, Nat.pow_zero]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]; exact Int.le_refl _
  | succ m ih =>
    have hne : List.range W ≠ [] := by
      cases W with
      | zero => omega
      | succ W' => simp [List.range_succ]
    obtain ⟨a, ha, hale⟩ := exists_ge_avg_int (List.range W)
      (fun a => sumCubeInt W m (fun rest => f (a :: rest))) hne
    have ha_lt : a < W := List.mem_range.mp ha
    obtain ⟨rest, ⟨hlen, hmem⟩, hrest⟩ := ih (fun rest => f (a :: rest))
    refine ⟨a :: rest, ⟨by simp [hlen], fun x hx => ?_⟩, ?_⟩
    · cases hx with
      | head => exact ha_lt
      | tail _ ht => exact hmem x ht
    · simp only [sumCubeInt]
      rw [List.length_range] at hale
      have hmul : (W : Int) * sumCubeInt W m (fun rest => f (a :: rest)) ≤
          (W : Int) * (((W ^ m : Nat) : Int) * f (a :: rest)) :=
        Int.mul_le_mul_of_nonneg_left hrest (Int.natCast_nonneg W)
      have hpow : ((W ^ (m + 1) : Nat) : Int) * f (a :: rest) =
          (W : Int) * (((W ^ m : Nat) : Int) * f (a :: rest)) := by
        rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm ((W ^ m : Nat) : Int) (W : Int), Int.mul_assoc]
      rw [hpow]
      exact Int.le_trans hale hmul

theorem sumCubeNat_one (W k u : Nat) (hu : u < k) (h : Nat → Nat) :
    sumCubeNat W k (fun δ => h (δ.getD u 0)) =
      W ^ (k - 1) * sumNat (List.range W) h := by
  induction k generalizing u with
  | zero => omega
  | succ m ih =>
    cases u with
    | zero =>
      simp only [sumCubeNat, List.getD_cons_zero, Nat.add_sub_cancel]
      have hinner : ∀ a : Nat, sumCubeNat W m (fun _ => h a) = W ^ m * h a :=
        fun a => sumCubeNat_const W m (h a)
      simp only [hinner, sumNat_mul_left]
    | succ u' =>
      have hu' : u' < m := by omega
      simp only [sumCubeNat, List.getD_cons_succ, sumNat_const, List.length_range]
      rw [ih u' hu']
      have heq : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [heq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm W (W ^ (m - 1))]

/-- Exact marginal of ANY two distinct coordinates `u < v < k` in the independent cube `{0..W-1}^k`. -/
theorem sumCubeNat_pair (W k u v : Nat) (huv : u < v) (hv : v < k) (h : Nat → Nat → Nat) :
    sumCubeNat W k (fun δ => h (δ.getD u 0) (δ.getD v 0)) =
      W ^ (k - 2) * sumNat (List.range W) (fun a => sumNat (List.range W) (fun b => h a b)) := by
  induction k generalizing u v with
  | zero => omega
  | succ m ih =>
    cases u with
    | zero =>
      cases v with
      | zero => omega
      | succ v' =>
        have hv' : v' < m := by omega
        simp only [sumCubeNat, List.getD_cons_zero, List.getD_cons_succ]
        have hinner : ∀ a : Nat, sumCubeNat W m (fun rest => h a (rest.getD v' 0)) =
            W ^ (m - 1) * sumNat (List.range W) (fun b => h a b) :=
          fun a => sumCubeNat_one W m v' hv' (h a)
        simp only [hinner, sumNat_mul_left]
        have heq : m + 1 - 2 = m - 1 := by omega
        rw [heq]
    | succ u' =>
      cases v with
      | zero => omega
      | succ v' =>
        have huv' : u' < v' := by omega
        have hv' : v' < m := by omega
        simp only [sumCubeNat, List.getD_cons_succ, sumNat_const, List.length_range]
        rw [ih u' v' huv' hv']
        have heq : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [heq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm W (W ^ (m - 2))]

/-- **Master Cube-Averaging Lower Bound for Linear Certificates:**
    Given ANY family `fam : List Nat → (Nat → Nat)` producing a genuine permutation `IsPerm n`
    for every `δ ∈ {0..W-1}^M` (`W > 0`), there exists `δ ∈ {0..W-1}^M` whose permutation `π`
    satisfies `W^M · U(π) ≥ D · ∑_{d=1}^T min(W^M, ∑_δ r_{fam δ}(d))`. -/
theorem linearCert_cube_lower (n W M : Nat) (hW : 0 < W) (C : LinearCert n)
    (fam : List Nat → (Nat → Nat))
    (hperm : ∀ δ, InCube W M δ → IsPerm n (fam δ)) :
    ∃ δ, InCube W M δ ∧
      (C.D : Int) * (sumNat (List.range' 1 (n * (n + 1) / 2))
        (fun d => Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) d))) : Int) ≤
      ((W ^ M : Nat) : Int) * certEval n C (fam δ) := by
  obtain ⟨δ, hδ, hge⟩ := exists_ge_avgCube W M hW (fun δ => certEval n C (fam δ))
  refine ⟨δ, hδ, Int.le_trans ?_ hge⟩
  unfold certEval
  rw [sumCubeInt_sumInt, sumNat_cast_eq_sumInt, ← sumInt_mul_left]
  apply sumInt_le
  intro d hd
  have hd' := (mem_range'_iff 1 (n * (n + 1) / 2) d).mp hd
  rw [sumCubeInt_add, sumCubeInt_const, sumCubeInt_mul_left, ← sumCubeNat_cast,
      Int.mul_comm (C.β d)]
  have hrm_sum : sumCubeNat W M (fun δ => runMult n (fam δ) d) ≤ W ^ M * n := by
    have hle := sumCubeNat_le W M (fun δ => runMult n (fam δ) d) (fun _ => n)
      (fun δ' hδ' => runMult_le_n n (fam δ') (perm_pos n (fam δ') (hperm δ' hδ')) d)
    rwa [sumCubeNat_const] at hle
  have hWM_pos : 0 < W ^ M := Nat.pow_pos hW
  exact linearCert_secant_dom n C d (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) d))
    hd'.1 (by omega) hWM_pos hrm_sum

/-! ============================================================================
    SECTION 4: K-Subdivision of Konieczny's Class P (`checkTop` & `trapT`)
    ============================================================================ -/

def subdivide (K : Nat) (m : List Nat) : List Nat :=
  m.flatMap (List.replicate K)

theorem subdivide_length (K : Nat) (m : List Nat) :
    (subdivide K m).length = K * m.length := by
  induction m with
  | nil => simp [subdivide]
  | cons x xs ih =>
    simp only [subdivide, List.flatMap_cons, List.length_append, List.length_replicate,
               List.length_cons, Nat.mul_succ]
    unfold subdivide at ih
    omega

theorem subdivide_sumL (K : Nat) (m : List Nat) :
    sumL (subdivide K m) = K * sumL m := by
  induction m with
  | nil => simp [subdivide, sumL]
  | cons x xs ih =>
    have hrep : ∀ t, sumL (List.replicate t x) = t * x := by
      intro t; induction t with
      | zero => simp [sumL]
      | succ r ihr => simp [List.replicate_succ, sumL, ihr, Nat.succ_mul]; omega
    simp only [subdivide, List.flatMap_cons, sumL_append, hrep, sumL, Nat.mul_add]
    unfold subdivide at ih
    rw [ih]

theorem subdivide_perm (K : Nat) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    (subdivide K l1).Perm (subdivide K l2) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    simp only [subdivide, List.flatMap_cons]
    exact List.Perm.append_left (List.replicate K x) ih
  | swap x y l =>
    simp only [subdivide, List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ (List.perm_append_comm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: descending list invariant — every element of `t` is `≤ a`. -/
theorem isDesc_cons_le (a : Nat) (t : List Nat) (hd : isDesc (a :: t) = true) :
    ∀ y ∈ t, y ≤ a := by
  induction t generalizing a with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    simp only [isDesc, Bool.and_eq_true, Nat.ble_eq] at hd
    intro y hy
    cases hy with
    | head => exact hd.1
    | tail _ hmem => exact Nat.le_trans (ih b hd.2 y hmem) hd.1

theorem isDesc_tail (a : Nat) (t : List Nat) (hd : isDesc (a :: t) = true) :
    isDesc t = true := by
  cases t with
  | nil => rfl
  | cons b bs =>
    simp only [isDesc, Bool.and_eq_true] at hd
    exact hd.2

theorem isDesc_replicate_append (a : Nat) (K : Nat) (t : List Nat)
    (hle : ∀ y ∈ t, y ≤ a) (ht : isDesc t = true) :
    isDesc (List.replicate K a ++ t) = true := by
  induction K with
  | zero => exact ht
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate r a ++ t with
    | nil => rfl
    | cons b bs =>
      have hba : b ≤ a := by
        have hmem : b ∈ List.replicate r a ++ t := by rw [h]; exact List.Mem.head _
        cases List.mem_append.mp hmem with
        | inl hrep => rw [List.eq_of_mem_replicate hrep]; exact Nat.le_refl a
        | inr htm => exact hle b htm
      simp only [isDesc, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨hba, h ▸ ih⟩

theorem subdivide_isDesc (K : Nat) (s : List Nat) (hd : isDesc s = true) :
    isDesc (subdivide K s) = true := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [subdivide, List.flatMap_cons]
    apply isDesc_replicate_append a K (subdivide K t)
    · intro y hy
      obtain ⟨x, hx, hyr⟩ := List.mem_flatMap.mp hy
      rw [List.eq_of_mem_replicate hyr]
      exact isDesc_cons_le a t hd x hx
    · exact ih (isDesc_tail a t hd)

/-- Core 1-line quadratic convexity identity for `K`-subdivision of `checkTop`. -/
private theorem sq_convex_nat (K t P P' : Nat) (ht : t ≤ K) (hPP : P ≤ P') :
    ((K - t) * P + t * P') * ((K - t) * P + t * P') ≤
      K * ((K - t) * (P * P) + t * (P' * P')) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hPP
  have hK : K = (K - t) + t := (Nat.sub_add_cancel ht).symm
  have hlhs : (K - t) * P + t * (P + d) = K * P + t * d := by
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, ← hK]
  have hsq : (P + d) * (P + d) = P * P + 2 * (P * d) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d P]; omega
  have hrhs : (K - t) * (P * P) + t * ((P + d) * (P + d)) =
      K * (P * P) + 2 * (t * (P * d)) + t * (d * d) := by
    rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_mul, ← hK]
    have h2 : t * (2 * (P * d)) = 2 * (t * (P * d)) := by rw [Nat.mul_left_comm]
    omega
  rw [hlhs, hrhs]
  have hexp : (K * P + t * d) * (K * P + t * d) =
      K * (K * (P * P)) + K * (2 * (t * (P * d))) + t * t * (d * d) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : K * P * (K * P) = K * (K * (P * P)) := by
      rw [Nat.mul_assoc K P (K * P), Nat.mul_left_comm P K P, ← Nat.mul_assoc K P P]
    have h2a : t * d * (K * P) = K * P * (t * d) := Nat.mul_comm _ _
    have h2b : K * P * (t * d) = K * (t * (P * d)) := by
      rw [Nat.mul_assoc K P (t * d), Nat.mul_left_comm P t d]
    have h2c : K * (t * (P * d)) + K * (t * (P * d)) = K * (2 * (t * (P * d))) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : t * d * (t * d) = t * t * (d * d) := by
      rw [Nat.mul_assoc t d (t * d), Nat.mul_left_comm d t d, ← Nat.mul_assoc t t (d * d)]
    rw [h1, h2a, h2b, h3]
    omega
  rw [hexp, Nat.mul_add, Nat.mul_add]
  have htd : t * t * (d * d) ≤ K * (t * (d * d)) := by
    rw [← Nat.mul_assoc K t (d * d)]
    exact Nat.mul_le_mul_right (d * d) (Nat.mul_le_mul_right t ht)
  omega

theorem checkTop_iff_forall (N Q : Nat) (r0 pre0 : Nat) (s : List Nat) :
    checkTop N Q r0 pre0 s = true ↔
      ∀ k, 1 ≤ k → k ≤ s.length →
        N * ((pre0 + sumL (s.take k)) * (pre0 + sumL (s.take k))) ≤ (r0 + k) * (Q * Q) := by
  induction s generalizing r0 pre0 with
  | nil =>
    simp only [checkTop, List.length_nil]
    constructor
    · intro _ k hk1 hk2; omega
    · intro _; trivial
  | cons x xs ih =>
    simp only [checkTop, Bool.and_eq_true, Nat.ble_eq, List.length_cons]
    rw [ih (r0 + 1) (pre0 + x)]
    constructor
    · intro ⟨h1, hrest⟩ k hk1 hk2
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simp only [List.take_succ_cons, List.take_zero, sumL, Nat.add_zero]
          exact h1
        | succ k'' =>
          have := hrest (k'' + 1) (by omega) (by omega)
          simp only [List.take_succ_cons, sumL] at this ⊢
          have ha : pre0 + (x + sumL (xs.take (k'' + 1))) = pre0 + x + sumL (xs.take (k'' + 1)) := by omega
          have hr : r0 + (k'' + 1 + 1) = r0 + 1 + (k'' + 1) := by omega
          rw [ha, hr]; exact this
    · intro hall
      refine ⟨?_, ?_⟩
      · have h := hall 1 (Nat.le_refl 1) (by omega)
        simp only [List.take_succ_cons, List.take_zero, sumL, Nat.add_zero] at h
        exact h
      · intro k hk1 hk2
        have h := hall (k + 1) (by omega) (by omega)
        simp only [List.take_succ_cons, sumL] at h
        have ha : pre0 + (x + sumL (xs.take k)) = pre0 + x + sumL (xs.take k) := by omega
        have hr : r0 + (k + 1) = r0 + 1 + k := by omega
        rw [← ha, ← hr]; exact h

private theorem take_subdivide (K : Nat) (s : List Nat) (q t : Nat) (ht : t ≤ K) (hq : q < s.length) :
    sumL ((subdivide K s).take (K * q + t)) =
      K * sumL (s.take q) + t * s.getD q 0 := by
  induction s generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    have hrep_sum : ∀ r, sumL (List.replicate r x) = r * x := by
      intro r; induction r with
      | zero => simp [sumL]
      | succ r' ihr => simp [List.replicate_succ, sumL, ihr, Nat.succ_mul]; omega
    cases q with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.take_zero, sumL, List.getD_cons_zero]
      simp only [subdivide, List.flatMap_cons, List.take_append]
      rw [List.length_replicate]
      have hsub : t - K = 0 := Nat.sub_eq_zero_of_le ht
      rw [hsub, List.take_zero, List.append_nil, List.take_replicate, Nat.min_eq_left ht, hrep_sum]
    | succ q' =>
      simp only [subdivide, List.flatMap_cons, List.take_append, List.length_replicate]
      have hge : K ≤ K * (q' + 1) + t := by rw [Nat.mul_succ]; omega
      have hsub : K * (q' + 1) + t - K = K * q' + t := by rw [Nat.mul_succ]; omega
      rw [List.take_replicate, Nat.min_eq_right hge, hsub, sumL_append, hrep_sum]
      unfold subdivide at ih
      rw [ih q' (by simp at hq; omega)]
      simp only [List.take_succ_cons, sumL, List.getD_cons_succ, Nat.mul_add]
      omega

private theorem sumL_take_succ (s : List Nat) (q : Nat) (hq : q < s.length) :
    sumL (s.take (q + 1)) = sumL (s.take q) + s.getD q 0 := by
  induction s generalizing q with
  | nil => simp at hq
  | cons a as ih =>
    cases q with
    | zero => simp [sumL]
    | succ q' =>
      simp only [List.take_succ_cons, sumL, List.getD_cons_succ]
      rw [ih q' (by simp at hq; omega)]
      omega

theorem subdivide_checkTop (K N Q : Nat) (hK : 0 < K) (s : List Nat)
    (hlen : s.length = N) (hsum : sumL s = Q)
    (hchk : checkTop N Q 0 0 s = true) :
    checkTop (K * N) (K * Q) 0 0 (subdivide K s) = true := by
  have hall := (checkTop_iff_forall N Q 0 0 s).mp hchk
  rw [checkTop_iff_forall]
  intro r hr1 hr2
  rw [subdivide_length, hlen] at hr2
  simp only [Nat.zero_add]
  by_cases hfull : r = K * N
  · subst hfull
    have htake : (subdivide K s).take (K * N) = subdivide K s := by
      have hl : (subdivide K s).length = K * N := by rw [subdivide_length, hlen]
      rw [← hl]; exact List.take_length
    rw [htake, subdivide_sumL, hsum]
    exact Nat.le_refl _
  · have hr_lt : r < K * N := Nat.lt_of_le_of_ne hr2 hfull
    let q := r / K
    let t := r % K
    have hq_lt : q < N := Nat.div_lt_of_lt_mul hr_lt
    have ht_lt : t < K := Nat.mod_lt r hK
    have hr_eq : r = K * q + t := (Nat.div_add_mod r K).symm
    rw [hr_eq, take_subdivide K s q t (Nat.le_of_lt ht_lt) (hlen.symm ▸ hq_lt)]
    let P := sumL (s.take q)
    let x := s.getD q 0
    have hP1 : sumL (s.take (q + 1)) = P + x := sumL_take_succ s q (hlen.symm ▸ hq_lt)
    have hboundP : N * (P * P) ≤ q * (Q * Q) := by
      by_cases hq0 : q = 0
      · simp [P, hq0, sumL]
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hqle : q ≤ s.length := by rw [hlen]; exact Nat.le_of_lt hq_lt
        have h := hall q hq1 hqle
        simp only [Nat.zero_add] at h; exact h
    have hboundP1 : N * ((P + x) * (P + x)) ≤ (q + 1) * (Q * Q) := by
      have hqle1 : q + 1 ≤ s.length := by rw [hlen]; exact hq_lt
      have h := hall (q + 1) (Nat.succ_pos q) hqle1
      simp only [Nat.zero_add, hP1] at h; exact h
    have hrewrite : K * P + t * x = (K - t) * P + t * (P + x) := by
      have hKt : (K - t) + t = K := Nat.sub_add_cancel (Nat.le_of_lt ht_lt)
      rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, hKt]
    rw [hrewrite]
    have hconv := sq_convex_nat K t P (P + x) (Nat.le_of_lt ht_lt) (Nat.le_add_right P x)
    have hstep1 : K * N * (((K - t) * P + t * (P + x)) * ((K - t) * P + t * (P + x))) ≤
        K * N * (K * ((K - t) * (P * P) + t * ((P + x) * (P + x)))) :=
      Nat.mul_le_mul_left (K * N) hconv
    have hstep2 : N * ((K - t) * (P * P) + t * ((P + x) * (P + x))) ≤
        ((K - t) * q + t * (q + 1)) * (Q * Q) := by
      rw [Nat.mul_add N, Nat.add_mul _ _ (Q * Q)]
      have ha : N * ((K - t) * (P * P)) = (K - t) * (N * (P * P)) := by
        rw [Nat.mul_left_comm]
      have hb : N * (t * ((P + x) * (P + x))) = t * (N * ((P + x) * (P + x))) := by
        rw [Nat.mul_left_comm]
      rw [ha, hb]
      have h1 : (K - t) * (N * (P * P)) ≤ (K - t) * q * (Q * Q) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (K - t) hboundP
      have h2 : t * (N * ((P + x) * (P + x))) ≤ t * (q + 1) * (Q * Q) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left t hboundP1
      exact Nat.add_le_add h1 h2
    have hq_lin : (K - t) * q + t * (q + 1) = K * q + t := by
      have hKt : (K - t) + t = K := Nat.sub_add_cancel (Nat.le_of_lt ht_lt)
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, hKt]
    rw [hq_lin] at hstep2
    have hstep3 : K * N * (K * ((K - t) * (P * P) + t * ((P + x) * (P + x)))) =
        K * K * (N * ((K - t) * (P * P) + t * ((P + x) * (P + x)))) := by
      rw [Nat.mul_assoc K N, Nat.mul_left_comm N K, ← Nat.mul_assoc K K]
    have hstep4 : K * K * ((K * q + t) * (Q * Q)) = (K * q + t) * (K * Q * (K * Q)) := by
      have hKQ : K * Q * (K * Q) = K * K * (Q * Q) := by
        rw [Nat.mul_assoc K Q (K * Q), Nat.mul_left_comm Q K Q, ← Nat.mul_assoc K K]
      rw [hKQ, Nat.mul_left_comm]
    calc K * N * (((K - t) * P + t * (P + x)) * ((K - t) * P + t * (P + x)))
      _ ≤ K * N * (K * ((K - t) * (P * P) + t * ((P + x) * (P + x)))) := hstep1
      _ = K * K * (N * ((K - t) * (P * P) + t * ((P + x) * (P + x)))) := hstep3
      _ ≤ K * K * ((K * q + t) * (Q * Q)) := Nat.mul_le_mul_left (K * K) hstep2
      _ = (K * q + t) * (K * Q * (K * Q)) := hstep4

/-- Any sub-multiset `U` of a descending list `s` has sum `≤ sumL (s.take U.length)`. -/
theorem sumL_subperm_le_take (s : List Nat) (hd : isDesc s = true) :
    ∀ U V : List Nat, (U ++ V).Perm s → sumL U ≤ sumL (s.take U.length) := by
  induction s with
  | nil =>
    intro U V hp
    have hlen : U.length + V.length = 0 := by simpa using hp.length_eq
    have hU : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hU; exact Nat.le_refl 0
  | cons a t ih =>
    intro U V hp
    cases hU : U with
    | nil => simp [sumL]
    | cons x xs =>
      subst hU
      have hmem : a ∈ (x :: xs) ++ V := hp.symm.subset (List.Mem.head _)
      cases List.mem_append.mp hmem with
      | inl haU =>
        have hpermU : (x :: xs).Perm (a :: (x :: xs).erase a) := List.perm_cons_erase haU
        have hlenU : ((x :: xs).erase a).length = xs.length := by
          have := hpermU.length_eq; simp at this; omega
        have hpermRest : ((x :: xs).erase a ++ V).Perm t := by
          have h1 : (a :: ((x :: xs).erase a ++ V)).Perm (a :: t) :=
            (List.Perm.append_right V hpermU).symm.trans hp
          exact (List.perm_cons a).mp h1
        have hsub := ih (isDesc_tail a t hd) ((x :: xs).erase a) V hpermRest
        rw [hlenU] at hsub
        have hsumU : sumL (x :: xs) = a + sumL ((x :: xs).erase a) := by
          have := sumL_perm hpermU; simpa [sumL] using this
        rw [hsumU]
        simp only [List.length_cons, List.take_succ_cons, sumL]
        omega
      | inr haV =>
        have hpermV : V.Perm (a :: V.erase a) := List.perm_cons_erase haV
        have hpermRest : (xs ++ (x :: V.erase a)).Perm t := by
          have h1 : (a :: ((x :: xs) ++ V.erase a)).Perm (a :: t) := by
            have h2 : ((x :: xs) ++ V).Perm ((x :: xs) ++ (a :: V.erase a)) :=
              List.Perm.append_left (x :: xs) hpermV
            have h3 : ((x :: xs) ++ (a :: V.erase a)).Perm (a :: ((x :: xs) ++ V.erase a)) :=
              List.perm_middle
            exact (h2.trans h3).symm.trans hp
          have h2 : ((x :: xs) ++ V.erase a).Perm t := (List.perm_cons a).mp h1
          have h3 : (xs ++ (x :: V.erase a)).Perm ((x :: xs) ++ V.erase a) :=
            List.perm_middle (l₁ := xs) (a := x) (l₂ := V.erase a)
          exact h3.trans h2
        have hx_in_t : x ∈ t :=
          hpermRest.subset (List.mem_append_right xs (List.Mem.head _))
        have hxa : x ≤ a := isDesc_cons_le a t hd x hx_in_t
        have hsub := ih (isDesc_tail a t hd) xs (x :: V.erase a) hpermRest
        simp only [List.length_cons, List.take_succ_cons, sumL]
        omega

/-- Exact dot-product index form: `dot a b = ∑_{j < min |a| |b|} a[j] * b[j]`. -/
theorem dot_eq_sumNat (a b : List Nat) :
    dot a b = sumNat (List.range (Nat.min a.length b.length)) (fun j => a.getD j 0 * b.getD j 0) := by
  induction a generalizing b with
  | nil => simp [dot, sumNat]
  | cons x xs ih =>
    cases b with
    | nil => simp [dot, sumNat]
    | cons y ys =>
      simp only [dot, List.length_cons]
      have hmin : Nat.min (xs.length + 1) (ys.length + 1) = Nat.min xs.length ys.length + 1 := by
        unfold Nat.min; omega
      rw [hmin]
      have hrange : ∀ k (f : Nat → Nat),
          sumNat (List.range (k + 1)) f = f 0 + sumNat (List.range k) (fun j => f (j + 1)) := by
        intro k f
        induction k with
        | zero => simp [List.range_succ, sumNat]
        | succ m ihm =>
          rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ihm,
              List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
          omega
      rw [hrange]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih ys]

theorem subdivide_getD (K : Nat) (hK : 0 < K) (m : List Nat) (u : Nat) :
    (subdivide K m).getD u 0 = m.getD (u / K) 0 := by
  induction m generalizing u with
  | nil => simp [subdivide]
  | cons x xs ih =>
    simp only [subdivide, List.flatMap_cons]
    by_cases hu : u < K
    · have hdiv : u / K = 0 := Nat.div_eq_of_lt hu
      rw [hdiv, List.getD_cons_zero]
      have hlen_rep : u < (List.replicate K x).length := by rw [List.length_replicate]; exact hu
      have hget : (List.replicate K x ++ xs.flatMap (List.replicate K)).getD u 0 =
          (List.replicate K x).getD u 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen_rep]
      rw [hget]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hu, ↓reduceIte, Option.getD_some]
    · have hge : K ≤ u := Nat.le_of_not_lt hu
      have hdiv : u / K = (u - K) / K + 1 := by
        have h1 : u = (u - K) + K := (Nat.sub_add_cancel hge).symm
        conv => lhs; rw [h1]
        exact Nat.add_div_right (u - K) hK
      rw [hdiv, List.getD_cons_succ]
      have hlen_rep : (List.replicate K x).length ≤ u := by rw [List.length_replicate]; exact hge
      have hget : (List.replicate K x ++ xs.flatMap (List.replicate K)).getD u 0 =
          (xs.flatMap (List.replicate K)).getD (u - K) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen_rep,
                   List.length_replicate]
      rw [hget]
      exact ih (u - K)

/-- Exact lag autocorrelation `autocAt m ℓ := dot m (m.drop ℓ)`. -/
def autocAt (m : List Nat) (ℓ : Nat) : Nat :=
  dot m (m.drop ℓ)

theorem autocAt_eq_sumNat (m : List Nat) (ℓ : Nat) :
    autocAt m ℓ = sumNat (List.range (m.length - ℓ)) (fun j => m.getD j 0 * m.getD (j + ℓ) 0) := by
  unfold autocAt
  rw [dot_eq_sumNat, List.length_drop]
  have hmin : Nat.min m.length (m.length - ℓ) = m.length - ℓ := Nat.min_eq_right (Nat.sub_le _ _)
  rw [hmin]
  apply sumNat_congr
  intro j _
  have hdrop : (m.drop ℓ).getD j 0 = m.getD (ℓ + j) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hdrop, Nat.add_comm ℓ j]

private theorem sumNat_range_add (a b : Nat) (g : Nat → Nat) :
    sumNat (List.range (a + b)) g =
      sumNat (List.range a) g + sumNat (List.range b) (fun r => g (a + r)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b' ihb =>
    rw [← Nat.add_assoc, List.range_succ, sumNat_append, sumNat_cons, sumNat_nil,
        ihb, List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
    omega

private theorem sumNat_range_mul_add (K q rem : Nat) (f : Nat → Nat) :
    sumNat (List.range (K * q + rem)) f =
      sumNat (List.range q) (fun j => sumNat (List.range K) (fun r => f (K * j + r))) +
      sumNat (List.range rem) (fun r => f (K * q + r)) := by
  induction q generalizing rem with
  | zero => simp [sumNat]
  | succ q' ihq =>
    have heq : K * (q' + 1) + rem = K * q' + (K + rem) := by rw [Nat.mul_succ]; omega
    rw [heq, ihq (K + rem), sumNat_range_add K rem (fun r => f (K * q' + r)),
        List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
    have hshift : sumNat (List.range rem) (fun r => f (K * q' + (K + r))) =
        sumNat (List.range rem) (fun r => f (K * (q' + 1) + r)) := by
      apply sumNat_congr; intro r _; rw [Nat.mul_succ]; congr 1; omega
    rw [hshift]; omega

/-- Exact piecewise-linear autocorrelation of the `K`-subdivided density:
    `autocAt (subdivide K m) (K * k + t) = (K - t) * autocAt m k + t * autocAt m (k + 1)`. -/
theorem autocAt_subdivide (K : Nat) (hK : 0 < K) (m : List Nat) (k t : Nat)
    (hk : k < m.length) (ht : t < K) :
    autocAt (subdivide K m) (K * k + t) =
      (K - t) * autocAt m k + t * autocAt m (k + 1) := by
  rw [autocAt_eq_sumNat, subdivide_length]
  have hlen : K * m.length - (K * k + t) = K * (m.length - k - 1) + (K - t) := by
    have h2 : K * m.length = K * (m.length - k - 1) + K * k + K := by
      have : m.length = (m.length - k - 1) + k + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [hlen, sumNat_range_mul_add]
  have hget := subdivide_getD K hK m
  have hdiv_exact : ∀ q r, r < K → (K * q + r) / K = q := fun q r hr => by
    rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hfull : sumNat (List.range (m.length - k - 1))
      (fun j => sumNat (List.range K) (fun r =>
        (subdivide K m).getD (K * j + r) 0 * (subdivide K m).getD (K * j + r + (K * k + t)) 0)) =
      (K - t) * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + k) 0) +
      t * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + (k + 1)) 0) := by
    rw [← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_add]
    apply sumNat_congr
    intro j _
    have hKsplit : K = (K - t) + t := (Nat.sub_add_cancel (Nat.le_of_lt ht)).symm
    have hsp := sumNat_range_add (K - t) t (fun r =>
        (subdivide K m).getD (K * j + r) 0 * (subdivide K m).getD (K * j + r + (K * k + t)) 0)
    rw [← hKsplit] at hsp
    rw [hsp]
    have hpart1 : sumNat (List.range (K - t)) (fun r =>
        (subdivide K m).getD (K * j + r) 0 * (subdivide K m).getD (K * j + r + (K * k + t)) 0) =
        (K - t) * (m.getD j 0 * m.getD (j + k) 0) := by
      have hcongr : sumNat (List.range (K - t)) (fun r =>
          (subdivide K m).getD (K * j + r) 0 * (subdivide K m).getD (K * j + r + (K * k + t)) 0) =
          sumNat (List.range (K - t)) (fun _ => m.getD j 0 * m.getD (j + k) 0) := by
        apply sumNat_congr
        intro r hr
        have hr_lt : r < K - t := List.mem_range.mp hr
        rw [hget, hget, hdiv_exact j r (by omega)]
        have heq : K * j + r + (K * k + t) = K * (j + k) + (r + t) := by rw [Nat.mul_add]; omega
        rw [heq, hdiv_exact (j + k) (r + t) (by omega)]
      rw [hcongr, sumNat_const, List.length_range]
    have hpart2 : sumNat (List.range t) (fun r =>
        (subdivide K m).getD (K * j + (K - t + r)) 0 *
        (subdivide K m).getD (K * j + (K - t + r) + (K * k + t)) 0) =
        t * (m.getD j 0 * m.getD (j + (k + 1)) 0) := by
      have hcongr : sumNat (List.range t) (fun r =>
          (subdivide K m).getD (K * j + (K - t + r)) 0 *
          (subdivide K m).getD (K * j + (K - t + r) + (K * k + t)) 0) =
          sumNat (List.range t) (fun _ => m.getD j 0 * m.getD (j + (k + 1)) 0) := by
        apply sumNat_congr
        intro r hr
        have hr_lt : r < t := List.mem_range.mp hr
        rw [hget, hget, hdiv_exact j (K - t + r) (by omega)]
        have heq : K * j + (K - t + r) + (K * k + t) = K * (j + (k + 1)) + r := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        rw [heq, hdiv_exact (j + (k + 1)) r (by omega)]
      rw [hcongr, sumNat_const, List.length_range]
    rw [hpart1, hpart2]
  have htail : sumNat (List.range (K - t)) (fun r =>
      (subdivide K m).getD (K * (m.length - k - 1) + r) 0 *
      (subdivide K m).getD (K * (m.length - k - 1) + r + (K * k + t)) 0) =
      (K - t) * (m.getD (m.length - k - 1) 0 * m.getD ((m.length - k - 1) + k) 0) := by
    have hcongr : sumNat (List.range (K - t)) (fun r =>
        (subdivide K m).getD (K * (m.length - k - 1) + r) 0 *
        (subdivide K m).getD (K * (m.length - k - 1) + r + (K * k + t)) 0) =
        sumNat (List.range (K - t)) (fun _ => m.getD (m.length - k - 1) 0 * m.getD ((m.length - k - 1) + k) 0) := by
      apply sumNat_congr
      intro r hr
      have hr_lt : r < K - t := List.mem_range.mp hr
      rw [hget, hget, hdiv_exact (m.length - k - 1) r (by omega)]
      have heq : K * (m.length - k - 1) + r + (K * k + t) = K * ((m.length - k - 1) + k) + (r + t) := by
        rw [Nat.mul_add]; omega
      rw [heq, hdiv_exact ((m.length - k - 1) + k) (r + t) (by omega)]
    rw [hcongr, sumNat_const, List.length_range]
  rw [hfull, htail]
  rw [autocAt_eq_sumNat m k, autocAt_eq_sumNat m (k + 1)]
  have hlenk : m.length - k = (m.length - k - 1) + 1 := by omega
  have hlenk1 : m.length - (k + 1) = m.length - k - 1 := by omega
  rw [hlenk, hlenk1, List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero, Nat.mul_add]
  have hcomm : (K - t) * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + k) 0) +
      t * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + (k + 1)) 0) +
      (K - t) * (m.getD (m.length - k - 1) 0 * m.getD (m.length - k - 1 + k) 0) =
      (K - t) * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + k) 0) +
      (K - t) * (m.getD (m.length - k - 1) 0 * m.getD (m.length - k - 1 + k) 0) +
      t * sumNat (List.range (m.length - k - 1)) (fun j => m.getD j 0 * m.getD (j + (k + 1)) 0) := by omega
  exact hcomm

/-- Link `capSum` to `sumNat` over `autocAt`. -/
private theorem capSum_autoc_eq (m : List Nat) (cap twoN : Nat) :
    ∀ k, k ≤ m.length →
      capSum cap twoN (autoc m (m.drop k)) =
        sumNat (List.range' k (m.length - k)) (fun ℓ => Nat.min (twoN * autocAt m ℓ) cap) := by
  intro k hk
  have hrec : ∀ d, ∀ k, m.length - k = d →
      capSum cap twoN (autoc m (m.drop k)) =
        sumNat (List.range' k d) (fun ℓ => Nat.min (twoN * autocAt m ℓ) cap) := by
    intro d
    induction d with
    | zero =>
      intro k hkd
      have hge : m.length ≤ k := by omega
      rw [List.drop_eq_nil_of_le hge]
      rfl
    | succ d' ih =>
      intro k hkd
      have hdrop : m.drop k = m.getD k 0 :: m.drop (k + 1) := by
        cases hd : m.drop k with
        | nil =>
          have := List.length_drop (i := k) (l := m)
          rw [hd] at this; simp at this; omega
        | cons x xs =>
          have hx : x = m.getD k 0 := by
            have h0 : (m.drop k).getD 0 0 = m.getD k 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
            rw [hd] at h0; simpa using h0
          have hxs : xs = m.drop (k + 1) := by
            have h1 : (m.drop k).drop 1 = m.drop (k + 1) := by rw [List.drop_drop]
            rw [hd] at h1; simpa using h1
          rw [hx, hxs]
      conv => lhs; rw [hdrop]
      simp only [autoc, capSum]
      rw [← hdrop, ih (k + 1) (by omega), List.range', sumNat_cons]
      rfl
  exact hrec (m.length - k) k rfl

/-- Exact capped autocorrelation value `u_ℓ = min(2 N a_ℓ, Q²)` (and `0` for `ℓ ≥ N`). -/
def uVal (m : List Nat) (N Q ℓ : Nat) : Nat :=
  if ℓ < N then Nat.min (2 * N * autocAt m ℓ) (Q * Q) else 0

theorem trapT_eq_sum_pairs (m : List Nat) (N Q : Nat) (hlen : m.length = N) (hN : 0 < N) :
    trapT m N Q = sumNat (List.range N) (fun k => uVal m N Q k + uVal m N Q (k + 1)) := by
  unfold trapT
  have hcs := capSum_autoc_eq m (Q * Q) (2 * N) 0 (Nat.zero_le _)
  simp only [List.drop_zero, Nat.sub_zero, hlen] at hcs
  rw [hcs, ← range_eq_range']
  have hhead : headCap (Q * Q) (2 * N) (autoc m m) = uVal m N Q 0 := by
    cases hm : m with
    | nil => simp [hm] at hlen; omega
    | cons x xs =>
      simp only [autoc, headCap, uVal, hN, ↓reduceIte, autocAt, List.drop_zero]
  rw [hhead]
  have hcongr : sumNat (List.range N) (fun ℓ => Nat.min (2 * N * autocAt m ℓ) (Q * Q)) =
      sumNat (List.range N) (fun ℓ => uVal m N Q ℓ) := by
    apply sumNat_congr; intro ℓ hℓ
    have hlt := List.mem_range.mp hℓ
    simp [uVal, hlt]
  rw [hcongr]
  have hshift : sumNat (List.range N) (fun k => uVal m N Q (k + 1)) + uVal m N Q 0 =
      sumNat (List.range N) (fun k => uVal m N Q k) := by
    have hN1 : (N - 1) + 1 = N := by omega
    have h1 : ∀ r, sumNat (List.range (r + 1)) (fun k => uVal m N Q k) =
        uVal m N Q 0 + sumNat (List.range r) (fun k => uVal m N Q (k + 1)) := by
      intro r
      induction r with
      | zero => simp [List.range_succ, sumNat]
      | succ r' ihr =>
        rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ihr,
            List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
        omega
    have h2 : sumNat (List.range ((N - 1) + 1)) (fun k => uVal m N Q (k + 1)) =
        sumNat (List.range (N - 1)) (fun k => uVal m N Q (k + 1)) + uVal m N Q N := by
      rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
      rw [hN1]; omega
    have huN : uVal m N Q N = 0 := by simp [uVal]
    have h1' := h1 (N - 1)
    rw [hN1] at h1' h2
    rw [h1', h2, huN]; omega
  rw [sumNat_add]
  change 2 * sumNat (List.range N) (fun ℓ => uVal m N Q ℓ) - uVal m N Q 0 =
    sumNat (List.range N) (fun k => uVal m N Q k) +
    sumNat (List.range N) (fun k => uVal m N Q (k + 1))
  omega

/-- Concavity of `Nat.min` in pure `Nat` arithmetic. -/
theorem min_concave_nat (C a b A B : Nat) :
    a * Nat.min A C + b * Nat.min B C ≤ Nat.min (a * A + b * B) ((a + b) * C) := by
  apply Nat.le_min.mpr
  constructor
  · exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.min_le_left A C))
                         (Nat.mul_le_mul_left b (Nat.min_le_left B C))
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.min_le_right A C))
                         (Nat.mul_le_mul_left b (Nat.min_le_right B C))

private theorem nat_mul_min_left (a b c : Nat) : a * Nat.min b c = Nat.min (a * b) (a * c) := by
  unfold Nat.min
  by_cases h : b ≤ c
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left a h)]
  · have h' : c ≤ b := Nat.le_of_not_le h
    rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.mul_le_mul_left a h')]

private theorem sumNat_odd_range (K : Nat) :
    sumNat (List.range K) (fun t => t + (t + 1)) = K * K := by
  induction K with
  | zero => rfl
  | succ r ihr =>
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ihr]
    have : (r + 1) * (r + 1) = r * r + (r + (r + 1)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega

/-- **Theorem 4.1 (`subdivide_trapT_drop0`):**
    Dropping ONLY `ℓ = 0` from the `K`-subdivided trapezoid sum loses at most `2 K² Q²`:
      `K³ · trapT m N Q ≤ ∑_{ℓ=1}^{K N - 1} (u'_ℓ + u'_{ℓ+1}) + 2 K² Q²`. -/
theorem subdivide_trapT_drop0 (K N Q : Nat) (hK : 0 < K) (hN : 0 < N) (m : List Nat)
    (hlen : m.length = N) :
    K * K * K * trapT m N Q ≤
      sumNat (List.range' 1 (K * N - 1))
        (fun ℓ => uVal (subdivide K m) (K * N) (K * Q) ℓ +
                  uVal (subdivide K m) (K * N) (K * Q) (ℓ + 1)) +
      2 * (K * Q * (K * Q)) := by
  let m' := subdivide K m
  let M := K * N
  let Q' := K * Q
  have hfull_ge : K * K * K * trapT m N Q ≤
      sumNat (List.range M) (fun ℓ => uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) := by
    rw [trapT_eq_sum_pairs m N Q hlen hN, ← sumNat_mul_left]
    have hgroup : sumNat (List.range (K * N)) (fun ℓ => uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) =
        sumNat (List.range N) (fun k => sumNat (List.range K) (fun t =>
          uVal m' M Q' (K * k + t) + uVal m' M Q' (K * k + t + 1))) := by
      have h := sumNat_range_mul_add K N 0 (fun ℓ => uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1))
      simpa [sumNat] using h
    rw [show M = K * N from rfl, hgroup]
    apply sumNat_le
    intro k hk
    have hk_lt : k < N := List.mem_range.mp hk
    have hu_pt : ∀ t ≤ K,
        K * ((K - t) * uVal m N Q k + t * uVal m N Q (k + 1)) ≤
          uVal m' M Q' (K * k + t) := by
      intro t ht
      by_cases htK : t = K
      · rw [htK]
        simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
        have hidx : K * k + K = K * (k + 1) := by rw [Nat.mul_succ]
        rw [hidx]
        by_cases hk1 : k + 1 < N
        · have hltM : K * (k + 1) < M := Nat.mul_lt_mul_of_pos_left hk1 hK
          simp only [uVal, hk1, hltM, ↓reduceIte, M, Q', m']
          have hau := autocAt_subdivide K hK m (k + 1) 0 (hlen.symm ▸ hk1) hK
          simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at hau
          rw [hau]
          have h1 : 2 * (K * N) * (K * autocAt m (k + 1)) = K * K * (2 * N * autocAt m (k + 1)) := by
            have : 2 * (K * N) = K * (2 * N) := by rw [Nat.mul_left_comm]
            rw [this, Nat.mul_assoc K (2 * N), Nat.mul_left_comm (2 * N) K, ← Nat.mul_assoc K K]
          have h2 : K * Q * (K * Q) = K * K * (Q * Q) := by
            rw [Nat.mul_assoc K Q (K * Q), Nat.mul_left_comm Q K Q, ← Nat.mul_assoc K K]
          rw [h1, h2, ← nat_mul_min_left, ← Nat.mul_assoc]
          exact Nat.le_refl _
        · simp only [uVal, hk1, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
      · have ht_lt : t < K := Nat.lt_of_le_of_ne ht htK
        have hltM : K * k + t < M := by
          have : K * (k + 1) ≤ K * N := Nat.mul_le_mul_left K hk_lt
          rw [Nat.mul_succ] at this; omega
        simp only [uVal, hltM, ↓reduceIte, M, Q', m']
        rw [autocAt_subdivide K hK m k t (hlen.symm ▸ hk_lt) ht_lt]
        have hmul_eq : 2 * (K * N) * ((K - t) * autocAt m k + t * autocAt m (k + 1)) =
            K * ((K - t) * (2 * N * autocAt m k) + t * (2 * N * autocAt m (k + 1))) := by
          have h2KN : 2 * (K * N) = K * (2 * N) := by rw [Nat.mul_left_comm]
          rw [h2KN, Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm (2 * N) (K - t),
              Nat.mul_left_comm (2 * N) t]
        have hQsq : K * Q * (K * Q) = K * (((K - t) + t) * (Q * Q)) := by
          have hKt : (K - t) + t = K := Nat.sub_add_cancel (Nat.le_of_lt ht_lt)
          rw [hKt, Nat.mul_assoc K Q (K * Q), Nat.mul_left_comm Q K Q, ← Nat.mul_assoc K K,
              Nat.mul_assoc K K (Q * Q)]
        rw [hmul_eq, hQsq, ← nat_mul_min_left]
        apply Nat.mul_le_mul_left K
        have hconc := min_concave_nat (Q * Q) (K - t) t (2 * N * autocAt m k) (2 * N * autocAt m (k + 1))
        refine Nat.le_trans ?_ hconc
        apply Nat.add_le_add
        · simp only [hk_lt, ↓reduceIte]; exact Nat.le_refl _
        · by_cases hk1 : k + 1 < N
          · simp only [hk1, ↓reduceIte]; exact Nat.le_refl _
          · simp only [hk1, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
    have hsum_t : sumNat (List.range K) (fun t =>
        K * ((K - t) * uVal m N Q k + t * uVal m N Q (k + 1)) +
        K * ((K - (t + 1)) * uVal m N Q k + (t + 1) * uVal m N Q (k + 1))) ≤
        sumNat (List.range K) (fun t => uVal m' M Q' (K * k + t) + uVal m' M Q' (K * k + t + 1)) := by
      apply sumNat_le
      intro t ht
      have ht_lt : t < K := List.mem_range.mp ht
      exact Nat.add_le_add (hu_pt t (Nat.le_of_lt ht_lt)) (hu_pt (t + 1) ht_lt)
    have hsum_odd := sumNat_odd_range K
    have hsum_rev : sumNat (List.range K) (fun t => (K - t) + (K - (t + 1))) = K * K := by
      have heq : sumNat (List.range K) (fun t => (K - t) + (K - (t + 1))) +
          sumNat (List.range K) (fun t => t + (t + 1)) = 2 * (K * K) := by
        rw [← sumNat_add]
        have hc : sumNat (List.range K) (fun t => ((K - t) + (K - (t + 1))) + (t + (t + 1))) =
            sumNat (List.range K) (fun _ => 2 * K) := by
          apply sumNat_congr; intro t ht
          have ht_lt : t < K := List.mem_range.mp ht; omega
        rw [hc, sumNat_const, List.length_range, Nat.mul_left_comm]
      rw [hsum_odd] at heq; omega
    have hlhs_eval : sumNat (List.range K) (fun t =>
        K * ((K - t) * uVal m N Q k + t * uVal m N Q (k + 1)) +
        K * ((K - (t + 1)) * uVal m N Q k + (t + 1) * uVal m N Q (k + 1))) =
        K * K * K * (uVal m N Q k + uVal m N Q (k + 1)) := by
      have hre : ∀ t,
          K * ((K - t) * uVal m N Q k + t * uVal m N Q (k + 1)) +
          K * ((K - (t + 1)) * uVal m N Q k + (t + 1) * uVal m N Q (k + 1)) =
          K * (((K - t) + (K - (t + 1))) * uVal m N Q k) +
          K * ((t + (t + 1)) * uVal m N Q (k + 1)) := by
        intro t
        have ha : K * (((K - t) + (K - (t + 1))) * uVal m N Q k) =
            K * ((K - t) * uVal m N Q k) + K * ((K - (t + 1)) * uVal m N Q k) := by
          rw [Nat.add_mul, Nat.mul_add]
        have hb : K * ((t + (t + 1)) * uVal m N Q (k + 1)) =
            K * (t * uVal m N Q (k + 1)) + K * ((t + 1) * uVal m N Q (k + 1)) := by
          rw [Nat.add_mul, Nat.mul_add]
        rw [Nat.mul_add K, Nat.mul_add K, ha, hb]
        omega
      simp only [hre, sumNat_add, sumNat_mul_left, sumNat_mul_right, hsum_rev, hsum_odd]
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_assoc K (K * K)]
      have hK3 : K * (K * K) = K * K * K := (Nat.mul_assoc K K K).symm
      rw [hK3]
    rw [← hlhs_eval]
    exact hsum_t
  have hM_pos : 0 < M := Nat.mul_pos hK hN
  have hrange_split : List.range M = 0 :: List.range' 1 (M - 1) := by
    have hM1 : M = (M - 1) + 1 := by omega
    have h1 : ∀ r, List.range (r + 1) = 0 :: List.range' 1 r := by
      intro r; induction r with
      | zero => rfl
      | succ r' ihr =>
        rw [List.range_succ, ihr, range'_succ_end]
        simp only [List.cons_append]
        have : 1 + r' = r' + 1 := by omega
        rw [this]
    conv => lhs; rw [hM1]
    exact h1 (M - 1)
  rw [hrange_split, sumNat_cons] at hfull_ge
  simp only [Nat.zero_add] at hfull_ge
  have hu_le : ∀ ℓ, uVal m' M Q' ℓ ≤ Q' * Q' := by
    intro ℓ; unfold uVal
    by_cases h : ℓ < M
    · simp only [h, ↓reduceIte]; exact Nat.min_le_right _ _
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  have hu0 := hu_le 0
  have hu1 := hu_le 1
  change K * K * K * trapT m N Q ≤
      sumNat (List.range' 1 (M - 1)) (fun ℓ => uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) +
      2 * (Q' * Q')
  omega

/-! ============================================================================
    SECTION 5: Robin-Hood `∑ s_j²`-Minimizer Partition on `{1, …, n_work} \ J`
    ============================================================================ -/

/-- Consecutive slicing of a list according to target lengths `cs`. -/
def sliceBy : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | c :: cs, xs => xs.take c :: sliceBy cs (xs.drop c)

theorem sliceBy_length (cs xs : List Nat) : (sliceBy cs xs).length = cs.length := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih => simp [sliceBy, ih]

theorem sliceBy_cell_lengths (cs xs : List Nat) (hsum : sumL cs = xs.length) :
    ∀ j < cs.length, ((sliceBy cs xs).getD j []).length = cs.getD j 0 := by
  induction cs generalizing xs with
  | nil => intro j hj; simp at hj
  | cons c cs ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [sliceBy, List.getD_cons_zero, List.length_take]
      simp only [sumL] at hsum; omega
    | succ j' =>
      simp only [sliceBy, List.getD_cons_succ]
      apply ih (xs.drop c)
      · rw [List.length_drop]; simp only [sumL] at hsum; omega
      · simp at hj; omega

theorem sliceBy_flatten (cs xs : List Nat) (hsum : sumL cs = xs.length) :
    (sliceBy cs xs).flatten = xs := by
  induction cs generalizing xs with
  | nil =>
    simp only [sumL] at hsum
    exact (List.eq_nil_of_length_eq_zero hsum.symm).symm
  | cons c cs ih =>
    simp only [sliceBy, List.flatten_cons]
    rw [ih (xs.drop c) (by rw [List.length_drop]; simp only [sumL] at hsum; omega)]
    exact List.take_append_drop c xs

/-- Quadratic potential `Ψ(B) = ∑_j (sumL B_j)²`. -/
def quadPot (B : List (List Nat)) : Nat :=
  sumNat B (fun b => sumL b * sumL b)

private theorem set_getD_eq {α : Type} (l : List α) (i : Nat) (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private theorem set_getD_ne {α : Type} (l : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem sumNat_set {α : Type} (l : List α) (i : Nat) (v d : α) (hi : i < l.length)
    (f : α → Nat) :
    sumNat (l.set i v) f + f (l.getD i d) = sumNat l f + f v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.getD_cons_zero, sumNat]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.getD_cons_succ, sumNat]
      have h := ih i' (by simp at hi; omega)
      omega

private theorem flatten_set_perm (B : List (List Nat)) (i : Nat) (v : List Nat) (hi : i < B.length) :
    ((B.set i v).flatten ++ B.getD i []).Perm (B.flatten ++ v) := by
  induction B generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.flatten_cons, List.getD_cons_zero]
      have h1 : ((v ++ bs.flatten) ++ b).Perm (v ++ (bs.flatten ++ b)) := by
        rw [List.append_assoc]
      have h2 : (v ++ (bs.flatten ++ b)).Perm ((bs.flatten ++ b) ++ v) := List.perm_append_comm
      have h3 : ((bs.flatten ++ b) ++ v).Perm ((b ++ bs.flatten) ++ v) :=
        List.Perm.append_right v List.perm_append_comm
      exact (h1.trans h2).trans h3
    | succ i' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getD_cons_succ, List.append_assoc]
      exact List.Perm.append_left b (ih i' (by simp at hi; omega))

private theorem quad_swap_strict (si sj d : Nat) (hd0 : 0 < d) (hgap : d < si - sj) :
    (si - d) * (si - d) + (sj + d) * (sj + d) < si * si + sj * sj := by
  have h1 : d ≤ si := by omega
  have hsi : si = (si - d) + d := (Nat.sub_add_cancel h1).symm
  have ha : si * si = (si - d) * (si - d) + 2 * (d * (si - d)) + d * d := by
    conv => lhs; rw [hsi]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (si - d) d]
    omega
  have hb : (sj + d) * (sj + d) = sj * sj + 2 * (d * sj) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm sj d]
    omega
  rw [ha, hb]
  have hlt : sj < si - d := by omega
  have hmul : d * sj < d * (si - d) := Nat.mul_lt_mul_of_pos_left hlt hd0
  omega

/-- Swap `x ∈ B[i]` and `y ∈ B[j]` (`i ≠ j`) to get `B'` with identical lengths,
    same flattened multiset, and strictly smaller `quadPot` whenever `0 < x - y < s_i - s_j`. -/
private theorem robin_hood_swap_step (B : List (List Nat)) (i j x y : Nat)
    (hi : i < B.length) (hj : j < B.length) (hne : i ≠ j)
    (hx : x ∈ B.getD i []) (hy : y ∈ B.getD j [])
    (hyx : y < x) (hgap : x - y < sumL (B.getD i []) - sumL (B.getD j [])) :
    ∃ B' : List (List Nat),
      B'.length = B.length ∧
      (∀ k < B.length, (B'.getD k []).length = (B.getD k []).length) ∧
      B'.flatten.Perm B.flatten ∧
      quadPot B' < quadPot B := by
  let bi := B.getD i []
  let bj := B.getD j []
  let bi' := y :: bi.erase x
  let bj' := x :: bj.erase y
  let B1 := B.set i bi'
  let B' := B1.set j bj'
  have hlen1 : B1.length = B.length := List.length_set
  have hlen' : B'.length = B.length := by rw [List.length_set, hlen1]
  have hpi : bi.Perm (x :: bi.erase x) := List.perm_cons_erase hx
  have hpj : bj.Perm (y :: bj.erase y) := List.perm_cons_erase hy
  have hbi'_len : bi'.length = bi.length := by
    have := hpi.length_eq; simp [bi'] at this ⊢; omega
  have hbj'_len : bj'.length = bj.length := by
    have := hpj.length_eq; simp [bj'] at this ⊢; omega
  have hbi'_sum : sumL bi' = sumL bi - (x - y) := by
    have hs := sumL_perm hpi; simp [sumL] at hs
    simp only [bi', sumL]; omega
  have hbj'_sum : sumL bj' = sumL bj + (x - y) := by
    have hs := sumL_perm hpj; simp [sumL] at hs
    simp only [bj', sumL]; omega
  refine ⟨B', hlen', ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkj : k = j
    · subst hkj
      rw [set_getD_eq B1 k bj' [] (hlen1.symm ▸ hj)]
      exact hbj'_len
    · rw [set_getD_ne B1 j k bj' [] (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki
        rw [set_getD_eq B k bi' [] hi]
        exact hbi'_len
      · rw [set_getD_ne B i k bi' [] (Ne.symm hki)]
  · have h1 := flatten_set_perm B i bi' hi
    have h2 := flatten_set_perm B1 j bj' (hlen1.symm ▸ hj)
    have hB1j : B1.getD j [] = bj := set_getD_ne B i j bi' [] hne
    rw [hB1j] at h2
    have hpair : (bi' ++ bj').Perm (bi ++ bj) := by
      have ha : (bi' ++ bj').Perm ((x :: bi.erase x) ++ (y :: bj.erase y)) := by
        have s1 : (y :: bi.erase x ++ (x :: bj.erase y)).Perm (y :: x :: (bi.erase x ++ bj.erase y)) :=
          List.Perm.cons y List.perm_middle
        have s2 : (y :: x :: (bi.erase x ++ bj.erase y)).Perm (x :: y :: (bi.erase x ++ bj.erase y)) :=
          List.Perm.swap x y _
        have s3 : (x :: y :: (bi.erase x ++ bj.erase y)).Perm (x :: bi.erase x ++ (y :: bj.erase y)) :=
          List.Perm.cons x List.perm_middle.symm
        exact (s1.trans s2).trans s3
      exact ha.trans (List.Perm.append hpi.symm hpj.symm)
    have hc1 : (B'.flatten ++ (bj ++ bi)).Perm (B.flatten ++ (bi' ++ bj')) := by
      have t1 : (B'.flatten ++ (bj ++ bi)).Perm ((B'.flatten ++ bj) ++ bi) := by
        rw [List.append_assoc]
      have t2 : ((B'.flatten ++ bj) ++ bi).Perm ((B1.flatten ++ bj') ++ bi) :=
        List.Perm.append_right bi h2
      have t3 : ((B1.flatten ++ bj') ++ bi).Perm ((B1.flatten ++ bi) ++ bj') := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left B1.flatten List.perm_append_comm
      have t4 : ((B1.flatten ++ bi) ++ bj').Perm ((B.flatten ++ bi') ++ bj') :=
        List.Perm.append_right bj' h1
      have t5 : ((B.flatten ++ bi') ++ bj').Perm (B.flatten ++ (bi' ++ bj')) := by
        rw [List.append_assoc]
      exact (((t1.trans t2).trans t3).trans t4).trans t5
    have hc2 : (B'.flatten ++ (bi ++ bj)).Perm (B.flatten ++ (bi ++ bj)) := by
      have t0 : (B'.flatten ++ (bi ++ bj)).Perm (B'.flatten ++ (bj ++ bi)) :=
        List.Perm.append_left B'.flatten List.perm_append_comm
      exact (t0.trans hc1).trans (List.Perm.append_left B.flatten hpair)
    exact (List.perm_append_right_iff (bi ++ bj)).mp hc2
  · unfold quadPot
    have hp1 := sumNat_set B i bi' [] hi (fun b => sumL b * sumL b)
    have hp2 := sumNat_set B1 j bj' [] (hlen1.symm ▸ hj) (fun b => sumL b * sumL b)
    have hB1j : B1.getD j [] = bj := set_getD_ne B i j bi' [] hne
    rw [hB1j] at hp2
    have hlt := quad_swap_strict (sumL bi) (sumL bj) (x - y) (by omega) hgap
    change sumNat B1 (fun b => sumL b * sumL b) + sumL bi * sumL bi =
      sumNat B (fun b => sumL b * sumL b) + sumL bi' * sumL bi' at hp1
    change sumNat B' (fun b => sumL b * sumL b) + sumL bj * sumL bj =
      sumNat B1 (fun b => sumL b * sumL b) + sumL bj' * sumL bj' at hp2
    rw [hbi'_sum] at hp1
    rw [hbj'_sum] at hp2
    omega

/-- Strong well-founded descent on `quadPot B` yields a swap-optimal partition. -/
theorem robin_hood_swap_optimal (M n_work : Nat) (cs S_bulk : List Nat)
    (hcs_len : cs.length = M) (hsum : sumL cs = S_bulk.length)
    (hbnd : ∀ x ∈ S_bulk, 1 ≤ x ∧ x ≤ n_work) :
    ∃ B : List (List Nat),
      B.length = M ∧
      (∀ j < M, (B.getD j []).length = cs.getD j 0) ∧
      B.flatten.Perm S_bulk ∧
      (∀ i j, i < M → j < M →
        sumL (B.getD j []) + n_work ≤ sumL (B.getD i []) →
        ∀ x ∈ B.getD i [], ∀ y ∈ B.getD j [], x ≤ y) := by
  have hdesc : ∀ P : Nat, ∀ B : List (List Nat),
      quadPot B = P →
      B.length = M →
      (∀ j < M, (B.getD j []).length = cs.getD j 0) →
      B.flatten.Perm S_bulk →
      ∃ B' : List (List Nat),
        B'.length = M ∧
        (∀ j < M, (B'.getD j []).length = cs.getD j 0) ∧
        B'.flatten.Perm S_bulk ∧
        (∀ i j, i < M → j < M →
          sumL (B'.getD j []) + n_work ≤ sumL (B'.getD i []) →
          ∀ x ∈ B'.getD i [], ∀ y ∈ B'.getD j [], x ≤ y) := by
    intro P
    refine Nat.strongRecOn P (fun P ih B hP hBlen hBcs hBperm => ?_)
    by_cases hopt : ∀ i j, i < M → j < M →
        sumL (B.getD j []) + n_work ≤ sumL (B.getD i []) →
        ∀ x ∈ B.getD i [], ∀ y ∈ B.getD j [], x ≤ y
    · exact ⟨B, hBlen, hBcs, hBperm, hopt⟩
    · have hex : ∃ i j x y, i < M ∧ j < M ∧
          sumL (B.getD j []) + n_work ≤ sumL (B.getD i []) ∧
          x ∈ B.getD i [] ∧ y ∈ B.getD j [] ∧ y < x := by
        apply Classical.byContradiction
        intro hno
        apply hopt
        intro i j hi hj hgap x hx y hy
        exact Nat.le_of_not_lt (fun hyx => hno ⟨i, j, x, y, hi, hj, hgap, hx, hy, hyx⟩)
      obtain ⟨i, j, x, y, hi, hj, hgap, hx, hy, hyx⟩ := hex
      have hmemB : ∀ k < M, B.getD k [] ∈ B := fun k hk => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hBlen.symm ▸ hk),
                   Option.getD_some]
        exact List.getElem_mem _
      have hxS : x ∈ S_bulk := hBperm.subset (List.mem_flatten.mpr ⟨B.getD i [], hmemB i hi, hx⟩)
      have hyS : y ∈ S_bulk := hBperm.subset (List.mem_flatten.mpr ⟨B.getD j [], hmemB j hj, hy⟩)
      have hxb := hbnd x hxS
      have hyb := hbnd y hyS
      have hne : i ≠ j := by
        intro heq; subst heq; omega
      have hdiff_lt : x - y < sumL (B.getD i []) - sumL (B.getD j []) := by omega
      obtain ⟨B1, h1len, h1cs, h1perm, h1pot⟩ :=
        robin_hood_swap_step B i j x y (hBlen.symm ▸ hi) (hBlen.symm ▸ hj) hne hx hy hyx hdiff_lt
      exact ih (quadPot B1) (hP ▸ h1pot) B1 rfl (h1len.trans hBlen)
        (fun k hk => (h1cs k (hBlen.symm ▸ hk)).trans (hBcs k hk)) (h1perm.trans hBperm)
  let B0 := sliceBy cs S_bulk
  exact hdesc (quadPot B0) B0 rfl (by rw [sliceBy_length, hcs_len])
    (fun j hj => sliceBy_cell_lengths cs S_bulk hsum j (hcs_len.symm ▸ hj))
    (by rw [sliceBy_flatten cs S_bulk hsum])

/-- Insertion sort of `List (List Nat)` by descending `sumL`. -/
def insertBySumDesc (b : List Nat) : List (List Nat) → List (List Nat)
  | [] => [b]
  | x :: xs => if sumL x ≤ sumL b then b :: x :: xs else x :: insertBySumDesc b xs

def sortBySumDesc : List (List Nat) → List (List Nat)
  | [] => []
  | b :: bs => insertBySumDesc b (sortBySumDesc bs)

def isDescBySum : List (List Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => sumL b ≤ sumL a ∧ isDescBySum (b :: t)

private theorem insertBySumDesc_perm (b : List Nat) (l : List (List Nat)) :
    (insertBySumDesc b l).Perm (b :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [insertBySumDesc]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap b x xs)

theorem sortBySumDesc_perm (l : List (List Nat)) : (sortBySumDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons b bs ih =>
    exact (insertBySumDesc_perm b (sortBySumDesc bs)).trans (List.Perm.cons b ih)

private theorem insertBySumDesc_sorted (b : List Nat) (l : List (List Nat)) (hl : isDescBySum l) :
    isDescBySum (insertBySumDesc b l) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    simp only [insertBySumDesc]
    split
    · next h => exact ⟨h, hl⟩
    · next h =>
      cases xs with
      | nil => exact ⟨Nat.le_of_not_le h, trivial⟩
      | cons y ys =>
        have ⟨hxy, htail⟩ := hl
        have hih := ih htail
        simp only [insertBySumDesc] at hih ⊢
        by_cases hby : sumL y ≤ sumL b
        · simp only [hby, ↓reduceIte] at hih ⊢
          exact ⟨Nat.le_of_not_le h, hih⟩
        · simp only [hby, ↓reduceIte] at hih ⊢
          exact ⟨hxy, hih⟩

theorem sortBySumDesc_sorted (l : List (List Nat)) : isDescBySum (sortBySumDesc l) := by
  induction l with
  | nil => trivial
  | cons b bs ih => exact insertBySumDesc_sorted b (sortBySumDesc bs) ih

private theorem isDescBySum_mono (l : List (List Nat)) (hs : isDescBySum l) :
    ∀ u v, u ≤ v → v < l.length → sumL (l.getD v []) ≤ sumL (l.getD u []) := by
  induction l with
  | nil => intro u v _ hv; simp at hv
  | cons a t ih =>
    intro u v huv hv
    cases t with
    | nil =>
      have : u = 0 ∧ v = 0 := by simp at hv; omega
      rw [this.1, this.2]; exact Nat.le_refl _
    | cons b bs =>
      cases u with
      | zero =>
        cases v with
        | zero => exact Nat.le_refl _
        | succ v' =>
          have h1 := ih hs.2 0 v' (Nat.zero_le _) (by simp at hv; omega)
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 ⊢
          exact Nat.le_trans h1 hs.1
      | succ u' =>
        cases v with
        | zero => omega
        | succ v' =>
          simp only [List.getD_cons_succ]
          exact ih hs.2 u' v' (by omega) (by simp at hv; omega)

/-- Counting bound: if `U ++ V` is a permutation of `S_bulk`, `S_bulk ++ J` is a permutation
    of `[1..n_work]`, and every `x ∈ U` is `≤` every `y ∈ V`, then
    `2 * sumL U ≤ K * (K + 1) + 2 * K * |J|` where `K = U.length`. -/
theorem sumL_lower_cut_bound (n_work : Nat) (U V J : List Nat)
    (hperm : (U ++ V ++ J).Perm (List.range' 1 n_work))
    (hcut : ∀ x ∈ U, ∀ y ∈ V, x ≤ y) :
    2 * sumL U ≤ U.length * (U.length + 1) + 2 * U.length * J.length := by
  have hnd_all : (U ++ V ++ J).Nodup :=
    (List.Perm.nodup_iff hperm).mpr (nodup_range' 1 n_work)
  have hnd_UV : (U ++ V).Nodup := (List.nodup_append.mp hnd_all).1
  have hnd_U : U.Nodup := (List.nodup_append.mp hnd_UV).1
  have hnodup_le : ∀ (A B : List Nat), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as iha =>
      intro B hndA hsubB
      have ⟨hanot, hndAs⟩ := List.nodup_cons.mp hndA
      have haB : a ∈ B := hsubB a (List.Mem.head _)
      have hpermB : B.Perm (a :: B.erase a) := List.perm_cons_erase haB
      have hsub' : ∀ z ∈ as, z ∈ B.erase a := by
        intro z hz
        have hzB : z ∈ B := hsubB z (List.Mem.tail _ hz)
        have hza : z ≠ a := fun heq => hanot (heq ▸ hz)
        cases hpermB.subset hzB with
        | head => exact absurd rfl hza
        | tail _ hm => exact hm
      have h1 := iha (B.erase a) hndAs hsub'
      have hlenB := hpermB.length_eq
      simp only [List.length_cons] at hlenB ⊢
      omega
  have hU_upper : ∀ x ∈ U, 1 ≤ x ∧ x ≤ U.length + J.length := by
    intro x hx
    have hx_mem : x ∈ List.range' 1 n_work :=
      hperm.subset (List.mem_append_left J (List.mem_append_left V hx))
    have hxb := (mem_range'_iff 1 n_work x).mp hx_mem
    refine ⟨hxb.1, ?_⟩
    have hsub : ∀ z ∈ List.range' 1 x, z ∈ U ++ J := by
      intro z hz
      have hzb := (mem_range'_iff 1 x z).mp hz
      have hz_all : z ∈ U ++ V ++ J :=
        hperm.symm.subset ((mem_range'_iff 1 n_work z).mpr ⟨hzb.1, by omega⟩)
      cases List.mem_append.mp hz_all with
      | inr hzJ => exact List.mem_append_right U hzJ
      | inl hzUV =>
        cases List.mem_append.mp hzUV with
        | inl hzU => exact List.mem_append_left J hzU
        | inr hzV =>
          have hxz : x ≤ z := hcut x hx z hzV
          have hzx : z = x := by omega
          rw [hzx] at hzV
          have hdisj := (List.nodup_append.mp hnd_UV).2.2 x hx x hzV
          exact absurd rfl hdisj
    have hlen := hnodup_le (List.range' 1 x) (U ++ J) (nodup_range' 1 x) hsub
    simp only [List.length_range', List.length_append] at hlen
    exact hlen
  let topList := (List.range' 1 (U.length + J.length)).reverse
  have hsubU : ∀ x ∈ U, x ∈ topList := by
    intro x hx
    have hxb := hU_upper x hx
    exact List.mem_reverse.mpr ((mem_range'_iff 1 (U.length + J.length) x).mpr ⟨hxb.1, by omega⟩)
  have hexV : ∃ W : List Nat, (U ++ W).Perm topList := by
    have hgen : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → ∃ W, (A ++ W).Perm B := by
      intro A
      induction A with
      | nil => intro B _ _; exact ⟨B, List.Perm.refl B⟩
      | cons a as iha =>
        intro B hndA hsubB
        have ⟨hanot, hndAs⟩ := List.nodup_cons.mp hndA
        have haB : a ∈ B := hsubB a (List.Mem.head _)
        have hpermB : B.Perm (a :: B.erase a) := List.perm_cons_erase haB
        have hsub' : ∀ z ∈ as, z ∈ B.erase a := by
          intro z hz
          have hza : z ≠ a := fun heq => hanot (heq ▸ hz)
          cases hpermB.subset (hsubB z (List.Mem.tail _ hz)) with
          | head => exact absurd rfl hza
          | tail _ hm => exact hm
        obtain ⟨W, hW⟩ := iha (B.erase a) hndAs hsub'
        exact ⟨W, (List.Perm.cons a hW).trans hpermB.symm⟩
    exact hgen U topList hnd_U hsubU
  have hdesc_rev : ∀ s len, isDesc (List.range' s len).reverse = true := by
    intro s len
    induction len generalizing s with
    | zero => rfl
    | succ r ihr =>
      rw [range'_succ_end, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      cases hr : (List.range' s r).reverse with
      | nil => rfl
      | cons b bs =>
        have hb : b ∈ List.range' s r := List.mem_reverse.mp (by rw [hr]; exact List.Mem.head _)
        have hbb := (mem_range'_iff s r b).mp hb
        simp only [isDesc, Bool.and_eq_true, Nat.ble_eq]
        exact ⟨by omega, hr ▸ ihr s⟩
  obtain ⟨W, hW⟩ := hexV
  have hle := sumL_subperm_le_take topList (hdesc_rev 1 (U.length + J.length)) U W hW
  have htop_take : (List.range' 1 (U.length + J.length)).reverse.take U.length =
      (List.range' (1 + J.length) U.length).reverse := by
    have hsplit : List.range' 1 (U.length + J.length) =
        List.range' 1 J.length ++ List.range' (1 + J.length) U.length := by
      rw [Nat.add_comm U.length J.length]
      have hr := List.range'_append (s := 1) (m := J.length) (n := U.length) (step := 1)
      rw [Nat.one_mul] at hr
      exact hr.symm
    rw [hsplit, List.reverse_append, List.take_append]
    simp only [List.length_reverse, List.length_range', Nat.sub_self, List.take_zero, List.append_nil]
    exact List.take_of_length_le (by simp)
  have hsum_rev_eq : ∀ s len, sumL (List.range' s len).reverse = sumL (List.range' s len) :=
    fun s len => sumL_perm (List.reverse_perm _)
  rw [htop_take, hsum_rev_eq] at hle
  have hsum_range' : ∀ s len, 2 * sumL (List.range' s len) = len * (2 * s + len - 1) := by
    intro s len
    induction len generalizing s with
    | zero => simp [sumL]
    | succ r ihr =>
      rw [range'_succ_end, sumL_append, sumL, sumL, Nat.add_zero]
      have h1 : 2 * (sumL (List.range' s r) + (s + r)) = 2 * sumL (List.range' s r) + 2 * (s + r) := by omega
      rw [h1, ihr s]
      cases r with
      | zero => simp
      | succ r' =>
        have h2 : (r' + 1 + 1) * (2 * s + (r' + 1 + 1) - 1) =
            (r' + 1) * (2 * s + (r' + 1) - 1) + 2 * (s + (r' + 1)) := by
          have hs1 : 2 * s + (r' + 1 + 1) - 1 = (2 * s + (r' + 1) - 1) + 1 := by omega
          rw [hs1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
          omega
        omega
  have hs := hsum_range' (1 + J.length) U.length
  have hfinal : U.length * (2 * (1 + J.length) + U.length - 1) =
      U.length * (U.length + 1) + 2 * U.length * J.length := by
    have : 2 * (1 + J.length) + U.length - 1 = (U.length + 1) + 2 * J.length := by omega
    rw [this, Nat.mul_add, Nat.mul_left_comm U.length 2 J.length, ← Nat.mul_assoc 2 U.length J.length]
  omega

/-- **Theorem 5.1 (`robin_hood_balanced_partition`):**
    Given `M ≥ 2`, `cs` of length `M` summing to `|S_bulk|` and satisfying
    `∀ U ⊆ cs, M · (sumL U)² ≤ |U| · |S_bulk|²` (coming from `checkTop`!),
    where `S_bulk ++ J` is a permutation of `[1..n_work]`, there exists a partition
    `B` of `S_bulk` into `M` cells of exact sizes `cs` whose cell sums are uniformly balanced:
      `∀ j < M, |M · sumL B[j] - sumL S_bulk| ≤ M² · (4 · |J| + 2) · n_work`. -/
theorem robin_hood_balanced_partition (M n_work : Nat) (hM : 2 ≤ M)
    (cs S_bulk J : List Nat)
    (hcs_len : cs.length = M) (hsum : sumL cs = S_bulk.length)
    (hpermAll : (S_bulk ++ J).Perm (List.range' 1 n_work))
    (hcheck : ∀ U V : List Nat, (U ++ V).Perm cs →
      M * (sumL U * sumL U) ≤ U.length * (S_bulk.length * S_bulk.length)) :
    ∃ B : List (List Nat),
      B.length = M ∧
      (∀ j < M, (B.getD j []).length = cs.getD j 0) ∧
      B.flatten.Perm S_bulk ∧
      ∀ j < M,
        M * sumL (B.getD j []) ≤ sumL S_bulk + M * M * ((4 * J.length + 2) * n_work) ∧
        sumL S_bulk ≤ M * sumL (B.getD j []) + M * M * ((4 * J.length + 2) * n_work) := by
  have hbnd : ∀ x ∈ S_bulk, 1 ≤ x ∧ x ≤ n_work := by
    intro x hx
    have hm := (mem_range'_iff 1 n_work x).mp (hpermAll.subset (List.mem_append_left J hx))
    exact ⟨hm.1, by omega⟩
  obtain ⟨B, hBlen, hBcs, hBperm, hopt⟩ :=
    robin_hood_swap_optimal M n_work cs S_bulk hcs_len hsum hbnd
  refine ⟨B, hBlen, hBcs, hBperm, ?_⟩
  by_cases hnw0 : n_work = 0
  · subst hnw0
    have hS0 : S_bulk = [] := by
      have := hpermAll.length_eq; simp at this; exact this.1
    have hsum0 : sumL S_bulk = 0 := by rw [hS0]; rfl
    intro j hj
    have hBj_sum0 : sumL (B.getD j []) = 0 := by
      have hflat0 : B.flatten = [] := by
        have := hBperm.length_eq; rw [hS0] at this; exact List.eq_nil_of_length_eq_zero this
      have hBj_mem : B.getD j [] ∈ B := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hBlen.symm ▸ hj), Option.getD_some]
        exact List.getElem_mem _
      have hle := sumNat_mem_le B sumL hBj_mem
      rw [← sumL_flatten, hflat0] at hle
      exact Nat.le_zero.mp hle
    rw [hsum0, hBj_sum0]; simp
  have hnw_pos : 0 < n_work := Nat.pos_of_ne_zero hnw0
  let S := sortBySumDesc B
  have hSperm : S.Perm B := sortBySumDesc_perm B
  have hSlen : S.length = M := hSperm.length_eq.trans hBlen
  have hSsort : isDescBySum S := sortBySumDesc_sorted B
  have hSflat : S.flatten.Perm S_bulk := by
    have hfl : ∀ {l1 l2 : List (List Nat)}, l1.Perm l2 → l1.flatten.Perm l2.flatten := by
      intro l1 l2 hp
      induction hp with
      | nil => exact List.Perm.nil
      | cons x _ ih => exact List.Perm.append_left x ih
      | swap x y l =>
        simp only [List.flatten_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hfl hSperm).trans hBperm
  let G := (4 * J.length + 2) * n_work
  have hgap_lt : ∀ r, 1 ≤ r → r < M → sumL (S.getD (r - 1) []) < sumL (S.getD r []) + G := by
    intro r hr1 hrM
    apply Classical.byContradiction
    intro hge
    have hgap : sumL (S.getD r []) + G ≤ sumL (S.getD (r - 1) []) := Nat.le_of_not_lt hge
    let S_hi := S.take r
    let S_lo := S.drop r
    have hSsplit : S_hi ++ S_lo = S := List.take_append_drop r S
    have hhi_len : S_hi.length = r := by simp [S_hi, hSlen]; omega
    have hlo_len : S_lo.length = M - r := by simp [S_lo, hSlen]
    let U := S_hi.flatten
    let V := S_lo.flatten
    have hUV_perm : (U ++ V).Perm S_bulk := by
      have : U ++ V = S.flatten := by rw [← List.flatten_append, hSsplit]
      rw [this]; exact hSflat
    have hcut : ∀ x ∈ U, ∀ y ∈ V, x ≤ y := by
      intro x hx y hy
      obtain ⟨bi, hbi, hxbi⟩ := List.mem_flatten.mp hx
      obtain ⟨bj, hbj, hybj⟩ := List.mem_flatten.mp hy
      have hbi_ge : sumL (S.getD (r - 1) []) ≤ sumL bi := by
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hbi
        have hu_lt : u < r := by rw [hhi_len] at hu; exact hu
        have hget : S_hi[u] = S.getD u [] := by
          simp only [S_hi, List.getElem_take, List.getD_eq_getElem?_getD,
                     List.getElem?_eq_getElem (by omega : u < S.length), Option.getD_some]
        rw [hget]
        exact isDescBySum_mono S hSsort u (r - 1) (by omega) (by omega)
      have hbj_le : sumL bj ≤ sumL (S.getD r []) := by
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hbj
        have hv_lt : v < M - r := by rw [hlo_len] at hv; exact hv
        have hget : S_lo[v] = S.getD (r + v) [] := by
          simp only [S_lo, List.getElem_drop, List.getD_eq_getElem?_getD,
                     List.getElem?_eq_getElem (by omega : r + v < S.length), Option.getD_some]
        rw [hget]
        exact isDescBySum_mono S hSsort r (r + v) (by omega) (by omega)
      have hbiB : bi ∈ B := hSperm.subset (hSsplit ▸ List.mem_append_left S_lo hbi)
      have hbjB : bj ∈ B := hSperm.subset (hSsplit ▸ List.mem_append_right S_hi hbj)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbiB
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbjB
      have hgi : B.getD i [] = B[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hgj : B.getD j [] = B[j] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hG_ge : n_work ≤ G := by
        have : 2 * n_work ≤ G := Nat.mul_le_mul_right n_work (by omega)
        omega
      exact hopt i j (hBlen ▸ hi) (hBlen ▸ hj) (by rw [hgi, hgj]; omega)
        x (by rw [hgi]; exact hxbi) y (by rw [hgj]; exact hybj)
    have hupper := sumL_lower_cut_bound n_work U V J
      ((List.Perm.append_right J hUV_perm).trans hpermAll) hcut
    have hUlen_check : M * (U.length * U.length) ≤ r * (S_bulk.length * S_bulk.length) := by
      have hmapB : (B.map List.length).Perm cs := by
        have h1 : B.map List.length = cs := by
          apply List.ext_getElem
          · simp [hBlen, hcs_len]
          · intro k hk1 hk2
            have hkM : k < M := by simp [hBlen] at hk1; exact hk1
            have h := hBcs k hkM
            simp only [List.getElem_map]
            have hb1 : B.getD k [] = B[k] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hBlen.symm ▸ hkM),
                         Option.getD_some]
            have hc1 : cs.getD k 0 = cs[k] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
            rw [← hb1, ← hc1]; exact h
        rw [h1]
      have hmapS : (S_hi.map List.length ++ S_lo.map List.length).Perm cs := by
        rw [← List.map_append, hSsplit]
        exact (List.Perm.map List.length hSperm).trans hmapB
      have hchk := hcheck (S_hi.map List.length) (S_lo.map List.length) hmapS
      have hflat_len : ∀ ll : List (List Nat), sumL (ll.map List.length) = ll.flatten.length := by
        intro ll; induction ll with
        | nil => rfl
        | cons a as ih => simp [sumL, ih]
      have hsum_len : sumL (S_hi.map List.length) = U.length := hflat_len S_hi
      rw [hsum_len, List.length_map, hhi_len] at hchk
      exact hchk
    have hgen_sumL : ∀ (l : List (List Nat)),
        sumNat l sumL = sumNat (List.range l.length) (fun u => sumL (l.getD u [])) := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha =>
        simp only [sumNat, List.length_cons]
        have hr0 : ∀ k (f : Nat → Nat),
            sumNat (List.range (k + 1)) f = f 0 + sumNat (List.range k) (fun u => f (u + 1)) := by
          intro k f; induction k with
          | zero => simp [List.range_succ, sumNat]
          | succ m ihm =>
            rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ihm,
                List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]; omega
        rw [hr0]; simp only [List.getD_cons_zero, List.getD_cons_succ, iha]
    have hhi_lb : r * sumL (S.getD (r - 1) []) ≤ sumL U := by
      have h1 : sumL U = sumNat (List.range r) (fun u => sumL (S.getD u [])) := by
        rw [show sumL U = sumNat S_hi sumL from sumL_flatten S_hi, hgen_sumL S_hi, hhi_len]
        apply sumNat_congr; intro u hu
        have hu_lt : u < r := List.mem_range.mp hu
        have : S_hi.getD u [] = S.getD u [] := by
          simp only [S_hi, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu_lt]
        rw [this]
      rw [h1]
      have hle := sumNat_le (List.range r) (fun _ => sumL (S.getD (r - 1) []))
        (fun u => sumL (S.getD u [])) (fun u hu =>
          isDescBySum_mono S hSsort u (r - 1) (by have := List.mem_range.mp hu; omega) (by omega))
      rw [sumNat_const, List.length_range] at hle; exact hle
    have hlo_ub : sumL V ≤ (M - r) * sumL (S.getD r []) := by
      have h1 : sumL V = sumNat (List.range (M - r)) (fun v => sumL (S.getD (r + v) [])) := by
        rw [show sumL V = sumNat S_lo sumL from sumL_flatten S_lo, hgen_sumL S_lo, hlo_len]
        apply sumNat_congr; intro v _
        have : S_lo.getD v [] = S.getD (r + v) [] := by
          simp only [S_lo, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [this]
      rw [h1]
      have hle := sumNat_le (List.range (M - r)) (fun v => sumL (S.getD (r + v) []))
        (fun _ => sumL (S.getD r [])) (fun v hv =>
          isDescBySum_mono S hSsort r (r + v) (by omega) (by have := List.mem_range.mp hv; omega))
      rw [sumNat_const, List.length_range] at hle; exact hle
    have hUV_sum : sumL U + sumL V = sumL S_bulk := by
      rw [← sumL_append]; exact sumL_perm hUV_perm
    have hM_diff : r * sumL S_bulk + r * (M - r) * G ≤ M * sumL U := by
      have hMr : M = r + (M - r) := (Nat.add_sub_of_le (Nat.le_of_lt hrM)).symm
      have h1 : r * (M - r) * sumL (S.getD r []) + r * (M - r) * G ≤
          r * (M - r) * sumL (S.getD (r - 1) []) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hgap
      have h2 : r * sumL V ≤ r * (M - r) * sumL (S.getD r []) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left r hlo_ub
      have h3 : r * (M - r) * sumL (S.getD (r - 1) []) ≤ (M - r) * sumL U := by
        rw [Nat.mul_comm r (M - r), Nat.mul_assoc]; exact Nat.mul_le_mul_left (M - r) hhi_lb
      have h4 : r * sumL S_bulk = r * sumL U + r * sumL V := by rw [← hUV_sum, Nat.mul_add]
      have h5 : M * sumL U = r * sumL U + (M - r) * sumL U := by
        conv => lhs; rw [hMr]; rw [Nat.add_mul]
      omega
    have hSbulk_lb : n_work * (n_work + 1) ≤ 2 * sumL S_bulk + 2 * J.length * n_work := by
      have htot := sumL_perm hpermAll
      rw [sumL_append] at htot
      have hrange_sum : 2 * sumL (List.range' 1 n_work) = n_work * (n_work + 1) := by
        rw [sumL_eq_sumNat]; exact sumNat_range'_one_id n_work
      have hJ_ub : sumL J ≤ J.length * n_work := by
        rw [sumL_eq_sumNat]
        have hle := sumNat_le J id (fun _ => n_work) (fun x hx => by
          have hm := (mem_range'_iff 1 n_work x).mp (hpermAll.subset (List.mem_append_right S_bulk hx))
          simp [id]; omega)
        rwa [sumNat_const] at hle
      have h2J : 2 * sumL J ≤ 2 * J.length * n_work := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hJ_ub
      omega
    have hlen_all : S_bulk.length + J.length = n_work := by
      have := hpermAll.length_eq; simp at this; exact this
    have hUlen_le : U.length ≤ n_work := by
      have := hUV_perm.length_eq; simp at this; omega
    have hSlen_le : S_bulk.length ≤ n_work := by omega
    have h2M_ub : 2 * M * sumL U ≤ r * (n_work * n_work) + M * (1 + 2 * J.length) * n_work := by
      have h1 : 2 * M * sumL U = M * (2 * sumL U) := by rw [Nat.mul_comm 2 M, Nat.mul_assoc]
      rw [h1]
      have h2 := Nat.mul_le_mul_left M hupper
      rw [Nat.mul_add] at h2
      have h3 : M * (U.length * (U.length + 1)) = M * (U.length * U.length) + M * U.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have h4 : M * (U.length * U.length) ≤ r * (n_work * n_work) :=
        Nat.le_trans hUlen_check (Nat.mul_le_mul_left r (Nat.mul_le_mul hSlen_le hSlen_le))
      have h5 : M * U.length ≤ M * n_work := Nat.mul_le_mul_left M hUlen_le
      have h6 : M * (2 * U.length * J.length) ≤ M * (2 * J.length) * n_work := by
        have ha : M * (2 * U.length * J.length) = M * (2 * J.length) * U.length := by
          rw [Nat.mul_comm (2 * U.length) J.length, ← Nat.mul_assoc J.length 2 U.length,
              Nat.mul_comm J.length 2, ← Nat.mul_assoc M (2 * J.length) U.length]
        rw [ha]; exact Nat.mul_le_mul_left _ hUlen_le
      have h7 : M * (1 + 2 * J.length) * n_work = M * n_work + M * (2 * J.length) * n_work := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
    have h2M_lb : r * (n_work * n_work) + 2 * r * (M - r) * G ≤
        2 * M * sumL U + 2 * r * J.length * n_work := by
      have h1 := Nat.mul_le_mul_left 2 hM_diff
      have h2 := Nat.mul_le_mul_left r hSbulk_lb
      rw [Nat.mul_add] at h1
      rw [Nat.mul_add r (2 * sumL S_bulk)] at h2
      have ha : r * (n_work * (n_work + 1)) = r * (n_work * n_work) + r * n_work := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have hb : 2 * (r * sumL S_bulk) = r * (2 * sumL S_bulk) := by rw [Nat.mul_left_comm]
      have hc : r * (2 * J.length * n_work) = 2 * r * J.length * n_work := by
        rw [← Nat.mul_assoc r (2 * J.length) n_work, Nat.mul_left_comm r 2 J.length,
            ← Nat.mul_assoc 2 r J.length]
      have hd : 2 * (r * (M - r) * G) = 2 * r * (M - r) * G := by
        rw [← Nat.mul_assoc 2 (r * (M - r)) G, ← Nat.mul_assoc 2 r (M - r)]
      have he : 2 * (M * sumL U) = 2 * M * sumL U := by rw [Nat.mul_assoc]
      rw [ha, hc] at h2
      rw [hb, hd, he] at h1
      omega
    have hrMr : M ≤ 2 * r * (M - r) := by
      have h1 : M - 1 ≤ r * (M - r) := by
        have hr1' : r = (r - 1) + 1 := by omega
        have hmr1 : M - r = (M - r - 1) + 1 := by omega
        calc M - 1 = (r - 1) + (M - r - 1) + 1 := by omega
          _ ≤ (r - 1) * (M - r - 1) + (r - 1) + (M - r - 1) + 1 := by omega
          _ = ((r - 1) + 1) * ((M - r - 1) + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ = r * (M - r) := by rw [← hr1', ← hmr1]
      have h2 : M ≤ 2 * (M - 1) := by omega
      have h3 : 2 * (M - 1) ≤ 2 * (r * (M - r)) := Nat.mul_le_mul_left 2 h1
      rw [← Nat.mul_assoc] at h3
      exact Nat.le_trans h2 h3
    have hG_big : M * (1 + 2 * J.length) * n_work + 2 * r * J.length * n_work <
        2 * r * (M - r) * G := by
      have h1 : 2 * r * J.length * n_work ≤ M * (2 * J.length) * n_work := by
        have : 2 * r * J.length ≤ M * (2 * J.length) := by
          rw [Nat.mul_left_comm M 2 J.length, ← Nat.mul_assoc 2 M J.length]
          exact Nat.mul_le_mul_right J.length (Nat.mul_le_mul_left 2 (Nat.le_of_lt hrM))
        exact Nat.mul_le_mul_right n_work this
      have h2 : M * (1 + 2 * J.length) * n_work + M * (2 * J.length) * n_work =
          M * (4 * J.length + 1) * n_work := by
        rw [← Nat.add_mul, ← Nat.mul_add]
        congr 2; omega
      have h3 : M * (4 * J.length + 1) * n_work < M * G := by
        rw [Nat.mul_assoc M (4 * J.length + 1) n_work]
        have hlt : (4 * J.length + 1) * n_work < (4 * J.length + 2) * n_work := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
      have h4 : M * G ≤ 2 * r * (M - r) * G := Nat.mul_le_mul_right G hrMr
      omega
    omega
  intro j hj
  have hspan : ∀ k, k < M → sumL (S.getD 0 []) ≤ sumL (S.getD k []) + k * G := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ihk =>
      have h1 := ihk (by omega)
      have h2 := hgap_lt (k' + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at h2
      rw [Nat.succ_mul]; omega
  have hmax_min : sumL (S.getD 0 []) ≤ sumL (S.getD (M - 1) []) + M * G := by
    have h := hspan (M - 1) (by omega)
    have hMG : (M - 1) * G ≤ M * G := Nat.mul_le_mul_right G (by omega)
    omega
  have hBj_in_S : B.getD j [] ∈ S := by
    apply hSperm.symm.subset
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hBlen.symm ▸ hj), Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨pos, hpos, hpos_eq⟩ := List.mem_iff_getElem.mp hBj_in_S
  have hSpos : S.getD pos [] = B.getD j [] := by
    rw [← hpos_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  have hBj_le_max : sumL (B.getD j []) ≤ sumL (S.getD 0 []) := by
    rw [← hSpos]; exact isDescBySum_mono S hSsort 0 pos (Nat.zero_le _) hpos
  have hmin_le_Bj : sumL (S.getD (M - 1) []) ≤ sumL (B.getD j []) := by
    rw [← hSpos]; exact isDescBySum_mono S hSsort pos (M - 1) (by omega) (by omega)
  have hsumS : sumL S_bulk = sumNat (List.range M) (fun k => sumL (S.getD k [])) := by
    rw [← sumL_perm hSflat, sumL_flatten]
    have hgen : ∀ (l : List (List Nat)),
        sumNat l sumL = sumNat (List.range l.length) (fun u => sumL (l.getD u [])) := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha =>
        simp only [sumNat, List.length_cons]
        have hr0 : ∀ k (f : Nat → Nat),
            sumNat (List.range (k + 1)) f = f 0 + sumNat (List.range k) (fun u => f (u + 1)) := by
          intro k f; induction k with
          | zero => simp [List.range_succ, sumNat]
          | succ m ihm =>
            rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ihm,
                List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]; omega
        rw [hr0]; simp only [List.getD_cons_zero, List.getD_cons_succ, iha]
    rw [hgen S, hSlen]
  have hSbulk_ge_min : M * sumL (S.getD (M - 1) []) ≤ sumL S_bulk := by
    rw [hsumS]
    have hle := sumNat_le (List.range M) (fun _ => sumL (S.getD (M - 1) []))
      (fun k => sumL (S.getD k [])) (fun k hk =>
        isDescBySum_mono S hSsort k (M - 1) (by have := List.mem_range.mp hk; omega) (by omega))
    rwa [sumNat_const, List.length_range] at hle
  have hSbulk_le_max : sumL S_bulk ≤ M * sumL (S.getD 0 []) := by
    rw [hsumS]
    have hle := sumNat_le (List.range M) (fun k => sumL (S.getD k []))
      (fun _ => sumL (S.getD 0 [])) (fun k hk =>
        isDescBySum_mono S hSsort 0 k (Nat.zero_le _) (by have := List.mem_range.mp hk; omega))
    rwa [sumNat_const, List.length_range] at hle
  have hM_span : M * sumL (S.getD 0 []) ≤ M * sumL (S.getD (M - 1) []) + M * (M * G) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left M hmax_min
  have hM_Bj_le : M * sumL (B.getD j []) ≤ M * sumL (S.getD 0 []) :=
    Nat.mul_le_mul_left M hBj_le_max
  have hM_Bj_ge : M * sumL (S.getD (M - 1) []) ≤ M * sumL (B.getD j []) :=
    Nat.mul_le_mul_left M hmin_le_Bj
  have hassoc : M * M * G = M * (M * G) := Nat.mul_assoc M M G
  rw [hassoc]
  exact ⟨by omega, by omega⟩

/-! ============================================================================
    SECTION 6: Two-Pointer Greedy Straight-Line Ordering & Interval Counting
    ============================================================================ -/

def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertAsc x as

def sortAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertAsc x (sortAsc xs)

def isAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≤ b ∧ isAsc (b :: t)

private theorem insertAsc_perm (x : Nat) (l : List Nat) : (insertAsc x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    simp only [insertAsc]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons a ih).trans (List.Perm.swap x a as)

theorem sortAsc_perm (l : List Nat) : (sortAsc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertAsc_perm x (sortAsc xs)).trans (List.Perm.cons x ih)

private theorem insertAsc_sorted (x : Nat) (l : List Nat) (hl : isAsc l) :
    isAsc (insertAsc x l) := by
  induction l with
  | nil => trivial
  | cons a as ih =>
    simp only [insertAsc]
    split
    · next h => exact ⟨h, hl⟩
    · next h =>
      cases as with
      | nil => exact ⟨Nat.le_of_not_le h, trivial⟩
      | cons b bs =>
        have ⟨hab, htail⟩ := hl
        have hih := ih htail
        simp only [insertAsc] at hih ⊢
        by_cases hxb : x ≤ b
        · simp only [hxb, ↓reduceIte] at hih ⊢
          exact ⟨Nat.le_of_not_le h, hih⟩
        · simp only [hxb, ↓reduceIte] at hih ⊢
          exact ⟨hab, hih⟩

theorem sortAsc_sorted (l : List Nat) : isAsc (sortAsc l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertAsc_sorted x (sortAsc xs) ih

private theorem isAsc_tail (x : Nat) (xs : List Nat) (h : isAsc (x :: xs)) : isAsc xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem isAsc_head_le (x : Nat) (xs : List Nat) (h : isAsc (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    intro y hy
    cases hy with
    | head => exact h.1
    | tail _ hmem => exact Nat.le_trans h.1 (ih b h.2 y hmem)

private theorem isAsc_head_le_sumL (x : Nat) (xs : List Nat) (h : isAsc (x :: xs)) :
    (xs.length + 1) * x ≤ sumL (x :: xs) := by
  have hle : ∀ y ∈ x :: xs, x ≤ y := by
    intro y hy
    cases hy with
    | head => exact Nat.le_refl x
    | tail _ hm => exact isAsc_head_le x xs h y hm
  have hsum := sumNat_le (x :: xs) (fun _ => x) id hle
  rw [sumNat_const, ← sumL_eq_sumNat, List.length_cons] at hsum
  exact hsum

private theorem list_nonempty_snoc (l : List Nat) (hne : l ≠ []) :
    ∃ pre x, l = pre ++ [x] := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨pre, x, hpre⟩ := ih (by simp)
      exact ⟨a :: pre, x, by simp [hpre]⟩

private theorem isAsc_snoc_left (pre : List Nat) (x : Nat) (h : isAsc (pre ++ [x])) :
    isAsc pre := by
  induction pre with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      simp only [List.cons_append, isAsc] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isAsc_snoc_le (pre : List Nat) (x : Nat) (h : isAsc (pre ++ [x])) :
    ∀ y ∈ pre, y ≤ x := by
  induction pre with
  | nil => intro y hy; cases hy
  | cons a as ih =>
    intro y hy
    cases hy with
    | head =>
      exact isAsc_head_le a (as ++ [x]) (by simpa [List.cons_append] using h) x
        (List.mem_append_right as (List.Mem.head _))
    | tail _ hm =>
      have htail : isAsc (as ++ [x]) := isAsc_tail a (as ++ [x]) (by simpa [List.cons_append] using h)
      exact ih htail y hm

private theorem isAsc_snoc_sumL (pre : List Nat) (x : Nat) (h : isAsc (pre ++ [x])) :
    sumL (pre ++ [x]) ≤ (pre.length + 1) * x := by
  have hle : ∀ y ∈ pre ++ [x], y ≤ x := by
    intro y hy
    cases List.mem_append.mp hy with
    | inl hpre => exact isAsc_snoc_le pre x h y hpre
    | inr hx => cases hx with | head => exact Nat.le_refl x | tail _ h0 => cases h0
  have hsum := sumNat_le (pre ++ [x]) id (fun _ => x) hle
  rw [sumNat_const, ← sumL_eq_sumNat, List.length_append, List.length_singleton] at hsum
  exact hsum

/-- **Theorem 6.1 (`greedy_linear_order`):**
    Any finite list `xs` of naturals in `[0, n]` can be reordered as `ord.Perm xs` so that
    EVERY prefix sum lies within `± n` of the straight line `k · (sumL xs / xs.length)`:
      `∀ k ≤ xs.length, |c · sumL (ord.take k) - k · sumL xs| ≤ c · n`. -/
theorem greedy_linear_order (n : Nat) (xs : List Nat) (hbnd : ∀ x ∈ xs, x ≤ n) :
    ∃ ord : List Nat,
      ord.Perm xs ∧
      ∀ k ≤ xs.length,
        xs.length * sumL (ord.take k) ≤ k * sumL xs + xs.length * n ∧
        k * sumL xs ≤ xs.length * sumL (ord.take k) + xs.length * n := by
  let c := xs.length
  let S := sumL xs
  have hS_le_cn : S ≤ c * n := by
    have h := sumNat_le xs id (fun _ => n) hbnd
    rwa [sumNat_const, ← sumL_eq_sumNat] at h
  have hstep : ∀ (m : Nat) (rem : List Nat) (t P : Nat),
      rem.length = m →
      t + m = c →
      P + sumL rem = S →
      isAsc rem →
      (∀ x ∈ rem, x ≤ n) →
      c * P ≤ t * S + c * n →
      t * S ≤ c * P + c * n →
      ∃ suf : List Nat,
        suf.Perm rem ∧
        ∀ k ≤ m,
          c * (P + sumL (suf.take k)) ≤ (t + k) * S + c * n ∧
          (t + k) * S ≤ c * (P + sumL (suf.take k)) + c * n := by
    intro m
    induction m with
    | zero =>
      intro rem t P hlen _ _ _ _ hlo hhi
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨[], List.Perm.nil, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.take_zero, sumL, Nat.add_zero]
      exact ⟨hlo, hhi⟩
    | succ m' ih =>
      intro rem t P hlen htm hPS hasc hrem_bnd hlo hhi
      have hne : rem ≠ [] := by intro h0; subst h0; simp at hlen
      by_cases hcmp : c * P ≤ t * S
      · obtain ⟨pre, x, hsnoc⟩ := list_nonempty_snoc rem hne
        have hpre_len : pre.length = m' := by
          rw [hsnoc, List.length_append, List.length_singleton] at hlen; omega
        have hx_le_n : x ≤ n := hrem_bnd x (by rw [hsnoc]; exact List.mem_append_right pre (List.Mem.head _))
        have hpre_bnd : ∀ y ∈ pre, y ≤ n := fun y hy =>
          hrem_bnd y (by rw [hsnoc]; exact List.mem_append_left [x] hy)
        have hpre_asc : isAsc pre := isAsc_snoc_left pre x (hsnoc ▸ hasc)
        have hsum_rem : sumL rem = sumL pre + x := by
          rw [hsnoc, sumL_append, sumL, sumL, Nat.add_zero]
        have hR_le : sumL rem ≤ (m' + 1) * x := by
          rw [hsnoc, ← hpre_len]; exact isAsc_snoc_sumL pre x (hsnoc ▸ hasc)
        have hS_le_cx : S ≤ c * x := by
          have h1 : (m' + 1) * S + t * S = c * S := by rw [← Nat.add_mul, Nat.add_comm (m' + 1) t, htm]
          have h2 : c * S = c * P + c * sumL rem := by rw [← hPS, Nat.mul_add]
          have h3 : (m' + 1) * S ≤ c * sumL rem := by omega
          have h4 : c * sumL rem ≤ (m' + 1) * (c * x) := by
            rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left c hR_le
          exact Nat.le_of_mul_le_mul_left (Nat.le_trans h3 h4) (Nat.succ_pos m')
        have hlo' : c * (P + x) ≤ (t + 1) * S + c * n := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          have hcx : c * x ≤ c * n := Nat.mul_le_mul_left c hx_le_n
          omega
        have hhi' : (t + 1) * S ≤ c * (P + x) + c * n := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨suf, hsuf_perm, hsuf_lin⟩ :=
          ih pre (t + 1) (P + x) hpre_len (by omega) (by omega) hpre_asc hpre_bnd hlo' hhi'
        refine ⟨x :: suf, ?_, ?_⟩
        · have h1 : (x :: suf).Perm (x :: pre) := List.Perm.cons x hsuf_perm
          have h2 : (x :: pre).Perm (pre ++ [x]) := by
            have := List.perm_append_comm (l₁ := [x]) (l₂ := pre)
            simpa using this
          exact (h1.trans h2).trans (by rw [hsnoc])
        · intro k hk
          cases k with
          | zero =>
            simp only [List.take_zero, sumL, Nat.add_zero]
            exact ⟨hlo, hhi⟩
          | succ k' =>
            simp only [List.take_succ_cons, sumL]
            have h := hsuf_lin k' (by omega)
            have hp : P + (x + sumL (suf.take k')) = (P + x) + sumL (suf.take k') := by omega
            have ht : t + (k' + 1) = (t + 1) + k' := by omega
            rw [hp, ht]; exact h
      · cases hrem : rem with
        | nil => exact absurd hrem hne
        | cons x rest =>
          have hrest_len : rest.length = m' := by rw [hrem, List.length_cons] at hlen; omega
          have hrest_asc : isAsc rest := isAsc_tail x rest (hrem ▸ hasc)
          have hrest_bnd : ∀ y ∈ rest, y ≤ n := fun y hy =>
            hrem_bnd y (by rw [hrem]; exact List.Mem.tail x hy)
          have hsum_rem : sumL rem = x + sumL rest := by rw [hrem, sumL]
          have hR_ge : (m' + 1) * x ≤ sumL rem := by
            rw [hrem, ← hrest_len]; exact isAsc_head_le_sumL x rest (hrem ▸ hasc)
          have hcx_le_S : c * x ≤ S := by
            have h1 : (m' + 1) * S + t * S = c * S := by rw [← Nat.add_mul, Nat.add_comm (m' + 1) t, htm]
            have h2 : c * S = c * P + c * sumL rem := by rw [← hPS, Nat.mul_add]
            have h3 : c * sumL rem ≤ (m' + 1) * S := by omega
            have h4 : (m' + 1) * (c * x) ≤ c * sumL rem := by
              rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left c hR_ge
            exact Nat.le_of_mul_le_mul_left (Nat.le_trans h4 h3) (Nat.succ_pos m')
          have hlo' : c * (P + x) ≤ (t + 1) * S + c * n := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
            omega
          have hhi' : (t + 1) * S ≤ c * (P + x) + c * n := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
            omega
          obtain ⟨suf, hsuf_perm, hsuf_lin⟩ :=
            ih rest (t + 1) (P + x) hrest_len (by omega) (by omega) hrest_asc hrest_bnd hlo' hhi'
          refine ⟨x :: suf, ?_, ?_⟩
          · exact List.Perm.cons x hsuf_perm
          · intro k hk
            cases k with
            | zero =>
              simp only [List.take_zero, sumL, Nat.add_zero]
              exact ⟨hlo, hhi⟩
            | succ k' =>
              simp only [List.take_succ_cons, sumL]
              have h := hsuf_lin k' (by omega)
              have hp : P + (x + sumL (suf.take k')) = (P + x) + sumL (suf.take k') := by omega
              have ht : t + (k' + 1) = (t + 1) + k' := by omega
              rw [hp, ht]; exact h
  let sxs := sortAsc xs
  have hs_perm : sxs.Perm xs := sortAsc_perm xs
  have hs_len : sxs.length = c := hs_perm.length_eq
  have hs_sum : sumL sxs = S := sumL_perm hs_perm
  have hs_bnd : ∀ x ∈ sxs, x ≤ n := fun x hx => hbnd x (hs_perm.subset hx)
  obtain ⟨ord, hord_perm, hord_lin⟩ :=
    hstep c sxs 0 0 hs_len (Nat.zero_add c) (Nat.zero_add _ ▸ hs_sum)
      (sortAsc_sorted xs) hs_bnd (by simp) (by simp)
  refine ⟨ord, hord_perm.trans hs_perm, ?_⟩
  intro k hk
  have h := hord_lin k hk
  simp only [Nat.zero_add] at h
  exact h

/-- Reorder every cell of a list of cells with the greedy straight-line order. -/
theorem greedy_linear_order_all (n : Nat) (B : List (List Nat))
    (hbnd : ∀ b ∈ B, ∀ x ∈ b, x ≤ n) :
    ∃ B_ord : List (List Nat),
      B_ord.length = B.length ∧
      (∀ j < B.length, (B_ord.getD j []).Perm (B.getD j [])) ∧
      B_ord.flatten.Perm B.flatten ∧
      (∀ j < B.length, ∀ k ≤ (B_ord.getD j []).length,
        (B_ord.getD j []).length * sumL ((B_ord.getD j []).take k) ≤
          k * sumL (B_ord.getD j []) + (B_ord.getD j []).length * n ∧
        k * sumL (B_ord.getD j []) ≤
          (B_ord.getD j []).length * sumL ((B_ord.getD j []).take k) + (B_ord.getD j []).length * n) := by
  induction B with
  | nil =>
    exact ⟨[], rfl, fun _ hj => by simp at hj, List.Perm.nil, fun _ hj => by simp at hj⟩
  | cons b bs ih =>
    obtain ⟨ord, hord_perm, hord_lin⟩ :=
      greedy_linear_order n b (hbnd b (List.Mem.head _))
    obtain ⟨bs_ord, hbs_len, hbs_perm, hbs_flat, hbs_lin⟩ :=
      ih (fun b' hb' => hbnd b' (List.Mem.tail _ hb'))
    refine ⟨ord :: bs_ord, by simp [hbs_len], ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hord_perm
      | succ j' => exact hbs_perm j' (by simp at hj; omega)
    · simp only [List.flatten_cons]
      exact List.Perm.append hord_perm hbs_flat
    · intro j hj k hk
      cases j with
      | zero =>
        simp only [List.getD_cons_zero] at hk ⊢
        have hlen := hord_perm.length_eq
        have hsum := sumL_perm hord_perm
        rw [hlen, hsum]
        exact hord_lin k (hlen ▸ hk)
      | succ j' =>
        simp only [List.getD_cons_succ] at hk ⊢
        exact hbs_lin j' (by simp at hj; omega) k hk

private theorem nodup_length_le_of_subset (A B : List Nat) (hndA : A.Nodup)
    (hsub : ∀ z ∈ A, z ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨hanot, hndAs⟩ := List.nodup_cons.mp hndA
    have haB : a ∈ B := hsub a (List.Mem.head _)
    have hpermB : B.Perm (a :: B.erase a) := List.perm_cons_erase haB
    have hsub' : ∀ z ∈ as, z ∈ B.erase a := by
      intro z hz
      have hza : z ≠ a := fun heq => hanot (heq ▸ hz)
      cases hpermB.subset (hsub z (List.Mem.tail _ hz)) with
      | head => exact absurd rfl hza
      | tail _ hm => exact hm
    have h1 := ih (B.erase a) hndAs hsub'
    have hlenB := hpermB.length_eq
    simp only [List.length_cons] at hlenB ⊢
    omega

/-- **Theorem 6.2 (`linear_interval_count`):**
    Pure-`Nat`, zero-`+1`-error interval counting along any greedy-ordered cell `ord`:
    if `0 < n`, `0 < S = sumL ord`, `∀ x ∈ ord, x ≤ n`, `L + 3 * n ≤ R`, `R ≤ S`,
    and `|c · P(k) - k · S| ≤ c · n` for all `k ≤ c`, then
      `c · (R - L - 3 · n) ≤ S · #{k < c : L ≤ P(k) ≤ R}`. -/
theorem linear_interval_count (n : Nat) (hn : 0 < n) (ord : List Nat)
    (hS : 0 < sumL ord) (hbnd : ∀ x ∈ ord, x ≤ n)
    (hlin : ∀ k ≤ ord.length,
      ord.length * sumL (ord.take k) ≤ k * sumL ord + ord.length * n ∧
      k * sumL ord ≤ ord.length * sumL (ord.take k) + ord.length * n)
    (L R : Nat) (hLR : L + 3 * n ≤ R) (hRS : R ≤ sumL ord) :
    ord.length * (R - L - 3 * n) ≤
      sumL ord * ((List.range ord.length).filter
        (fun k => decide (L ≤ sumL (ord.take k) ∧ sumL (ord.take k) ≤ R))).length := by
  let c := ord.length
  let S := sumL ord
  have hS_le_cn : S ≤ c * n := by
    have h := sumNat_le ord id (fun _ => n) hbnd
    rwa [sumNat_const, ← sumL_eq_sumNat] at h
  have hc_pos : 0 < c := by
    by_cases hc0 : c = 0
    · rw [hc0, Nat.zero_mul] at hS_le_cn; omega
    · exact Nat.pos_of_ne_zero hc0
  let kLo := (c * (L + n) + S - 1) / S
  let kHi := (c * (R - n)) / S
  have hkLo_lb : c * (L + n) ≤ kLo * S := by
    have hdm : S * kLo + (c * (L + n) + S - 1) % S = c * (L + n) + S - 1 :=
      Nat.div_add_mod (c * (L + n) + S - 1) S
    have hmod : (c * (L + n) + S - 1) % S < S := Nat.mod_lt _ hS
    have hcomm : S * kLo = kLo * S := Nat.mul_comm S kLo
    omega
  have hkLo_ub : kLo * S ≤ c * (L + n) + S := by
    have hdm : S * kLo + (c * (L + n) + S - 1) % S = c * (L + n) + S - 1 :=
      Nat.div_add_mod (c * (L + n) + S - 1) S
    have hcomm : S * kLo = kLo * S := Nat.mul_comm S kLo
    omega
  have hkHi_ub : kHi * S ≤ c * (R - n) := by
    have hdm : S * kHi + (c * (R - n)) % S = c * (R - n) :=
      Nat.div_add_mod (c * (R - n)) S
    have hcomm : S * kHi = kHi * S := Nat.mul_comm S kHi
    omega
  have hkHi_lb : c * (R - n) < (kHi + 1) * S := by
    have hdm : S * kHi + (c * (R - n)) % S = c * (R - n) :=
      Nat.div_add_mod (c * (R - n)) S
    have hmod : (c * (R - n)) % S < S := Nat.mod_lt _ hS
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm kHi S]
    omega
  have hkHi_lt_c : kHi < c := by
    have hlt : c * (R - n) < c * S := Nat.mul_lt_mul_of_pos_left (by omega) hc_pos
    have hlt2 : kHi * S < c * S := Nat.lt_of_le_of_lt hkHi_ub hlt
    exact Nat.lt_of_mul_lt_mul_right hlt2
  let filt := (List.range c).filter (fun k => decide (L ≤ sumL (ord.take k) ∧ sumL (ord.take k) ≤ R))
  have hcnt_ge : kHi + 1 ≤ filt.length + kLo := by
    by_cases horder : kLo ≤ kHi
    · let seg := List.range' kLo (kHi + 1 - kLo)
      have hsub : ∀ k ∈ seg, k ∈ filt := by
        intro k hk
        have hkb := (mem_range'_iff kLo (kHi + 1 - kLo) k).mp hk
        have hkc : k < c := by omega
        have hlk : c * sumL (ord.take k) ≤ k * S + c * n ∧ k * S ≤ c * sumL (ord.take k) + c * n :=
          hlin k (Nat.le_of_lt hkc)
        have hL_le : L ≤ sumL (ord.take k) := by
          have hkS : c * (L + n) ≤ k * S :=
            Nat.le_trans hkLo_lb (Nat.mul_le_mul_right S hkb.1)
          have hmul : c * L + c * n ≤ c * sumL (ord.take k) + c * n := by
            rw [← Nat.mul_add]; exact Nat.le_trans hkS hlk.2
          exact Nat.le_of_mul_le_mul_left (by omega) hc_pos
        have hR_ge : sumL (ord.take k) ≤ R := by
          have hkS : k * S ≤ c * (R - n) :=
            Nat.le_trans (Nat.mul_le_mul_right S (by omega)) hkHi_ub
          have hmul : c * sumL (ord.take k) ≤ c * R := by
            have h1 : c * (R - n) + c * n = c * R := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          exact Nat.le_of_mul_le_mul_left hmul hc_pos
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hkc, decide_eq_true ⟨hL_le, hR_ge⟩⟩
      have hlen := nodup_length_le_of_subset seg filt (nodup_range' kLo (kHi + 1 - kLo)) hsub
      rw [List.length_range'] at hlen
      omega
    · omega
  have hmul_S : (kHi + 1) * S ≤ filt.length * S + kLo * S := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right S hcnt_ge
  have hmul_sub : c * (R - L - 3 * n) + c * (L + n) + c * n = c * (R - n) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1; omega
  have hcomm_filt : filt.length * S = S * filt.length := Nat.mul_comm filt.length S
  change c * (R - L - 3 * n) ≤ S * filt.length
  omega

/-! ============================================================================
    SECTION 7: 3-Zone Disjoint Binary+Coarse Shift Gadget & Permutation Assembly
    ============================================================================ -/

theorem pow2_gt (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem sq_le_four_pow2 (b : Nat) : b * b ≤ 4 * 2 ^ b := by
  induction b with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      cases m' with
      | zero => decide
      | succ m'' =>
        cases m'' with
        | zero => decide
        | succ k =>
          have hstep : (k + 3 + 1) * (k + 3 + 1) ≤ 2 * ((k + 3) * (k + 3)) := by
            have h1 : (k + 3 + 1) * (k + 3 + 1) = (k + 3) * (k + 3) + 2 * (k + 3) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have h2 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          have hpow : 4 * 2 ^ (k + 3 + 1) = 2 * (4 * 2 ^ (k + 3)) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 3)) 2, Nat.mul_left_comm]
          rw [hpow]
          exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ih)

def findB0Aux (M : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel + 1, b => if M ≤ 2 ^ b then b else findB0Aux M fuel (b + 1)

def b0Of (M : Nat) : Nat := findB0Aux M M 0

theorem b0Of_spec (M : Nat) :
    b0Of M ≤ M ∧ M ≤ 2 ^ (b0Of M) ∧ ∀ b < b0Of M, 2 ^ b < M := by
  have haux : ∀ fuel b, M ≤ 2 ^ (b + fuel) → (∀ k < b, 2 ^ k < M) →
      findB0Aux M fuel b ≤ b + fuel ∧
      M ≤ 2 ^ (findB0Aux M fuel b) ∧
      ∀ k < findB0Aux M fuel b, 2 ^ k < M := by
    intro fuel
    induction fuel with
    | zero =>
      intro b hM hlt
      simp only [findB0Aux, Nat.add_zero] at hM ⊢
      exact ⟨Nat.le_refl b, hM, hlt⟩
    | succ f ih =>
      intro b hM hlt
      simp only [findB0Aux]
      by_cases hc : M ≤ 2 ^ b
      · simp only [hc, ↓reduceIte]
        exact ⟨by omega, trivial, hlt⟩
      · simp only [hc, ↓reduceIte]
        have hlt' : ∀ k < b + 1, 2 ^ k < M := by
          intro k hk
          by_cases hkb : k = b
          · subst hkb; omega
          · exact hlt k (by omega)
        have hM' : M ≤ 2 ^ (b + 1 + f) := by
          have : b + 1 + f = b + (f + 1) := by omega
          rwa [this]
        have ⟨h1, h2, h3⟩ := ih (b + 1) hM' hlt'
        exact ⟨by omega, h2, h3⟩
  have hM : M ≤ 2 ^ (0 + M) := by simp; exact Nat.le_of_lt (pow2_gt M)
  have ⟨h1, h2, h3⟩ := haux M 0 hM (fun _ hk => by omega)
  simpa [b0Of] using And.intro h1 (And.intro h2 h3)

def findMaxBAux (n M Q' : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel + 1, b =>
    if 2 * M * M * M + 4 * 2 ^ (b + 1) + Q' ≤ n then findMaxBAux n M Q' fuel (b + 1) else b

def maxBOf (n M Q' : Nat) : Nat := findMaxBAux n M Q' n 0

theorem maxBOf_spec (n M Q' : Nat) (hn : 2 * M * M * M + 4 + Q' ≤ n) :
    2 * M * M * M + 4 * 2 ^ (maxBOf n M Q') + Q' ≤ n ∧
    n < 2 * M * M * M + 4 * 2 ^ (maxBOf n M Q' + 1) + Q' := by
  have haux : ∀ fuel b,
      2 * M * M * M + 4 * 2 ^ b + Q' ≤ n →
      n < 2 * M * M * M + 4 * 2 ^ (b + fuel + 1) + Q' →
      2 * M * M * M + 4 * 2 ^ (findMaxBAux n M Q' fuel b) + Q' ≤ n ∧
      n < 2 * M * M * M + 4 * 2 ^ (findMaxBAux n M Q' fuel b + 1) + Q' := by
    intro fuel
    induction fuel with
    | zero =>
      intro b hle hlt
      simp only [findMaxBAux, Nat.add_zero] at hlt ⊢
      exact ⟨hle, hlt⟩
    | succ f ih =>
      intro b hle hlt
      simp only [findMaxBAux]
      by_cases hc : 2 * M * M * M + 4 * 2 ^ (b + 1) + Q' ≤ n
      · simp only [hc, ↓reduceIte]
        have hlt' : n < 2 * M * M * M + 4 * 2 ^ (b + 1 + f + 1) + Q' := by
          have : b + 1 + f + 1 = b + (f + 1) + 1 := by omega
          rwa [this]
        exact ih (b + 1) hc hlt'
      · simp only [hc, ↓reduceIte]
        exact ⟨hle, Nat.lt_of_not_le hc⟩
  have hlt0 : n < 2 * M * M * M + 4 * 2 ^ (0 + n + 1) + Q' := by
    have hp := pow2_gt (n + 1)
    simp only [Nat.zero_add]; omega
  exact haux n 0 (by simpa using hn) hlt0

/-- Binary expansion identity: `∑_{b < B} ((r / 2^b) % 2) * 2^b = r` for `r < 2^B`. -/
theorem bin_expand (B r : Nat) (hr : r < 2 ^ B) :
    sumNat (List.range B) (fun b => ((r / 2 ^ b) % 2) * 2 ^ b) = r := by
  induction B generalizing r with
  | zero => simp at hr; subst hr; rfl
  | succ m ih =>
    have hr0 : ∀ k (f : Nat → Nat),
        sumNat (List.range (k + 1)) f = f 0 + sumNat (List.range k) (fun b => f (b + 1)) := by
      intro k f; induction k with
      | zero => simp [List.range_succ, sumNat]
      | succ t iht =>
        rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, iht,
            List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]; omega
    rw [hr0]
    have hdiv : ∀ b, r / 2 ^ (b + 1) = (r / 2) / 2 ^ b := by
      intro b
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.div_div_eq_div_mul]
    have hcongr : sumNat (List.range m) (fun b => ((r / 2 ^ (b + 1)) % 2) * 2 ^ (b + 1)) =
        2 * sumNat (List.range m) (fun b => (((r / 2) / 2 ^ b) % 2) * 2 ^ b) := by
      rw [← sumNat_mul_left]
      apply sumNat_congr; intro b _
      rw [hdiv b, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ b) 2, Nat.mul_left_comm]
    rw [hcongr]
    have hr2 : r / 2 < 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hr
      exact Nat.div_lt_of_lt_mul hr
    rw [ih (r / 2) hr2]
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one]
    have hdm := Nat.div_add_mod r 2
    omega

/-- Coarse step sum identity: `∑_{t < C} (if t < qc then S else 0) = qc * S` for `qc ≤ C`. -/
theorem coarse_expand (C qc S : Nat) (hq : qc ≤ C) :
    sumNat (List.range C) (fun t => if t < qc then S else 0) = qc * S := by
  induction C with
  | zero =>
    have hq0 : qc = 0 := by omega
    rw [hq0]; simp [sumNat]
  | succ m ih =>
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
    by_cases hqm : qc ≤ m
    · have hnot : ¬(m < qc) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih hqm
    · have heq : qc = m + 1 := by omega
      subst heq
      have hlt : m < m + 1 := Nat.lt_succ_self m
      simp only [hlt, ↓reduceIte]
      have hall : sumNat (List.range m) (fun t => if t < m + 1 then S else 0) =
          sumNat (List.range m) (fun _ => S) := by
        apply sumNat_congr; intro t ht
        have := List.mem_range.mp ht
        simp [show t < m + 1 by omega]
      rw [hall, sumNat_const, List.length_range, Nat.add_mul, Nat.one_mul]
      omega

/-- 3-Zone binary gadget pair for bit `b < B_bits` and cell `j < M`. -/
def binPair (M b0 b j : Nat) : Nat × Nat :=
  if b < b0 then
    let idx := b * M + j
    let x := 2 * M * idx + 1
    (x, x + 2 ^ b)
  else
    let x := 2 * M * M * M + 2 * 2 ^ b + j
    (x, x + 2 ^ b)

/-- Zone 3 coarse gadget pair for copy `t < C` and cell `j < M`. -/
def coarsePair (M B_bits t j : Nat) : Nat × Nat :=
  let idx := t * M + j
  let x := 2 * M * M * M + 2 * 2 ^ B_bits + idx
  (x, x + 2 ^ B_bits)

def cellPairs (M b0 B_bits C j : Nat) : List (Nat × Nat) :=
  ((List.range B_bits).map (fun b => binPair M b0 b j)) ++
  ((List.range C).map (fun t => coarsePair M B_bits t j))

def cellGadgetElems (M b0 B_bits C j : Nat) : List Nat :=
  (cellPairs M b0 B_bits C j).flatMap (fun p => [p.1, p.2])

def allGadgetElems (M b0 B_bits C : Nat) : List Nat :=
  (List.range M).flatMap (fun j => cellGadgetElems M b0 B_bits C j)

def basePreSum (M b0 B_bits C j : Nat) : Nat :=
  sumL ((cellPairs M b0 B_bits C j).map Prod.fst)

def cellGadgetSum (M b0 B_bits C j : Nat) : Nat :=
  sumL (cellGadgetElems M b0 B_bits C j)

def preCell (M b0 B_bits C j d : Nat) : List Nat :=
  let S_step := 2 ^ B_bits
  let qc := d / S_step
  let rb := d % S_step
  ((List.range B_bits).map (fun b =>
    let p := binPair M b0 b j
    if (rb / 2 ^ b) % 2 == 1 then p.2 else p.1)) ++
  ((List.range C).map (fun t =>
    let p := coarsePair M B_bits t j
    if t < qc then p.2 else p.1))

def postCell (M b0 B_bits C j d : Nat) : List Nat :=
  let S_step := 2 ^ B_bits
  let qc := d / S_step
  let rb := d % S_step
  ((List.range B_bits).map (fun b =>
    let p := binPair M b0 b j
    if (rb / 2 ^ b) % 2 == 1 then p.1 else p.2)) ++
  ((List.range C).map (fun t =>
    let p := coarsePair M B_bits t j
    if t < qc then p.1 else p.2))

theorem preCell_length (M b0 B_bits C j d : Nat) :
    (preCell M b0 B_bits C j d).length = B_bits + C := by
  simp [preCell]

theorem postCell_length (M b0 B_bits C j d : Nat) :
    (postCell M b0 B_bits C j d).length = B_bits + C := by
  simp [postCell]

private theorem zip_perm_flatMap {α : Type} (l : List α) (f g : α → Nat) :
    (l.map f ++ l.map g).Perm (l.flatMap (fun a => [f a, g a])) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    have h1 : (f a :: (as.map f ++ g a :: as.map g)).Perm (f a :: g a :: (as.map f ++ as.map g)) :=
      List.Perm.cons (f a) List.perm_middle
    exact h1.trans (List.Perm.cons (f a) (List.Perm.cons (g a) ih))

theorem prePost_perm (M b0 B_bits C j d : Nat) :
    (preCell M b0 B_bits C j d ++ postCell M b0 B_bits C j d).Perm
      (cellGadgetElems M b0 B_bits C j) := by
  unfold preCell postCell cellGadgetElems cellPairs
  dsimp only
  let S_step := 2 ^ B_bits
  let qc := d / S_step
  let rb := d % S_step
  let f1 := fun b => let p := binPair M b0 b j; if (rb / 2 ^ b) % 2 == 1 then p.2 else p.1
  let g1 := fun b => let p := binPair M b0 b j; if (rb / 2 ^ b) % 2 == 1 then p.1 else p.2
  let f2 := fun t => let p := coarsePair M B_bits t j; if t < qc then p.2 else p.1
  let g2 := fun t => let p := coarsePair M B_bits t j; if t < qc then p.1 else p.2
  change (((List.range B_bits).map f1 ++ (List.range C).map f2) ++
          ((List.range B_bits).map g1 ++ (List.range C).map g2)).Perm
         (((List.range B_bits).map (fun b => binPair M b0 b j) ++
           (List.range C).map (fun t => coarsePair M B_bits t j)).flatMap (fun p => [p.1, p.2]))
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have hre : (((List.range B_bits).map f1 ++ (List.range C).map f2) ++
              ((List.range B_bits).map g1 ++ (List.range C).map g2)).Perm
             (((List.range B_bits).map f1 ++ (List.range B_bits).map g1) ++
              ((List.range C).map f2 ++ (List.range C).map g2)) := by
    have h1 : (((List.range B_bits).map f1 ++ (List.range C).map f2) ++
               ((List.range B_bits).map g1 ++ (List.range C).map g2)).Perm
              ((List.range B_bits).map f1 ++ (((List.range C).map f2 ++ (List.range B_bits).map g1) ++
               (List.range C).map g2)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    have h2 : (((List.range C).map f2 ++ (List.range B_bits).map g1) ++ (List.range C).map g2).Perm
              (((List.range B_bits).map g1 ++ (List.range C).map f2) ++ (List.range C).map g2) :=
      List.Perm.append_right _ List.perm_append_comm
    have h3 : ((List.range B_bits).map f1 ++
               (((List.range B_bits).map g1 ++ (List.range C).map f2) ++ (List.range C).map g2)).Perm
              (((List.range B_bits).map f1 ++ (List.range B_bits).map g1) ++
               ((List.range C).map f2 ++ (List.range C).map g2)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    exact (h1.trans (List.Perm.append_left _ h2)).trans h3
  have hp1 : ((List.range B_bits).map f1 ++ (List.range B_bits).map g1).Perm
      ((List.range B_bits).flatMap (fun b => [(binPair M b0 b j).1, (binPair M b0 b j).2])) := by
    refine (zip_perm_flatMap (List.range B_bits) f1 g1).trans ?_
    have hswap : ∀ l : List Nat,
        (l.flatMap (fun b => [f1 b, g1 b])).Perm
        (l.flatMap (fun b => [(binPair M b0 b j).1, (binPair M b0 b j).2])) := by
      intro l; induction l with
      | nil => exact List.Perm.nil
      | cons b bs ih =>
        simp only [List.flatMap_cons]
        have hpair : [f1 b, g1 b].Perm [(binPair M b0 b j).1, (binPair M b0 b j).2] := by
          simp only [f1, g1]
          by_cases hc : ((rb / 2 ^ b) % 2 == 1) = true
          · simp only [hc, ↓reduceIte]; exact List.Perm.swap _ _ []
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact List.Perm.refl _
        exact List.Perm.append hpair ih
    exact hswap (List.range B_bits)
  have hp2 : ((List.range C).map f2 ++ (List.range C).map g2).Perm
      ((List.range C).flatMap (fun t => [(coarsePair M B_bits t j).1, (coarsePair M B_bits t j).2])) := by
    refine (zip_perm_flatMap (List.range C) f2 g2).trans ?_
    have hswap : ∀ l : List Nat,
        (l.flatMap (fun t => [f2 t, g2 t])).Perm
        (l.flatMap (fun t => [(coarsePair M B_bits t j).1, (coarsePair M B_bits t j).2])) := by
      intro l; induction l with
      | nil => exact List.Perm.nil
      | cons t ts ih =>
        simp only [List.flatMap_cons]
        have hpair : [f2 t, g2 t].Perm [(coarsePair M B_bits t j).1, (coarsePair M B_bits t j).2] := by
          simp only [f2, g2]
          by_cases hc : t < qc
          · simp only [hc, ↓reduceIte]; exact List.Perm.swap _ _ []
          · simp only [hc, ↓reduceIte]; exact List.Perm.refl _
        exact List.Perm.append hpair ih
    exact hswap (List.range C)
  exact hre.trans (List.Perm.append hp1 hp2)

theorem preCell_sumL (M b0 B_bits C j d : Nat) (hd : d < C * 2 ^ B_bits) :
    sumL (preCell M b0 B_bits C j d) = basePreSum M b0 B_bits C j + d := by
  have hS_pos : 0 < 2 ^ B_bits := Nat.pow_pos (by decide : 0 < 2)
  have hqc : d / 2 ^ B_bits < C := by
    have h' : d < 2 ^ B_bits * C := by rw [Nat.mul_comm]; exact hd
    exact Nat.div_lt_of_lt_mul h'
  have hrb : d % 2 ^ B_bits < 2 ^ B_bits := Nat.mod_lt d hS_pos
  unfold preCell basePreSum cellPairs
  simp only [List.map_append, List.map_map, sumL_eq_sumNat, sumNat_append, sumNat_map]
  have h1 : sumNat (List.range B_bits) (fun b =>
      let p := binPair M b0 b j
      if ((d % 2 ^ B_bits) / 2 ^ b) % 2 == 1 then p.2 else p.1) =
      sumNat (List.range B_bits) (fun b => (binPair M b0 b j).1) + (d % 2 ^ B_bits) := by
    have hpw : sumNat (List.range B_bits) (fun b =>
        let p := binPair M b0 b j
        if ((d % 2 ^ B_bits) / 2 ^ b) % 2 == 1 then p.2 else p.1) =
        sumNat (List.range B_bits) (fun b =>
          (binPair M b0 b j).1 + (((d % 2 ^ B_bits) / 2 ^ b) % 2) * 2 ^ b) := by
      apply sumNat_congr; intro b _
      have hdiff : (binPair M b0 b j).2 = (binPair M b0 b j).1 + 2 ^ b := by
        unfold binPair; split <;> rfl
      have hmod2 : ((d % 2 ^ B_bits) / 2 ^ b) % 2 = 0 ∨ ((d % 2 ^ B_bits) / 2 ^ b) % 2 = 1 := by omega
      rcases hmod2 with h0 | h1'
      · simp [h0]
      · simp [h1', hdiff]
    rw [hpw, sumNat_add, bin_expand B_bits (d % 2 ^ B_bits) hrb]
  have h2 : sumNat (List.range C) (fun t =>
      let p := coarsePair M B_bits t j
      if t < d / 2 ^ B_bits then p.2 else p.1) =
      sumNat (List.range C) (fun t => (coarsePair M B_bits t j).1) + (d / 2 ^ B_bits) * 2 ^ B_bits := by
    have hpw : sumNat (List.range C) (fun t =>
        let p := coarsePair M B_bits t j
        if t < d / 2 ^ B_bits then p.2 else p.1) =
        sumNat (List.range C) (fun t =>
          (coarsePair M B_bits t j).1 + if t < d / 2 ^ B_bits then 2 ^ B_bits else 0) := by
      apply sumNat_congr; intro t _
      have hdiff : (coarsePair M B_bits t j).2 = (coarsePair M B_bits t j).1 + 2 ^ B_bits := rfl
      by_cases ht : t < d / 2 ^ B_bits
      · simp [ht, hdiff]
      · simp [ht]
    rw [hpw, sumNat_add, coarse_expand C (d / 2 ^ B_bits) (2 ^ B_bits) (Nat.le_of_lt hqc)]
  change sumNat (List.range B_bits) (fun b =>
      let p := binPair M b0 b j
      if ((d % 2 ^ B_bits) / 2 ^ b) % 2 == 1 then p.2 else p.1) +
    sumNat (List.range C) (fun t =>
      let p := coarsePair M B_bits t j
      if t < d / 2 ^ B_bits then p.2 else p.1) =
    sumNat (List.range B_bits) (fun b => (binPair M b0 b j).1) +
    sumNat (List.range C) (fun t => (coarsePair M B_bits t j).1) + d
  rw [h1, h2]
  have hdm := Nat.div_add_mod d (2 ^ B_bits)
  have hcomm : 2 ^ B_bits * (d / 2 ^ B_bits) = (d / 2 ^ B_bits) * 2 ^ B_bits := Nat.mul_comm _ _
  omega

theorem allGadgetElems_length (M b0 B_bits C : Nat) :
    (allGadgetElems M b0 B_bits C).length = 2 * M * (B_bits + C) := by
  have hcell : ∀ j, (cellGadgetElems M b0 B_bits C j).length = 2 * (B_bits + C) := by
    intro j
    have hperm := prePost_perm M b0 B_bits C j 0
    have := hperm.length_eq
    rw [List.length_append, preCell_length, postCell_length] at this
    omega
  have hflat : ∀ (l : List Nat) (f : Nat → List Nat) (L : Nat),
      (∀ x ∈ l, (f x).length = L) → (l.flatMap f).length = l.length * L := by
    intro l f L hf
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
                 hf a (List.Mem.head _), ih (fun x hx => hf x (List.Mem.tail _ hx)), Nat.add_mul, Nat.one_mul]
      omega
  unfold allGadgetElems
  rw [hflat (List.range M) (cellGadgetElems M b0 B_bits C) (2 * (B_bits + C)) (fun j _ => hcell j)]
  rw [List.length_range, Nat.mul_left_comm, ← Nat.mul_assoc]

/-- Helper: if `f` is injective on a `Nodup` list `l`, then `(l.map f).Nodup`. -/
private theorem nodup_map_of_inj {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun a ha b hb h =>
      hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) h)⟩
    intro hmem
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have heq := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hyx
    subst heq; exact hxnot hy

private theorem nodup_flatMap_range_pair (A B : Nat) :
    ((List.range A).flatMap (fun a => (List.range B).map (fun b => (a, b)))).Nodup := by
  have haux : ∀ l : List Nat, l.Nodup →
      (l.flatMap (fun a => (List.range B).map (fun b => (a, b)))).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih hnd', ?_⟩
      · exact nodup_map_of_inj (List.range B) (fun b => (x, b)) List.nodup_range
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · intro p hp1 p' hp2 heq
        subst heq
        obtain ⟨b, _, hb⟩ := List.mem_map.mp hp1
        obtain ⟨x', hx', hmem'⟩ := List.mem_flatMap.mp hp2
        obtain ⟨b', _, hb'⟩ := List.mem_map.mp hmem'
        have : x = x' := by rw [← hb] at hb'; exact (Prod.mk.inj hb').1.symm
        subst this; exact hxnot hx'
  exact haux (List.range A) List.nodup_range

private theorem pow2_monotone_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-- Exact bounds and `Nodup` for all `2 M (B_bits + C)` elements of the 3-zone shift gadget. -/
theorem allGadgetElems_nodup_and_bounds (M B_bits C n_work : Nat)
    (hM : 2 ≤ M) (hB0 : b0Of M ≤ B_bits) (hMC : M * C ≤ 2 ^ B_bits)
    (hnw : 2 * M * M * M + 4 * 2 ^ B_bits ≤ n_work) :
    (allGadgetElems M (b0Of M) B_bits C).Nodup ∧
    (∀ x ∈ allGadgetElems M (b0Of M) B_bits C, 1 ≤ x ∧ x ≤ n_work) := by
  let b0 := b0Of M
  have ⟨hb0_le_M, hM_le_pow, hpow_lt_M⟩ := b0Of_spec M
  let valOf : Nat × Nat → Nat := fun ks =>
    let j := ks.1
    let idx := ks.2 / 2
    let side := ks.2 % 2
    if idx < B_bits then
      let p := binPair M b0 idx j
      if side = 0 then p.1 else p.2
    else
      let p := coarsePair M B_bits (idx - B_bits) j
      if side = 0 then p.1 else p.2
  let keys := (List.range M).flatMap (fun j => (List.range (2 * (B_bits + C))).map (fun k => (j, k)))
  have hkeys_eq : keys.map valOf = allGadgetElems M b0 B_bits C := by
    unfold keys allGadgetElems
    rw [List.map_flatMap]
    congr 1; funext j
    unfold cellGadgetElems cellPairs
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_map, List.map_map]
    have hsplit : List.range (2 * (B_bits + C)) =
        List.range (2 * B_bits) ++ (List.range (2 * C)).map (fun k => 2 * B_bits + k) := by
      have h1 : 2 * (B_bits + C) = 2 * B_bits + 2 * C := by omega
      rw [h1, List.range_add]
    rw [hsplit, List.map_append, List.map_map]
    congr 1
    · have hpair_flat : ∀ (r : Nat) (f : Nat → Nat × Nat),
          (List.range (2 * r)).map (fun k => if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2) =
          (List.range r).flatMap (fun i => [(f i).1, (f i).2]) := by
        intro r f
        induction r with
        | zero => rfl
        | succ m ih =>
          have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2m, List.range_succ, List.range_succ, List.map_append, List.map_append,
              List.map_singleton, List.map_singleton, ih, List.range_succ, List.flatMap_append,
              List.flatMap_singleton, List.append_assoc]
          congr 1
          have ha : (2 * m) % 2 = 0 := by omega
          have hb : (2 * m) / 2 = m := by omega
          have hc : (2 * m + 1) % 2 = 1 := by omega
          have hd : (2 * m + 1) / 2 = m := by omega
          simp [ha, hb, hc, hd]
      have hcongr : (List.range (2 * B_bits)).map (valOf ∘ Prod.mk j) =
          (List.range (2 * B_bits)).map (fun k =>
            if k % 2 = 0 then (binPair M b0 (k / 2) j).1 else (binPair M b0 (k / 2) j).2) := by
        apply List.map_congr_left; intro k hk
        have hklt := List.mem_range.mp hk
        have hdiv : k / 2 < B_bits := by omega
        simp [valOf, hdiv]
      rw [hcongr, hpair_flat B_bits (fun b => binPair M b0 b j)]
    · have hpair_flat : ∀ (r : Nat) (f : Nat → Nat × Nat),
          (List.range (2 * r)).map (fun k => if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2) =
          (List.range r).flatMap (fun i => [(f i).1, (f i).2]) := by
        intro r f
        induction r with
        | zero => rfl
        | succ m ih =>
          have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2m, List.range_succ, List.range_succ, List.map_append, List.map_append,
              List.map_singleton, List.map_singleton, ih, List.range_succ, List.flatMap_append,
              List.flatMap_singleton, List.append_assoc]
          congr 1
          have ha : (2 * m) % 2 = 0 := by omega
          have hb : (2 * m) / 2 = m := by omega
          have hc : (2 * m + 1) % 2 = 1 := by omega
          have hd : (2 * m + 1) / 2 = m := by omega
          simp [ha, hb, hc, hd]
      have hcongr : (List.range (2 * C)).map ((valOf ∘ Prod.mk j) ∘ fun k => 2 * B_bits + k) =
          (List.range (2 * C)).map (fun k =>
            if k % 2 = 0 then (coarsePair M B_bits (k / 2) j).1 else (coarsePair M B_bits (k / 2) j).2) := by
        apply List.map_congr_left; intro k _
        have hnot : ¬((2 * B_bits + k) / 2 < B_bits) := by omega
        have hsub : (2 * B_bits + k) / 2 - B_bits = k / 2 := by omega
        have hmod : (2 * B_bits + k) % 2 = k % 2 := by omega
        simp [valOf, hnot, hsub, hmod]
      rw [hcongr, hpair_flat C (fun t => coarsePair M B_bits t j)]
  have hmem_keys : ∀ p ∈ keys, p.1 < M ∧ p.2 < 2 * (B_bits + C) := by
    intro p hp
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨k, hk, hpk⟩ := List.mem_map.mp hm
    subst hpk
    exact ⟨List.mem_range.mp hj, List.mem_range.mp hk⟩
  have hzone1 : ∀ j b s, j < M → b < b0 → s < 2 →
      1 ≤ valOf (j, 2 * b + s) ∧ valOf (j, 2 * b + s) < 2 * M * M * M := by
    intro j b s hj hb hs
    have hdiv : (2 * b + s) / 2 = b := by omega
    have hmod : (2 * b + s) % 2 = s := by omega
    have hbB : b < B_bits := by omega
    have hpow : 2 ^ b < M := hpow_lt_M b hb
    have hidx : b * M + j + 1 ≤ M * M := by
      have h1 : (b + 1) * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have h2M : 2 * M * (b * M + j + 1) ≤ 2 * M * M * M := by
      have h1 := Nat.mul_le_mul_left (2 * M) hidx
      rw [← Nat.mul_assoc (2 * M) M M] at h1; exact h1
    rw [Nat.mul_add, Nat.mul_one] at h2M
    dsimp only [valOf]
    rw [hdiv, hmod]
    simp only [hbB, ↓reduceIte, binPair, hb]
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte]
      exact ⟨Nat.le_add_left 1 _, by omega⟩
    · simp only [hs0, ↓reduceIte]
      exact ⟨Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _), by omega⟩
  have hzone2 : ∀ j b s, j < M → b0 ≤ b → b < B_bits → s < 2 →
      2 * M * M * M + 2 * 2 ^ b ≤ valOf (j, 2 * b + s) ∧
      valOf (j, 2 * b + s) < 2 * M * M * M + 4 * 2 ^ b ∧
      2 * M * M * M + 4 * 2 ^ b ≤ 2 * M * M * M + 2 * 2 ^ B_bits := by
    intro j b s hj hb0 hbB hs
    have hdiv : (2 * b + s) / 2 = b := by omega
    have hmod : (2 * b + s) % 2 = s := by omega
    have hnot : ¬(b < b0) := by omega
    have hMpow : M ≤ 2 ^ b := Nat.le_trans hM_le_pow (pow2_monotone_le hb0)
    have hpowB : 2 ^ (b + 1) ≤ 2 ^ B_bits := pow2_monotone_le hbB
    rw [Nat.pow_succ] at hpowB
    dsimp only [valOf]
    rw [hdiv, hmod]
    simp only [hbB, ↓reduceIte, binPair, hnot]
    split <;> omega
  have hzone3 : ∀ j t s, j < M → t < C → s < 2 →
      2 * M * M * M + 2 * 2 ^ B_bits ≤ valOf (j, 2 * (B_bits + t) + s) ∧
      valOf (j, 2 * (B_bits + t) + s) < 2 * M * M * M + 4 * 2 ^ B_bits := by
    intro j t s hj ht hs
    have hdiv : (2 * (B_bits + t) + s) / 2 = B_bits + t := by omega
    have hmod : (2 * (B_bits + t) + s) % 2 = s := by omega
    have hnot : ¬(B_bits + t < B_bits) := by omega
    have hsub : B_bits + t - B_bits = t := by omega
    have hidx : t * M + j < 2 ^ B_bits := by
      have h1 : (t + 1) * M ≤ C * M := Nat.mul_le_mul_right M ht
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C M] at h1; omega
    dsimp only [valOf]
    rw [hdiv, hmod]
    simp only [hnot, ↓reduceIte, hsub, coarsePair]
    split <;> omega
  have hbounds : ∀ p ∈ keys, 1 ≤ valOf p ∧ valOf p ≤ n_work := by
    intro ⟨j, k⟩ hp
    have ⟨hj, hk⟩ := hmem_keys (j, k) hp
    let idx := k / 2; let s := k % 2
    have hk_eq : k = 2 * idx + s := by omega
    have hs : s < 2 := by omega
    rw [hk_eq]
    by_cases h1 : idx < b0
    · have hz := hzone1 j idx s hj h1 hs; omega
    · by_cases h2 : idx < B_bits
      · have hz := hzone2 j idx s hj (by omega) h2 hs; omega
      · have ht : idx - B_bits < C := by omega
        have hidx_eq : idx = B_bits + (idx - B_bits) := by omega
        have hk2 : 2 * idx + s = 2 * (B_bits + (idx - B_bits)) + s := by omega
        rw [hk2]
        have hz := hzone3 j (idx - B_bits) s hj ht hs
        have hpos : 1 ≤ 2 * M * M * M := by
          have h1 : 4 ≤ 2 * M := by omega
          have h2 : 8 ≤ 2 * M * M := Nat.mul_le_mul h1 hM
          have h3 : 16 ≤ 2 * M * M * M := Nat.mul_le_mul h2 hM
          omega
        omega
  have hinj : ∀ p ∈ keys, ∀ q ∈ keys, valOf p = valOf q → p = q := by
    intro ⟨j1, k1⟩ hp1 ⟨j2, k2⟩ hp2 heq
    have ⟨hj1, hk1⟩ := hmem_keys (j1, k1) hp1
    have ⟨hj2, hk2⟩ := hmem_keys (j2, k2) hp2
    let i1 := k1 / 2; let s1 := k1 % 2
    let i2 := k2 / 2; let s2 := k2 % 2
    have hke1 : k1 = 2 * i1 + s1 := by omega
    have hke2 : k2 = 2 * i2 + s2 := by omega
    have hs1 : s1 < 2 := by omega
    have hs2 : s2 < 2 := by omega
    rw [hke1, hke2] at heq ⊢
    by_cases h1a : i1 < b0
    · have hz1 := hzone1 j1 i1 s1 hj1 h1a hs1
      by_cases h2a : i2 < b0
      · have hpow1 : 2 ^ i1 < M := hpow_lt_M i1 h1a
        have hpow2 : 2 ^ i2 < M := hpow_lt_M i2 h2a
        have hpow1p : 1 ≤ 2 ^ i1 := Nat.pow_pos (by decide : 0 < 2)
        have hpow2p : 1 ≤ 2 ^ i2 := Nat.pow_pos (by decide : 0 < 2)
        have hdiv1 : (2 * i1 + s1) / 2 = i1 := by omega
        have hmod1 : (2 * i1 + s1) % 2 = s1 := by omega
        have hdiv2 : (2 * i2 + s2) / 2 = i2 := by omega
        have hmod2 : (2 * i2 + s2) % 2 = s2 := by omega
        have hi1B : i1 < B_bits := by omega
        have hi2B : i2 < B_bits := by omega
        dsimp only [valOf] at heq
        rw [hdiv1, hmod1, hdiv2, hmod2] at heq
        simp only [hi1B, hi2B, ↓reduceIte, binPair, h1a, h2a] at heq
        have hidx_eq : i1 * M + j1 = i2 * M + j2 := by
          have hrem : ∀ a b r1 r2, r1 < 2 * M → r2 < 2 * M → 2 * M * a + r1 = 2 * M * b + r2 → a = b := by
            intro a b r1 r2 hr1 hr2 h
            have h1 := congrArg (· / (2 * M)) h
            rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at h1
            omega
          split at heq <;> split at heq
          · exact hrem (i1 * M + j1) (i2 * M + j2) 0 0 (by omega) (by omega) (by omega)
          · exact hrem (i1 * M + j1) (i2 * M + j2) 0 (2 ^ i2) (by omega) (by omega) (by omega)
          · exact hrem (i1 * M + j1) (i2 * M + j2) (2 ^ i1) 0 (by omega) (by omega) (by omega)
          · exact hrem (i1 * M + j1) (i2 * M + j2) (2 ^ i1) (2 ^ i2) (by omega) (by omega) (by omega)
        have hi_eq : i1 = i2 := by
          have h1 := congrArg (· / M) hidx_eq
          rw [Nat.mul_comm i1 M, Nat.mul_comm i2 M, Nat.mul_add_div (by omega),
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2] at h1
          omega
        have hj_eq : j1 = j2 := by rw [hi_eq] at hidx_eq; omega
        have hs_eq : s1 = s2 := by
          rw [hi_eq, hj_eq] at heq
          split at heq <;> split at heq <;> omega
        rw [hi_eq, hj_eq, hs_eq]
      · by_cases h2b : i2 < B_bits
        · have hz2 := hzone2 j2 i2 s2 hj2 (by omega) h2b hs2; omega
        · have ht2 : i2 - B_bits < C := by omega
          have hk2' : 2 * i2 + s2 = 2 * (B_bits + (i2 - B_bits)) + s2 := by omega
          rw [hk2'] at heq
          have hz2 := hzone3 j2 (i2 - B_bits) s2 hj2 ht2 hs2; omega
    · by_cases h1b : i1 < B_bits
      · have hz1 := hzone2 j1 i1 s1 hj1 (by omega) h1b hs1
        by_cases h2a : i2 < b0
        · have hz2 := hzone1 j2 i2 s2 hj2 h2a hs2; omega
        · by_cases h2b : i2 < B_bits
          · have hz2 := hzone2 j2 i2 s2 hj2 (by omega) h2b hs2
            have hi_eq : i1 = i2 := by
              by_cases hlt12 : i1 < i2
              · have hp : 2 ^ (i1 + 1) ≤ 2 ^ i2 := pow2_monotone_le hlt12
                rw [Nat.pow_succ] at hp; omega
              · by_cases hlt21 : i2 < i1
                · have hp : 2 ^ (i2 + 1) ≤ 2 ^ i1 := pow2_monotone_le hlt21
                  rw [Nat.pow_succ] at hp; omega
                · omega
            rw [← hi_eq] at heq ⊢
            have hMpow : M ≤ 2 ^ i1 := Nat.le_trans hM_le_pow (pow2_monotone_le (by omega))
            have hdiv1 : (2 * i1 + s1) / 2 = i1 := by omega
            have hmod1 : (2 * i1 + s1) % 2 = s1 := by omega
            have hdiv2 : (2 * i1 + s2) / 2 = i1 := by omega
            have hmod2 : (2 * i1 + s2) % 2 = s2 := by omega
            dsimp only [valOf] at heq
            rw [hdiv1, hmod1, hdiv2, hmod2] at heq
            simp only [h1b, ↓reduceIte, binPair, h1a] at heq
            have hjs : j1 = j2 ∧ s1 = s2 := by
              split at heq <;> split at heq <;> omega
            rw [hjs.1, hjs.2]
          · have ht2 : i2 - B_bits < C := by omega
            have hk2' : 2 * i2 + s2 = 2 * (B_bits + (i2 - B_bits)) + s2 := by omega
            rw [hk2'] at heq
            have hz2 := hzone3 j2 (i2 - B_bits) s2 hj2 ht2 hs2; omega
      · have ht1 : i1 - B_bits < C := by omega
        have hk1' : 2 * i1 + s1 = 2 * (B_bits + (i1 - B_bits)) + s1 := by omega
        rw [hk1'] at heq
        have hz1 := hzone3 j1 (i1 - B_bits) s1 hj1 ht1 hs1
        by_cases h2a : i2 < b0
        · have hz2 := hzone1 j2 i2 s2 hj2 h2a hs2; omega
        · by_cases h2b : i2 < B_bits
          · have hz2 := hzone2 j2 i2 s2 hj2 (by omega) h2b hs2; omega
          · have ht2 : i2 - B_bits < C := by omega
            have hk2' : 2 * i2 + s2 = 2 * (B_bits + (i2 - B_bits)) + s2 := by omega
            rw [hk2'] at heq
            have hdiv1 : (2 * (B_bits + (i1 - B_bits)) + s1) / 2 = B_bits + (i1 - B_bits) := by omega
            have hmod1 : (2 * (B_bits + (i1 - B_bits)) + s1) % 2 = s1 := by omega
            have hdiv2 : (2 * (B_bits + (i2 - B_bits)) + s2) / 2 = B_bits + (i2 - B_bits) := by omega
            have hmod2 : (2 * (B_bits + (i2 - B_bits)) + s2) % 2 = s2 := by omega
            have hnot1 : ¬(B_bits + (i1 - B_bits) < B_bits) := by omega
            have hnot2 : ¬(B_bits + (i2 - B_bits) < B_bits) := by omega
            have hsub1 : B_bits + (i1 - B_bits) - B_bits = i1 - B_bits := by omega
            have hsub2 : B_bits + (i2 - B_bits) - B_bits = i2 - B_bits := by omega
            dsimp only [valOf] at heq
            rw [hdiv1, hmod1, hdiv2, hmod2] at heq
            simp only [hnot1, hnot2, hsub1, hsub2, ↓reduceIte, coarsePair] at heq
            have hidx1 : (i1 - B_bits) * M + j1 < 2 ^ B_bits := by
              have h1 : (i1 - B_bits + 1) * M ≤ C * M := Nat.mul_le_mul_right M ht1
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C M] at h1; omega
            have hidx2 : (i2 - B_bits) * M + j2 < 2 ^ B_bits := by
              have h1 : (i2 - B_bits + 1) * M ≤ C * M := Nat.mul_le_mul_right M ht2
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C M] at h1; omega
            have hboth : (i1 - B_bits) * M + j1 = (i2 - B_bits) * M + j2 ∧ s1 = s2 := by
              split at heq <;> split at heq <;> omega
            have ht_eq : i1 - B_bits = i2 - B_bits := by
              have h1 := congrArg (· / M) hboth.1
              rw [Nat.mul_comm (i1 - B_bits) M, Nat.mul_comm (i2 - B_bits) M,
                  Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2] at h1
              omega
            have hj_eq : j1 = j2 := by rw [ht_eq] at hboth; omega
            have hi_eq : i1 = i2 := by omega
            rw [hi_eq, hj_eq, hboth.2]
  constructor
  · rw [← hkeys_eq]
    exact nodup_map_of_inj keys valOf (nodup_flatMap_range_pair M (2 * (B_bits + C))) hinj
  · intro x hx
    rw [← hkeys_eq] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hbounds p hp

/-- Any `Nodup` sublist of a `Nodup` list has a permutation complement. -/
theorem nodup_exists_complement (A B : List Nat) (hndA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) :
    ∃ C : List Nat, (C ++ A).Perm B := by
  induction A generalizing B with
  | nil => exact ⟨B, by simp⟩
  | cons a as ih =>
    have ⟨hanot, hndAs⟩ := List.nodup_cons.mp hndA
    have haB : a ∈ B := hsub a (List.Mem.head _)
    have hpermB : B.Perm (a :: B.erase a) := List.perm_cons_erase haB
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hanot (h ▸ hx)
      cases hpermB.subset (hsub x (List.Mem.tail _ hx)) with
      | head => exact absurd rfl hxa
      | tail _ hm => exact hm
    obtain ⟨C, hC⟩ := ih (B.erase a) hndAs hsub'
    refine ⟨C, ?_⟩
    have h1 : (C ++ a :: as).Perm (a :: (C ++ as)) := List.perm_middle
    exact (h1.trans (List.Perm.cons a hC)).trans hpermB.symm

/-- Build the full permutation list for shift vector `δ` (`δ.length = M`). -/
def buildPermList (M b0 B_bits C : Nat) (B_ord : List (List Nat)) (tailRem δ : List Nat) : List Nat :=
  ((List.range M).flatMap (fun j =>
    preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++ postCell M b0 B_bits C j (δ.getD j 0))) ++
  tailRem

def buildPerm (M b0 B_bits C : Nat) (B_ord : List (List Nat)) (tailRem δ : List Nat) : Nat → Nat :=
  fun i => (buildPermList M b0 B_bits C B_ord tailRem δ).getD i 0

def cellStartPos (B_bits C : Nat) (B_ord : List (List Nat)) (u : Nat) : Nat :=
  sumNat (List.range u) (fun j => (B_ord.getD j []).length + 2 * (B_bits + C)) + (B_bits + C)

def cellBaseSum (M b0 B_bits C : Nat) (B_ord : List (List Nat)) (u : Nat) : Nat :=
  sumNat (List.range u) (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j [])) +
  basePreSum M b0 B_bits C u

theorem isPerm_of_perm_range' (n : Nat) (L : List Nat) (h : L.Perm (List.range' 1 n)) :
    IsPerm n (fun i => L.getD i 0) := by
  have hlen : L.length = n := by have := h.length_eq; simpa using this
  have hnd : L.Nodup := (List.Perm.nodup_iff h).mpr (nodup_range' 1 n)
  have hnd_inj : ∀ (l : List Nat), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
    intro l
    induction l with
    | nil => intro _ i _ hi; simp at hi
    | cons a as ih =>
      intro hl i j hi hj heq
      have ⟨hanot, hndAs⟩ := List.nodup_cons.mp hl
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < as.length)) hanot
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < as.length)) hanot
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (ih hndAs i' j' (by simp at hi; omega) (by simp at hj; omega) heq)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    have hiL : i < L.length := hlen.symm ▸ hi
    have hget : L.getD i 0 = L[i]'hiL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    rw [hget]
    have hm := (mem_range'_iff 1 n (L[i]'hiL)).mp (h.subset (List.getElem_mem hiL))
    exact ⟨hm.1, by omega⟩
  · intro i j hi hj heq
    dsimp only at heq
    have hiL : i < L.length := hlen.symm ▸ hi
    have hjL : j < L.length := hlen.symm ▸ hj
    have hgi : L.getD i 0 = L[i]'hiL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    have hgj : L.getD j 0 = L[j]'hjL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
    rw [hgi, hgj] at heq
    exact hnd_inj L hnd i j hiL hjL heq
  · intro y hy1 hyn
    have hyL : y ∈ L := h.symm.subset ((mem_range'_iff 1 n y).mpr ⟨hy1, by omega⟩)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hyL
    refine ⟨i, hlen ▸ hi, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]

theorem buildPermList_perm (M b0 B_bits C n n_work : Nat) (hnw : n_work ≤ n)
    (B_ord : List (List Nat)) (hBlen : B_ord.length = M)
    (hBperm : (B_ord.flatten ++ allGadgetElems M b0 B_bits C).Perm (List.range' 1 n_work))
    (δ : List Nat) :
    (buildPermList M b0 B_bits C B_ord (List.range' (n_work + 1) (n - n_work)) δ).Perm
      (List.range' 1 n) := by
  have hmain : ((List.range M).flatMap (fun j =>
      preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
      postCell M b0 B_bits C j (δ.getD j 0))).Perm
      (B_ord.flatten ++ allGadgetElems M b0 B_bits C) := by
    have hcell : ∀ j,
        (preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
         postCell M b0 B_bits C j (δ.getD j 0)).Perm
        (B_ord.getD j [] ++ cellGadgetElems M b0 B_bits C j) := by
      intro j
      have h1 : (preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
                 postCell M b0 B_bits C j (δ.getD j 0)).Perm
                (B_ord.getD j [] ++ (preCell M b0 B_bits C j (δ.getD j 0) ++
                 postCell M b0 B_bits C j (δ.getD j 0))) := by
        have s1 : (preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j []).Perm
                  (B_ord.getD j [] ++ preCell M b0 B_bits C j (δ.getD j 0)) := List.perm_append_comm
        have s2 := List.Perm.append_right (postCell M b0 B_bits C j (δ.getD j 0)) s1
        simpa [List.append_assoc] using s2
      exact h1.trans (List.Perm.append_left _ (prePost_perm M b0 B_bits C j (δ.getD j 0)))
    have hsplit_fm : ∀ (l : List Nat) (f g : Nat → List Nat),
        (l.flatMap (fun j => f j ++ g j)).Perm (l.flatMap f ++ l.flatMap g) := by
      intro l f g; induction l with
      | nil => exact List.Perm.nil
      | cons a as ih =>
        simp only [List.flatMap_cons]
        have h1 : ((f a ++ g a) ++ as.flatMap (fun j => f j ++ g j)).Perm
                  ((f a ++ g a) ++ (as.flatMap f ++ as.flatMap g)) :=
          List.Perm.append_left _ ih
        have h2 : ((f a ++ g a) ++ (as.flatMap f ++ as.flatMap g)).Perm
                  ((f a ++ as.flatMap f) ++ (g a ++ as.flatMap g)) := by
          have s1 : ((f a ++ g a) ++ (as.flatMap f ++ as.flatMap g)).Perm
                    (f a ++ ((g a ++ as.flatMap f) ++ as.flatMap g)) := by
            simp only [List.append_assoc]; exact List.Perm.refl _
          have s2 := List.Perm.append_left (f a)
            (List.Perm.append_right (as.flatMap g) (List.perm_append_comm (l₁ := g a) (l₂ := as.flatMap f)))
          have s3 : (f a ++ ((as.flatMap f ++ g a) ++ as.flatMap g)).Perm
                    ((f a ++ as.flatMap f) ++ (g a ++ as.flatMap g)) := by
            simp only [List.append_assoc]; exact List.Perm.refl _
          exact (s1.trans s2).trans s3
        exact h1.trans h2
    have hperm_fm : ∀ (l : List Nat) (f g : Nat → List Nat),
        (∀ j, (f j).Perm (g j)) → (l.flatMap f).Perm (l.flatMap g) := by
      intro l f g hf; induction l with
      | nil => exact List.Perm.nil
      | cons a as ih => simp only [List.flatMap_cons]; exact List.Perm.append (hf a) ih
    have hBflat : (List.range M).flatMap (fun j => B_ord.getD j []) = B_ord.flatten := by
      rw [← hBlen]
      have hgen : ∀ ll : List (List Nat), (List.range ll.length).flatMap (fun j => ll.getD j []) = ll.flatten := by
        intro ll; induction ll with
        | nil => rfl
        | cons b bs ih =>
          simp only [List.length_cons, List.flatten_cons]
          have hr0 : ∀ k (f : Nat → List Nat),
              (List.range (k + 1)).flatMap f = f 0 ++ (List.range k).flatMap (fun u => f (u + 1)) := by
            intro k f; induction k with
            | zero => simp [List.range_succ]
            | succ m ihm =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihm,
                  List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          rw [hr0]; simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
      exact hgen B_ord
    have hstep1 := hperm_fm (List.range M) _ _ hcell
    have hstep2 := hsplit_fm (List.range M) (fun j => B_ord.getD j []) (cellGadgetElems M b0 B_bits C)
    rw [hBflat] at hstep2
    exact hstep1.trans hstep2
  unfold buildPermList
  have h1 := List.Perm.append_right (List.range' (n_work + 1) (n - n_work)) (hmain.trans hBperm)
  have h2 : List.range' 1 n_work ++ List.range' (n_work + 1) (n - n_work) = List.range' 1 n := by
    have hr := List.range'_append (s := 1) (m := n_work) (n := n - n_work) (step := 1)
    have hadd1 : 1 + 1 * n_work = n_work + 1 := by omega
    have hadd2 : n_work + (n - n_work) = n := by omega
    rw [hadd1, hadd2] at hr
    exact hr
  rwa [h2] at h1

theorem buildPerm_isPerm (M b0 B_bits C n n_work : Nat) (hnw : n_work ≤ n)
    (B_ord : List (List Nat)) (hBlen : B_ord.length = M)
    (hBperm : (B_ord.flatten ++ allGadgetElems M b0 B_bits C).Perm (List.range' 1 n_work))
    (δ : List Nat) :
    IsPerm n (buildPerm M b0 B_bits C B_ord (List.range' (n_work + 1) (n - n_work)) δ) :=
  isPerm_of_perm_range' n _ (buildPermList_perm M b0 B_bits C n n_work hnw B_ord hBlen hBperm δ)

private theorem rangeSum_getD_eq_sumL_take (L : List Nat) (k : Nat) (hk : k ≤ L.length) :
    rangeSum (fun i => L.getD i 0) 0 k = sumL (L.take k) := by
  induction k with
  | zero => simp [rangeSum, sumL]
  | succ k' ih =>
    rw [rangeSum, Nat.zero_add, ih (by omega)]
    have htake : L.take (k' + 1) = L.take k' ++ [L.getD k' 0] := by
      have hget : L.getD k' 0 = L[k']'(by omega) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k' < L.length), Option.getD_some]
      rw [hget]
      exact List.take_succ_eq_append_getElem (by omega)
    rw [htake, sumL_append, sumL, sumL, Nat.add_zero]

private theorem flatMap_range_split (M u : Nat) (hu : u < M) (f : Nat → List Nat) :
    (List.range M).flatMap f =
      (List.range u).flatMap f ++ f u ++ (List.range' (u + 1) (M - 1 - u)).flatMap f := by
  have h1 : List.range M = List.range u ++ [u] ++ List.range' (u + 1) (M - 1 - u) := by
    have ha : List.range (u + 1) = List.range u ++ [u] := List.range_succ
    have hb : List.range M = List.range (u + 1) ++ List.range' (u + 1) (M - 1 - u) := by
      rw [range_eq_range', range_eq_range']
      have hr := List.range'_append (s := 0) (m := u + 1) (n := M - 1 - u) (step := 1)
      have hadd1 : 0 + 1 * (u + 1) = u + 1 := by omega
      have hadd2 : u + 1 + (M - 1 - u) = M := by omega
      rw [hadd1, hadd2] at hr
      exact hr.symm
    rw [hb, ha]
  rw [h1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]

private theorem flatMap_length_eq_sumNat {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).length = sumNat l (fun a => (f a).length) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, sumNat, ih]

private theorem flatMap_sumL_eq_sumNat {α : Type} (l : List α) (f : α → List Nat) :
    sumL (l.flatMap f) = sumNat l (fun a => sumL (f a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, sumL_append, sumNat, ih]

/-- **Theorem 7.1 (`buildPerm_prefSum`):**
    Inside cell `u < M`, every prefix sum of `buildPerm δ` shifts by EXACTLY `+ δ[u]`
    while the base offset `cellBaseSum u` and start index `cellStartPos u` are completely
    independent of the shift vector `δ`. -/
theorem buildPerm_prefSum (M b0 B_bits C : Nat) (B_ord : List (List Nat)) (tailRem δ : List Nat)
    (u k : Nat) (hu : u < M) (hk : k ≤ (B_ord.getD u []).length)
    (hdu : δ.getD u 0 < C * 2 ^ B_bits) :
    rangeSum (buildPerm M b0 B_bits C B_ord tailRem δ) 0 (cellStartPos B_bits C B_ord u + k) =
      cellBaseSum M b0 B_bits C B_ord u + δ.getD u 0 + sumL ((B_ord.getD u []).take k) := by
  let block : Nat → List Nat := fun j =>
    preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++ postCell M b0 B_bits C j (δ.getD j 0)
  have hblen : ∀ j, (block j).length = (B_ord.getD j []).length + 2 * (B_bits + C) := by
    intro j
    simp only [block, List.length_append, preCell_length, postCell_length]
    omega
  have hbsum : ∀ j, sumL (block j) = cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j []) := by
    intro j
    have hp := sumL_perm (prePost_perm M b0 B_bits C j (δ.getD j 0))
    simp only [block, sumL_append] at hp ⊢
    change sumL (preCell M b0 B_bits C j (δ.getD j 0)) + sumL (B_ord.getD j []) +
      sumL (postCell M b0 B_bits C j (δ.getD j 0)) =
      sumL (cellGadgetElems M b0 B_bits C j) + sumL (B_ord.getD j [])
    omega
  let preBlocks := (List.range u).flatMap block
  let sufBlocks := (List.range' (u + 1) (M - 1 - u)).flatMap block
  have hL_split : buildPermList M b0 B_bits C B_ord tailRem δ =
      preBlocks ++ preCell M b0 B_bits C u (δ.getD u 0) ++ B_ord.getD u [] ++
      (postCell M b0 B_bits C u (δ.getD u 0) ++ sufBlocks ++ tailRem) := by
    unfold buildPermList
    rw [flatMap_range_split M u hu block]
    simp only [preBlocks, sufBlocks, block, List.append_assoc]
  have hpreLen : preBlocks.length = sumNat (List.range u) (fun j => (B_ord.getD j []).length + 2 * (B_bits + C)) := by
    rw [flatMap_length_eq_sumNat]
    apply sumNat_congr; intro j _; exact hblen j
  have hpreSum : sumL preBlocks = sumNat (List.range u) (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j [])) := by
    rw [flatMap_sumL_eq_sumNat]
    apply sumNat_congr; intro j _; exact hbsum j
  have hpos_le : cellStartPos B_bits C B_ord u + k ≤ (buildPermList M b0 B_bits C B_ord tailRem δ).length := by
    rw [hL_split]
    simp only [List.length_append, hpreLen, preCell_length, cellStartPos]
    omega
  unfold buildPerm
  rw [rangeSum_getD_eq_sumL_take _ _ hpos_le, hL_split]
  have htake : (preBlocks ++ preCell M b0 B_bits C u (δ.getD u 0) ++ B_ord.getD u [] ++
      (postCell M b0 B_bits C u (δ.getD u 0) ++ sufBlocks ++ tailRem)).take
      (cellStartPos B_bits C B_ord u + k) =
      preBlocks ++ preCell M b0 B_bits C u (δ.getD u 0) ++ (B_ord.getD u []).take k := by
    have hlen1 : (preBlocks ++ preCell M b0 B_bits C u (δ.getD u 0)).length = cellStartPos B_bits C B_ord u := by
      simp only [List.length_append, hpreLen, preCell_length, cellStartPos]
    rw [List.append_assoc (preBlocks ++ preCell M b0 B_bits C u (δ.getD u 0)) (B_ord.getD u []),
        List.take_append, hlen1]
    have hsub1 : cellStartPos B_bits C B_ord u + k - cellStartPos B_bits C B_ord u = k := by omega
    rw [hsub1, List.take_of_length_le (by rw [hlen1]; omega)]
    congr 1
    rw [List.take_append]
    have hsub2 : k - (B_ord.getD u []).length = 0 := Nat.sub_eq_zero_of_le hk
    rw [hsub2, List.take_zero, List.append_nil]
  rw [htake, sumL_append, sumL_append, hpreSum, preCell_sumL M b0 B_bits C u (δ.getD u 0) hdu]
  unfold cellBaseSum
  omega

/-- Exact count of runs from cell `u` to cell `v` hitting sum `d` under shifts `(a, b)`. -/
def crossCount (Base_u Base_v : Nat) (ord_u ord_v : List Nat) (a b d : Nat) : Nat :=
  sumNat (List.range ord_u.length) (fun k =>
    ((List.range ord_v.length).filter (fun l =>
      decide (Base_v + sumL (ord_v.take l) + b = Base_u + sumL (ord_u.take k) + a + d))).length)

theorem cellStartPos_step (B_bits C : Nat) (B_ord : List (List Nat)) (u : Nat) :
    cellStartPos B_bits C B_ord (u + 1) =
      cellStartPos B_bits C B_ord u + (B_ord.getD u []).length + 2 * (B_bits + C) := by
  unfold cellStartPos
  rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
  omega

theorem cellStartPos_add_le (B_bits C : Nat) (B_ord : List (List Nat)) (u v : Nat) (huv : u < v) :
    cellStartPos B_bits C B_ord u + (B_ord.getD u []).length ≤ cellStartPos B_bits C B_ord v := by
  have hmono : ∀ a b, a ≤ b → cellStartPos B_bits C B_ord a ≤ cellStartPos B_bits C B_ord b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [cellStartPos_step]; omega
  have h1 := hmono (u + 1) v huv
  rw [cellStartPos_step] at h1
  omega

private theorem sumNat_range_ge_blocks (n : Nat) (f : Nat → Nat)
    (starts lens : List Nat) (hmlen : starts.length = lens.length)
    (hstep : ∀ i, i + 1 < starts.length → starts.getD i 0 + lens.getD i 0 ≤ starts.getD (i + 1) 0)
    (hend : ∀ i < starts.length, starts.getD i 0 + lens.getD i 0 ≤ n) :
    sumNat (List.range starts.length) (fun i =>
      sumNat (List.range (lens.getD i 0)) (fun k => f (starts.getD i 0 + k))) ≤
    sumNat (List.range n) f := by
  have hseg : ∀ lo hi, lo ≤ hi → hi ≤ n →
      sumNat (List.range' lo (hi - lo)) f = sumNat (List.range hi) f - sumNat (List.range lo) f := by
    intro lo hi hlohi _
    have hsplit : List.range hi = List.range lo ++ List.range' lo (hi - lo) := by
      rw [range_eq_range', range_eq_range']
      have hr := List.range'_append (s := 0) (m := lo) (n := hi - lo) (step := 1)
      have ha : 0 + 1 * lo = lo := by omega
      have hb : lo + (hi - lo) = hi := by omega
      rw [ha, hb] at hr
      exact hr.symm
    rw [hsplit, sumNat_append]; omega
  have hpref : ∀ m ≤ starts.length,
      sumNat (List.range m) (fun i =>
        sumNat (List.range (lens.getD i 0)) (fun k => f (starts.getD i 0 + k))) ≤
      if m = 0 then 0 else sumNat (List.range (starts.getD (m - 1) 0 + lens.getD (m - 1) 0)) f := by
    intro m hm
    induction m with
    | zero => simp [sumNat]
    | succ m' ih =>
      rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hterm : sumNat (List.range (lens.getD m' 0)) (fun k => f (starts.getD m' 0 + k)) =
          sumNat (List.range' (starts.getD m' 0) (lens.getD m' 0)) f := by
        have hmap : List.range' (starts.getD m' 0) (lens.getD m' 0) =
            (List.range (lens.getD m' 0)).map (fun k => starts.getD m' 0 + k) := by
          generalize lens.getD m' 0 = L
          induction L with
          | zero => rfl
          | succ r ihr => rw [range'_succ_end, List.range_succ, List.map_append, List.map_singleton, ihr]
        rw [hmap, sumNat_map]
      have hsplit : List.range (starts.getD m' 0 + lens.getD m' 0) =
          List.range (starts.getD m' 0) ++ List.range' (starts.getD m' 0) (lens.getD m' 0) := by
        rw [range_eq_range', range_eq_range']
        have hr := List.range'_append (s := 0) (m := starts.getD m' 0) (n := lens.getD m' 0) (step := 1)
        simpa using hr.symm
      rw [hsplit, sumNat_append, ← hterm]
      cases m' with
      | zero => simp [sumNat]
      | succ m'' =>
        have hih := ih (by omega)
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hih
        have hle_pos := hstep m'' (by omega)
        have hmono : sumNat (List.range (starts.getD m'' 0 + lens.getD m'' 0)) f ≤
            sumNat (List.range (starts.getD (m'' + 1) 0)) f := by
          have hs : List.range (starts.getD (m'' + 1) 0) =
              List.range (starts.getD m'' 0 + lens.getD m'' 0) ++
              List.range' (starts.getD m'' 0 + lens.getD m'' 0)
                (starts.getD (m'' + 1) 0 - (starts.getD m'' 0 + lens.getD m'' 0)) := by
            rw [range_eq_range', range_eq_range']
            have hr := List.range'_append (s := 0) (m := starts.getD m'' 0 + lens.getD m'' 0)
              (n := starts.getD (m'' + 1) 0 - (starts.getD m'' 0 + lens.getD m'' 0)) (step := 1)
            have ha : 0 + 1 * (starts.getD m'' 0 + lens.getD m'' 0) = starts.getD m'' 0 + lens.getD m'' 0 := by omega
            have hb : starts.getD m'' 0 + lens.getD m'' 0 +
                (starts.getD (m'' + 1) 0 - (starts.getD m'' 0 + lens.getD m'' 0)) =
                starts.getD (m'' + 1) 0 := by omega
            rw [ha, hb] at hr
            exact hr.symm
          rw [hs, sumNat_append]; omega
        omega
  have hp := hpref starts.length (Nat.le_refl _)
  cases hlen : starts.length with
  | zero => simp [sumNat]
  | succ m' =>
    rw [hlen] at hp
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hp
    have hle_n := hend m' (by rw [hlen]; omega)
    have hmono : sumNat (List.range (starts.getD m' 0 + lens.getD m' 0)) f ≤ sumNat (List.range n) f := by
      have hs : List.range n = List.range (starts.getD m' 0 + lens.getD m' 0) ++
          List.range' (starts.getD m' 0 + lens.getD m' 0) (n - (starts.getD m' 0 + lens.getD m' 0)) := by
        rw [range_eq_range', range_eq_range']
        have hr := List.range'_append (s := 0) (m := starts.getD m' 0 + lens.getD m' 0)
          (n := n - (starts.getD m' 0 + lens.getD m' 0)) (step := 1)
        have ha : 0 + 1 * (starts.getD m' 0 + lens.getD m' 0) = starts.getD m' 0 + lens.getD m' 0 := by omega
        have hb : starts.getD m' 0 + lens.getD m' 0 + (n - (starts.getD m' 0 + lens.getD m' 0)) = n := by omega
        rw [ha, hb] at hr
        exact hr.symm
      rw [hs, sumNat_append]; omega
    exact Nat.le_trans hp hmono

/-- **Theorem 7.2 (`runMult_ge_sum_crossCount`):**
    For every `d : Nat` and every shift vector `δ ∈ {0..W-1}^M` (`W = C * 2^B_bits`),
    the exact multiplicity `runMult n (buildPerm δ) d` is at least the sum over all
    cross-cell pairs `u < v < M` of `crossCount u v δ_u δ_v d`. -/
theorem runMult_ge_sum_crossCount (M b0 B_bits C n n_work : Nat) (hnw : n_work ≤ n)
    (B_ord : List (List Nat)) (hBlen : B_ord.length = M)
    (hBperm : (B_ord.flatten ++ allGadgetElems M b0 B_bits C).Perm (List.range' 1 n_work))
    (δ : List Nat) (hδ : InCube (C * 2 ^ B_bits) M δ) (d : Nat) :
    sumNat (List.range M) (fun u =>
      sumNat (List.range' (u + 1) (M - 1 - u)) (fun v =>
        crossCount (cellBaseSum M b0 B_bits C B_ord u) (cellBaseSum M b0 B_bits C B_ord v)
          (B_ord.getD u []) (B_ord.getD v []) (δ.getD u 0) (δ.getD v 0) d)) ≤
      runMult n (buildPerm M b0 B_bits C B_ord (List.range' (n_work + 1) (n - n_work)) δ) d := by
  let tailRem := List.range' (n_work + 1) (n - n_work)
  let π := buildPerm M b0 B_bits C B_ord tailRem δ
  have hLperm := buildPermList_perm M b0 B_bits C n n_work hnw B_ord hBlen hBperm δ
  have hLlen : (buildPermList M b0 B_bits C B_ord tailRem δ).length = n := by
    have := hLperm.length_eq; simpa using this
  have hpos_end : ∀ u < M, cellStartPos B_bits C B_ord u + (B_ord.getD u []).length ≤ n := by
    intro u hu
    have hMlen : sumNat (List.range M) (fun j => (B_ord.getD j []).length + 2 * (B_bits + C)) ≤ n := by
      have hbl : ((List.range M).flatMap (fun j =>
          preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
          postCell M b0 B_bits C j (δ.getD j 0))).length ≤ n := by
        have : (buildPermList M b0 B_bits C B_ord tailRem δ).length =
            ((List.range M).flatMap (fun j =>
              preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
              postCell M b0 B_bits C j (δ.getD j 0))).length + tailRem.length :=
          List.length_append
        omega
      rw [flatMap_length_eq_sumNat] at hbl
      have heq : sumNat (List.range M) (fun j =>
          (preCell M b0 B_bits C j (δ.getD j 0) ++ B_ord.getD j [] ++
           postCell M b0 B_bits C j (δ.getD j 0)).length) =
          sumNat (List.range M) (fun j => (B_ord.getD j []).length + 2 * (B_bits + C)) := by
        apply sumNat_congr; intro j _
        simp only [List.length_append, preCell_length, postCell_length]; omega
      rw [← heq]; exact hbl
    have hle_M : cellStartPos B_bits C B_ord (u + 1) ≤
        sumNat (List.range M) (fun j => (B_ord.getD j []).length + 2 * (B_bits + C)) + (B_bits + C) := by
      unfold cellStartPos
      have hsplit : List.range M = List.range (u + 1) ++ List.range' (u + 1) (M - (u + 1)) := by
        rw [range_eq_range', range_eq_range']
        have hr := List.range'_append (s := 0) (m := u + 1) (n := M - (u + 1)) (step := 1)
        have ha : 0 + 1 * (u + 1) = u + 1 := by omega
        have hb : u + 1 + (M - (u + 1)) = M := by omega
        rw [ha, hb] at hr; exact hr.symm
      rw [hsplit, sumNat_append]; omega
    rw [cellStartPos_step] at hle_M
    omega
  have hrm_eq : runMult n π d =
      sumNat (List.range n) (fun i =>
        sumNat (List.range (n - i)) (fun len => if segSum π i (i + len) == d then 1 else 0)) := by
    unfold runMult allConsecSums
    have hfl : ∀ {α : Type} (l : List α) (g : α → List Nat) (p : Nat → Bool),
        ((l.flatMap g).filter p).length = sumNat l (fun a => ((g a).filter p).length) := by
      intro α l g p; induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.filter_append, sumNat, ih]
    rw [hfl]
    apply sumNat_congr; intro i _
    have hml : ∀ (l : List Nat) (f : Nat → Nat),
        ((l.map f).filter (· == d)).length = sumNat l (fun x => if f x == d then 1 else 0) := by
      intro l f; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons, sumNat]
        by_cases hc : (f x == d) = true
        · simp [hc, ih]; omega
        · simp [hc, ih]
    exact hml (List.range (n - i)) (fun len => segSum π i (i + len))
  rw [hrm_eq]
  have houter := sumNat_range_ge_blocks n
    (fun i => sumNat (List.range (n - i)) (fun len => if segSum π i (i + len) == d then 1 else 0))
    ((List.range M).map (cellStartPos B_bits C B_ord))
    ((List.range M).map (fun u => (B_ord.getD u []).length))
    (by simp)
    (by
      intro u hu
      simp only [List.length_map, List.length_range] at hu
      have hg1 : ((List.range M).map (cellStartPos B_bits C B_ord)).getD u 0 =
          cellStartPos B_bits C B_ord u := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range (by omega : u < M), Option.map_some, Option.getD_some]
      have hg2 : ((List.range M).map (cellStartPos B_bits C B_ord)).getD (u + 1) 0 =
          cellStartPos B_bits C B_ord (u + 1) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range (by omega : u + 1 < M), Option.map_some, Option.getD_some]
      have hgl : ((List.range M).map (fun j => (B_ord.getD j []).length)).getD u 0 =
          (B_ord.getD u []).length := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range (by omega : u < M), Option.map_some, Option.getD_some]
      rw [hg1, hg2, hgl, cellStartPos_step]; omega)
    (by
      intro u hu
      simp only [List.length_map, List.length_range] at hu
      have hg1 : ((List.range M).map (cellStartPos B_bits C B_ord)).getD u 0 =
          cellStartPos B_bits C B_ord u := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range hu, Option.map_some, Option.getD_some]
      have hgl : ((List.range M).map (fun j => (B_ord.getD j []).length)).getD u 0 =
          (B_ord.getD u []).length := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                   List.getElem?_range hu, Option.map_some, Option.getD_some]
      rw [hg1, hgl]; exact hpos_end u hu)
  refine Nat.le_trans ?_ houter
  simp only [List.length_map, List.length_range]
  apply sumNat_le
  intro u hu
  have huM : u < M := List.mem_range.mp hu
  have hg_s : ((List.range M).map (cellStartPos B_bits C B_ord)).getD u 0 =
      cellStartPos B_bits C B_ord u := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_range huM, Option.map_some, Option.getD_some]
  have hg_l : ((List.range M).map (fun j => (B_ord.getD j []).length)).getD u 0 =
      (B_ord.getD u []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_range huM, Option.map_some, Option.getD_some]
  rw [hg_s, hg_l]
  unfold crossCount
  rw [sumNat_swap]
  apply sumNat_le
  intro k hk
  have hku : k < (B_ord.getD u []).length := List.mem_range.mp hk
  let i := cellStartPos B_bits C B_ord u + k
  let vs := List.range' (u + 1) (M - 1 - u)
  have hinner := sumNat_range_ge_blocks (n - i)
    (fun len => if segSum π i (i + len) == d then 1 else 0)
    (vs.map (fun v => cellStartPos B_bits C B_ord v - 1 - i))
    (vs.map (fun v => (B_ord.getD v []).length))
    (by simp)
    (by
      intro idx hidx
      simp only [List.length_map, List.length_range', vs] at hidx
      have hv_lt : u + 1 + idx < M := by omega
      have hvs1 : vs.getD idx 0 = u + 1 + idx := by
        simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_range' (by omega : idx < M - 1 - u),
                   Option.getD_some]; omega
      have hvs2 : vs.getD (idx + 1) 0 = u + 1 + idx + 1 := by
        simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_range' (by omega : idx + 1 < M - 1 - u),
                   Option.getD_some]; omega
      have hg1 : (vs.map (fun v => cellStartPos B_bits C B_ord v - 1 - i)).getD idx 0 =
          cellStartPos B_bits C B_ord (u + 1 + idx) - 1 - i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : vs[idx]? = some (u + 1 + idx) := by
          simp only [vs, List.getElem?_range' (by omega : idx < M - 1 - u)]; congr 1; omega
        rw [this]; rfl
      have hg2 : (vs.map (fun v => cellStartPos B_bits C B_ord v - 1 - i)).getD (idx + 1) 0 =
          cellStartPos B_bits C B_ord (u + 1 + idx + 1) - 1 - i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : vs[idx + 1]? = some (u + 1 + idx + 1) := by
          simp only [vs, List.getElem?_range' (by omega : idx + 1 < M - 1 - u)]; congr 1; omega
        rw [this]; rfl
      have hgl : (vs.map (fun v => (B_ord.getD v []).length)).getD idx 0 =
          (B_ord.getD (u + 1 + idx) []).length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : vs[idx]? = some (u + 1 + idx) := by
          simp only [vs, List.getElem?_range' (by omega : idx < M - 1 - u)]; congr 1; omega
        rw [this]; rfl
      rw [hg1, hg2, hgl, cellStartPos_step]
      have hge := cellStartPos_add_le B_bits C B_ord u (u + 1 + idx) (by omega)
      omega)
    (by
      intro idx hidx
      simp only [List.length_map, List.length_range', vs] at hidx
      have hv_lt : u + 1 + idx < M := by omega
      have hg1 : (vs.map (fun v => cellStartPos B_bits C B_ord v - 1 - i)).getD idx 0 =
          cellStartPos B_bits C B_ord (u + 1 + idx) - 1 - i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : vs[idx]? = some (u + 1 + idx) := by
          simp only [vs, List.getElem?_range' (by omega : idx < M - 1 - u)]; congr 1; omega
        rw [this]; rfl
      have hgl : (vs.map (fun v => (B_ord.getD v []).length)).getD idx 0 =
          (B_ord.getD (u + 1 + idx) []).length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : vs[idx]? = some (u + 1 + idx) := by
          simp only [vs, List.getElem?_range' (by omega : idx < M - 1 - u)]; congr 1; omega
        rw [this]; rfl
      rw [hg1, hgl]
      have hge := cellStartPos_add_le B_bits C B_ord u (u + 1 + idx) (by omega)
      have hend := hpos_end (u + 1 + idx) hv_lt
      omega)
  refine Nat.le_trans ?_ hinner
  simp only [List.length_map, List.length_range', vs]
  have hvs_map : sumNat (List.range' (u + 1) (M - 1 - u))
      (fun v => ((List.range (B_ord.getD v []).length).filter (fun l =>
        decide (cellBaseSum M b0 B_bits C B_ord v + sumL ((B_ord.getD v []).take l) + δ.getD v 0 =
          cellBaseSum M b0 B_bits C B_ord u + sumL ((B_ord.getD u []).take k) + δ.getD u 0 + d))).length) =
      sumNat (List.range (M - 1 - u)) (fun idx =>
        ((List.range (B_ord.getD (u + 1 + idx) []).length).filter (fun l =>
          decide (cellBaseSum M b0 B_bits C B_ord (u + 1 + idx) +
            sumL ((B_ord.getD (u + 1 + idx) []).take l) + δ.getD (u + 1 + idx) 0 =
            cellBaseSum M b0 B_bits C B_ord u + sumL ((B_ord.getD u []).take k) + δ.getD u 0 + d))).length) := by
    have hm : List.range' (u + 1) (M - 1 - u) = (List.range (M - 1 - u)).map (fun idx => u + 1 + idx) := by
      generalize M - 1 - u = L
      induction L with
      | zero => rfl
      | succ r ihr => rw [range'_succ_end, List.range_succ, List.map_append, List.map_singleton, ihr]
    rw [hm, sumNat_map]
  rw [hvs_map]
  apply sumNat_le
  intro idx hidx
  have hidx_lt : idx < M - 1 - u := List.mem_range.mp hidx
  let v := u + 1 + idx
  have hvM : v < M := by omega
  have hg1 : ((List.range' (u + 1) (M - 1 - u)).map (fun w => cellStartPos B_bits C B_ord w - 1 - i)).getD idx 0 =
      cellStartPos B_bits C B_ord v - 1 - i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hidx_lt]
    simp [v]
  have hgl : ((List.range' (u + 1) (M - 1 - u)).map (fun w => (B_ord.getD w []).length)).getD idx 0 =
      (B_ord.getD v []).length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hidx_lt]
    simp [v]
  rw [hg1, hgl]
  have hfilt_sum : ∀ (L : List Nat) (p : Nat → Bool),
      (L.filter p).length = sumNat L (fun l => if p l then 1 else 0) := by
    intro L p; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, sumNat]
      by_cases hc : p x = true
      · simp [hc, ih]; omega
      · simp [hc, ih]
  rw [hfilt_sum]
  apply sumNat_le
  intro l hl
  have hlv : l < (B_ord.getD v []).length := List.mem_range.mp hl
  have hge := cellStartPos_add_le B_bits C B_ord u v (by omega)
  have hdu : δ.getD u 0 < C * 2 ^ B_bits := by
    have ⟨hlenδ, hallδ⟩ := hδ
    have : δ.getD u 0 = δ[u]'(hlenδ.symm ▸ huM) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenδ.symm ▸ huM), Option.getD_some]
    rw [this]; exact hallδ _ (List.getElem_mem _)
  have hdv : δ.getD v 0 < C * 2 ^ B_bits := by
    have ⟨hlenδ, hallδ⟩ := hδ
    have : δ.getD v 0 = δ[v]'(hlenδ.symm ▸ hvM) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenδ.symm ▸ hvM), Option.getD_some]
    rw [this]; exact hallδ _ (List.getElem_mem _)
  have hpu := buildPerm_prefSum M b0 B_bits C B_ord tailRem δ u k huM (Nat.le_of_lt hku) hdu
  have hpv := buildPerm_prefSum M b0 B_bits C B_ord tailRem δ v l hvM (Nat.le_of_lt hlv) hdv
  have hseg : rangeSum π 0 i + segSum π i (i + (cellStartPos B_bits C B_ord v - 1 - i + l)) =
      rangeSum π 0 (cellStartPos B_bits C B_ord v + l) := by
    unfold segSum
    have hadd_len : i + (i + (cellStartPos B_bits C B_ord v - 1 - i + l) + 1 - i) =
        cellStartPos B_bits C B_ord v + l := by omega
    have h0 := rangeSum_add π 0 i (i + (cellStartPos B_bits C B_ord v - 1 - i + l) + 1 - i)
    simp only [Nat.zero_add] at h0
    rw [← h0, hadd_len]
  change rangeSum π 0 i = cellBaseSum M b0 B_bits C B_ord u + δ.getD u 0 + sumL ((B_ord.getD u []).take k) at hpu
  change rangeSum π 0 (cellStartPos B_bits C B_ord v + l) =
      cellBaseSum M b0 B_bits C B_ord v + δ.getD v 0 + sumL ((B_ord.getD v []).take l) at hpv
  by_cases hcond : cellBaseSum M b0 B_bits C B_ord (u + 1 + idx) +
      sumL ((B_ord.getD (u + 1 + idx) []).take l) + δ.getD (u + 1 + idx) 0 =
      cellBaseSum M b0 B_bits C B_ord u + sumL ((B_ord.getD u []).take k) + δ.getD u 0 + d
  · have hseg_eq : segSum π i (i + (cellStartPos B_bits C B_ord v - 1 - i + l)) = d := by
      rw [hpu, hpv] at hseg
      change cellBaseSum M b0 B_bits C B_ord v + sumL ((B_ord.getD v []).take l) + δ.getD v 0 =
        cellBaseSum M b0 B_bits C B_ord u + sumL ((B_ord.getD u []).take k) + δ.getD u 0 + d at hcond
      omega
    simp only [hcond, decide_true, hseg_eq, beq_self_eq_true, ↓reduceIte]
    exact Nat.le_refl 1
  · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_le _

/-! ============================================================================
    SECTION 8: Cube-Averaged Multiplicity Bound & Discrete Meta-Barrier
    ============================================================================ -/

/-- **Lemma 8.1 (`crossCount_double_sum_lower`):**
    Exact pure-`Nat` double-average lower bound on `∑_{a<W} ∑_{b<W} crossCount u v a b d`. -/
theorem crossCount_double_sum_lower (n W : Nat) (hn : 0 < n) (hW : 3 * n + 1 ≤ W)
    (Base_u Base_v : Nat) (ord_u ord_v : List Nat)
    (hSu : 0 < sumL ord_u) (hSv : 0 < sumL ord_v)
    (hbnd_u : ∀ x ∈ ord_u, x ≤ n) (hbnd_v : ∀ x ∈ ord_v, x ≤ n)
    (hlin_u : ∀ k ≤ ord_u.length,
      ord_u.length * sumL (ord_u.take k) ≤ k * sumL ord_u + ord_u.length * n ∧
      k * sumL ord_u ≤ ord_u.length * sumL (ord_u.take k) + ord_u.length * n)
    (hlin_v : ∀ l ≤ ord_v.length,
      ord_v.length * sumL (ord_v.take l) ≤ l * sumL ord_v + ord_v.length * n ∧
      l * sumL ord_v ≤ ord_v.length * sumL (ord_v.take l) + ord_v.length * n)
    (d L_k R_k : Nat) (hLR : L_k + 3 * n ≤ R_k) (hRS : R_k ≤ sumL ord_u)
    (hlo : Base_v + W ≤ Base_u + L_k + d)
    (hhi : Base_u + R_k + W + d ≤ Base_v + sumL ord_v) :
    ord_u.length * (R_k - L_k - 3 * n) * (ord_v.length * (W - 1 - 3 * n)) * W ≤
      sumL ord_u * sumL ord_v *
      sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
        crossCount Base_u Base_v ord_u ord_v a b d)) := by
  have hfilt_sum : ∀ (L : List Nat) (p : Nat → Bool),
      (L.filter p).length = sumNat L (fun x => if p x then 1 else 0) := by
    intro L p; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, sumNat]
      by_cases hc : p x = true
      · simp [hc, ih]; omega
      · simp [hc, ih]
  have hhit_b : ∀ (X T : Nat), X ≤ T → T < X + W →
      1 ≤ sumNat (List.range W) (fun b => if decide (X + b = T) then 1 else 0) := by
    intro X T hXT hTW
    have hb_mem : T - X ∈ List.range W := List.mem_range.mpr (by omega)
    have hle := sumNat_mem_le (List.range W) (fun b => if decide (X + b = T) then 1 else 0) hb_mem
    have heq : X + (T - X) = T := by omega
    simp only [heq, decide_true, ↓reduceIte] at hle
    exact hle
  let filt_u := (List.range ord_u.length).filter
    (fun k => decide (L_k ≤ sumL (ord_u.take k) ∧ sumL (ord_u.take k) ≤ R_k))
  have hfixed_a : ∀ a ∈ List.range W,
      filt_u.length * (ord_v.length * (W - 1 - 3 * n)) ≤
        sumL ord_v * sumNat (List.range W) (fun b => crossCount Base_u Base_v ord_u ord_v a b d) := by
    intro a ha
    have haW : a < W := List.mem_range.mp ha
    unfold crossCount
    rw [sumNat_swap, ← sumNat_mul_left]
    have hrestrict : ∀ (L : List Nat) (p : Nat → Bool) (f : Nat → Nat),
        sumNat (L.filter p) f ≤ sumNat L f := by
      intro L p f; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hpx : p x = true
        · simp only [hpx, ↓reduceIte, sumNat]; omega
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte, sumNat]; omega
    have hstep1 : filt_u.length * (ord_v.length * (W - 1 - 3 * n)) ≤
        sumNat filt_u (fun k =>
          sumL ord_v * sumNat (List.range W) (fun b =>
            ((List.range ord_v.length).filter (fun l =>
              decide (Base_v + sumL (ord_v.take l) + b =
                Base_u + sumL (ord_u.take k) + a + d))).length)) := by
      rw [← sumNat_const filt_u (ord_v.length * (W - 1 - 3 * n))]
      apply sumNat_le
      intro k hk
      have ⟨hk_mem, hk_prop⟩ := List.mem_filter.mp hk
      have ⟨hkL, hkR⟩ := of_decide_eq_true hk_prop
      let target := Base_u + sumL (ord_u.take k) + a + d
      let L_l := target + 1 - W - Base_v
      let R_l := target - Base_v
      have hL_l_R : L_l + 3 * n ≤ R_l := by omega
      have hR_l_S : R_l ≤ sumL ord_v := by omega
      have hsub_len : R_l - L_l - 3 * n = W - 1 - 3 * n := by omega
      have hcnt_v := linear_interval_count n hn ord_v hSv hbnd_v hlin_v L_l R_l hL_l_R hR_l_S
      rw [hsub_len] at hcnt_v
      refine Nat.le_trans hcnt_v (Nat.mul_le_mul_left (sumL ord_v) ?_)
      have hinner_eq : sumNat (List.range W) (fun b =>
          ((List.range ord_v.length).filter (fun l =>
            decide (Base_v + sumL (ord_v.take l) + b = target))).length) =
          sumNat (List.range ord_v.length) (fun l =>
            sumNat (List.range W) (fun b =>
              if decide (Base_v + sumL (ord_v.take l) + b = target) then 1 else 0)) := by
        have h1 : ∀ b, ((List.range ord_v.length).filter (fun l =>
            decide (Base_v + sumL (ord_v.take l) + b = target))).length =
            sumNat (List.range ord_v.length) (fun l =>
              if decide (Base_v + sumL (ord_v.take l) + b = target) then 1 else 0) :=
          fun b => hfilt_sum _ _
        simp only [h1]
        rw [sumNat_swap]
      rw [hinner_eq, hfilt_sum]
      apply sumNat_le
      intro l _
      by_cases hl : L_l ≤ sumL (ord_v.take l) ∧ sumL (ord_v.take l) ≤ R_l
      · simp only [decide_eq_true hl, ↓reduceIte]
        exact hhit_b (Base_v + sumL (ord_v.take l)) target (by omega) (by omega)
      · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
    exact Nat.le_trans hstep1 (hrestrict (List.range ord_u.length) _ _)
  have hsum_a := sumNat_le (List.range W)
    (fun _ => filt_u.length * (ord_v.length * (W - 1 - 3 * n)))
    (fun a => sumL ord_v * sumNat (List.range W) (fun b => crossCount Base_u Base_v ord_u ord_v a b d))
    hfixed_a
  rw [sumNat_const, List.length_range, sumNat_mul_left] at hsum_a
  have hcnt_u := linear_interval_count n hn ord_u hSu hbnd_u hlin_u L_k R_k hLR hRS
  have h1 : ord_u.length * (R_k - L_k - 3 * n) * (ord_v.length * (W - 1 - 3 * n)) * W ≤
      sumL ord_u * filt_u.length * (ord_v.length * (W - 1 - 3 * n)) * W :=
    Nat.mul_le_mul_right W (Nat.mul_le_mul_right (ord_v.length * (W - 1 - 3 * n)) hcnt_u)
  have h2 : sumL ord_u * filt_u.length * (ord_v.length * (W - 1 - 3 * n)) * W =
      sumL ord_u * (W * (filt_u.length * (ord_v.length * (W - 1 - 3 * n)))) := by
    rw [Nat.mul_assoc (sumL ord_u) filt_u.length, Nat.mul_comm _ W,
        Nat.mul_left_comm W (sumL ord_u)]
  have h3 : sumL ord_u * (W * (filt_u.length * (ord_v.length * (W - 1 - 3 * n)))) ≤
      sumL ord_u * (sumL ord_v * sumNat (List.range W) (fun a =>
        sumNat (List.range W) (fun b => crossCount Base_u Base_v ord_u ord_v a b d))) :=
    Nat.mul_le_mul_left (sumL ord_u) hsum_a
  rw [← Nat.mul_assoc (sumL ord_u) (sumL ord_v)] at h3
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- Pure `Nat` Bernoulli inequality: `(P - r) * P ^ r ≤ P * (P - 1) ^ r` for `r ≤ P`. -/
theorem bernoulli_pow_nat (P r : Nat) (hr : r ≤ P) :
    (P - r) * P ^ r ≤ P * (P - 1) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ P := by omega
    have hih := ih hk
    have hstep : (P - (k + 1)) * P ≤ (P - 1) * (P - k) := by
      have h1 : (P - 1) * (P - k) + (P - k) = P * (P - k) := by
        rw [← Nat.succ_mul (P - 1) (P - k), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have h2 : (P - (k + 1)) * P + P = (P - k) * P := by
        rw [← Nat.succ_mul (P - (k + 1)) P, Nat.succ_eq_add_one, show P - (k + 1) + 1 = P - k by omega]
      have hcomm : P * (P - k) = (P - k) * P := Nat.mul_comm _ _
      omega
    calc (P - (k + 1)) * P ^ (k + 1)
      _ = ((P - (k + 1)) * P) * P ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (P ^ k) P, ← Nat.mul_assoc]
      _ ≤ ((P - 1) * (P - k)) * P ^ k := Nat.mul_le_mul_right (P ^ k) hstep
      _ = (P - 1) * ((P - k) * P ^ k) := Nat.mul_assoc _ _ _
      _ ≤ (P - 1) * (P * (P - 1) ^ k) := Nat.mul_le_mul_left (P - 1) hih
      _ = P * (P - 1) ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm ((P - 1) ^ k) (P - 1), Nat.mul_left_comm]

theorem bernoulli_7_D_err (D_err : Nat) (hD : 1 ≤ D_err) :
    (2 * D_err - 1) * (16 * D_err) ^ 7 ≤ 2 * D_err * (16 * D_err - 1) ^ 7 := by
  let P := 16 * D_err
  have h7 := bernoulli_pow_nat P 7 (by omega)
  have h1 : (2 * D_err - 1) * P ≤ 2 * D_err * (P - 7) := by
    have ha : (2 * D_err - 1) * P + P = 2 * D_err * P := by
      have : 2 * D_err = (2 * D_err - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    have hb : 2 * D_err * (P - 7) + 2 * D_err * 7 = 2 * D_err * P := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have h2 : (2 * D_err - 1) * (P * P ^ 7) ≤ 2 * D_err * (P * (P - 1) ^ 7) := by
    calc (2 * D_err - 1) * (P * P ^ 7)
      _ = ((2 * D_err - 1) * P) * P ^ 7 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 * D_err * (P - 7)) * P ^ 7 := Nat.mul_le_mul_right _ h1
      _ = 2 * D_err * ((P - 7) * P ^ 7) := Nat.mul_assoc _ _ _
      _ ≤ 2 * D_err * (P * (P - 1) ^ 7) := Nat.mul_le_mul_left _ h7
  have h3 : P * ((2 * D_err - 1) * P ^ 7) ≤ P * (2 * D_err * (P - 1) ^ 7) := by
    rw [Nat.mul_left_comm P (2 * D_err - 1), Nat.mul_left_comm P (2 * D_err)]
    exact h2
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

theorem sum_linear_weights (D : Nat) :
    D * D ≤ 2 * sumNat (List.range (D + 1)) (fun t => t) ∧
    D * D ≤ 2 * sumNat (List.range (D + 1)) (fun t => D - t) := by
  have h1 : 2 * sumNat (List.range (D + 1)) (fun t => t) = D * (D + 1) := by
    have h := sumNat_range_id (D + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [Nat.mul_comm (D + 1) D] at h
    exact h
  have h2 : sumNat (List.range (D + 1)) (fun t => D - t) +
      sumNat (List.range (D + 1)) (fun t => t) = (D + 1) * D := by
    rw [← sumNat_add]
    have hc : sumNat (List.range (D + 1)) (fun t => (D - t) + t) =
        sumNat (List.range (D + 1)) (fun _ => D) := by
      apply sumNat_congr; intro t ht
      have := List.mem_range.mp ht; omega
    rw [hc, sumNat_const, List.length_range]
  have hmul : D * (D + 1) = D * D + D := by rw [Nat.mul_add, Nat.mul_one]
  have hcomm : (D + 1) * D = D * (D + 1) := Nat.mul_comm _ _
  exact ⟨by omega, by omega⟩

/-- Picking the two disjoint lags `v = u + ℓ` and `v = u + ℓ + 1` out of `u < v < M`. -/
theorem sum_two_lags_le (M ℓ : Nat) (hℓ1 : 1 ≤ ℓ) (hℓM : ℓ < M) (g : Nat → Nat → Nat) :
    sumNat (List.range (M - ℓ)) (fun u => g u (u + ℓ)) +
    sumNat (List.range (M - 1 - ℓ)) (fun u => g u (u + ℓ + 1)) ≤
    sumNat (List.range M) (fun u => sumNat (List.range' (u + 1) (M - 1 - u)) (fun v => g u v)) := by
  have hpad : ∀ (A B : Nat) (hAB : A ≤ B) (f : Nat → Nat),
      sumNat (List.range A) f = sumNat (List.range B) (fun u => if u < A then f u else 0) := by
    intro A B hAB f
    have hsplit : List.range B = List.range A ++ List.range' A (B - A) := by
      rw [range_eq_range', range_eq_range']
      have hr := List.range'_append (s := 0) (m := A) (n := B - A) (step := 1)
      have ha : 0 + 1 * A = A := by omega
      have hb : A + (B - A) = B := by omega
      rw [ha, hb] at hr; exact hr.symm
    rw [hsplit, sumNat_append]
    have h1 : sumNat (List.range A) (fun u => if u < A then f u else 0) = sumNat (List.range A) f := by
      apply sumNat_congr; intro u hu; simp [List.mem_range.mp hu]
    have h2 : sumNat (List.range' A (B - A)) (fun u => if u < A then f u else 0) = 0 := by
      have : sumNat (List.range' A (B - A)) (fun u => if u < A then f u else 0) =
          sumNat (List.range' A (B - A)) (fun _ => 0) := by
        apply sumNat_congr; intro u hu
        have := (mem_range'_iff A (B - A) u).mp hu
        simp [show ¬(u < A) by omega]
      rw [this, sumNat_const, Nat.mul_zero]
    rw [h1, h2, Nat.add_zero]
  rw [hpad (M - ℓ) M (by omega), hpad (M - 1 - ℓ) M (by omega), ← sumNat_add]
  apply sumNat_le
  intro u hu
  have huM : u < M := List.mem_range.mp hu
  by_cases h1 : u < M - 1 - ℓ
  · have h2 : u < M - ℓ := by omega
    simp only [h1, h2, ↓reduceIte]
    have hmem1 : u + ℓ ∈ List.range' (u + 1) (M - 1 - u) :=
      (mem_range'_iff (u + 1) (M - 1 - u) (u + ℓ)).mpr ⟨by omega, by omega⟩
    have hmem2 : u + ℓ + 1 ∈ List.range' (u + 1) (M - 1 - u) :=
      (mem_range'_iff (u + 1) (M - 1 - u) (u + ℓ + 1)).mpr ⟨by omega, by omega⟩
    have hp1 := List.perm_cons_erase hmem1
    have hmem2' : u + ℓ + 1 ∈ (List.range' (u + 1) (M - 1 - u)).erase (u + ℓ) :=
      (List.mem_cons.mp (hp1.subset hmem2)).resolve_left (by omega)
    have hp2 := List.perm_cons_erase hmem2'
    have htot := hp1.trans (List.Perm.cons (u + ℓ) hp2)
    have hsum := sumNat_perm htot (fun v => g u v)
    rw [hsum, sumNat_cons, sumNat_cons]; omega
  · by_cases h2 : u < M - ℓ
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
      have hmem1 : u + ℓ ∈ List.range' (u + 1) (M - 1 - u) :=
        (mem_range'_iff (u + 1) (M - 1 - u) (u + ℓ)).mpr ⟨by omega, by omega⟩
      exact sumNat_mem_le (List.range' (u + 1) (M - 1 - u)) (fun v => g u v) hmem1
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _

/-- Square root monotonicity in `Nat`: `a * a ≤ b * b → a ≤ b`. -/
private theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := Nat.lt_of_not_le hnot
  have h1 : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  omega

/-- Macro-sum and base-offset approximation from `robin_hood_balanced_partition`. -/
theorem cellBaseSum_approx (M b0 B_bits C n n_work : Nat) (hM : 2 ≤ M) (hn : 1 ≤ n)
    (hnw : n_work ≤ n)
    (hJ_bnd : ∀ x ∈ allGadgetElems M b0 B_bits C, 1 ≤ x ∧ x ≤ n_work)
    (B_ord : List (List Nat)) (S_bulk : List Nat)
    (hbal : ∀ j < M,
      M * sumL (B_ord.getD j []) ≤ sumL S_bulk + M * M * ((4 * (2 * M * (B_bits + C)) + 2) * n_work) ∧
      sumL S_bulk ≤ M * sumL (B_ord.getD j []) + M * M * ((4 * (2 * M * (B_bits + C)) + 2) * n_work)) :
    let R_tot := 2 * M * (B_bits + C)
    let Δ := sumL S_bulk / M
    let E_base := 6 * M * M * (R_tot + 1) * n
    (∀ w < M, sumL (B_ord.getD w []) ≤ Δ + E_base ∧ Δ ≤ sumL (B_ord.getD w []) + E_base) ∧
    (∀ u v, u < v → v < M →
      cellBaseSum M b0 B_bits C B_ord v ≤ cellBaseSum M b0 B_bits C B_ord u + (v - u) * Δ + E_base ∧
      cellBaseSum M b0 B_bits C B_ord u + (v - u) * Δ ≤ cellBaseSum M b0 B_bits C B_ord v + E_base) := by
  intro R_tot Δ E_base
  have hM_pos : 0 < M := by omega
  have hdm : M * Δ + sumL S_bulk % M = sumL S_bulk := Nat.div_add_mod (sumL S_bulk) M
  have hmod : sumL S_bulk % M < M := Nat.mod_lt (sumL S_bulk) hM_pos
  have hcell_dev : ∀ w < M,
      sumL (B_ord.getD w []) ≤ Δ + M * (4 * R_tot + 3) * n ∧
      Δ ≤ sumL (B_ord.getD w []) + M * (4 * R_tot + 3) * n := by
    intro w hw
    have ⟨h1, h2⟩ := hbal w hw
    change M * sumL (B_ord.getD w []) ≤ sumL S_bulk + M * M * ((4 * R_tot + 2) * n_work) at h1
    change sumL S_bulk ≤ M * sumL (B_ord.getD w []) + M * M * ((4 * R_tot + 2) * n_work) at h2
    have hE_le : M * M * ((4 * R_tot + 2) * n_work) ≤ M * (M * (4 * R_tot + 2) * n) := by
      have ha : (4 * R_tot + 2) * n_work ≤ (4 * R_tot + 2) * n := Nat.mul_le_mul_left _ hnw
      have hb := Nat.mul_le_mul_left (M * M) ha
      rw [Nat.mul_assoc M M ((4 * R_tot + 2) * n), ← Nat.mul_assoc M (4 * R_tot + 2) n] at hb
      exact hb
    have hM_add : M + M * (M * (4 * R_tot + 2) * n) ≤ M * (M * (4 * R_tot + 3) * n) := by
      have ha : M * (M * (4 * R_tot + 3) * n) = M * (M * (4 * R_tot + 2) * n) + M * (M * n) := by
        have h1' : M * (4 * R_tot + 3) * n = M * (4 * R_tot + 2) * n + M * n := by
          rw [show 4 * R_tot + 3 = (4 * R_tot + 2) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        rw [h1', Nat.mul_add]
      have hb : M ≤ M * (M * n) := by
        have : 1 ≤ M * n := Nat.mul_pos hM_pos (by omega)
        calc M = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * (M * n) := Nat.mul_le_mul_left M this
      omega
    constructor
    · have hmul : M * sumL (B_ord.getD w []) ≤ M * (Δ + M * (4 * R_tot + 3) * n) := by
        rw [Nat.mul_add]; omega
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    · have hmul : M * Δ ≤ M * (sumL (B_ord.getD w []) + M * (4 * R_tot + 3) * n) := by
        rw [Nat.mul_add]; omega
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
  have hgad_ub : ∀ j < M, cellGadgetSum M b0 B_bits C j ≤ 2 * (B_bits + C) * n := by
    intro j hj
    unfold cellGadgetSum
    have hlen : (cellGadgetElems M b0 B_bits C j).length = 2 * (B_bits + C) := by
      have hp := (prePost_perm M b0 B_bits C j 0).length_eq
      rw [List.length_append, preCell_length, postCell_length] at hp; omega
    rw [sumL_eq_sumNat]
    have hle := sumNat_le (cellGadgetElems M b0 B_bits C j) id (fun _ => n) (fun x hx => by
      have hmem : x ∈ allGadgetElems M b0 B_bits C :=
        List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩
      have := (hJ_bnd x hmem).2; simp [id]; omega)
    rwa [sumNat_const, hlen] at hle
  have hpre_ub : ∀ j < M, basePreSum M b0 B_bits C j ≤ 2 * (B_bits + C) * n := by
    intro j hj
    have hsub_le : basePreSum M b0 B_bits C j ≤ cellGadgetSum M b0 B_bits C j := by
      unfold basePreSum cellGadgetSum cellGadgetElems
      have hgen : ∀ ps : List (Nat × Nat), sumL (ps.map Prod.fst) ≤ sumL (ps.flatMap (fun p => [p.1, p.2])) := by
        intro ps; induction ps with
        | nil => exact Nat.le_refl 0
        | cons p rest ih => simp [sumL]; omega
      exact hgen (cellPairs M b0 B_bits C j)
    exact Nat.le_trans hsub_le (hgad_ub j hj)
  have hE_slack : M * (M * (4 * R_tot + 3) * n) + 2 * (R_tot * n) ≤ E_base := by
    have h1 : M * (M * (4 * R_tot + 3) * n) = M * M * (4 * R_tot + 3) * n := by ac_rfl
    have h2 : 2 * (R_tot * n) ≤ M * M * (2 * R_tot) * n := by
      have ha : 2 ≤ M * M := by have := Nat.mul_le_mul hM hM; omega
      have hb : 2 * R_tot ≤ M * M * (2 * R_tot) := by
        have := Nat.mul_le_mul_right (2 * R_tot) ha
        have : 2 * R_tot ≤ 2 * (2 * R_tot) := by omega
        omega
      rw [← Nat.mul_assoc 2 R_tot n]
      exact Nat.mul_le_mul_right n hb
    have h3 : M * M * (4 * R_tot + 3) * n + M * M * (2 * R_tot) * n =
        M * M * (6 * R_tot + 3) * n := by
      rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
    have h4 : M * M * (6 * R_tot + 3) * n ≤ 6 * M * M * (R_tot + 1) * n := by
      have ha : 6 * M * M * (R_tot + 1) = M * M * (6 * R_tot + 6) := by
        rw [Nat.mul_assoc 6 M M, Nat.mul_comm 6 (M * M), Nat.mul_assoc (M * M) 6 (R_tot + 1),
            Nat.mul_add, Nat.mul_one]
      rw [ha]
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left (M * M) (by omega))
    omega
  constructor
  · intro w hw
    have ⟨h1, h2⟩ := hcell_dev w hw
    have hstep : M * (4 * R_tot + 3) * n ≤ M * (M * (4 * R_tot + 3) * n) := by
      calc M * (4 * R_tot + 3) * n = 1 * (M * (4 * R_tot + 3) * n) := (Nat.one_mul _).symm
        _ ≤ M * (M * (4 * R_tot + 3) * n) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨by omega, by omega⟩
  · intro u v huv hvM
    unfold cellBaseSum
    have hsplit : List.range v = List.range u ++ List.range' u (v - u) := by
      rw [range_eq_range', range_eq_range']
      have hr := List.range'_append (s := 0) (m := u) (n := v - u) (step := 1)
      have ha : 0 + 1 * u = u := by omega
      have hb : u + (v - u) = v := by omega
      rw [ha, hb] at hr; exact hr.symm
    rw [hsplit, sumNat_append]
    have hsum_mid_ub : sumNat (List.range' u (v - u)) (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j [])) ≤
        (v - u) * Δ + (v - u) * (M * (4 * R_tot + 3) * n) + (v - u) * (2 * (B_bits + C) * n) := by
      have hle := sumNat_le (List.range' u (v - u))
        (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j []))
        (fun _ => 2 * (B_bits + C) * n + (Δ + M * (4 * R_tot + 3) * n))
        (fun j hj => by
          have hjb := (mem_range'_iff u (v - u) j).mp hj
          have hjM : j < M := by omega
          exact Nat.add_le_add (hgad_ub j hjM) (hcell_dev j hjM).1)
      rw [sumNat_const, List.length_range', Nat.mul_add (v - u), Nat.mul_add (v - u)] at hle
      omega
    have hsum_mid_lb : (v - u) * Δ ≤
        sumNat (List.range' u (v - u)) (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j [])) +
        (v - u) * (M * (4 * R_tot + 3) * n) := by
      have hle := sumNat_le (List.range' u (v - u))
        (fun _ => Δ)
        (fun j => cellGadgetSum M b0 B_bits C j + sumL (B_ord.getD j []) + M * (4 * R_tot + 3) * n)
        (fun j hj => by
          have hjb := (mem_range'_iff u (v - u) j).mp hj
          have hjM : j < M := by omega
          have := (hcell_dev j hjM).2; omega)
      rw [sumNat_const, List.length_range', sumNat_add, sumNat_const, List.length_range'] at hle
      exact hle
    have hvu_le_M : v - u ≤ M := by omega
    have h1 : (v - u) * (M * (4 * R_tot + 3) * n) ≤ M * (M * (4 * R_tot + 3) * n) :=
      Nat.mul_le_mul_right _ hvu_le_M
    have h2 : (v - u) * (2 * (B_bits + C) * n) ≤ R_tot * n := by
      have ha : M * (2 * (B_bits + C) * n) = R_tot * n := by
        show M * (2 * (B_bits + C) * n) = 2 * M * (B_bits + C) * n
        rw [Nat.mul_comm 2 M, Nat.mul_assoc M 2, ← Nat.mul_assoc M (2 * (B_bits + C)) n]
      rw [← ha]; exact Nat.mul_le_mul_right _ hvu_le_M
    have hpre_v : basePreSum M b0 B_bits C v ≤ R_tot * n := by
      have hv := hpre_ub v hvM
      have ha : 2 * (B_bits + C) * n ≤ R_tot * n := by
        show 2 * (B_bits + C) * n ≤ 2 * M * (B_bits + C) * n
        have : 2 * (B_bits + C) ≤ 2 * M * (B_bits + C) :=
          Nat.mul_le_mul_right (B_bits + C) (by omega)
        exact Nat.mul_le_mul_right n this
      omega
    have hpre_u : basePreSum M b0 B_bits C u ≤ R_tot * n := by
      have hu := hpre_ub u (by omega)
      have ha : 2 * (B_bits + C) * n ≤ R_tot * n := by
        show 2 * (B_bits + C) * n ≤ 2 * M * (B_bits + C) * n
        have : 2 * (B_bits + C) ≤ 2 * M * (B_bits + C) :=
          Nat.mul_le_mul_right (B_bits + C) (by omega)
        exact Nat.mul_le_mul_right n this
      omega
    exact ⟨by omega, by omega⟩

/-- **Theorem 8.1 (`discrete_linear_cert_barrier` — General Discrete Linear-Certificate Meta-Barrier):**
    For EVERY step density `m` of length `N ≥ 2` and total mass `Q > 0` whose descending sort `s`
    passes Konieczny's `checkTop`, and EVERY tolerance `epsNum / epsDen > 0`, there exists an
    explicit threshold `n0` such that for ALL `n ≥ n0` and EVERY valid discrete linear certificate
    `C : LinearCert n` (smooth, micro-oscillating, non-PSD, arbitrary `α_d, β_d`), there exists a
    genuine permutation `π` (`IsPerm n π`) satisfying
      `certEval n C π / (C.D · n²) ≥ trapT m N Q / (4 N Q²) − epsNum / epsDen`,
    stated in exact cross-multiplied integer form with ZERO `FloorBridge`, ZERO `AnalyticBridge`,
    and ZERO `Real`. -/
theorem discrete_linear_cert_barrier
    (m s : List Nat) (N Q : Nat) (hN : 2 ≤ N) (hQ : 0 < Q)
    (hlen : m.length = N) (hsum : sumL m = Q)
    (hs_perm : s.Perm m) (hs_desc : isDesc s = true) (hs_chk : checkTop N Q 0 0 s = true)
    (epsNum epsDen : Nat) (hepsN : 0 < epsNum) (hepsD : 0 < epsDen) :
    ∃ n0 : Nat, ∀ n ≥ n0, ∀ C : LinearCert n,
      ∃ π : Nat → Nat, IsPerm n π ∧
        (C.D : Int) * ((trapT m N Q * epsDen * (n * n) : Nat) : Int) ≤
          ((4 * N * (Q * Q) * epsDen : Nat) : Int) * certEval n C π +
          (C.D : Int) * ((4 * N * (Q * Q) * epsNum * (n * n) : Nat) : Int) := by
  let D_err := epsDen
  have hD_pos : 1 ≤ D_err := hepsD
  let K := 2 * D_err
  have hK_pos : 0 < K := by omega
  let m' := subdivide K m
  let s' := subdivide K s
  let M := K * N
  let Q' := K * Q
  have hM_ge4 : 4 ≤ M := by
    have : 2 * 2 ≤ K * N := Nat.mul_le_mul (by omega) hN
    omega
  have hM_ge2 : 2 ≤ M := by omega
  have hQ'_pos : 0 < Q' := Nat.mul_pos hK_pos hQ
  have hm'_len : m'.length = M := by rw [subdivide_length, hlen]
  have hm'_sum : sumL m' = Q' := by rw [subdivide_sumL, hsum]
  have hs'_len : s'.length = M := by rw [subdivide_length, hs_perm.length_eq, hlen]
  have hs'_sum : sumL s' = Q' := by rw [subdivide_sumL, sumL_perm hs_perm, hsum]
  have hs'_perm : s'.Perm m' := subdivide_perm K hs_perm
  have hs'_desc : isDesc s' = true := subdivide_isDesc K s hs_desc
  have hs'_chk : checkTop M Q' 0 0 s' = true :=
    subdivide_checkTop K N Q hK_pos s (hs_perm.length_eq.trans hlen)
      ((sumL_perm hs_perm).trans hsum) hs_chk
  let P := 16 * D_err
  let C_coarse := 64 * P
  let b0 := b0Of M
  have ⟨hb0_le_M, hM_le_pow_b0, _⟩ := b0Of_spec M
  let A_big := 2 * Q' + 200 * M * M * M * M * (C_coarse + 1)
  let X_thresh := P * A_big
  let n0 := 10 * X_thresh * X_thresh + 4 * M * M * M + 8 * M * C_coarse + 4 * 2 ^ b0 + 2 * Q' + 100
  refine ⟨n0, ?_⟩
  intro n hn C_cert
  have h4M3 : 4 * M * M * M = 2 * (2 * M * M * M) := by
    rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  have h8MC : 8 * M * C_coarse = 8 * (M * C_coarse) := Nat.mul_assoc 8 M C_coarse
  have hn1 : 1 ≤ n := by omega
  let B_bits := maxBOf n M Q'
  have hB_spec := maxBOf_spec n M Q' (by omega)
  let S_step := 2 ^ B_bits
  change 2 * M * M * M + 4 * S_step + Q' ≤ n ∧ n < 2 * M * M * M + 4 * 2 ^ (B_bits + 1) + Q' at hB_spec
  have hS_step_pos : 0 < S_step := Nat.pow_pos (by decide : 0 < 2)
  let W := C_coarse * S_step
  have hW_pos : 0 < W := Nat.mul_pos (by omega) hS_step_pos
  have hB0_le : b0 ≤ B_bits := by
    apply Classical.byContradiction
    intro hnot
    have hlt : B_bits + 1 ≤ b0 := by omega
    have hp : 2 ^ (B_bits + 1) ≤ 2 ^ b0 := pow2_monotone_le hlt
    omega
  have h2pow_succ : 4 * 2 ^ (B_bits + 1) = 8 * S_step := by
    show 4 * 2 ^ (B_bits + 1) = 8 * 2 ^ B_bits
    rw [Nat.pow_succ]; omega
  have hMC_le : M * C_coarse ≤ S_step := by omega
  have hn_le_16S : n ≤ 16 * S_step := by
    have h1 : 2 * M * M * M + Q' ≤ n / 2 := by omega
    -- Actually even simpler: 2 * M^3 + Q' < 8 * S_step? Wait: n ≥ 4*M^3 + 8*M*C + 4*2^b0 + 2*Q' + 100
    -- AND n < 2*M^3 + 8*S_step + Q'! Wait: 2*M^3 + Q' ≤ n/2 -> n < n/2 + 8*S_step -> n < 16*S_step!
    have h2 : 2 * (2 * M * M * M + Q') ≤ n := by omega
    omega
  have h4S_le_n : 4 * S_step ≤ n := by omega
  have hW_lb : 4 * P * n ≤ W := by
    have h1 : 16 * W = 64 * P * (16 * S_step) := by
      show 16 * (64 * P * S_step) = 64 * P * (16 * S_step); ac_rfl
    have h2 : 64 * P * n ≤ 64 * P * (16 * S_step) := Nat.mul_le_mul_left (64 * P) hn_le_16S
    have h3 : 16 * (4 * P * n) = 64 * P * n := by
      rw [show (64 : Nat) = 16 * 4 from rfl]; ac_rfl
    exact Nat.le_of_mul_le_mul_left (by omega) (by decide : 0 < 16)
  have hW_ub : W ≤ C_coarse * n := Nat.mul_le_mul_left C_coarse (by omega)
  have hB_sq : B_bits * B_bits ≤ 4 * n := by
    have hsq := sq_le_four_pow2 B_bits
    change B_bits * B_bits ≤ 4 * S_step at hsq
    omega
  have hX_B : X_thresh * (B_bits + 1) ≤ n := by
    apply le_of_sq_le_sq
    have h1 : (B_bits + 1) * (B_bits + 1) ≤ 10 * n := by
      have ha : (B_bits + 1) * (B_bits + 1) = B_bits * B_bits + 2 * B_bits + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hb : B_bits < S_step := pow2_gt B_bits
      omega
    have h2 : (X_thresh * (B_bits + 1)) * (X_thresh * (B_bits + 1)) =
        (X_thresh * X_thresh) * ((B_bits + 1) * (B_bits + 1)) := by ac_rfl
    have h3 : (X_thresh * X_thresh) * ((B_bits + 1) * (B_bits + 1)) ≤ (10 * X_thresh * X_thresh) * n := by
      have ha : (10 * X_thresh * X_thresh) * n = (X_thresh * X_thresh) * (10 * n) := by ac_rfl
      rw [ha]; exact Nat.mul_le_mul_left _ h1
    have h4 : (10 * X_thresh * X_thresh) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_trans (h2 ▸ h3) h4
  let R_tot := 2 * M * (B_bits + C_coarse)
  have hR_ub : R_tot ≤ 2 * M * (C_coarse + 1) * (B_bits + 1) := by
    have h1 : B_bits + C_coarse ≤ (C_coarse + 1) * (B_bits + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
    have h2 := Nat.mul_le_mul_left (2 * M) h1
    rwa [← Nat.mul_assoc (2 * M) (C_coarse + 1) (B_bits + 1)] at h2
  have hM_sq_ge : 4 ≤ M * M := Nat.mul_le_mul (by omega : 2 ≤ M) (by omega : 2 ≤ M)
  have hM_cu_ge : 8 ≤ M * M * M := Nat.mul_le_mul hM_sq_ge (by omega : 2 ≤ M)
  have hM_4_ge : 16 ≤ M * M * M * M := Nat.mul_le_mul hM_cu_ge (by omega : 2 ≤ M)
  have hQ'R_le : P * (Q' + R_tot) ≤ n := by
    have h1 : Q' + R_tot ≤ A_big * (B_bits + 1) := by
      have ha : Q' ≤ 2 * Q' * (B_bits + 1) := by
        have : 1 ≤ B_bits + 1 := by omega
        calc Q' ≤ 2 * Q' := by omega
          _ = 2 * Q' * 1 := (Nat.mul_one _).symm
          _ ≤ 2 * Q' * (B_bits + 1) := Nat.mul_le_mul_left _ this
      have hb : 2 * M ≤ 200 * M * M * M * M := by
        have hM4 : M ≤ M * M * M * M := by
          have : 1 ≤ M * M * M := by omega
          calc M = M * 1 := (Nat.mul_one M).symm
            _ ≤ M * (M * M * M) := Nat.mul_le_mul_left M this
            _ = M * M * M * M := by ac_rfl
        have h200 : 200 * M * M * M * M = 200 * (M * M * M * M) := by ac_rfl
        omega
      have hc : R_tot ≤ 200 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) :=
        Nat.le_trans hR_ub (Nat.mul_le_mul_right (B_bits + 1) (Nat.mul_le_mul_right (C_coarse + 1) hb))
      have hd : A_big * (B_bits + 1) =
          2 * Q' * (B_bits + 1) + 200 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) :=
        Nat.add_mul _ _ _
      omega
    have h2 : P * (Q' + R_tot) ≤ X_thresh * (B_bits + 1) := by
      have ha : P * (A_big * (B_bits + 1)) = X_thresh * (B_bits + 1) := by
        show P * (A_big * (B_bits + 1)) = P * A_big * (B_bits + 1); ac_rfl
      rw [← ha]; exact Nat.mul_le_mul_left P h1
    exact Nat.le_trans h2 hX_B
  have hR_lt_n : Q' + R_tot ≤ n := by
    have : 1 * (Q' + R_tot) ≤ P * (Q' + R_tot) := Nat.mul_le_mul_right _ (by omega)
    omega
  let rem := (n - R_tot) % Q'
  have hrem_lt : rem < Q' := Nat.mod_lt (n - R_tot) hQ'_pos
  let n_work := n - rem
  have hnw_le : n_work ≤ n := Nat.sub_le n rem
  have hnw_ge_gad : 2 * M * M * M + 4 * S_step ≤ n_work := by omega
  let q_scale := (n - R_tot) / Q'
  have hn'_eq : n_work - R_tot = q_scale * Q' := by
    have hdm : Q' * q_scale + rem = n - R_tot := Nat.div_add_mod (n - R_tot) Q'
    have hcomm : Q' * q_scale = q_scale * Q' := Nat.mul_comm _ _
    omega
  have hq_pos : 1 ≤ q_scale := by
    have h2Q'R : 2 * (Q' + R_tot) ≤ n :=
      Nat.le_trans (Nat.mul_le_mul_right (Q' + R_tot) (by omega : 2 ≤ P)) hQ'R_le
    have hge : Q' ≤ n_work - R_tot := by omega
    rw [hn'_eq] at hge
    cases hq : q_scale with
    | zero => rw [hq, Nat.zero_mul] at hge; omega
    | succ _ => omega
  -- Construct gadget set J and bulk complement S_bulk
  let J := allGadgetElems M b0 B_bits C_coarse
  have hJ_len : J.length = R_tot := allGadgetElems_length M b0 B_bits C_coarse
  have ⟨hJ_nd, hJ_bnd⟩ := allGadgetElems_nodup_and_bounds M B_bits C_coarse n_work hM_ge2 hB0_le hMC_le hnw_ge_gad
  have hJ_sub : ∀ x ∈ J, x ∈ List.range' 1 n_work := fun x hx =>
    (mem_range'_iff 1 n_work x).mpr ⟨(hJ_bnd x hx).1, by have := (hJ_bnd x hx).2; omega⟩
  obtain ⟨S_bulk, hpermAll⟩ := nodup_exists_complement J (List.range' 1 n_work) hJ_nd hJ_sub
  have hSbulk_len : S_bulk.length = q_scale * Q' := by
    have hlen_all := hpermAll.length_eq
    rw [List.length_append, List.length_range', hJ_len] at hlen_all
    omega
  -- Target cell sizes cs = m'.map (q_scale * ·)
  let cs := m'.map (fun x => q_scale * x)
  have hcs_len : cs.length = M := by simp [cs, hm'_len]
  have hcs_sum : sumL cs = S_bulk.length := by
    rw [sumL_eq_sumNat, sumNat_map]
    dsimp only [id]
    rw [sumNat_mul_left]
    change q_scale * sumNat m' id = S_bulk.length
    rw [← sumL_eq_sumNat, hm'_sum, hSbulk_len, Nat.mul_comm]
  have hcs_check : ∀ U V : List Nat, (U ++ V).Perm cs →
      M * (sumL U * sumL U) ≤ U.length * (S_bulk.length * S_bulk.length) := by
    intro U V hUV
    have hs_cs_perm : (s'.map (fun x => q_scale * x)).Perm cs := List.Perm.map _ hs'_perm
    have hUVs : (U ++ V).Perm (s'.map (fun x => q_scale * x)) := hUV.trans hs_cs_perm.symm
    have hdesc_scaled : isDesc (s'.map (fun x => q_scale * x)) = true := by
      have hgen : ∀ l : List Nat, isDesc l = true → isDesc (l.map (fun x => q_scale * x)) = true := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a t ih =>
          cases t with
          | nil => intro _; rfl
          | cons b bs =>
            intro h
            simp only [isDesc, Bool.and_eq_true, Nat.ble_eq, List.map_cons] at h ⊢
            exact ⟨Nat.mul_le_mul_left q_scale h.1, ih h.2⟩
      exact hgen s' hs'_desc
    have hle_take := sumL_subperm_le_take (s'.map (fun x => q_scale * x)) hdesc_scaled U V hUVs
    have hUlen_le : U.length ≤ M := by
      have := hUV.length_eq; rw [List.length_append, hcs_len] at this; omega
    by_cases hU0 : U.length = 0
    · have hU_nil : U = [] := List.eq_nil_of_length_eq_zero hU0
      subst hU_nil; simp [sumL]
    · have htake_eq : (s'.map (fun x => q_scale * x)).take U.length = (s'.take U.length).map (fun x => q_scale * x) :=
        List.map_take.symm
      rw [htake_eq, sumL_eq_sumNat ((s'.take U.length).map _), sumNat_map] at hle_take
      dsimp only [id] at hle_take
      rw [sumNat_mul_left] at hle_take
      change sumL U ≤ q_scale * sumNat (s'.take U.length) id at hle_take
      rw [← sumL_eq_sumNat] at hle_take
      have hchk_all := (checkTop_iff_forall M Q' 0 0 s').mp hs'_chk
      have hchk_U := hchk_all U.length (by omega) (by rw [hs'_len]; exact hUlen_le)
      simp only [Nat.zero_add] at hchk_U
      have hsq_le : sumL U * sumL U ≤ (q_scale * sumL (s'.take U.length)) * (q_scale * sumL (s'.take U.length)) :=
        Nat.mul_le_mul hle_take hle_take
      have hfac1 : (q_scale * sumL (s'.take U.length)) * (q_scale * sumL (s'.take U.length)) =
          (q_scale * q_scale) * (sumL (s'.take U.length) * sumL (s'.take U.length)) := by
        rw [Nat.mul_assoc q_scale, Nat.mul_left_comm (sumL (s'.take U.length)) q_scale, ← Nat.mul_assoc q_scale q_scale]
      have hfac2 : S_bulk.length * S_bulk.length = (q_scale * q_scale) * (Q' * Q') := by
        rw [hSbulk_len, Nat.mul_assoc q_scale Q', Nat.mul_left_comm Q' q_scale Q', ← Nat.mul_assoc q_scale q_scale]
      rw [hfac1] at hsq_le
      rw [hfac2]
      calc M * (sumL U * sumL U)
        _ ≤ M * ((q_scale * q_scale) * (sumL (s'.take U.length) * sumL (s'.take U.length))) :=
          Nat.mul_le_mul_left M hsq_le
        _ = (q_scale * q_scale) * (M * (sumL (s'.take U.length) * sumL (s'.take U.length))) := by
          rw [Nat.mul_left_comm]
        _ ≤ (q_scale * q_scale) * (U.length * (Q' * Q')) := Nat.mul_le_mul_left _ hchk_U
        _ = U.length * ((q_scale * q_scale) * (Q' * Q')) := by rw [Nat.mul_left_comm]
  -- Robin-Hood balanced partition + greedy straight-line ordering of each cell
  obtain ⟨B_raw, hBraw_len, hBraw_cs, hBraw_perm, hBraw_bal⟩ :=
    robin_hood_balanced_partition M n_work hM_ge2 cs S_bulk J hcs_len hcs_sum hpermAll hcs_check
  have hSbulk_bnd : ∀ x ∈ S_bulk, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    have hm := (mem_range'_iff 1 n_work x).mp (hpermAll.subset (List.mem_append_left J hx))
    exact ⟨hm.1, by omega⟩
  have hBraw_bnd : ∀ b ∈ B_raw, ∀ x ∈ b, x ≤ n := by
    intro b hb x hx
    exact (hSbulk_bnd x (hBraw_perm.subset (List.mem_flatten.mpr ⟨b, hb, hx⟩))).2
  obtain ⟨B_ord, hBord_len_raw, hBord_cell_perm, hBord_flat_perm, hBord_lin⟩ :=
    greedy_linear_order_all n B_raw hBraw_bnd
  have hBord_len : B_ord.length = M := hBord_len_raw.trans hBraw_len
  have hBord_flat_S : B_ord.flatten.Perm S_bulk := hBord_flat_perm.trans hBraw_perm
  have hBord_permAll : (B_ord.flatten ++ J).Perm (List.range' 1 n_work) :=
    (List.Perm.append_right J hBord_flat_S).trans hpermAll
  have hBord_cs : ∀ j < M, (B_ord.getD j []).length = q_scale * m'.getD j 0 := by
    intro j hj
    have h1 := (hBord_cell_perm j (hBraw_len.symm ▸ hj)).length_eq
    have h2 := hBraw_cs j hj
    have h3 : cs.getD j 0 = q_scale * m'.getD j 0 := by
      simp only [cs, List.getD_eq_getElem?_getD, List.getElem?_map,
                 List.getElem?_eq_getElem (hm'_len.symm ▸ hj), Option.map_some, Option.getD_some]
    rw [h1, h2, h3]
  have hBord_bal : ∀ j < M,
      M * sumL (B_ord.getD j []) ≤ sumL S_bulk + M * M * ((4 * R_tot + 2) * n_work) ∧
      sumL S_bulk ≤ M * sumL (B_ord.getD j []) + M * M * ((4 * R_tot + 2) * n_work) := by
    intro j hj
    have hs := sumL_perm (hBord_cell_perm j (hBraw_len.symm ▸ hj))
    rw [hs, ← hJ_len]
    exact hBraw_bal j hj
  have hBord_elem_bnd : ∀ j < M, ∀ x ∈ B_ord.getD j [], 1 ≤ x ∧ x ≤ n := by
    intro j hj x hx
    have hjB : B_ord.getD j [] ∈ B_ord := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hBord_len.symm ▸ hj), Option.getD_some]
      exact List.getElem_mem _
    exact hSbulk_bnd x (hBord_flat_S.subset (List.mem_flatten.mpr ⟨B_ord.getD j [], hjB, hx⟩))
  -- Macro-step Δ and base bounds
  let Δ := sumL S_bulk / M
  let E_base := 6 * M * M * (R_tot + 1) * n
  let E_cut := W + 2 * E_base + 3 * n + 1
  have ⟨hcell_sum_approx, hbase_approx⟩ :=
    cellBaseSum_approx M b0 B_bits C_coarse n n_work hM_ge2 hn1 hnw_le hJ_bnd B_ord S_bulk hBord_bal
  change ∀ w < M, sumL (B_ord.getD w []) ≤ Δ + E_base ∧ Δ ≤ sumL (B_ord.getD w []) + E_base at hcell_sum_approx
  change ∀ u v, u < v → v < M →
      cellBaseSum M b0 B_bits C_coarse B_ord v ≤ cellBaseSum M b0 B_bits C_coarse B_ord u + (v - u) * Δ + E_base ∧
      cellBaseSum M b0 B_bits C_coarse B_ord u + (v - u) * Δ ≤ cellBaseSum M b0 B_bits C_coarse B_ord v + E_base at hbase_approx
  -- Bound the combined error term by P * Err ≤ n * n
  have hErr_ub : P * (2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut) ≤ n * n := by
    have hEb_le : E_base ≤ 18 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
      have hR1 : R_tot + 1 ≤ 3 * M * (C_coarse + 1) * (B_bits + 1) := by
        have h1 : 1 ≤ M * (C_coarse + 1) * (B_bits + 1) := by
          have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < M) (by omega : 0 < C_coarse + 1)) (by omega : 0 < B_bits + 1)
          exact this
        have h2 : 3 * M * (C_coarse + 1) * (B_bits + 1) =
            2 * M * (C_coarse + 1) * (B_bits + 1) + M * (C_coarse + 1) * (B_bits + 1) := by
          rw [show 3 * M = 2 * M + M by omega, Nat.add_mul, Nat.add_mul]
        omega
      have h2 := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (6 * M * M) hR1)
      have h3 : 6 * M * M * (3 * M * (C_coarse + 1) * (B_bits + 1)) * n =
          18 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
        rw [show (18 : Nat) = 6 * 3 from rfl]; ac_rfl
      rwa [h3] at h2
    have h4MEc : 4 * M * E_cut ≤ 180 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
      have hW_c : W ≤ (C_coarse + 1) * (B_bits + 1) * n := by
        have : C_coarse ≤ (C_coarse + 1) * (B_bits + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.le_trans hW_ub (Nat.mul_le_mul_right n this)
      have h3n1 : 3 * n + 1 ≤ 4 * (C_coarse + 1) * (B_bits + 1) * n := by
        have : 1 ≤ (C_coarse + 1) * (B_bits + 1) := Nat.mul_pos (by omega) (by omega)
        have : 4 * n ≤ 4 * ((C_coarse + 1) * (B_bits + 1)) * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 this)
        rw [Nat.mul_assoc 4 (C_coarse + 1) (B_bits + 1)]
        omega
      have hEc_le : E_cut ≤ 45 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
        have h1 : 1 ≤ M * M * M := by omega
        have h2 : (C_coarse + 1) * (B_bits + 1) * n ≤ M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
          have := Nat.mul_le_mul_right ((C_coarse + 1) * (B_bits + 1) * n) h1
          rw [Nat.one_mul, ← Nat.mul_assoc (M * M * M), ← Nat.mul_assoc (M * M * M)] at this
          exact this
        have h3 : 4 * (C_coarse + 1) * (B_bits + 1) * n ≤ 4 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
          have := Nat.mul_le_mul_left 4 h2
          have hl : 4 * ((C_coarse + 1) * (B_bits + 1) * n) = 4 * (C_coarse + 1) * (B_bits + 1) * n := by ac_rfl
          have hr : 4 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) = 4 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by ac_rfl
          rwa [hl, hr] at this
        have h4 : 2 * (18 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n) =
            36 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
          rw [show (36 : Nat) = 2 * 18 from rfl]; ac_rfl
        have h5 : 1 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) +
            36 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) +
            4 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) ≤
            45 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) := by
          rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have h6 : 45 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n =
            45 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) := by ac_rfl
        have h7 : 36 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n =
            36 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) := by ac_rfl
        have h8 : 4 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n =
            4 * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) := by ac_rfl
        omega
      have hmul := Nat.mul_le_mul_left (4 * M) hEc_le
      have hre : 4 * M * (45 * M * M * M * (C_coarse + 1) * (B_bits + 1) * n) =
          180 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
        rw [show (180 : Nat) = 4 * 45 from rfl]; ac_rfl
      rwa [hre] at hmul
    have h2Rn : 2 * R_tot * n ≤ 4 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
      have ha : 2 * R_tot ≤ 4 * M * (C_coarse + 1) * (B_bits + 1) := by
        have := Nat.mul_le_mul_left 2 hR_ub
        have hr : 2 * (2 * M * (C_coarse + 1) * (B_bits + 1)) = 4 * M * (C_coarse + 1) * (B_bits + 1) := by
          rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
        rwa [hr] at this
      have hb : 4 * M ≤ 4 * M * M * M * M := by
        have : 1 ≤ M * M * M := by omega
        calc 4 * M = (4 * M) * 1 := (Nat.mul_one _).symm
          _ ≤ (4 * M) * (M * M * M) := Nat.mul_le_mul_left _ this
          _ = 4 * M * M * M * M := by ac_rfl
      exact Nat.mul_le_mul_right n (Nat.le_trans ha
        (Nat.mul_le_mul_right (B_bits + 1) (Nat.mul_le_mul_right (C_coarse + 1) hb)))
    have h2M : 2 * M ≤ 2 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
      have h1 : 1 ≤ M * M * M * (C_coarse + 1) * (B_bits + 1) * n :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      calc 2 * M = (2 * M) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * M) * (M * M * M * (C_coarse + 1) * (B_bits + 1) * n) := Nat.mul_le_mul_left _ h1
        _ = 2 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by ac_rfl
    have h2Qn : 2 * Q' * n ≤ 2 * Q' * (B_bits + 1) * n :=
      Nat.mul_le_mul_right n (by
        calc 2 * Q' = 2 * Q' * 1 := (Nat.mul_one _).symm
          _ ≤ 2 * Q' * (B_bits + 1) := Nat.mul_le_mul_left _ (by omega))
    have hsum_le : 2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut ≤
        A_big * (B_bits + 1) * n := by
      have ha : A_big * (B_bits + 1) * n =
          2 * Q' * (B_bits + 1) * n + 200 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
        rw [Nat.add_mul, Nat.add_mul]
      have hb : 4 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n +
          2 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n +
          180 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n ≤
          200 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n := by
        let Z := M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n
        have h4z : 4 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n = 4 * Z := by simp only [Z, Nat.mul_assoc]
        have h2z : 2 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n = 2 * Z := by simp only [Z, Nat.mul_assoc]
        have h180z : 180 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n = 180 * Z := by simp only [Z, Nat.mul_assoc]
        have h200z : 200 * M * M * M * M * (C_coarse + 1) * (B_bits + 1) * n = 200 * Z := by simp only [Z, Nat.mul_assoc]
        rw [h4z, h2z, h180z, h200z]; omega
      omega
    have hfinal := Nat.mul_le_mul_left P hsum_le
    have hre : P * (A_big * (B_bits + 1) * n) = (X_thresh * (B_bits + 1)) * n := by
      show P * (A_big * (B_bits + 1) * n) = P * A_big * (B_bits + 1) * n; ac_rfl
    rw [hre] at hfinal
    exact Nat.le_trans hfinal (Nat.mul_le_mul_right n hX_B)
  -- Derive the 5 clean `(P - 1) / P` factors!
  have hF1 : (P - 1) * W ≤ P * (W - 1 - 3 * n) := by
    have h1 : P * (3 * n + 1) ≤ W := by
      have ha : P * (3 * n + 1) ≤ P * (4 * n) := Nat.mul_le_mul_left P (by omega)
      have hb : P * (4 * n) = 4 * P * n := by ac_rfl
      exact Nat.le_trans (hb ▸ ha) hW_lb
    have h3n1_W : 3 * n + 1 ≤ W := by
      have : 1 * (3 * n + 1) ≤ P * (3 * n + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : P * (W - 1 - 3 * n) + P * (3 * n + 1) = P * W := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : (P - 1) * W + W = P * W := by
      rw [← Nat.succ_mul (P - 1) W, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hSbulk_ub : 2 * sumL S_bulk ≤ n * n + n := by
    have h1 := sumL_perm hpermAll
    rw [sumL_append] at h1
    have h2 : 2 * sumL (List.range' 1 n_work) = n_work * (n_work + 1) := by
      rw [sumL_eq_sumNat]; exact sumNat_range'_one_id n_work
    have h3 : n_work * (n_work + 1) ≤ n * (n + 1) := Nat.mul_le_mul hnw_le (by omega)
    have h4 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hSbulk_lb : n * n ≤ 2 * sumL S_bulk + 2 * Q' * n + 2 * R_tot * n := by
    have h1 := sumL_perm hpermAll
    rw [sumL_append] at h1
    have h2 : 2 * sumL (List.range' 1 n_work) = n_work * (n_work + 1) := by
      rw [sumL_eq_sumNat]; exact sumNat_range'_one_id n_work
    have hJ_sum : sumL J ≤ R_tot * n := by
      rw [sumL_eq_sumNat]
      have hle := sumNat_le J id (fun _ => n) (fun x hx => by have := (hJ_bnd x hx).2; simp [id]; omega)
      rwa [sumNat_const, hJ_len] at hle
    have h2J : 2 * sumL J ≤ 2 * R_tot * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hJ_sum
    have hnw_sq : n * n ≤ n_work * (n_work + 1) + 2 * Q' * n := by
      have ha : n = n_work + rem := by omega
      have hb : n * n = n_work * n_work + 2 * rem * n_work + rem * rem := by
        have h2r : 2 * rem * n_work = rem * n_work + rem * n_work := by rw [Nat.mul_assoc]; omega
        conv => lhs; rw [ha]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm n_work rem]; omega
      have hc : 2 * rem * n_work + rem * rem ≤ 2 * Q' * n := by
        have hrem_le : rem ≤ Q' := Nat.le_of_lt hrem_lt
        have hrem_n : rem ≤ n := by omega
        have : rem * n_work + rem * n_work + rem * rem ≤ Q' * n + Q' * n := by
          have t1 : rem * n_work ≤ Q' * n := Nat.mul_le_mul hrem_le hnw_le
          have t2 : rem * n_work + rem * rem = rem * (n_work + rem) := (Nat.mul_add _ _ _).symm
          have t3 : rem * (n_work + rem) ≤ Q' * n := by rw [← ha]; exact Nat.mul_le_mul_right n hrem_le
          omega
        have hd : 2 * rem * n_work = rem * n_work + rem * n_work := by rw [Nat.mul_assoc]; omega
        have he : 2 * Q' * n = Q' * n + Q' * n := by rw [Nat.mul_assoc]; omega
        omega
      have hd : n_work * (n_work + 1) = n_work * n_work + n_work := by rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  have h2MΔ_ub : 2 * M * Δ ≤ n * n + n := by
    have hdm : M * Δ ≤ sumL S_bulk := Nat.mul_div_le (sumL S_bulk) M
    have : 2 * (M * Δ) ≤ 2 * sumL S_bulk := Nat.mul_le_mul_left 2 hdm
    rw [← Nat.mul_assoc] at this; omega
  have h2MΔ_lb : n * n ≤ 2 * M * Δ + 2 * Q' * n + 2 * R_tot * n + 2 * M := by
    have hdm : M * Δ + sumL S_bulk % M = sumL S_bulk := Nat.div_add_mod (sumL S_bulk) M
    have hmod : sumL S_bulk % M < M := Nat.mod_lt (sumL S_bulk) (by omega)
    have : 2 * M * Δ = 2 * (M * Δ) := Nat.mul_assoc 2 M Δ
    omega
  have h4MEc_le : 4 * M * E_cut < n * n := by
    have h1 : P * (4 * M * E_cut) ≤ n * n := by
      have : 4 * M * E_cut ≤ 2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left P this) hErr_ub
    have h2 : 2 * (4 * M * E_cut) ≤ P * (4 * M * E_cut) := Nat.mul_le_mul_right _ (by omega)
    have hEc_pos : 1 ≤ E_cut := by omega
    have hpos : 1 ≤ 4 * M * E_cut := Nat.mul_pos (by omega) hEc_pos
    omega
  have h2Ecut_lt_Δ : 2 * E_cut < Δ := by
    have h1 : 2 * M * (2 * E_cut) = 4 * M * E_cut := by
      rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    have h2 : 2 * M * (2 * E_cut) < 2 * M * Δ := by
      have hP1 : 2 * (2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut) ≤ n * n := by
        have := Nat.mul_le_mul_right (2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut) (by omega : 2 ≤ P)
        exact Nat.le_trans this hErr_ub
      omega
    exact Nat.lt_of_mul_lt_mul_left h2
  let Δ' := Δ - 2 * E_cut
  have hΔ'_pos : 0 < Δ' := by omega
  have hF2 : ∀ w < M, (P - 1) * (2 * M * sumL (B_ord.getD w [])) ≤ P * (n * n) := by
    intro w hw
    have hSw := (hcell_sum_approx w hw).1
    change sumL (B_ord.getD w []) ≤ Δ + E_base at hSw
    have h1 : 2 * M * sumL (B_ord.getD w []) ≤ n * n + n + 2 * M * E_base := by
      have := Nat.mul_le_mul_left (2 * M) hSw
      rw [Nat.mul_add] at this; omega
    have h2 : P * (n + 2 * M * E_base) ≤ n * n := by
      have ha : n + 2 * M * E_base ≤ 4 * M * E_cut := by
        have hb : 4 * M * E_cut = 4 * M * W + 8 * M * E_base + 12 * M * n + 4 * M := by
          simp only [E_cut, Nat.mul_add, Nat.mul_one]
          have t1 : 4 * M * (2 * E_base) = 8 * M * E_base := by
            rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
          have t2 : 4 * M * (3 * n) = 12 * M * n := by
            rw [show (12 : Nat) = 4 * 3 from rfl]; ac_rfl
          rw [t1, t2]
        have hc : n ≤ 12 * M * n := by
          calc n = 1 * n := (Nat.one_mul n).symm
            _ ≤ (12 * M) * n := Nat.mul_le_mul_right n (by omega)
        have hd : 2 * M * E_base ≤ 8 * M * E_base := Nat.mul_le_mul_right E_base (by omega)
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left P (by omega : n + 2 * M * E_base ≤ 2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut)) hErr_ub
    have h3 : P * (2 * M * sumL (B_ord.getD w [])) ≤ (P + 1) * (n * n) := by
      have ha := Nat.mul_le_mul_left P h1
      rw [Nat.mul_add, Nat.mul_add] at ha
      rw [Nat.add_mul, Nat.one_mul]
      have hb : P * n + P * (2 * M * E_base) = P * (n + 2 * M * E_base) := (Nat.mul_add _ _ _).symm
      omega
    have h4 : P * ((P - 1) * (2 * M * sumL (B_ord.getD w []))) ≤ P * (P * (n * n)) := by
      rw [Nat.mul_left_comm P (P - 1)]
      have ha := Nat.mul_le_mul_left (P - 1) h3
      have hb : (P - 1) * ((P + 1) * (n * n)) ≤ P * (P * (n * n)) := by
        rw [← Nat.mul_assoc (P - 1) (P + 1), ← Nat.mul_assoc P P]
        apply Nat.mul_le_mul_right (n * n)
        have : (P - 1) * (P + 1) + 1 = P * P := by
          have hP1 : P = (P - 1) + 1 := by omega
          have hP2 : P + 1 = (P - 1) + 2 := by omega
          rw [hP2]
          conv => rhs; rw [hP1]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have : (P - 1) * 2 = (P - 1) + (P - 1) := by omega
          omega
        omega
      exact Nat.le_trans ha hb
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have hF3 : (P - 1) * n ≤ P * (q_scale * Q') := by
    have h1 : n ≤ q_scale * Q' + Q' + R_tot := by omega
    have h2 := Nat.mul_le_mul_left P h1
    rw [Nat.mul_add, Nat.mul_add] at h2
    have h3 : (P - 1) * n + n = P * n := by
      have : P = (P - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add] at hQ'R_le
    omega
  have hF4 : (P - 1) * (n * n) ≤ P * (2 * M * Δ') := by
    have h1 : 2 * M * Δ' + 4 * M * E_cut = 2 * M * Δ := by
      have ha : 4 * M * E_cut = 2 * M * (2 * E_cut) := by
        rw [Nat.mul_comm 2 E_cut, ← Nat.mul_assoc (2 * M) E_cut 2, Nat.mul_comm _ 2,
            ← Nat.mul_assoc 2 (2 * M) E_cut, ← Nat.mul_assoc 2 2 M]
      rw [ha, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt h2Ecut_lt_Δ)]
    have h2 : n * n ≤ 2 * M * Δ' + (2 * Q' * n + 2 * R_tot * n + 2 * M + 4 * M * E_cut) := by omega
    have h3 := Nat.mul_le_mul_left P h2
    rw [Nat.mul_add] at h3
    have h4 : (P - 1) * (n * n) + n * n = P * (n * n) := by
      have : P = (P - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  -- Pointwise cube-average bound at `d = ℓ * Δ + E_cut + θ'`
  let tailRem := List.range' (n_work + 1) (n - n_work)
  let fam : List Nat → (Nat → Nat) := buildPerm M b0 B_bits C_coarse B_ord tailRem
  have hfam_perm : ∀ δ, InCube W M δ → IsPerm n (fam δ) := fun δ _ =>
    buildPerm_isPerm M b0 B_bits C_coarse n n_work hnw_le B_ord hBord_len hBord_permAll δ
  -- Helper: single-lag average bound
  have hlag_bound : ∀ (ℓ θ' : Nat), 1 ≤ ℓ → ℓ < M → θ' ≤ Δ' →
      let d := ℓ * Δ + E_cut + θ'
      ((P - 1) ^ 5 * (2 * M * autocAt m' ℓ) * (2 * M * (Δ' - θ')) * W ^ M ≤
        P ^ 5 * (Q' * Q') * (n * n) *
          (W ^ (M - 2) * sumNat (List.range (M - ℓ)) (fun u =>
            sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
              crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
                (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
                (B_ord.getD u []) (B_ord.getD (u + ℓ) []) a b d))))) ∧
      ((P - 1) ^ 5 * (2 * M * autocAt m' (ℓ + 1)) * (2 * M * θ') * W ^ M ≤
        P ^ 5 * (Q' * Q') * (n * n) *
          (W ^ (M - 2) * sumNat (List.range (M - 1 - ℓ)) (fun u =>
            sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
              crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
                (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
                (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) a b d))))) := by
    intro ℓ θ' hℓ1 hℓM hθ' d
    have hW_pow : W ^ (M - 2) * W * W = W ^ M := by
      have hM2 : M = (M - 2) + 1 + 1 := by omega
      conv => rhs; rw [hM2, Nat.pow_succ, Nat.pow_succ]
    -- Common algebraic lifting for any single pair (u, v) with crossCount double-sum lower bound
    have hpair_lift : ∀ (u v wt : Nat), u < M → v < M →
        (B_ord.getD u []).length * wt * ((B_ord.getD v []).length * (W - 1 - 3 * n)) * W ≤
          sumL (B_ord.getD u []) * sumL (B_ord.getD v []) *
          sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord v)
              (B_ord.getD u []) (B_ord.getD v []) a b d)) →
        (P - 1) ^ 5 * (2 * M * (m'.getD u 0 * m'.getD v 0)) * (2 * M * wt) * W ^ M ≤
          P ^ 5 * (Q' * Q') * (n * n) *
          (W ^ (M - 2) * sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord v)
              (B_ord.getD u []) (B_ord.getD v []) a b d))) := by
      intro u v wt huM hvM hcc
      let Su := sumL (B_ord.getD u [])
      let Sv := sumL (B_ord.getD v [])
      let CC := sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
        crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
          (cellBaseSum M b0 B_bits C_coarse B_ord v)
          (B_ord.getD u []) (B_ord.getD v []) a b d))
      rw [hBord_cs u huM, hBord_cs v hvM] at hcc
      have hF3_sq : (P - 1) ^ 2 * (n * n) ≤ P ^ 2 * ((q_scale * q_scale) * (Q' * Q')) := by
        have hm := Nat.mul_le_mul hF3 hF3
        have ha : (P - 1) * n * ((P - 1) * n) = (P - 1) ^ 2 * (n * n) := by
          rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
        have hb : P * (q_scale * Q') * (P * (q_scale * Q')) = P ^ 2 * ((q_scale * q_scale) * (Q' * Q')) := by
          rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
        rwa [ha, hb] at hm
      have hF2_uv : (P - 1) ^ 2 * (2 * M * Su * (2 * M * Sv)) ≤ P ^ 2 * (n * n * (n * n)) := by
        have hm := Nat.mul_le_mul (hF2 u huM) (hF2 v hvM)
        have ha : (P - 1) * (2 * M * Su) * ((P - 1) * (2 * M * Sv)) =
            (P - 1) ^ 2 * (2 * M * Su * (2 * M * Sv)) := by
          rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
        have hb : P * (n * n) * (P * (n * n)) = P ^ 2 * (n * n * (n * n)) := by
          rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
        rwa [ha, hb] at hm
      -- Step A: `(P - 1)^2 * (n^2) * ((P - 1) * W) * (m'_u * m'_v * wt) ≤ P^2 * Q'^2 * (P * (W - 1 - 3*n)) * (q_scale * m'_u) * (q_scale * m'_v) * wt`
      have hA : (P - 1) ^ 3 * (n * n) * (m'.getD u 0 * m'.getD v 0) * wt * W ≤
          P ^ 3 * (Q' * Q') * ((q_scale * m'.getD u 0) * wt * ((q_scale * m'.getD v 0) * (W - 1 - 3 * n))) := by
        have hm := Nat.mul_le_mul hF3_sq hF1
        have hm2 := Nat.mul_le_mul_right (m'.getD u 0 * m'.getD v 0 * wt) hm
        have hLHS : (P - 1) ^ 2 * (n * n) * ((P - 1) * W) * (m'.getD u 0 * m'.getD v 0 * wt) =
            (P - 1) ^ 3 * (n * n) * (m'.getD u 0 * m'.getD v 0) * wt * W := by
          rw [Nat.pow_succ (P - 1) 2]; ac_rfl
        have hRHS : P ^ 2 * (q_scale * q_scale * (Q' * Q')) * (P * (W - 1 - 3 * n)) *
            (m'.getD u 0 * m'.getD v 0 * wt) =
            P ^ 3 * (Q' * Q') * ((q_scale * m'.getD u 0) * wt * ((q_scale * m'.getD v 0) * (W - 1 - 3 * n))) := by
          rw [Nat.pow_succ P 2]; ac_rfl
        rwa [hLHS, hRHS] at hm2
      -- Step B: Multiply `hA` by `W`, apply `hcc`, multiply by `(P - 1)^2 * (2 * M) * (2 * M)`, apply `hF2_uv`, cancel `n * n`!
      have hB : (P - 1) ^ 5 * (n * n) * (2 * M * (m'.getD u 0 * m'.getD v 0)) * (2 * M * wt) * (W * W) ≤
          P ^ 5 * (n * n) * (Q' * Q') * (n * n) * CC := by
        have h1 : (P - 1) ^ 3 * (n * n) * (m'.getD u 0 * m'.getD v 0) * wt * (W * W) ≤
            P ^ 3 * (Q' * Q') * (Su * Sv * CC) := by
          have ha := Nat.mul_le_mul_right W hA
          have hb := Nat.mul_le_mul_left (P ^ 3 * (Q' * Q')) hcc
          rw [Nat.mul_assoc _ W W, Nat.mul_assoc (P ^ 3 * (Q' * Q')) _ W] at ha
          exact Nat.le_trans ha hb
        have h2 := Nat.mul_le_mul_left ((P - 1) ^ 2 * (2 * M * (2 * M))) h1
        have hLHS_B : (P - 1) ^ 2 * (2 * M * (2 * M)) *
            ((P - 1) ^ 3 * (n * n) * (m'.getD u 0 * m'.getD v 0) * wt * (W * W)) =
            (P - 1) ^ 5 * (n * n) * (2 * M * (m'.getD u 0 * m'.getD v 0)) * (2 * M * wt) * (W * W) := by
          have hp5 : (P - 1) ^ 5 = (P - 1) ^ 2 * (P - 1) ^ 3 := by
            rw [← Nat.pow_add]
          rw [hp5]; ac_rfl
        have hmid_B : (P - 1) ^ 2 * (2 * M * (2 * M)) * (P ^ 3 * (Q' * Q') * (Su * Sv * CC)) =
            P ^ 3 * (Q' * Q') * CC * ((P - 1) ^ 2 * (2 * M * Su * (2 * M * Sv))) := by ac_rfl
        have hRHS_B : P ^ 3 * (Q' * Q') * CC * (P ^ 2 * (n * n * (n * n))) =
            P ^ 5 * (n * n) * (Q' * Q') * (n * n) * CC := by
          have hp5 : P ^ 5 = P ^ 3 * P ^ 2 := by rw [← Nat.pow_add]
          rw [hp5]; ac_rfl
        have h3 := Nat.mul_le_mul_left (P ^ 3 * (Q' * Q') * CC) hF2_uv
        rw [hLHS_B, hmid_B] at h2
        rw [hRHS_B] at h3
        exact Nat.le_trans h2 h3
      have hC := Nat.mul_le_mul_right (W ^ (M - 2)) hB
      have hLHS_C : (P - 1) ^ 5 * (n * n) * (2 * M * (m'.getD u 0 * m'.getD v 0)) * (2 * M * wt) * (W * W) * W ^ (M - 2) =
          (n * n) * ((P - 1) ^ 5 * (2 * M * (m'.getD u 0 * m'.getD v 0)) * (2 * M * wt) * W ^ M) := by
        have hW : (W * W) * W ^ (M - 2) = W ^ M := by
          rw [Nat.mul_comm (W * W), ← Nat.mul_assoc, hW_pow]
        rw [Nat.mul_assoc _ (W * W) (W ^ (M - 2)), hW]; ac_rfl
      have hRHS_C : P ^ 5 * (n * n) * (Q' * Q') * (n * n) * CC * W ^ (M - 2) =
          (n * n) * (P ^ 5 * (Q' * Q') * (n * n) * (W ^ (M - 2) * CC)) := by ac_rfl
      rw [hLHS_C, hRHS_C] at hC
      exact Nat.le_of_mul_le_mul_left hC (Nat.mul_pos (by omega) (by omega))
    constructor
    · -- Lag ℓ
      have hautoc : autocAt m' ℓ = sumNat (List.range (M - ℓ)) (fun u => m'.getD u 0 * m'.getD (u + ℓ) 0) := by
        unfold autocAt
        rw [dot_eq_sumNat, List.length_drop, hm'_len]
        have hmin : Nat.min M (M - ℓ) = M - ℓ := by unfold Nat.min; omega
        rw [hmin]
        apply sumNat_congr; intro u _
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm ℓ u]
      rw [hautoc, ← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_mul_right, ← sumNat_mul_right,
          ← sumNat_mul_left, ← sumNat_mul_left]
      apply sumNat_le
      intro u hu
      have hu_lt : u < M - ℓ := List.mem_range.mp hu
      have huM : u < M := by omega
      have hvM : u + ℓ < M := by omega
      have h3n1_W : 3 * n + 1 ≤ W := by
        have h4 : 4 * n ≤ 4 * P * n := by
          calc 4 * n = 4 * 1 * n := by ac_rfl
            _ ≤ 4 * P * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 (by omega))
        omega
      by_cases hmu0 : m'.getD u 0 = 0
      · rw [hmu0]; simp
      · by_cases hmv0 : m'.getD (u + ℓ) 0 = 0
        · rw [hmv0]; simp
        · have hSu_pos : 0 < sumL (B_ord.getD u []) := by
            have hlen_u := hBord_cs u huM
            have hne : B_ord.getD u [] ≠ [] := by
              intro h0; rw [h0, List.length_nil] at hlen_u
              have : 0 < q_scale * m'.getD u 0 := Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hmu0)
              omega
            cases hbu : B_ord.getD u [] with
            | nil => exact absurd hbu hne
            | cons x xs =>
              have hx1 := (hBord_elem_bnd u huM x (by rw [hbu]; exact List.Mem.head _)).1
              simp [sumL]; omega
          have hSv_pos : 0 < sumL (B_ord.getD (u + ℓ) []) := by
            have hlen_v := hBord_cs (u + ℓ) hvM
            have hne : B_ord.getD (u + ℓ) [] ≠ [] := by
              intro h0; rw [h0, List.length_nil] at hlen_v
              have : 0 < q_scale * m'.getD (u + ℓ) 0 := Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hmv0)
              omega
            cases hbv : B_ord.getD (u + ℓ) [] with
            | nil => exact absurd hbv hne
            | cons x xs =>
              have hx1 := (hBord_elem_bnd (u + ℓ) hvM x (by rw [hbv]; exact List.Mem.head _)).1
              simp [sumL]; omega
          have hbase_uv := hbase_approx u (u + ℓ) (by omega) hvM
          have hsub_uv : u + ℓ - u = ℓ := by omega
          rw [hsub_uv] at hbase_uv
          have hSu_ge := (hcell_sum_approx u huM).2
          have hSv_ge := (hcell_sum_approx (u + ℓ) hvM).2
          have hcc := crossCount_double_sum_lower n W (by omega) h3n1_W
            (cellBaseSum M b0 B_bits C_coarse B_ord u) (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
            (B_ord.getD u []) (B_ord.getD (u + ℓ) []) hSu_pos hSv_pos
            (fun x hx => (hBord_elem_bnd u huM x hx).2)
            (fun x hx => (hBord_elem_bnd (u + ℓ) hvM x hx).2)
            (hBord_lin u (hBraw_len.symm ▸ huM))
            (hBord_lin (u + ℓ) (hBraw_len.symm ▸ hvM))
            d 0 (Δ' - θ' + 3 * n) (by omega) (by omega) (by omega) (by omega)
          have hwt : Δ' - θ' + 3 * n - 0 - 3 * n = Δ' - θ' := by omega
          rw [hwt] at hcc
          exact hpair_lift u (u + ℓ) (Δ' - θ') huM hvM hcc
    · -- Lag ℓ + 1
      have hautoc : autocAt m' (ℓ + 1) = sumNat (List.range (M - 1 - ℓ)) (fun u => m'.getD u 0 * m'.getD (u + ℓ + 1) 0) := by
        unfold autocAt
        rw [dot_eq_sumNat, List.length_drop, hm'_len]
        have hmin : Nat.min M (M - (ℓ + 1)) = M - 1 - ℓ := by unfold Nat.min; omega
        rw [hmin]
        apply sumNat_congr; intro u _
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        have : ℓ + 1 + u = u + ℓ + 1 := by omega
        rw [this]
      rw [hautoc, ← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_mul_right, ← sumNat_mul_right,
          ← sumNat_mul_left, ← sumNat_mul_left]
      apply sumNat_le
      intro u hu
      have hu_lt : u < M - 1 - ℓ := List.mem_range.mp hu
      have huM : u < M := by omega
      have hvM : u + ℓ + 1 < M := by omega
      have h3n1_W : 3 * n + 1 ≤ W := by
        have h4 : 4 * n ≤ 4 * P * n := by
          calc 4 * n = 4 * 1 * n := by ac_rfl
            _ ≤ 4 * P * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 (by omega))
        omega
      by_cases hmu0 : m'.getD u 0 = 0
      · rw [hmu0]; simp
      · by_cases hmv0 : m'.getD (u + ℓ + 1) 0 = 0
        · rw [hmv0]; simp
        · have hSu_pos : 0 < sumL (B_ord.getD u []) := by
            have hlen_u := hBord_cs u huM
            have hne : B_ord.getD u [] ≠ [] := by
              intro h0; rw [h0, List.length_nil] at hlen_u
              have : 0 < q_scale * m'.getD u 0 := Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hmu0)
              omega
            cases hbu : B_ord.getD u [] with
            | nil => exact absurd hbu hne
            | cons x xs =>
              have hx1 := (hBord_elem_bnd u huM x (by rw [hbu]; exact List.Mem.head _)).1
              simp [sumL]; omega
          have hSv_pos : 0 < sumL (B_ord.getD (u + ℓ + 1) []) := by
            have hlen_v := hBord_cs (u + ℓ + 1) hvM
            have hne : B_ord.getD (u + ℓ + 1) [] ≠ [] := by
              intro h0; rw [h0, List.length_nil] at hlen_v
              have : 0 < q_scale * m'.getD (u + ℓ + 1) 0 := Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hmv0)
              omega
            cases hbv : B_ord.getD (u + ℓ + 1) [] with
            | nil => exact absurd hbv hne
            | cons x xs =>
              have hx1 := (hBord_elem_bnd (u + ℓ + 1) hvM x (by rw [hbv]; exact List.Mem.head _)).1
              simp [sumL]; omega
          have hbase_uv := hbase_approx u (u + ℓ + 1) (by omega) hvM
          have hsub_uv : u + ℓ + 1 - u = ℓ + 1 := by omega
          rw [hsub_uv, Nat.add_mul, Nat.one_mul] at hbase_uv
          have hSu_ge := (hcell_sum_approx u huM).2
          have hSv_ge := (hcell_sum_approx (u + ℓ + 1) hvM).2
          have hcc := crossCount_double_sum_lower n W (by omega) h3n1_W
            (cellBaseSum M b0 B_bits C_coarse B_ord u) (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
            (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) hSu_pos hSv_pos
            (fun x hx => (hBord_elem_bnd u huM x hx).2)
            (fun x hx => (hBord_elem_bnd (u + ℓ + 1) hvM x hx).2)
            (hBord_lin u (hBraw_len.symm ▸ huM))
            (hBord_lin (u + ℓ + 1) (hBraw_len.symm ▸ hvM))
            d (Δ - E_base - 1 - 3 * n - θ') (Δ - E_base)
            (by omega) (by omega) (by omega) (by omega)
          have hwt : θ' ≤ (Δ - E_base) - (Δ - E_base - 1 - 3 * n - θ') - 3 * n := by omega
          have hcc' := Nat.le_trans
            (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwt))) hcc
          exact hpair_lift u (u + ℓ + 1) θ' huM hvM hcc'
  -- Wait: fill those 3 clean algebra lines in hpair_lift before continuing!
  -- Now combine both lags at d = ℓ * Δ + E_cut + θ' with min_concave_nat!
  have hpoint_min : ∀ ℓ θ', 1 ≤ ℓ → ℓ < M → θ' ≤ Δ' →
      (P - 1) ^ 6 * ((Δ' - θ') * uVal m' M Q' ℓ + θ' * uVal m' M Q' (ℓ + 1)) * W ^ M ≤
        P ^ 6 * (Q' * Q') * Δ' *
        Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (ℓ * Δ + E_cut + θ'))) := by
    intro ℓ θ' hℓ1 hℓM hθ'
    let d := ℓ * Δ + E_cut + θ'
    have ⟨hl1, hl2⟩ := hlag_bound ℓ θ' hℓ1 hℓM hθ'
    -- SumCubeNat of runMult ≥ sum over the two lags
    have hcube_ge : W ^ (M - 2) * sumNat (List.range (M - ℓ)) (fun u =>
          sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
              (B_ord.getD u []) (B_ord.getD (u + ℓ) []) a b d))) +
        W ^ (M - 2) * sumNat (List.range (M - 1 - ℓ)) (fun u =>
          sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
              (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) a b d))) ≤
        sumCubeNat W M (fun δ => runMult n (fam δ) d) := by
      have hpw : ∀ δ, InCube W M δ →
          sumNat (List.range (M - ℓ)) (fun u =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
              (B_ord.getD u []) (B_ord.getD (u + ℓ) []) (δ.getD u 0) (δ.getD (u + ℓ) 0) d) +
          sumNat (List.range (M - 1 - ℓ)) (fun u =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
              (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) (δ.getD u 0) (δ.getD (u + ℓ + 1) 0) d) ≤
          runMult n (fam δ) d := by
        intro δ hδ
        refine Nat.le_trans ?_ (runMult_ge_sum_crossCount M b0 B_bits C_coarse n n_work hnw_le
          B_ord hBord_len hBord_permAll δ hδ d)
        exact sum_two_lags_le M ℓ hℓ1 hℓM (fun u v =>
          crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
            (cellBaseSum M b0 B_bits C_coarse B_ord v)
            (B_ord.getD u []) (B_ord.getD v []) (δ.getD u 0) (δ.getD v 0) d)
      have hsc := sumCubeNat_le W M _ _ hpw
      rw [sumCubeNat_add, sumCubeNat_sumNat, sumCubeNat_sumNat] at hsc
      have heq1 : sumNat (List.range (M - ℓ)) (fun u =>
          sumCubeNat W M (fun δ =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
              (B_ord.getD u []) (B_ord.getD (u + ℓ) []) (δ.getD u 0) (δ.getD (u + ℓ) 0) d)) =
          W ^ (M - 2) * sumNat (List.range (M - ℓ)) (fun u =>
            sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
              crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
                (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
                (B_ord.getD u []) (B_ord.getD (u + ℓ) []) a b d))) := by
        rw [← sumNat_mul_left]
        apply sumNat_congr; intro u hu
        have hu' := List.mem_range.mp hu
        exact sumCubeNat_pair W M u (u + ℓ) (by omega) (by omega) (fun a b =>
          crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
            (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ))
            (B_ord.getD u []) (B_ord.getD (u + ℓ) []) a b d)
      have heq2 : sumNat (List.range (M - 1 - ℓ)) (fun u =>
          sumCubeNat W M (fun δ =>
            crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
              (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
              (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) (δ.getD u 0) (δ.getD (u + ℓ + 1) 0) d)) =
          W ^ (M - 2) * sumNat (List.range (M - 1 - ℓ)) (fun u =>
            sumNat (List.range W) (fun a => sumNat (List.range W) (fun b =>
              crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
                (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
                (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) a b d))) := by
        rw [← sumNat_mul_left]
        apply sumNat_congr; intro u hu
        have hu' := List.mem_range.mp hu
        exact sumCubeNat_pair W M u (u + ℓ + 1) (by omega) (by omega) (fun a b =>
          crossCount (cellBaseSum M b0 B_bits C_coarse B_ord u)
            (cellBaseSum M b0 B_bits C_coarse B_ord (u + ℓ + 1))
            (B_ord.getD u []) (B_ord.getD (u + ℓ + 1) []) a b d)
      rw [heq1, heq2] at hsc; exact hsc
    -- Apply min_concave_nat:
    have hconc := min_concave_nat (Q' * Q') (Δ' - θ') θ' (2 * M * autocAt m' ℓ) (2 * M * autocAt m' (ℓ + 1))
    have hu_le1 : uVal m' M Q' ℓ ≤ Nat.min (2 * M * autocAt m' ℓ) (Q' * Q') := by
      unfold uVal; simp [hℓM]
    have hu_le2 : uVal m' M Q' (ℓ + 1) ≤ Nat.min (2 * M * autocAt m' (ℓ + 1)) (Q' * Q') := by
      unfold uVal
      by_cases h1 : ℓ + 1 < M
      · simp [h1]
      · simp [h1]
    have hsum_u : (Δ' - θ') * uVal m' M Q' ℓ + θ' * uVal m' M Q' (ℓ + 1) ≤
        Nat.min ((Δ' - θ') * (2 * M * autocAt m' ℓ) + θ' * (2 * M * autocAt m' (ℓ + 1))) (Δ' * (Q' * Q')) := by
      have hadd := Nat.add_le_add (Nat.mul_le_mul_left (Δ' - θ') hu_le1) (Nat.mul_le_mul_left θ' hu_le2)
      have hΔ : (Δ' - θ') + θ' = Δ' := Nat.sub_add_cancel hθ'
      rw [hΔ] at hconc
      exact Nat.le_trans hadd hconc
    -- Scale both branches of the min by `(P - 1)^6 * W^M`:
    have nat_mul_min_right : ∀ a b c : Nat, Nat.min a b * c = Nat.min (a * c) (b * c) := by
      intro a b c; rw [Nat.mul_comm, nat_mul_min_left, Nat.mul_comm c a, Nat.mul_comm c b]
    have hmin_scale := Nat.mul_le_mul_right (W ^ M) (Nat.mul_le_mul_left ((P - 1) ^ 6) hsum_u)
    rw [nat_mul_min_left, nat_mul_min_right] at hmin_scale
    refine Nat.le_trans hmin_scale ?_
    rw [nat_mul_min_left]
    apply Nat.le_min.mpr
    constructor
    · -- Cap branch: `(P - 1)^6 * (Δ' * Q'^2) * W^M ≤ P^6 * Q'^2 * Δ' * W^M`
      refine Nat.le_trans (Nat.min_le_right _ _) ?_
      have hp6 : (P - 1) ^ 6 ≤ P ^ 6 := by
        have hgen : ∀ k, (P - 1) ^ k ≤ P ^ k := by
          intro k; induction k with
          | zero => exact Nat.le_refl 1
          | succ r ihr => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihr (by omega)
        exact hgen 6
      have hre : (P - 1) ^ 6 * (Δ' * (Q' * Q')) * W ^ M = (P - 1) ^ 6 * ((Q' * Q') * Δ' * W ^ M) := by ac_rfl
      have hre2 : P ^ 6 * (Q' * Q') * Δ' * W ^ M = P ^ 6 * ((Q' * Q') * Δ' * W ^ M) := by ac_rfl
      rw [hre, hre2]; exact Nat.mul_le_mul_right _ hp6
    · -- Density branch: use hF4 and hl1 + hl2 + hcube_ge!
      refine Nat.le_trans (Nat.min_le_left _ _) ?_
      have hadd_lags := Nat.add_le_add hl1 hl2
      rw [← Nat.mul_add (P ^ 5 * (Q' * Q') * (n * n))] at hadd_lags
      have hcomb := Nat.le_trans hadd_lags (Nat.mul_le_mul_left _ hcube_ge)
      -- Multiply by `2 * M * Δ'`, use `hF4 : (P - 1) * n^2 ≤ P * (2 * M * Δ')`, cancel `2 * M * n^2`!
      have hstep1 : (n * n) * ((P - 1) ^ 6 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
          θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) ≤
          (n * n) * (P ^ 6 * (Q' * Q') * Δ' * sumCubeNat W M (fun δ => runMult n (fam δ) d)) := by
        have hLHS_eq : (n * n) * ((P - 1) ^ 6 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
            θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) =
            ((P - 1) * (n * n)) * ((P - 1) ^ 5 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
              θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) := by
          rw [Nat.pow_succ (P - 1) 5]; ac_rfl
        have hmid_eq : (2 * M) * ((P - 1) ^ 5 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
            θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) =
            (P - 1) ^ 5 * (2 * M * autocAt m' ℓ) * (2 * M * (Δ' - θ')) * W ^ M +
            (P - 1) ^ 5 * (2 * M * autocAt m' (ℓ + 1)) * (2 * M * θ') * W ^ M := by
          rw [Nat.mul_add ((P - 1) ^ 5), Nat.add_mul _ _ (W ^ M), Nat.mul_add (2 * M)]
          congr 1 <;> ac_rfl
        calc (n * n) * ((P - 1) ^ 6 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
              θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M)
          _ = ((P - 1) * (n * n)) * ((P - 1) ^ 5 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
                θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) := hLHS_eq
          _ ≤ (P * (2 * M * Δ')) * ((P - 1) ^ 5 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
                θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M) := Nat.mul_le_mul_right _ hF4
          _ = (P * Δ') * ((2 * M) * ((P - 1) ^ 5 * ((Δ' - θ') * (2 * M * autocAt m' ℓ) +
                θ' * (2 * M * autocAt m' (ℓ + 1))) * W ^ M)) := by ac_rfl
          _ = (P * Δ') * ((P - 1) ^ 5 * (2 * M * autocAt m' ℓ) * (2 * M * (Δ' - θ')) * W ^ M +
                (P - 1) ^ 5 * (2 * M * autocAt m' (ℓ + 1)) * (2 * M * θ') * W ^ M) := by rw [hmid_eq]
          _ ≤ (P * Δ') * (P ^ 5 * (Q' * Q') * (n * n) * sumCubeNat W M (fun δ => runMult n (fam δ) d)) :=
            Nat.mul_le_mul_left (P * Δ') hcomb
          _ = (n * n) * (P ^ 6 * (Q' * Q') * Δ' * sumCubeNat W M (fun δ => runMult n (fam δ) d)) := by
            rw [Nat.pow_succ P 5]; ac_rfl
      exact Nat.le_of_mul_le_mul_left hstep1 (Nat.mul_pos (by omega) (by omega))
  -- Sum hpoint_min over θ' ∈ [0, Δ'] and ℓ ∈ [1, M - 1], then inject into [1, n(n+1)/2]
  let AvgMin := sumNat (List.range' 1 (n * (n + 1) / 2))
    (fun d => Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) d)))
  have hAvg_ge_blocks :
      sumNat (List.range' 1 (M - 1)) (fun ℓ =>
        sumNat (List.range (Δ' + 1)) (fun θ' =>
          Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (ℓ * Δ + E_cut + θ'))))) ≤
      AvgMin := by
    have hT_eq : AvgMin = sumNat (List.range (n * (n + 1) / 2))
        (fun x => Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (x + 1)))) := by
      unfold AvgMin
      have hmap : List.range' 1 (n * (n + 1) / 2) = (List.range (n * (n + 1) / 2)).map (fun x => x + 1) := by
        generalize n * (n + 1) / 2 = T
        induction T with
        | zero => rfl
        | succ r ihr => rw [range'_succ_end, List.range_succ, List.map_append, List.map_singleton, ihr]; simp [Nat.add_comm]
      rw [hmap, sumNat_map]
    rw [hT_eq]
    have hMΔ_le_T : M * Δ ≤ n * (n + 1) / 2 := by
      have h1 : 2 * (M * Δ) ≤ n * (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; exact h2MΔ_ub
      have h2 := Nat.div_le_div_right (c := 2) h1
      rwa [Nat.mul_div_right _ (by decide : 0 < 2)] at h2
    have hblk := sumNat_range_ge_blocks (n * (n + 1) / 2)
      (fun x => Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (x + 1))))
      ((List.range' 1 (M - 1)).map (fun ℓ => ℓ * Δ + E_cut - 1))
      (List.replicate (M - 1) (Δ' + 1))
      (by simp)
      (by
        intro idx hidx
        simp only [List.length_map, List.length_range'] at hidx
        have hg1 : ((List.range' 1 (M - 1)).map (fun ℓ => ℓ * Δ + E_cut - 1)).getD idx 0 =
            (1 + idx) * Δ + E_cut - 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
          simp
        have hg2 : ((List.range' 1 (M - 1)).map (fun ℓ => ℓ * Δ + E_cut - 1)).getD (idx + 1) 0 =
            (1 + idx + 1) * Δ + E_cut - 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
          simp [← Nat.add_assoc]
        have hgl : (List.replicate (M - 1) (Δ' + 1)).getD idx 0 = Δ' + 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          simp [show idx < M - 1 by omega]
        rw [hg1, hg2, hgl, Nat.add_mul (1 + idx) 1 Δ, Nat.one_mul]
        omega)
      (by
        intro idx hidx
        simp only [List.length_map, List.length_range'] at hidx
        have hg1 : ((List.range' 1 (M - 1)).map (fun ℓ => ℓ * Δ + E_cut - 1)).getD idx 0 =
            (1 + idx) * Δ + E_cut - 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hidx]
          simp
        have hgl : (List.replicate (M - 1) (Δ' + 1)).getD idx 0 = Δ' + 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          simp [hidx]
        rw [hg1, hgl]
        have hle_MΔ : (1 + idx + 1) * Δ ≤ M * Δ := Nat.mul_le_mul_right Δ (by omega)
        rw [Nat.add_mul (1 + idx) 1 Δ, Nat.one_mul] at hle_MΔ
        omega)
    refine Nat.le_trans ?_ hblk
    simp only [List.length_map, List.length_range']
    have hm_r : List.range' 1 (M - 1) = (List.range (M - 1)).map (fun idx => 1 + idx) := by
      generalize M - 1 = L
      induction L with
      | zero => rfl
      | succ r ihr => rw [range'_succ_end, List.range_succ, List.map_append, List.map_singleton, ihr]
    conv => lhs; rw [hm_r, sumNat_map]
    apply sumNat_le
    intro idx hidx
    have hidx_lt : idx < M - 1 := List.mem_range.mp hidx
    have hg1 : ((List.range' 1 (M - 1)).map (fun ℓ => ℓ * Δ + E_cut - 1)).getD idx 0 =
        (1 + idx) * Δ + E_cut - 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hidx_lt]
      simp
    have hgl : (List.replicate (M - 1) (Δ' + 1)).getD idx 0 = Δ' + 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hidx_lt]
    rw [hg1, hgl]
    apply sumNat_le
    intro θ' _
    have heq_d : (1 + idx) * Δ + E_cut - 1 + θ' + 1 = (1 + idx) * Δ + E_cut + θ' := by omega
    rw [heq_d]; exact Nat.le_refl _
  -- Sum hpoint_min over θ' and ℓ
  let S_sum := sumNat (List.range' 1 (M - 1)) (fun ℓ => uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1))
  have hsum_all : (P - 1) ^ 6 * (Δ' * Δ') * W ^ M * S_sum ≤
      2 * (P ^ 6 * (Q' * Q') * Δ' * AvgMin) := by
    have hper_ℓ : ∀ ℓ ∈ List.range' 1 (M - 1),
        (P - 1) ^ 6 * (Δ' * Δ') * W ^ M * (uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) ≤
        2 * (P ^ 6 * (Q' * Q') * Δ' *
          sumNat (List.range (Δ' + 1)) (fun θ' =>
            Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (ℓ * Δ + E_cut + θ'))))) := by
      intro ℓ hℓ
      have hℓb := (mem_range'_iff 1 (M - 1) ℓ).mp hℓ
      have hsum_θ := sumNat_le (List.range (Δ' + 1))
        (fun θ' => (P - 1) ^ 6 * ((Δ' - θ') * uVal m' M Q' ℓ + θ' * uVal m' M Q' (ℓ + 1)) * W ^ M)
        (fun θ' => P ^ 6 * (Q' * Q') * Δ' *
          Nat.min (W ^ M) (sumCubeNat W M (fun δ => runMult n (fam δ) (ℓ * Δ + E_cut + θ'))))
        (fun θ' hθ' => hpoint_min ℓ θ' hℓb.1 (by omega) (by have := List.mem_range.mp hθ'; omega))
      rw [sumNat_mul_right, sumNat_mul_left, sumNat_add, sumNat_mul_right, sumNat_mul_right,
          sumNat_mul_left] at hsum_θ
      have h2 := Nat.mul_le_mul_left 2 hsum_θ
      have ⟨hw1, hw2⟩ := sum_linear_weights Δ'
      have hlw : Δ' * Δ' * (uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) ≤
          2 * (sumNat (List.range (Δ' + 1)) (fun θ' => Δ' - θ') * uVal m' M Q' ℓ +
               sumNat (List.range (Δ' + 1)) (fun θ' => θ') * uVal m' M Q' (ℓ + 1)) := by
        rw [Nat.mul_add (Δ' * Δ'), Nat.mul_add 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hw2) (Nat.mul_le_mul_right _ hw1)
      have h3 := Nat.mul_le_mul_right (W ^ M) (Nat.mul_le_mul_left ((P - 1) ^ 6) hlw)
      have hre1 : (P - 1) ^ 6 * (Δ' * Δ' * (uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1))) * W ^ M =
          (P - 1) ^ 6 * (Δ' * Δ') * W ^ M * (uVal m' M Q' ℓ + uVal m' M Q' (ℓ + 1)) := by ac_rfl
      have hre2 : (P - 1) ^ 6 * (2 * (sumNat (List.range (Δ' + 1)) (fun θ' => Δ' - θ') * uVal m' M Q' ℓ +
          sumNat (List.range (Δ' + 1)) (fun θ' => θ') * uVal m' M Q' (ℓ + 1))) * W ^ M =
          2 * ((P - 1) ^ 6 * (sumNat (List.range (Δ' + 1)) (fun θ' => Δ' - θ') * uVal m' M Q' ℓ +
          sumNat (List.range (Δ' + 1)) (fun θ' => θ') * uVal m' M Q' (ℓ + 1)) * W ^ M) := by ac_rfl
      rw [hre1, hre2] at h3
      exact Nat.le_trans h3 h2
    have htot := sumNat_le (List.range' 1 (M - 1)) _ _ hper_ℓ
    rw [sumNat_mul_left, sumNat_mul_left, sumNat_mul_left] at htot
    exact Nat.le_trans htot (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAvg_ge_blocks))
  -- Cancel one factor of Δ' > 0, apply hF4 once more (7th factor), apply bernoulli_7_D_err!
  have hcancel_Δ' : (P - 1) ^ 6 * Δ' * W ^ M * S_sum ≤ 2 * (P ^ 6 * (Q' * Q') * AvgMin) := by
    have h1 : Δ' * ((P - 1) ^ 6 * Δ' * W ^ M * S_sum) ≤ Δ' * (2 * (P ^ 6 * (Q' * Q') * AvgMin)) := by
      have ha : Δ' * ((P - 1) ^ 6 * Δ' * W ^ M * S_sum) = (P - 1) ^ 6 * (Δ' * Δ') * W ^ M * S_sum := by ac_rfl
      have hb : Δ' * (2 * (P ^ 6 * (Q' * Q') * AvgMin)) = 2 * (P ^ 6 * (Q' * Q') * Δ' * AvgMin) := by ac_rfl
      rw [ha, hb]; exact hsum_all
    exact Nat.le_of_mul_le_mul_left h1 hΔ'_pos
  have htarget : (2 * D_err - 1) * W ^ M * (n * n) * S_sum ≤
      4 * M * (Q' * Q') * (2 * D_err) * AvgMin := by
    have h7_step : (P - 1) ^ 7 * (n * n) * W ^ M * S_sum ≤ P ^ 7 * (4 * M * (Q' * Q') * AvgMin) := by
      have h1 : (P - 1) ^ 7 * (n * n) * W ^ M * S_sum =
          ((P - 1) * (n * n)) * ((P - 1) ^ 6 * W ^ M * S_sum) := by
        rw [Nat.pow_succ (P - 1) 6]; ac_rfl
      have h2 := Nat.mul_le_mul_left (P * (2 * M)) hcancel_Δ'
      have h3 : P * (2 * M) * ((P - 1) ^ 6 * Δ' * W ^ M * S_sum) =
          (P * (2 * M * Δ')) * ((P - 1) ^ 6 * W ^ M * S_sum) := by ac_rfl
      have h4 : P * (2 * M) * (2 * (P ^ 6 * (Q' * Q') * AvgMin)) =
          P ^ 7 * (4 * M * (Q' * Q') * AvgMin) := by
        rw [Nat.pow_succ P 6]
        have : 2 * 2 = 4 := rfl
        rw [← this]; ac_rfl
      rw [h1]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hF4) (h3 ▸ h4 ▸ h2)
    have hbern := bernoulli_7_D_err D_err hD_pos
    have hcomb : P ^ 7 * ((2 * D_err - 1) * W ^ M * (n * n) * S_sum) ≤
        P ^ 7 * (4 * M * (Q' * Q') * (2 * D_err) * AvgMin) := by
      calc P ^ 7 * ((2 * D_err - 1) * W ^ M * (n * n) * S_sum)
        _ = ((2 * D_err - 1) * P ^ 7) * ((n * n) * W ^ M * S_sum) := by ac_rfl
        _ ≤ (2 * D_err * (P - 1) ^ 7) * ((n * n) * W ^ M * S_sum) := Nat.mul_le_mul_right _ hbern
        _ = (2 * D_err) * ((P - 1) ^ 7 * (n * n) * W ^ M * S_sum) := by ac_rfl
        _ ≤ (2 * D_err) * (P ^ 7 * (4 * M * (Q' * Q') * AvgMin)) := Nat.mul_le_mul_left _ h7_step
        _ = P ^ 7 * (4 * M * (Q' * Q') * (2 * D_err) * AvgMin) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega : 0 < P))
  -- Combine with `subdivide_trapT_drop0`!
  have hdrop0 := subdivide_trapT_drop0 K N Q hK_pos (by omega) m hlen
  have htrap_ub : K * K * K * trapT m N Q ≤ 2 * M * (Q' * Q') := by
    have htr : trapT m N Q ≤ 2 * N * (Q * Q) := by
      rw [trapT_eq_sum_pairs m N Q hlen (by omega)]
      have hle := sumNat_le (List.range N) (fun k => uVal m N Q k + uVal m N Q (k + 1))
        (fun _ => 2 * (Q * Q)) (fun k _ => by
          have hu : ∀ j, uVal m N Q j ≤ Q * Q := fun j => by
            unfold uVal; split
            · exact Nat.min_le_right _ _
            · exact Nat.zero_le _
          have := hu k; have := hu (k + 1); omega)
      rw [sumNat_const, List.length_range, Nat.mul_left_comm, ← Nat.mul_assoc 2 N (Q * Q)] at hle; exact hle
    have hmul := Nat.mul_le_mul_left (K * K * K) htr
    have hre : K * K * K * (2 * N * (Q * Q)) = 2 * M * (Q' * Q') := by
      show K * K * K * (2 * N * (Q * Q)) = 2 * (K * N) * (K * Q * (K * Q)); ac_rfl
    rwa [hre] at hmul
  have hMQ'_eq : 4 * M * (Q' * Q') = K * K * K * (4 * N * (Q * Q)) := by
    show 4 * (K * N) * (K * Q * (K * Q)) = K * K * K * (4 * N * (Q * Q)); ac_rfl
  have hAvg_trap : D_err * trapT m N Q * W ^ M * (n * n) ≤
      D_err * (4 * N * (Q * Q)) * AvgMin + (4 * N * (Q * Q)) * W ^ M * (n * n) := by
    have hstep1 : (2 * D_err - 1) * W ^ M * (n * n) * (K * K * K * trapT m N Q) ≤
        4 * M * (Q' * Q') * (2 * D_err) * AvgMin + (2 * D_err - 1) * W ^ M * (n * n) * (2 * (Q' * Q')) := by
      have ha := Nat.mul_le_mul_left ((2 * D_err - 1) * W ^ M * (n * n)) hdrop0
      rw [Nat.mul_add] at ha
      change (2 * D_err - 1) * W ^ M * (n * n) * (K * K * K * trapT m N Q) ≤
        (2 * D_err - 1) * W ^ M * (n * n) * S_sum +
        (2 * D_err - 1) * W ^ M * (n * n) * (2 * (Q' * Q')) at ha
      omega
    have herr1 : W ^ M * (n * n) * (K * K * K * trapT m N Q) ≤ 2 * M * (Q' * Q') * W ^ M * (n * n) := by
      have := Nat.mul_le_mul_left (W ^ M * (n * n)) htrap_ub
      have hr : W ^ M * (n * n) * (2 * M * (Q' * Q')) = 2 * M * (Q' * Q') * W ^ M * (n * n) := by ac_rfl
      rwa [hr] at this
    have herr2 : (2 * D_err - 1) * W ^ M * (n * n) * (2 * (Q' * Q')) ≤ 2 * M * (Q' * Q') * W ^ M * (n * n) := by
      have h1 : (2 * D_err - 1) * 2 ≤ 2 * M := by
        have : 2 * D_err ≤ M := by
          show 2 * D_err ≤ 2 * D_err * N
          calc 2 * D_err = 2 * D_err * 1 := (Nat.mul_one _).symm
            _ ≤ 2 * D_err * N := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 := Nat.mul_le_mul_right ((Q' * Q') * W ^ M * (n * n)) h1
      have ha : (2 * D_err - 1) * 2 * (Q' * Q' * W ^ M * (n * n)) =
          (2 * D_err - 1) * W ^ M * (n * n) * (2 * (Q' * Q')) := by ac_rfl
      have hb : 2 * M * (Q' * Q' * W ^ M * (n * n)) = 2 * M * (Q' * Q') * W ^ M * (n * n) := by ac_rfl
      rwa [ha, hb] at h2
    have hsplit_2D : 2 * D_err * W ^ M * (n * n) * (K * K * K * trapT m N Q) =
        (2 * D_err - 1) * W ^ M * (n * n) * (K * K * K * trapT m N Q) +
        W ^ M * (n * n) * (K * K * K * trapT m N Q) := by
      have h1 : (2 * D_err - 1) * (W ^ M * (n * n) * (K * K * K * trapT m N Q)) +
          W ^ M * (n * n) * (K * K * K * trapT m N Q) =
          2 * D_err * (W ^ M * (n * n) * (K * K * K * trapT m N Q)) := by
        rw [← Nat.succ_mul (2 * D_err - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have h2 : 2 * D_err * W ^ M * (n * n) * (K * K * K * trapT m N Q) =
          2 * D_err * (W ^ M * (n * n) * (K * K * K * trapT m N Q)) := by ac_rfl
      have h3 : (2 * D_err - 1) * W ^ M * (n * n) * (K * K * K * trapT m N Q) =
          (2 * D_err - 1) * (W ^ M * (n * n) * (K * K * K * trapT m N Q)) := by ac_rfl
      rw [h2, h3, ← h1]
    have hcomb_2K3 : (2 * (K * K * K)) * (D_err * trapT m N Q * W ^ M * (n * n)) ≤
        (2 * (K * K * K)) * (D_err * (4 * N * (Q * Q)) * AvgMin + (4 * N * (Q * Q)) * W ^ M * (n * n)) := by
      have h4M : 2 * M * (Q' * Q') * W ^ M * (n * n) + 2 * M * (Q' * Q') * W ^ M * (n * n) =
          4 * M * (Q' * Q') * W ^ M * (n * n) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      have hbig : 2 * D_err * W ^ M * (n * n) * (K * K * K * trapT m N Q) ≤
          4 * M * (Q' * Q') * (2 * D_err) * AvgMin + 4 * M * (Q' * Q') * W ^ M * (n * n) := by omega
      have hL : (2 * (K * K * K)) * (D_err * trapT m N Q * W ^ M * (n * n)) =
          2 * D_err * W ^ M * (n * n) * (K * K * K * trapT m N Q) := by ac_rfl
      have hR : (2 * (K * K * K)) * (D_err * (4 * N * (Q * Q)) * AvgMin + (4 * N * (Q * Q)) * W ^ M * (n * n)) =
          4 * M * (Q' * Q') * (2 * D_err) * AvgMin + 2 * (4 * M * (Q' * Q') * W ^ M * (n * n)) := by
        rw [Nat.mul_add, hMQ'_eq]
        congr 1 <;> ac_rfl
      have : 4 * M * (Q' * Q') * W ^ M * (n * n) ≤ 2 * (4 * M * (Q' * Q') * W ^ M * (n * n)) := by omega
      rw [hL, hR]; omega
    exact Nat.le_of_mul_le_mul_left hcomb_2K3 (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (Nat.mul_pos hK_pos hK_pos) hK_pos))
  -- Apply `linearCert_cube_lower` to pick the winning genuine permutation `π = fam δ`!
  obtain ⟨δ, hδ_cube, hcert_bound⟩ := linearCert_cube_lower n W M hW_pos C_cert fam hfam_perm
  refine ⟨fam δ, hfam_perm δ hδ_cube, ?_⟩
  have hWm_pos : (0 : Int) < ((W ^ M : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos hW_pos)
  have hCD_nonneg : (0 : Int) ≤ (C_cert.D : Int) := Int.natCast_nonneg C_cert.D
  have hmul_cert : (C_cert.D : Int) * ((4 * N * (Q * Q) * D_err : Nat) : Int) * (AvgMin : Int) ≤
      ((W ^ M : Nat) : Int) * (((4 * N * (Q * Q) * D_err : Nat) : Int) * certEval n C_cert (fam δ)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hcert_bound (Int.natCast_nonneg (4 * N * (Q * Q) * D_err))
    have hL : ((4 * N * (Q * Q) * D_err : Nat) : Int) * ((C_cert.D : Int) * (AvgMin : Int)) =
        (C_cert.D : Int) * ((4 * N * (Q * Q) * D_err : Nat) : Int) * (AvgMin : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm _ (C_cert.D : Int)]
    have hR : ((4 * N * (Q * Q) * D_err : Nat) : Int) * (((W ^ M : Nat) : Int) * certEval n C_cert (fam δ)) =
        ((W ^ M : Nat) : Int) * (((4 * N * (Q * Q) * D_err : Nat) : Int) * certEval n C_cert (fam δ)) := by
      rw [Int.mul_left_comm]
    rwa [hL, hR] at h1
  have hnat_int : ((D_err * trapT m N Q * W ^ M * (n * n) : Nat) : Int) ≤
      ((D_err * (4 * N * (Q * Q)) * AvgMin + (4 * N * (Q * Q)) * W ^ M * (n * n) : Nat) : Int) :=
    Int.ofNat_le.mpr hAvg_trap
  have hmul_CD := Int.mul_le_mul_of_nonneg_left hnat_int hCD_nonneg
  have hW_cancel : ((W ^ M : Nat) : Int) * ((C_cert.D : Int) * ((trapT m N Q * D_err * (n * n) : Nat) : Int)) ≤
      ((W ^ M : Nat) : Int) * (((4 * N * (Q * Q) * D_err : Nat) : Int) * certEval n C_cert (fam δ) +
        (C_cert.D : Int) * ((4 * N * (Q * Q) * epsNum * (n * n) : Nat) : Int)) := by
    have h1eps : (4 * N * (Q * Q)) * (n * n) ≤ 4 * N * (Q * Q) * epsNum * (n * n) := by
      have : 4 * N * (Q * Q) ≤ 4 * N * (Q * Q) * epsNum := by
        calc 4 * N * (Q * Q) = 4 * N * (Q * Q) * 1 := (Nat.mul_one _).symm
          _ ≤ 4 * N * (Q * Q) * epsNum := Nat.mul_le_mul_left _ hepsN
      exact Nat.mul_le_mul_right (n * n) this
    have hL_eq : ((W ^ M : Nat) : Int) * ((C_cert.D : Int) * ((trapT m N Q * D_err * (n * n) : Nat) : Int)) =
        (C_cert.D : Int) * ((D_err * trapT m N Q * W ^ M * (n * n) : Nat) : Int) := by
      have hnat : W ^ M * (trapT m N Q * D_err * (n * n)) = D_err * trapT m N Q * W ^ M * (n * n) := by ac_rfl
      rw [Int.mul_left_comm, ← Int.natCast_mul, hnat]
    have hmid_eq : (C_cert.D : Int) * ((D_err * (4 * N * (Q * Q)) * AvgMin + (4 * N * (Q * Q)) * W ^ M * (n * n) : Nat) : Int) =
        (C_cert.D : Int) * ((4 * N * (Q * Q) * D_err : Nat) : Int) * (AvgMin : Int) +
        ((W ^ M : Nat) : Int) * ((C_cert.D : Int) * ((4 * N * (Q * Q) * (n * n) : Nat) : Int)) := by
      rw [Int.natCast_add, Int.mul_add]
      congr 1
      · have hnat : D_err * (4 * N * (Q * Q)) * AvgMin = 4 * N * (Q * Q) * D_err * AvgMin := by ac_rfl
        rw [hnat, Int.natCast_mul, Int.mul_assoc]
      · have hnat : 4 * N * (Q * Q) * W ^ M * (n * n) = W ^ M * (4 * N * (Q * Q) * (n * n)) := by ac_rfl
        rw [hnat, Int.natCast_mul, Int.mul_left_comm]
    have heps_int : ((W ^ M : Nat) : Int) * ((C_cert.D : Int) * ((4 * N * (Q * Q) * (n * n) : Nat) : Int)) ≤
        ((W ^ M : Nat) : Int) * ((C_cert.D : Int) * ((4 * N * (Q * Q) * epsNum * (n * n) : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h1eps) hCD_nonneg)
        (Int.le_of_lt hWm_pos)
    rw [Int.mul_add, hL_eq]
    rw [hmid_eq] at hmul_CD
    exact Int.le_trans hmul_CD (Int.add_le_add hmul_cert heps_int)
  exact Int.le_of_mul_le_mul_left hW_cancel hWm_pos

/-- **Theorem 8.2 (`no_linear_cert_below_7_16` — Concrete Zero-`FloorBridge` Realization):**
    Instantiating `discrete_linear_cert_barrier` with the 1024-bin certified step density
    `E34FloorAbove716.masses` (`trapT / (4 N Q²) = 0.437502954934... > 4375029 / 10^7 > 7 / 16`):
    there exists an explicit threshold `n0` such that for ALL `n ≥ n0` and EVERY valid discrete
    linear certificate `C : LinearCert n` (smooth, micro-oscillating, non-PSD, arbitrary `α_d, β_d`),
    there exists a genuine permutation `π` of `{1, …, n}` (`IsPerm n π`) satisfying BOTH
      `10000000 · certEval n C π ≥ 4375029 · C.D · n²`
    and strictly
      `16 · certEval n C π > 7 · C.D · n²`.
    Zero `FloorBridge`, zero `AnalyticBridge`, zero `Real`, zero Mathlib, zero `sorry`. -/
theorem no_linear_cert_below_7_16 :
    ∃ n0 : Nat, ∀ n ≥ n0, ∀ C : LinearCert n,
      ∃ π : Nat → Nat, IsPerm n π ∧
        (C.D : Int) * ((4375029 * (n * n) : Nat) : Int) ≤ 10000000 * certEval n C π ∧
        (C.D : Int) * ((7 * (n * n) : Nat) : Int) < 16 * certEval n C π := by
  have hmargin : 4375029 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q) * 20000000) +
      10000000 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q)) ≤
      trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * 10000000 := by
    rw [E34FloorAbove716.trapT_val]
    decide
  obtain ⟨n0, hn0⟩ := discrete_linear_cert_barrier
    E34FloorAbove716.masses (msortDesc E34FloorAbove716.masses)
    E34FloorAbove716.N E34FloorAbove716.Q (by decide) E34FloorAbove716.Q_pos
    E34FloorAbove716.len_ok E34FloorAbove716.mass_ok
    (msortDesc_perm E34FloorAbove716.masses) E34FloorAbove716.sorted_ok E34FloorAbove716.classP_ok
    1 20000000 (by decide) (by decide)
  refine ⟨n0 + 1, ?_⟩
  intro n hn C
  obtain ⟨π, hπ, hbar⟩ := hn0 n (by omega) C
  have h437 : (C.D : Int) * ((4375029 * (n * n) : Nat) : Int) ≤ 10000000 * certEval n C π := by
    let Den := 4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q) * 20000000
    have hDen_pos : (0 : Int) < (Den : Int) := Int.ofNat_lt.mpr (by decide)
    have h1 := Int.mul_le_mul_of_nonneg_left hbar (by decide : (0 : Int) ≤ 10000000)
    have hm_int : ((4375029 * Den * (n * n) : Nat) : Int) +
        ((10000000 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q)) * (n * n) : Nat) : Int) ≤
        ((trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * 10000000 * (n * n) : Nat) : Int) := by
      have := Nat.mul_le_mul_right (n * n) hmargin
      rw [Nat.add_mul] at this
      exact Int.ofNat_le.mpr this
    have hm_CD := Int.mul_le_mul_of_nonneg_left hm_int (Int.natCast_nonneg C.D)
    have hcancel : (Den : Int) * ((C.D : Int) * ((4375029 * (n * n) : Nat) : Int)) ≤
        (Den : Int) * (10000000 * certEval n C π) := by
      have ha : (Den : Int) * ((C.D : Int) * ((4375029 * (n * n) : Nat) : Int)) =
          (C.D : Int) * ((4375029 * Den * (n * n) : Nat) : Int) := by
        have hnat : Den * (4375029 * (n * n)) = 4375029 * Den * (n * n) := by ac_rfl
        rw [Int.mul_left_comm, ← Int.natCast_mul, hnat]
      have hb : (10000000 : Int) * ((C.D : Int) * ((trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * (n * n) : Nat) : Int)) =
          (C.D : Int) * ((trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * 10000000 * (n * n) : Nat) : Int) := by
        have hnat : 10000000 * (trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * (n * n)) =
            trapT E34FloorAbove716.masses E34FloorAbove716.N E34FloorAbove716.Q * 20000000 * 10000000 * (n * n) := by ac_rfl
        rw [show (10000000 : Int) = ((10000000 : Nat) : Int) from rfl, Int.mul_left_comm, ← Int.natCast_mul, hnat]
      have hc : (10000000 : Int) * ((C.D : Int) * ((4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q) * 1 * (n * n) : Nat) : Int)) =
          (C.D : Int) * ((10000000 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q)) * (n * n) : Nat) : Int) := by
        have hnat : 10000000 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q) * 1 * (n * n)) =
            10000000 * (4 * E34FloorAbove716.N * (E34FloorAbove716.Q * E34FloorAbove716.Q)) * (n * n) := by
          rw [Nat.mul_one]; ac_rfl
        rw [show (10000000 : Int) = ((10000000 : Nat) : Int) from rfl, Int.mul_left_comm, ← Int.natCast_mul, hnat]
      have hd : (10000000 : Int) * ((Den : Int) * certEval n C π) = (Den : Int) * (10000000 * certEval n C π) := by
        rw [Int.mul_left_comm]
      rw [Int.mul_add, hb, hc, hd] at h1
      rw [Int.mul_add] at hm_CD
      have hcomb := Int.le_trans hm_CD h1
      rw [ha]
      exact Int.le_of_add_le_add_right hcomb
    exact Int.le_of_mul_le_mul_left hcancel hDen_pos
  refine ⟨π, hπ, h437, ?_⟩
  have hstrict : (C.D : Int) * ((7 * 10000000 * (n * n) : Nat) : Int) <
      (C.D : Int) * ((16 * 4375029 * (n * n) : Nat) : Int) := by
    have hpos_CD : (0 : Int) < (C.D : Int) := Int.ofNat_lt.mpr C.hD
    have hpos_n2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    have hlt_nat : 7 * 10000000 * (n * n) < 16 * 4375029 * (n * n) :=
      Nat.mul_lt_mul_of_pos_right (by decide) hpos_n2
    exact Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt_nat) hpos_CD
  have h16 := Int.mul_le_mul_of_nonneg_left h437 (by decide : (0 : Int) ≤ 16)
  have hL : (10000000 : Int) * ((C.D : Int) * ((7 * (n * n) : Nat) : Int)) =
      (C.D : Int) * ((7 * 10000000 * (n * n) : Nat) : Int) := by
    have hnat : 10000000 * (7 * (n * n)) = 7 * 10000000 * (n * n) := by ac_rfl
    rw [show (10000000 : Int) = ((10000000 : Nat) : Int) from rfl, Int.mul_left_comm, ← Int.natCast_mul, hnat]
  have hM1 : (16 : Int) * ((C.D : Int) * ((4375029 * (n * n) : Nat) : Int)) =
      (C.D : Int) * ((16 * 4375029 * (n * n) : Nat) : Int) := by
    have hnat : 16 * (4375029 * (n * n)) = 16 * 4375029 * (n * n) := by ac_rfl
    rw [show (16 : Int) = ((16 : Nat) : Int) from rfl, Int.mul_left_comm, ← Int.natCast_mul, hnat]
  have hR : (16 : Int) * (10000000 * certEval n C π) = (10000000 : Int) * (16 * certEval n C π) := by
    rw [Int.mul_left_comm]
  rw [hM1, hR] at h16
  have hlt10 : (10000000 : Int) * ((C.D : Int) * ((7 * (n * n) : Nat) : Int)) <
      (10000000 : Int) * (16 * certEval n C π) := by
    rw [hL]; exact Int.lt_of_lt_of_le hstrict h16
  exact Int.lt_of_mul_lt_mul_left hlt10 (by decide : (0 : Int) ≤ 10000000)

end E34DMB

#print axioms E34DMB.linearCert_sound
#print axioms E34DMB.linearCert_secant_dom
#print axioms E34DMB.subdivide_checkTop
#print axioms E34DMB.subdivide_trapT_drop0
#print axioms E34DMB.robin_hood_balanced_partition
#print axioms E34DMB.greedy_linear_order
#print axioms E34DMB.discrete_linear_cert_barrier
#print axioms E34DMB.no_linear_cert_below_7_16

/-
  Erdős Problem #34: flat steps and the envelope (claim CNT-75; `synthesis/effective_steps.tex`, Lemmas 7 and 8,
  Theorem 9 for steps rising toward the odd part, and Theorem 10).
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`, no custom `axiom`.

  `E34EvenFirst.winv e m` is W, the sum of `e i - e j` over the inversions among the first m entries.

  Main results:
  * `preTot_perm`: if e is a rearrangement of a sequence s without inversions, the sum of the prefix sums of e
    is that of s plus W.
  * `winv_split`, `cross_zero`, `cross_above` (Lemma 7 for two consecutive parts): W of a sequence cut at a
    is W of the two parts plus the cross term; the cross term is 0 when the first part lies below the second,
    and `b·(sum of the first) - a·(sum of the second)` when it lies above.
  * `flat_block` (Lemma 8): a block that holds k consecutive even values in an order whose prefix sums stay
    within η of the straight line has `|6W - (k³ - k)| ≤ 6kη`.
  * `blocks_winv` (Theorem 9, rising steps): for consecutive flat blocks of sizes ks holding consecutive
    intervals of even values in increasing order, `|6W + m - ∑ k³| ≤ 6mη`, m = ∑ k.
  * `cs_identity`, `cauchy_schwarz`, `cs_eq_iff` (Theorem 10): `(∑k)(∑k³) = (∑k²)² + ∑_{pairs} x·y·(x-y)²`,
    so `(∑k²)² ≤ (∑k)(∑k³)` with equality, for positive sizes, exactly when all sizes are equal;
    `sum_sq_le`: `(∑k)² ≤ K·∑k²`.
  * `flat_steps_cap`, `flat_steps_envelope`: with `E34EvenFirst.even_first_cap`, for n = 2m,
        48·n·S + 8·∑k³ ≤ 19n³ + 60n² + 24n + 24·n·E + 48·m·η,
        48·n²·S + 16·(∑k²)² ≤ n·(19n³ + 60n² + 24n + 24·n·E + 48·m·η),
    that is `S ≤ (19/48 - (1/6)∑w³) n² + …` and `S ≤ (19/48 - (4/3)x²) n² + …` with w = k/n, x = ∑k²/(2n²).

  Not proved here: steps in an arbitrary order as one statement (only the two-part form of Lemma 7), the loss
  identity and the density ceiling of the paper, and nothing about the pair (CAND-28).
-/
import OEUpper
import Layouts
import PairedSplitBounds
import EvenFirstInversionCap

set_option autoImplicit false

namespace E34FlatSteps

open E34OE E34PairedSplit E34EvenFirst

/-! ## 1. Rearrangements of a sequence without inversions -/

theorem preTot_perm (e s : Nat → Nat) (k : Nat)
    (hperm : ((List.range k).map e).Perm ((List.range k).map s)) (hs : winv s k = 0) :
    preTot e k = preTot s k + winv e k := by
  have hT : sumTo e k = sumTo s k := by
    rw [← sum_map_range, ← sum_map_range]; exact hperm.sum_nat
  have hA : absAll e k = absAll s k := by
    rw [absAll_eq_dsum, absAll_eq_dsum]; exact dsum_perm hperm
  have k1 := inv_key e k
  have k2 := inv_key s k
  rw [hs] at k2
  rw [hT, hA] at k1
  omega

/-! ## 2. W of a sequence cut in two (Lemma 7) -/

/-- The cross term: the sum over i < a and j < b of `e i - e (a + j)`. -/
def cross (e : Nat → Nat) (a b : Nat) : Nat :=
  sumTo (fun j => sumTo (fun i => e i - e (a + j)) a) b

theorem winv_split (e : Nat → Nat) (a : Nat) : ∀ b,
    winv e (a + b) = winv e a + winv (fun t => e (a + t)) b + cross e a b := by
  intro b
  induction b with
  | zero => simp [winv, cross, sumTo]
  | succ b ih =>
    have hW : winv e (a + b + 1) = winv e (a + b) + sumTo (fun i => e i - e (a + b)) (a + b) := rfl
    have hS := sumTo_split (fun i => e i - e (a + b)) a b
    have hU : winv (fun t => e (a + t)) (b + 1) =
        winv (fun t => e (a + t)) b + sumTo (fun t => e (a + t) - e (a + b)) b := rfl
    have hC : cross e a (b + 1) = cross e a b + sumTo (fun i => e i - e (a + b)) a := rfl
    have e1 : a + (b + 1) = a + b + 1 := by omega
    rw [e1]
    omega

theorem sumTo_zero (f : Nat → Nat) (N : Nat) (h : ∀ u, u < N → f u = 0) : sumTo f N = 0 := by
  have h1 : sumTo f N = sumTo (fun _ => 0) N := sumTo_ext _ _ N h
  rw [h1, sumTo_const, Nat.mul_zero]

/-- The first part below the second: no inversion between them. -/
theorem cross_zero (e : Nat → Nat) (a b : Nat)
    (h : ∀ i, i < a → ∀ j, j < b → e i ≤ e (a + j)) : cross e a b = 0 := by
  unfold cross
  exact sumTo_zero _ b (fun j hj => sumTo_zero _ a (fun i hi => by have := h i hi j hj; omega))

/-- The first part above the second: every pair between them is an inversion. -/
theorem cross_above (e : Nat → Nat) (a : Nat) : ∀ b,
    (∀ i, i < a → ∀ j, j < b → e (a + j) ≤ e i) →
    cross e a b + a * sumTo (fun t => e (a + t)) b = b * sumTo e a := by
  intro b
  induction b with
  | zero => intro _; simp [cross, sumTo]
  | succ b ih =>
    intro h
    have ih' := ih (fun i hi j hj => h i hi j (by omega))
    have hC : cross e a (b + 1) = cross e a b + sumTo (fun i => e i - e (a + b)) a := rfl
    have hp := tri_point e (e (a + b)) a
    have hz : sumTo (fun i => e (a + b) - e i) a = 0 :=
      sumTo_zero _ a (fun i hi => by have := h i hi b (by omega); omega)
    have e1 : a * (sumTo (fun t => e (a + t)) b + e (a + b)) =
        a * sumTo (fun t => e (a + t)) b + a * e (a + b) := Nat.mul_add _ _ _
    have e2 : (b + 1) * sumTo e a = b * sumTo e a + sumTo e a := by rw [Nat.add_mul, Nat.one_mul]
    simp only [sumTo] at *
    omega

/-! ## 3. A flat block (Lemma 8) -/

/-- The even values above 2a in increasing order: 2a + 2, 2a + 4, … -/
def blockSeq (a t : Nat) : Nat := 2 * (a + t) + 2

theorem winv_blockSeq (a k : Nat) : winv (blockSeq a) k = 0 := by
  unfold winv
  exact sumTo_zero _ k (fun j _ => sumTo_zero _ j (fun i hi => by simp only [blockSeq]; omega))

theorem sumTo_blockSeq (a : Nat) : ∀ j, sumTo (blockSeq a) j = (2 * a) * j + j * (j + 1) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp only [sumTo, ih, blockSeq]; grind

theorem preTot_blockSeq (a k : Nat) :
    preTot (blockSeq a) k = (2 * a) * sumTo (fun j => j) k + sumTo (fun x => x * (x + 1)) k := by
  unfold preTot
  rw [← sumTo_mul_left, ← sumTo_add]
  exact sumTo_ext _ _ k (fun j _ => sumTo_blockSeq a j)

/-- **Lemma 8.**  A block holding the even values 2a + 2, …, 2a + 2k (mean 2a + k + 1) in an order whose
    prefix sums are within η of the straight line: `6W + k ≤ k³ + 6kη` and `k³ ≤ 6W + k + 6kη`. -/
theorem flat_block (e : Nat → Nat) (a k η : Nat)
    (hperm : ((List.range k).map e).Perm ((List.range k).map (blockSeq a)))
    (hflat : ∀ j, j < k → sumTo e j ≤ (2 * a + k + 1) * j + η ∧ (2 * a + k + 1) * j ≤ sumTo e j + η) :
    6 * winv e k + k ≤ k * (k * k) + 6 * (k * η) ∧ k * (k * k) ≤ 6 * winv e k + k + 6 * (k * η) := by
  have h1 := preTot_perm e (blockSeq a) k hperm (winv_blockSeq a k)
  have h2 := preTot_blockSeq a k
  have hJ := two_mul_sumId k
  have hX := sum_x_succ_closed k
  have hup : preTot e k ≤ (2 * a + k + 1) * sumTo (fun j => j) k + k * η := by
    have h := sumTo_le_of_le (fun j => sumTo e j) (fun j => (2 * a + k + 1) * j + η) k
      (fun j hj => (hflat j hj).1)
    rw [sumTo_add, sumTo_mul_left, sumTo_const] at h
    exact h
  have hlo : (2 * a + k + 1) * sumTo (fun j => j) k ≤ preTot e k + k * η := by
    have h := sumTo_le_of_le (fun j => (2 * a + k + 1) * j) (fun j => sumTo e j + η) k
      (fun j hj => (hflat j hj).2)
    rw [sumTo_add, sumTo_mul_left, sumTo_const] at h
    exact h
  generalize preTot e k = Pe at h1 hup hlo
  generalize preTot (blockSeq a) k = Ps at h1 h2
  generalize sumTo (fun j => j) k = J at h2 hJ hup hlo
  generalize sumTo (fun x => x * (x + 1)) k = X at h2 hX
  generalize winv e k = W at h1 ⊢
  have hJ' : (k + 1) * (2 * J + k) = (k + 1) * (k * k) := by rw [hJ]
  constructor <;> grind

/-! ## 4. Consecutive flat blocks rising toward the odd part (Theorem 9) -/

def sumSq (l : List Nat) : Nat := (l.map fun k => k * k).sum

def sumCube (l : List Nat) : Nat := (l.map fun k => k * (k * k)).sum

/-- `Blocks e η a ks`: from position a on, consecutive blocks of the sizes in ks.  The block of size k that
    starts at position b holds the even values 2b + 2, …, 2(b + k), in an order whose prefix sums stay
    within η of the straight line of slope 2b + k + 1. -/
def Blocks (e : Nat → Nat) (η : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, k :: rest =>
      ((List.range k).map (fun t => e (a + t))).Perm ((List.range k).map (blockSeq a)) ∧
      (∀ j, j < k → sumTo (fun t => e (a + t)) j ≤ (2 * a + k + 1) * j + η ∧
          (2 * a + k + 1) * j ≤ sumTo (fun t => e (a + t)) j + η) ∧
      Blocks e η (a + k) rest

theorem block_values (e : Nat → Nat) (a k : Nat)
    (hperm : ((List.range k).map (fun t => e (a + t))).Perm ((List.range k).map (blockSeq a)))
    (i : Nat) (hi : i < k) : 2 * a + 2 ≤ e (a + i) ∧ e (a + i) ≤ 2 * (a + k) := by
  have hm : e (a + i) ∈ (List.range k).map (fun t => e (a + t)) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hm2 := (hperm.mem_iff).mp hm
  simp only [List.mem_map, List.mem_range, blockSeq] at hm2
  obtain ⟨j, hj, hje⟩ := hm2
  omega

theorem blocks_lower (e : Nat → Nat) (η : Nat) : ∀ (ks : List Nat) (a : Nat), Blocks e η a ks →
    ∀ t, t < ks.sum → 2 * a + 2 ≤ e (a + t) := by
  intro ks
  induction ks with
  | nil => intro a _ t ht; simp at ht
  | cons k rest ih =>
    intro a hB t ht
    obtain ⟨hperm, _, hrest⟩ := hB
    rw [List.sum_cons] at ht
    by_cases hlt : t < k
    · exact (block_values e a k hperm t hlt).1
    · have h := ih (a + k) hrest (t - k) (by omega)
      have e1 : a + k + (t - k) = a + t := by omega
      rw [e1] at h
      omega

/-- **Theorem 9 for rising steps.**  `6W + m ≤ ∑k³ + 6mη` and `∑k³ ≤ 6W + m + 6mη`, m = ∑k. -/
theorem blocks_winv (e : Nat → Nat) (η : Nat) : ∀ (ks : List Nat) (a : Nat), Blocks e η a ks →
    6 * winv (fun t => e (a + t)) ks.sum + ks.sum ≤ sumCube ks + 6 * (ks.sum * η) ∧
      sumCube ks ≤ 6 * winv (fun t => e (a + t)) ks.sum + ks.sum + 6 * (ks.sum * η) := by
  intro ks
  induction ks with
  | nil => intro a _; simp [winv, sumTo, sumCube]
  | cons k rest ih =>
    intro a hB
    obtain ⟨hperm, hflat, hrest⟩ := hB
    have hb := flat_block (fun t => e (a + t)) a k η hperm hflat
    have hr := ih (a + k) hrest
    have hsp := winv_split (fun t => e (a + t)) k rest.sum
    have hfun : (fun t => e (a + (k + t))) = (fun t => e (a + k + t)) := by
      funext t; rw [Nat.add_assoc]
    rw [hfun] at hsp
    have hcr : cross (fun t => e (a + t)) k rest.sum = 0 :=
      cross_zero _ k rest.sum (fun i hi j hj => by
        have h1 := (block_values e a k hperm i hi).2
        have h2 := blocks_lower e η rest (a + k) hrest j hj
        have e1 : a + (k + j) = a + k + j := by omega
        show e (a + i) ≤ e (a + (k + j))
        rw [e1]; omega)
    have hs : (k :: rest).sum = k + rest.sum := List.sum_cons
    have hc : sumCube (k :: rest) = k * (k * k) + sumCube rest := by simp [sumCube]
    have hm : (k + rest.sum) * η = k * η + rest.sum * η := Nat.add_mul _ _ _
    rw [hs, hc, hsp, hcr, hm]
    omega

/-! ## 5. The envelope: Cauchy–Schwarz with its defect (Theorem 10) -/

/-- The sum over the pairs x before y in the list of `x·y·(x - y)²`. -/
def csDefect : List Nat → Nat
  | [] => 0
  | a :: t => csDefect t + (t.map fun x => a * x * ((a - x) * (a - x) + (x - a) * (x - a))).sum

theorem cs_point (a x : Nat) :
    a * (a * a) * x + a * (x * (x * x)) =
      2 * (a * a) * (x * x) + a * x * ((a - x) * (a - x) + (x - a) * (x - a)) := by
  rcases Nat.le_total a x with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : a - (a + d) = 0 := by omega
    have e2 : a + d - a = d := by omega
    rw [e1, e2]; grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : x - (x + d) = 0 := by omega
    have e2 : x + d - x = d := by omega
    rw [e1, e2]; grind

theorem cs_row (a : Nat) : ∀ t : List Nat,
    a * (a * a) * t.sum + a * sumCube t =
      2 * (a * a) * sumSq t +
        (t.map fun x => a * x * ((a - x) * (a - x) + (x - a) * (x - a))).sum := by
  intro t
  induction t with
  | nil => simp [sumSq, sumCube]
  | cons x t ih =>
    have hp := cs_point a x
    simp only [sumSq, sumCube, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- `(∑k)(∑k³) = (∑k²)² + ∑_{pairs} x·y·(x - y)²`. -/
theorem cs_identity : ∀ l : List Nat, l.sum * sumCube l = sumSq l * sumSq l + csDefect l := by
  intro l
  induction l with
  | nil => simp [sumSq, sumCube, csDefect]
  | cons a t ih =>
    have hr := cs_row a t
    simp only [sumSq, sumCube, csDefect, List.map_cons, List.sum_cons] at ih hr ⊢
    grind

/-- **Theorem 10, the inequality.** -/
theorem cauchy_schwarz (l : List Nat) : sumSq l * sumSq l ≤ l.sum * sumCube l := by
  rw [cs_identity]; omega

theorem sum_map_eq_zero (f : Nat → Nat) : ∀ t : List Nat, (t.map f).sum = 0 ↔ ∀ x ∈ t, f x = 0 := by
  intro t
  induction t with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih]; omega

theorem pair_term_zero (a x : Nat) (ha : 0 < a) (hx : 0 < x) :
    a * x * ((a - x) * (a - x) + (x - a) * (x - a)) = 0 ↔ a = x := by
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h1 | h1
    · rcases Nat.mul_eq_zero.mp h1 with h2 | h2 <;> omega
    · have h3 : (a - x) * (a - x) = 0 := by omega
      have h4 : (x - a) * (x - a) = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with h5 | h5 <;> rcases Nat.mul_eq_zero.mp h4 with h6 | h6 <;> omega
  · intro h; subst h; simp

theorem csDefect_zero_iff : ∀ l : List Nat, (∀ a ∈ l, 0 < a) →
    (csDefect l = 0 ↔ ∀ a ∈ l, ∀ b ∈ l, a = b) := by
  intro l
  induction l with
  | nil => intro _; simp [csDefect]
  | cons a t ih =>
    intro hpos
    have ha : 0 < a := hpos a List.mem_cons_self
    have hpt : ∀ x ∈ t, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have ih' := ih hpt
    have hrow : (t.map fun x => a * x * ((a - x) * (a - x) + (x - a) * (x - a))).sum = 0 ↔
        ∀ x ∈ t, a = x := by
      rw [sum_map_eq_zero]
      constructor
      · intro h x hx; exact (pair_term_zero a x ha (hpt x hx)).mp (h x hx)
      · intro h x hx; exact (pair_term_zero a x ha (hpt x hx)).mpr (h x hx)
    constructor
    · intro h
      have h1 : csDefect t = 0 := by simp only [csDefect] at h; omega
      have h2 : ∀ x ∈ t, a = x := hrow.mp (by simp only [csDefect] at h; omega)
      intro p hp q hq
      have hpa : p = a := by
        rcases List.mem_cons.mp hp with h3 | h3
        · exact h3
        · exact (h2 p h3).symm
      have hqa : q = a := by
        rcases List.mem_cons.mp hq with h3 | h3
        · exact h3
        · exact (h2 q h3).symm
      rw [hpa, hqa]
    · intro h
      have h1 : csDefect t = 0 :=
        ih'.mpr (fun p hp q hq => h p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
      have h2 : (t.map fun x => a * x * ((a - x) * (a - x) + (x - a) * (x - a))).sum = 0 :=
        hrow.mpr (fun x hx => h a List.mem_cons_self x (List.mem_cons_of_mem a hx))
      simp only [csDefect]; omega

/-- **Theorem 10, the case of equality**: for positive sizes, exactly when all sizes are equal. -/
theorem cs_eq_iff (l : List Nat) (hpos : ∀ a ∈ l, 0 < a) :
    sumSq l * sumSq l = l.sum * sumCube l ↔ ∀ a ∈ l, ∀ b ∈ l, a = b := by
  rw [← csDefect_zero_iff l hpos, cs_identity]; omega

theorem sum_sq_row (a : Nat) : ∀ t : List Nat, 2 * (a * t.sum) ≤ t.length * (a * a) + sumSq t := by
  intro t
  induction t with
  | nil => simp [sumSq]
  | cons x t ih =>
    have h := amgm a x
    simp only [sumSq, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have e1 : a * (x + t.sum) = a * x + a * t.sum := Nat.mul_add _ _ _
    have e2 : (t.length + 1) * (a * a) = t.length * (a * a) + a * a := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `(∑k)² ≤ K·∑k²`: the effective number of steps is at most the number of steps. -/
theorem sum_sq_le : ∀ l : List Nat, l.sum * l.sum ≤ l.length * sumSq l := by
  intro l
  induction l with
  | nil => simp [sumSq]
  | cons a t ih =>
    have hr := sum_sq_row a t
    simp only [sumSq, List.map_cons, List.sum_cons, List.length_cons] at ih hr ⊢
    grind

/-! ## 6. The cap of rising flat steps and its envelope -/

/-- **Theorem 9 with the cap.**  n = 2m, the even part in consecutive flat blocks of sizes ks rising toward
    the odd part: `48·n·S + 8·∑k³ ≤ 19n³ + 60n² + 24n + 24·n·E + 48·m·η`. -/
theorem flat_steps_cap (m E η : Nat) (π : Nat → Nat) (ks : List Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1)
    (hE : ∀ k, 2 * k ≤ m → rangeSum π m (2 * k) ≤ 2 * k * m + E)
    (hks : ks.sum = m) (hB : Blocks π η 0 ks) :
    48 * ((2 * m) * distinctSumCount (2 * m) π) + 8 * sumCube ks ≤
      19 * ((2 * m) * ((2 * m) * (2 * m))) + 60 * ((2 * m) * (2 * m)) + 24 * (2 * m) +
        24 * ((2 * m) * E) + 48 * (m * η) := by
  have hc := even_first_cap m E π hp heven hodd hE
  have hw := (blocks_winv π η ks 0 hB).2
  have hfun : (fun t => π (0 + t)) = π := by funext t; rw [Nat.zero_add]
  rw [hfun, hks] at hw
  omega

/-- **Theorem 10 with the cap.**  The same arrangement, with X = ∑k² (twice the number of runs inside
    one step, up to n): `48·n²·S + 16·X² ≤ n·(19n³ + 60n² + 24n + 24·n·E + 48·m·η)`. -/
theorem flat_steps_envelope (m E η : Nat) (π : Nat → Nat) (ks : List Nat) (hp : IsPerm (2 * m) π)
    (heven : ∀ i, i < m → π i % 2 = 0) (hodd : ∀ i, m ≤ i → i < 2 * m → π i % 2 = 1)
    (hE : ∀ k, 2 * k ≤ m → rangeSum π m (2 * k) ≤ 2 * k * m + E)
    (hks : ks.sum = m) (hB : Blocks π η 0 ks) :
    48 * ((2 * m) * ((2 * m) * distinctSumCount (2 * m) π)) + 16 * (sumSq ks * sumSq ks) ≤
      (2 * m) * (19 * ((2 * m) * ((2 * m) * (2 * m))) + 60 * ((2 * m) * (2 * m)) + 24 * (2 * m) +
        24 * ((2 * m) * E) + 48 * (m * η)) := by
  have hc := flat_steps_cap m E η π ks hp heven hodd hE hks hB
  have hcs := cauchy_schwarz ks
  rw [hks] at hcs
  have hmul := Nat.mul_le_mul_left (2 * m) hc
  generalize distinctSumCount (2 * m) π = S at hc hmul ⊢
  generalize sumCube ks = C at hc hcs hmul
  generalize sumSq ks = X at hcs ⊢
  grind

end E34FlatSteps

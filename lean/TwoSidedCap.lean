/-
  Erdős Problem #34: even values on both sides of a paired odd part (claim CNT-77;
  `synthesis/two_sided_cap.tex`).  The finite form of the two-sided ceiling of METH-81 and CNT-76.
  Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`, no custom `axiom`.

  Scope `E‖O_flat‖E`: permutations π of {1, …, 4h} on positions 0 … 4h-1 whose first p entries are even
  values, whose next 2h entries are the odd values in pairs of sum 4h, and whose last 2h - p entries are the
  other even values; any order of the even values on both sides.

  With P the prefix sums, the distance of an even position from the odd part is `P p - P i` for i < p and
  `P (p + 2h + j + 1) - P (p + 2h)` for j < 2h - p.

  Main results:
  * `ts_even_cover`: every even sum above 2h(2h+1) is a run from the front into the odd part, from the odd
    part into the back, or from the front to the back.
  * `two_sided_unclipped`: `4h·S ≤ 4h·(h(3h+1) + h(2h+1) + p(2h-p)) + (sum of the distances) + 4h²`,
    that is `S ≤ (5/16 + D + m_L m_R) n² + O(n)`.
  * `ts_odd_cover`: every odd sum is below `q·4h`, or strictly between `(h-q')·4h` and `h·4h`, or is one of
    the runs listed in `oddF`, `oddG`, `oddL`, `oddR`.
  * `two_sided_cap` (Theorem 2 of the paper): for `q + q' ≤ h`,
    `S ≤ h(3h+1) + h(2h+1) + N_long - near(q) - far(q')`, with the two clipped terms as sums over the
    distances.  Divided by n² this is `5/16 + D + m_L m_R - ∫_0^a (Λ - 2s) - ∫_b^{1/4} (Λ - 2s)`.

  Not proved here: arrangements whose odd values are not contiguous or not in pairs of sum 4h; the closed
  form of CNT-76 for K equal steps; the pair (CAND-28).
-/
import OEUpper
import Layouts
import PairedSplitBounds
import EvenFirstInversionCap

set_option autoImplicit false

namespace E34TwoSided

open E34OE E34PairedSplit E34EvenFirst

/-! ## 1. Prefix sums of a two-sided arrangement -/

theorem sumTo_eq_zero (f : Nat → Nat) (N : Nat) (h : ∀ u, u < N → f u = 0) : sumTo f N = 0 := by
  have h1 : sumTo f N = sumTo (fun _ => 0) N := sumTo_ext _ _ N h
  rw [h1, sumTo_const, Nat.mul_zero]

theorem ts_par_O (h p : Nat) (π : Nat → Nat) (hF : ∀ i, i < p → π i % 2 = 0)
    (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1) :
    ∀ t, t ≤ 2 * h → rangeSum π 0 (p + t) % 2 = t % 2 := by
  intro t
  induction t with
  | zero => intro _; simpa using ef_pre_even_parity p π hF p (Nat.le_refl _)
  | succ t ih =>
    intro ht
    have e : p + (t + 1) = (p + t) + 1 := by omega
    rw [e, rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := hO (p + t) (by omega) (by omega)
    omega

theorem ts_par_G (h p : Nat) (π : Nat → Nat) (hF : ∀ i, i < p → π i % 2 = 0)
    (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0) :
    ∀ j, p + 2 * h + j ≤ 4 * h → rangeSum π 0 (p + 2 * h + j) % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := ts_par_O h p π hF hO (2 * h) (Nat.le_refl _)
    simp only [Nat.add_zero]
    omega
  | succ j ih =>
    intro hj
    have e : p + 2 * h + (j + 1) = (p + 2 * h + j) + 1 := by omega
    rw [e, rangeSum, Nat.zero_add]
    have h1 := ih (by omega)
    have h2 := hG (p + 2 * h + j) (by omega) (by omega)
    omega

/-- The prefix sum at the even positions of the odd part. -/
theorem ts_block (h p : Nat) (π : Nat → Nat)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h) (k : Nat) (hk : k ≤ h) :
    rangeSum π 0 (p + 2 * k) = rangeSum π 0 p + k * (4 * h) := by
  rw [rangeSum_add, Nat.zero_add, rangeSum_two_step π p (4 * h) h hpair k hk]

/-- The prefix sum at an odd position of the odd part lies strictly between two multiples of 4h. -/
theorem ts_odd_pos (h p : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) (hpm : p ≤ 2 * h)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h) (k : Nat) (hk : k < h) :
    rangeSum π 0 p + k * (4 * h) < rangeSum π 0 (p + 2 * k + 1) ∧
      rangeSum π 0 (p + 2 * k + 1) < rangeSum π 0 p + (k + 1) * (4 * h) := by
  have hb := ts_block h p π hpair k (by omega)
  have e : rangeSum π 0 (p + 2 * k + 1) = rangeSum π 0 (p + 2 * k) + π (p + 2 * k) := by
    rw [rangeSum, Nat.zero_add]
  have h1 := (hp.1 (p + 2 * k) (by omega)).1
  have h2 := (hp.1 (p + 2 * k + 1) (by omega)).1
  have h3 := hpair k hk
  have e2 : (k + 1) * (4 * h) = k * (4 * h) + 4 * h := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## 2. The even sums above 2h(2h+1) -/

/-- The number of t ≥ 0 with `t·4h + 2h < d`. -/
def cntLong (h d : Nat) : Nat := (d + 2 * h - 1) / (4 * h)

theorem cntLong_spec (h d t : Nat) (hh : 1 ≤ h) (ht : t * (4 * h) + 2 * h < d) : t < cntLong h d := by
  unfold cntLong
  have h1 : (t + 1) * (4 * h) ≤ d + 2 * h - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h1

theorem cntLong_mul (h d : Nat) : cntLong h d * (4 * h) ≤ d + 2 * h := by
  unfold cntLong
  have h1 := Nat.div_mul_le_self (d + 2 * h - 1) (4 * h)
  omega

/-- Runs from the front into the odd part. -/
def evenL1 (h p : Nat) (π : Nat → Nat) : List Nat :=
  (List.range p).flatMap fun i =>
    (List.range (cntLong h (rangeSum π 0 p - rangeSum π 0 i))).map fun t =>
      rangeSum π 0 (p + 2 * (h - t)) - rangeSum π 0 i

/-- Runs from the odd part into the back. -/
def evenL2 (h p : Nat) (π : Nat → Nat) : List Nat :=
  (List.range (2 * h - p)).flatMap fun j =>
    (List.range (cntLong h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)))).map fun k =>
      rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * k)

/-- Runs from the front to the back. -/
def evenL3 (h p : Nat) (π : Nat → Nat) : List Nat :=
  (List.range p).flatMap fun i =>
    (List.range (2 * h - p)).map fun j => rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 i

theorem ts_even_cover (h p : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) (hpm : p ≤ 2 * h)
    (hF : ∀ i, i < p → π i % 2 = 0) (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h)
    (s : Nat) (hs : s ∈ allConsecSums (4 * h) π) (hse : s % 2 = 0) (hgt : h * (4 * h) + 2 * h < s) :
    s ∈ evenL1 h p π ++ (evenL2 h p π ++ evenL3 h p π) := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (4 * h) π s hs
  have hseg := segSum_eq_sub π u (u + d) (by omega)
  generalize hv : u + d + 1 = v at hseg
  have hh : 1 ≤ h := by omega
  have htot := total_le (4 * h) π hp
  have eT : (4 * h) * (4 * h + 1) = 4 * (h * (4 * h)) + 4 * h := by grind
  have hbh := ts_block h p π hpair h (Nat.le_refl h)
  have hm1 := pre_mono π (p + 2 * h) (4 * h - (p + 2 * h))
  have e1 : p + 2 * h + (4 * h - (p + 2 * h)) = 4 * h := by omega
  rw [e1] at hm1
  simp only [List.mem_append]
  by_cases hup : u < p
  · have hPu : rangeSum π 0 u % 2 = 0 := ef_pre_even_parity p π hF u (by omega)
    have hmu := pre_mono π u (p - u)
    have eu : u + (p - u) = p := by omega
    rw [eu] at hmu
    by_cases hvp : v ≤ p
    · have hmv := pre_mono π v (p - v)
      have ev : v + (p - v) = p := by omega
      rw [ev] at hmv
      omega
    · by_cases hvb : v ≤ p + 2 * h
      · have hpar := ts_par_O h p π hF hO (v - p) (by omega)
        have ev : p + (v - p) = v := by omega
        rw [ev] at hpar
        have hr : (v - p) % 2 = 0 := by omega
        have hk : v = p + 2 * ((v - p) / 2) := by omega
        have hb := ts_block h p π hpair ((v - p) / 2) (by omega)
        rw [← hk] at hb
        have e3 : (v - p) / 2 * (4 * h) + (h - (v - p) / 2) * (4 * h) = h * (4 * h) := by
          rw [← Nat.add_mul]; congr 1; omega
        left
        simp only [evenL1, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨u, hup, h - (v - p) / 2, ?_, ?_⟩
        · apply cntLong_spec h _ _ hh
          omega
        · have e4 : h - (h - (v - p) / 2) = (v - p) / 2 := by omega
          rw [e4, ← hk]; omega
      · right; right
        simp only [evenL3, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨u, hup, v - (p + 2 * h) - 1, by omega, ?_⟩
        have e5 : p + 2 * h + (v - (p + 2 * h) - 1) + 1 = v := by omega
        rw [e5]; omega
  · by_cases hvb : v ≤ p + 2 * h
    · have hmu := pre_mono π p (u - p)
      have eu : p + (u - p) = u := by omega
      rw [eu] at hmu
      have hmv := pre_mono π v (p + 2 * h - v)
      have ev : v + (p + 2 * h - v) = p + 2 * h := by omega
      rw [ev] at hmv
      omega
    · by_cases hub : u ≤ p + 2 * h
      · have hparu := ts_par_O h p π hF hO (u - p) (by omega)
        have eu : p + (u - p) = u := by omega
        rw [eu] at hparu
        have hparv := ts_par_G h p π hF hO hG (v - (p + 2 * h)) (by omega)
        have ev : p + 2 * h + (v - (p + 2 * h)) = v := by omega
        rw [ev] at hparv
        have hr : (u - p) % 2 = 0 := by omega
        have hk : u = p + 2 * ((u - p) / 2) := by omega
        have hb := ts_block h p π hpair ((u - p) / 2) (by omega)
        rw [← hk] at hb
        have e5 : p + 2 * h + (v - (p + 2 * h) - 1) + 1 = v := by omega
        right; left
        simp only [evenL2, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨v - (p + 2 * h) - 1, by omega, (u - p) / 2, ?_, ?_⟩
        · rw [e5]
          apply cntLong_spec h _ _ hh
          omega
        · rw [e5, ← hk]; omega
      · have hmu := pre_mono π (p + 2 * h) (u - (p + 2 * h))
        have eu : p + 2 * h + (u - (p + 2 * h)) = u := by omega
        rw [eu] at hmu
        have hmv := pre_mono π v (4 * h - v)
        have ev : v + (4 * h - v) = 4 * h := by omega
        rw [ev] at hmv
        omega

theorem evenL1_len (h p : Nat) (π : Nat → Nat) : (evenL1 h p π).length =
    sumTo (fun i => cntLong h (rangeSum π 0 p - rangeSum π 0 i)) p := by
  simp only [evenL1, length_flatMap_range, List.length_map, List.length_range]

theorem evenL2_len (h p : Nat) (π : Nat → Nat) : (evenL2 h p π).length =
    sumTo (fun j => cntLong h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h))) (2 * h - p) := by
  simp only [evenL2, length_flatMap_range, List.length_map, List.length_range]

theorem evenL3_len (h p : Nat) (π : Nat → Nat) : (evenL3 h p π).length = p * (2 * h - p) := by
  simp only [evenL3, length_flatMap_range, List.length_map, List.length_range, sumTo_const]

/-- `4h·(|L1| + |L2|) ≤ (sum of the distances) + 2h·2h`. -/
theorem even_len_bound (h p : Nat) (π : Nat → Nat) (hpm : p ≤ 2 * h) :
    (4 * h) * ((evenL1 h p π).length + (evenL2 h p π).length) ≤
      sumTo (fun i => rangeSum π 0 p - rangeSum π 0 i) p +
        sumTo (fun j => rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)) (2 * h - p) +
        (2 * h) * (2 * h) := by
  rw [evenL1_len, evenL2_len, Nat.mul_add, ← sumTo_mul_left, ← sumTo_mul_left]
  have h1 := sumTo_le_of_le
    (fun i => 4 * h * cntLong h (rangeSum π 0 p - rangeSum π 0 i))
    (fun i => (rangeSum π 0 p - rangeSum π 0 i) + 2 * h) p
    (fun i _ => by have := cntLong_mul h (rangeSum π 0 p - rangeSum π 0 i); rw [Nat.mul_comm]; exact this)
  have h2 := sumTo_le_of_le
    (fun j => 4 * h * cntLong h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)))
    (fun j => (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)) + 2 * h) (2 * h - p)
    (fun j _ => by
      have := cntLong_mul h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h))
      rw [Nat.mul_comm]; exact this)
  rw [sumTo_add, sumTo_const] at h1 h2
  have e : p * (2 * h) + (2 * h - p) * (2 * h) = (2 * h) * (2 * h) := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-! ## 3. The odd-sum runs, and the cap without the clipped terms -/

theorem sumTo_mod_two_even : ∀ h, sumTo (fun t => t % 2) (2 * h) = h := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih =>
    have e : 2 * (h + 1) = 2 * h + 1 + 1 := by omega
    rw [e, sumTo, sumTo, ih]; omega

theorem ts_odd_runs (h p : Nat) (π : Nat → Nat) (hpm : p ≤ 2 * h)
    (hF : ∀ i, i < p → π i % 2 = 0) (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0) :
    (allConsecSums (4 * h) π).countP (fun s => s % 2 == 1) = (3 * h + 1) * h := by
  rw [oddRuns_master]
  have hz1 : cls π 1 (4 * h + 1) = h := by
    unfold cls
    have eSplit : 4 * h + 1 = (p + 2 * h) + (2 * h - p + 1) := by omega
    rw [eSplit, sumTo_split, sumTo_split]
    have hpart1 : sumTo (fun j => if rangeSum π 0 j % 2 = 1 then 1 else 0) p = 0 :=
      sumTo_eq_zero _ p (fun j hj => by
        have := ef_pre_even_parity p π hF j (by omega); simp [this])
    have hpart2 : sumTo (fun t => if rangeSum π 0 (p + t) % 2 = 1 then 1 else 0) (2 * h) = h := by
      have : sumTo (fun t => if rangeSum π 0 (p + t) % 2 = 1 then 1 else 0) (2 * h) =
          sumTo (fun t => t % 2) (2 * h) :=
        sumTo_ext _ _ (2 * h) (fun t ht => by
          have := ts_par_O h p π hF hO t (by omega)
          rw [this]
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h0 <;> simp [h0])
      rw [this, sumTo_mod_two_even]
    have hpart3 : sumTo (fun t => if rangeSum π 0 (p + 2 * h + t) % 2 = 1 then 1 else 0)
        (2 * h - p + 1) = 0 :=
      sumTo_eq_zero _ _ (fun j hj => by
        have := ts_par_G h p π hF hO hG j (by omega); simp [this])
    omega
  have hz0 := cls_sum π (4 * h + 1)
  have hz0_eq : cls π 0 (4 * h + 1) = 3 * h + 1 := by omega
  rw [hz0_eq, hz1]

/-- **The two-sided cap without the clipped terms**:
    `4h·S ≤ 4h·(h(3h+1) + h(2h+1) + p(2h-p)) + (sum of the distances) + 4h²`. -/
theorem two_sided_unclipped (h p : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) (hpm : p ≤ 2 * h)
    (hF : ∀ i, i < p → π i % 2 = 0) (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h) :
    (4 * h) * distinctSumCount (4 * h) π ≤
      (4 * h) * ((3 * h + 1) * h + (2 * (h * h) + h) + p * (2 * h - p)) +
        sumTo (fun i => rangeSum π 0 p - rangeSum π 0 i) p +
        sumTo (fun j => rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)) (2 * h - p) +
        (2 * h) * (2 * h) := by
  have hpos : ∀ i, i < 4 * h → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hB := three_bucket (4 * h) π hpos (h * (4 * h) + 2 * h)
    (evenL1 h p π ++ (evenL2 h p π ++ evenL3 h p π))
    (fun s hs hse hgt => ts_even_cover h p π hp hpm hF hO hG hpair s hs hse hgt)
  rw [ts_odd_runs h p π hpm hF hO hG, List.length_append, List.length_append, evenL3_len] at hB
  have hL := even_len_bound h p π hpm
  have ehalf : (h * (4 * h) + 2 * h) / 2 = 2 * (h * h) + h := by
    have e : h * (4 * h) = 2 * (2 * (h * h)) := by grind
    omega
  rw [ehalf] at hB
  generalize distinctSumCount (4 * h) π = S at hB ⊢
  generalize (evenL1 h p π).length = a at hB hL
  generalize (evenL2 h p π).length = b at hB hL
  have hmul := Nat.mul_le_mul_left (4 * h) hB
  have e2 : 4 * h * ((3 * h + 1) * h + (2 * (h * h) + h) + (a + (b + p * (2 * h - p)))) =
      4 * h * ((3 * h + 1) * h + (2 * (h * h) + h) + p * (2 * h - p)) + 4 * h * (a + b) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-! ## 4. Counting tools for the odd sums -/

theorem cover_bound (n : Nat) (π : Nat → Nat) (Ls : List Nat)
    (hcov : ∀ s, s ∈ allConsecSums n π → s ∈ Ls) : distinctSumCount n π ≤ Ls.length := by
  unfold distinctSumCount
  exact length_le_of_nodup_subset (nodup_eraseDups _) (fun x hx => hcov x (List.mem_eraseDups.mp hx))

theorem countP_range (f : Nat → Bool) : ∀ N,
    (List.range N).countP f = sumTo (fun k => if f k = true then 1 else 0) N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [sumTo, List.countP_cons, List.countP_nil]
    omega

/-- The number of k < N with `c + k + 1 ≤ q`. -/
theorem near_cnt (c q : Nat) : ∀ N,
    sumTo (fun k => if c + k + 1 ≤ q then 1 else 0) N = if N ≤ q - c then N else q - c := by
  intro N
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo, ih]
    split <;> split <;> split <;> omega

/-- The number of k < N with `h ≤ q' + f + k` and `c + k + 1 ≤ h`. -/
theorem far_cnt (h q' c f : Nat) : ∀ N,
    sumTo (fun k => if h ≤ q' + f + k ∧ c + k + 1 ≤ h then 1 else 0) N =
      (if N ≤ h - c then N else h - c) - (h - (q' + f)) := by
  intro N
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo, ih]
    split <;> split <;> split <;> omega

/-- ⌈d / 4h⌉ and ⌊d / 4h⌋. -/
def cdiv (h d : Nat) : Nat := (d + 4 * h - 1) / (4 * h)

def fdiv (h d : Nat) : Nat := d / (4 * h)

theorem cdiv_ge (h d : Nat) (hh : 1 ≤ h) : d ≤ cdiv h d * (4 * h) := by
  unfold cdiv
  have h1 := Nat.div_add_mod (d + 4 * h - 1) (4 * h)
  have h2 : (d + 4 * h - 1) % (4 * h) < 4 * h := Nat.mod_lt _ (by omega)
  have h3 : 4 * h * ((d + 4 * h - 1) / (4 * h)) = (d + 4 * h - 1) / (4 * h) * (4 * h) := Nat.mul_comm _ _
  omega

theorem fdiv_le (h d : Nat) : fdiv h d * (4 * h) ≤ d := Nat.div_mul_le_self d (4 * h)

theorem fdiv_le_cdiv (h d : Nat) (hh : 1 ≤ h) : fdiv h d ≤ cdiv h d := by
  unfold fdiv cdiv
  exact Nat.div_le_div_right (by omega)

/-- A run from an even position at distance d to the k-th odd position is kept in the cover unless it is
    certainly in the near window or certainly in the far window. -/
def keepB (h q q' c f k : Nat) : Bool :=
  decide (¬(c + k + 1 ≤ q) ∧ ¬(h ≤ q' + f + k ∧ c + k + 1 ≤ h))

/-- The far term of a distance: `(h - c) - (h - (q' + f))`, which is `min (h - c) (q' + f - c)`. -/
def farTerm (h q' c f : Nat) : Nat := (h - c) - (h - (q' + f))

theorem keep_count (h q q' c f : Nat) (hq : q + q' ≤ h) (hfc : f ≤ c) :
    ((List.range h).filter (keepB h q q' c f)).length + (q - c) + farTerm h q' c f ≤ h := by
  rw [← List.countP_eq_length_filter, countP_range]
  have hn := near_cnt c q h
  have hf := far_cnt h q' c f h
  have hpt := sumTo_le_of_le
    (fun k => (if keepB h q q' c f k = true then 1 else 0) +
      ((if c + k + 1 ≤ q then 1 else 0) + (if h ≤ q' + f + k ∧ c + k + 1 ≤ h then 1 else 0)))
    (fun _ => 1) h (fun k _ => by
      simp only [keepB, decide_eq_true_eq]
      split <;> split <;> split <;> omega)
  rw [sumTo_add, sumTo_add, sumTo_const, hn, hf] at hpt
  unfold farTerm
  split at hpt <;> split at hpt <;> omega

/-- The odd numbers below `q·4h`. -/
def T1 (h q : Nat) : List Nat := (List.range (2 * h * q)).map fun j => 2 * j + 1

/-- The odd numbers strictly between `(h - q')·4h` and `h·4h`. -/
def T2 (h q' : Nat) : List Nat := (List.range (2 * h * q')).map fun j => (h - q') * (4 * h) + 2 * j + 1

theorem mem_T1 (h q s : Nat) (hodd : s % 2 = 1) (hlt : s < q * (4 * h)) : s ∈ T1 h q := by
  simp only [T1, List.mem_map, List.mem_range]
  have e : q * (4 * h) = 2 * (2 * h * q) := by grind
  exact ⟨s / 2, by omega, by omega⟩

theorem mem_T2 (h q' s : Nat) (hq' : q' ≤ h) (hodd : s % 2 = 1) (hgt : (h - q') * (4 * h) < s)
    (hlt : s < h * (4 * h)) : s ∈ T2 h q' := by
  simp only [T2, List.mem_map, List.mem_range]
  have e1 : (h - q') * (4 * h) + q' * (4 * h) = h * (4 * h) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq']
  have e2 : q' * (4 * h) = 2 * (2 * h * q') := by grind
  have e3 : (h - q') * (4 * h) = 2 * ((h - q') * (2 * h)) := by grind
  exact ⟨(s - (h - q') * (4 * h)) / 2, by omega, by omega⟩

/-- A sum `d + x` with `x` strictly between `kk·4h` and `(kk+1)·4h` is in the near window, in the far
    window, or kept. -/
theorem tri_side (h q q' d x kk s : Nat) (hh : 1 ≤ h) (hq' : q' ≤ h) (hodd : s % 2 = 1)
    (hs : s = d + x) (hlo : kk * (4 * h) < x) (hhi : x < (kk + 1) * (4 * h)) :
    s ∈ T1 h q ∨ s ∈ T2 h q' ∨ keepB h q q' (cdiv h d) (fdiv h d) kk = true := by
  have hc := cdiv_ge h d hh
  have hf := fdiv_le h d
  by_cases hn : cdiv h d + kk + 1 ≤ q
  · left
    apply mem_T1 h q s hodd
    have h1 := Nat.mul_le_mul_right (4 * h) hn
    have e1 : (cdiv h d + kk + 1) * (4 * h) = cdiv h d * (4 * h) + (kk + 1) * (4 * h) := by
      rw [Nat.add_assoc, Nat.add_mul]
    omega
  · by_cases hfar : h ≤ q' + fdiv h d + kk ∧ cdiv h d + kk + 1 ≤ h
    · right; left
      apply mem_T2 h q' s hq' hodd
      · have h1 : (h - q') * (4 * h) ≤ (fdiv h d + kk) * (4 * h) :=
          Nat.mul_le_mul_right (4 * h) (by omega)
        have e1 : (fdiv h d + kk) * (4 * h) = fdiv h d * (4 * h) + kk * (4 * h) := Nat.add_mul _ _ _
        omega
      · have h1 := Nat.mul_le_mul_right (4 * h) hfar.2
        have e1 : (cdiv h d + kk + 1) * (4 * h) = cdiv h d * (4 * h) + (kk + 1) * (4 * h) := by
          rw [Nat.add_assoc, Nat.add_mul]
        omega
    · right; right
      unfold keepB
      exact decide_eq_true ⟨hn, hfar⟩

/-- A sum strictly between `g·4h` and `(g+1)·4h` with g < h is in the near window, in the far window,
    or has `q ≤ g` and `g + q' < h`. -/
theorem tri_block (h q q' g s : Nat) (hq' : q' ≤ h) (hodd : s % 2 = 1) (hg : g < h)
    (hlo : g * (4 * h) < s) (hhi : s < (g + 1) * (4 * h)) :
    s ∈ T1 h q ∨ s ∈ T2 h q' ∨ (q ≤ g ∧ g + q' < h) := by
  by_cases hn : g + 1 ≤ q
  · left
    apply mem_T1 h q s hodd
    have h1 := Nat.mul_le_mul_right (4 * h) hn
    omega
  · by_cases hfar : h ≤ q' + g
    · right; left
      apply mem_T2 h q' s hq' hodd
      · have h1 : (h - q') * (4 * h) ≤ g * (4 * h) := Nat.mul_le_mul_right (4 * h) (by omega)
        omega
      · have h1 : (g + 1) * (4 * h) ≤ h * (4 * h) := Nat.mul_le_mul_right (4 * h) (by omega)
        omega
    · right; right; omega

/-! ## 5. The odd sums outside the two windows -/

/-- Front positions against the odd positions. -/
def oddF (h p q q' : Nat) (π : Nat → Nat) : List Nat :=
  (List.range p).flatMap fun i =>
    ((List.range h).filter (keepB h q q' (cdiv h (rangeSum π 0 p - rangeSum π 0 i))
        (fdiv h (rangeSum π 0 p - rangeSum π 0 i)))).map fun k =>
      rangeSum π 0 (p + 2 * k + 1) - rangeSum π 0 i

/-- Back positions against the odd positions (the odd positions counted from the back). -/
def oddG (h p q q' : Nat) (π : Nat → Nat) : List Nat :=
  (List.range (2 * h - p)).flatMap fun j =>
    ((List.range h).filter (keepB h q q'
        (cdiv h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)))
        (fdiv h (rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h))))).map fun k =>
      rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * (h - 1 - k) + 1)

/-- Inside the odd part, the even position on the left: gap `q + t`. -/
def oddL (h p q q' : Nat) (π : Nat → Nat) : List Nat :=
  (List.range (h - q' - q)).flatMap fun t =>
    (List.range (h - (q + t))).map fun k' =>
      rangeSum π 0 (p + 2 * (k' + (q + t)) + 1) - rangeSum π 0 (p + 2 * k')

/-- Inside the odd part, the even position on the right: gap `q + 1 + t`. -/
def oddR (h p q q' : Nat) (π : Nat → Nat) : List Nat :=
  (List.range (h - q' - q)).flatMap fun t =>
    (List.range (h - (q + t))).map fun k =>
      rangeSum π 0 (p + 2 * (k + (q + 1 + t))) - rangeSum π 0 (p + 2 * k + 1)

theorem ts_odd_cover (h p q q' : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) (hpm : p ≤ 2 * h)
    (hF : ∀ i, i < p → π i % 2 = 0) (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h) (hq' : q' ≤ h)
    (s : Nat) (hs : s ∈ allConsecSums (4 * h) π) (hodd : s % 2 = 1) :
    s ∈ T1 h q ∨ s ∈ T2 h q' ∨ s ∈ oddF h p q q' π ∨ s ∈ oddG h p q q' π ∨
      s ∈ oddL h p q q' π ∨ s ∈ oddR h p q q' π := by
  obtain ⟨u, d, hu, hd, rfl⟩ := mem_all (4 * h) π s hs
  have hseg := segSum_eq_sub π u (u + d) (by omega)
  generalize hv : u + d + 1 = v at hseg
  have hh : 1 ≤ h := by omega
  -- the parity of the prefix sum at any position t ≤ 4h
  have hpar : ∀ t, t ≤ 4 * h → (rangeSum π 0 t % 2 = 1 ↔ (p < t ∧ t ≤ p + 2 * h ∧ (t - p) % 2 = 1)) := by
    intro t ht
    by_cases h1 : t ≤ p
    · have := ef_pre_even_parity p π hF t h1; omega
    · by_cases h2 : t ≤ p + 2 * h
      · have := ts_par_O h p π hF hO (t - p) (by omega)
        have e : p + (t - p) = t := by omega
        rw [e] at this; omega
      · have := ts_par_G h p π hF hO hG (t - (p + 2 * h)) (by omega)
        have e : p + 2 * h + (t - (p + 2 * h)) = t := by omega
        rw [e] at this; omega
  have hparu := hpar u (by omega)
  have hparv := hpar v (by omega)
  by_cases hPu : rangeSum π 0 u % 2 = 1
  · -- the odd position is u = p + 2k + 1
    obtain ⟨hu1, hu2, hu3⟩ := hparu.mp hPu
    have hk : u = p + 2 * ((u - p - 1) / 2) + 1 := by omega
    have hkh : (u - p - 1) / 2 < h := by omega
    obtain ⟨hlo, hhi⟩ := ts_odd_pos h p π hp hpm hpair ((u - p - 1) / 2) hkh
    rw [← hk] at hlo hhi
    have hPv : ¬(rangeSum π 0 v % 2 = 1) := by omega
    by_cases hvb : v ≤ p + 2 * h
    · -- v = p + 2k' in the odd part, to the right
      have hv3 : (v - p) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (v - p) with h0 | h0
        · exact h0
        · exact absurd (hparv.mpr ⟨by omega, hvb, h0⟩) hPv
      have hk' : v = p + 2 * ((v - p) / 2) := by omega
      have hb := ts_block h p π hpair ((v - p) / 2) (by omega)
      rw [← hk'] at hb
      have eg : (u - p - 1) / 2 * (4 * h) + ((v - p) / 2 - (u - p - 1) / 2) * (4 * h) =
          (v - p) / 2 * (4 * h) := by
        rw [← Nat.add_mul]; congr 1; omega
      have eg1 : ((v - p) / 2 - (u - p - 1) / 2 - 1 + 1) * (4 * h) =
          ((v - p) / 2 - (u - p - 1) / 2) * (4 * h) := by
        congr 1; omega
      have e1 : ((u - p - 1) / 2 + 1) * (4 * h) = (u - p - 1) / 2 * (4 * h) + 4 * h := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : ((v - p) / 2 - (u - p - 1) / 2 - 1 + 1) * (4 * h) =
          ((v - p) / 2 - (u - p - 1) / 2 - 1) * (4 * h) + 4 * h := by
        rw [Nat.add_mul, Nat.one_mul]
      rcases tri_block h q q' ((v - p) / 2 - (u - p - 1) / 2 - 1) (segSum π u (u + d)) hq' hodd
        (by omega) (by omega) (by omega) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · right; right; right; right; right
        simp only [oddR, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨(v - p) / 2 - (u - p - 1) / 2 - 1 - q, by omega, (u - p - 1) / 2, by omega, ?_⟩
        have e3 : p + 2 * ((u - p - 1) / 2 + (q + 1 + ((v - p) / 2 - (u - p - 1) / 2 - 1 - q))) = v := by
          omega
        rw [e3, ← hk]; omega
    · -- v in the back
      have hbh := ts_block h p π hpair h (Nat.le_refl h)
      have hmv := pre_mono π (p + 2 * h) (v - (p + 2 * h))
      have ev : p + 2 * h + (v - (p + 2 * h)) = v := by omega
      rw [ev] at hmv
      have e5 : p + 2 * h + (v - (p + 2 * h) - 1) + 1 = v := by omega
      have eg : (u - p - 1) / 2 * (4 * h) + (h - 1 - (u - p - 1) / 2 + 1) * (4 * h) = h * (4 * h) := by
        rw [← Nat.add_mul]; congr 1; omega
      have e1 : ((u - p - 1) / 2 + 1) * (4 * h) = (u - p - 1) / 2 * (4 * h) + 4 * h := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : (h - 1 - (u - p - 1) / 2 + 1) * (4 * h) =
          (h - 1 - (u - p - 1) / 2) * (4 * h) + 4 * h := by
        rw [Nat.add_mul, Nat.one_mul]
      rcases tri_side h q q' (rangeSum π 0 v - rangeSum π 0 (p + 2 * h))
        (rangeSum π 0 (p + 2 * h) - rangeSum π 0 u) (h - 1 - (u - p - 1) / 2) (segSum π u (u + d))
        hh hq' hodd (by omega) (by omega) (by omega) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · right; right; right; left
        simp only [oddG, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter]
        refine ⟨v - (p + 2 * h) - 1, by omega, h - 1 - (u - p - 1) / 2, ⟨by omega, ?_⟩, ?_⟩
        · rw [e5]; exact h1
        · have e6 : p + 2 * (h - 1 - (h - 1 - (u - p - 1) / 2)) + 1 = u := by omega
          rw [e5, e6]; omega
  · -- the odd position is v = p + 2k + 1
    have hPv : rangeSum π 0 v % 2 = 1 := by omega
    obtain ⟨hv1, hv2, hv3⟩ := hparv.mp hPv
    have hk : v = p + 2 * ((v - p - 1) / 2) + 1 := by omega
    have hkh : (v - p - 1) / 2 < h := by omega
    obtain ⟨hlo, hhi⟩ := ts_odd_pos h p π hp hpm hpair ((v - p - 1) / 2) hkh
    rw [← hk] at hlo hhi
    have e1 : ((v - p - 1) / 2 + 1) * (4 * h) = (v - p - 1) / 2 * (4 * h) + 4 * h := by
      rw [Nat.add_mul, Nat.one_mul]
    by_cases hup : u < p
    · -- u in the front
      have hmu := pre_mono π u (p - u)
      have eu : u + (p - u) = p := by omega
      rw [eu] at hmu
      rcases tri_side h q q' (rangeSum π 0 p - rangeSum π 0 u)
        (rangeSum π 0 v - rangeSum π 0 p) ((v - p - 1) / 2) (segSum π u (u + d))
        hh hq' hodd (by omega) (by omega) (by omega) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · right; right; left
        simp only [oddF, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter]
        refine ⟨u, hup, (v - p - 1) / 2, ⟨hkh, h1⟩, ?_⟩
        rw [← hk]; omega
    · -- u = p + 2k' in the odd part, to the left
      have hu3 : (u - p) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (u - p) with h0 | h0
        · exact h0
        · exact absurd (hparu.mpr ⟨by omega, by omega, h0⟩) hPu
      have hk' : u = p + 2 * ((u - p) / 2) := by omega
      have hb := ts_block h p π hpair ((u - p) / 2) (by omega)
      rw [← hk'] at hb
      have eg : (u - p) / 2 * (4 * h) + ((v - p - 1) / 2 - (u - p) / 2) * (4 * h) =
          (v - p - 1) / 2 * (4 * h) := by
        rw [← Nat.add_mul]; congr 1; omega
      have e2 : ((v - p - 1) / 2 - (u - p) / 2 + 1) * (4 * h) =
          ((v - p - 1) / 2 - (u - p) / 2) * (4 * h) + 4 * h := by
        rw [Nat.add_mul, Nat.one_mul]
      rcases tri_block h q q' ((v - p - 1) / 2 - (u - p) / 2) (segSum π u (u + d)) hq' hodd
        (by omega) (by omega) (by omega) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · right; right; right; right; left
        simp only [oddL, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨(v - p - 1) / 2 - (u - p) / 2 - q, by omega, (u - p) / 2, by omega, ?_⟩
        have e3 : p + 2 * ((u - p) / 2 + (q + ((v - p - 1) / 2 - (u - p) / 2 - q))) + 1 = v := by omega
        rw [e3, ← hk']; omega

/-! ## 6. Lengths of the covers, and the cap with both clipped terms -/

/-- The distance of the front position i from the odd part. -/
def distF (p : Nat) (π : Nat → Nat) (i : Nat) : Nat := rangeSum π 0 p - rangeSum π 0 i

/-- The distance of the back position j + 1 from the odd part. -/
def distG (h p : Nat) (π : Nat → Nat) (j : Nat) : Nat :=
  rangeSum π 0 (p + 2 * h + j + 1) - rangeSum π 0 (p + 2 * h)

theorem T1_len (h q : Nat) : (T1 h q).length = 2 * h * q := by simp [T1]

theorem T2_len (h q' : Nat) : (T2 h q').length = 2 * h * q' := by simp [T2]

theorem oddL_len (h p q q' : Nat) (π : Nat → Nat) :
    (oddL h p q q' π).length = sumTo (fun t => h - (q + t)) (h - q' - q) := by
  simp only [oddL, length_flatMap_range, List.length_map, List.length_range]

theorem oddR_len (h p q q' : Nat) (π : Nat → Nat) :
    (oddR h p q q' π).length = sumTo (fun t => h - (q + t)) (h - q' - q) := by
  simp only [oddR, length_flatMap_range, List.length_map, List.length_range]

/-- The gaps outside both windows: `∑_{t < h-q'-q} (h - q - t) + triSum q' = triSum (h - q)`. -/
theorem gap_sum (h q q' : Nat) (hq : q + q' ≤ h) :
    sumTo (fun t => h - (q + t)) (h - q' - q) + triSum q' = triSum (h - q) := by
  have key : sumTo (fun a => h - q - a) (h - q' - q + q') =
      sumTo (fun a => h - q - a) (h - q' - q) + sumTo (fun t => h - q - (h - q' - q + t)) q' :=
    sumTo_split _ _ _
  have e : h - q' - q + q' = h - q := by omega
  rw [e] at key
  have h1 : sumTo (fun a => h - q - a) (h - q' - q) = sumTo (fun t => h - (q + t)) (h - q' - q) :=
    sumTo_ext _ _ _ (fun a _ => by omega)
  have h2 : sumTo (fun t => h - q - (h - q' - q + t)) q' = sumTo (fun a => q' - a) q' :=
    sumTo_ext _ _ _ (fun t ht => by omega)
  unfold triSum
  rw [key, h1, h2]

theorem gap_arith (h q : Nat) (hq : q ≤ h) :
    2 * h * q + (h - q) * (h - q + 1) + q = h * h + h + q * q := by
  obtain ⟨a, rfl⟩ : ∃ a, h = a + q := ⟨h - q, by omega⟩
  have e : a + q - q = a := by omega
  rw [e]; grind

theorem oddF_bound (h p q q' : Nat) (π : Nat → Nat) (hh : 1 ≤ h) (hq : q + q' ≤ h) :
    (oddF h p q q' π).length + sumTo (fun i => q - cdiv h (distF p π i)) p +
      sumTo (fun i => farTerm h q' (cdiv h (distF p π i)) (fdiv h (distF p π i))) p ≤ p * h := by
  have hlen : (oddF h p q q' π).length = sumTo (fun i => ((List.range h).filter
      (keepB h q q' (cdiv h (distF p π i)) (fdiv h (distF p π i)))).length) p := by
    simp only [oddF, distF, length_flatMap_range, List.length_map]
  rw [hlen, ← sumTo_add, ← sumTo_add]
  refine Nat.le_trans (sumTo_le_of_le _ (fun _ => h) p (fun i _ => ?_)) (by rw [sumTo_const]; exact Nat.le_refl _)
  exact keep_count h q q' _ _ hq (fdiv_le_cdiv h _ hh)

theorem oddG_bound (h p q q' : Nat) (π : Nat → Nat) (hh : 1 ≤ h) (hq : q + q' ≤ h) :
    (oddG h p q q' π).length + sumTo (fun j => q - cdiv h (distG h p π j)) (2 * h - p) +
      sumTo (fun j => farTerm h q' (cdiv h (distG h p π j)) (fdiv h (distG h p π j))) (2 * h - p) ≤
        (2 * h - p) * h := by
  have hlen : (oddG h p q q' π).length = sumTo (fun j => ((List.range h).filter
      (keepB h q q' (cdiv h (distG h p π j)) (fdiv h (distG h p π j)))).length) (2 * h - p) := by
    simp only [oddG, distG, length_flatMap_range, List.length_map]
  rw [hlen, ← sumTo_add, ← sumTo_add]
  refine Nat.le_trans (sumTo_le_of_le _ (fun _ => h) (2 * h - p) (fun j _ => ?_))
    (by rw [sumTo_const]; exact Nat.le_refl _)
  exact keep_count h q q' _ _ hq (fdiv_le_cdiv h _ hh)

/-- **Theorem 2 of `synthesis/two_sided_cap.tex` (CNT-77).**  For n = 4h, even values on both sides of a
    paired odd part in any order, and q + q' ≤ h:
    `S + ∑(q - c) + ∑ far + q + q'(q'+1) ≤ h(3h+1) + h(2h+1) + N_long + q² + 2hq'`,
    the sums over the 2h distances d of the even positions, c = ⌈d/4h⌉, f = ⌊d/4h⌋,
    far = (h - c) - (h - (q' + f)), N_long = ∑ ⌊(d + 2h - 1)/4h⌋ + p(2h - p).
    That is `S ≤ h(3h+1) + h(2h+1) + N_long - near(q) - far(q')`. -/
theorem two_sided_cap (h p q q' : Nat) (π : Nat → Nat) (hp : IsPerm (4 * h) π) (hpm : p ≤ 2 * h)
    (hF : ∀ i, i < p → π i % 2 = 0) (hO : ∀ i, p ≤ i → i < p + 2 * h → π i % 2 = 1)
    (hG : ∀ i, p + 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpair : ∀ k, k < h → π (p + 2 * k) + π (p + 2 * k + 1) = 4 * h) (hq : q + q' ≤ h) :
    distinctSumCount (4 * h) π +
        (sumTo (fun i => q - cdiv h (distF p π i)) p +
          sumTo (fun j => q - cdiv h (distG h p π j)) (2 * h - p)) +
        (sumTo (fun i => farTerm h q' (cdiv h (distF p π i)) (fdiv h (distF p π i))) p +
          sumTo (fun j => farTerm h q' (cdiv h (distG h p π j)) (fdiv h (distG h p π j))) (2 * h - p)) +
        q + q' * (q' + 1) ≤
      (3 * h + 1) * h + (2 * (h * h) + h) +
        (sumTo (fun i => cntLong h (distF p π i)) p +
          sumTo (fun j => cntLong h (distG h p π j)) (2 * h - p) + p * (2 * h - p)) +
        q * q + 2 * h * q' := by
  by_cases hz : h = 0
  · subst hz
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hq0' : q' = 0 := by omega
    subst hp0 hq0 hq0'
    simp [distinctSumCount, allConsecSums, sumTo]
  · have hh : 1 ≤ h := by omega
    have hpos : ∀ i, i < 4 * h → 1 ≤ π i := fun i hi => (hp.1 i hi).1
    have hcov := cover_bound (4 * h) π
      (T1 h q ++ (T2 h q' ++ (oddF h p q q' π ++ (oddG h p q q' π ++ (oddL h p q q' π ++
        (oddR h p q q' π ++ (evensUpTo (h * (4 * h) + 2 * h) ++
          (evenL1 h p π ++ (evenL2 h p π ++ evenL3 h p π)))))))))
      (fun s hs => by
        simp only [List.mem_append]
        rcases Nat.mod_two_eq_zero_or_one s with he | ho
        · by_cases hle : s ≤ h * (4 * h) + 2 * h
          · have hb := (sum_bounds (4 * h) π hpos s hs).1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_evensUpTo _ s hb hle he)))))))
          · have hc := ts_even_cover h p π hp hpm hF hO hG hpair s hs he (by omega)
            simp only [List.mem_append] at hc
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))
        · rcases ts_odd_cover h p q q' π hp hpm hF hO hG hpair (by omega) s hs ho with
            h1 | h1 | h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
    simp only [List.length_append, T1_len, T2_len, oddL_len, oddR_len, evenL1_len, evenL2_len,
      evenL3_len] at hcov
    have hTev : (evensUpTo (h * (4 * h) + 2 * h)).length = 2 * (h * h) + h := by
      have e : h * (4 * h) = 2 * (2 * (h * h)) := by grind
      simp only [evensUpTo, List.length_map, List.length_range]; omega
    rw [hTev] at hcov
    have hFb := oddF_bound h p q q' π hh hq
    have hGb := oddG_bound h p q q' π hh hq
    have hgap := gap_sum h q q' hq
    have ht1 := two_mul_triSum q'
    have ht2 := two_mul_triSum (h - q)
    have hga := gap_arith h q (by omega)
    have epg : p * h + (2 * h - p) * h = (2 * h) * h := by rw [← Nat.add_mul]; congr 1; omega
    have e2h : (2 * h) * h = 2 * (h * h) := Nat.mul_assoc 2 h h
    have eO : (3 * h + 1) * h = 3 * (h * h) + h := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    simp only [distF, distG] at hFb hGb ⊢
    omega

end E34TwoSided

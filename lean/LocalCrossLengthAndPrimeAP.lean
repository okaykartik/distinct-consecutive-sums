import CrossLengthOddCollisions

/-!
# Local Detrended Cross-Length Superadditivity, Permutation-vs-Sidon Boundary Rigidity, & All-Slope `primeAP(p, d)` Analysis

Pure Init-only Core Lean 4 (`v4.37.0`) formalization building directly on `CrossLengthOddCollisions`
(`E34CrossLen`), `E34OE.IsPerm`, `E34OddFlat.oddPrefix`, `E34OddFlat.totalColl`, `E34OddFlat.collMod`,
and `E34OddFlat.distinctDiffCount`
(ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`, ZERO `AnalyticBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Mathematical Overview

1. **Section 1 — Disjoint Sub-Interval Superadditivity (`INT-SEQ`, `ODD-ALL`):**
   - `totalColl_disjoint_windows_superadditive`, `sameLenColl_disjoint_windows_superadditive`,
     `even_odd_coll_disjoint_windows_superadditive`:
     Exact superadditivity of `totalColl`, `sameLenColl`, `collMod m`, `oddColl`, and
     `sameLenColl + crossStep2` across arbitrary pairwise-disjoint index windows
     `[a_b, a_b + W_b] ⊆ [0, n]`.

2. **Section 2 — Arbitrary-Slope Local Detrended Quotient-Moment & Adaptive Multi-Window Floors (`INT-SEQ`, `ODD-ALL`):**
   - `slopeCrossStep2_eq_iff_rem_quot`, `slope_crossStep2_quotient_floors`:
     Generalizes `CrossLengthOddCollisions` Section 2 from global slope `n + 2` (`M = 2(n + 2)`)
     to arbitrary local slope `T ≥ 1` (`M = 2 T`), and introduces the positive-clipped per-length
     quotient floor `slopeCrossStep2QuotPolyPos` preventing high-length negative kurtosis from
     cancelling short-length collisions.
   - `slope_crossStep2At_exact_of_osc_lt_M` & `slope_crossStep2_exact_of_diam_lt_M`:
     Proves exactness (`slopeCrossStep2QuotPolyAt T n P L = 2 * |U_L ∩ U_{L+2}|`) at any single
     length `L` whose `(L, L + 2)` detrended oscillation is `< 2 T`, and globally on any window
     with slope-`T` detrended diameter `< 2 T`.
   - `adaptive_multi_window_odd_ceiling`, `idPerm_adaptive_window_diam_lt_M`, &
     `idPerm_two_window_restores_exact_quotPoly`:
     Multi-window adaptive-slope cross-length collision floor & `ODD-ALL` ceiling, plus constructive
     proof that `idPerm` (whose global `crossStep2QuotPoly` at `n = 12` was `-42 < 0`) becomes
     exact (`diam_b < 2 T_b`, positive floor `+2 > 0`) already on `B = 2` adaptive windows, and on
     every `[a, a + W]` satisfying `W² < 16 a + 8 W + 16`.

3. **Section 3 — Genuine Permutation Step-Boundedness vs Odd-Gap Sidon Sets (`ODD-ALL` vs `SIDON`):**
   - `oddPrefix_len1_complete_cover`, `oddPrefix_len1_len3_inter_ge_of_small_triples`, &
     `oddPrefix_len_sum_sharp_bounds`:
     Complete surjectivity of `U₁` onto `{3, 5, …, 2n + 1}`, automatic `(1, L)` cross-length
     collision criterion for small odd runs, and sharp `[L(L + 2), L(2n + 2 - L)]` sum envelope.
   - `oddPrefix_boundary_lengths_exact_quotPoly` & `sidon_breaks_len1_len3_quotPoly_rigidity`:
     Zero-`diam` exactness `crossStep2QuotPolyAt = 2 * |U_L ∩ U_{L+2}|` (`d ∈ {-1, 0, 1}`) at all
     three universal boundary pairs `L ∈ {1, n - 3, n - 2}` for EVERY `IsPerm n π`, contrasted
     against the explicit odd-gap Sidon sequence `oddGapSidon4` (`totalColl = 0`, all gaps odd `≥ 3`,
     `crossStep2QuotPolyAt = -180 < 0`).

4. **Section 4 — Dirichlet Approximation, `FAM-70` Complete `p ≤ 19` Perfection IFF, & All-Slope `primeAP(p, d)` Collision Growth (`ODD-DESIGN`):**
   - `dirichlet_mod_approx` & `primeAP_dirichlet_scale_ceiling`:
     Init-only Core Lean 4 proof of Dirichlet's modular pigeonhole theorem (`1 ≤ q ≤ Q`, `r * Q < p`)
     and unconditional scale-`Q` `primeAP(p, d)` drift & `< 1/2` quantitative bound.
   - `primeAP_len_mod2p_injective` & `primeAP_len1_len3_outside_q3_band`:
     Per-length mod-`2p` injectivity and universal `(L = 1, L' = 3)` linear floor
     `min((3d)%p, p - (3d)%p) ≤ 3 * |U₁ ∩ U₃| + 5`.
   - `primeAP_no_perfect_ge_23` & `primeAP_perfect_iff_le_19`:
     For EVERY prime `p ≥ 23` and EVERY `1 ≤ d < p`, `1 ≤ crossStep2 ≤ totalColl`; across ALL primes
     `p`, a zero-collision `primeAP p d` exists IF AND ONLY IF `p ∈ {2, 3, 5, 7, 11, 13, 17, 19}`.
   - `primeAP_all_slopes_coll_growth` & `primeAP_min_coll_tends_to_infinity`:
     Pinching the `(1, 3)` linear floor against `q = 3` Dirichlet `q`-block stability proves an
     unconditional all-slope `Ω(p^{1/4})` collision lower bound (`min_{1 ≤ d < p} totalColl(p, d) → ∞`).
-/

set_option autoImplicit false

namespace E34LocalCrossLen

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34SlidingFejer
open E34OddLift
open E34LocalFejer
open E34JointDesign
open E34Epanechnikov
open E34OddParity2x2
open E34CrossLen

/-! ## Section 0: Core Sum, List, and Multiplicity-Excess Helpers -/

private theorem nodup_filter_bool {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact nodup_filter_bool p xs hxs
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter_bool p xs hxs⟩
      intro hm; exact hx (List.mem_filter.mp hm).1

private theorem countP_mem_pos {α : Type} [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    a ∈ L ↔ 0 < L.countP (· == a) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, List.countP_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbf : (x == a) = false := by
        cases hc : (x == a)
        · rfl
        · exact False.elim (hxa (beq_iff_eq.mp hc))
      rw [hbf]
      have hne : a ≠ x := fun h => hxa h.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hne, false_or, Nat.add_zero]
      exact ih

private theorem contains_iff_mem_local {α : Type} [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    L.contains a = true ↔ a ∈ L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mp h2)),
           fun h => h.elim Or.inl (fun h2 => Or.inr (ih.mpr h2))⟩

private theorem list_sum_map_add_nat {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_add_nat f g xs]
    omega

private theorem list_sum_map_le_nat {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (list_sum_map_le_nat f g xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_sum_map_const_nat {α : Type} (c : Nat) : ∀ (L : List α),
    (L.map fun _ => c).sum = L.length * c
  | [] => by simp
  | _ :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_map_const_nat c xs,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem sumN_list_sum_swap {α : Type} (D : List α) (B : Nat) (F : Nat → α → Nat) :
    sumN B (fun b => (D.map fun s => F b s).sum) =
      (D.map fun s => sumN B (fun b => F b s)).sum := by
  induction B with
  | zero =>
    simp only [sumN]
    have h0 : (D.map fun _ => (0 : Nat)).sum = 0 := by
      rw [list_sum_map_const_nat]; simp
    exact h0.symm
  | succ B ih =>
    simp only [sumN, ih]
    rw [← list_sum_map_add_nat]

private theorem sumN_swap_nat (A B : Nat) (F : Nat → Nat → Nat) :
    sumN A (fun a => sumN B (fun b => F a b)) =
      sumN B (fun b => sumN A (fun a => F a b)) := by
  induction A with
  | zero =>
    simp only [sumN]
    have h0 : ∀ m, sumN m (fun _ => 0) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [sumN, ihm]
    exact (h0 B).symm
  | succ A ih =>
    simp only [sumN, ih, ← sumN_add]

private theorem sum_countP_over_nodup {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (hnd : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    (D.map fun d => L.countP (· == d)).sum = L.length := by
  induction L with
  | nil =>
    have h0 : (D.map fun d => ([] : List α).countP (· == d)).sum = (D.map fun _ => 0).sum := by
      congr 1
    rw [h0, list_sum_map_const_nat]; simp
  | cons x xs ih =>
    have hx : x ∈ D := hcov x List.mem_cons_self
    have hstep : (D.map fun d => (x :: xs).countP (· == d)).sum =
        (D.map fun d => (if x == d then 1 else 0) + xs.countP (· == d)).sum := by
      congr 1; apply List.map_congr_left; intro d _
      simp only [List.countP_cons]; cases (x == d) <;> omega
    rw [hstep, list_sum_map_add_nat, ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
    have hdelta : ∀ (K : List α), K.Nodup →
        (K.map fun d => if x == d then 1 else 0).sum = if x ∈ K then 1 else 0 := by
      intro K hK; induction K with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hK
        simp only [List.map_cons, List.sum_cons, iha has]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hbf : (x == a) = false := by
            cases hc : (x == a)
            · rfl
            · exact False.elim (hxa (beq_iff_eq.mp hc))
          have hmem : (x ∈ a :: as) ↔ x ∈ as := by simp [hxa]
          rw [hbf]; simp [hmem]
    rw [hdelta D hnd]; simp [hx]; omega

private theorem list_excess_eq_sum_over_cover {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (hndD : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    L.length - L.eraseDups.length =
      (D.map fun d => L.countP (· == d) - 1).sum := by
  have hL := sum_countP_over_nodup D L hndD hcov
  have hndE : L.eraseDups.Nodup := E34TwoAxis.eraseDups_nodup L
  have hcovE : ∀ x ∈ L.eraseDups, x ∈ D :=
    fun x hx => hcov x ((E34TwoAxis.mem_eraseDups_iff L x).mp hx)
  have hE := sum_countP_over_nodup D L.eraseDups hndD hcovE
  have hE_ind : ∀ d, L.eraseDups.countP (· == d) = if L.eraseDups.contains d then 1 else 0 := by
    intro d
    have hgo : ∀ (K : List α), K.Nodup → K.countP (· == d) = if K.contains d then 1 else 0 := by
      intro K hK; induction K with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hK
        simp only [List.countP_cons, iha has]
        by_cases had : a = d
        · subst had
          have h1 : (a :: as).contains a = true := (contains_iff_mem_local _ a).mpr List.mem_cons_self
          have h2 : as.contains a = false := by
            cases hc : as.contains a
            · rfl
            · exact False.elim (ha ((contains_iff_mem_local as a).mp hc))
          rw [h1, h2]; simp
        · have hbf : (a == d) = false := by
            cases hc : (a == d)
            · rfl
            · exact False.elim (had (beq_iff_eq.mp hc))
          have hsame : (a :: as).contains d = as.contains d := by
            cases hc : as.contains d
            · cases h2 : (a :: as).contains d
              · rfl
              · exfalso
                rcases List.mem_cons.mp ((contains_iff_mem_local _ d).mp h2) with rfl | hm
                · exact had rfl
                · have := (contains_iff_mem_local as d).mpr hm
                  rw [hc] at this; exact Bool.false_ne_true this
            · exact (contains_iff_mem_local _ d).mpr
                (List.mem_cons_of_mem a ((contains_iff_mem_local as d).mp hc))
          rw [hbf, hsame]; simp
    exact hgo L.eraseDups hndE
  have hsplit : (D.map fun d => L.countP (· == d) - 1).sum +
      (D.map fun d => L.eraseDups.countP (· == d)).sum =
      (D.map fun d => L.countP (· == d)).sum := by
    rw [← list_sum_map_add_nat]
    congr 1; apply List.map_congr_left; intro d _
    rw [hE_ind d]
    cases hc : L.eraseDups.contains d
    · have hnot : d ∉ L := fun hm => by
        have hc' := (contains_iff_mem_local _ d).mpr ((E34TwoAxis.mem_eraseDups_iff L d).mpr hm)
        rw [hc] at hc'; exact Bool.false_ne_true hc'
      have h0 : L.countP (· == d) = 0 := by
        by_cases h : L.countP (· == d) = 0
        · exact h
        · exact absurd ((countP_mem_pos L d).mpr (by omega)) hnot
      simp [h0]
    · have hm : d ∈ L := (E34TwoAxis.mem_eraseDups_iff L d).mp ((contains_iff_mem_local _ d).mp hc)
      have hpos := (countP_mem_pos L d).mp hm
      simp; omega
  omega

/-- Pointwise excess superadditivity: if `∑_{b < B} m_b ≤ M`, then `∑_{b < B} (m_b - 1) ≤ M - 1`
    in `Nat` (truncated subtraction `0 - 1 = 0`). -/
private theorem nat_excess_superadditive (B : Nat) (m : Nat → Nat) :
    ∀ M : Nat, sumN B m ≤ M → sumN B (fun b => m b - 1) ≤ M - 1 := by
  induction B with
  | zero => intro M _; simp [sumN]
  | succ B ih =>
    intro M hle
    simp only [sumN] at hle ⊢
    by_cases hmB : m B = 0
    · rw [hmB] at hle ⊢
      simpa using ih M (by omega)
    · have h1 := ih (M - m B) (by omega)
      omega

/-- Master list-collision superadditivity: whenever `∑_{b < B} countP(L_b, s) ≤ countP(L_big, s)`
    for every `s`, list collision excesses `|L_b| - |L_b.eraseDups|` sum to at most
    `|L_big| - |L_big.eraseDups|`. -/
private theorem list_coll_superadditive_of_countP_le {α : Type} [BEq α] [LawfulBEq α]
    (B : Nat) (Lb : Nat → List α) (Lbig : List α)
    (hcnt : ∀ s : α, sumN B (fun b => (Lb b).countP (· == s)) ≤ Lbig.countP (· == s)) :
    sumN B (fun b => (Lb b).length - (Lb b).eraseDups.length) ≤
      Lbig.length - Lbig.eraseDups.length := by
  let D := Lbig.eraseDups
  have hndD : D.Nodup := E34TwoAxis.eraseDups_nodup Lbig
  have hcovBig : ∀ x ∈ Lbig, x ∈ D := fun x hx => (E34TwoAxis.mem_eraseDups_iff Lbig x).mpr hx
  have hcovB : ∀ b, b < B → ∀ x ∈ Lb b, x ∈ D := by
    intro b hb x hx
    have hpos : 0 < (Lb b).countP (· == x) := (countP_mem_pos (Lb b) x).mp hx
    have hge : ∀ k, b < k → (Lb b).countP (· == x) ≤ sumN k (fun t => (Lb t).countP (· == x)) := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ihk =>
        intro hlt; simp only [sumN]
        by_cases hbk : b = k
        · subst hbk; omega
        · have := ihk (by omega); omega
    have hbig_pos : 0 < Lbig.countP (· == x) := by
      have h1 := hge B hb
      have h2 := hcnt x
      omega
    exact hcovBig x ((countP_mem_pos Lbig x).mpr hbig_pos)
  have hLHS : sumN B (fun b => (Lb b).length - (Lb b).eraseDups.length) =
      (D.map fun s => sumN B (fun b => (Lb b).countP (· == s) - 1)).sum := by
    rw [← sumN_list_sum_swap]
    apply sumN_congr; intro b hb
    exact list_excess_eq_sum_over_cover D (Lb b) hndD (hcovB b hb)
  rw [hLHS, list_excess_eq_sum_over_cover D Lbig hndD hcovBig]
  apply list_sum_map_le_nat; intro s _
  exact nat_excess_superadditive B (fun b => (Lb b).countP (· == s)) (Lbig.countP (· == s)) (hcnt s)

private theorem filter_countP_eq {α : Type} [BEq α] [LawfulBEq α]
    (pred : α → Bool) (K : List α) (s : α) :
    (K.filter pred).countP (· == s) = if pred s then K.countP (· == s) else 0 := by
  induction K with
  | nil => cases pred s <;> rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    by_cases hxs : x = s
    · subst hxs
      cases hps : pred x <;> simp [hps, ih]
    · have hbf : (x == s) = false := by
        cases hc : (x == s)
        · rfl
        · exact False.elim (hxs (beq_iff_eq.mp hc))
      cases pred x <;> simp [hbf, ih]

/-! ## Section 1: Disjoint Sub-Interval Superadditivity (`INT-SEQ`, `ODD-ALL`) -/

/-- Index-shifted prefix sequence `P_a(k) := P(a + k)` representing a local sub-interval `[a, a + W]`. -/
def shiftSeq (P : Nat → Int) (a : Nat) (k : Nat) : Int :=
  P (a + k)

/-- Ordered pairwise-disjoint sub-intervals `[a_b, a_b + W_b] ⊆ [0, n]` for `0 ≤ b < B`. -/
def DisjointWindows (n B : Nat) (a W : Nat → Nat) : Prop :=
  (∀ b, b + 1 < B → a b + W b ≤ a (b + 1)) ∧
  (∀ b, b < B → a b + W b ≤ n)

private theorem disjointWindows_lt_le {n B : Nat} {a W : Nat → Nat}
    (hdw : DisjointWindows n B a W) :
    ∀ b1 b2, b1 < b2 → b2 < B → a b1 + W b1 ≤ a b2 := by
  intro b1 b2
  induction b2 with
  | zero => intro h; omega
  | succ b2 ih =>
    intro hlt hltB
    have hstep := hdw.1 b2 hltB
    by_cases heq : b1 = b2
    · subst heq; exact hstep
    · have hprev := ih (by omega) (by omega)
      omega

private theorem map_countP_eq_filter_len {α β : Type} [BEq β] (g : α → β) (s : β) :
    ∀ (I : List α), (I.map g).countP (· == s) = (I.filter fun x => g x == s).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.countP_cons, List.filter_cons, map_countP_eq_filter_len g s xs]
    cases (g x == s) <;> simp <;> omega

private theorem nodup_subset_map_countP_le {β : Type} [BEq β]
    (I J : List Nat) (hnd : I.Nodup) (hsub : ∀ x ∈ I, x ∈ J) (g : Nat → β) (s : β) :
    (I.map g).countP (· == s) ≤ (J.map g).countP (· == s) := by
  rw [map_countP_eq_filter_len, map_countP_eq_filter_len]
  apply E34TwoAxis.nodup_length_le_of_subset
  · exact nodup_filter_bool _ I hnd
  · intro x hx
    have ⟨hm, hp⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hsub x hm, hp⟩

/-- Per-length and all-lengths multiplicity superadditivity over `DisjointWindows n B a W`. -/
theorem disjointWindows_countP_le (n B : Nat) (a W : Nat → Nat)
    (hdw : DisjointWindows n B a W) (P : Nat → Int) :
    (∀ L, 1 ≤ L → ∀ s : Int,
      sumN B (fun b => (lenDiffs (W b) (shiftSeq P (a b)) L).countP (· == s)) ≤
        (lenDiffs n P L).countP (· == s)) ∧
    (∀ s : Int,
      sumN B (fun b => (allDiffs (W b) (shiftSeq P (a b))).countP (· == s)) ≤
        (allDiffs n P).countP (· == s)) := by
  have hPerL : ∀ L, 1 ≤ L → ∀ s : Int,
      sumN B (fun b => (lenDiffs (W b) (shiftSeq P (a b)) L).countP (· == s)) ≤
        (lenDiffs n P L).countP (· == s) := by
    intro L hL1 s
    let idxList : Nat → List Nat := fun b => (List.range (W b + 1 - L)).map (fun i => a b + i)
    let g : Nat → Int := fun j => P (j + L) - P j
    have hmap_eq : ∀ b, lenDiffs (W b) (shiftSeq P (a b)) L = (idxList b).map g := by
      intro b
      unfold lenDiffs shiftSeq
      dsimp only [idxList, g]
      rw [List.map_map]
      apply List.map_congr_left; intro i _
      simp only [Function.comp]
      have e : a b + (i + L) = a b + i + L := by omega
      rw [e]
    have hidx_nd : ∀ b, (idxList b).Nodup := fun b =>
      E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun i _ j _ h => by omega)
    have hidx_bnd : ∀ b, b < B → ∀ j ∈ idxList b, a b ≤ j ∧ j < a b + W b ∧ j < n + 1 - L := by
      intro b hb j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have hi' : i < W b + 1 - L := List.mem_range.mp hi
      have hWb : a b + W b ≤ n := hdw.2 b hb
      exact ⟨by omega, by omega, by omega⟩
    -- Build bigIdx k := flatMap over range k and prove Nodup + subset + countP sum by induction on k ≤ B
    have hFlat : ∀ k, k ≤ B →
        (((List.range k).flatMap idxList).Nodup ∧
         (∀ j ∈ (List.range k).flatMap idxList, j ∈ List.range (n + 1 - L)) ∧
         ((((List.range k).flatMap idxList).map g).countP (· == s) =
           sumN k (fun b => ((idxList b).map g).countP (· == s)))) := by
      intro k; induction k with
      | zero => intro _; simp [sumN]
      | succ k ih =>
        intro hkB
        have ⟨hndK, hsubK, hcntK⟩ := ih (by omega)
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hdisj : ∀ x ∈ (List.range k).flatMap idxList, x ∉ idxList k := by
          intro x hx1 hx2
          obtain ⟨b, hb_mem, hxb⟩ := List.mem_flatMap.mp hx1
          have hbk : b < k := List.mem_range.mp hb_mem
          have ⟨_, hlt1, _⟩ := hidx_bnd b (by omega) x hxb
          have ⟨hge2, _, _⟩ := hidx_bnd k (by omega) x hx2
          have hord := disjointWindows_lt_le hdw b k hbk (by omega)
          omega
        have hndApp : ∀ (L1 L2 : List Nat), L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∉ L2) → (L1 ++ L2).Nodup := by
          intro L1 L2 h1 h2 hd; induction L1 with
          | nil => exact h2
          | cons y ys ihy =>
            have ⟨hy, hys⟩ := List.nodup_cons.mp h1
            refine List.nodup_cons.mpr ⟨?_, ihy hys (fun z hz => hd z (List.mem_cons_of_mem y hz))⟩
            intro hm; rcases List.mem_append.mp hm with hm1 | hm2
            · exact hy hm1
            · exact hd y List.mem_cons_self hm2
        refine ⟨hndApp _ _ hndK (hidx_nd k) hdisj, ?_, ?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj1 | hj2
          · exact hsubK j hj1
          · exact List.mem_range.mpr (hidx_bnd k (by omega) j hj2).2.2
        · rw [List.map_append, List.countP_append, hcntK]
          simp [sumN]
    have ⟨hndB, hsubB, hcntB⟩ := hFlat B (Nat.le_refl B)
    have hcon : sumN B (fun b => (lenDiffs (W b) (shiftSeq P (a b)) L).countP (· == s)) =
        sumN B (fun b => ((idxList b).map g).countP (· == s)) :=
      sumN_congr B _ _ (fun b _ => by rw [hmap_eq b])
    rw [hcon, ← hcntB]
    exact nodup_subset_map_countP_le _ (List.range (n + 1 - L)) hndB hsubB g s
  refine ⟨hPerL, ?_⟩
  intro s
  rw [allDiffs_countP_eq_sum_lenDiffs n P s]
  have hWinAll : ∀ b, b < B →
      (allDiffs (W b) (shiftSeq P (a b))).countP (· == s) =
        sumN n (fun r => (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).countP (· == s)) := by
    intro b hb
    rw [allDiffs_countP_eq_sum_lenDiffs (W b) (shiftSeq P (a b)) s]
    have hWle : W b ≤ n := by have := hdw.2 b hb; omega
    have hext : ∀ m, W b ≤ m →
        sumN (W b) (fun r => (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).countP (· == s)) =
        sumN m (fun r => (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).countP (· == s)) := by
      intro m; induction m with
      | zero =>
        intro h0; have : W b = 0 := by omega
        rw [this]
      | succ m ihm =>
        intro hle
        by_cases heq : W b = m + 1
        · rw [heq]
        · simp only [sumN, ← ihm (by omega)]
          have hsub0 : W b + 1 - (m + 1) = 0 := by omega
          unfold lenDiffs
          rw [hsub0]; simp
    exact hext n hWle
  rw [sumN_congr B _ _ hWinAll, sumN_swap_nat B n]
  apply sumN_le; intro r _
  exact hPerL (r + 1) (by omega) s

/-- **Theorem 1.1 (`totalColl_disjoint_windows_superadditive`, Scope: `INT-SEQ`):**
    For EVERY `n B : Nat`, EVERY `P : Nat → Int`, and EVERY family of pairwise-disjoint windows
    `DisjointWindows n B a W`:
    1. `∑_{b < B} totalColl (W b) (shiftSeq P (a b)) ≤ totalColl n P`,
    2. `∑_{b < B} (sameLenColl (W b) (shiftSeq P (a b)) + crossStep2 (W b) (shiftSeq P (a b))) ≤ totalColl n P`. -/
theorem totalColl_disjoint_windows_superadditive (n B : Nat) (a W : Nat → Nat)
    (hdw : DisjointWindows n B a W) (P : Nat → Int) :
    sumN B (fun b => totalColl (W b) (shiftSeq P (a b))) ≤ totalColl n P ∧
    sumN B (fun b => sameLenColl (W b) (shiftSeq P (a b)) + crossStep2 (W b) (shiftSeq P (a b))) ≤
      totalColl n P := by
  have hcnt := (disjointWindows_countP_le n B a W hdw P).2
  have h1 : sumN B (fun b => totalColl (W b) (shiftSeq P (a b))) ≤ totalColl n P := by
    unfold totalColl
    exact list_coll_superadditive_of_countP_le B
      (fun b => allDiffs (W b) (shiftSeq P (a b))) (allDiffs n P) hcnt
  refine ⟨h1, ?_⟩
  refine Nat.le_trans ?_ h1
  apply sumN_le; intro b _
  exact totalColl_ge_sameLen_add_crossStep2 (W b) (shiftSeq P (a b))

/-- **Theorem 1.2 (`sameLenColl_disjoint_windows_superadditive`, Scope: `INT-SEQ`):**
    `sameLenColl`, `sameLenCollEven`, and `sameLenCollOdd` are all superadditive over
    `DisjointWindows n B a W`. -/
theorem sameLenColl_disjoint_windows_superadditive (n B : Nat) (a W : Nat → Nat)
    (hdw : DisjointWindows n B a W) (P : Nat → Int) :
    sumN B (fun b => sameLenColl (W b) (shiftSeq P (a b))) ≤ sameLenColl n P ∧
    sumN B (fun b => sameLenCollEven (W b) (shiftSeq P (a b))) ≤ sameLenCollEven n P ∧
    sumN B (fun b => sameLenCollOdd (W b) (shiftSeq P (a b))) ≤ sameLenCollOdd n P := by
  have hPerL := (disjointWindows_countP_le n B a W hdw P).1
  have hAtL : ∀ r,
      sumN B (fun b => (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
        (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length) ≤
      (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length := by
    intro r
    unfold lenDiffsDedup
    exact list_coll_superadditive_of_countP_le B
      (fun b => lenDiffs (W b) (shiftSeq P (a b)) (r + 1))
      (lenDiffs n P (r + 1))
      (hPerL (r + 1) (by omega))
  have hExt : ∀ (sel : Nat → Bool) (b : Nat), b < B →
      sumN (W b) (fun r => if sel r then
        (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
          (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length else 0) =
      sumN n (fun r => if sel r then
        (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
          (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length else 0) := by
    intro sel b hb
    have hWle : W b ≤ n := by have := hdw.2 b hb; omega
    have hgo : ∀ m, W b ≤ m →
        sumN (W b) (fun r => if sel r then
          (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
            (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length else 0) =
        sumN m (fun r => if sel r then
          (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
            (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length else 0) := by
      intro m; induction m with
      | zero =>
        intro h0
        have h0' : W b = 0 := by omega
        simp [h0', sumN]
      | succ m ihm =>
        intro hle
        by_cases heq : W b = m + 1
        · rw [heq]
        · simp only [sumN, ← ihm (by omega)]
          have hsub0 : W b + 1 - (m + 1) = 0 := by omega
          unfold lenDiffsDedup lenDiffs
          rw [hsub0]; cases sel m <;> simp
    exact hgo n hWle
  have hMaster : ∀ (sel : Nat → Bool),
      sumN B (fun b => sumN (W b) (fun r => if sel r then
        (lenDiffs (W b) (shiftSeq P (a b)) (r + 1)).length -
          (lenDiffsDedup (W b) (shiftSeq P (a b)) (r + 1)).length else 0)) ≤
      sumN n (fun r => if sel r then
        (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length else 0) := by
    intro sel
    rw [sumN_congr B _ _ (hExt sel), sumN_swap_nat B n]
    apply sumN_le; intro r _
    cases hsr : sel r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ k, sumN k (fun _ => 0) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp [sumN, ihk]
      rw [h0]; exact Nat.zero_le _
    · simp only [↓reduceIte]; exact hAtL r
  refine ⟨?_, ?_, ?_⟩
  · unfold sameLenColl
    simpa using hMaster (fun _ => true)
  · unfold sameLenCollEven
    have h := hMaster (fun r => decide ((r + 1) % 2 = 0))
    simpa [decide_eq_true_eq] using h
  · unfold sameLenCollOdd
    have h := hMaster (fun r => decide ((r + 1) % 2 = 1))
    simpa [decide_eq_true_eq] using h

/-- **Theorem 1.3 (`even_odd_coll_disjoint_windows_superadditive`, Scope: `INT-SEQ`, `ODD-ALL`):**
    1. For EVERY modulus `m : Nat` and `P : Nat → Int`, `collMod m` and `oddColl` are superadditive
       over `DisjointWindows n B a W`.
    2. Specializing to `oddPrefix π`: `sameLenCollEven + crossStep2Even` sums across windows inside
       `collMod 2 n (oddPrefix π)`, and `sameLenCollOdd + crossStep2Odd` sums across windows inside
       `oddColl n (oddPrefix π)`. -/
theorem even_odd_coll_disjoint_windows_superadditive (n B m : Nat) (a W : Nat → Nat)
    (hdw : DisjointWindows n B a W) (P : Nat → Int) (π : Nat → Nat) :
    sumN B (fun b => collMod m (W b) (shiftSeq P (a b))) ≤ collMod m n P ∧
    sumN B (fun b => oddColl (W b) (shiftSeq P (a b))) ≤ oddColl n P ∧
    sumN B (fun b => sameLenCollEven (W b) (shiftSeq (oddPrefix π) (a b)) +
      crossStep2Even (W b) (shiftSeq (oddPrefix π) (a b))) ≤ collMod 2 n (oddPrefix π) ∧
    sumN B (fun b => sameLenCollOdd (W b) (shiftSeq (oddPrefix π) (a b)) +
      crossStep2Odd (W b) (shiftSeq (oddPrefix π) (a b))) ≤ oddColl n (oddPrefix π) := by
  have hMod : ∀ (q : Nat) (Q : Nat → Int),
      sumN B (fun b => collMod q (W b) (shiftSeq Q (a b))) ≤ collMod q n Q := by
    intro q Q
    have hcnt := (disjointWindows_countP_le n B a W hdw Q).2
    unfold collMod allDiffsMod
    apply list_coll_superadditive_of_countP_le B
    intro s
    have hcon : sumN B (fun b =>
        ((allDiffs (W b) (shiftSeq Q (a b))).filter fun d => d % (q : Int) == 0).countP (· == s)) =
        sumN B (fun b => if (s % (q : Int) == 0) then (allDiffs (W b) (shiftSeq Q (a b))).countP (· == s) else 0) :=
      sumN_congr B _ _ (fun b _ => filter_countP_eq _ _ s)
    rw [hcon, filter_countP_eq]
    cases (s % (q : Int) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ k, sumN k (fun _ => 0) = 0 := fun k => by induction k with | zero => rfl | succ k ih => simp [sumN, ih]
      rw [h0]; exact Nat.zero_le _
    · simp only [↓reduceIte]; exact hcnt s
  have hOdd : ∀ (Q : Nat → Int),
      sumN B (fun b => oddColl (W b) (shiftSeq Q (a b))) ≤ oddColl n Q := by
    intro Q
    have hcnt := (disjointWindows_countP_le n B a W hdw Q).2
    unfold oddColl allOddDiffs
    apply list_coll_superadditive_of_countP_le B
    intro s
    have hcon : sumN B (fun b =>
        ((allDiffs (W b) (shiftSeq Q (a b))).filter fun d => decide (d % 2 = 1)).countP (· == s)) =
        sumN B (fun b => if decide (s % 2 = 1) then (allDiffs (W b) (shiftSeq Q (a b))).countP (· == s) else 0) :=
      sumN_congr B _ _ (fun b _ => filter_countP_eq _ _ s)
    rw [hcon, filter_countP_eq]
    cases decide (s % 2 = 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ k, sumN k (fun _ => 0) = 0 := fun k => by induction k with | zero => rfl | succ k ih => simp [sumN, ih]
      rw [h0]; exact Nat.zero_le _
    · simp only [↓reduceIte]; exact hcnt s
  have hShiftOdd : ∀ b, shiftSeq (oddPrefix π) (a b) =
      fun k => oddPrefix (fun t => π (a b + t)) k + oddPrefix π (a b) := by
    intro b; funext k
    unfold shiftSeq
    rw [oddPrefix_eq, oddPrefix_eq, oddPrefix_eq]
    have hadd := E34OE.rangeSum_add π 0 (a b) k
    simp only [Nat.zero_add] at hadd
    have hshift : rangeSum π (a b) k = rangeSum (fun t => π (a b + t)) 0 k := by
      clear hadd hMod hOdd
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 := E34OE.rangeSum_add π (a b) k 1
        have h2 := E34OE.rangeSum_add (fun t => π (a b + t)) 0 k 1
        simp only [Nat.zero_add] at h2
        have e1 : rangeSum π (a b + k) 1 = π (a b + k) := by simp [rangeSum]
        have e2 : rangeSum (fun t => π (a b + t)) k 1 = π (a b + k) := by simp [rangeSum]
        omega
    rw [hadd, hshift]; push_cast; grind
  have hDiffShift : ∀ (Q : Nat → Int) (c : Int) (w : Nat),
      allDiffs w (fun k => Q k + c) = allDiffs w Q ∧
      (∀ L, lenDiffs w (fun k => Q k + c) L = lenDiffs w Q L) := by
    intro Q c w
    constructor
    · unfold allDiffs
      congr 1; funext i; congr 1; funext d; dsimp only; omega
    · intro L; unfold lenDiffs
      apply List.map_congr_left; intro i _; dsimp only; omega
  refine ⟨hMod m P, hOdd P, ?_, ?_⟩
  · refine Nat.le_trans ?_ (hMod 2 (oddPrefix π))
    apply sumN_le; intro b _
    let πb : Nat → Nat := fun t => π (a b + t)
    have h1 := (hDiffShift (oddPrefix πb) (oddPrefix π (a b)) (W b)).1
    have h2 := (hDiffShift (oddPrefix πb) (oddPrefix π (a b)) (W b)).2
    have hfor := (totalColl_even_odd_forest (W b) πb).2.1
    have hcm : collMod 2 (W b) (shiftSeq (oddPrefix π) (a b)) = collMod 2 (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold collMod allDiffsMod; rw [h1]
    have hse : sameLenCollEven (W b) (shiftSeq (oddPrefix π) (a b)) = sameLenCollEven (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold sameLenCollEven lenDiffsDedup
      apply sumN_congr; intro r _; rw [h2 (r + 1)]
    have hce : crossStep2Even (W b) (shiftSeq (oddPrefix π) (a b)) = crossStep2Even (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold crossStep2Even lenDiffsDedup
      apply sumN_congr; intro r _; rw [h2 (r + 1), h2 (r + 3)]
    rw [hcm, hse, hce]; exact hfor
  · refine Nat.le_trans ?_ (hOdd (oddPrefix π))
    apply sumN_le; intro b _
    let πb : Nat → Nat := fun t => π (a b + t)
    have h1 := (hDiffShift (oddPrefix πb) (oddPrefix π (a b)) (W b)).1
    have h2 := (hDiffShift (oddPrefix πb) (oddPrefix π (a b)) (W b)).2
    have hfor := (totalColl_even_odd_forest (W b) πb).2.2.1
    have hoc : oddColl (W b) (shiftSeq (oddPrefix π) (a b)) = oddColl (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold oddColl allOddDiffs; rw [h1]
    have hso : sameLenCollOdd (W b) (shiftSeq (oddPrefix π) (a b)) = sameLenCollOdd (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold sameLenCollOdd lenDiffsDedup
      apply sumN_congr; intro r _; rw [h2 (r + 1)]
    have hco : crossStep2Odd (W b) (shiftSeq (oddPrefix π) (a b)) = crossStep2Odd (W b) (oddPrefix πb) := by
      rw [hShiftOdd b]; unfold crossStep2Odd lenDiffsDedup
      apply sumN_congr; intro r _; rw [h2 (r + 1), h2 (r + 3)]
    rw [hoc, hso, hco]; exact hfor

/-! ## Section 2: Arbitrary-Slope Local Detrended Quotient-Moment & Adaptive Multi-Window Floors -/

/-- Arbitrary local step-2 detrending modulus `M_T = 2 * T` (`T ≥ 1`). -/
def slopeMod (T : Int) : Int :=
  2 * T

/-- Centered Euclidean quotient around arbitrary slope `T`: `q_{T, L}(s) := (s - L * T) / (2 * T)`. -/
def slopeQuot (T : Int) (L : Nat) (s : Int) : Int :=
  (s - (L : Int) * T).ediv (slopeMod T)

/-- Centered Euclidean remainder around arbitrary slope `T`: `r_{T, L}(s) := (s - L * T) % (2 * T)`. -/
def slopeRem (T : Int) (L : Nat) (s : Int) : Int :=
  (s - (L : Int) * T).emod (slopeMod T)

/-- Per-length matched-residue quotient-moment sum around arbitrary slope `T`. -/
def slopeCrossStep2QuotPolyAt (T : Int) (n : Nat) (P : Nat → Int) (L : Nat) : Int :=
  listSumI ((lenDiffsDedup n P L).map fun s1 =>
    listSumI (((lenDiffsDedup n P (L + 2)).filter fun s2 =>
        decide (slopeRem T L s1 = slopeRem T (L + 2) s2)).map fun s2 =>
      quotPoly (slopeQuot T L s1 - slopeQuot T (L + 2) s2)))

/-- Signed step-2 cross-length quotient-moment sum around arbitrary slope `T`. -/
def slopeCrossStep2QuotPoly (T : Int) (n : Nat) (P : Nat → Int) : Int :=
  sumI (n - 2) (fun r => slopeCrossStep2QuotPolyAt T n P (r + 1))

/-- Positive-clipped per-length quotient-moment floor `∑_{L=1}^{n-2} max(0, slopeCrossStep2QuotPolyAt T n P L)`,
    preventing high-length negative kurtosis from cancelling short-length collisions. -/
def slopeCrossStep2QuotPolyPos (T : Int) (n : Nat) (P : Nat → Int) : Nat :=
  sumN (n - 2) (fun r => (slopeCrossStep2QuotPolyAt T n P (r + 1)).toNat)

private theorem listSumI_cons_local (x : Int) (xs : List Int) :
    listSumI (x :: xs) = x + listSumI xs := rfl

private theorem listSumI_map_le_local {α : Type} (f g : α → Int) : ∀ (L : List α),
    (∀ x ∈ L, f x ≤ g x) → listSumI (L.map f) ≤ listSumI (L.map g)
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, listSumI_cons_local]
    have h1 := h x List.mem_cons_self
    have h2 := listSumI_map_le_local f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem listSumI_map_congr_local {α : Type} (f g : α → Int) : ∀ (L : List α),
    (∀ x ∈ L, f x = g x) → listSumI (L.map f) = listSumI (L.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, listSumI_cons_local]
    rw [h x List.mem_cons_self, listSumI_map_congr_local f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumI_indicator_nodup_local {α : Type} [DecidableEq α] (c : Int) (a : α) :
    ∀ (L : List α), L.Nodup →
      listSumI (L.map fun x => if a = x then c else 0) = if a ∈ L then c else 0
  | [], _ => rfl
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSumI_cons_local, listSumI_indicator_nodup_local c a xs hxs]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax]

private theorem listSumI_indicator_mem_local {α : Type} (p : α → Bool) (c : Int) :
    ∀ (L : List α), listSumI (L.map fun x => if p x then c else 0) = c * ((L.filter p).length : Int)
  | [] => by simp [listSumI]
  | x :: xs => by
    simp only [List.map_cons, listSumI_cons_local, List.filter_cons, listSumI_indicator_mem_local p c xs]
    cases p x
    · simp
    · simp only [↓reduceIte, List.length_cons]; push_cast; grind

private theorem sumN_cast_sumI_local (m : Nat) (f : Nat → Nat) :
    ((sumN m f : Nat) : Int) = sumI m (fun r => (f r : Int)) := by
  induction m with
  | zero => simp [sumN, sumI]
  | succ m ih => simp [sumN, sumI, ih]

/-- **Theorem 2.1 (`slopeCrossStep2_eq_iff_rem_quot`, Scope: `INT-SEQ`):**
    For EVERY integer slope `T ≥ 1`, EVERY `L : Nat`, and EVERY `s1 s2 : Int`:
      `s1 = s2 ↔ slopeRem T L s1 = slopeRem T (L + 2) s2 ∧ slopeQuot T L s1 - slopeQuot T (L + 2) s2 = 1`. -/
theorem slopeCrossStep2_eq_iff_rem_quot (T : Int) (hT : 1 ≤ T) (L : Nat) (s1 s2 : Int) :
    s1 = s2 ↔ slopeRem T L s1 = slopeRem T (L + 2) s2 ∧
      slopeQuot T L s1 - slopeQuot T (L + 2) s2 = 1 := by
  have hM : 0 < slopeMod T := by unfold slopeMod; omega
  have he1 : slopeMod T * slopeQuot T L s1 + slopeRem T L s1 = s1 - (L : Int) * T :=
    Int.mul_ediv_add_emod _ _
  have hr1_lo : 0 ≤ slopeRem T L s1 := Int.emod_nonneg _ (by omega)
  have hr1_hi : slopeRem T L s1 < slopeMod T := Int.emod_lt_of_pos _ hM
  have he2 : slopeMod T * slopeQuot T (L + 2) s2 + slopeRem T (L + 2) s2 = s2 - ((L + 2 : Nat) : Int) * T :=
    Int.mul_ediv_add_emod _ _
  have hr2_lo : 0 ≤ slopeRem T (L + 2) s2 := Int.emod_nonneg _ (by omega)
  have hr2_hi : slopeRem T (L + 2) s2 < slopeMod T := Int.emod_lt_of_pos _ hM
  have hMd : slopeMod T = 2 * T := rfl
  have hdiff : s1 - s2 = slopeMod T * (slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1) +
      (slopeRem T L s1 - slopeRem T (L + 2) s2) := by
    push_cast at he2 ⊢; grind
  constructor
  · intro heq
    have h0 : slopeMod T * (slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1) +
        (slopeRem T L s1 - slopeRem T (L + 2) s2) = 0 := by omega
    have hq : slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1 = 0 := by
      by_cases hp : 1 ≤ slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1
      · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ slopeMod T); omega
      · by_cases hn : slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1 ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ slopeMod T); omega
        · omega
    rw [hq] at h0; omega
  · rintro ⟨hr, hq⟩
    have : slopeQuot T L s1 - slopeQuot T (L + 2) s2 - 1 = 0 := by omega
    rw [this, hr] at hdiff; omega

/-- **Theorem 2.2 (`slope_crossStep2_quotient_floors`, Scope: `INT-SEQ`):**
    For EVERY integer slope `T ≥ 1`, EVERY `n : Nat`, and EVERY `P : Nat → Int`:
    1. `slopeCrossStep2QuotPolyAt T n P L ≤ 2 * |U_L ∩ U_{L+2}|` at every length `L`,
    2. `slopeCrossStep2QuotPoly T n P ≤ (slopeCrossStep2QuotPolyPos T n P : Int)`,
    3. `slopeCrossStep2QuotPolyPos T n P ≤ 2 * crossStep2 n P`,
    4. `2 * sameLenColl n P + slopeCrossStep2QuotPolyPos T n P ≤ 2 * totalColl n P`. -/
theorem slope_crossStep2_quotient_floors (T : Int) (hT : 1 ≤ T) (n : Nat) (P : Nat → Int) :
    (∀ L, slopeCrossStep2QuotPolyAt T n P L ≤
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int)) ∧
    slopeCrossStep2QuotPoly T n P ≤ (slopeCrossStep2QuotPolyPos T n P : Int) ∧
    slopeCrossStep2QuotPolyPos T n P ≤ 2 * crossStep2 n P ∧
    2 * sameLenColl n P + slopeCrossStep2QuotPolyPos T n P ≤ 2 * totalColl n P := by
  have hAt : ∀ L, slopeCrossStep2QuotPolyAt T n P L ≤
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) := by
    intro L
    unfold slopeCrossStep2QuotPolyAt
    let UL := lenDiffsDedup n P L
    let UL2 := lenDiffsDedup n P (L + 2)
    have hnd2 : UL2.Nodup := E34TwoAxis.eraseDups_nodup _
    have h1 : listSumI (UL.map fun s1 =>
        listSumI ((UL2.filter fun s2 => decide (slopeRem T L s1 = slopeRem T (L + 2) s2)).map fun s2 =>
          quotPoly (slopeQuot T L s1 - slopeQuot T (L + 2) s2))) ≤
        listSumI (UL.map fun s1 => if UL2.contains s1 then (2 : Int) else 0) := by
      apply listSumI_map_le_local; intro s1 _
      let F := UL2.filter fun s2 => decide (slopeRem T L s1 = slopeRem T (L + 2) s2)
      have hndF : F.Nodup := nodup_filter_bool _ UL2 hnd2
      have hleF : listSumI (F.map fun s2 => quotPoly (slopeQuot T L s1 - slopeQuot T (L + 2) s2)) ≤
          listSumI (F.map fun s2 => if s1 = s2 then (2 : Int) else 0) := by
        apply listSumI_map_le_local; intro s2 hs2
        have hrem : slopeRem T L s1 = slopeRem T (L + 2) s2 := by
          have := (List.mem_filter.mp hs2).2
          simp only [decide_eq_true_eq] at this; exact this
        have heq_iff : (s1 = s2) ↔ (slopeQuot T L s1 - slopeQuot T (L + 2) s2 = 1) := by
          rw [slopeCrossStep2_eq_iff_rem_quot T hT L s1 s2]
          exact ⟨fun h => h.2, fun h => ⟨hrem, h⟩⟩
        have hq := quotPoly_le_indicator (slopeQuot T L s1 - slopeQuot T (L + 2) s2)
        split
        · rename_i h12
          have hq1 : slopeQuot T L s1 - slopeQuot T (L + 2) s2 = 1 := heq_iff.mp h12
          rw [hq1] at hq ⊢; simp only [↓reduceIte] at hq; exact hq
        · rename_i h12
          have hq0 : slopeQuot T L s1 - slopeQuot T (L + 2) s2 ≠ 1 := fun h => h12 (heq_iff.mpr h)
          simp only [hq0, ↓reduceIte] at hq; exact hq
      rw [listSumI_indicator_nodup_local (2 : Int) s1 F hndF] at hleF
      have hmemF : s1 ∈ F ↔ UL2.contains s1 = true := by
        rw [contains_iff_mem_local]
        constructor
        · intro hm; exact (List.mem_filter.mp hm).1
        · intro hm
          have hr : slopeRem T L s1 = slopeRem T (L + 2) s1 :=
            ((slopeCrossStep2_eq_iff_rem_quot T hT L s1 s1).mp rfl).1
          exact List.mem_filter.mpr ⟨hm, by simp [hr]⟩
      by_cases hc : UL2.contains s1 = true
      · have hm : s1 ∈ F := hmemF.mpr hc
        simp only [hc, ↓reduceIte]
        simp only [hm, ↓reduceIte] at hleF; exact hleF
      · have hm : s1 ∉ F := fun h => hc (hmemF.mp h)
        have hcf : UL2.contains s1 = false := by cases h : UL2.contains s1 <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        simp only [hm, ↓reduceIte] at hleF; exact hleF
    have h2 : listSumI (UL.map fun s1 => if UL2.contains s1 then (2 : Int) else 0) =
        2 * ((listInter UL UL2).length : Int) := by
      unfold listInter
      exact listSumI_indicator_mem_local (fun s1 => UL2.contains s1) 2 UL
    exact Int.le_trans h1 (Int.le_of_eq h2)
  have hSignedLePos : slopeCrossStep2QuotPoly T n P ≤ (slopeCrossStep2QuotPolyPos T n P : Int) := by
    unfold slopeCrossStep2QuotPoly slopeCrossStep2QuotPolyPos
    rw [sumN_cast_sumI_local]
    apply sumI_le; intro r _; omega
  have hPosLe2Cross : slopeCrossStep2QuotPolyPos T n P ≤ 2 * crossStep2 n P := by
    unfold slopeCrossStep2QuotPolyPos crossStep2
    have hmul2 : ∀ m (f : Nat → Nat), 2 * sumN m f = sumN m (fun r => 2 * f r) := by
      intro m f; induction m with
      | zero => rfl
      | succ m ih => simp only [sumN]; omega
    rw [hmul2]
    apply sumN_le; intro r _
    have h := hAt (r + 1)
    have e : r + 1 + 2 = r + 3 := by omega
    rw [e] at h
    omega
  have hTot := totalColl_ge_sameLen_add_crossStep2 n P
  exact ⟨hAt, hSignedLePos, hPosLe2Cross, by omega⟩

private theorem ediv_in_neg1_zero_local {w M : Int} (hM : 0 < M) (hlo : -M < w) (hhi : w < M) :
    w.ediv M = 0 ∨ w.ediv M = -1 := by
  have h := Int.mul_ediv_add_emod w M
  have hr_lo := Int.emod_nonneg w (by omega : M ≠ 0)
  have hr_hi := Int.emod_lt_of_pos w hM
  change M * w.ediv M + w.emod M = w at h
  change 0 ≤ w.emod M at hr_lo
  change w.emod M < M at hr_hi
  by_cases h0 : 0 ≤ w
  · left
    by_cases hp : 1 ≤ w.ediv M
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ M); omega
    · by_cases hn : w.ediv M ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ M); omega
      · omega
  · right
    by_cases hp : 0 ≤ w.ediv M
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ M); omega
    · by_cases hn : w.ediv M ≤ -2
      · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ M); omega
      · omega

/-- **Theorem 2.3A (`slope_crossStep2At_exact_of_osc_lt_M`, Scope: `INT-SEQ`):**
    **Local `L`-Step Oscillation Exactness** (strictly sharper than global `diam < 2 T`!):
    For ANY `T ≥ 1` and ANY single length `L` (`1 ≤ L`, `L + 2 ≤ n`), if the `L`-step and
    `(L + 2)`-step detrended oscillations around slope `T` are strictly less than `2 * T`, then
    every matched quotient difference lies in `{-1, 0, 1}` and
      `slopeCrossStep2QuotPolyAt T n P L = 2 * |U_L ∩ U_{L+2}|`
    with ZERO degree-4 kurtosis loss at length `L`. -/
theorem slope_crossStep2At_exact_of_osc_lt_M (T : Int) (hT : 1 ≤ T) (n L : Nat) (P : Nat → Int)
    (hOscL : ∀ i, i < n + 1 - L →
      -(2 * T) < (P (i + L) - P i) - (L : Int) * T ∧
      (P (i + L) - P i) - (L : Int) * T < 2 * T)
    (hOscL2 : ∀ j, j < n + 1 - (L + 2) →
      -(2 * T) < (P (j + (L + 2)) - P j) - ((L + 2 : Nat) : Int) * T ∧
      (P (j + (L + 2)) - P j) - ((L + 2 : Nat) : Int) * T < 2 * T) :
    slopeCrossStep2QuotPolyAt T n P L =
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) := by
  have hM : 0 < slopeMod T := by unfold slopeMod; omega
  let UL := lenDiffsDedup n P L
  let UL2 := lenDiffsDedup n P (L + 2)
  have hnd2 : UL2.Nodup := E34TwoAxis.eraseDups_nodup _
  have hQ1 : ∀ s1 ∈ UL, slopeQuot T L s1 = 0 ∨ slopeQuot T L s1 = -1 := by
    intro s1 hs1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((E34TwoAxis.mem_eraseDups_iff _ s1).mp hs1)
    have ⟨hlo, hhi⟩ := hOscL i (List.mem_range.mp hi)
    unfold slopeQuot slopeMod
    exact ediv_in_neg1_zero_local hM hlo hhi
  have hQ2 : ∀ s2 ∈ UL2, slopeQuot T (L + 2) s2 = 0 ∨ slopeQuot T (L + 2) s2 = -1 := by
    intro s2 hs2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((E34TwoAxis.mem_eraseDups_iff _ s2).mp hs2)
    have ⟨hlo, hhi⟩ := hOscL2 j (List.mem_range.mp hj)
    unfold slopeQuot slopeMod
    exact ediv_in_neg1_zero_local hM hlo hhi
  unfold slopeCrossStep2QuotPolyAt listInter
  rw [← listSumI_indicator_mem_local (fun s1 => UL2.contains s1) 2 UL]
  apply listSumI_map_congr_local; intro s1 hs1
  have hq1 := hQ1 s1 hs1
  let F := UL2.filter fun s2 => decide (slopeRem T L s1 = slopeRem T (L + 2) s2)
  have hndF : F.Nodup := nodup_filter_bool _ UL2 hnd2
  have hpt : listSumI (F.map fun s2 => quotPoly (slopeQuot T L s1 - slopeQuot T (L + 2) s2)) =
      listSumI (F.map fun s2 => if s1 = s2 then (2 : Int) else 0) := by
    apply listSumI_map_congr_local; intro s2 hs2
    have ⟨hs2_mem, hrem_b⟩ := List.mem_filter.mp hs2
    simp only [decide_eq_true_eq] at hrem_b
    have hq2 := hQ2 s2 hs2_mem
    have heq_iff : (s1 = s2) ↔ (slopeQuot T L s1 - slopeQuot T (L + 2) s2 = 1) := by
      rw [slopeCrossStep2_eq_iff_rem_quot T hT L s1 s2]
      exact ⟨fun h => h.2, fun h => ⟨hrem_b, h⟩⟩
    unfold quotPoly
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
      rw [h1, h2]; simp [hne]
    · have heq : s1 = s2 := heq_iff.mpr (by omega)
      rw [h1, h2]; simp [heq]
    · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
      rw [h1, h2]; simp [hne]
    · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
      rw [h1, h2]; simp [hne]
  rw [hpt, listSumI_indicator_nodup_local (2 : Int) s1 F hndF]
  have hmemF : s1 ∈ F ↔ UL2.contains s1 = true := by
    rw [contains_iff_mem_local]
    constructor
    · intro hm; exact (List.mem_filter.mp hm).1
    · intro hm
      have hr := ((slopeCrossStep2_eq_iff_rem_quot T hT L s1 s1).mp rfl).1
      exact List.mem_filter.mpr ⟨hm, by simp [hr]⟩
  by_cases hc : UL2.contains s1 = true
  · have hm : s1 ∈ F := hmemF.mpr hc
    rw [hc]; simp [hm]
  · have hm : s1 ∉ F := fun h => hc (hmemF.mp h)
    have hcf : UL2.contains s1 = false := by cases h : UL2.contains s1 <;> simp_all
    rw [hcf]; simp [hm]

/-- **Theorem 2.3B (`slope_crossStep2_exact_of_diam_lt_M`, Scope: `INT-SEQ`):**
    Full-window exactness around arbitrary slope `T ≥ 1`: whenever the slope-`T` detrended drift
    `z_T(k) = P(k) - k * T` on `[0, n]` has diameter `< 2 * T`,
      `slopeCrossStep2QuotPoly T n P = (slopeCrossStep2QuotPolyPos T n P : Int) = 2 * crossStep2 n P`. -/
theorem slope_crossStep2_exact_of_diam_lt_M (T : Int) (hT : 1 ≤ T) (n : Nat) (P : Nat → Int)
    (hDiam : ∀ i j, i ≤ n → j ≤ n → (P j - (j : Int) * T) - (P i - (i : Int) * T) < 2 * T) :
    slopeCrossStep2QuotPoly T n P = 2 * (crossStep2 n P : Int) ∧
    slopeCrossStep2QuotPolyPos T n P = 2 * crossStep2 n P := by
  have hPerR : ∀ r, r < n - 2 →
      slopeCrossStep2QuotPolyAt T n P (r + 1) =
        2 * ((listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length : Int) := by
    intro r hr
    have e : r + 1 + 2 = r + 3 := by omega
    rw [← e]
    apply slope_crossStep2At_exact_of_osc_lt_M T hT n (r + 1) P
    · intro i hi
      have h1 := hDiam i (i + (r + 1)) (by omega) (by omega)
      have h2 := hDiam (i + (r + 1)) i (by omega) (by omega)
      have hw : (P (i + (r + 1)) - P i) - ((r + 1 : Nat) : Int) * T =
          (P (i + (r + 1)) - ((i + (r + 1) : Nat) : Int) * T) - (P i - (i : Int) * T) := by
        push_cast; grind
      omega
    · intro j hj
      have h1 := hDiam j (j + (r + 1 + 2)) (by omega) (by omega)
      have h2 := hDiam (j + (r + 1 + 2)) j (by omega) (by omega)
      have hw : (P (j + (r + 1 + 2)) - P j) - ((r + 1 + 2 : Nat) : Int) * T =
          (P (j + (r + 1 + 2)) - ((j + (r + 1 + 2) : Nat) : Int) * T) - (P j - (j : Int) * T) := by
        push_cast; grind
      omega
  have hEq1 : slopeCrossStep2QuotPoly T n P = 2 * (crossStep2 n P : Int) := by
    unfold slopeCrossStep2QuotPoly crossStep2
    rw [sumN_cast_sumI_local, ← sumI_mul_left]
    exact sumI_congr (n - 2) _ _ hPerR
  have hEq2 : slopeCrossStep2QuotPolyPos T n P = 2 * crossStep2 n P := by
    unfold slopeCrossStep2QuotPolyPos crossStep2
    have hmul2 : ∀ m (f : Nat → Nat), 2 * sumN m f = sumN m (fun r => 2 * f r) := by
      intro m f; induction m with | zero => rfl | succ m ih => simp only [sumN]; omega
    rw [hmul2]
    apply sumN_congr; intro r hr
    have h := hPerR r hr
    omega
  exact ⟨hEq1, hEq2⟩

/-- **Theorem 2.4 (`adaptive_multi_window_odd_ceiling`, Scope: `INT-SEQ`, `ODD-ALL`):**
    **Multi-Window Adaptive-Slope Cross-Length Collision Floor & `ODD-ALL` Ceiling:**
    For EVERY `n B : Nat`, pairwise-disjoint windows `DisjointWindows n B a W`, and arbitrary
    adaptive local slopes `T : Nat → Int` (`∀ b < B, 1 ≤ T b`):
    1. `∑_{b < B} (2 * sameLenColl_b + slopeCrossStep2QuotPolyPos (T b) W_b P_b) ≤ 2 * totalColl n P`,
    2. For `oddPrefix π`:
       `2 * distinctDiffCount n (oddPrefix π) + ∑_{b < B} (2 * sameLenColl_b + slopeCrossStep2QuotPolyPos_b) ≤ n² + n`. -/
theorem adaptive_multi_window_odd_ceiling (n B : Nat) (a W : Nat → Nat) (T : Nat → Int)
    (hdw : DisjointWindows n B a W) (hT : ∀ b, b < B → 1 ≤ T b)
    (P : Nat → Int) (π : Nat → Nat) :
    sumN B (fun b => 2 * sameLenColl (W b) (shiftSeq P (a b)) +
      slopeCrossStep2QuotPolyPos (T b) (W b) (shiftSeq P (a b))) ≤ 2 * totalColl n P ∧
    2 * distinctDiffCount n (oddPrefix π) +
      sumN B (fun b => 2 * sameLenColl (W b) (shiftSeq (oddPrefix π) (a b)) +
        slopeCrossStep2QuotPolyPos (T b) (W b) (shiftSeq (oddPrefix π) (a b))) ≤ n * n + n := by
  have hGen : ∀ (Q : Nat → Int),
      sumN B (fun b => 2 * sameLenColl (W b) (shiftSeq Q (a b)) +
        slopeCrossStep2QuotPolyPos (T b) (W b) (shiftSeq Q (a b))) ≤ 2 * totalColl n Q := by
    intro Q
    have hSup := (totalColl_disjoint_windows_superadditive n B a W hdw Q).1
    have hmul2 : ∀ m (f : Nat → Nat), 2 * sumN m f = sumN m (fun r => 2 * f r) := by
      intro m f; induction m with | zero => rfl | succ m ih => simp only [sumN]; omega
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 hSup)
    rw [hmul2]
    apply sumN_le; intro b hb
    exact (slope_crossStep2_quotient_floors (T b) (hT b hb) (W b) (shiftSeq Q (a b))).2.2.2
  refine ⟨hGen P, ?_⟩
  have h1 := hGen (oddPrefix π)
  have h2 := two_mul_distinctDiffCount_add_totalColl n (oddPrefix π)
  omega

/-- Closed-form `oddPrefix` of `idPerm` (`π i = i + 1`): `oddPrefix (fun i => i + 1) k = k * (k + 2)`. -/
private theorem oddPrefix_idPerm_eq (k : Nat) :
    oddPrefix (fun i => i + 1) k = ((k * (k + 2) : Nat) : Int) := by
  induction k with
  | zero => simp [oddPrefix, rangeSum]
  | succ k ih =>
    have hstep : oddPrefix (fun i => i + 1) (k + 1) =
        oddPrefix (fun i => i + 1) k + (2 * (k + 1) + 1 : Int) := by
      rw [oddPrefix_eq, oddPrefix_eq]
      have h := E34OE.rangeSum_add (fun i => i + 1) 0 k 1
      simp only [Nat.zero_add] at h
      have h1 : rangeSum (fun i => i + 1) k 1 = k + 1 := by simp [rangeSum]
      rw [h, h1]; push_cast; grind
    rw [hstep, ih]; push_cast; grind

/-- **Theorem 2.5 (`idPerm_adaptive_window_diam_lt_M` & `idPerm_two_window_restores_exact_quotPoly`, Scope: `ODD-ALL`):**
    1. **All-`n` Adaptive-Slope Exactness on `idPerm`:** On ANY window `[a, a + W]` of `idPerm`
       (`π i = i + 1`) with adaptive local slope `T = 2 a + W + 2` (`M = 4 a + 2 W + 4`), the local
       detrended drift is `z(k) = k(k - W) ∈ [-⌊W²/4⌋, 0]`, so whenever `W² < 16 a + 8 W + 16`,
       `diam < 2 T` holds and `slopeCrossStep2QuotPoly` is 100% exact (`= 2 * crossStep2`) with
       ZERO kurtosis loss!
    2. **Concrete `n = 12` Reversal of `CNT-53 ✓`'s `idPerm_neg_quotPoly_witness`:** At `n = 12`,
       global `crossStep2QuotPoly 12 (oddPrefix idPerm) = -42 < 0`, whereas partitioning `[0, 12]`
       into just `B = 2` windows `[0, 6]` and `[6, 12]` with `T₀ = 8, T₁ = 20` makes `diam_b < 2 T_b`
       on BOTH windows and yields strictly positive exact floor `+2 > 0`. -/
theorem idPerm_adaptive_window_diam_lt_M (a W : Nat)
    (hW : W * W < 16 * a + 8 * W + 16) :
    let idP : Nat → Nat := fun i => i + 1
    let T : Int := ((2 * a + W + 2 : Nat) : Int)
    let P_loc : Nat → Int := shiftSeq (oddPrefix idP) a
    (∀ i j, i ≤ W → j ≤ W → (P_loc j - (j : Int) * T) - (P_loc i - (i : Int) * T) < 2 * T) ∧
    slopeCrossStep2QuotPoly T W P_loc = 2 * (crossStep2 W P_loc : Int) ∧
    slopeCrossStep2QuotPolyPos T W P_loc = 2 * crossStep2 W P_loc := by
  intro idP T P_loc
  have hT1 : 1 ≤ T := by dsimp [T]; omega
  have hz : ∀ k, k ≤ W →
      P_loc k - (k : Int) * T = (a * (a + 2) : Nat) + (k : Int) * ((k : Int) - (W : Int)) := by
    intro k _
    dsimp only [P_loc, shiftSeq, T, idP]
    rw [oddPrefix_idPerm_eq (a + k)]
    push_cast; grind
  have hDiam : ∀ i j, i ≤ W → j ≤ W → (P_loc j - (j : Int) * T) - (P_loc i - (i : Int) * T) < 2 * T := by
    intro i j hi hj
    rw [hz i hi, hz j hj]
    -- Show -W^2 ≤ 4 * k * (k - W) ≤ 0 for 0 ≤ k ≤ W!
    have hquad_nonpos : (j : Int) * ((j : Int) - (W : Int)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hquad_lo : -((W : Int) * (W : Int)) ≤ 4 * ((i : Int) * ((i : Int) - (W : Int))) := by
      have hsq : 0 ≤ (2 * (i : Int) - (W : Int)) * (2 * (i : Int) - (W : Int)) := by
        have := sq_nonneg (2 * (i : Int) - (W : Int))
        grind
      grind
    have hWI : (W : Int) * (W : Int) < 8 * T := by
      dsimp only [T]
      have hI := Int.ofNat_lt.mpr hW
      push_cast at hI ⊢; omega
    omega
  have hex := slope_crossStep2_exact_of_diam_lt_M T hT1 W P_loc hDiam
  exact ⟨hDiam, hex.1, hex.2⟩

theorem idPerm_two_window_restores_exact_quotPoly :
    let idP : Nat → Nat := fun i => i + 1
    let a : Nat → Nat := fun b => if b = 0 then 0 else 6
    let W : Nat → Nat := fun _ => 6
    let T : Nat → Int := fun b => if b = 0 then 8 else 20
    crossStep2QuotPoly 12 (oddPrefix idP) = -42 ∧
    DisjointWindows 12 2 a W ∧
    sumI 2 (fun b => slopeCrossStep2QuotPoly (T b) (W b) (shiftSeq (oddPrefix idP) (a b))) = 2 ∧
    sumN 2 (fun b => slopeCrossStep2QuotPolyPos (T b) (W b) (shiftSeq (oddPrefix idP) (a b))) = 2 := by
  intro idP a W T
  have hneg := idPerm_neg_quotPoly_witness.2.2.2.2.2.2.2
  have hdw : DisjointWindows 12 2 a W := by
    refine ⟨?_, ?_⟩
    · intro b hb; have : b = 0 := by omega
      subst this; dsimp [a, W]; omega
    · intro b hb
      by_cases hb0 : b = 0
      · subst hb0; dsimp [a, W]; omega
      · have : b = 1 := by omega
        subst this; dsimp [a, W]; omega
  refine ⟨hneg, hdw, by decide, by decide⟩

/-! ## Section 3: Genuine Permutation Step-Boundedness vs Odd-Gap Sidon Sets (`ODD-ALL` vs `SIDON`) -/

private theorem oddPrefix_step_eq (π : Nat → Nat) (i : Nat) :
    oddPrefix π (i + 1) - oddPrefix π i = 2 * (π i : Int) + 1 := by
  rw [oddPrefix_eq, oddPrefix_eq]
  have h := E34OE.rangeSum_add π 0 i 1
  simp only [Nat.zero_add] at h
  have h1 : rangeSum π i 1 = π i := by simp [rangeSum]
  rw [h, h1]; push_cast; grind

private theorem nodup_eraseDups_len_eq {α : Type} [BEq α] [LawfulBEq α]
    (K : List α) (hnd : K.Nodup) : K.eraseDups.length = K.length := by
  have h1 : K.eraseDups.length ≤ K.length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup K)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff K x).mp hx)
  have h2 : K.length ≤ K.eraseDups.length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ hnd
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff K x).mpr hx)
  omega

/-- **Theorem 3.1 (`oddPrefix_len1_complete_cover`, Scope: `ODD-ALL`):**
    For EVERY `n : Nat` and EVERY genuine permutation `IsPerm n π`:
    1. `lenDiffs n (oddPrefix π) 1` is `Nodup` of length `n`, and `|U₁| = n`.
    2. Every `s ∈ U₁` satisfies `3 ≤ s ≤ 2n + 1`, `s % 2 = 1`, and uncentered quotient
       `s.ediv (crossMod n) = 0`.
    3. **Complete odd-gap surjectivity:** EVERY odd integer `s ∈ [3, 2n + 1]` belongs to `U₁`.
    4. **Automatic `(1, L)` collision:** For ANY odd length `1 ≤ L ≤ n` (`L % 2 = 1`) and ANY
       `0 ≤ j ≤ n - L`, if `oddPrefix π (j + L) - oddPrefix π j ≤ 2n + 1`, then
       `oddPrefix π (j + L) - oddPrefix π j ∈ listInter U₁ U_L`. -/
theorem oddPrefix_len1_complete_cover (n : Nat) (π : Nat → Nat) (hperm : IsPerm n π) :
    (lenDiffs n (oddPrefix π) 1).Nodup ∧
    (lenDiffsDedup n (oddPrefix π) 1).length = n ∧
    (∀ s ∈ lenDiffsDedup n (oddPrefix π) 1,
      3 ≤ s ∧ s ≤ 2 * (n : Int) + 1 ∧ s % 2 = 1 ∧ s.ediv (crossMod n) = 0) ∧
    (∀ s : Int, 3 ≤ s → s ≤ 2 * (n : Int) + 1 → s % 2 = 1 →
      s ∈ lenDiffsDedup n (oddPrefix π) 1) ∧
    (∀ L j : Nat, 1 ≤ L → L ≤ n → L % 2 = 1 → j + L ≤ n →
      oddPrefix π (j + L) - oddPrefix π j ≤ 2 * (n : Int) + 1 →
      oddPrefix π (j + L) - oddPrefix π j ∈
        listInter (lenDiffsDedup n (oddPrefix π) 1) (lenDiffsDedup n (oddPrefix π) L)) := by
  have hsub1 : n + 1 - 1 = n := by omega
  have hNd : (lenDiffs n (oddPrefix π) 1).Nodup := by
    unfold lenDiffs
    rw [hsub1]
    apply E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range
    intro i hi j hj heq
    rw [oddPrefix_step_eq, oddPrefix_step_eq] at heq
    have hpi : π i = π j := by omega
    exact hperm.2.1 i j (List.mem_range.mp hi) (List.mem_range.mp hj) hpi
  have hLen : (lenDiffsDedup n (oddPrefix π) 1).length = n := by
    unfold lenDiffsDedup
    rw [nodup_eraseDups_len_eq _ hNd, lenDiffs_length, hsub1]
  have hBnd : ∀ s ∈ lenDiffsDedup n (oddPrefix π) 1,
      3 ≤ s ∧ s ≤ 2 * (n : Int) + 1 ∧ s % 2 = 1 ∧ s.ediv (crossMod n) = 0 := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((E34TwoAxis.mem_eraseDups_iff _ s).mp hs)
    have hin : i < n := by have := List.mem_range.mp hi; omega
    have ⟨hlo, hhi⟩ := hperm.1 i hin
    rw [oddPrefix_step_eq]
    have hs_lo : (3 : Int) ≤ 2 * (π i : Int) + 1 := by omega
    have hs_hi : 2 * (π i : Int) + 1 ≤ 2 * (n : Int) + 1 := by omega
    have hM : crossMod n = 2 * ((n + 2 : Nat) : Int) := rfl
    have hdiv0 : (2 * (π i : Int) + 1).ediv (crossMod n) = 0 := by
      have h := Int.mul_ediv_add_emod (2 * (π i : Int) + 1) (crossMod n)
      have hMne : crossMod n ≠ 0 := by rw [hM]; omega
      have hr0 := Int.emod_nonneg (2 * (π i : Int) + 1) hMne
      have hr1 := Int.emod_lt_of_pos (2 * (π i : Int) + 1) (crossMod_pos n)
      change crossMod n * (2 * (π i : Int) + 1).ediv (crossMod n) +
        (2 * (π i : Int) + 1).emod (crossMod n) = 2 * (π i : Int) + 1 at h
      change 0 ≤ (2 * (π i : Int) + 1).emod (crossMod n) at hr0
      change (2 * (π i : Int) + 1).emod (crossMod n) < crossMod n at hr1
      by_cases hp : 1 ≤ (2 * (π i : Int) + 1).ediv (crossMod n)
      · have := Int.mul_le_mul_of_nonneg_left hp (by rw [hM]; omega : 0 ≤ crossMod n)
        rw [hM] at this hr0 hr1 h; omega
      · by_cases hn : (2 * (π i : Int) + 1).ediv (crossMod n) ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hn (by rw [hM]; omega : 0 ≤ crossMod n)
          rw [hM] at this hr0 hr1 h; omega
        · omega
    exact ⟨hs_lo, hs_hi, by omega, hdiv0⟩
  have hSurj : ∀ s : Int, 3 ≤ s → s ≤ 2 * (n : Int) + 1 → s % 2 = 1 →
      s ∈ lenDiffsDedup n (oddPrefix π) 1 := by
    intro s hlo hhi hodd
    let v : Nat := (s.toNat - 1) / 2
    have hv1 : 1 ≤ v := by dsimp [v]; omega
    have hvn : v ≤ n := by dsimp [v]; omega
    have hvs : 2 * (v : Int) + 1 = s := by dsimp [v]; omega
    obtain ⟨i, hin, hpi⟩ := hperm.2.2 v hv1 hvn
    apply (E34TwoAxis.mem_eraseDups_iff _ s).mpr
    unfold lenDiffs
    rw [hsub1]
    refine List.mem_map.mpr ⟨i, List.mem_range.mpr hin, ?_⟩
    rw [oddPrefix_step_eq, hpi, hvs]
  refine ⟨hNd, hLen, hBnd, hSurj, ?_⟩
  intro L j hL1 hLn hLodd hjL hub
  let s := oddPrefix π (j + L) - oddPrefix π j
  have hs_ge3 : 3 ≤ s := by
    have hmono : oddPrefix π (j + 1) ≤ oddPrefix π (j + L) := by
      by_cases heq : L = 1
      · subst heq; exact Int.le_refl _
      · exact Int.le_of_lt (oddPrefix_strict_mono π (j + 1) (j + L) (by omega))
    have h1 := oddPrefix_step_eq π j
    have ⟨hp1, _⟩ := hperm.1 j (by omega)
    dsimp [s]; omega
  have hs_odd : s % 2 = 1 := by
    dsimp [s]; rw [oddPrefix_eq, oddPrefix_eq]; omega
  have hm1 : s ∈ lenDiffsDedup n (oddPrefix π) 1 := hSurj s hs_ge3 hub hs_odd
  have hmL : s ∈ lenDiffsDedup n (oddPrefix π) L := by
    apply (E34TwoAxis.mem_eraseDups_iff _ s).mpr
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  exact List.mem_filter.mpr ⟨hm1, (contains_iff_mem_local _ s).mpr hmL⟩

/-- Helper counting distinct `(1, 3)` collisions from a `Nodup` list `J` of start indices `j ≤ n - 3`
    where `π j + π (j + 1) + π (j + 2) ≤ n - 1` and the length-3 sums are injective on `J`. -/
theorem oddPrefix_len1_len3_inter_ge_of_small_triples (n : Nat) (π : Nat → Nat) (hperm : IsPerm n π)
    (J : List Nat) (hJ_nd : J.Nodup)
    (hJ_bnd : ∀ j ∈ J, j + 3 ≤ n ∧ π j + π (j + 1) + π (j + 2) + 1 ≤ n)
    (hJ_inj : ∀ j1 ∈ J, ∀ j2 ∈ J,
      oddPrefix π (j1 + 3) - oddPrefix π j1 = oddPrefix π (j2 + 3) - oddPrefix π j2 → j1 = j2) :
    J.length ≤
      (listInter (lenDiffsDedup n (oddPrefix π) 1) (lenDiffsDedup n (oddPrefix π) 3)).length := by
  let f : Nat → Int := fun j => oddPrefix π (j + 3) - oddPrefix π j
  have hcov := (oddPrefix_len1_complete_cover n π hperm).2.2.2.2
  have hmap_nd : (J.map f).Nodup := E34TwoAxis.nodup_map_of_inj_on f J hJ_nd hJ_inj
  have hsub : ∀ s ∈ J.map f, s ∈ listInter (lenDiffsDedup n (oddPrefix π) 1) (lenDiffsDedup n (oddPrefix π) 3) := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have ⟨hj3, hsum⟩ := hJ_bnd j hj
    apply hcov 3 j (by omega) (by omega) (by omega) hj3
    have hs3 : oddPrefix π (j + 3) - oddPrefix π j =
        2 * ((π j + π (j + 1) + π (j + 2) : Nat) : Int) + 3 := by
      have e1 := oddPrefix_step_eq π j
      have e2 := oddPrefix_step_eq π (j + 1)
      have e3 := oddPrefix_step_eq π (j + 2)
      have a1 : j + 1 + 1 = j + 2 := by omega
      have a2 : j + 2 + 1 = j + 3 := by omega
      rw [a1] at e2; rw [a2] at e3
      push_cast; omega
    rw [hs3]; omega
  have hle := E34TwoAxis.nodup_length_le_of_subset (J.map f) _ hmap_nd hsub
  rw [List.length_map] at hle
  exact hle

private theorem list_max_mem_and_ge : ∀ (xs : List Nat), xs ≠ [] →
    ∃ m ∈ xs, ∀ x ∈ xs, x ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact Nat.le_refl _; exact absurd h List.not_mem_nil⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm_mem, hm_ge⟩ := list_max_mem_and_ge (b :: rest) (by simp)
    by_cases ham : m ≤ a
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (hm_ge x hrest) ham
    · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · omega
      · exact hm_ge x hrest

private theorem nodup_erase_val : ∀ (xs : List Nat) (m : Nat),
    xs.Nodup → m ∈ xs →
    (xs.filter fun x => !(x == m)).length + 1 = xs.length ∧
    (xs.filter fun x => !(x == m)).sum + m = xs.sum
  | [], _, _, hm => absurd hm List.not_mem_nil
  | a :: as, m, hnd, hm => by
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons, List.length_cons, List.sum_cons]
    by_cases ham : a = m
    · subst ham
      have hba : (a == a) = true := beq_self_eq_true a
      rw [hba]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsame : as.filter (fun x => !(x == a)) = as := by
        clear hm hnd hba has_nd
        induction as with
        | nil => rfl
        | cons y ys ih =>
          have hya : (y == a) = false := by
            cases hc : (y == a)
            · rfl
            · exact False.elim (ha_not ((beq_iff_eq.mp hc) ▸ List.mem_cons_self))
          have hna : a ∉ ys := fun h => ha_not (List.mem_cons_of_mem y h)
          simp only [List.filter_cons, hya, Bool.not_false, ↓reduceIte]
          rw [ih hna]
      rw [hsame]; omega
    · have hbf : (a == m) = false := by
        cases hc : (a == m)
        · rfl
        · exact False.elim (ham (beq_iff_eq.mp hc))
      rw [hbf]; simp only [Bool.not_false, ↓reduceIte, List.length_cons, List.sum_cons]
      have hmas : m ∈ as := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl ham; exact h
      have ⟨hL, hS⟩ := nodup_erase_val as m has_nd hmas
      omega

private theorem nodup_pos_two_mul_sum_ge : ∀ (k : Nat) (xs : List Nat),
    xs.length = k → xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
    k * (k + 1) ≤ 2 * xs.sum
  | 0, xs, hlen, _, _ => by simp
  | k + 1, xs, hlen, hnd, hpos => by
    have hne : xs ≠ [] := by intro h; subst h; simp at hlen
    obtain ⟨m, hm_mem, hm_ge⟩ := list_max_mem_and_ge xs hne
    have hkm : k + 1 ≤ m := by
      have hsub : ∀ x ∈ xs, x ∈ (List.range m).map (· + 1) := by
        intro x hx
        have h1 := hpos x hx
        have h2 := hm_ge x hx
        exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
      have hle := E34TwoAxis.nodup_length_le_of_subset xs ((List.range m).map (· + 1)) hnd hsub
      rw [List.length_map, List.length_range, hlen] at hle
      exact hle
    let xs' := xs.filter fun x => !(x == m)
    have ⟨hlen', hsum'⟩ := nodup_erase_val xs m hnd hm_mem
    have hnd' : xs'.Nodup := nodup_filter_bool _ xs hnd
    have hpos' : ∀ x ∈ xs', 1 ≤ x := fun x hx => hpos x (List.mem_filter.mp hx).1
    have ih := nodup_pos_two_mul_sum_ge k xs' (by dsimp [xs']; omega) hnd' hpos'
    have halg : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by grind
    dsimp only [xs'] at ih
    omega

private theorem list_sum_map_sub_const (C : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x ≤ C) → (xs.map fun x => C - x).sum + xs.sum = xs.length * C
  | [], _ => by simp
  | a :: as, h => by
    have ha := h a List.mem_cons_self
    have ih := list_sum_map_sub_const C as (fun y hy => h y (List.mem_cons_of_mem a hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem list_sum_range_eq_rangeSum (π : Nat → Nat) (i : Nat) : ∀ L,
    ((List.range L).map fun t => π (i + t)).sum = rangeSum π i L
  | 0 => by simp [rangeSum]
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range_eq_rangeSum π i L]
    have h := E34OE.rangeSum_add π i L 1
    have h1 : rangeSum π (i + L) 1 = π (i + L) := by simp [rangeSum]
    simp [h, h1]

/-- **Theorem 3.2 (`oddPrefix_len_sum_sharp_bounds`, Scope: `ODD-ALL`):**
    For EVERY `n : Nat`, EVERY `IsPerm n π`, EVERY `L : Nat` (`L ≤ n`), and EVERY `i` (`i + L ≤ n`):
      `L * (L + 2) ≤ oddPrefix π (i + L) - oddPrefix π i ≤ L * (2n + 2 - L)`,
    so the centered deviation `(oddPrefix π (i + L) - oddPrefix π i) - L * (n + 2)` lies strictly
    in `[-L * (n - L), +L * (n - L)]`. -/
theorem oddPrefix_len_sum_sharp_bounds (n L i : Nat) (π : Nat → Nat)
    (hperm : IsPerm n π) (hiL : i + L ≤ n) :
    ((L * (L + 2) : Nat) : Int) ≤ oddPrefix π (i + L) - oddPrefix π i ∧
    oddPrefix π (i + L) - oddPrefix π i ≤ ((L * (2 * n + 2 - L) : Nat) : Int) := by
  let xs : List Nat := (List.range L).map (fun t => π (i + t))
  have hlen : xs.length = L := by simp [xs]
  have hnd : xs.Nodup := by
    apply E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range
    intro t1 ht1 t2 ht2 heq
    have h1 : i + t1 < n := by have := List.mem_range.mp ht1; omega
    have h2 : i + t2 < n := by have := List.mem_range.mp ht2; omega
    have := hperm.2.1 (i + t1) (i + t2) h1 h2 heq
    omega
  have hbnd : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hperm.1 (i + t) (by have := List.mem_range.mp ht; omega)
  have hsum_eq : xs.sum = rangeSum π i L := list_sum_range_eq_rangeSum π i L
  have hlo : L * (L + 1) ≤ 2 * rangeSum π i L := by
    rw [← hsum_eq]
    exact nodup_pos_two_mul_sum_ge L xs hlen hnd (fun x hx => (hbnd x hx).1)
  let ys : List Nat := xs.map (fun x => n + 1 - x)
  have hys_len : ys.length = L := by simp [ys, hlen]
  have hys_nd : ys.Nodup := by
    apply E34TwoAxis.nodup_map_of_inj_on _ xs hnd
    intro x1 hx1 x2 hx2 heq
    have ⟨_, h1⟩ := hbnd x1 hx1
    have ⟨_, h2⟩ := hbnd x2 hx2
    omega
  have hys_pos : ∀ y ∈ ys, 1 ≤ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have ⟨_, h1⟩ := hbnd x hx
    omega
  have hys_lo : L * (L + 1) ≤ 2 * ys.sum :=
    nodup_pos_two_mul_sum_ge L ys hys_len hys_nd hys_pos
  have hcomp : ys.sum + rangeSum π i L = L * (n + 1) := by
    dsimp [ys]; rw [← hsum_eq, ← hlen]
    exact list_sum_map_sub_const (n + 1) xs (fun x hx => by have := (hbnd x hx).2; omega)
  have hLn : L ≤ n := by omega
  have hhi : 2 * rangeSum π i L ≤ L * (2 * n + 1 - L) := by
    have h1 : 2 * (ys.sum + rangeSum π i L) = 2 * (L * (n + 1)) := congrArg (2 * ·) hcomp
    have h2 : L * (2 * n + 1 - L) + L * (L + 1) = 2 * (L * (n + 1)) := by
      have hsub : (2 * n + 1 - L) + (L + 1) = 2 * (n + 1) := by omega
      rw [← Nat.mul_add, hsub]; grind
    omega
  have hdiff : oddPrefix π (i + L) - oddPrefix π i = 2 * (rangeSum π i L : Int) + (L : Int) := by
    rw [oddPrefix_eq, oddPrefix_eq]
    have h := E34OE.rangeSum_add π 0 i L
    simp only [Nat.zero_add] at h
    rw [h]; push_cast; grind
  have hlo2 : L * (L + 2) = L * (L + 1) + L := by grind
  have hhi2 : L * (2 * n + 2 - L) = L * (2 * n + 1 - L) + L := by
    have : 2 * n + 2 - L = (2 * n + 1 - L) + 1 := by omega
    rw [this]; grind
  rw [hdiff]
  constructor
  · have hI := Int.ofNat_le.mpr (Nat.add_le_add_right hlo L)
    rw [← hlo2] at hI; push_cast at hI; omega
  · have hI := Int.ofNat_le.mpr (Nat.add_le_add_right hhi L)
    rw [← hhi2] at hI; push_cast at hI; omega

private theorem crossStep2QuotPolyAt_exact_of_diff_band (n L : Nat) (P : Nat → Int)
    (hBand : ∀ s1 ∈ lenDiffsDedup n P L, ∀ s2 ∈ lenDiffsDedup n P (L + 2),
      -(crossMod n) < s2 - s1 ∧ s2 - s1 < 3 * crossMod n) :
    (∀ s1 ∈ lenDiffsDedup n P L, ∀ s2 ∈ lenDiffsDedup n P (L + 2),
      crossRem n L s1 = crossRem n (L + 2) s2 →
        let d := crossQuot n L s1 - crossQuot n (L + 2) s2
        (d = -1 ∨ d = 0 ∨ d = 1) ∧ 0 ≤ quotPoly d) ∧
    crossStep2QuotPolyAt n P L =
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) := by
  let UL := lenDiffsDedup n P L
  let UL2 := lenDiffsDedup n P (L + 2)
  have hnd2 : UL2.Nodup := E34TwoAxis.eraseDups_nodup _
  have hD : ∀ s1 ∈ UL, ∀ s2 ∈ UL2, crossRem n L s1 = crossRem n (L + 2) s2 →
      let d := crossQuot n L s1 - crossQuot n (L + 2) s2
      (d = -1 ∨ d = 0 ∨ d = 1) ∧ 0 ≤ quotPoly d := by
    intro s1 hs1 s2 hs2 hrem
    have ⟨he1, _, _⟩ := crossQuot_add_crossRem n L s1
    have ⟨he2, _, _⟩ := crossQuot_add_crossRem n (L + 2) s2
    have hM : crossMod n = 2 * ((n + 2 : Nat) : Int) := rfl
    have hMpos : 0 < crossMod n := crossMod_pos n
    have hrel : s2 - s1 = crossMod n * (1 - (crossQuot n L s1 - crossQuot n (L + 2) s2)) := by
      rw [hrem] at he1
      push_cast at he1 he2 hM ⊢; grind
    have ⟨hlo, hhi⟩ := hBand s1 hs1 s2 hs2
    let d := crossQuot n L s1 - crossQuot n (L + 2) s2
    have hd_ge : -1 ≤ d := by
      by_cases hbad : d ≤ -2
      · have hk : 3 ≤ 1 - d := by omega
        have := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ crossMod n)
        dsimp [d] at this; omega
      · omega
    have hd_le : d ≤ 1 := by
      by_cases hbad : 2 ≤ d
      · have hk : 1 - d ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ crossMod n)
        dsimp [d] at this; omega
      · omega
    have hcases : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    refine ⟨hcases, ?_⟩
    rcases hcases with h | h | h <;> (change 0 ≤ quotPoly d; rw [h]; decide)
  refine ⟨hD, ?_⟩
  unfold crossStep2QuotPolyAt listInter
  rw [← listSumI_indicator_mem_local (fun s1 => UL2.contains s1) 2 UL]
  apply listSumI_map_congr_local; intro s1 hs1
  let F := UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)
  have hndF : F.Nodup := nodup_filter_bool _ UL2 hnd2
  have hpt : listSumI (F.map fun s2 => quotPoly (crossQuot n L s1 - crossQuot n (L + 2) s2)) =
      listSumI (F.map fun s2 => if s1 = s2 then (2 : Int) else 0) := by
    apply listSumI_map_congr_local; intro s2 hs2
    have ⟨hs2_mem, hrem_b⟩ := List.mem_filter.mp hs2
    simp only [decide_eq_true_eq] at hrem_b
    have hd := (hD s1 hs1 s2 hs2_mem hrem_b).1
    have heq_iff : (s1 = s2) ↔ (crossQuot n L s1 - crossQuot n (L + 2) s2 = 1) := by
      rw [crossStep2_eq_iff_rem_quot n L s1 s2]
      exact ⟨fun h => h.2, fun h => ⟨hrem_b, h⟩⟩
    rcases hd with h | h | h
    · have hne : s1 ≠ s2 := fun he => by have := heq_iff.mp he; omega
      rw [h]; simp [hne]; decide
    · have hne : s1 ≠ s2 := fun he => by have := heq_iff.mp he; omega
      rw [h]; simp [hne]; decide
    · have heq : s1 = s2 := heq_iff.mpr h
      rw [h]; simp [heq]; decide
  rw [hpt, listSumI_indicator_nodup_local (2 : Int) s1 F hndF]
  have hmemF : s1 ∈ F ↔ UL2.contains s1 = true := by
    rw [contains_iff_mem_local]
    constructor
    · intro hm; exact (List.mem_filter.mp hm).1
    · intro hm
      have hr := ((crossStep2_eq_iff_rem_quot n L s1 s1).mp rfl).1
      exact List.mem_filter.mpr ⟨hm, by simp [hr]⟩
  by_cases hc : UL2.contains s1 = true
  · have hm : s1 ∈ F := hmemF.mpr hc
    rw [hc]; simp [hm]
  · have hm : s1 ∉ F := fun h => hc (hmemF.mp h)
    have hcf : UL2.contains s1 = false := by cases h : UL2.contains s1 <;> simp_all
    rw [hcf]; simp [hm]

/-- **Theorem 3.3 (`oddPrefix_boundary_lengths_exact_quotPoly`, Scope: `ODD-ALL`):**
    **Universal Zero-`diam` Boundary Quotient Rigidity on Genuine Permutations:**
    For EVERY `n : Nat` and EVERY `IsPerm n π` (with ZERO `diam` hypothesis!):
    1. At `(L = 1, L' = 3)`: every matched quotient difference `d ∈ {-1, 0, 1}` (`quotPoly d ≥ 0`),
       and `crossStep2QuotPolyAt n (oddPrefix π) 1 = 2 * |U₁ ∩ U₃|` identically!
    2. At `(L = n - 3, L' = n - 1)` (`n ≥ 4`): every matched `d ∈ {-1, 0, 1}` (`quotPoly d ≥ 0`),
       and `crossStep2QuotPolyAt n (oddPrefix π) (n - 3) = 2 * |U_{n-3} ∩ U_{n-1}|` identically!
    3. At `(L = n - 2, L' = n)` (`n ≥ 3`): every matched `d ∈ {-1, 0, 1}` (`quotPoly d ≥ 0`),
       and `crossStep2QuotPolyAt n (oddPrefix π) (n - 2) = 2 * |U_{n-2} ∩ U_n|` identically! -/
theorem oddPrefix_boundary_lengths_exact_quotPoly (n : Nat) (π : Nat → Nat) (hperm : IsPerm n π) :
    ((∀ s1 ∈ lenDiffsDedup n (oddPrefix π) 1, ∀ s2 ∈ lenDiffsDedup n (oddPrefix π) 3,
        crossRem n 1 s1 = crossRem n 3 s2 →
          let d := crossQuot n 1 s1 - crossQuot n 3 s2
          (d = -1 ∨ d = 0 ∨ d = 1) ∧ 0 ≤ quotPoly d) ∧
      crossStep2QuotPolyAt n (oddPrefix π) 1 =
        2 * ((listInter (lenDiffsDedup n (oddPrefix π) 1) (lenDiffsDedup n (oddPrefix π) 3)).length : Int)) ∧
    (4 ≤ n →
      crossStep2QuotPolyAt n (oddPrefix π) (n - 3) =
        2 * ((listInter (lenDiffsDedup n (oddPrefix π) (n - 3))
          (lenDiffsDedup n (oddPrefix π) (n - 1))).length : Int)) ∧
    (3 ≤ n →
      crossStep2QuotPolyAt n (oddPrefix π) (n - 2) =
        2 * ((listInter (lenDiffsDedup n (oddPrefix π) (n - 2))
          (lenDiffsDedup n (oddPrefix π) n)).length : Int)) := by
  have hMemBnd : ∀ L s, s ∈ lenDiffsDedup n (oddPrefix π) L →
      ((L * (L + 2) : Nat) : Int) ≤ s ∧ s ≤ ((L * (2 * n + 2 - L) : Nat) : Int) := by
    intro L s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((E34TwoAxis.mem_eraseDups_iff _ s).mp hs)
    have hiL : i + L ≤ n := by have := List.mem_range.mp hi; omega
    exact oddPrefix_len_sum_sharp_bounds n L i π hperm hiL
  have hM : crossMod n = 2 * ((n + 2 : Nat) : Int) := rfl
  -- 1. L = 1
  have hL1 := crossStep2QuotPolyAt_exact_of_diff_band n 1 (oddPrefix π) (fun s1 hs1 s2 hs2 => by
    obtain ⟨j, hj, _⟩ := List.mem_map.mp ((E34TwoAxis.mem_eraseDups_iff _ s2).mp hs2)
    have hn3 : 3 ≤ n := by have := List.mem_range.mp hj; omega
    have ⟨h1_lo, h1_hi⟩ := hMemBnd 1 s1 hs1
    have ⟨h2_lo, h2_hi⟩ := hMemBnd 3 s2 hs2
    have e1 : 1 * (2 * n + 2 - 1) = 2 * n + 1 := by omega
    have e2 : 3 * (2 * n + 2 - 3) = 6 * n - 3 := by omega
    rw [e1] at h1_hi; rw [e2] at h2_hi
    rw [hM]; push_cast at h1_lo h1_hi h2_lo h2_hi ⊢; omega)
  refine ⟨hL1, ?_, ?_⟩
  · -- 2. L = n - 3 (n ≥ 4)
    intro hn4
    have he : n - 3 + 2 = n - 1 := by omega
    have h := (crossStep2QuotPolyAt_exact_of_diff_band n (n - 3) (oddPrefix π) (fun s1 hs1 s2 hs2 => by
      rw [he] at hs2
      have ⟨h1_lo, h1_hi⟩ := hMemBnd (n - 3) s1 hs1
      have ⟨h2_lo, h2_hi⟩ := hMemBnd (n - 1) s2 hs2
      have hNatLo : (n - 3) * (2 * n + 2 - (n - 3)) < (n - 1) * ((n - 1) + 2) + 2 * (n + 2) := by
        let k := n - 4
        have p1 : (n - 3) * (2 * n + 2 - (n - 3)) = (k + 1) * (k + 9) := by congr 1 <;> dsimp [k] <;> omega
        have p2 : (n - 1) * ((n - 1) + 2) = (k + 3) * (k + 5) := by congr 1 <;> dsimp [k] <;> omega
        have p3 : n + 2 = k + 6 := by dsimp [k]; omega
        rw [p1, p2, p3]; grind
      have hNatHi : (n - 1) * (2 * n + 2 - (n - 1)) < (n - 3) * ((n - 3) + 2) + 6 * (n + 2) := by
        let k := n - 4
        have p1 : (n - 1) * (2 * n + 2 - (n - 1)) = (k + 3) * (k + 7) := by congr 1 <;> dsimp [k] <;> omega
        have p2 : (n - 3) * ((n - 3) + 2) = (k + 1) * (k + 3) := by congr 1 <;> dsimp [k] <;> omega
        have p3 : n + 2 = k + 6 := by dsimp [k]; omega
        rw [p1, p2, p3]; grind
      have hILo := Int.ofNat_lt.mpr hNatLo
      have hIHi := Int.ofNat_lt.mpr hNatHi
      rw [Int.natCast_add, Int.natCast_mul] at hILo hIHi
      rw [hM]; omega)).2
    rw [he] at h; exact h
  · -- 3. L = n - 2 (n ≥ 3)
    intro hn3
    have he : n - 2 + 2 = n := by omega
    have h := (crossStep2QuotPolyAt_exact_of_diff_band n (n - 2) (oddPrefix π) (fun s1 hs1 s2 hs2 => by
      rw [he] at hs2
      have ⟨h1_lo, h1_hi⟩ := hMemBnd (n - 2) s1 hs1
      have ⟨h2_lo, h2_hi⟩ := hMemBnd n s2 hs2
      have hNatLo : (n - 2) * (2 * n + 2 - (n - 2)) < n * (n + 2) + 2 * (n + 2) := by
        let k := n - 3
        have p1 : (n - 2) * (2 * n + 2 - (n - 2)) = (k + 1) * (k + 7) := by congr 1 <;> dsimp [k] <;> omega
        have p2 : n * (n + 2) = (k + 3) * (k + 5) := by congr 1 <;> dsimp [k] <;> omega
        have p3 : 2 * (n + 2) = 2 * (k + 5) := by congr 1; dsimp [k]; omega
        rw [p1, p2, p3]; grind
      have hNatHi : n * (2 * n + 2 - n) < (n - 2) * ((n - 2) + 2) + 6 * (n + 2) := by
        let k := n - 3
        have p1 : n * (2 * n + 2 - n) = (k + 3) * (k + 5) := by congr 1 <;> dsimp [k] <;> omega
        have p2 : (n - 2) * ((n - 2) + 2) = (k + 1) * (k + 3) := by congr 1 <;> dsimp [k] <;> omega
        have p3 : n + 2 = k + 5 := by dsimp [k]; omega
        rw [p1, p2, p3]; grind
      have hILo := Int.ofNat_lt.mpr hNatLo
      have hIHi := Int.ofNat_lt.mpr hNatHi
      rw [Int.natCast_add, Int.natCast_mul] at hILo hIHi
      rw [hM]; omega)).2
    rw [he] at h; exact h

/-- Explicit 4-step odd-gap Sidon prefix sequence `P = [0, 3, 26, 51, 80]` (`n = 4`):
    every consecutive step `P(i + 1) - P(i) ∈ {3, 23, 25, 29}` is an odd integer `≥ 3`, and
    all 10 differences are pairwise distinct (`totalColl = 0`), yet its steps violate the
    permutation cap `≤ 2n + 1 = 9` and break Theorem 3.3's `(L = 1, L' = 3)` quotient rigidity! -/
def oddGapSidon4 : Nat → Int
  | 0 => 0
  | 1 => 3
  | 2 => 26
  | 3 => 51
  | _ => 80

/-- **Theorem 3.4 (`sidon_breaks_len1_len3_quotPoly_rigidity`, Scope: `SIDON` vs `ODD-ALL`):**
    Even when a strictly increasing Sidon sequence (`totalColl 4 oddGapSidon4 = 0`) has ALL odd
    gaps `≥ 3`, violating the permutation step bound `≤ 2n + 1` allows `(L = 1, L' = 3)` matched
    quotient jump `d = -3` (`quotPoly (-3) = -90 < 0` on both `(3, 51)` and `(29, 77)`) and
    `crossStep2QuotPolyAt 4 oddGapSidon4 1 = -180 < 0` — demonstrating that Theorem 3.3 genuinely
    separates `IsPerm n π` (`ODD-ALL`) from odd-gap Sidon sets (`SIDON`). -/
theorem sidon_breaks_len1_len3_quotPoly_rigidity :
    (∀ i, i < 4 → 3 ≤ oddGapSidon4 (i + 1) - oddGapSidon4 i ∧
      (oddGapSidon4 (i + 1) - oddGapSidon4 i) % 2 = 1) ∧
    totalColl 4 oddGapSidon4 = 0 ∧
    crossRem 4 1 3 = crossRem 4 3 51 ∧
    crossQuot 4 1 3 - crossQuot 4 3 51 = -3 ∧
    quotPoly (crossQuot 4 1 3 - crossQuot 4 3 51) = -90 ∧
    crossStep2QuotPolyAt 4 oddGapSidon4 1 = -180 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro i hi
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => omega

/-! ## Section 4: Dirichlet Pigeonhole Approximation & All-Slope `primeAP(p, d)` Analysis (`ODD-DESIGN`) -/

private theorem mod_eq_of_quot_rem (p x q r : Nat) (hr : r < p) (hx : x = q * p + r) :
    x % p = r := by
  subst hx
  induction q with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ q ih =>
    have e : (q + 1) * p + r = p + (q * p + r) := by grind
    rw [e, Nat.add_mod_left, ih]

private theorem mod_of_lt_two_mul (p y : Nat) (_hp : 0 < p) (hy : y < 2 * p) :
    y % p = if y < p then y else y - p := by
  by_cases hlt : y < p
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    exact mod_eq_of_quot_rem p y 1 (y - p) (by omega) (by omega)

private theorem nat_pigeonhole_lt (Q : Nat) (f : Nat → Nat)
    (hf : ∀ k, k ≤ Q → f k < Q) :
    ∃ i j, i < j ∧ j ≤ Q ∧ f i = f j := by
  apply Classical.byContradiction
  intro hno
  have hnd : ((List.range (Q + 1)).map f).Nodup := by
    apply E34TwoAxis.nodup_map_of_inj_on f (List.range (Q + 1)) List.nodup_range
    intro i hi j hj heq
    have hi' : i ≤ Q := by have := List.mem_range.mp hi; omega
    have hj' : j ≤ Q := by have := List.mem_range.mp hj; omega
    by_cases hij : i < j
    · exact False.elim (hno ⟨i, j, hij, hj', heq⟩)
    · by_cases hji : j < i
      · exact False.elim (hno ⟨j, i, hji, hi', heq.symm⟩)
      · omega
  have hsub : ∀ y ∈ (List.range (Q + 1)).map f, y ∈ List.range Q := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (hf k (by have := List.mem_range.mp hk; omega))
  have hle := E34TwoAxis.nodup_length_le_of_subset _ (List.range Q) hnd hsub
  rw [List.length_map, List.length_range, List.length_range] at hle
  omega

/-- **Theorem 4.1 (`dirichlet_mod_approx`, Scope: `INT-SEQ` / `ODD-DESIGN`):**
    **Dirichlet's Modular Approximation Theorem in Init-Only Core Lean 4:**
    For EVERY `p d Q : Nat` with `2 ≤ p`, `1 ≤ Q`, `Q < p`, there exist `q r : Nat` such that:
    1. `1 ≤ q ∧ q ≤ Q`,
    2. `r * Q < p` (hence `r ≤ (p - 1) / Q ≤ p / Q`),
    3. `(q * d) % p = r ∨ (q * d) % p = p - r`,
    4. If `IsPrimeNat p`, `1 ≤ d`, and `d < p`, then additionally `1 ≤ r` (`1 ≤ r ∧ r < p`). -/
theorem dirichlet_mod_approx (p d Q : Nat) (hp2 : 2 ≤ p) (hQ1 : 1 ≤ Q) (hQp : Q < p) :
    ∃ q r : Nat,
      1 ≤ q ∧ q ≤ Q ∧
      r * Q < p ∧
      r ≤ (p - 1) / Q ∧
      ((q * d) % p = r ∨ (q * d) % p = p - r) ∧
      (IsPrimeNat p → 1 ≤ d → d < p → 1 ≤ r ∧ r < p) := by
  let u : Nat → Nat := fun k => (k * d) % p
  let bin : Nat → Nat := fun k => (u k * Q) / p
  have hu_lt : ∀ k, u k < p := fun k => Nat.mod_lt _ (by omega)
  have hbin_bnd : ∀ k, bin k * p ≤ u k * Q ∧ u k * Q < (bin k + 1) * p := by
    intro k
    have h1 := Nat.div_add_mod (u k * Q) p
    have h2 := Nat.mod_lt (u k * Q) (by omega : 0 < p)
    dsimp only [bin]
    have e1 : ((u k * Q) / p) * p = p * ((u k * Q) / p) := Nat.mul_comm _ _
    have e2 : ((u k * Q) / p + 1) * p = p * ((u k * Q) / p) + p := by grind
    omega
  have hbin_lt : ∀ k, k ≤ Q → bin k < Q := by
    intro k _
    have hult : u k ≤ p - 1 := by have := hu_lt k; omega
    have hmul : u k * Q < Q * p := by
      have h1 := Nat.mul_le_mul_right Q hult
      have h2 : (p - 1) * Q + Q = p * Q := by
        have : p - 1 + 1 = p := by omega
        calc (p - 1) * Q + Q = (p - 1 + 1) * Q := by grind
          _ = p * Q := by rw [this]
      have h3 : p * Q = Q * p := Nat.mul_comm p Q
      omega
    have ⟨hlo, _⟩ := hbin_bnd k
    by_cases hge : Q ≤ bin k
    · have := Nat.mul_le_mul_right p hge; omega
    · omega
  obtain ⟨i, j, hij, hjQ, hbeq⟩ := nat_pigeonhole_lt Q bin hbin_lt
  let q := j - i
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hqQ : q ≤ Q := by dsimp [q]; omega
  have hstep_mod : (u i + (q * d) % p) % p = u j := by
    dsimp only [u]
    rw [← Nat.add_mod]
    have hj_eq : i * d + q * d = j * d := by
      have : i + q = j := by dsimp [q]; omega
      rw [← this]; grind
    rw [hj_eq]
  have hqmod_lt : (q * d) % p < p := Nat.mod_lt _ (by omega)
  have ⟨hi_lo, hi_hi⟩ := hbin_bnd i
  have ⟨hj_lo, hj_hi⟩ := hbin_bnd j
  rw [hbeq] at hi_lo hi_hi
  have hr_div_le : ∀ r, r * Q < p → r ≤ (p - 1) / Q := by
    intro r hrQ
    have h1 := Nat.div_add_mod (p - 1) Q
    have h2 := Nat.mod_lt (p - 1) hQ1
    by_cases hbad : (p - 1) / Q + 1 ≤ r
    · have hm := Nat.mul_le_mul_right Q hbad
      have e : ((p - 1) / Q + 1) * Q = Q * ((p - 1) / Q) + Q := by grind
      omega
    · omega
  have hui_lt : u i < p := hu_lt i
  have huj_lt : u j < p := hu_lt j
  have he_bin : (bin j + 1) * p = bin j * p + p := by grind
  by_cases hu_cmp : u i ≤ u j
  · let r := u j - u i
    have hrQ : r * Q < p := by
      have he : r * Q = u j * Q - u i * Q := Nat.sub_mul (u j) (u i) Q
      have hm : u i * Q ≤ u j * Q := Nat.mul_le_mul_right Q hu_cmp
      omega
    have hmod_eq : (q * d) % p = r := by
      have h2m := mod_of_lt_two_mul p (u i + (q * d) % p) (by omega) (by omega)
      rw [hstep_mod] at h2m
      by_cases hlt : u i + (q * d) % p < p
      · simp only [hlt, ↓reduceIte] at h2m; dsimp [r]; omega
      · simp only [hlt, ↓reduceIte] at h2m; omega
    refine ⟨q, r, hq1, hqQ, hrQ, hr_div_le r hrQ, Or.inl hmod_eq, ?_⟩
    intro hp hd1 hdp
    have hrp : r < p := by
      have h1 : r * 1 ≤ r * Q := Nat.mul_le_mul_left r hQ1
      omega
    by_cases hr0 : r = 0
    · exfalso
      rw [hr0] at hmod_eq
      have hdvd : p ∣ q * d := Nat.dvd_of_mod_eq_zero hmod_eq
      rcases isPrimeNat_dvd_mul p q d hp hdvd with hq_dvd | hd_dvd
      · have := Nat.le_of_dvd (by omega) hq_dvd; omega
      · have := Nat.le_of_dvd (by omega) hd_dvd; omega
    · exact ⟨by omega, hrp⟩
  · let r := u i - u j
    have hr1 : 1 ≤ r := by dsimp [r]; omega
    have hrQ : r * Q < p := by
      have he : r * Q = u i * Q - u j * Q := Nat.sub_mul (u i) (u j) Q
      have hm : u j * Q ≤ u i * Q := Nat.mul_le_mul_right Q (by omega)
      omega
    have hmod_eq : (q * d) % p = p - r := by
      have h2m := mod_of_lt_two_mul p (u i + (q * d) % p) (by omega) (by omega)
      rw [hstep_mod] at h2m
      by_cases hlt : u i + (q * d) % p < p
      · simp only [hlt, ↓reduceIte] at h2m; omega
      · simp only [hlt, ↓reduceIte] at h2m; dsimp [r]; omega
    refine ⟨q, r, hq1, hqQ, hrQ, hr_div_le r hrQ, Or.inr hmod_eq, ?_⟩
    intro _ _ _
    have hrp : r < p := by
      have h1 : r * 1 ≤ r * Q := Nat.mul_le_mul_left r hQ1
      omega
    exact ⟨hr1, hrp⟩

/-- **Theorem 4.2 (`primeAP_dirichlet_scale_ceiling`, Scope: `ODD-DESIGN`):**
    Combining Theorem 4.1 (`dirichlet_mod_approx`) directly with `primeAP_dirichlet_qblock_drift_lower`
    and `primeAP_dirichlet_qblock_odd_below_half`: for EVERY prime `p`, EVERY `1 ≤ d < p`, and EVERY
    scale `1 ≤ Q₀ < p`, there exist `1 ≤ q ≤ Q₀` and `1 ≤ r ≤ (p - 1) / Q₀` (`r * Q₀ < p`)
    simultaneously certifying `q`-block wrap-free drift and the zero-`p₀` `S_odd` ceiling! -/
theorem primeAP_dirichlet_scale_ceiling (p d Q0 : Nat)
    (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p) (hQ1 : 1 ≤ Q0) (hQp : Q0 < p) :
    ∃ q r : Nat,
      1 ≤ q ∧ q ≤ Q0 ∧ 1 ≤ r ∧ r * Q0 < p ∧ r ≤ (p - 1) / Q0 ∧
      ((q * d) % p = r ∨ (q * d) % p = p - r) ∧
      (∃ m k : Nat, k ≤ p ∧ p / q ≤ (r + q) * (2 * m + 1) ∧
        m ^ 2 * q * r ≤ 2 * (permDrift2 p (primeAP p d) k).natAbs) ∧
      (let Q := 20 * q * (r + q) ^ 2
       10 * Q ^ 4 * distinctDiffCount p (oddPrefix (primeAP p d)) ≤
         (5 * Q ^ 4 - 2 * r ^ 4) * (p * p) + (13 * Q ^ 4 + 24 * q * (r + q) * r ^ 4) * p) := by
  obtain ⟨q, r, hq1, hqQ, hrQ, hrdiv, hdir, hpr⟩ := dirichlet_mod_approx p d Q0 hp.1 hQ1 hQp
  have ⟨hr1, hrp⟩ := hpr hp hd1 hdp
  refine ⟨q, r, hq1, hqQ, hr1, hrQ, hrdiv, hdir, ?_, ?_⟩
  · exact primeAP_dirichlet_qblock_drift_lower p d q r hp.1 hq1 hr1 hrp hdir
  · exact primeAP_dirichlet_qblock_odd_below_half p d q r hp hd1 hdp hq1 hr1 hrp hdir

private theorem nodup_append_singleton {α : Type} : ∀ (A : List α) (x : α),
    (A ++ [x]).Nodup → A.Nodup ∧ x ∉ A
  | [], _, _ => ⟨List.nodup_nil, List.not_mem_nil⟩
  | a :: as, x, hnd => by
    simp only [List.cons_append] at hnd
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have ⟨has_only, hx_not⟩ := nodup_append_singleton as x has_nd
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ha_not (List.mem_append_left [x] hm), has_only⟩, ?_⟩
    intro hxm
    rcases List.mem_cons.mp hxm with rfl | hrest
    · exact ha_not (List.mem_append_right as List.mem_cons_self)
    · exact hx_not hrest

private theorem nodup_map_range_inj {α : Type} (g : Nat → α) : ∀ (M : Nat),
    ((List.range M).map g).Nodup → ∀ i j, i < M → j < M → g i = g j → i = j := by
  intro M
  induction M with
  | zero =>
    intro _ i _ hi _ _
    omega
  | succ M ih =>
    intro hnd i j hi hj heq
    rw [List.range_succ, List.map_append] at hnd
    simp only [List.map_cons, List.map_nil] at hnd
    have ⟨hndM, hnotM⟩ := nodup_append_singleton _ (g M) hnd
    by_cases hiM : i = M
    · by_cases hjM : j = M
      · omega
      · have hm : g j ∈ (List.range M).map g := List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
        rw [← heq, hiM] at hm
        exact False.elim (hnotM hm)
    · by_cases hjM : j = M
      · have hm : g i ∈ (List.range M).map g := List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
        rw [heq, hjM] at hm
        exact False.elim (hnotM hm)
      · exact ih hndM i j (by omega) (by omega) heq

/-- **Theorem 4.3 (`primeAP_len_mod2p_injective`, Scope: `ODD-DESIGN`):**
    For EVERY odd prime `p`, EVERY `1 ≤ d < p`, and EVERY `1 ≤ L ≤ p`:
    1. The `p + 1 - L` odd run sums of length `L` of `primeAP p d` have pairwise distinct residues
       modulo `2 * p`,
    2. `lenDiffs p (oddPrefix (primeAP p d)) L` is `Nodup` and `|U_L| = p + 1 - L`. -/
theorem primeAP_len_mod2p_injective (p d L : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p)
    (hL1 : 1 ≤ L) (hLp : L ≤ p) :
    (∀ i j, i < p + 1 - L → j < p + 1 - L →
      (oddPrefix (primeAP p d) (i + L) - oddPrefix (primeAP p d) i).emod (2 * (p : Int)) =
      (oddPrefix (primeAP p d) (j + L) - oddPrefix (primeAP p d) j).emod (2 * (p : Int)) →
      i = j) ∧
    (lenDiffs p (oddPrefix (primeAP p d)) L).Nodup ∧
    (lenDiffsDedup p (oddPrefix (primeAP p d)) L).length = p + 1 - L := by
  have hMod2pNd := ((primeAP_mod2p_crossStep2_pigeonhole p d hp hp_odd hd1 hdp).1 L hL1 hLp).2
  have hDiffNat : ∀ k, oddPrefix (primeAP p d) (k + L) - oddPrefix (primeAP p d) k =
      ((2 * rangeSum (primeAP p d) k L + L : Nat) : Int) := by
    intro k
    rw [oddPrefix_eq, oddPrefix_eq]
    have h := E34OE.rangeSum_add (primeAP p d) 0 k L
    simp only [Nat.zero_add] at h
    rw [h]; push_cast; grind
  have hInjMod : ∀ i j, i < p + 1 - L → j < p + 1 - L →
      (oddPrefix (primeAP p d) (i + L) - oddPrefix (primeAP p d) i).emod (2 * (p : Int)) =
      (oddPrefix (primeAP p d) (j + L) - oddPrefix (primeAP p d) j).emod (2 * (p : Int)) →
      i = j := by
    intro i j hi hj heq
    rw [hDiffNat i, hDiffNat j] at heq
    have h2p : (2 * (p : Int)) = ((2 * p : Nat) : Int) := by push_cast; rfl
    rw [h2p] at heq
    change ((2 * rangeSum (primeAP p d) i L + L : Nat) : Int) % ((2 * p : Nat) : Int) =
      ((2 * rangeSum (primeAP p d) j L + L : Nat) : Int) % ((2 * p : Nat) : Int) at heq
    rw [← Int.natCast_emod, ← Int.natCast_emod] at heq
    have hnat : (2 * rangeSum (primeAP p d) i L + L) % (2 * p) =
        (2 * rangeSum (primeAP p d) j L + L) % (2 * p) := Int.ofNat.inj heq
    unfold primeAPMod2PRes at hMod2pNd
    exact nodup_map_range_inj _ (p + 1 - L) hMod2pNd i j hi hj hnat
  have hNd : (lenDiffs p (oddPrefix (primeAP p d)) L).Nodup := by
    unfold lenDiffs
    apply E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range
    intro i hi j hj heq
    exact hInjMod i j (List.mem_range.mp hi) (List.mem_range.mp hj) (congrArg (·.emod (2 * (p : Int))) heq)
  have hLen : (lenDiffsDedup p (oddPrefix (primeAP p d)) L).length = p + 1 - L := by
    unfold lenDiffsDedup
    rw [nodup_eraseDups_len_eq _ hNd, lenDiffs_length]
  exact ⟨hInjMod, hNd, hLen⟩

/-- Helper realizing any `Nodup` list `X` of middle residues `1 ≤ x < p, x ≠ d` as distinct
    start indices `j ≤ p - 3` of `primeAP p d` with `(d * (j + 2)) % p = x`. -/
private theorem primeAP_len1_len3_from_middle_residues (p d : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p)
    (X : List Nat) (hX_nd : X.Nodup)
    (hX_valid : ∀ x ∈ X, 1 ≤ x ∧ x < p ∧ x ≠ d ∧
      (if x < d then x + p - d else x - d) + x +
      (if x + d < p then x + d else x + d - p) + 4 ≤ p) :
    X.length ≤
      (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) 1)
        (lenDiffsDedup p (oddPrefix (primeAP p d)) 3)).length := by
  by_cases hXnil : X = []
  · subst hXnil; simp
  -- Since X is nonempty, obtain an element x₀ ∈ X; note 1 ≤ x₀ < p ∧ x₀ ≠ d forces p ≥ 3, and sum + 4 ≤ p forces p ≥ 5!
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ X := by
    cases X with
    | nil => exact absurd rfl hXnil
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have hp5 : 5 ≤ p := by have := hX_valid x0 hx0; omega
  have hperm := primeAP_isPerm p d hp hd1 hdp
  -- Map each x ∈ [1, p-1] \ {d} to its unique index j < p - 2 via Classical.choose on hperm.2.2!
  have hex_j : ∀ x, 1 ≤ x → x < p → x ≠ d →
      ∃ j, j + 3 ≤ p ∧ (d * (j + 2)) % p = x := by
    intro x hx1 hxp hxd
    obtain ⟨k, hkp, hk_eq⟩ := hperm.2.2 (1 + x) (by omega) (by omega)
    unfold primeAP at hk_eq
    have hmod_x : (d * (k + 1)) % p = x := by omega
    have hk_ne0 : k ≠ 0 := by
      intro hk0; subst hk0
      simp only [Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hdp] at hmod_x
      exact hxd hmod_x.symm
    have hk_nep1 : k ≠ p - 1 := by
      intro hkp1; subst hkp1
      have he : p - 1 + 1 = p := by omega
      rw [he, Nat.mul_mod_left] at hmod_x
      omega
    refine ⟨k - 1, by omega, ?_⟩
    have he : k - 1 + 2 = k + 1 := by omega
    rw [he]; exact hmod_x
  let jOf : Nat → Nat := fun x =>
    if h : 1 ≤ x ∧ x < p ∧ x ≠ d then Classical.choose (hex_j x h.1 h.2.1 h.2.2) else 0
  have hjOf_spec : ∀ x ∈ X, jOf x + 3 ≤ p ∧ (d * (jOf x + 2)) % p = x := by
    intro x hx
    have hv := hX_valid x hx
    have hc : 1 ≤ x ∧ x < p ∧ x ≠ d := ⟨hv.1, hv.2.1, hv.2.2.1⟩
    dsimp only [jOf]
    split
    · next h => exact Classical.choose_spec (hex_j x h.1 h.2.1 h.2.2)
    · next h => exact False.elim (h hc)
  let J : List Nat := X.map jOf
  have hJ_nd : J.Nodup := by
    apply E34TwoAxis.nodup_map_of_inj_on jOf X hX_nd
    intro x1 hx1 x2 hx2 heq
    have hs1 := (hjOf_spec x1 hx1).2
    have hs2 := (hjOf_spec x2 hx2).2
    rw [heq] at hs1; omega
  have hJ_bnd : ∀ j ∈ J, j + 3 ≤ p ∧
      primeAP p d j + primeAP p d (j + 1) + primeAP p d (j + 2) + 1 ≤ p := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    have ⟨hj3, hmid⟩ := hjOf_spec x hx
    have ⟨hx1, hxp, _, hsum_le⟩ := hX_valid x hx
    refine ⟨hj3, ?_⟩
    -- Compute primeAP p d (jOf x), (jOf x + 1), (jOf x + 2)!
    have hu1 : (d * (jOf x + 1)) % p = if x < d then x + p - d else x - d := by
      let u0 := (d * (jOf x + 1)) % p
      have hu0_lt : u0 < p := Nat.mod_lt _ (by omega)
      have he : d * (jOf x + 2) = d * (jOf x + 1) + d := by grind
      have hstep : (u0 + d) % p = x :=
        calc (u0 + d) % p
          _ = ((d * (jOf x + 1)) % p + d % p) % p := by
              dsimp only [u0]; rw [Nat.mod_eq_of_lt hdp]
          _ = (d * (jOf x + 1) + d) % p := (Nat.add_mod _ _ _).symm
          _ = (d * (jOf x + 2)) % p := by rw [he]
          _ = x := hmid
      have h2m := mod_of_lt_two_mul p (u0 + d) (by omega) (by omega)
      rw [hstep] at h2m
      change u0 = if x < d then x + p - d else x - d
      by_cases hlt : u0 + d < p <;> simp only [hlt, ↓reduceIte] at h2m <;> split <;> omega
    have hu3 : (d * (jOf x + 2 + 1)) % p = if x + d < p then x + d else x + d - p := by
      have he : d * (jOf x + 2 + 1) = d * (jOf x + 2) + d := by grind
      have hmod : (d * (jOf x + 2 + 1)) % p = (x + d) % p :=
        calc (d * (jOf x + 2 + 1)) % p
          _ = (d * (jOf x + 2) + d) % p := by rw [he]
          _ = ((d * (jOf x + 2)) % p + d % p) % p := Nat.add_mod _ _ _
          _ = (x + d % p) % p := by rw [hmid]
          _ = (x + d) % p := by rw [Nat.mod_eq_of_lt hdp]
      rw [hmod, mod_of_lt_two_mul p (x + d) (by omega) (by omega)]
    unfold primeAP
    rw [hu1, hmid, hu3]
    omega
  have hLen3Inj := (primeAP_len_mod2p_injective p d 3 hp hp_odd hd1 hdp (by omega) (by omega)).1
  have hJ_inj : ∀ j1 ∈ J, ∀ j2 ∈ J,
      oddPrefix (primeAP p d) (j1 + 3) - oddPrefix (primeAP p d) j1 =
      oddPrefix (primeAP p d) (j2 + 3) - oddPrefix (primeAP p d) j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < p + 1 - 3 := by have := (hJ_bnd j1 hj1).1; omega
    have h2 : j2 < p + 1 - 3 := by have := (hJ_bnd j2 hj2).1; omega
    exact hLen3Inj j1 j2 h1 h2 (congrArg (·.emod (2 * (p : Int))) heq)
  have hle := oddPrefix_len1_len3_inter_ge_of_small_triples p (primeAP p d) hperm J hJ_nd hJ_bnd hJ_inj
  dsimp [J] at hle; rw [List.length_map] at hle
  exact hle

/-- **Theorem 4.4 (`primeAP_len1_len3_outside_q3_band`, Scope: `ODD-DESIGN`):**
    For EVERY odd prime `p` (`IsPrimeNat p ∧ p % 2 = 1`) and EVERY `1 ≤ d < p`, letting
    `r₃ := min ((3 * d) % p) (p - (3 * d) % p)`:
    1. Universal `(L = 1, L' = 3)` linear floor:
         `r₃ ≤ 3 * |U₁ ∩ U₃| + 5`,
       so `r₃ ≥ 6` guarantees `1 ≤ |U₁ ∩ U₃| ≤ crossStep2 ≤ totalColl`.
    2. Furthermore, for EVERY odd prime `p ≥ 5` (including `d = 1`, `d = p - 1`, and the `4` upper
       `r₃ ∈ {4, 5}` slopes `3 d ∈ {p + 4, p + 5, 2p + 4, 2p + 5}`), EITHER `1 ≤ |U₁ ∩ U₃|` OR `d`
       is one of AT MOST `6` `q = 3` slopes satisfying
       `3 d ∈ {p - 5, p - 4, p - 2, p - 1, p + 1, p + 2, 2p - 5, 2p - 4, 2p - 2, 2p - 1, 2p + 1, 2p + 2}`! -/
theorem primeAP_len1_len3_outside_q3_band (p d : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p) :
    let r3 := min ((3 * d) % p) (p - (3 * d) % p)
    let c13 := (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) 1)
      (lenDiffsDedup p (oddPrefix (primeAP p d)) 3)).length
    r3 ≤ 3 * c13 + 5 ∧
    (6 ≤ r3 → 1 ≤ c13) ∧
    (5 ≤ p →
      1 ≤ c13 ∨
      3 * d = p - 1 ∨ 3 * d = p + 1 ∨ 3 * d = 2 * p - 1 ∨ 3 * d = 2 * p + 1 ∨
      3 * d = p - 2 ∨ 3 * d = p + 2 ∨ 3 * d = 2 * p - 2 ∨ 3 * d = 2 * p + 2 ∨
      3 * d = p - 4 ∨ 3 * d = 2 * p - 4 ∨ 3 * d = p - 5 ∨ 3 * d = 2 * p - 5) := by
  intro r3 c13
  have hp3 : 3 ≤ p := by have := hp.1; omega
  -- Helper for an interval X = (List.range K).map (x0 + ·)
  have hInterval : ∀ x0 K,
      (∀ t, t < K → 1 ≤ x0 + t ∧ x0 + t < p ∧ x0 + t ≠ d ∧
        (if x0 + t < d then (x0 + t) + p - d else (x0 + t) - d) + (x0 + t) +
        (if (x0 + t) + d < p then (x0 + t) + d else (x0 + t) + d - p) + 4 ≤ p) →
      K ≤ c13 := by
    intro x0 K hOK
    let X := (List.range K).map (fun t => x0 + t)
    have hnd : X.Nodup := E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun a _ b _ h => by omega)
    have hle := primeAP_len1_len3_from_middle_residues p d hp hp_odd hd1 hdp X hnd (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hOK t (List.mem_range.mp ht))
    dsimp [X, c13] at hle ⊢; rw [List.length_map, List.length_range] at hle
    exact hle
  -- Prove both r3 ≤ 3 * c13 + 5 and the 12-equation p ≥ 5 classification in one 4-case pass!
  have hBoth : r3 ≤ 3 * c13 + 5 ∧
      (5 ≤ p →
        1 ≤ c13 ∨
        3 * d = p - 1 ∨ 3 * d = p + 1 ∨ 3 * d = 2 * p - 1 ∨ 3 * d = 2 * p + 1 ∨
        3 * d = p - 2 ∨ 3 * d = p + 2 ∨ 3 * d = 2 * p - 2 ∨ 3 * d = 2 * p + 2 ∨
        3 * d = p - 4 ∨ 3 * d = 2 * p - 4 ∨ 3 * d = p - 5 ∨ 3 * d = 2 * p - 5) := by
    by_cases hp_eq3 : p = 3
    · subst hp_eq3
      have h0 : (3 * d) % 3 = 0 := Nat.mul_mod_right 3 d
      refine ⟨?_, fun h5 => by omega⟩
      dsimp [r3]; rw [h0]; omega
    have hp5 : 5 ≤ p := by omega
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0
      have := hp.2 3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hc1 : 3 * d < p
    · -- Case 1: 3 * d < p
      have hmod : (3 * d) % p = 3 * d := Nat.mod_eq_of_lt hc1
      have hr3_le : r3 ≤ p - 3 * d := by dsimp [r3]; rw [hmod]; exact Nat.min_le_right _ _
      by_cases hA : p - 3 * d < 7
      · have hne3 : p - 3 * d ≠ 3 := by intro he; apply hp_mod3; omega
        have hne6 : p - 3 * d ≠ 6 := by intro he; apply hp_mod3; omega
        exact ⟨by omega, fun _ => by omega⟩
      · let K := (p - 3 * d - 7) / 3 + 1
        have hK : K ≤ c13 := hInterval (d + 1) K (fun t ht => by
          have h3t : 3 * t ≤ p - 3 * d - 7 := by dsimp [K] at ht; omega
          have hlt1 : ¬ (d + 1 + t < d) := by omega
          have hlt2 : d + 1 + t + d < p := by omega
          refine ⟨by omega, by omega, by omega, ?_⟩
          simp only [hlt1, hlt2, ↓reduceIte]; omega)
        have hdiv := Nat.div_add_mod (p - 3 * d - 7) 3
        have hrem : (p - 3 * d - 7) % 3 < 3 := Nat.mod_lt _ (by omega)
        have hnot2 : (p - 3 * d - 7) % 3 ≠ 2 := by
          intro h2; apply hp_mod3; omega
        dsimp [K] at hK
        exact ⟨by omega, fun _ => Or.inl (by omega)⟩
    · by_cases hc2 : 2 * d < p
      · -- Case 2: p < 3 * d and 2 * d < p
        have h3d_gt : p < 3 * d := by
          by_cases he : 3 * d = p
          · exfalso; apply hp_mod3; rw [← he]; exact Nat.mul_mod_right 3 d
          · omega
        have hmod : (3 * d) % p = 3 * d - p :=
          mod_eq_of_quot_rem p (3 * d) 1 (3 * d - p) (by omega) (by omega)
        have hr3_eq : r3 = 3 * d - p := by
          dsimp [r3]; rw [hmod]; omega
        by_cases hA : 3 * d - p < 4
        · have hne3 : 3 * d - p ≠ 3 := by intro he; apply hp_mod3; omega
          exact ⟨by omega, fun _ => by omega⟩
        · let K := (3 * d - p - 4) / 3 + 1
          have hK : K ≤ c13 := hInterval (p - d) K (fun t ht => by
            have h3t : 3 * t ≤ 3 * d - p - 4 := by dsimp [K] at ht; omega
            have hlt1 : ¬ (p - d + t < d) := by omega
            have hlt2 : ¬ (p - d + t + d < p) := by omega
            refine ⟨by omega, by omega, by omega, ?_⟩
            simp only [hlt1, hlt2, ↓reduceIte]; omega)
          dsimp [K] at hK
          exact ⟨by omega, fun _ => Or.inl (by omega)⟩
      · by_cases hc3 : 3 * d < 2 * p
        · -- Case 3: p < 2 * d and 3 * d < 2 * p
          have h2d_gt : p < 2 * d := by omega
          have hmod : (3 * d) % p = 3 * d - p :=
            mod_eq_of_quot_rem p (3 * d) 1 (3 * d - p) (by omega) (by omega)
          have hr3_eq : r3 = 2 * p - 3 * d := by
            dsimp [r3]; rw [hmod]; omega
          by_cases hA : 2 * p - 3 * d < 7
          · have hne3 : 2 * p - 3 * d ≠ 3 := by intro he; apply hp_mod3; omega
            have hne6 : 2 * p - 3 * d ≠ 6 := by intro he; apply hp_mod3; omega
            exact ⟨by omega, fun _ => by omega⟩
          · let K := (2 * p - 3 * d - 7) / 3 + 1
            have hK : K ≤ c13 := hInterval (d + 1) K (fun t ht => by
              have h3t : 3 * t ≤ 2 * p - 3 * d - 7 := by dsimp [K] at ht; omega
              have hlt1 : ¬ (d + 1 + t < d) := by omega
              have hlt2 : ¬ (d + 1 + t + d < p) := by omega
              refine ⟨by omega, by omega, by omega, ?_⟩
              simp only [hlt1, hlt2, ↓reduceIte]; omega)
            have hdiv := Nat.div_add_mod (2 * p - 3 * d - 7) 3
            have hrem : (2 * p - 3 * d - 7) % 3 < 3 := Nat.mod_lt _ (by omega)
            have hnot2 : (2 * p - 3 * d - 7) % 3 ≠ 2 := by
              intro h2; apply hp_mod3; omega
            dsimp [K] at hK
            exact ⟨by omega, fun _ => Or.inl (by omega)⟩
        · -- Case 4: 2 * p < 3 * d
          have h3d_gt : 2 * p < 3 * d := by
            by_cases he : 3 * d = 2 * p
            · exfalso
              have : (2 * p) % 3 = 0 := by rw [← he]; exact Nat.mul_mod_right 3 d
              omega
            · omega
          have hmod : (3 * d) % p = 3 * d - 2 * p :=
            mod_eq_of_quot_rem p (3 * d) 2 (3 * d - 2 * p) (by omega) (by omega)
          have hr3_le : r3 ≤ 3 * d - 2 * p := by
            dsimp [r3]; rw [hmod]; exact Nat.min_le_left _ _
          by_cases hA : 3 * d - 2 * p < 4
          · have hne3 : 3 * d - 2 * p ≠ 3 := by intro he; apply hp_mod3; omega
            exact ⟨by omega, fun _ => by omega⟩
          · let K := (3 * d - 2 * p - 4) / 3 + 1
            have hK : K ≤ c13 := hInterval (p - d) K (fun t ht => by
              have h3t : 3 * t ≤ 3 * d - 2 * p - 4 := by dsimp [K] at ht; omega
              have hlt1 : p - d + t < d := by omega
              have hlt2 : ¬ (p - d + t + d < p) := by omega
              refine ⟨by omega, by omega, by omega, ?_⟩
              simp only [hlt1, hlt2, ↓reduceIte]; omega)
            dsimp [K] at hK
            exact ⟨by omega, fun _ => Or.inl (by omega)⟩
  exact ⟨hBoth.1, fun h6 => by have := hBoth.1; omega, hBoth.2⟩

/-- Universal `r`-th term lower bound for `sumN`: if `r < m`, then `f r ≤ sumN m f`. -/
private theorem term_le_sumN (f : Nat → Nat) (r : Nat) : ∀ m, r < m → f r ≤ sumN m f
  | 0, h => by omega
  | m + 1, h => by
    simp only [sumN]
    by_cases hrm : r = m
    · subst hrm; omega
    · have := term_le_sumN f r m (by omega); omega

/-- General `(L, L + 2)` single-collision witness verifier for `crossStep2`. -/
private theorem crossStep2_pos_of_eq_run (p L i j : Nat) (P : Nat → Int)
    (hL1 : 1 ≤ L) (hL2 : L + 2 ≤ p) (hi : i + L ≤ p) (hj : j + L + 2 ≤ p)
    (heq : P (i + L) - P i = P (j + L + 2) - P j) :
    1 ≤ crossStep2 p P := by
  let s := P (i + L) - P i
  have hmemL : s ∈ lenDiffsDedup p P L :=
    (E34TwoAxis.mem_eraseDups_iff _ s).mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have hmemL2 : s ∈ lenDiffsDedup p P (L + 2) :=
    (E34TwoAxis.mem_eraseDups_iff _ s).mpr (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), heq.symm⟩)
  have hmemI : s ∈ listInter (lenDiffsDedup p P L) (lenDiffsDedup p P (L + 2)) :=
    List.mem_filter.mpr ⟨hmemL, (contains_iff_mem_local _ s).mpr hmemL2⟩
  have hlen1 : 1 ≤ (listInter (lenDiffsDedup p P L) (lenDiffsDedup p P (L + 2))).length := by
    cases h : listInter (lenDiffsDedup p P L) (lenDiffsDedup p P (L + 2)) with
    | nil => rw [h] at hmemI; exact absurd hmemI List.not_mem_nil
    | cons _ _ => simp
  unfold crossStep2
  have hterm := term_le_sumN
    (fun r => (listInter (lenDiffsDedup p P (r + 1)) (lenDiffsDedup p P (r + 3))).length)
    (L - 1) (p - 2) (by omega)
  have he1 : L - 1 + 1 = L := by omega
  have he3 : L - 1 + 3 = L + 2 := by omega
  rw [he1, he3] at hterm
  exact Nat.le_trans hlen1 hterm

/-- Universal `(L = 2, L' = 4)` explicit collision witness verifier for `primeAP p d`. -/
private theorem crossStep2_pos_of_len2_witness
    (p d i j : Nat) (q1 r1 q2 r2 q3 r3 q4 r4 q5 r5 q6 r6 : Nat)
    (hi : i + 2 ≤ p) (hj : j + 4 ≤ p)
    (hb1 : r1 < p) (he1 : d * (i + 1) = q1 * p + r1)
    (hb2 : r2 < p) (he2 : d * (i + 2) = q2 * p + r2)
    (hb3 : r3 < p) (he3 : d * (j + 1) = q3 * p + r3)
    (hb4 : r4 < p) (he4 : d * (j + 2) = q4 * p + r4)
    (hb5 : r5 < p) (he5 : d * (j + 3) = q5 * p + r5)
    (hb6 : r6 < p) (he6 : d * (j + 4) = q6 * p + r6)
    (hsum : r1 + r2 = r3 + r4 + r5 + r6 + 3) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  have hm1 := mod_eq_of_quot_rem p (d * (i + 1)) q1 r1 hb1 he1
  have hm2 := mod_eq_of_quot_rem p (d * (i + 2)) q2 r2 hb2 he2
  have hm3 := mod_eq_of_quot_rem p (d * (j + 1)) q3 r3 hb3 he3
  have hm4 := mod_eq_of_quot_rem p (d * (j + 2)) q4 r4 hb4 he4
  have hm5 := mod_eq_of_quot_rem p (d * (j + 3)) q5 r5 hb5 he5
  have hm6 := mod_eq_of_quot_rem p (d * (j + 4)) q6 r6 hb6 he6
  have hp1 : primeAP p d i = 1 + r1 := by unfold primeAP; rw [hm1]
  have hp2 : primeAP p d (i + 1) = 1 + r2 := by
    unfold primeAP; have a1 : i + 1 + 1 = i + 2 := by omega
    rw [a1, hm2]
  have hp3 : primeAP p d j = 1 + r3 := by unfold primeAP; rw [hm3]
  have hp4 : primeAP p d (j + 1) = 1 + r4 := by
    unfold primeAP; have a1 : j + 1 + 1 = j + 2 := by omega
    rw [a1, hm4]
  have hp5 : primeAP p d (j + 2) = 1 + r5 := by
    unfold primeAP; have a2 : j + 2 + 1 = j + 3 := by omega
    rw [a2, hm5]
  have hp6 : primeAP p d (j + 3) = 1 + r6 := by
    unfold primeAP; have a3 : j + 3 + 1 = j + 4 := by omega
    rw [a3, hm6]
  let P := oddPrefix (primeAP p d)
  have hs2 : P (i + 2) - P i = 2 * ((r1 + r2 : Nat) : Int) + 6 := by
    have s0 := oddPrefix_step_eq (primeAP p d) i
    have s1 := oddPrefix_step_eq (primeAP p d) (i + 1)
    rw [hp1] at s0; rw [hp2] at s1
    have a1 : i + 1 + 1 = i + 2 := by omega
    rw [a1] at s1
    dsimp only [P] at s0 s1 ⊢; omega
  have hs4 : P (j + 4) - P j = 2 * ((r3 + r4 + r5 + r6 : Nat) : Int) + 12 := by
    have s0 := oddPrefix_step_eq (primeAP p d) j
    have s1 := oddPrefix_step_eq (primeAP p d) (j + 1)
    have s2 := oddPrefix_step_eq (primeAP p d) (j + 2)
    have s3 := oddPrefix_step_eq (primeAP p d) (j + 3)
    rw [hp3] at s0; rw [hp4] at s1; rw [hp5] at s2; rw [hp6] at s3
    have a1 : j + 1 + 1 = j + 2 := by omega
    have a2 : j + 2 + 1 = j + 3 := by omega
    have a3 : j + 3 + 1 = j + 4 := by omega
    rw [a1] at s1; rw [a2] at s2; rw [a3] at s3
    dsimp only [P] at s0 s1 s2 s3 ⊢; omega
  have heq : P (i + 2) - P i = P (j + 4) - P j := by rw [hs2, hs4]; omega
  exact crossStep2_pos_of_eq_run p 2 i j P (by omega) (by omega) hi hj heq

private theorem primeAP_23_q3_pos (d : Nat)
    (hd6 : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 14 ∨ d = 15 ∨ d = 16) :
    1 ≤ crossStep2 23 (oddPrefix (primeAP 23 d)) := by
  rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact crossStep2_pos_of_eq_run 23 2 13 19 (oddPrefix (primeAP 23 6))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crossStep2_pos_of_eq_run 23 3 0 6 (oddPrefix (primeAP 23 7))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crossStep2_pos_of_eq_run 23 2 12 2 (oddPrefix (primeAP 23 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crossStep2_pos_of_eq_run 23 2 17 3 (oddPrefix (primeAP 23 14))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crossStep2_pos_of_eq_run 23 2 2 13 (oddPrefix (primeAP 23 15))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact crossStep2_pos_of_eq_run 23 3 19 11 (oddPrefix (primeAP 23 16))
      (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem primeAP_ge29_q3_rem1 (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (h : 3 * d = p - 1 ∨ 3 * d = p + 1 ∨ 3 * d = 2 * p - 1 ∨ 3 * d = 2 * p + 1) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  rcases h with h1 | h2 | h3 | h4
  · let k := (p - 31) / 6
    have hp_k : p = 6 * k + 31 := by dsimp [k]; omega
    have hd_k : d = 2 * k + 10 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (6 * k + 31) (2 * k + 10)
      (6 * k + 4) (6 * k + 18) (2 * k + 1) (2 * k + 19) (2 * k + 1) (4 * k + 29)
      (2 * k + 6) (0 * k + 4) (2 * k + 6) (2 * k + 14) (2 * k + 6) (4 * k + 24) (2 * k + 7) (0 * k + 3) <;>
      first | omega | grind
  · let k := (p - 29) / 6
    have hp_k : p = 6 * k + 29 := by dsimp [k]; omega
    have hd_k : d = 2 * k + 10 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (6 * k + 29) (2 * k + 10)
      12 2 4 (2 * k + 14) 4 (4 * k + 24) 1 1 1 (2 * k + 11) 1 (4 * k + 21) 2 2 <;>
      first | omega | grind
  · let k := (p - 29) / 6
    have hp_k : p = 6 * k + 29 := by dsimp [k]; omega
    have hd_k : d = 4 * k + 19 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (6 * k + 29) (4 * k + 19)
      (6 * k + 2) (6 * k + 16) (4 * k + 1) (4 * k + 28) (4 * k + 2) (2 * k + 18)
      (4 * k + 11) 4 (4 * k + 11) (4 * k + 23) (4 * k + 12) (2 * k + 13) (4 * k + 13) 3 <;>
      first | omega | grind
  · let k := (p - 31) / 6
    have hp_k : p = 6 * k + 31 := by dsimp [k]; omega
    have hd_k : d = 4 * k + 21 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (6 * k + 31) (4 * k + 21)
      12 2 8 (4 * k + 25) 9 (2 * k + 15) 2 1 2 (4 * k + 22) 3 (2 * k + 12) 4 2 <;>
      first | omega | grind

private theorem primeAP_ge29_q3_rem2a (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (h : 3 * d = p - 2 ∨ 3 * d = p + 2) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  rcases h with h5 | h6
  · by_cases hm12 : p % 12 = 11
    · let k := (p - 35) / 12
      have hp_k : p = 12 * k + 35 := by dsimp [k]; omega
      have hd_k : d = 4 * k + 11 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 35) (4 * k + 11)
        (3 * k + 1) (6 * k + 13) (1 * k + 0) (6 * k + 22) (1 * k + 0) (10 * k + 33)
        (2 * k + 4) (4 * k + 14) (2 * k + 4) (8 * k + 25) (2 * k + 5) 1 (2 * k + 5) (4 * k + 12) <;>
        first | omega | grind
    · let k := (p - 29) / 12
      have hp_k : p = 12 * k + 29 := by dsimp [k]; omega
      have hd_k : d = 4 * k + 9 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 29) (4 * k + 9)
        (9 * k + 14) (6 * k + 10) (3 * k + 4) (6 * k + 19) (3 * k + 4) (10 * k + 28)
        (2 * k + 3) (4 * k + 12) (2 * k + 3) (8 * k + 21) (2 * k + 4) 1 (2 * k + 4) (4 * k + 10) <;>
        first | omega | grind
  · by_cases hm12 : p % 12 = 1
    · let k := (p - 37) / 12
      have hp_k : p = 12 * k + 37 := by dsimp [k]; omega
      have hd_k : d = 4 * k + 13 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 37) (4 * k + 13)
        (3 * k + 15) 0 (1 * k + 5) (6 * k + 23) (1 * k + 5) (10 * k + 36)
        0 (4 * k + 13) 0 (8 * k + 26) 1 2 1 (4 * k + 15) <;>
        first | omega | grind
    · let k := (p - 31) / 12
      have hp_k : p = 12 * k + 31 := by dsimp [k]; omega
      have hd_k : d = 4 * k + 11 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 31) (4 * k + 11)
        (9 * k + 26) (6 * k + 14) (3 * k + 9) (6 * k + 18) (3 * k + 9) (10 * k + 29)
        (2 * k + 5) (4 * k + 10) (2 * k + 5) (8 * k + 21) (2 * k + 6) 1 (2 * k + 6) (4 * k + 12) <;>
        first | omega | grind

private theorem primeAP_ge29_q3_rem2b (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (h : 3 * d = 2 * p - 2 ∨ 3 * d = 2 * p + 2) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  rcases h with h7 | h8
  · by_cases hm12 : p % 12 = 1
    · let k := (p - 37) / 12
      have hp_k : p = 12 * k + 37 := by dsimp [k]; omega
      have hd_k : d = 8 * k + 24 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 37) (8 * k + 24)
        (9 * k + 18) (6 * k + 13) (6 * k + 12) (2 * k + 12) (6 * k + 12) (10 * k + 36)
        (4 * k + 9) 3 (4 * k + 9) (8 * k + 27) (4 * k + 10) (4 * k + 14) (4 * k + 11) 1 <;>
        first | omega | grind
    · let k := (p - 31) / 12
      have hp_k : p = 12 * k + 31 := by dsimp [k]; omega
      have hd_k : d = 8 * k + 20 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 31) (8 * k + 20)
        (3 * k + 2) (6 * k + 12) (2 * k + 1) (10 * k + 29) (2 * k + 2) (6 * k + 18)
        (4 * k + 8) (4 * k + 12) (4 * k + 9) 1 (4 * k + 9) (8 * k + 21) (4 * k + 10) (4 * k + 10) <;>
        first | omega | grind
  · by_cases hm12 : p % 12 = 11
    · let k := (p - 35) / 12
      have hp_k : p = 12 * k + 35 := by dsimp [k]; omega
      have hd_k : d = 8 * k + 24 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 35) (8 * k + 24)
        (9 * k + 31) (6 * k + 17) (6 * k + 21) (10 * k + 33) (6 * k + 22) (6 * k + 22)
        (4 * k + 12) (4 * k + 12) (4 * k + 13) 1 (4 * k + 13) (8 * k + 25) (4 * k + 14) (4 * k + 14) <;>
        first | omega | grind
    · let k := (p - 29) / 12
      have hp_k : p = 12 * k + 29 := by dsimp [k]; omega
      have hd_k : d = 8 * k + 20 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (12 * k + 29) (8 * k + 20)
        (3 * k + 12) (6 * k + 14) (2 * k + 8) (10 * k + 28) (2 * k + 9) (6 * k + 19)
        (4 * k + 10) (4 * k + 10) (4 * k + 11) 1 (4 * k + 11) (8 * k + 21) (4 * k + 12) (4 * k + 12) <;>
        first | omega | grind

private theorem primeAP_ge29_q3_rem4a (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (h9 : 3 * d = p - 4) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  by_cases hm24_1 : p % 24 = 1
  · let k := (p - 49) / 24
    have hp_k : p = 24 * k + 49 := by dsimp [k]; omega
    have hd_k : d = 8 * k + 15 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (24 * k + 49) (8 * k + 15)
      (15 * k + 24) (12 * k + 20) (5 * k + 7) (12 * k + 32) (5 * k + 7) (20 * k + 47)
      (4 * k + 6) (8 * k + 21) (4 * k + 6) (16 * k + 36) (4 * k + 7) 2 (4 * k + 7) (8 * k + 17) <;>
      first | omega | grind
  · by_cases hm24_13 : p % 24 = 13
    · let k := (p - 37) / 24
      have hp_k : p = 24 * k + 37 := by dsimp [k]; omega
      have hd_k : d = 8 * k + 11 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (24 * k + 37) (8 * k + 11)
        (15 * k + 18) (18 * k + 24) (5 * k + 5) (12 * k + 24) (5 * k + 5) (20 * k + 35)
        (6 * k + 7) (8 * k + 16) (6 * k + 7) (16 * k + 27) (6 * k + 8) 1 (6 * k + 8) (8 * k + 12) <;>
        first | omega | grind
    · by_cases hm24_7 : p % 24 = 7
      · let k := (p - 31) / 24
        have hp_k : p = 24 * k + 31 := by dsimp [k]; omega
        have hd_k : d = 8 * k + 9 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (24 * k + 31) (8 * k + 9)
          (21 * k + 22) (6 * k + 4) (7 * k + 6) (12 * k + 21) (7 * k + 6) (20 * k + 30)
          (2 * k + 1) (8 * k + 14) (2 * k + 1) (16 * k + 23) (2 * k + 2) 1 (2 * k + 2) (8 * k + 10) <;>
          first | omega | grind
      · let k := (p - 43) / 24
        have hp_k : p = 24 * k + 43 := by dsimp [k]; omega
        have hd_k : d = 8 * k + 13 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (24 * k + 43) (8 * k + 13)
          (9 * k + 11) (6 * k + 7) (3 * k + 3) (12 * k + 27) (3 * k + 3) (20 * k + 40)
          (2 * k + 2) (8 * k + 18) (2 * k + 2) (16 * k + 31) (2 * k + 3) 1 (2 * k + 3) (8 * k + 14) <;>
          first | omega | grind

private theorem primeAP_ge29_q3_rem4b (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (h10 : 3 * d = 2 * p - 4) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  by_cases hm24_5 : p % 24 = 5
  · let k := (p - 29) / 24
    have hp_k : p = 24 * k + 29 := by dsimp [k]; omega
    have hd_k : d = 16 * k + 18 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (24 * k + 29) (16 * k + 18)
      (15 * k + 15) (18 * k + 19) (10 * k + 9) (20 * k + 27) (10 * k + 10) (12 * k + 16)
      (12 * k + 12) (8 * k + 12) (12 * k + 13) 1 (12 * k + 13) (16 * k + 19) (12 * k + 14) (8 * k + 8) <;>
      first | omega | grind
  · by_cases hm24_17 : p % 24 = 17
    · let k := (p - 41) / 24
      have hp_k : p = 24 * k + 41 := by dsimp [k]; omega
      have hd_k : d = 16 * k + 26 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (24 * k + 41) (16 * k + 26)
        (15 * k + 21) (12 * k + 17) (10 * k + 13) (20 * k + 39) (10 * k + 14) (12 * k + 24)
        (8 * k + 11) (8 * k + 17) (8 * k + 12) 2 (8 * k + 12) (16 * k + 28) (8 * k + 13) (8 * k + 13) <;>
        first | omega | grind
    · by_cases hm24_23 : p % 24 = 23
      · let k := (p - 47) / 24
        have hp_k : p = 24 * k + 47 := by dsimp [k]; omega
        have hd_k : d = 16 * k + 30 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (24 * k + 47) (16 * k + 30)
          (21 * k + 34) (6 * k + 7) (14 * k + 22) (4 * k + 16) (14 * k + 22) (20 * k + 46)
          (4 * k + 5) 5 (4 * k + 5) (16 * k + 35) (4 * k + 6) (8 * k + 18) (4 * k + 7) 1 <;>
          first | omega | grind
      · let k := (p - 35) / 24
        have hp_k : p = 24 * k + 35 := by dsimp [k]; omega
        have hd_k : d = 16 * k + 22 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (24 * k + 35) (16 * k + 22)
          (9 * k + 10) (6 * k + 6) (6 * k + 6) (20 * k + 32) (6 * k + 7) (12 * k + 19)
          (4 * k + 4) (8 * k + 14) (4 * k + 5) 1 (4 * k + 5) (16 * k + 23) (4 * k + 6) (8 * k + 10) <;>
          first | omega | grind

private theorem primeAP_ge29_q3_rem5a (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (hp_mod5 : p % 5 ≠ 0) (h11 : 3 * d = p - 5) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  by_cases hm30_11 : p % 30 = 11
  · let k := (p - 41) / 30
    have hp_k : p = 30 * k + 41 := by dsimp [k]; omega
    have hd_k : d = 10 * k + 12 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (30 * k + 41) (10 * k + 12)
      (24 * k + 25) (6 * k + 3) (8 * k + 7) (10 * k + 25) (8 * k + 7) (20 * k + 37)
      (2 * k + 1) 7 (2 * k + 1) (10 * k + 19) (2 * k + 1) (20 * k + 31) (2 * k + 2) 2 <;>
      first | omega | grind
  · by_cases hm30_17 : p % 30 = 17
    · let k := (p - 47) / 30
      have hp_k : p = 30 * k + 47 := by dsimp [k]; omega
      have hd_k : d = 10 * k + 14 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (30 * k + 47) (10 * k + 14)
        (18 * k + 18) (6 * k + 3) (6 * k + 5) (10 * k + 31) (6 * k + 5) (20 * k + 45)
        (2 * k + 1) 9 (2 * k + 1) (10 * k + 23) (2 * k + 1) (20 * k + 37) (2 * k + 2) 4 <;>
        first | omega | grind
    · by_cases hm30_23 : p % 30 = 23
      · let k := (p - 53) / 30
        have hp_k : p = 30 * k + 53 := by dsimp [k]; omega
        have hd_k : d = 10 * k + 16 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (30 * k + 53) (10 * k + 16)
          (6 * k + 4) (6 * k + 6) (2 * k + 1) (10 * k + 27) (2 * k + 1) (20 * k + 43)
          (2 * k + 2) 6 (2 * k + 2) (10 * k + 22) (2 * k + 2) (20 * k + 38) (2 * k + 3) 1 <;>
          first | omega | grind
      · let k := (p - 29) / 30
        have hp_k : p = 30 * k + 29 := by dsimp [k]; omega
        have hd_k : d = 10 * k + 8 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (30 * k + 29) (10 * k + 8)
          (12 * k + 5) (12 * k + 7) (4 * k + 1) (10 * k + 19) (4 * k + 1) (20 * k + 27)
          (4 * k + 2) 6 (4 * k + 2) (10 * k + 14) (4 * k + 2) (20 * k + 22) (4 * k + 3) 1 <;>
          first | omega | grind

private theorem primeAP_ge29_q3_rem5b (p d : Nat) (hp29 : 29 ≤ p) (hp_odd : p % 2 = 1)
    (hp_mod5 : p % 5 ≠ 0) (h12 : 3 * d = 2 * p - 5) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
  by_cases hm30_1 : p % 30 = 1
  · let k := (p - 31) / 30
    have hp_k : p = 30 * k + 31 := by dsimp [k]; omega
    have hd_k : d = 20 * k + 19 := by omega
    rw [hp_k, hd_k]
    apply crossStep2_pos_of_len2_witness (30 * k + 31) (20 * k + 19)
      (18 * k + 12) (18 * k + 14) (12 * k + 7) (20 * k + 30) (12 * k + 8) (10 * k + 18)
      (12 * k + 9) 6 (12 * k + 9) (20 * k + 25) (12 * k + 10) (10 * k + 13) (12 * k + 11) 1 <;>
      first | omega | grind
  · by_cases hm30_7 : p % 30 = 7
    · let k := (p - 37) / 30
      have hp_k : p = 30 * k + 37 := by dsimp [k]; omega
      have hd_k : d = 20 * k + 23 := by omega
      rw [hp_k, hd_k]
      apply crossStep2_pos_of_len2_witness (30 * k + 37) (20 * k + 23)
        (12 * k + 7) (18 * k + 17) (8 * k + 4) (20 * k + 36) (8 * k + 5) (10 * k + 22)
        (12 * k + 11) 7 (12 * k + 11) (20 * k + 30) (12 * k + 12) (10 * k + 16) (12 * k + 13) 2 <;>
        first | omega | grind
    · by_cases hm30_13 : p % 30 = 13
      · let k := (p - 43) / 30
        have hp_k : p = 30 * k + 43 := by dsimp [k]; omega
        have hd_k : d = 20 * k + 27 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (30 * k + 43) (20 * k + 27)
          (6 * k + 2) (6 * k + 4) (4 * k + 1) (20 * k + 38) (4 * k + 2) (10 * k + 22)
          (4 * k + 3) 6 (4 * k + 3) (20 * k + 33) (4 * k + 4) (10 * k + 17) (4 * k + 5) 1 <;>
          first | omega | grind
      · have h3 : p % 3 = 1 := by omega
        have hm30_19 : p % 30 = 19 := by clear h12; omega
        let k := (p - 49) / 30
        have hp_k : p = 30 * k + 49 := by
          clear h12 h3 hp_mod5 hp_odd hm30_1 hm30_7 hm30_13
          dsimp [k]; omega
        have hd_k : d = 20 * k + 31 := by omega
        rw [hp_k, hd_k]
        apply crossStep2_pos_of_len2_witness (30 * k + 49) (20 * k + 31)
          (30 * k + 40) (6 * k + 4) (20 * k + 25) (20 * k + 46) (20 * k + 26) (10 * k + 28)
          (4 * k + 3) 8 (4 * k + 3) (20 * k + 39) (4 * k + 4) (10 * k + 21) (4 * k + 5) 3 <;>
          first | omega | grind

/-- **Theorem 4.5 (`primeAP_no_perfect_ge_23`, Scope: `ODD-DESIGN` / `FAM-70 ✓`):**
    For EVERY prime `p ≥ 23` and EVERY `1 ≤ d < p`:
      `1 ≤ crossStep2 p (oddPrefix (primeAP p d))`,
      `1 ≤ totalColl p (oddPrefix (primeAP p d))`, and
      `distinctDiffCount p (oddPrefix (primeAP p d)) < p * (p + 1) / 2`
    (no prime `p ≥ 23` admits a zero-collision `primeAP` arrangement in `2v + 1`). -/
theorem primeAP_no_perfect_ge_23 (p d : Nat)
    (hp : IsPrimeNat p) (hp23 : 23 ≤ p) (hd1 : 1 ≤ d) (hdp : d < p) :
    1 ≤ crossStep2 p (oddPrefix (primeAP p d)) ∧
    1 ≤ totalColl p (oddPrefix (primeAP p d)) ∧
    2 * distinctDiffCount p (oddPrefix (primeAP p d)) < p * p + p := by
  have hcs_pos : 1 ≤ crossStep2 p (oddPrefix (primeAP p d)) := by
    have hp_odd : p % 2 = 1 := by
      by_cases h0 : p % 2 = 0
      · exfalso; have := hp.2 2 (Nat.dvd_of_mod_eq_zero h0); omega
      · omega
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0; have := hp.2 3 (Nat.dvd_of_mod_eq_zero h0); omega
    have hp_mod5 : p % 5 ≠ 0 := by
      intro h0; have := hp.2 5 (Nat.dvd_of_mod_eq_zero h0); omega
    have ⟨_, _, hClass⟩ := primeAP_len1_len3_outside_q3_band p d hp hp_odd hd1 hdp
    have hc13_le_cs : (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) 1)
        (lenDiffsDedup p (oddPrefix (primeAP p d)) 3)).length ≤
        crossStep2 p (oddPrefix (primeAP p d)) := by
      unfold crossStep2
      exact term_le_sumN
        (fun r => (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) (r + 1))
          (lenDiffsDedup p (oddPrefix (primeAP p d)) (r + 3))).length)
        0 (p - 2) (by omega)
    rcases hClass (by omega) with hc13_pos | h12
    · exact Nat.le_trans hc13_pos hc13_le_cs
    by_cases hp_eq23 : p = 23
    · subst hp_eq23
      exact primeAP_23_q3_pos d (by
        rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    have hp29 : 29 ≤ p := by omega
    rcases h12 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · exact primeAP_ge29_q3_rem1 p d hp29 hp_odd (Or.inl h1)
    · exact primeAP_ge29_q3_rem1 p d hp29 hp_odd (Or.inr (Or.inl h2))
    · exact primeAP_ge29_q3_rem1 p d hp29 hp_odd (Or.inr (Or.inr (Or.inl h3)))
    · exact primeAP_ge29_q3_rem1 p d hp29 hp_odd (Or.inr (Or.inr (Or.inr h4)))
    · exact primeAP_ge29_q3_rem2a p d hp29 hp_odd (Or.inl h5)
    · exact primeAP_ge29_q3_rem2a p d hp29 hp_odd (Or.inr h6)
    · exact primeAP_ge29_q3_rem2b p d hp29 hp_odd (Or.inl h7)
    · exact primeAP_ge29_q3_rem2b p d hp29 hp_odd (Or.inr h8)
    · exact primeAP_ge29_q3_rem4a p d hp29 hp_odd h9
    · exact primeAP_ge29_q3_rem4b p d hp29 hp_odd h10
    · exact primeAP_ge29_q3_rem5a p d hp29 hp_odd hp_mod5 h11
    · exact primeAP_ge29_q3_rem5b p d hp29 hp_odd hp_mod5 h12
  have hfor := totalColl_ge_sameLen_add_crossStep2 p (oddPrefix (primeAP p d))
  have htri := two_mul_distinctDiffCount_add_totalColl p (oddPrefix (primeAP p d))
  exact ⟨hcs_pos, by omega, by omega⟩

private theorem nodup_countP_le_one {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (K : List α), K.Nodup → ∀ (s : α), K.countP (· == s) ≤ 1
  | [], _, _ => by simp
  | x :: xs, hnd, s => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases hxs_eq : x = s
    · subst hxs_eq
      have h0 : xs.countP (· == x) = 0 := by
        by_cases h : xs.countP (· == x) = 0
        · exact h
        · exact absurd ((countP_mem_pos xs x).mpr (by omega)) hx
      simp [h0]
    · have hbf : (x == s) = false := by
        cases hc : (x == s)
        · rfl
        · exact False.elim (hxs_eq (beq_iff_eq.mp hc))
      rw [hbf]
      simpa using nodup_countP_le_one xs hxs s

private theorem sumN_le_one_of_pairwise_zero : ∀ (m : Nat) (g : Nat → Nat),
    (∀ r, r < m → g r ≤ 1) →
    (∀ r2, r2 < m → ∀ r1, r1 < r2 → g r1 = 0 ∨ g r2 = 0) →
    sumN m g ≤ 1
  | 0, _, _, _ => by simp [sumN]
  | m + 1, g, hle1, hpair => by
    simp only [sumN]
    by_cases hgm : g m = 0
    · rw [hgm, Nat.add_zero]
      exact sumN_le_one_of_pairwise_zero m g
        (fun r hr => hle1 r (by omega))
        (fun r2 hr2 r1 hr1 => hpair r2 (by omega) r1 hr1)
    · have hgm1 : g m ≤ 1 := hle1 m (by omega)
      have h0_all : ∀ r, r < m → g r = 0 := by
        intro r hr
        rcases hpair m (by omega) r hr with h1 | h2
        · exact h1
        · exact absurd h2 hgm
      have hsum0 : sumN m g = 0 := by
        rw [sumN_congr m g (fun _ => 0) h0_all]
        clear hle1 hpair hgm hgm1 h0_all
        induction m with
        | zero => rfl
        | succ k ih => simp [sumN, ih]
      omega

private def checkPrimeAPCrossDisjoint (p d : Nat) : Bool :=
  (List.range p).all fun r2 =>
    (List.range r2).all fun r1 =>
      ((r2 - r1) % 2 != 0) ||
      ((List.range (p - r1)).all fun i1 =>
        (List.range (p - r2)).all fun i2 =>
          2 * rangeSum (primeAP p d) i1 (r1 + 1) + (r1 + 1) !=
          2 * rangeSum (primeAP p d) i2 (r2 + 1) + (r2 + 1))

private theorem primeAP_totalColl_zero_of_crossDisjoint (p d : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p)
    (hchk : checkPrimeAPCrossDisjoint p d = true) :
    totalColl p (oddPrefix (primeAP p d)) = 0 := by
  let P := oddPrefix (primeAP p d)
  have hDiffNat : ∀ i L, P (i + L) - P i =
      ((2 * rangeSum (primeAP p d) i L + L : Nat) : Int) := by
    intro i L
    dsimp only [P]
    rw [oddPrefix_eq, oddPrefix_eq]
    have h := E34OE.rangeSum_add (primeAP p d) 0 i L
    simp only [Nat.zero_add] at h
    rw [h]; push_cast; grind
  have hCntLe1 : ∀ s : Int, (allDiffs p P).countP (· == s) ≤ 1 := by
    intro s
    rw [allDiffs_countP_eq_sum_lenDiffs p P s]
    apply sumN_le_one_of_pairwise_zero p (fun r => (lenDiffs p P (r + 1)).countP (· == s))
    · intro r hr
      have hNd := (primeAP_len_mod2p_injective p d (r + 1) hp hp_odd hd1 hdp (by omega) (by omega)).2.1
      exact nodup_countP_le_one _ hNd s
    · intro r2 hr2 r1 hr1
      by_cases h1 : (lenDiffs p P (r1 + 1)).countP (· == s) = 0
      · exact Or.inl h1
      · by_cases h2 : (lenDiffs p P (r2 + 1)).countP (· == s) = 0
        · exact Or.inr h2
        · exfalso
          have hm1 : s ∈ lenDiffs p P (r1 + 1) := (countP_mem_pos _ s).mpr (by omega)
          have hm2 : s ∈ lenDiffs p P (r2 + 1) := (countP_mem_pos _ s).mpr (by omega)
          unfold lenDiffs at hm1 hm2
          obtain ⟨i1, hi1_mem, hs1⟩ := List.mem_map.mp hm1
          obtain ⟨i2, hi2_mem, hs2⟩ := List.mem_map.mp hm2
          have hi1 : i1 < p - r1 := by have := List.mem_range.mp hi1_mem; omega
          have hi2 : i2 < p - r2 := by have := List.mem_range.mp hi2_mem; omega
          have heq_int : P (i1 + (r1 + 1)) - P i1 = P (i2 + (r2 + 1)) - P i2 := hs1.trans hs2.symm
          rw [hDiffNat i1 (r1 + 1), hDiffNat i2 (r2 + 1)] at heq_int
          have heq_nat : 2 * rangeSum (primeAP p d) i1 (r1 + 1) + (r1 + 1) =
              2 * rangeSum (primeAP p d) i2 (r2 + 1) + (r2 + 1) := Int.ofNat.inj heq_int
          have hpar0 : (r2 - r1) % 2 = 0 := by omega
          unfold checkPrimeAPCrossDisjoint at hchk
          have ha1 := (List.all_eq_true.mp hchk) r2 (List.mem_range.mpr hr2)
          have ha2 := (List.all_eq_true.mp ha1) r1 (List.mem_range.mpr hr1)
          have hpar_false : ((r2 - r1) % 2 != 0) = false := by simp [hpar0]
          rw [hpar_false, Bool.false_or] at ha2
          have ha3 := (List.all_eq_true.mp ha2) i1 (List.mem_range.mpr hi1)
          have ha4 := (List.all_eq_true.mp ha3) i2 (List.mem_range.mpr hi2)
          simp [heq_nat] at ha4
  unfold totalColl
  rw [list_excess_eq_sum_over_cover (allDiffs p P).eraseDups (allDiffs p P)
    (E34TwoAxis.eraseDups_nodup _) (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr hx)]
  have hmap0 : ((allDiffs p P).eraseDups.map fun s => (allDiffs p P).countP (· == s) - 1) =
      ((allDiffs p P).eraseDups.map fun _ => 0) := by
    apply List.map_congr_left; intro s _
    have := hCntLe1 s; omega
  rw [hmap0, list_sum_map_const_nat]; simp

/-- **Theorem 4.6 (`primeAP_perfect_iff_le_19`, Scope: `ODD-DESIGN` / `FAM-70 ✓`):**
    **Complete Classification of Perfect Prime-AP Odd Permutations:**
    For EVERY prime `p` (`IsPrimeNat p`), a zero-collision `primeAP p d` (`1 ≤ d < p`) in `2v + 1`
    exists IF AND ONLY IF `p ∈ {2, 3, 5, 7, 11, 13, 17, 19}`! -/
theorem primeAP_perfect_iff_le_19 (p : Nat) (hp : IsPrimeNat p) :
    (∃ d, 1 ≤ d ∧ d < p ∧ totalColl p (oddPrefix (primeAP p d)) = 0) ↔
    (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19) := by
  constructor
  · rintro ⟨d, hd1, hdp, h0⟩
    by_cases hge23 : 23 ≤ p
    · have := (primeAP_no_perfect_ge_23 p d hp hge23 hd1 hdp).2.1
      omega
    · have hp2 : 2 ≤ p := hp.1
      have hnot_even : 2 < p → p % 2 ≠ 0 := by
        intro hgt hev
        have := hp.2 2 (Nat.dvd_of_mod_eq_zero hev)
        omega
      have hnot_3 : 3 < p → p % 3 ≠ 0 := by
        intro hgt hm3
        have := hp.2 3 (Nat.dvd_of_mod_eq_zero hm3)
        omega
      by_cases hgt3 : 3 < p
      · have := hnot_even (by omega)
        have := hnot_3 hgt3
        omega
      · omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨4, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨8, by decide, by decide, by decide⟩
    · exact ⟨5, by decide, by decide,
        primeAP_totalColl_zero_of_crossDisjoint 17 5 hp (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨11, by decide, by decide,
        primeAP_totalColl_zero_of_crossDisjoint 19 11 hp (by decide) (by decide) (by decide) (by decide)⟩

/-- **Theorem 4.7 (`primeAP_all_slopes_coll_growth`, Scope: `ODD-DESIGN` / `FAM-70 ✓`):**
    **Unconditional All-Slope `Ω(p^{1/4})` Collision Growth for `primeAP(p, d)`:**
    Pinching Theorem 4.4 (`r₃ ≤ 3 * totalColl + 5`) against `primeAP_dirichlet_qblock_odd_below_half`
    at `q = 3, r = r₃` proves that for EVERY odd prime `p` and EVERY `1 ≤ d < p` (ZERO slope
    hypothesis — covering bounded rationals, `⌊√p⌋`, primitive roots, and golden-ratio slopes
    simultaneously!):
      `p² ≤ 67947724800000 * C * (C + 1)⁴ + 54358179840288 * (C + 1)⁴ * p`
    where `C := totalColl p (oddPrefix (primeAP p d))`. -/
theorem primeAP_all_slopes_coll_growth (p d : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p) :
    let C := totalColl p (oddPrefix (primeAP p d))
    p * p ≤ 67947724800000 * C * (C + 1) ^ 4 + 54358179840288 * (C + 1) ^ 4 * p := by
  intro C
  have hp3 : 3 ≤ p := by have := hp.1; omega
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have h1 : 1 ≤ (C + 1) ^ 4 := Nat.pow_pos (by omega)
    have h2 : 54358179840288 * 1 * 3 ≤ 54358179840288 * (C + 1) ^ 4 * 3 :=
      Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left _ h1)
    omega
  have hp5 : 5 ≤ p := by omega
  let rem := (3 * d) % p
  have hrem_lt : rem < p := Nat.mod_lt _ (by omega)
  have hrem_pos : 1 ≤ rem := by
    by_cases h0 : rem = 0
    · exfalso
      have hdvd : p ∣ 3 * d := Nat.dvd_of_mod_eq_zero h0
      rcases isPrimeNat_dvd_mul p 3 d hp hdvd with h3 | hd
      · have := Nat.le_of_dvd (by omega) h3; omega
      · have := Nat.le_of_dvd (by omega) hd; omega
    · omega
  let r3 := min rem (p - rem)
  have hr1 : 1 ≤ r3 := by dsimp [r3]; omega
  have hrp : r3 < p := by dsimp [r3]; omega
  have hdir : (3 * d) % p = r3 ∨ (3 * d) % p = p - r3 := by
    change rem = min rem (p - rem) ∨ rem = p - min rem (p - rem)
    by_cases hle : rem ≤ p - rem
    · left; omega
    · right; omega
  have hr3_bnd : r3 ≤ 3 * C + 5 := by
    have h1 := (primeAP_len1_len3_outside_q3_band p d hp hp_odd hd1 hdp).1
    have h2 : (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) 1)
        (lenDiffsDedup p (oddPrefix (primeAP p d)) 3)).length ≤
        crossStep2 p (oddPrefix (primeAP p d)) := by
      unfold crossStep2
      exact term_le_sumN
        (fun r => (listInter (lenDiffsDedup p (oddPrefix (primeAP p d)) (r + 1))
          (lenDiffsDedup p (oddPrefix (primeAP p d)) (r + 3))).length)
        0 (p - 2) (by omega)
    have h3 := totalColl_ge_sameLen_add_crossStep2 p (oddPrefix (primeAP p d))
    dsimp [r3, rem, C] at h1 ⊢; omega
  have hDirCeil := primeAP_dirichlet_qblock_odd_below_half p d 3 r3 hp hd1 hdp (by omega) hr1 hrp hdir
  dsimp only at hDirCeil
  let Q := 20 * 3 * (r3 + 3) ^ 2
  let S := distinctDiffCount p (oddPrefix (primeAP p d))
  have htri := two_mul_distinctDiffCount_add_totalColl p (oddPrefix (primeAP p d))
  have hmulS : 10 * Q ^ 4 * S + 10 * Q ^ 4 * C = 5 * Q ^ 4 * (p * p) + 5 * Q ^ 4 * p := by
    have h1 := congrArg (fun x => 5 * Q ^ 4 * x) htri
    dsimp [S, C] at h1 ⊢; grind
  have h2r4 : 2 * r3 ^ 4 ≤ 5 * Q ^ 4 := by
    have hleQ : r3 ≤ Q := by
      dsimp [Q]
      have : r3 ≤ (r3 + 3) * (r3 + 3) := Nat.le_trans (by omega : r3 ≤ r3 + 3)
        (Nat.le_mul_of_pos_right _ (by omega))
      have e : (r3 + 3) ^ 2 = (r3 + 3) * (r3 + 3) := by grind
      omega
    have := Nat.pow_le_pow_left hleQ 4
    omega
  have hsubQ : (5 * Q ^ 4 - 2 * r3 ^ 4) * (p * p) + 2 * r3 ^ 4 * (p * p) = 5 * Q ^ 4 * (p * p) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2r4]
  have hexpP : (13 * Q ^ 4 + 24 * 3 * (r3 + 3) * r3 ^ 4) * p =
      13 * Q ^ 4 * p + 72 * (r3 + 3) * r3 ^ 4 * p := by grind
  have hBase : 2 * r3 ^ 4 * (p * p) ≤ 10 * Q ^ 4 * C + (8 * Q ^ 4 + 72 * (r3 + 3) * r3 ^ 4) * p := by
    change 10 * Q ^ 4 * S ≤
      (5 * Q ^ 4 - 2 * r3 ^ 4) * (p * p) + (13 * Q ^ 4 + 24 * 3 * (r3 + 3) * r3 ^ 4) * p at hDirCeil
    have h58 : 5 * Q ^ 4 * p + 8 * Q ^ 4 * p = 13 * Q ^ 4 * p := by grind
    rw [hexpP] at hDirCeil
    rw [Nat.add_mul]
    omega
  -- Factor and bound Q^4 = 60^4 * (r3 + 3)^4 * (r3 + 3)^4 ≤ 13589544960000 * (C + 1)^4 * r3^4!
  have hQ4_eq : Q ^ 4 = 12960000 * (r3 + 3) ^ 4 * (r3 + 3) ^ 4 := by dsimp [Q]; grind
  have hb_r : (r3 + 3) ^ 4 ≤ 256 * r3 ^ 4 := by
    have h1 := Nat.pow_le_pow_left (by omega : r3 + 3 ≤ 4 * r3) 4
    have e : (4 * r3) ^ 4 = 256 * r3 ^ 4 := by grind
    omega
  have hb_C : (r3 + 3) ^ 4 ≤ 4096 * (C + 1) ^ 4 := by
    have h1 := Nat.pow_le_pow_left (by omega : r3 + 3 ≤ 8 * (C + 1)) 4
    have e : (8 * (C + 1)) ^ 4 = 4096 * (C + 1) ^ 4 := by grind
    omega
  have hQ4_le : Q ^ 4 ≤ 13589544960000 * (C + 1) ^ 4 * r3 ^ 4 := by
    rw [hQ4_eq]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 12960000 hb_r) hb_C
    grind
  have h72_le : 72 * (r3 + 3) * r3 ^ 4 ≤ 576 * (C + 1) ^ 4 * r3 ^ 4 := by
    have hc1 : C + 1 ≤ (C + 1) ^ 4 := by
      have hpos : 1 ≤ (C + 1) ^ 3 := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left (C + 1) hpos
      grind
    have h1 : 72 * (r3 + 3) ≤ 576 * (C + 1) := by omega
    have h2 : 576 * (C + 1) ≤ 576 * (C + 1) ^ 4 := Nat.mul_le_mul_left 576 hc1
    exact Nat.mul_le_mul_right (r3 ^ 4) (Nat.le_trans h1 h2)
  have hRHS_le : 10 * Q ^ 4 * C + (8 * Q ^ 4 + 72 * (r3 + 3) * r3 ^ 4) * p ≤
      2 * r3 ^ 4 * (67947724800000 * C * (C + 1) ^ 4 + 54358179840288 * (C + 1) ^ 4 * p) := by
    have t1 : 10 * Q ^ 4 * C ≤ 10 * (13589544960000 * (C + 1) ^ 4 * r3 ^ 4) * C :=
      Nat.mul_le_mul_right C (Nat.mul_le_mul_left 10 hQ4_le)
    have t2 : (8 * Q ^ 4 + 72 * (r3 + 3) * r3 ^ 4) * p ≤
        (8 * (13589544960000 * (C + 1) ^ 4 * r3 ^ 4) + 576 * (C + 1) ^ 4 * r3 ^ 4) * p :=
      Nat.mul_le_mul_right p (Nat.add_le_add (Nat.mul_le_mul_left 8 hQ4_le) h72_le)
    have halg : 10 * (13589544960000 * (C + 1) ^ 4 * r3 ^ 4) * C +
        (8 * (13589544960000 * (C + 1) ^ 4 * r3 ^ 4) + 576 * (C + 1) ^ 4 * r3 ^ 4) * p =
        2 * r3 ^ 4 * (67947724800000 * C * (C + 1) ^ 4 + 54358179840288 * (C + 1) ^ 4 * p) := by
      grind
    omega
  have hr4_pos : 0 < 2 * r3 ^ 4 := by
    have : 0 < r3 ^ 4 := Nat.pow_pos (by omega)
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hBase hRHS_le) hr4_pos

/-- **Theorem 4.8 (`primeAP_min_coll_tends_to_infinity`, Scope: `ODD-DESIGN` / `FAM-70 ✓`):**
    Uniformly over ALL slopes `1 ≤ d < p`, `min_{1 ≤ d < p} totalColl p (oddPrefix (primeAP p d)) → ∞`
    as `p → ∞`: for EVERY `M : Nat`, setting `P₀ := 122305904640288 * (M + 1)⁴ + 1`, every prime
    `p ≥ P₀` and every `1 ≤ d < p` satisfy `M ≤ totalColl p (oddPrefix (primeAP p d))`. -/
theorem primeAP_min_coll_tends_to_infinity (M : Nat) :
    let P0 := 122305904640288 * (M + 1) ^ 4 + 1
    ∀ p d : Nat, IsPrimeNat p → P0 ≤ p → 1 ≤ d → d < p →
      M ≤ totalColl p (oddPrefix (primeAP p d)) := by
  intro P0 p d hp hpP0 hd1 hdp
  have hp_gt2 : 2 < p := by
    have h1 : 1 ≤ (M + 1) ^ 4 := Nat.pow_pos (by omega)
    have h2 : 122305904640288 * 1 ≤ 122305904640288 * (M + 1) ^ 4 := Nat.mul_le_mul_left _ h1
    dsimp [P0] at hpP0; omega
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · exfalso; have := hp.2 2 (Nat.dvd_of_mod_eq_zero h0); omega
    · omega
  let C := totalColl p (oddPrefix (primeAP p d))
  by_cases hge : M ≤ C
  · exact hge
  · exfalso
    have hGrow := primeAP_all_slopes_coll_growth p d hp hp_odd hd1 hdp
    dsimp only at hGrow
    change p * p ≤ 67947724800000 * C * (C + 1) ^ 4 + 54358179840288 * (C + 1) ^ 4 * p at hGrow
    have hC4 : (C + 1) ^ 4 ≤ (M + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hCp : C ≤ p := by
      have h1 : M + 1 ≤ (M + 1) ^ 4 := by
        have hp3 : 1 ≤ (M + 1) ^ 3 := Nat.pow_pos (by omega)
        have := Nat.mul_le_mul_left (M + 1) hp3
        grind
      have h2 : M + 1 ≤ 122305904640288 * (M + 1) ^ 4 :=
        Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      dsimp [P0] at hpP0; omega
    have t1 : 67947724800000 * C * (C + 1) ^ 4 ≤ 67947724800000 * p * (M + 1) ^ 4 := by
      have a1 : 67947724800000 * C ≤ 67947724800000 * p := Nat.mul_le_mul_left _ hCp
      exact Nat.mul_le_mul a1 hC4
    have t2 : 54358179840288 * (C + 1) ^ 4 * p ≤ 54358179840288 * (M + 1) ^ 4 * p :=
      Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hC4)
    have hsum_lt : 67947724800000 * p * (M + 1) ^ 4 + 54358179840288 * (M + 1) ^ 4 * p < p * p := by
      have he : 67947724800000 * p * (M + 1) ^ 4 + 54358179840288 * (M + 1) ^ 4 * p =
          (122305904640288 * (M + 1) ^ 4) * p := by grind
      rw [he]
      have hltP : 122305904640288 * (M + 1) ^ 4 < p := by dsimp [P0] at hpP0; omega
      exact Nat.mul_lt_mul_of_pos_right hltP (by omega)
    omega

/-! ## Section 5: Axiom Audit (`[propext, Classical.choice, Quot.sound]` Strictly) -/

#print axioms E34LocalCrossLen.disjointWindows_countP_le
#print axioms E34LocalCrossLen.totalColl_disjoint_windows_superadditive
#print axioms E34LocalCrossLen.sameLenColl_disjoint_windows_superadditive
#print axioms E34LocalCrossLen.even_odd_coll_disjoint_windows_superadditive
#print axioms E34LocalCrossLen.slopeCrossStep2_eq_iff_rem_quot
#print axioms E34LocalCrossLen.slope_crossStep2_quotient_floors
#print axioms E34LocalCrossLen.slope_crossStep2At_exact_of_osc_lt_M
#print axioms E34LocalCrossLen.slope_crossStep2_exact_of_diam_lt_M
#print axioms E34LocalCrossLen.adaptive_multi_window_odd_ceiling
#print axioms E34LocalCrossLen.idPerm_adaptive_window_diam_lt_M
#print axioms E34LocalCrossLen.idPerm_two_window_restores_exact_quotPoly
#print axioms E34LocalCrossLen.oddPrefix_len1_complete_cover
#print axioms E34LocalCrossLen.oddPrefix_len1_len3_inter_ge_of_small_triples
#print axioms E34LocalCrossLen.oddPrefix_len_sum_sharp_bounds
#print axioms E34LocalCrossLen.oddPrefix_boundary_lengths_exact_quotPoly
#print axioms E34LocalCrossLen.sidon_breaks_len1_len3_quotPoly_rigidity
#print axioms E34LocalCrossLen.dirichlet_mod_approx
#print axioms E34LocalCrossLen.primeAP_dirichlet_scale_ceiling
#print axioms E34LocalCrossLen.primeAP_len_mod2p_injective
#print axioms E34LocalCrossLen.primeAP_len1_len3_outside_q3_band
#print axioms E34LocalCrossLen.primeAP_no_perfect_ge_23
#print axioms E34LocalCrossLen.primeAP_perfect_iff_le_19
#print axioms E34LocalCrossLen.primeAP_all_slopes_coll_growth
#print axioms E34LocalCrossLen.primeAP_min_coll_tends_to_infinity

end E34LocalCrossLen

import OEUpper
import TwoAxisAndAffineViews
import DigitAdditiveDefect

/-!
# Bichromatic Subset-Transition Book Lemma & Five Immediate Corollaries (Erdős #34, `2v + 1`, & `MIN-DESIGN`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34OE.distinctSumCount`, `E34TwoAxis.sameLenCount`, `E34TwoAxis.affineDistinctCount`,
and `E34DigitAdditiveDefect.ValidPattern` / `tablePairs` / `minDigitSeq`
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

## Summary of Results (`CNT-44`, `METH-121`)

1. **Master Lemma (`bichromatic_subset_transition_threshold` & `bichromatic_subset_transition_sq`):**
   For any `n ≥ 2`, any positive injective sequence `g : Nat → Nat` on `0 .. n-1` (prefix sums
   `P k = rangeSum g 0 k`), any `Nodup` edge set `E ⊆ {(j, i) : 0 ≤ j < i < n}`, and any `Nodup`
   lists `U, V : List Nat` covering `{P i - P j : (j, i) ∈ E}` and `{P(i + 1) - P j : (j, i) ∈ E}`:
     - `∀ r : Nat, (r + 1) · |E| ≤ r(r + 1) · |U| + (n - 1) · |V|`,
     - `1 ≤ |E| → |E|² < 4 · (n - 1) · |U| · |V|` (exact zero-error `Nat` bound, zero `Real`, zero `Nat.sqrt`).

2. **Corollary 1 (`length_parity_product_floor` & `odd_problem_parity_product_floor`):**
   - For every `n ≥ 2` and positive injective `g`:
       `(n * n / 4)² < 4 · (n - 1) · |D_oddLen(n, g)| · |D_evenLen(n, g)|`.
   - For `2v + 1` (`MIN-ODD-ALL`, any `IsPerm n π`, `n ≥ 2`), where run-sum parity = run-length parity:
       `(n * n / 4)² < 4 · (n - 1) · S_od(2π + 1) · S_ev(2π + 1)`
       (at even `n`: `n⁴ < 64 · (n - 1) · S_ev(2π + 1) · S_od(2π + 1)`, order-exact on `the snake`).

3. **Corollary 2 (`perm_sum_parity_product_floor` — First Universal `#34` Sum-Parity Product Floor, `MIN-ALL`):**
   For EVERY `n ≥ 2` and EVERY permutation `IsPerm n π` of `{1, …, n}`:
     `n² · (n - 1) < 256 · S_ev(π) · S_od(π)`.
   (Closes the open class-by-class floor gap noted in `METH-114 (d)` / `FAM-167 (4)`.)

4. **Corollary 3 (`mod_zero_class_floor` — Universal Class-`0` Modular Floor, `∀ q ≥ 2, n > q`):**
   For every `q ≥ 2`, `n > q`, and positive injective `g` (in particular every `IsPerm n π`):
     `n² · (n - q)² < 16 · q² · (n - 1) · |D_0^(q)(n, g)| · distinctSumCount n g`.

5. **Corollary 4 (`sameLen_parity_product_floor` & `sameLen_total_floor`):**
   For every `n ≥ 2` and positive injective `g`:
     `(sumSqrt (n - 1))² ≤ 4 · E_evenLen(n, g) · E_oddLen(n, g)` and `sumSqrt (n - 1) ≤ sameLenCount n g`,
   together with the exact closed form `6 · sumSqrt m = 4 s³ - 3 s² + 5 s + 6 s r - 6 s` (`s = Nat.sqrt m`,
   `r = m - s²`, asymptotically `E_evenLen · E_oddLen ≥ (n - 1)³ / 9` and `E(π) ≥ (2/3)(n - 1)^{3/2}`,
   within 12.5% of `the snake`'s `n³/8`).

6. **Corollary 5 (`digit_single_level_product_floor` & `digit_multilevel_product_floor` — Direct 5-Line Proof Strengthening `CNT-25 ✓` & `METH-110 (c)`):**
   For EVERY `b ≥ 2`, `ValidPattern b pi e`:
   - Single level (`k = 1`, zero `k`-blow-up, zero Bernoulli!):
       `b³ ≤ |tablePairs b (ffPair pi e)| · |tablePairs b (gfPair pi e)|` and
       `b³ ≤ |tablePairs b (ggPair pi e)| · |tablePairs b (gfPair pi e)|`,
     immediately recovering `CNT-25 ✓`: `b³ ≤ (max FF (max GG GF))²`.
   - Every level `k ≥ 1` (`M = b^k`, directly proving the sharp fractal-dimension laws `θ_FF + θ_GF ≥ 3`
     and `θ_GG + θ_GF ≥ 3`, strictly strengthening `METH-110 (c)`):
       `b^(3k) ≤ |P_k(FF)| · |P_k(GF)|` and `b^(3k) ≤ |P_k(GG)| · |P_k(GF)|`,
     plus the sharp asymptotic `16/9` factor:
       `9 · |P_k(FF)| · |P_k(GF)| ≥ (4 s³ - 3 s² + 2 s + 6 s r)²` (`s = Nat.sqrt (b^k)`, `r = b^k - s²`).
-/

set_option autoImplicit false

namespace E34BichromaticMinFloor

open E34OE
open E34TwoAxis
open E34DigitAdditiveDefect

/-! ## Section 1: Elementary List, Prefix-Sum, & `Nat` Helpers -/

private theorem nodup_map_on {α β : Type} (f : α → β) (L : List α) (hnd : L.Nodup)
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

private theorem nodup_eraseDups_nat : (l : List Nat) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_nat (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

private theorem nodup_eraseDups_pair_nat : (l : List (Nat × Nat)) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_pair_nat (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

private theorem nodup_flatMap_gen {α β : Type} (f : α → List β) :
    ∀ (l : List α), l.Nodup →
      (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, hnd, hall, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hall a (List.mem_cons_self ..),
      nodup_flatMap_gen f l hnd.2
        (fun b hb => hall b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc),
      ?_⟩
    intro x hxa y hy hxy
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not p l
    cases hp : p a <;> simp [List.filter, hp] <;> omega

private theorem length_filter_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    have ih := length_filter_le_of_imp p q l (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq]
    · exact ih
    · omega
    · exact absurd (ha hp) (by rw [hq]; decide)
    · exact ih

private theorem length_filter_lt_of_witness {α : Type} (p q : α → Bool) :
    ∀ (l : List α) (w : α), w ∈ l → p w = false → q w = true →
      (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length < (l.filter q).length
  | [], _, hw, _, _, _ => by cases hw
  | a :: l, w, hw, hpw, hqw, himp => by
    rcases List.mem_cons.mp hw with rfl | hwl
    · have hle := length_filter_le_of_imp p q l (fun x hx => himp x (List.mem_cons_of_mem _ hx))
      simp [List.filter, hpw, hqw]; omega
    · have ih := length_filter_lt_of_witness p q l w hwl hpw hqw
        (fun x hx => himp x (List.mem_cons_of_mem _ hx))
      have ha := himp a (List.mem_cons_self ..)
      cases hpa : p a <;> cases hqa : q a <;> simp [List.filter, hpa, hqa]
      · exact ih
      · omega
      · exact absurd (ha hpa) (by rw [hqa]; decide)
      · omega

private theorem prefix_strict_mono (g : Nat → Nat) (n : Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i) :
    ∀ a b, a < b → b ≤ n → rangeSum g 0 a < rangeSum g 0 b := by
  intro a b hab hbn
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  rw [hd, rangeSum_add]
  have h1 : 1 ≤ rangeSum g (0 + a) (d + 1) := by
    have hsplit := rangeSum_add g (0 + a) 1 d
    have h1d : 1 + d = d + 1 := by omega
    rw [← h1d, hsplit]
    have hfirst : rangeSum g (0 + a) 1 = g a := by simp [rangeSum]
    have hp := hpos a (by omega)
    omega
  omega

private theorem prefix_mono (g : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    rangeSum g 0 a ≤ rangeSum g 0 b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact pre_mono g a d

private theorem prefix_inj (g : Nat → Nat) (n : Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i) (a b : Nat) (ha : a ≤ n) (hb : b ≤ n)
    (heq : rangeSum g 0 a = rangeSum g 0 b) : a = b := by
  by_cases hlt : a < b
  · have := prefix_strict_mono g n hpos a b hlt hb; omega
  · by_cases hgt : b < a
    · have := prefix_strict_mono g n hpos b a hgt ha; omega
    · omega

private theorem prefix_diff_succ (g : Nat → Nat) (j i : Nat) (hji : j ≤ i) :
    rangeSum g 0 (i + 1) - rangeSum g 0 j = (rangeSum g 0 i - rangeSum g 0 j) + g i := by
  have h1 : rangeSum g 0 (i + 1) = rangeSum g 0 i + g i := by simp [rangeSum]
  have h2 := prefix_mono g j i hji
  omega

private theorem prefix_diff_eq_rangeSum (g : Nat → Nat) (j i : Nat) (hji : j ≤ i) :
    rangeSum g 0 i - rangeSum g 0 j = rangeSum g j (i - j) := by
  have h := rangeSum_add g 0 j (i - j)
  have e : j + (i - j) = i := by omega
  rw [e, Nat.zero_add] at h
  omega

private theorem segSum_eq_prefix_diff (g : Nat → Nat) (j i : Nat) (hji : j < i) :
    segSum g j (i - 1) = rangeSum g 0 i - rangeSum g 0 j := by
  have h := seg_eq g j (i - 1 - j)
  have e1 : j + (i - 1 - j) = i - 1 := by omega
  have e2 : j + (i - 1 - j + 1) = i := by omega
  rw [e1, e2] at h
  omega

private theorem prefix_diff_mem_all (n : Nat) (g : Nat → Nat) (j i : Nat) (hji : j < i) (hin : i ≤ n) :
    rangeSum g 0 i - rangeSum g 0 j ∈ allConsecSums n g := by
  rw [← segSum_eq_prefix_diff g j i hji]
  have e : j + (i - 1 - j) = i - 1 := by omega
  rw [← e]
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨j, by omega, i - 1 - j, by omega, rfl⟩

/-! ## Section 2: Master Theorem — Bichromatic Subset-Transition Lemma (Zero Error Term) -/

/-- Exact pairwise-disjoint sublist cardinality bound: if a `Nodup` list of keys `K` maps each
    key `k ∈ K` to a `Nodup` sublist `F k ⊆ V` of size `≥ T` that are pairwise disjoint across
    distinct keys in `K`, then `T · |K| ≤ |V|`. -/
private theorem disjoint_sublists_card_le {α β : Type} [BEq β] [LawfulBEq β]
    (V : List β) (F : α → List β) (T : Nat) (K : List α)
    (hKnd : K.Nodup)
    (hFnd : ∀ k ∈ K, (F k).Nodup)
    (hFsub : ∀ k ∈ K, ∀ v ∈ F k, v ∈ V)
    (hFdisj : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 → ∀ v ∈ F k1, v ∉ F k2)
    (hFlen : ∀ k ∈ K, T ≤ (F k).length) :
    T * K.length ≤ V.length := by
  have hflat_nd : (K.flatMap F).Nodup := nodup_flatMap_gen F K hKnd hFnd hFdisj
  have hflat_sub : ∀ v ∈ K.flatMap F, v ∈ V := by
    intro v hv
    rw [List.mem_flatMap] at hv
    obtain ⟨k, hk, hvk⟩ := hv
    exact hFsub k hk v hvk
  have hleV := nodup_length_le_of_subset (K.flatMap F) V hflat_nd hflat_sub
  have hgeT : ∀ (L : List α), (∀ k ∈ L, T ≤ (F k).length) → T * L.length ≤ (L.flatMap F).length := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have h1 := hL a (List.mem_cons_self ..)
      have h2 := ih (fun k hk => hL k (List.mem_cons_of_mem a hk))
      omega
  exact Nat.le_trans (hgeT K hFlen) hleV

/-- **Master Theorem Part 1 (`bichromatic_subset_transition_threshold`):**
    For any `n ≥ 2`, positive injective `g` on `0 .. n-1`, `Nodup` edge list `E ⊆ {(j, i) : j < i < n}`,
    and `U, V : List Nat` (`V.Nodup`) covering `{P i - P j : (j, i) ∈ E}` and
    `{P(i + 1) - P j : (j, i) ∈ E}`:
      `∀ r : Nat, (r + 1) · |E| ≤ r(r + 1) · |U| + (n - 1) · |V|`. -/
theorem bichromatic_subset_transition_threshold (n r : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (E : List (Nat × Nat)) (hEnd : E.Nodup)
    (hE_valid : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n)
    (U V : List Nat) (hVnd : V.Nodup)
    (hU_cov : ∀ p ∈ E, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ U)
    (hV_cov : ∀ p ∈ E, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ V) :
    (r + 1) * E.length ≤ r * (r + 1) * U.length + (n - 1) * V.length := by
  let uVal : Nat × Nat → Nat := fun p => rangeSum g 0 p.2 - rangeSum g 0 p.1
  let vVal : Nat × Nat → Nat := fun p => rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1
  let bandV : Nat × Nat → List Nat := fun p =>
    V.filter (fun v => decide (uVal p < v ∧ v ≤ vVal p))
  let E_short := E.filter (fun p => decide ((bandV p).length ≤ r))
  let E_long := E.filter (fun p => decide (r < (bandV p).length))
  -- 1. |E_short| + |E_long| = |E|:
  have hSplit : E_short.length + E_long.length = E.length := by
    have h1 := length_filter_add_not (fun p => decide ((bandV p).length ≤ r)) E
    have h2 : E.filter (fun p => !decide ((bandV p).length ≤ r)) = E_long := by
      dsimp [E_long]; apply List.filter_congr; intro p _
      by_cases h : (bandV p).length ≤ r
      · simp [h, Nat.not_lt.mpr h]
      · simp [h, Nat.lt_of_not_le h]
    rw [h2] at h1; exact h1
  -- 2. Short bound: |E_short| ≤ r * |U| via injection p ↦ (uVal p, (bandV p).length - 1) into U × range r:
  have hShort : E_short.length ≤ r * U.length := by
    let φ : Nat × Nat → Nat × Nat := fun p => (uVal p, (bandV p).length - 1)
    have hE_short_nd : E_short.Nodup := List.Nodup.sublist List.filter_sublist hEnd
    have hband_pos : ∀ p ∈ E_short, 1 ≤ (bandV p).length ∧ (bandV p).length ≤ r := by
      intro p hp
      have hpE : p ∈ E := (List.mem_filter.mp hp).1
      have hle : (bandV p).length ≤ r := of_decide_eq_true (List.mem_filter.mp hp).2
      have hvp := hE_valid p hpE
      have hv_mem : vVal p ∈ bandV p := by
        dsimp [bandV]
        rw [List.mem_filter]
        refine ⟨hV_cov p hpE, decide_eq_true ⟨?_, Nat.le_refl _⟩⟩
        have hdiff := prefix_diff_succ g p.1 p.2 (by omega)
        have hgp := hpos p.2 hvp.2
        dsimp [uVal, vVal]; omega
      have hne : bandV p ≠ [] := fun h => by rw [h] at hv_mem; simp at hv_mem
      have hpos_len : 1 ≤ (bandV p).length := by
        cases h : bandV p with
        | nil => exact absurd h hne
        | cons _ _ => simp
      exact ⟨hpos_len, hle⟩
    have hφ_inj : ∀ p1 ∈ E_short, ∀ p2 ∈ E_short, φ p1 = φ p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      have hu : uVal p1 = uVal p2 := by injection heq
      have hlen_sub : (bandV p1).length - 1 = (bandV p2).length - 1 := by injection heq
      have hbp1 := hband_pos p1 hp1
      have hbp2 := hband_pos p2 hp2
      have hlen : (bandV p1).length = (bandV p2).length := by omega
      have hp1E : p1 ∈ E := (List.mem_filter.mp hp1).1
      have hp2E : p2 ∈ E := (List.mem_filter.mp hp2).1
      have hv1_eq_v2 : vVal p1 = vVal p2 := by
        by_cases hlt : vVal p1 < vVal p2
        · have hv2_in : vVal p2 ∈ V := hV_cov p2 hp2E
          have hgt_u : uVal p1 < vVal p2 := by
            have hdiff := prefix_diff_succ g p2.1 p2.2 (by have := hE_valid p2 hp2E; omega)
            have hgp := hpos p2.2 (hE_valid p2 hp2E).2
            dsimp [uVal, vVal] at hu ⊢; omega
          have hlt_len := length_filter_lt_of_witness
            (fun v => decide (uVal p1 < v ∧ v ≤ vVal p1))
            (fun v => decide (uVal p2 < v ∧ v ≤ vVal p2))
            V (vVal p2) hv2_in
            (decide_eq_false (by omega))
            (decide_eq_true ⟨by omega, Nat.le_refl _⟩)
            (fun w _ hw => by
              have h := of_decide_eq_true hw
              exact decide_eq_true ⟨by omega, by omega⟩)
          change (bandV p1).length < (bandV p2).length at hlt_len
          omega
        · by_cases hgt : vVal p2 < vVal p1
          · have hv1_in : vVal p1 ∈ V := hV_cov p1 hp1E
            have hgt_u : uVal p2 < vVal p1 := by
              have hdiff := prefix_diff_succ g p1.1 p1.2 (by have := hE_valid p1 hp1E; omega)
              have hgp := hpos p1.2 (hE_valid p1 hp1E).2
              dsimp [uVal, vVal] at hu ⊢; omega
            have hlt_len := length_filter_lt_of_witness
              (fun v => decide (uVal p2 < v ∧ v ≤ vVal p2))
              (fun v => decide (uVal p1 < v ∧ v ≤ vVal p1))
              V (vVal p1) hv1_in
              (decide_eq_false (by omega))
              (decide_eq_true ⟨by omega, Nat.le_refl _⟩)
              (fun w _ hw => by
                have h := of_decide_eq_true hw
                exact decide_eq_true ⟨by omega, by omega⟩)
            change (bandV p2).length < (bandV p1).length at hlt_len
            omega
          · omega
      have hvp1 := hE_valid p1 hp1E
      have hvp2 := hE_valid p2 hp2E
      have hd1 := prefix_diff_succ g p1.1 p1.2 (by omega)
      have hd2 := prefix_diff_succ g p2.1 p2.2 (by omega)
      have hgi : g p1.2 = g p2.2 := by dsimp [uVal, vVal] at hu hv1_eq_v2; omega
      have hi : p1.2 = p2.2 := hinj p1.2 p2.2 hvp1.2 hvp2.2 hgi
      have hm1 := prefix_mono g p1.1 p1.2 (by omega)
      have hm2 := prefix_mono g p2.1 p2.2 (by omega)
      have hpj : rangeSum g 0 p1.1 = rangeSum g 0 p2.1 := by
        dsimp [uVal] at hu; rw [hi] at hu hm1; omega
      have hj : p1.1 = p2.1 := prefix_inj g n hpos p1.1 p2.1 (by omega) (by omega) hpj
      cases p1; cases p2; simp only [Prod.mk.injEq]; exact ⟨hj, hi⟩
    let box : List (Nat × Nat) := U.flatMap (fun u => (List.range r).map (fun t => (u, t)))
    have hbox_len : box.length = r * U.length := by
      dsimp [box]
      have hgen : ∀ (L : List Nat), (L.flatMap (fun u => (List.range r).map (fun t => (u, t)))).length = r * L.length := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
                     List.length_cons, ih, Nat.mul_succ]; omega
      exact hgen U
    have hsub : ∀ q ∈ E_short.map φ, q ∈ box := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpE := (List.mem_filter.mp hp).1
      have hbp := hband_pos p hp
      dsimp [box, φ]
      rw [List.mem_flatMap]
      refine ⟨uVal p, hU_cov p hpE, ?_⟩
      rw [List.mem_map]
      exact ⟨(bandV p).length - 1, List.mem_range.mpr (by omega), rfl⟩
    have hnd_map := nodup_map_on φ E_short hE_short_nd hφ_inj
    have hle := nodup_length_le_of_subset (E_short.map φ) box hnd_map hsub
    simp only [List.length_map, hbox_len] at hle
    exact hle
  -- 3. Long bound: (r + 1) * |E_long| ≤ (n - 1) * |V| by partitioning by left endpoint j < n - 1:
  have hLong : (r + 1) * E_long.length ≤ (n - 1) * V.length := by
    let slice : Nat → List (Nat × Nat) := fun j => E_long.filter (fun p => decide (p.1 = j))
    have hE_long_nd : E_long.Nodup := List.Nodup.sublist List.filter_sublist hEnd
    have hslice_bound : ∀ j, j < n - 1 → (r + 1) * (slice j).length ≤ V.length := by
      intro j _
      apply disjoint_sublists_card_le V bandV (r + 1) (slice j)
      · exact List.Nodup.sublist List.filter_sublist hE_long_nd
      · intro p _; exact List.Nodup.sublist List.filter_sublist hVnd
      · intro p _ v hv; exact (List.mem_filter.mp hv).1
      · intro p1 hp1 p2 hp2 hne v hv1 hv2
        have hp1L := (List.mem_filter.mp hp1).1
        have hp2L := (List.mem_filter.mp hp2).1
        have hj1 : p1.1 = j := of_decide_eq_true (List.mem_filter.mp hp1).2
        have hj2 : p2.1 = j := of_decide_eq_true (List.mem_filter.mp hp2).2
        have hi_ne : p1.2 ≠ p2.2 := by
          intro hi; apply hne
          cases p1; cases p2; simp only [Prod.mk.injEq] at hj1 hj2 hi ⊢; exact ⟨by omega, hi⟩
        have hb1 := of_decide_eq_true (List.mem_filter.mp hv1).2
        have hb2 := of_decide_eq_true (List.mem_filter.mp hv2).2
        have hv1_valid := hE_valid p1 (List.mem_filter.mp hp1L).1
        have hv2_valid := hE_valid p2 (List.mem_filter.mp hp2L).1
        dsimp [uVal, vVal] at hb1 hb2
        rw [hj1] at hb1; rw [hj2] at hb2
        by_cases hlt : p1.2 < p2.2
        · have hm := prefix_mono g (p1.2 + 1) p2.2 (by omega)
          omega
        · have hm := prefix_mono g (p2.2 + 1) p1.2 (by omega)
          omega
      · intro p hp
        have hpL := (List.mem_filter.mp hp).1
        have hgt : r < (bandV p).length := of_decide_eq_true (List.mem_filter.mp hpL).2
        omega
    -- Show E_long ⊆ (List.range (n - 1)).flatMap slice, so |E_long| ≤ ∑_{j < n - 1} |slice j|:
    have hE_long_sub : ∀ p ∈ E_long, p ∈ (List.range (n - 1)).flatMap slice := by
      intro p hp
      have hpE := (List.mem_filter.mp hp).1
      have hvp := hE_valid p hpE
      rw [List.mem_flatMap]
      refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
      dsimp [slice]; rw [List.mem_filter]; exact ⟨hp, decide_eq_true rfl⟩
    have hle_flat := nodup_length_le_of_subset E_long ((List.range (n - 1)).flatMap slice) hE_long_nd hE_long_sub
    have hsum_bound : ∀ (L : List Nat), (∀ j ∈ L, (r + 1) * (slice j).length ≤ V.length) →
        (r + 1) * (L.flatMap slice).length ≤ L.length * V.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have h1 := hL a (List.mem_cons_self ..)
        have h2 := ih (fun j hj => hL j (List.mem_cons_of_mem a hj))
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add]
        have hrhs : (as.length + 1) * V.length = as.length * V.length + V.length := Nat.succ_mul as.length V.length
        rw [hrhs]
        omega
    have htot := hsum_bound (List.range (n - 1)) (fun j hj => hslice_bound j (List.mem_range.mp hj))
    simp only [List.length_range] at htot
    have hmul := Nat.mul_le_mul_left (r + 1) hle_flat
    exact Nat.le_trans hmul htot
  -- 4. Combine short + long:
  have hShortMul : (r + 1) * E_short.length ≤ r * (r + 1) * U.length := by
    have := Nat.mul_le_mul_left (r + 1) hShort
    have he : (r + 1) * (r * U.length) = r * (r + 1) * U.length := by grind
    omega
  have hsum_eq : (r + 1) * E.length = (r + 1) * E_short.length + (r + 1) * E_long.length := by
    rw [← hSplit, Nat.mul_add]
  omega

/-- Pure 5-line zero-`Nat.sqrt` optimizer: if `∀ r, (r + 1) E ≤ r(r + 1) A + B` and `A ≥ 1, B ≥ 1`,
    then `E² < 4 A B`. -/
theorem threshold_opt_sq (E A B : Nat) (_hE : 1 ≤ E) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ r : Nat, (r + 1) * E ≤ r * (r + 1) * A + B) :
    E * E < 4 * A * B := by
  by_cases hsmall : B < 2 * A
  · have h0 := h 0
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at h0
    have hsq : E * E ≤ B * B := Nat.mul_le_mul h0 h0
    have hlt : B * B < (2 * A) * B := Nat.mul_lt_mul_of_pos_right hsmall (by omega)
    have h4 : 2 * A * B < 4 * A * B := by
      have : 1 ≤ A * B := Nat.mul_le_mul hA hB
      grind
    omega
  · -- Pick unique k ≥ 2 with k * (k - 1) * A ≤ B < k * (k + 1) * A via well-founded induction on B:
    have hex : ∃ k : Nat, 2 ≤ k ∧ k * (k - 1) * A ≤ B ∧ B < k * (k + 1) * A := by
      have haux : ∀ m : Nat, 2 * A ≤ B → m * (m + 1) * A > B →
          ∃ k : Nat, 2 ≤ k ∧ k * (k - 1) * A ≤ B ∧ B < k * (k + 1) * A := by
        intro m
        induction m with
        | zero => intro _ hgt; simp at hgt
        | succ m ih =>
          intro h2A hgt
          by_cases hm : m < 2
          · refine ⟨2, Nat.le_refl 2, by grind, ?_⟩
            have hm_le : (m + 1) * (m + 1 + 1) ≤ 2 * 3 := by
              have h1 : m + 1 ≤ 2 := by omega
              have h2 : m + 1 + 1 ≤ 3 := by omega
              exact Nat.mul_le_mul h1 h2
            have := Nat.mul_le_mul_right A hm_le
            omega
          · by_cases hprev : B < m * (m + 1) * A
            · exact ih h2A hprev
            · refine ⟨m + 1, by omega, ?_, hgt⟩
              have e : m + 1 - 1 = m := by omega
              rw [e]; have : (m + 1) * m * A = m * (m + 1) * A := by grind
              omega
      refine haux (B + 2) (by omega) ?_
      have h1 : B + 1 ≤ (B + 2) * (B + 2 + 1) := by
        have : 1 ≤ B + 2 + 1 := by omega
        have := Nat.mul_le_mul_left (B + 2) this
        omega
      have h2 : (B + 2) * (B + 2 + 1) * 1 ≤ (B + 2) * (B + 2 + 1) * A := Nat.mul_le_mul_left _ hA
      omega
    obtain ⟨k, hk2, hlo, hhi⟩ := hex
    have hr := h (k - 1)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hr
    have hmul_comm : (k - 1) * k * A = k * (k - 1) * A := by grind
    rw [hmul_comm] at hr
    -- Let d = B - k*(k-1)*A < 2*k*A and note k*A ≤ k*(k-1)*A ≤ B:
    let X := k * (k - 1) * A
    have hX_le : X ≤ B := hlo
    have hdiff_lt : B - X < 2 * k * A := by
      have : k * (k + 1) * A - k * (k - 1) * A = 2 * k * A := by
        have hk1 : k = (k - 1) + 1 := by omega
        grind
      dsimp [X]; omega
    have hkA_le : k * A ≤ B := by
      have h1 : k * 1 ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_one] at h1
      have h2 := Nat.mul_le_mul_right A h1
      omega
    have hsq_le : (k * E) * (k * E) ≤ (X + B) * (X + B) := Nat.mul_le_mul hr hr
    have hident : (X + B) * (X + B) = 4 * X * B + (B - X) * (B - X) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hX_le
      have : X + d - X = d := by omega
      rw [this]; grind
    have hdiff_sq : (B - X) * (B - X) < (2 * k * A) * (2 * k * A) :=
      Nat.mul_lt_mul_of_lt_of_lt hdiff_lt hdiff_lt
    have h4k2 : (2 * k * A) * (2 * k * A) ≤ 4 * k * A * B := by
      have h1 : (2 * k * A) * (2 * k * A) = 4 * k * A * (k * A) := by grind
      rw [h1]
      exact Nat.mul_le_mul_left (4 * k * A) hkA_le
    have h4sum : 4 * X * B + 4 * k * A * B = 4 * (k * k) * A * B := by
      dsimp [X]
      have hk1 : k = (k - 1) + 1 := by omega
      grind
    have hlt_k2 : (k * k) * (E * E) < (k * k) * (4 * A * B) := by
      have h1 : (k * E) * (k * E) = (k * k) * (E * E) := by grind
      have h2 : 4 * (k * k) * A * B = (k * k) * (4 * A * B) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_k2

/-- **Master Theorem Part 2 (`bichromatic_subset_transition_sq` — Zero Error Term):**
    For any `n ≥ 2`, positive injective `g` on `0 .. n-1`, nonempty `Nodup` edge list
    `E ⊆ {(j, i) : j < i < n}`, and `U, V : List Nat` (`V.Nodup`) covering
    `{P i - P j : (j, i) ∈ E}` and `{P(i + 1) - P j : (j, i) ∈ E}`:
      `|E|² < 4 · (n - 1) · |U| · |V|`. -/
theorem bichromatic_subset_transition_sq (n : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (E : List (Nat × Nat)) (hEnd : E.Nodup) (hE_ne : 1 ≤ E.length)
    (hE_valid : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n)
    (U V : List Nat) (hVnd : V.Nodup)
    (hU_cov : ∀ p ∈ E, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ U)
    (hV_cov : ∀ p ∈ E, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ V) :
    E.length * E.length < 4 * (n - 1) * U.length * V.length := by
  have hU_pos : 1 ≤ U.length := by
    cases E with
    | nil => simp at hE_ne
    | cons e _ =>
      have hm := hU_cov e (List.mem_cons_self ..)
      cases U with
      | nil => simp at hm
      | cons _ _ => simp
  have hV_pos : 1 ≤ V.length := by
    cases E with
    | nil => simp at hE_ne
    | cons e _ =>
      have hm := hV_cov e (List.mem_cons_self ..)
      cases V with
      | nil => simp at hm
      | cons _ _ => simp
  have hB_pos : 1 ≤ (n - 1) * V.length := Nat.mul_le_mul (by omega : 1 ≤ n - 1) hV_pos
  have hopt := threshold_opt_sq E.length U.length ((n - 1) * V.length) hE_ne hU_pos hB_pos
    (fun r => bichromatic_subset_transition_threshold n r hn g hpos hinj E hEnd hE_valid U V hVnd hU_cov hV_cov)
  have hmul : 4 * U.length * ((n - 1) * V.length) = 4 * (n - 1) * U.length * V.length := by grind
  omega

/-! ## Section 3: Corollaries 1, 2, & 3 — Parity & Modular Floors (`MIN-ALL`, `MIN-ODD-ALL`) -/

/-- All consecutive sums of `g` of odd length vs even length. -/
def oddLenSums (n : Nat) (g : Nat → Nat) : List Nat :=
  ((allLenSums n g).filter (fun p => decide (p.1 % 2 = 1))).map Prod.snd

def evenLenSums (n : Nat) (g : Nat → Nat) : List Nat :=
  ((allLenSums n g).filter (fun p => decide (p.1 % 2 = 0))).map Prod.snd

def oddLenDistinctCount (n : Nat) (g : Nat → Nat) : Nat := (oddLenSums n g).eraseDups.length
def evenLenDistinctCount (n : Nat) (g : Nat → Nat) : Nat := (evenLenSums n g).eraseDups.length

/-- All distinct even-valued / odd-valued / divisible-by-`q` consecutive sums of `g`. -/
def evenSumCount (n : Nat) (g : Nat → Nat) : Nat :=
  ((allConsecSums n g).eraseDups.filter (fun s => decide (s % 2 = 0))).length

def oddSumCount (n : Nat) (g : Nat → Nat) : Nat :=
  ((allConsecSums n g).eraseDups.filter (fun s => decide (s % 2 = 1))).length

def modZeroSumCount (q n : Nat) (g : Nat → Nat) : Nat :=
  ((allConsecSums n g).eraseDups.filter (fun s => decide (s % q = 0))).length

/-- List of all pairs `(j, i)` with `0 ≤ j < i < n`. -/
def allIdxPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun j => (List.range (n - 1 - j)).map (fun t => (j, j + 1 + t)))

theorem mem_allIdxPairs (n : Nat) (p : Nat × Nat) :
    p ∈ allIdxPairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [allIdxPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, t, ht, rfl⟩; dsimp only; omega
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, by omega, p.2 - p.1 - 1, by omega, ?_⟩
    cases p; simp only [Prod.mk.injEq]; exact ⟨trivial, by omega⟩

theorem nodup_allIdxPairs (n : Nat) : (allIdxPairs n).Nodup := by
  apply nodup_flatMap_gen _ (List.range n) List.nodup_range
  · intro j _
    exact nodup_map_on _ (List.range (n - 1 - j)) List.nodup_range (fun a _ b _ heq => by
      have := congrArg Prod.snd heq; dsimp only at this; omega)
  · intro j1 _ j2 _ hne p hp1 hp2
    obtain ⟨t1, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨t2, _, heq⟩ := List.mem_map.mp hp2
    exact hne (congrArg Prod.fst heq).symm

/-- Exact count of odd-length pairs `(j, i)` with `0 ≤ j < i < n`: equals `n * n / 4`. -/
theorem oddLenPairs_length (n : Nat) :
    ((allIdxPairs n).filter (fun p => decide ((p.2 - p.1) % 2 = 1))).length = n * n / 4 := by
  induction n with
  | zero => simp [allIdxPairs]
  | succ m ih =>
    let P_m := (allIdxPairs m).filter (fun p => decide ((p.2 - p.1) % 2 = 1))
    let P_new := ((List.range m).filter (fun j => decide ((m - j) % 2 = 1))).map (fun j => (j, m))
    let P_m1 := (allIdxPairs (m + 1)).filter (fun p => decide ((p.2 - p.1) % 2 = 1))
    have hnd1 : P_m.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs m)
    have hnd2 : P_new.Nodup := nodup_map_on (fun j => (j, m)) _
      (List.Nodup.sublist List.filter_sublist List.nodup_range) (fun a _ b _ heq => by injection heq)
    have hnd_app : (P_m ++ P_new).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd1, hnd2, fun a ha b hb heq => ?_⟩
      subst heq
      have ha' := (mem_allIdxPairs m a).mp (List.mem_filter.mp ha).1
      obtain ⟨j, _, hja⟩ := List.mem_map.mp hb
      have : a.2 = m := by rw [← hja]
      omega
    have hnd_m1 : P_m1.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs (m + 1))
    have hiff : ∀ p, p ∈ P_m1 ↔ p ∈ P_m ++ P_new := by
      intro ⟨j, i⟩
      simp only [P_m1, P_m, P_new, List.mem_append, List.mem_filter, mem_allIdxPairs,
                 List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hji, him⟩, hpar⟩
        by_cases hi : i = m
        · right; exact ⟨j, ⟨by omega, by omega⟩, by simp [hi]⟩
        · left; exact ⟨⟨hji, by omega⟩, hpar⟩
      · rintro (⟨⟨hji, him⟩, hpar⟩ | ⟨j', ⟨hj', hpar⟩, heq⟩)
        · exact ⟨⟨hji, by omega⟩, hpar⟩
        · have h1 : j' = j := by injection heq
          have h2 : m = i := by injection heq
          subst h1; subst h2; exact ⟨⟨by omega, by omega⟩, hpar⟩
    have hle1 := nodup_length_le_of_subset P_m1 (P_m ++ P_new) hnd_m1 (fun p hp => (hiff p).mp hp)
    have hle2 := nodup_length_le_of_subset (P_m ++ P_new) P_m1 hnd_app (fun p hp => (hiff p).mpr hp)
    simp only [List.length_append] at hle1 hle2
    have hnew_len : P_new.length = (m + 1) / 2 := by
      dsimp [P_new]; rw [List.length_map]
      have hr : ∀ s : Nat, List.range (s + 1) = 0 :: (List.range s).map (fun x => x + 1) := by
        intro s
        induction s with
        | zero => rfl
        | succ u ihu =>
          calc List.range (u + 2)
              = List.range (u + 1) ++ [u + 1] := List.range_succ
            _ = (0 :: (List.range u).map (fun x => x + 1)) ++ [u + 1] := by rw [ihu]
            _ = 0 :: ((List.range u ++ [u]).map (fun x => x + 1)) := by simp [List.map_append]
            _ = 0 :: (List.range (u + 1)).map (fun x => x + 1) := by rw [← List.range_succ]
      have hstep : ∀ (t : Nat), ((List.range t).filter (fun j => decide ((t - j) % 2 = 1))).length =
          (t + 1) / 2 := by
        intro t
        induction t with
        | zero => simp
        | succ s ihs =>
          rw [hr s, List.filter_cons, List.filter_map]
          have hcomp : ((List.range s).filter ((fun j => decide ((s + 1 - j) % 2 = 1)) ∘ (fun x => x + 1))).length =
              ((List.range s).filter (fun j => decide ((s - j) % 2 = 1))).length := by
            congr 1; apply List.filter_congr; intro x _
            simp only [Function.comp_apply]
            have : s + 1 - (x + 1) = s - x := by omega
            rw [this]
          by_cases hs : (s + 1) % 2 = 1
          · simp only [Nat.sub_zero, hs, decide_true, ↓reduceIte, List.length_cons, List.length_map, hcomp, ihs]
            omega
          · simp only [Nat.sub_zero, hs, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_map, hcomp, ihs]
            omega
      exact hstep m
    change P_m1.length = _
    change P_m.length = m * m / 4 at ih
    have hstep_div : m * m / 4 + (m + 1) / 2 = (m + 1) * (m + 1) / 4 := by
      let k := m / 2
      by_cases hm2 : m % 2 = 0
      · have hmk : m = 2 * k := by dsimp [k]; omega
        rw [hmk]
        have h1 : 2 * k * (2 * k) = 4 * (k * k) := by grind
        have h2 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by grind
        rw [h1, h2]; omega
      · have hmk : m = 2 * k + 1 := by dsimp [k]; omega
        rw [hmk]
        have h1 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by grind
        have h2 : (2 * k + 1 + 1) * (2 * k + 1 + 1) = 4 * (k * k + 2 * k + 1) := by grind
        rw [h1, h2]; omega
    omega

/-- **Corollary 1a (`length_parity_product_floor`):**
    For EVERY `n ≥ 2` and ANY positive injective `g : Nat → Nat` on `0 .. n-1`:
      `(n * n / 4)² < 4 · (n - 1) · oddLenDistinctCount n g · evenLenDistinctCount n g`. -/
theorem length_parity_product_floor (n : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    (n * n / 4) * (n * n / 4) <
      4 * (n - 1) * oddLenDistinctCount n g * evenLenDistinctCount n g := by
  let E := (allIdxPairs n).filter (fun p => decide ((p.2 - p.1) % 2 = 1))
  have hElen : E.length = n * n / 4 := oddLenPairs_length n
  have hE_pos : 1 ≤ E.length := by
    rw [hElen]
    have : 4 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  have hEnd : E.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs n)
  have hE_val : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n := fun p hp =>
    (mem_allIdxPairs n p).mp (List.mem_filter.mp hp).1
  let U := (oddLenSums n g).eraseDups
  let V := (evenLenSums n g).eraseDups
  have hU_cov : ∀ p ∈ E, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ U := by
    intro p hp
    have hpar : (p.2 - p.1) % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hp).2
    have hv := hE_val p hp
    dsimp [U, oddLenSums]
    rw [List.mem_eraseDups, List.mem_map]
    refine ⟨(p.2 - p.1, segSum g p.1 (p.2 - 1)), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hpar⟩
      unfold allLenSums
      rw [List.mem_flatMap]
      refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨p.2 - p.1 - 1, List.mem_range.mpr (by omega), ?_⟩
      have e1 : p.2 - p.1 - 1 + 1 = p.2 - p.1 := by omega
      have e2 : p.1 + (p.2 - p.1 - 1) = p.2 - 1 := by omega
      rw [e1, e2]
    · exact segSum_eq_prefix_diff g p.1 p.2 hv.1
  have hV_cov : ∀ p ∈ E, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ V := by
    intro p hp
    have hpar : (p.2 - p.1) % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hp).2
    have hv := hE_val p hp
    dsimp [V, evenLenSums]
    rw [List.mem_eraseDups, List.mem_map]
    refine ⟨(p.2 + 1 - p.1, segSum g p.1 p.2), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, decide_eq_true (by omega)⟩
      unfold allLenSums
      rw [List.mem_flatMap]
      refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨p.2 - p.1, List.mem_range.mpr (by omega), ?_⟩
      have e1 : p.2 - p.1 + 1 = p.2 + 1 - p.1 := by omega
      have e2 : p.1 + (p.2 - p.1) = p.2 := by omega
      rw [e1, e2]
    · have := segSum_eq_prefix_diff g p.1 (p.2 + 1) (by omega)
      simpa using this
  have hsq := bichromatic_subset_transition_sq n hn g hpos hinj E hEnd hE_pos hE_val
    U V (nodup_eraseDups_nat _) hU_cov hV_cov
  rw [hElen] at hsq
  exact hsq

/-- **Corollary 1b (`odd_problem_parity_product_floor`, Scope `MIN-ODD-ALL`):**
    For EVERY `n ≥ 2` and EVERY permutation `IsPerm n π`, letting `g(i) = 2 * π(i) + 1`:
      `(n * n / 4)² < 4 · (n - 1) · oddSumCount n g · evenSumCount n g`.
    In particular, for even `n = 2m`: `n⁴ < 64 · (n - 1) · oddSumCount n g · evenSumCount n g`. -/
theorem odd_problem_parity_product_floor (n : Nat) (hn : 2 ≤ n) (π : Nat → Nat)
    (hperm : IsPerm n π) :
    let g := affineSeq 2 1 π
    (n * n / 4) * (n * n / 4) < 4 * (n - 1) * oddSumCount n g * evenSumCount n g := by
  intro g
  have hpos : ∀ i, i < n → 1 ≤ g i := fun i _ => by dsimp [g, affineSeq]; omega
  have hinj : ∀ i j, i < n → j < n → g i = g j → i = j := fun i j hi hj heq => by
    dsimp [g, affineSeq] at heq
    exact hperm.2.1 i j hi hj (by omega)
  have hbase := length_parity_product_floor n hn g hpos hinj
  -- For g = 2π + 1, odd-length sums are odd and even-length sums are even:
  have hpar_seg : ∀ u d, segSum g u (u + d) % 2 = (d + 1) % 2 := by
    intro u d
    have haff := affine_segSum 2 1 π u d
    change segSum (affineSeq 2 1 π) u (u + d) % 2 = _
    rw [haff]; omega
  have hodd_le : oddLenDistinctCount n g ≤ oddSumCount n g := by
    unfold oddLenDistinctCount oddSumCount
    apply nodup_length_le_of_subset _ _ (nodup_eraseDups_nat _)
    intro s hs
    rw [List.mem_eraseDups] at hs
    unfold oddLenSums at hs
    rw [List.mem_map] at hs
    obtain ⟨⟨ℓ, s'⟩, hm, rfl⟩ := hs
    rw [List.mem_filter] at hm
    have hℓ_odd : ℓ % 2 = 1 := of_decide_eq_true hm.2
    unfold allLenSums at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨u, hu, hmu⟩ := hm.1
    rw [List.mem_range] at hu
    rw [List.mem_map] at hmu
    obtain ⟨d, hd, hpair⟩ := hmu
    rw [List.mem_range] at hd
    have h1 : d + 1 = ℓ := by injection hpair
    have h2 : segSum g u (u + d) = s' := by injection hpair
    subst h1; subst h2
    rw [List.mem_filter, List.mem_eraseDups]
    refine ⟨?_, decide_eq_true (by rw [hpar_seg u d]; exact hℓ_odd)⟩
    simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨u, hu, d, hd, rfl⟩
  have heven_le : evenLenDistinctCount n g ≤ evenSumCount n g := by
    unfold evenLenDistinctCount evenSumCount
    apply nodup_length_le_of_subset _ _ (nodup_eraseDups_nat _)
    intro s hs
    rw [List.mem_eraseDups] at hs
    unfold evenLenSums at hs
    rw [List.mem_map] at hs
    obtain ⟨⟨ℓ, s'⟩, hm, rfl⟩ := hs
    rw [List.mem_filter] at hm
    have hℓ_ev : ℓ % 2 = 0 := of_decide_eq_true hm.2
    unfold allLenSums at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨u, hu, hmu⟩ := hm.1
    rw [List.mem_range] at hu
    rw [List.mem_map] at hmu
    obtain ⟨d, hd, hpair⟩ := hmu
    rw [List.mem_range] at hd
    have h1 : d + 1 = ℓ := by injection hpair
    have h2 : segSum g u (u + d) = s' := by injection hpair
    subst h1; subst h2
    rw [List.mem_filter, List.mem_eraseDups]
    refine ⟨?_, decide_eq_true (by rw [hpar_seg u d]; exact hℓ_ev)⟩
    simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨u, hu, d, hd, rfl⟩
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * (n - 1)) hodd_le) heven_le
  exact Nat.lt_of_lt_of_le hbase hmul

/-- Reversed sequence `revSeq n π i = π (n - 1 - i)` preserves `IsPerm`, `evenSumCount`, and `oddSumCount`. -/
def revSeq (n : Nat) (π : Nat → Nat) (i : Nat) : Nat := π (n - 1 - i)

private theorem rangeSum_rev (n : Nat) (π : Nat → Nat) :
    ∀ u len, u + len ≤ n → rangeSum (revSeq n π) u len = rangeSum π (n - (u + len)) len := by
  intro u len
  induction len generalizing u with
  | zero => intro _; simp [rangeSum]
  | succ k ih =>
    intro hle
    have h1 : rangeSum (revSeq n π) u (k + 1) = rangeSum (revSeq n π) u k + revSeq n π (u + k) := rfl
    rw [h1, ih u (by omega)]
    have hsplit := rangeSum_add π (n - (u + (k + 1))) 1 k
    have e1 : 1 + k = k + 1 := by omega
    have e2 : n - (u + (k + 1)) + 1 = n - (u + k) := by omega
    rw [e1, e2] at hsplit
    have hfirst : rangeSum π (n - (u + (k + 1))) 1 = π (n - 1 - (u + k)) := by
      simp only [rangeSum, Nat.zero_add, Nat.add_zero]
      congr 1; omega
    rw [hsplit, hfirst]; dsimp [revSeq]; omega

private theorem revSeq_allConsecSums_same (n : Nat) (π : Nat → Nat) (s : Nat) :
    s ∈ allConsecSums n (revSeq n π) ↔ s ∈ allConsecSums n π := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, d, hd, rfl⟩
    have hseg : segSum (revSeq n π) u (u + d) = segSum π (n - 1 - (u + d)) ((n - 1 - (u + d)) + d) := by
      unfold segSum
      have e1 : u + d + 1 - u = d + 1 := by omega
      have e2 : n - 1 - (u + d) + d + 1 - (n - 1 - (u + d)) = d + 1 := by omega
      rw [e1, e2, rangeSum_rev n π u (d + 1) (by omega)]
      congr 1; omega
    exact ⟨n - 1 - (u + d), by omega, d, by omega, hseg.symm⟩
  · rintro ⟨u, hu, d, hd, rfl⟩
    have hseg : segSum (revSeq n π) (n - 1 - (u + d)) ((n - 1 - (u + d)) + d) = segSum π u (u + d) := by
      unfold segSum
      have e1 : n - 1 - (u + d) + d + 1 - (n - 1 - (u + d)) = d + 1 := by omega
      have e2 : u + d + 1 - u = d + 1 := by omega
      rw [e1, e2, rangeSum_rev n π (n - 1 - (u + d)) (d + 1) (by omega)]
      congr 1; omega
    exact ⟨n - 1 - (u + d), by omega, d, by omega, hseg⟩

private theorem revSeq_evenSumCount (n : Nat) (π : Nat → Nat) :
    evenSumCount n (revSeq n π) = evenSumCount n π := by
  unfold evenSumCount
  let A := (allConsecSums n (revSeq n π)).eraseDups.filter (fun s => decide (s % 2 = 0))
  let B := (allConsecSums n π).eraseDups.filter (fun s => decide (s % 2 = 0))
  have h1 := nodup_length_le_of_subset A B
    (List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _))
    (fun s hs => by
      dsimp [A, B] at hs ⊢; rw [List.mem_filter, List.mem_eraseDups] at hs ⊢
      exact ⟨(revSeq_allConsecSums_same n π s).mp hs.1, hs.2⟩)
  have h2 := nodup_length_le_of_subset B A
    (List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _))
    (fun s hs => by
      dsimp [A, B] at hs ⊢; rw [List.mem_filter, List.mem_eraseDups] at hs ⊢
      exact ⟨(revSeq_allConsecSums_same n π s).mpr hs.1, hs.2⟩)
  change A.length = B.length; omega

private theorem revSeq_oddSumCount (n : Nat) (π : Nat → Nat) :
    oddSumCount n (revSeq n π) = oddSumCount n π := by
  unfold oddSumCount
  let A := (allConsecSums n (revSeq n π)).eraseDups.filter (fun s => decide (s % 2 = 1))
  let B := (allConsecSums n π).eraseDups.filter (fun s => decide (s % 2 = 1))
  have h1 := nodup_length_le_of_subset A B
    (List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _))
    (fun s hs => by
      dsimp [A, B] at hs ⊢; rw [List.mem_filter, List.mem_eraseDups] at hs ⊢
      exact ⟨(revSeq_allConsecSums_same n π s).mp hs.1, hs.2⟩)
  have h2 := nodup_length_le_of_subset B A
    (List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _))
    (fun s hs => by
      dsimp [A, B] at hs ⊢; rw [List.mem_filter, List.mem_eraseDups] at hs ⊢
      exact ⟨(revSeq_allConsecSums_same n π s).mpr hs.1, hs.2⟩)
  change A.length = B.length; omega

/-- Helper: applying the parity-flip edge set `{(j, i) : j < i < n, g i % 2 = 1}` gives
    `(|E_flip| / 2)² ...`, specifically `E_flip.length² < 16 · (n - 1) · evenSumCount · oddSumCount`. -/
private theorem parity_flip_edges_bound (n : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    let E_flip := (allIdxPairs n).filter (fun p => decide (g p.2 % 2 = 1))
    1 ≤ E_flip.length →
      E_flip.length * E_flip.length < 16 * (n - 1) * evenSumCount n g * oddSumCount n g := by
  intro E_flip hposE
  let E0 := E_flip.filter (fun p => decide ((rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0))
  let E1 := E_flip.filter (fun p => decide ((rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 1))
  have hsplit : E0.length + E1.length = E_flip.length := by
    have h1 := length_filter_add_not (fun p => decide ((rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0)) E_flip
    have h2 : E_flip.filter (fun p => !decide ((rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0)) = E1 := by
      dsimp [E1]; apply List.filter_congr; intro p _
      have hm : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0 ∨ (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 1 := by omega
      rcases hm with h | h <;> simp [h]
    rw [h2] at h1; exact h1
  let Uev := (allConsecSums n g).eraseDups.filter (fun s => decide (s % 2 = 0))
  let Vod := (allConsecSums n g).eraseDups.filter (fun s => decide (s % 2 = 1))
  have hUev_nd : Uev.Nodup := List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _)
  have hVod_nd : Vod.Nodup := List.Nodup.sublist List.filter_sublist (nodup_eraseDups_nat _)
  have hEflip_nd : E_flip.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs n)
  by_cases h01 : E1.length ≤ E0.length
  · have hE0_pos : 1 ≤ E0.length := by omega
    have hE0_nd : E0.Nodup := List.Nodup.sublist List.filter_sublist hEflip_nd
    have hE0_val : ∀ p ∈ E0, p.1 < p.2 ∧ p.2 < n := fun p hp =>
      (mem_allIdxPairs n p).mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1
    have hU_cov : ∀ p ∈ E0, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ Uev := by
      intro p hp
      have hv := hE0_val p hp
      have hpar : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0 := of_decide_eq_true (List.mem_filter.mp hp).2
      dsimp [Uev]; rw [List.mem_filter, List.mem_eraseDups]
      exact ⟨prefix_diff_mem_all n g p.1 p.2 hv.1 (by omega), decide_eq_true hpar⟩
    have hV_cov : ∀ p ∈ E0, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ Vod := by
      intro p hp
      have hv := hE0_val p hp
      have hpar : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 0 := of_decide_eq_true (List.mem_filter.mp hp).2
      have hgi : g p.2 % 2 = 1 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hp).1).2
      have hdiff := prefix_diff_succ g p.1 p.2 (by omega)
      dsimp [Vod]; rw [List.mem_filter, List.mem_eraseDups]
      exact ⟨prefix_diff_mem_all n g p.1 (p.2 + 1) (by omega) (by omega), decide_eq_true (by omega)⟩
    have hsq := bichromatic_subset_transition_sq n hn g hpos hinj E0 hE0_nd hE0_pos hE0_val
      Uev Vod hVod_nd hU_cov hV_cov
    have h2 : E_flip.length ≤ 2 * E0.length := by omega
    have h2sq : E_flip.length * E_flip.length ≤ (2 * E0.length) * (2 * E0.length) := Nat.mul_le_mul h2 h2
    have hmul : (2 * E0.length) * (2 * E0.length) = 4 * (E0.length * E0.length) := by grind
    change E0.length * E0.length < 4 * (n - 1) * evenSumCount n g * oddSumCount n g at hsq
    grind
  · have hE1_pos : 1 ≤ E1.length := by omega
    have hE1_nd : E1.Nodup := List.Nodup.sublist List.filter_sublist hEflip_nd
    have hE1_val : ∀ p ∈ E1, p.1 < p.2 ∧ p.2 < n := fun p hp =>
      (mem_allIdxPairs n p).mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1
    have hU_cov : ∀ p ∈ E1, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ Vod := by
      intro p hp
      have hv := hE1_val p hp
      have hpar : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hp).2
      dsimp [Vod]; rw [List.mem_filter, List.mem_eraseDups]
      exact ⟨prefix_diff_mem_all n g p.1 p.2 hv.1 (by omega), decide_eq_true hpar⟩
    have hV_cov : ∀ p ∈ E1, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ Uev := by
      intro p hp
      have hv := hE1_val p hp
      have hpar : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hp).2
      have hgi : g p.2 % 2 = 1 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hp).1).2
      have hdiff := prefix_diff_succ g p.1 p.2 (by omega)
      dsimp [Uev]; rw [List.mem_filter, List.mem_eraseDups]
      exact ⟨prefix_diff_mem_all n g p.1 (p.2 + 1) (by omega) (by omega), decide_eq_true (by omega)⟩
    have hsq := bichromatic_subset_transition_sq n hn g hpos hinj E1 hE1_nd hE1_pos hE1_val
      Vod Uev hUev_nd hU_cov hV_cov
    have h2 : E_flip.length ≤ 2 * E1.length := by omega
    have h2sq : E_flip.length * E_flip.length ≤ (2 * E1.length) * (2 * E1.length) := Nat.mul_le_mul h2 h2
    have hmul : (2 * E1.length) * (2 * E1.length) = 4 * (E1.length * E1.length) := by grind
    change E1.length * E1.length < 4 * (n - 1) * oddSumCount n g * evenSumCount n g at hsq
    grind

/-- **Corollary 2 (`perm_sum_parity_product_floor` — First Universal `#34` Sum-Parity Product Floor, `MIN-ALL`):**
    For EVERY `n ≥ 2` and EVERY permutation `IsPerm n π` of `{1, …, n}`:
      `n² · (n - 1) < 256 · evenSumCount n π · oddSumCount n π`. -/
theorem perm_sum_parity_product_floor (n : Nat) (hn : 2 ≤ n) (π : Nat → Nat)
    (hperm : IsPerm n π) :
    n * n * (n - 1) < 256 * evenSumCount n π * oddSumCount n π := by
  let E_L := (allIdxPairs n).filter (fun p => decide (π p.2 % 2 = 1))
  let E_R := (allIdxPairs n).filter (fun p => decide (revSeq n π p.2 % 2 = 1))
  -- Count |E_L| + |E_R| = (# of odd entries) * (n - 1) ≥ ((n + 1) / 2) * (n - 1):
  -- Every odd entry position i < n contributes i pairs to E_L and (n - 1 - i) pairs to E_R!
  let I_odd := (List.range n).filter (fun i => decide (π i % 2 = 1))
  have hIodd_ge : (n + 1) / 2 ≤ I_odd.length := by
    -- Inject {0, ..., (n+1)/2 - 1} into I_odd via k ↦ index of odd number 2k + 1:
    let oddVals := (List.range ((n + 1) / 2)).map (fun k => 2 * k + 1)
    have hnd_ov : oddVals.Nodup :=
      nodup_map_on (fun k => 2 * k + 1) (List.range ((n + 1) / 2)) List.nodup_range (fun a _ b _ h => by omega)
    have hsub : ∀ v ∈ oddVals, v ∈ I_odd.map π := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
      have hk' := List.mem_range.mp hk
      obtain ⟨i, hi, hpi⟩ := hperm.2.2 (2 * k + 1) (by omega) (by omega)
      rw [List.mem_map]
      refine ⟨i, ?_, hpi⟩
      dsimp [I_odd]; rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hi, decide_eq_true (by omega)⟩
    have hle := nodup_length_le_of_subset oddVals (I_odd.map π) hnd_ov hsub
    simp only [oddVals, List.length_map, List.length_range] at hle
    exact hle
  -- Compute |E_L| + |E_R| = I_odd.length * (n - 1):
  have hEL_eq : E_L.length = (I_odd.map (fun i => i)).sum := by
    let F : Nat → List (Nat × Nat) := fun i => (List.range i).map (fun j => (j, i))
    have hnd_flat : (I_odd.flatMap F).Nodup := by
      apply nodup_flatMap_gen F I_odd (List.Nodup.sublist List.filter_sublist List.nodup_range)
      · intro i _; exact nodup_map_on _ _ List.nodup_range (fun a _ b _ h => by injection h)
      · intro i1 _ i2 _ hne p hp1 hp2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
        exact hne (congrArg Prod.snd heq).symm
    have hnd_EL : E_L.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs n)
    have hiff : ∀ p, p ∈ E_L ↔ p ∈ I_odd.flatMap F := by
      intro ⟨j, i⟩
      simp only [E_L, I_odd, F, List.mem_filter, mem_allIdxPairs, List.mem_flatMap,
                 List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hji, hin⟩, hodd⟩
        exact ⟨i, ⟨hin, hodd⟩, j, hji, rfl⟩
      · rintro ⟨i', ⟨hi', hodd⟩, j', hj', heq⟩
        have h1 : j' = j := by injection heq
        have h2 : i' = i := by injection heq
        subst h1; subst h2; exact ⟨⟨hj', hi'⟩, hodd⟩
    have hle1 := nodup_length_le_of_subset E_L (I_odd.flatMap F) hnd_EL (fun p hp => (hiff p).mp hp)
    have hle2 := nodup_length_le_of_subset (I_odd.flatMap F) E_L hnd_flat (fun p hp => (hiff p).mpr hp)
    have hflen : ∀ (L : List Nat), (L.flatMap F).length = (L.map (fun i => i)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, F, ih]
    rw [hflen] at hle1 hle2; omega
  have hER_eq : E_R.length = (I_odd.map (fun i => n - 1 - i)).sum := by
    let F : Nat → List (Nat × Nat) := fun i => (List.range (n - 1 - i)).map (fun j => (j, n - 1 - i))
    have hnd_flat : (I_odd.flatMap F).Nodup := by
      apply nodup_flatMap_gen F I_odd (List.Nodup.sublist List.filter_sublist List.nodup_range)
      · intro i _; exact nodup_map_on _ _ List.nodup_range (fun a _ b _ h => by injection h)
      · intro i1 hi1 i2 hi2 hne p hp1 hp2
        have h1lt := List.mem_range.mp (List.mem_filter.mp hi1).1
        have h2lt := List.mem_range.mp (List.mem_filter.mp hi2).1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
        have : n - 1 - i2 = n - 1 - i1 := congrArg Prod.snd heq
        omega
    have hnd_ER : E_R.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs n)
    have hiff : ∀ p, p ∈ E_R ↔ p ∈ I_odd.flatMap F := by
      intro ⟨j, i⟩
      constructor
      · intro hp
        have h1 := List.mem_filter.mp hp
        have hpair := (mem_allIdxPairs n (j, i)).mp h1.1
        have hodd : π (n - 1 - i) % 2 = 1 := of_decide_eq_true h1.2
        rw [List.mem_flatMap]
        refine ⟨n - 1 - i, ?_, ?_⟩
        · dsimp [I_odd]; rw [List.mem_filter]
          exact ⟨List.mem_range.mpr (by omega), decide_eq_true hodd⟩
        · dsimp [F]; rw [List.mem_map]
          refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
          simp only [Prod.mk.injEq]; exact ⟨trivial, by omega⟩
      · intro hp
        obtain ⟨i', hi', hmj⟩ := List.mem_flatMap.mp hp
        have hi'1 := List.mem_filter.mp hi'
        have hi'lt := List.mem_range.mp hi'1.1
        have hodd : π i' % 2 = 1 := of_decide_eq_true hi'1.2
        obtain ⟨j', hj', heq⟩ := List.mem_map.mp hmj
        have hj'lt := List.mem_range.mp hj'
        have h1 : j' = j := by injection heq
        have h2 : n - 1 - i' = i := by injection heq
        subst h1; subst h2
        dsimp [E_R]; rw [List.mem_filter]
        refine ⟨(mem_allIdxPairs n _).mpr ⟨hj'lt, by omega⟩, decide_eq_true ?_⟩
        dsimp [revSeq]
        have e : n - 1 - (n - 1 - i') = i' := by omega
        rw [e]; exact hodd
    have hle1 := nodup_length_le_of_subset E_R (I_odd.flatMap F) hnd_ER (fun p hp => (hiff p).mp hp)
    have hle2 := nodup_length_le_of_subset (I_odd.flatMap F) E_R hnd_flat (fun p hp => (hiff p).mpr hp)
    have hflen : ∀ (L : List Nat), (L.flatMap F).length = (L.map (fun i => n - 1 - i)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, F, ih]
    rw [hflen] at hle1 hle2; omega
  have hSumLR : E_L.length + E_R.length = I_odd.length * (n - 1) := by
    rw [hEL_eq, hER_eq]
    have hgen : ∀ (L : List Nat), (∀ i ∈ L, i < n) →
        (L.map (fun i => i)).sum + (L.map (fun i => n - 1 - i)).sum = L.length * (n - 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have ha := hL a (List.mem_cons_self ..)
        have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact hgen I_odd (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
  have h2max : n * (n - 1) ≤ 2 * (E_L.length + E_R.length) := by
    rw [hSumLR]
    have h1 : n ≤ 2 * ((n + 1) / 2) := by omega
    have h2 : n ≤ 2 * I_odd.length := by omega
    have := Nat.mul_le_mul_right (n - 1) h2
    grind
  by_cases hLR : E_R.length ≤ E_L.length
  · have h4EL : n * (n - 1) ≤ 4 * E_L.length := by omega
    have hEL_pos : 1 ≤ E_L.length := by
      have : 1 ≤ n * (n - 1) := Nat.mul_le_mul (by omega : 1 ≤ n) (by omega : 1 ≤ n - 1)
      omega
    have hbd := parity_flip_edges_bound n hn π (fun i hi => (hperm.1 i hi).1) hperm.2.1 hEL_pos
    change E_L.length * E_L.length < 16 * (n - 1) * evenSumCount n π * oddSumCount n π at hbd
    have hsq : (n * (n - 1)) * (n * (n - 1)) ≤ (4 * E_L.length) * (4 * E_L.length) :=
      Nat.mul_le_mul h4EL h4EL
    have hlt : (n - 1) * (n * n * (n - 1)) < (n - 1) * (256 * evenSumCount n π * oddSumCount n π) := by
      have e1 : (n * (n - 1)) * (n * (n - 1)) = (n - 1) * (n * n * (n - 1)) := by grind
      have e2 : (4 * E_L.length) * (4 * E_L.length) = 16 * (E_L.length * E_L.length) := by grind
      have e3 : 16 * (16 * (n - 1) * evenSumCount n π * oddSumCount n π) =
          (n - 1) * (256 * evenSumCount n π * oddSumCount n π) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · have h4ER : n * (n - 1) ≤ 4 * E_R.length := by omega
    have hER_pos : 1 ≤ E_R.length := by
      have : 1 ≤ n * (n - 1) := Nat.mul_le_mul (by omega : 1 ≤ n) (by omega : 1 ≤ n - 1)
      omega
    have hpos_rev : ∀ i, i < n → 1 ≤ revSeq n π i := fun i hi => (hperm.1 (n - 1 - i) (by omega)).1
    have hinj_rev : ∀ i j, i < n → j < n → revSeq n π i = revSeq n π j → i = j := fun i j hi hj heq => by
      have := hperm.2.1 (n - 1 - i) (n - 1 - j) (by omega) (by omega) heq; omega
    have hbd := parity_flip_edges_bound n hn (revSeq n π) hpos_rev hinj_rev hER_pos
    change E_R.length * E_R.length < 16 * (n - 1) * evenSumCount n (revSeq n π) * oddSumCount n (revSeq n π) at hbd
    rw [revSeq_evenSumCount, revSeq_oddSumCount] at hbd
    have hsq : (n * (n - 1)) * (n * (n - 1)) ≤ (4 * E_R.length) * (4 * E_R.length) :=
      Nat.mul_le_mul h4ER h4ER
    have hlt : (n - 1) * (n * n * (n - 1)) < (n - 1) * (256 * evenSumCount n π * oddSumCount n π) := by
      have e1 : (n * (n - 1)) * (n * (n - 1)) = (n - 1) * (n * n * (n - 1)) := by grind
      have e2 : (4 * E_R.length) * (4 * E_R.length) = 16 * (E_R.length * E_R.length) := by grind
      have e3 : 16 * (16 * (n - 1) * evenSumCount n π * oddSumCount n π) =
          (n - 1) * (256 * evenSumCount n π * oddSumCount n π) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Exact `Nat` Cauchy–Schwarz on residue-class counts: `q · ∑ c_r² ≥ (∑ c_r)²`. -/
private theorem nat_cs_sq (q : Nat) (c : Nat → Nat) :
    ((List.range q).map c).sum * ((List.range q).map c).sum ≤
      q * ((List.range q).map (fun r => c r * c r)).sum := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    let S := ((List.range m).map c).sum
    let Q := ((List.range m).map (fun r => c r * c r)).sum
    have h2 : 2 * S * c m ≤ Q + m * (c m * c m) := by
      have hgen : ∀ (L : List Nat), 2 * (L.map c).sum * c m ≤
          (L.map (fun r => c r * c r)).sum + L.length * (c m * c m) := by
        intro L
        induction L with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ham : 2 * c a * c m ≤ c a * c a + c m * c m := by
            rcases Nat.le_total (c a) (c m) with h | h
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
              rw [ht]; grind
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
              rw [ht]; grind
          grind
      have h := hgen (List.range m)
      simpa using h
    change (S + c m) * (S + c m) ≤ (m + 1) * (Q + c m * c m)
    change S * S ≤ m * Q at ih
    grind

private theorem nat_mod_eq_of_sub_mod_zero {x y q : Nat} (hxy : x ≤ y) (h : (y - x) % q = 0) :
    x % q = y % q := by
  have hd : y - x = q * ((y - x) / q) := by
    have := Nat.div_add_mod (y - x) q; omega
  have hy : y = x + q * ((y - x) / q) := by omega
  rw [hy, Nat.add_mul_mod_self_left]

private theorem nat_sub_mod_zero_of_mod_eq {x y q : Nat} (hxy : x ≤ y) (h : x % q = y % q) :
    (y - x) % q = 0 := by
  have h1 := Nat.div_add_mod x q
  have h2 := Nat.div_add_mod y q
  have hdiv : x / q ≤ y / q := Nat.div_le_div_right hxy
  have hsub : y - x = q * (y / q - x / q) := by
    have hm : q * (x / q) + q * (y / q - x / q) = q * (y / q) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  rw [hsub, Nat.mul_mod_right]

/-- **Corollary 3 (`mod_zero_class_floor` — Universal Class-`0` Modular Floor, `∀ q ≥ 2, n > q`):**
    For EVERY `q ≥ 2`, `n > q`, and ANY positive injective `g` on `0 .. n-1`:
      `n² · (n - q)² < 16 · q² · (n - 1) · modZeroSumCount q n g · distinctSumCount n g`. -/
theorem mod_zero_class_floor (q n : Nat) (hq : 2 ≤ q) (hnq : q < n) (g : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ g i)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    n * n * ((n - q) * (n - q)) <
      16 * (q * q) * (n - 1) * modZeroSumCount q n g * distinctSumCount n g := by
  let E0 := (allIdxPairs n).filter (fun p => decide ((rangeSum g 0 p.2 - rangeSum g 0 p.1) % q = 0))
  have hE0_nd : E0.Nodup := List.Nodup.sublist List.filter_sublist (nodup_allIdxPairs n)
  have hE0_val : ∀ p ∈ E0, p.1 < p.2 ∧ p.2 < n := fun p hp =>
    (mem_allIdxPairs n p).mp (List.mem_filter.mp hp).1
  -- Count |E0| via residue classes c(r) = #{k < n : rangeSum g 0 k % q = r}:
  let cls : Nat → List Nat := fun r => (List.range n).filter (fun k => decide (rangeSum g 0 k % q = r))
  let c : Nat → Nat := fun r => (cls r).length
  -- 1. ∑_{r < q} c r = n:
  have hSumC : ((List.range q).map c).sum = n := by
    have hflat_nd : ((List.range q).flatMap cls).Nodup := by
      apply nodup_flatMap_gen cls (List.range q) List.nodup_range
      · intro r _; exact List.Nodup.sublist List.filter_sublist List.nodup_range
      · intro r1 _ r2 _ hne k hk1 hk2
        have h1 : rangeSum g 0 k % q = r1 := of_decide_eq_true (List.mem_filter.mp hk1).2
        have h2 : rangeSum g 0 k % q = r2 := of_decide_eq_true (List.mem_filter.mp hk2).2
        exact hne (h1.symm.trans h2)
    have hiff : ∀ k, k ∈ (List.range q).flatMap cls ↔ k ∈ List.range n := by
      intro k
      simp only [cls, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hk, _⟩; exact hk
      · intro hk; exact ⟨rangeSum g 0 k % q, Nat.mod_lt _ (by omega), hk, rfl⟩
    have h1 := nodup_length_le_of_subset ((List.range q).flatMap cls) (List.range n) hflat_nd
      (fun k hk => (hiff k).mp hk)
    have h2 := nodup_length_le_of_subset (List.range n) ((List.range q).flatMap cls) List.nodup_range
      (fun k hk => (hiff k).mpr hk)
    have hflen : ∀ (L : List Nat), (L.flatMap cls).length = (L.map c).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, c, ih]
    rw [hflen, List.length_range] at h1 h2; omega
  -- 2. 2 * |E0| = ∑_{r < q} c r * (c r - 1):
  have h2E0 : 2 * E0.length = ((List.range q).map (fun r => c r * (c r - 1))).sum := by
    let symPairs : Nat → List (Nat × Nat) := fun r =>
      (cls r).flatMap (fun a => ((cls r).filter (fun b => decide (a ≠ b))).map (fun b => (a, b)))
    let allSym := (List.range q).flatMap symPairs
    have hlen_sym : ∀ r, (symPairs r).length = c r * (c r - 1) := by
      intro r
      have hnd_r : (cls r).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
      dsimp [symPairs, c]
      have hgen : ∀ (L M : List Nat), M.Nodup → (∀ a ∈ L, a ∈ M) →
          (L.flatMap (fun a => (M.filter (fun b => decide (a ≠ b))).map (fun b => (a, b)))).length =
          L.length * (M.length - 1) := by
        intro L M hMnd hLM
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
          rw [ih (fun x hx => hLM x (List.mem_cons_of_mem a hx))]
          have haM := hLM a (List.mem_cons_self ..)
          have hfil : (M.filter (fun b => decide (a ≠ b))).length = M.length - 1 := by
            have hadd := length_filter_add_not (fun b => decide (a ≠ b)) M
            have heq1 : (M.filter (fun b => !decide (a ≠ b))).length = 1 := by
              have hcon : M.filter (fun b => !decide (a ≠ b)) = M.filter (fun b => decide (b = a)) := by
                apply List.filter_congr; intro b _
                by_cases h : b = a <;> simp [h, Ne.symm]
              rw [hcon]
              have hnot_nil : ∀ (xs : List Nat) (x : Nat), x ∉ xs → xs.filter (fun b => decide (b = x)) = [] := by
                intro xs x hnot
                induction xs with
                | nil => rfl
                | cons y ys ihy =>
                  have hne : y ≠ x := fun h => hnot (by simp [h])
                  simp [hne, ihy (fun hm => hnot (by simp [hm]))]
              have hmem1 : ∀ (K : List Nat), K.Nodup → a ∈ K → (K.filter (fun b => decide (b = a))).length = 1 := by
                intro K hKnd haK
                induction K with
                | nil => simp at haK
                | cons x xs ihx =>
                  rw [List.nodup_cons] at hKnd
                  by_cases hxa : x = a
                  · subst hxa
                    simp [hnot_nil xs x hKnd.1]
                  · have hxs : a ∈ xs := by
                      rcases List.mem_cons.mp haK with rfl | hm
                      · exact absurd rfl hxa
                      · exact hm
                    simp [hxa, ihx hKnd.2 hxs]
              exact hmem1 M hMnd haM
            omega
          rw [hfil]; omega
      exact hgen (cls r) (cls r) hnd_r (fun _ h => h)
    have hallSym_len : allSym.length = ((List.range q).map (fun r => c r * (c r - 1))).sum := by
      dsimp [allSym]
      have hgen : ∀ (L : List Nat), (L.flatMap symPairs).length = (L.map (fun r => (symPairs r).length)).sum := by
        intro L; induction L with
        | nil => simp
        | cons a as ih => simp [List.flatMap_cons, ih]
      rw [hgen]; congr 1; apply List.map_congr_left; intro r _; exact hlen_sym r
    have hallSym_nd : allSym.Nodup := by
      apply nodup_flatMap_gen symPairs (List.range q) List.nodup_range
      · intro r _
        have hnd_r : (cls r).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
        apply nodup_flatMap_gen _ (cls r) hnd_r
        · intro a _
          exact nodup_map_on _ _ (List.Nodup.sublist List.filter_sublist hnd_r) (fun x _ y _ h => by injection h)
        · intro a1 _ a2 _ hne p hp1 hp2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
          exact hne (congrArg Prod.fst heq).symm
      · intro r1 _ r2 _ hne p hp1 hp2
        obtain ⟨a1, ha1, hmb1⟩ := List.mem_flatMap.mp hp1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmb1
        obtain ⟨a2, ha2, hmb2⟩ := List.mem_flatMap.mp hp2
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hmb2
        have haeq : a2 = a1 := congrArg Prod.fst heq
        subst haeq
        have h1 : rangeSum g 0 a2 % q = r1 := of_decide_eq_true (List.mem_filter.mp ha1).2
        have h2 : rangeSum g 0 a2 % q = r2 := of_decide_eq_true (List.mem_filter.mp ha2).2
        exact hne (h1.symm.trans h2)
    let E0_swap := E0.map (fun p => (p.2, p.1))
    have hswap_nd : E0_swap.Nodup := nodup_map_on _ E0 hE0_nd (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
      have h1 : b1 = b2 := by injection h
      have h2 : a1 = a2 := by injection h
      simp [h1, h2])
    have happ_nd : (E0 ++ E0_swap).Nodup := by
      rw [List.nodup_append]
      refine ⟨hE0_nd, hswap_nd, fun p hp q' hq' heq => ?_⟩
      subst heq
      have h1 := hE0_val p hp
      obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hq'
      have h2 := hE0_val r hr
      have : r.2 = p.1 ∧ r.1 = p.2 := by rw [← hreq]; exact ⟨rfl, rfl⟩
      omega
    have hiff : ∀ p, p ∈ allSym ↔ p ∈ E0 ++ E0_swap := by
      intro ⟨a, b⟩
      simp only [allSym, symPairs, cls, E0, E0_swap, List.mem_flatMap, List.mem_map,
                 List.mem_filter, List.mem_range, List.mem_append, mem_allIdxPairs, decide_eq_true_eq]
      constructor
      · rintro ⟨r, _, a', ⟨ha', hma'⟩, b', ⟨⟨hb', hmb'⟩, hne⟩, heq⟩
        have h1 : a' = a := by injection heq
        have h2 : b' = b := by injection heq
        subst a'; subst b'
        by_cases hab : a < b
        · left
          have hm := prefix_mono g a b (by omega)
          exact ⟨⟨hab, hb'⟩, nat_sub_mod_zero_of_mod_eq hm (hma'.trans hmb'.symm)⟩
        · right
          have hba : b < a := by omega
          have hm := prefix_mono g b a (by omega)
          exact ⟨(b, a), ⟨⟨hba, ha'⟩, nat_sub_mod_zero_of_mod_eq hm (hmb'.trans hma'.symm)⟩, rfl⟩
      · rintro (⟨⟨hab, hb⟩, hmod⟩ | ⟨⟨b', a'⟩, ⟨⟨hba, ha'⟩, hmod⟩, heq⟩)
        · have hm := prefix_mono g a b (by omega)
          have hmeq := nat_mod_eq_of_sub_mod_zero hm hmod
          refine ⟨rangeSum g 0 a % q, Nat.mod_lt _ (by omega), a, ⟨by omega, rfl⟩,
                  b, ⟨⟨hb, hmeq.symm⟩, by omega⟩, rfl⟩
        · have h1 : a' = a := by injection heq
          have h2 : b' = b := by injection heq
          subst a'; subst b'
          have hm := prefix_mono g b a (by omega)
          have hmeq := nat_mod_eq_of_sub_mod_zero hm hmod
          refine ⟨rangeSum g 0 a % q, Nat.mod_lt _ (by omega), a, ⟨ha', rfl⟩,
                  b, ⟨⟨by omega, hmeq⟩, by omega⟩, rfl⟩
    have h1 := nodup_length_le_of_subset allSym (E0 ++ E0_swap) hallSym_nd (fun p hp => (hiff p).mp hp)
    have h2 := nodup_length_le_of_subset (E0 ++ E0_swap) allSym happ_nd (fun p hp => (hiff p).mpr hp)
    simp only [List.length_append, E0_swap, List.length_map, hallSym_len] at h1 h2
    omega
  -- 3. By nat_cs_sq: 2 * q * |E0| ≥ n * (n - q):
  have hE0_lb : n * (n - q) ≤ 2 * q * E0.length := by
    have hcs := nat_cs_sq q c
    rw [hSumC] at hcs
    have hsplit : ((List.range q).map (fun r => c r * (c r - 1))).sum + ((List.range q).map c).sum =
        ((List.range q).map (fun r => c r * c r)).sum := by
      have hgen : ∀ (L : List Nat),
          (L.map (fun r => c r * (c r - 1))).sum + (L.map c).sum =
          (L.map (fun r => c r * c r)).sum := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : c a * (c a - 1) + c a = c a * c a := by
            cases hca : c a with
            | zero => simp
            | succ k => simp [Nat.mul_succ]
          omega
      exact hgen (List.range q)
    rw [← h2E0, hSumC] at hsplit
    have hmul : q * (2 * E0.length + n) = 2 * q * E0.length + q * n := by grind
    have hsub : n * (n - q) + q * n = n * n := by
      have h1 : (n - q) + q = n := by omega
      calc n * (n - q) + q * n = n * (n - q) + n * q := by rw [Nat.mul_comm q n]
        _ = n * ((n - q) + q) := by rw [← Nat.mul_add]
        _ = n * n := by rw [h1]
    rw [← hsplit, hmul] at hcs
    omega
  -- 4. Apply Master Lemma to E0 with U = mod-0 sums, V = all sums:
  have hE0_pos : 1 ≤ E0.length := by
    have h1 : 1 ≤ n * (n - q) := Nat.mul_le_mul (by omega : 1 ≤ n) (by omega : 1 ≤ n - q)
    by_cases h0 : E0.length = 0
    · rw [h0] at hE0_lb; simp at hE0_lb; omega
    · omega
  let U0 := (allConsecSums n g).eraseDups.filter (fun s => decide (s % q = 0))
  let Vall := (allConsecSums n g).eraseDups
  have hU0_cov : ∀ p ∈ E0, rangeSum g 0 p.2 - rangeSum g 0 p.1 ∈ U0 := by
    intro p hp
    have hv := hE0_val p hp
    have hmod : (rangeSum g 0 p.2 - rangeSum g 0 p.1) % q = 0 := of_decide_eq_true (List.mem_filter.mp hp).2
    dsimp [U0]; rw [List.mem_filter, List.mem_eraseDups]
    exact ⟨prefix_diff_mem_all n g p.1 p.2 hv.1 (by omega), decide_eq_true hmod⟩
  have hVall_cov : ∀ p ∈ E0, rangeSum g 0 (p.2 + 1) - rangeSum g 0 p.1 ∈ Vall := by
    intro p hp
    have hv := hE0_val p hp
    dsimp [Vall]; rw [List.mem_eraseDups]
    exact prefix_diff_mem_all n g p.1 (p.2 + 1) (by omega) (by omega)
  have hsq := bichromatic_subset_transition_sq n (by omega) g hpos hinj E0 hE0_nd hE0_pos hE0_val
    U0 Vall (nodup_eraseDups_nat _) hU0_cov hVall_cov
  have hsq_lb : (n * (n - q)) * (n * (n - q)) ≤ (2 * q * E0.length) * (2 * q * E0.length) :=
    Nat.mul_le_mul hE0_lb hE0_lb
  have e1 : (n * (n - q)) * (n * (n - q)) = n * n * ((n - q) * (n - q)) := by grind
  have e2 : (2 * q * E0.length) * (2 * q * E0.length) = 4 * (q * q) * (E0.length * E0.length) := by grind
  have hmul_strict : 4 * (q * q) * (E0.length * E0.length) <
      4 * (q * q) * (4 * (n - 1) * U0.length * Vall.length) :=
    Nat.mul_lt_mul_of_pos_left hsq (by have := Nat.mul_le_mul hq hq; omega)
  have e3 : 4 * (q * q) * (4 * (n - 1) * U0.length * Vall.length) =
      16 * (q * q) * (n - 1) * modZeroSumCount q n g * distinctSumCount n g := by
    change 4 * (q * q) * (4 * (n - 1) * modZeroSumCount q n g * distinctSumCount n g) = _
    grind
  omega

/-! ## Section 4: `Nat` Cauchy–Schwarz on `a_i · c_i ≥ r_i²` & Exact `Nat.sqrt` Sum Identities -/

/-- Exact 5-line zero-`Real` Cauchy–Schwarz:
    if `∀ i < m, r i * r i ≤ a i * c i`, then `(∑ r i)² ≤ (∑ a i) · (∑ c i)`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

theorem sumNat_congr (m : Nat) (f g : Nat → Nat) (h : ∀ k, k < m → f k = g k) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumNat_add (m : Nat) (f g : Nat → Nat) :
    sumNat m (fun k => f k + g k) = sumNat m f + sumNat m g := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_le (m : Nat) (f g : Nat → Nat) (h : ∀ k, k < m → f k ≤ g k) :
    sumNat m f ≤ sumNat m g := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    simp only [sumNat]; omega

private theorem nat_am_gm_prod {a1 c1 a2 c2 r1 r2 : Nat}
    (h1 : r1 * r1 ≤ a1 * c1) (h2 : r2 * r2 ≤ a2 * c2) :
    2 * r1 * r2 ≤ a1 * c2 + a2 * c1 := by
  have hsq1 : (2 * r1 * r2) * (2 * r1 * r2) ≤ 4 * (a1 * c1) * (a2 * c2) := by
    have hm := Nat.mul_le_mul h1 h2
    have e1 : (2 * r1 * r2) * (2 * r1 * r2) = 4 * ((r1 * r1) * (r2 * r2)) := by grind
    have e2 : 4 * (a1 * c1) * (a2 * c2) = 4 * ((a1 * c1) * (a2 * c2)) := by grind
    omega
  have hsq2 : 4 * (a1 * c2) * (a2 * c1) ≤ (a1 * c2 + a2 * c1) * (a1 * c2 + a2 * c1) := by
    rcases Nat.le_total (a1 * c2) (a2 * c1) with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h; rw [ht]; grind
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h; rw [ht]; grind
  have hcomm : 4 * (a1 * c1) * (a2 * c2) = 4 * (a1 * c2) * (a2 * c1) := by grind
  have htot : (2 * r1 * r2) * (2 * r1 * r2) ≤ (a1 * c2 + a2 * c1) * (a1 * c2 + a2 * c1) := by omega
  apply Nat.le_of_not_lt
  intro hlt
  have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  omega

theorem nat_sqrt_cauchy_schwarz (m : Nat) (a c r : Nat → Nat)
    (h : ∀ i, i < m → r i * r i ≤ a i * c i) :
    sumNat m r * sumNat m r ≤ sumNat m a * sumNat m c := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hlast := h m (by omega)
    have hcross_gen : ∀ t, t ≤ m → 2 * sumNat t r * r m ≤ sumNat t a * c m + a m * sumNat t c := by
      intro t
      induction t with
      | zero => intro _; simp [sumNat]
      | succ k ihk =>
        intro hkm
        have h1 := ihk (by omega)
        have h2 := nat_am_gm_prod (h k (by omega)) hlast
        simp only [sumNat]
        let Sr := sumNat k r; let Sa := sumNat k a; let Sc := sumNat k c
        change 2 * Sr * r m ≤ Sa * c m + a m * Sc at h1
        change 2 * (Sr + r k) * r m ≤ (Sa + a k) * c m + a m * (Sc + c k)
        grind
    have hcross := hcross_gen m (Nat.le_refl m)
    simp only [sumNat]
    let Sr := sumNat m r; let Sa := sumNat m a; let Sc := sumNat m c
    change Sr * Sr ≤ Sa * Sc at ih'
    change 2 * Sr * r m ≤ Sa * c m + a m * Sc at hcross
    change (Sr + r m) * (Sr + r m) ≤ (Sa + a m) * (Sc + c m)
    grind

/-- Elementary `Nat.sqrt` helpers proved directly from `Nat.sqrt_le` and `Nat.lt_succ_sqrt`. -/
private theorem nat_le_sqrt_of_sq_le {s n : Nat} (h : s * s ≤ n) : s ≤ Nat.sqrt n := by
  apply Nat.le_of_not_lt; intro hlt
  have h1 : Nat.sqrt n + 1 ≤ s := by omega
  have h2 := Nat.mul_le_mul h1 h1
  have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  omega

private theorem nat_sqrt_lt_of_lt_sq {s n : Nat} (h : n < s * s) : Nat.sqrt n < s := by
  apply Nat.lt_of_not_le; intro hge
  have h1 := Nat.mul_le_mul hge hge
  have h2 := Nat.sqrt_le n
  omega

private theorem nat_sqrt_sq_eq (s : Nat) : Nat.sqrt (s * s) = s := by
  have h1 := nat_le_sqrt_of_sq_le (Nat.le_refl (s * s))
  have h2 := nat_sqrt_lt_of_lt_sq (s := s + 1) (n := s * s) (by grind)
  omega

/-- `sumSqrt m = ∑_{j=1}^{m} Nat.sqrt j`. -/
def sumSqrt (m : Nat) : Nat := sumNat m (fun j => Nat.sqrt (j + 1))

theorem sumSqrt_exact (m : Nat) :
    let s := Nat.sqrt m
    6 * sumSqrt m + 3 * (s * s) = 4 * (s * s * s) + 6 * s * (m - s * s) + 5 * s := by
  induction m with
  | zero =>
    have h0 : Nat.sqrt 0 = 0 := by
      have := nat_sqrt_lt_of_lt_sq (s := 1) (n := 0) (by decide); omega
    dsimp only; rw [h0]; simp [sumSqrt, sumNat]
  | succ k ih =>
    let s := Nat.sqrt k
    have hs_le : s * s ≤ k := Nat.sqrt_le k
    have hs_lt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
    have hstep : sumSqrt (k + 1) = sumSqrt k + Nat.sqrt (k + 1) := rfl
    dsimp only at ih ⊢
    rw [hstep]
    by_cases hjump : (s + 1) * (s + 1) = k + 1
    · have hsq_eq : Nat.sqrt (k + 1) = s + 1 := by
        rw [← hjump]; exact nat_sqrt_sq_eq (s + 1)
      rw [hsq_eq]
      have hsub : k + 1 - (s + 1) * (s + 1) = 0 := by omega
      rw [hsub]
      have hsubk : k - s * s = 2 * s := by grind
      change 6 * sumSqrt k + 3 * (s * s) = 4 * (s * s * s) + 6 * s * (k - s * s) + 5 * s at ih
      rw [hsubk] at ih
      grind
    · have hlt : k + 1 < (s + 1) * (s + 1) := by omega
      have hge : s * s ≤ k + 1 := by omega
      have hsq_eq : Nat.sqrt (k + 1) = s := by
        have h1 : s ≤ Nat.sqrt (k + 1) := nat_le_sqrt_of_sq_le hge
        have h2 : Nat.sqrt (k + 1) < s + 1 := nat_sqrt_lt_of_lt_sq hlt
        omega
      rw [hsq_eq]
      change 6 * sumSqrt k + 3 * (s * s) = 4 * (s * s * s) + 6 * s * (k - s * s) + 5 * s at ih
      have hsub : k + 1 - s * s = (k - s * s) + 1 := by omega
      rw [hsub]
      grind

/-- Exact symmetric triangular sqrt sum `triSqrt M = Nat.sqrt M + 2 · sumSqrt (M - 1)` satisfies:
    `3 · triSqrt M + 3 s² = 4 s³ + 6 s (M - s²) + 2 s` (`s = Nat.sqrt M`) for all `M ≥ 1`. -/
def triSqrt (M : Nat) : Nat := Nat.sqrt M + 2 * sumSqrt (M - 1)

theorem triSqrt_exact (M : Nat) (hM : 1 ≤ M) :
    let s := Nat.sqrt M
    3 * triSqrt M + 3 * (s * s) = 4 * (s * s * s) + 6 * s * (M - s * s) + 2 * s := by
  have he := sumSqrt_exact M
  have hsplit : sumSqrt M = sumSqrt (M - 1) + Nat.sqrt M := by
    cases M with
    | zero => omega
    | succ k => simp [sumSqrt, sumNat]
  unfold triSqrt
  dsimp only at he ⊢
  rw [hsplit] at he
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    grind

/-- For EVERY `M ≥ 4`, `(triSqrt M)² ≥ M³` (`9 · (triSqrt M)² ≥ 9 M³`). -/
theorem triSqrt_sq_ge_cube (M : Nat) (hM : 4 ≤ M) :
    M * M * M ≤ triSqrt M * triSqrt M := by
  let s := Nat.sqrt M
  let r := M - s * s
  have hs2 : 2 ≤ s := nat_le_sqrt_of_sq_le (by omega : 2 * 2 ≤ M)
  have hs_le : s * s ≤ M := Nat.sqrt_le M
  have hs_lt : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M
  have hr_le : r ≤ 2 * s := by dsimp [r]; grind
  have hM_eq : M = s * s + r := by dsimp [r]; omega
  have hex := triSqrt_exact M (by omega)
  dsimp only at hex
  change 3 * triSqrt M + 3 * (s * s) = 4 * (s * s * s) + 6 * s * r + 2 * s at hex
  have hInt : 9 * ((M : Int) ^ 3) ≤ ((3 * triSqrt M : Nat) : Int) ^ 2 := by
    have hT : ((3 * triSqrt M : Nat) : Int) =
        4 * (s : Int) ^ 3 - 3 * (s : Int) ^ 2 + 2 * (s : Int) + 6 * (s : Int) * (r : Int) := by
      have hs2c : ((s * s : Nat) : Int) = (s : Int) ^ 2 := by rw [Int.natCast_mul]; grind
      have hs3c : ((s * s * s : Nat) : Int) = (s : Int) ^ 3 := by rw [Int.natCast_mul, Int.natCast_mul]; grind
      have hsr : ((6 * s * r : Nat) : Int) = 6 * (s : Int) * (r : Int) := by rw [Int.natCast_mul, Int.natCast_mul]; grind
      omega
    have hMI : (M : Int) = (s : Int) ^ 2 + (r : Int) := by
      have : ((s * s : Nat) : Int) = (s : Int) ^ 2 := by rw [Int.natCast_mul]; grind
      omega
    rw [hT, hMI]
    let u : Int := (s : Int) - 2
    have hu : 0 ≤ u := by dsimp [u]; omega
    have hr_nn : (0 : Int) ≤ (r : Int) := by omega
    have hv : (0 : Int) ≤ 2 * (s : Int) - (r : Int) := by omega
    have hB1 : 0 ≤ 7 * (s : Int) ^ 6 - 24 * (s : Int) ^ 5 + 25 * (s : Int) ^ 4 -
        12 * (s : Int) ^ 3 + 4 * (s : Int) ^ 2 := by
      have hfac : 7 * (s : Int) ^ 6 - 24 * (s : Int) ^ 5 + 25 * (s : Int) ^ 4 -
          12 * (s : Int) ^ 3 + 4 * (s : Int) ^ 2 =
          (s : Int) ^ 2 * u * (u * (7 * (s : Int) ^ 2 + 4 * (s : Int) + 13) + 24) := by
        dsimp [u]; grind
      rw [hfac]
      have h1 : 0 ≤ (s : Int) ^ 2 := int_sq_nonneg _
      have h2 : 0 ≤ 7 * (s : Int) ^ 2 + 4 * (s : Int) + 13 := by omega
      exact Int.mul_nonneg (Int.mul_nonneg h1 hu) (by have := Int.mul_nonneg hu h2; omega)
    have hB2 : 0 ≤ (r : Int) * (21 * (s : Int) ^ 4 - 36 * (s : Int) ^ 3 + 24 * (s : Int) ^ 2) := by
      have hfac : 21 * (s : Int) ^ 4 - 36 * (s : Int) ^ 3 + 24 * (s : Int) ^ 2 =
          3 * (s : Int) ^ 2 * (7 * u ^ 2 + 16 * u + 12) := by
        dsimp [u]; grind
      rw [hfac]
      have h1 : 0 ≤ (s : Int) ^ 2 := int_sq_nonneg _
      have h2 : 0 ≤ u ^ 2 := int_sq_nonneg _
      exact Int.mul_nonneg hr_nn (Int.mul_nonneg (by omega) (by omega))
    have hB3 : 0 ≤ (r : Int) ^ 2 * (9 * (s : Int) ^ 2 - 9 * (r : Int)) := by
      have h1 : 0 ≤ (r : Int) ^ 2 := int_sq_nonneg _
      have h2 : 9 * (s : Int) ^ 2 - 9 * (r : Int) = 9 * (s : Int) * u + 9 * (2 * (s : Int) - (r : Int)) := by
        dsimp [u]; grind
      rw [h2]
      exact Int.mul_nonneg h1 (by have := Int.mul_nonneg (by omega : (0 : Int) ≤ 9 * (s : Int)) hu; omega)
    have hIdent : (4 * (s : Int) ^ 3 - 3 * (s : Int) ^ 2 + 2 * (s : Int) + 6 * (s : Int) * (r : Int)) ^ 2 -
        9 * ((s : Int) ^ 2 + (r : Int)) ^ 3 =
        (7 * (s : Int) ^ 6 - 24 * (s : Int) ^ 5 + 25 * (s : Int) ^ 4 - 12 * (s : Int) ^ 3 + 4 * (s : Int) ^ 2) +
        (r : Int) * (21 * (s : Int) ^ 4 - 36 * (s : Int) ^ 3 + 24 * (s : Int) ^ 2) +
        (r : Int) ^ 2 * (9 * (s : Int) ^ 2 - 9 * (r : Int)) := by grind
    omega
  have hcast : ((9 * (M * M * M) : Nat) : Int) ≤ ((9 * (triSqrt M * triSqrt M) : Nat) : Int) := by
    have e1 : ((9 * (M * M * M) : Nat) : Int) = 9 * ((M : Int) ^ 3) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
    have e2 : ((9 * (triSqrt M * triSqrt M) : Nat) : Int) = ((3 * triSqrt M : Nat) : Int) ^ 2 := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
    omega
  have hnat : 9 * (M * M * M) ≤ 9 * (triSqrt M * triSqrt M) := Int.ofNat_le.mp hcast
  omega

/-! ## Section 5: Corollary 4 — Same-Length `E(π)` Parity-Product & Total Floor -/

private theorem sumNat_shift_succ (m : Nat) (f : Nat → Nat) :
    f 0 + sumNat m (fun k => f (k + 1)) = sumNat (m + 1) f := by
  induction m with
  | zero => simp [sumNat]
  | succ u ihu =>
    have hL : sumNat (u + 1) (fun k => f (k + 1)) = sumNat u (fun k => f (k + 1)) + f (u + 1) := rfl
    have hR : sumNat (u + 1 + 1) f = sumNat (u + 1) f + f (u + 1) := rfl
    rw [hL, hR, ← ihu]; omega

private theorem sumNat_rev (m : Nat) (f : Nat → Nat) :
    sumNat m (fun k => f (m - 1 - k)) = sumNat m f := by
  induction m generalizing f with
  | zero => simp [sumNat]
  | succ m ih =>
    have h1 : sumNat (m + 1) (fun k => f (m - k)) = f 0 + sumNat m (fun k => f (m - k)) := by
      simp only [sumNat, Nat.sub_self]; omega
    have h2 : sumNat m (fun k => f (m - k)) = sumNat m (fun k => f (k + 1)) := by
      have hcon : sumNat m (fun k => f (m - k)) = sumNat m (fun k => f ((m - 1 - k) + 1)) :=
        sumNat_congr m _ _ (fun k hk => by congr 1; omega)
      rw [hcon, ih (fun t => f (t + 1))]
    have e : m + 1 - 1 = m := by omega
    simp only [e]; rw [h1, h2, sumNat_shift_succ]

private theorem sumNat_zero (m : Nat) : sumNat m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ u ih => simp [sumNat, ih]

private theorem sumNat_pred_le (n : Nat) (f : Nat → Nat) : sumNat (n - 1) f ≤ sumNat n f := by
  cases n with
  | zero => simp [sumNat]
  | succ m => simp [sumNat]

private theorem sumNat_shift_le (n : Nat) (hn : 1 ≤ n) (f : Nat → Nat) :
    sumNat (n - 1) (fun t => f (t + 1)) ≤ sumNat n f := by
  cases n with
  | zero => omega
  | succ m =>
    have h := sumNat_shift_succ m f
    simp only [Nat.add_sub_cancel]; omega

/-- Number of distinct consecutive run sums of `g` at fixed length `ℓ` (`1 ≤ ℓ ≤ n`). -/
def fixedLenCount (n : Nat) (g : Nat → Nat) (ℓ : Nat) : Nat :=
  ((List.range (n + 1 - ℓ)).map (fun i => rangeSum g 0 (i + ℓ) - rangeSum g 0 i)).eraseDups.length

def sameLenEvenCount (n : Nat) (g : Nat → Nat) : Nat :=
  sumNat n (fun r => if (r + 1) % 2 = 0 then fixedLenCount n g (r + 1) else 0)

def sameLenOddCount (n : Nat) (g : Nat → Nat) : Nat :=
  sumNat n (fun r => if (r + 1) % 2 = 1 then fixedLenCount n g (r + 1) else 0)

/-- Exact identity: `sameLenEvenCount n g + sameLenOddCount n g = sameLenCount n g`. -/
theorem sameLenEven_add_odd_eq (n : Nat) (g : Nat → Nat) :
    sameLenEvenCount n g + sameLenOddCount n g = sameLenCount n g := by
  have hsum : sameLenEvenCount n g + sameLenOddCount n g = sumNat n (fun r => fixedLenCount n g (r + 1)) := by
    unfold sameLenEvenCount sameLenOddCount
    rw [← sumNat_add]
    apply sumNat_congr; intro r _
    have hpar : (r + 1) % 2 = 0 ∨ (r + 1) % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · simp only [h0, ↓reduceIte, Nat.zero_ne_one, Nat.add_zero]
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add]
  rw [hsum]
  let slice : Nat → List (Nat × Nat) := fun r =>
    (((List.range (n + 1 - (r + 1))).map (fun i => rangeSum g 0 (i + (r + 1)) - rangeSum g 0 i)).eraseDups).map
      (fun s => (r + 1, s))
  have hnd_flat : ((List.range n).flatMap slice).Nodup := by
    apply nodup_flatMap_gen slice (List.range n) List.nodup_range
    · intro r _
      exact nodup_map_on _ _ (nodup_eraseDups_nat _) (fun a _ b _ h => by injection h)
    · intro r1 _ r2 _ hne p hp1 hp2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
      have : r2 + 1 = r1 + 1 := congrArg Prod.fst heq
      omega
  have hlen_flat : ((List.range n).flatMap slice).length = sumNat n (fun r => fixedLenCount n g (r + 1)) := by
    have hgen : ∀ (m : Nat), ((List.range m).flatMap slice).length = sumNat m (fun r => (slice r).length) := by
      intro m; induction m with
      | zero => simp [sumNat]
      | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [sumNat]
    rw [hgen n]
    apply sumNat_congr; intro r _
    dsimp [slice, fixedLenCount]; simp only [List.length_map]
  have hiff : ∀ p, p ∈ (allLenSums n g).eraseDups ↔ p ∈ (List.range n).flatMap slice := by
    intro ⟨ℓ, s⟩
    rw [List.mem_eraseDups]
    simp only [allLenSums, slice, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_eraseDups]
    constructor
    · rintro ⟨u, hu, d, hd, hpair⟩
      have h1 : d + 1 = ℓ := by injection hpair
      have h2 : segSum g u (u + d) = s := by injection hpair
      subst h1; subst h2
      refine ⟨d, by omega, segSum g u (u + d), ⟨u, by omega, ?_⟩, rfl⟩
      have hseg := segSum_eq_prefix_diff g u (u + (d + 1)) (by omega)
      have e : u + (d + 1) - 1 = u + d := by omega
      rw [e] at hseg; exact hseg.symm
    · rintro ⟨r, hr, s', ⟨i, hi, rfl⟩, hpair⟩
      have h1 : r + 1 = ℓ := by injection hpair
      have h2 : rangeSum g 0 (i + (r + 1)) - rangeSum g 0 i = s := by injection hpair
      subst h1; subst h2
      refine ⟨i, by omega, r, by omega, ?_⟩
      simp only [Prod.mk.injEq, true_and]
      have hseg := segSum_eq_prefix_diff g i (i + (r + 1)) (by omega)
      have e : i + (r + 1) - 1 = i + r := by omega
      rw [e] at hseg; exact hseg
  have hle1 := nodup_length_le_of_subset _ _ (nodup_eraseDups_pair_nat _) (fun p hp => (hiff p).mp hp)
  have hle2 := nodup_length_le_of_subset _ _ hnd_flat (fun p hp => (hiff p).mpr hp)
  unfold sameLenCount
  omega

/-- Adjacent-length product bound: `n - ℓ ≤ fixedLenCount n g ℓ * fixedLenCount n g (ℓ + 1)`. -/
theorem adjacent_len_product_ge (n ℓ : Nat) (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) (g : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    n - ℓ ≤ fixedLenCount n g ℓ * fixedLenCount n g (ℓ + 1) := by
  let L1 := ((List.range (n + 1 - ℓ)).map (fun i => rangeSum g 0 (i + ℓ) - rangeSum g 0 i)).eraseDups
  let L2 := ((List.range (n + 1 - (ℓ + 1))).map (fun i => rangeSum g 0 (i + (ℓ + 1)) - rangeSum g 0 i)).eraseDups
  let φ : Nat → Nat × Nat := fun i =>
    (rangeSum g 0 (i + ℓ) - rangeSum g 0 i, rangeSum g 0 (i + (ℓ + 1)) - rangeSum g 0 i)
  have hφ_inj : ∀ i1 ∈ List.range (n - ℓ), ∀ i2 ∈ List.range (n - ℓ), φ i1 = φ i2 → i1 = i2 := by
    intro i1 hi1 i2 hi2 heq
    have h1lt := List.mem_range.mp hi1
    have h2lt := List.mem_range.mp hi2
    have ha : rangeSum g 0 (i1 + ℓ) - rangeSum g 0 i1 = rangeSum g 0 (i2 + ℓ) - rangeSum g 0 i2 := by
      injection heq
    have hb : rangeSum g 0 (i1 + (ℓ + 1)) - rangeSum g 0 i1 = rangeSum g 0 (i2 + (ℓ + 1)) - rangeSum g 0 i2 := by
      injection heq
    have hd1 := prefix_diff_succ g i1 (i1 + ℓ) (by omega)
    have hd2 := prefix_diff_succ g i2 (i2 + ℓ) (by omega)
    have e1 : i1 + (ℓ + 1) = (i1 + ℓ) + 1 := by omega
    have e2 : i2 + (ℓ + 1) = (i2 + ℓ) + 1 := by omega
    rw [e1] at hb; rw [e2] at hb
    have hgeq : g (i1 + ℓ) = g (i2 + ℓ) := by omega
    have := hinj (i1 + ℓ) (i2 + ℓ) (by omega) (by omega) hgeq
    omega
  let box := L1.flatMap (fun u => L2.map (fun v => (u, v)))
  have hbox_len : box.length = L1.length * L2.length := by
    dsimp [box]
    have hgen : ∀ (A B : List Nat), (A.flatMap (fun u => B.map (fun v => (u, v)))).length = A.length * B.length := by
      intro A B; induction A with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
    exact hgen L1 L2
  have hsub : ∀ q ∈ (List.range (n - ℓ)).map φ, q ∈ box := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hilt := List.mem_range.mp hi
    dsimp [box, φ]
    rw [List.mem_flatMap]
    refine ⟨rangeSum g 0 (i + ℓ) - rangeSum g 0 i, ?_, ?_⟩
    · dsimp [L1]; rw [List.mem_eraseDups, List.mem_map]
      exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
    · rw [List.mem_map]
      refine ⟨rangeSum g 0 (i + (ℓ + 1)) - rangeSum g 0 i, ?_, rfl⟩
      dsimp [L2]; rw [List.mem_eraseDups, List.mem_map]
      exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have hnd := nodup_map_on φ (List.range (n - ℓ)) List.nodup_range hφ_inj
  have hle := nodup_length_le_of_subset _ box hnd hsub
  simp only [List.length_map, List.length_range, hbox_len] at hle
  exact hle

/-- **Corollary 4 (`sameLen_parity_product_floor` & `sameLen_total_floor`):**
    For EVERY `n ≥ 2` and ANY injective `g` on `0 .. n-1`:
      `(sumSqrt (n - 1))² ≤ 4 · sameLenEvenCount n g · sameLenOddCount n g`,
    and hence `sumSqrt (n - 1) ≤ sameLenCount n g`. -/
theorem sameLen_parity_product_floor (n : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    sumSqrt (n - 1) * sumSqrt (n - 1) ≤ 4 * sameLenEvenCount n g * sameLenOddCount n g := by
  let a : Nat → Nat := fun k =>
    if (n - 1 - k) % 2 = 0 then fixedLenCount n g (n - 1 - k) else fixedLenCount n g (n - k)
  let c : Nat → Nat := fun k =>
    if (n - 1 - k) % 2 = 1 then fixedLenCount n g (n - 1 - k) else fixedLenCount n g (n - k)
  have hprod : ∀ k, k < n - 1 → Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≤ a k * c k := by
    intro k hk
    have hsq := Nat.sqrt_le (k + 1)
    have hadj := adjacent_len_product_ge n (n - 1 - k) (by omega) (by omega) g hinj
    have hsub : n - (n - 1 - k) = k + 1 := by omega
    have hsucc : n - 1 - k + 1 = n - k := by omega
    rw [hsub, hsucc] at hadj
    dsimp [a, c]
    have hpar : (n - 1 - k) % 2 = 0 ∨ (n - 1 - k) % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · simp only [h0, ↓reduceIte, Nat.zero_ne_one]; omega
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
      rw [Nat.mul_comm (fixedLenCount n g (n - k)) (fixedLenCount n g (n - 1 - k))]; omega
  have hcs := nat_sqrt_cauchy_schwarz (n - 1) a c (fun k => Nat.sqrt (k + 1)) hprod
  have ha_le : sumNat (n - 1) a ≤ 2 * sameLenEvenCount n g := by
    have hsplit : sumNat (n - 1) a ≤
        sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 0 then fixedLenCount n g (n - 1 - k) else 0) +
        sumNat (n - 1) (fun k => if (n - k) % 2 = 0 then fixedLenCount n g (n - k) else 0) := by
      rw [← sumNat_add]
      apply sumNat_le; intro k hk
      dsimp [a]
      have hpar : (n - 1 - k) % 2 = 0 ∨ (n - 1 - k) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hne : (n - k) % 2 ≠ 0 := by omega
        simp [h0, hne]
      · have hev : (n - k) % 2 = 0 := by omega
        simp [h1, hev]
    let evF : Nat → Nat := fun r => if (r + 1) % 2 = 0 then fixedLenCount n g (r + 1) else 0
    have h1_le : sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 0 then fixedLenCount n g (n - 1 - k) else 0) ≤
        sameLenEvenCount n g := by
      have hcon : sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 0 then fixedLenCount n g (n - 1 - k) else 0) =
          sumNat (n - 1) (fun k => evF (n - 1 - 1 - k)) :=
        sumNat_congr (n - 1) _ _ (fun k hk => by
          dsimp [evF]; have e : n - 1 - 1 - k + 1 = n - 1 - k := (by omega); rw [e])
      rw [hcon, sumNat_rev (n - 1) evF]
      exact sumNat_pred_le n evF
    have h2_le : sumNat (n - 1) (fun k => if (n - k) % 2 = 0 then fixedLenCount n g (n - k) else 0) ≤
        sameLenEvenCount n g := by
      have hcon : sumNat (n - 1) (fun k => if (n - k) % 2 = 0 then fixedLenCount n g (n - k) else 0) =
          sumNat (n - 1) (fun k => evF ((n - 1 - 1 - k) + 1)) :=
        sumNat_congr (n - 1) _ _ (fun k hk => by
          dsimp [evF]; have e : n - 1 - 1 - k + 1 + 1 = n - k := (by omega); rw [e])
      rw [hcon, sumNat_rev (n - 1) (fun t => evF (t + 1))]
      exact sumNat_shift_le n (by omega) evF
    omega
  have hc_le : sumNat (n - 1) c ≤ 2 * sameLenOddCount n g := by
    have hsplit : sumNat (n - 1) c ≤
        sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 1 then fixedLenCount n g (n - 1 - k) else 0) +
        sumNat (n - 1) (fun k => if (n - k) % 2 = 1 then fixedLenCount n g (n - k) else 0) := by
      rw [← sumNat_add]
      apply sumNat_le; intro k hk
      dsimp [c]
      have hpar : (n - 1 - k) % 2 = 0 ∨ (n - 1 - k) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hod : (n - k) % 2 = 1 := by omega
        simp [h0, hod]
      · have hne : (n - k) % 2 ≠ 1 := by omega
        simp [h1, hne]
    let odF : Nat → Nat := fun r => if (r + 1) % 2 = 1 then fixedLenCount n g (r + 1) else 0
    have h1_le : sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 1 then fixedLenCount n g (n - 1 - k) else 0) ≤
        sameLenOddCount n g := by
      have hcon : sumNat (n - 1) (fun k => if (n - 1 - k) % 2 = 1 then fixedLenCount n g (n - 1 - k) else 0) =
          sumNat (n - 1) (fun k => odF (n - 1 - 1 - k)) :=
        sumNat_congr (n - 1) _ _ (fun k hk => by
          dsimp [odF]; have e : n - 1 - 1 - k + 1 = n - 1 - k := (by omega); rw [e])
      rw [hcon, sumNat_rev (n - 1) odF]
      exact sumNat_pred_le n odF
    have h2_le : sumNat (n - 1) (fun k => if (n - k) % 2 = 1 then fixedLenCount n g (n - k) else 0) ≤
        sameLenOddCount n g := by
      have hcon : sumNat (n - 1) (fun k => if (n - k) % 2 = 1 then fixedLenCount n g (n - k) else 0) =
          sumNat (n - 1) (fun k => odF ((n - 1 - 1 - k) + 1)) :=
        sumNat_congr (n - 1) _ _ (fun k hk => by
          dsimp [odF]; have e : n - 1 - 1 - k + 1 + 1 = n - k := (by omega); rw [e])
      rw [hcon, sumNat_rev (n - 1) (fun t => odF (t + 1))]
      exact sumNat_shift_le n (by omega) odF
    omega
  have hprod_le := Nat.mul_le_mul ha_le hc_le
  have e4 : 2 * sameLenEvenCount n g * (2 * sameLenOddCount n g) =
      4 * sameLenEvenCount n g * sameLenOddCount n g := by grind
  exact Nat.le_trans hcs (e4 ▸ hprod_le)

theorem sameLen_total_floor (n : Nat) (hn : 2 ≤ n) (g : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j) :
    sumSqrt (n - 1) ≤ sameLenCount n g := by
  rw [← sameLenEven_add_odd_eq n g]
  have h1 := sameLen_parity_product_floor n hn g hinj
  have hamgm : 4 * sameLenEvenCount n g * sameLenOddCount n g ≤
      (sameLenEvenCount n g + sameLenOddCount n g) * (sameLenEvenCount n g + sameLenOddCount n g) := by
    rcases Nat.le_total (sameLenEvenCount n g) (sameLenOddCount n g) with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h; rw [ht]; grind
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h; rw [ht]; grind
  have hsq : sumSqrt (n - 1) * sumSqrt (n - 1) ≤
      (sameLenEvenCount n g + sameLenOddCount n g) * (sameLenEvenCount n g + sameLenOddCount n g) :=
    Nat.le_trans h1 hamgm
  apply Nat.le_of_not_lt; intro hlt
  have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega

/-! ## Section 6: Corollary 5 — Direct 5-Line Single-Level & Multi-Level Digit Floor
        (Strictly Strengthening `CNT-25 ✓` & `METH-110 (c)`) -/

private theorem sumNat_filter_shift_le (m : Nat) (c : Int) (P : List (Int × Int)) :
    sumNat m (fun u => (P.filter (fun p => decide (p.1 = (u : Int) - c))).length) ≤ P.length := by
  induction P with
  | nil => simp [sumNat_zero]
  | cons a as ih =>
    have hstep : sumNat m (fun u => ((a :: as).filter (fun p => decide (p.1 = (u : Int) - c))).length) =
        sumNat m (fun u => (as.filter (fun p => decide (p.1 = (u : Int) - c))).length) +
        sumNat m (fun u => if a.1 = (u : Int) - c then 1 else 0) := by
      rw [← sumNat_add]
      apply sumNat_congr; intro u _
      by_cases h : a.1 = (u : Int) - c <;> simp [h]
    have h1 : ∀ (k : Nat) (x : Int), sumNat k (fun u => if x = (u : Int) - c then 1 else 0) ≤ 1 := by
      intro k x
      induction k with
      | zero => simp [sumNat]
      | succ t iht =>
        simp only [sumNat]
        by_cases ht : x = (t : Int) - c
        · have hz : sumNat t (fun u => if x = (u : Int) - c then 1 else 0) = 0 := by
            have hcon : sumNat t (fun u => if x = (u : Int) - c then 1 else 0) = sumNat t (fun _ => 0) :=
              sumNat_congr t _ _ (fun u hu => by
                have hne : x ≠ (u : Int) - c := by omega
                simp [hne])
            rw [hcon, sumNat_zero]
          rw [hz]; simp [ht]
        · simp [ht, iht]
    have hle1 := h1 m a.1
    simp only [List.length_cons]; omega

/-- General planar injection floor:
    Given ANY two functions `F, G : Nat → Int` on `{0, …, M - 1}` (`M ≥ 1`) such that
    `j ↦ G j - F j` is **injective** on `{0, …, M - 1}`, and ANY lists `P_FF, P_GF : List (Int × Int)`
    covering `{(j1 - j0, F j1 - F j0)}` and `{(j1 - j0, G j1 - F j0)}` over `0 ≤ j0, j1 < M`:
    1. `triSqrt M * triSqrt M ≤ P_FF.length * P_GF.length` (giving asymptotic `(16/9) M³`!), AND
    2. `M * M * M ≤ P_FF.length * P_GF.length` for EVERY `M ≥ 1` (zero error term!). -/
theorem planar_bichromatic_triSqrt_floor (M : Nat) (hM : 1 ≤ M) (F G : Nat → Int)
    (hinj : ∀ j1 j2, j1 < M → j2 < M → G j1 - F j1 = G j2 - F j2 → j1 = j2)
    (P_FF P_GF : List (Int × Int))
    (hFF_cov : ∀ j0 j1, j0 < M → j1 < M → ((j1 : Int) - (j0 : Int), F j1 - F j0) ∈ P_FF)
    (hGF_cov : ∀ j0 j1, j0 < M → j1 < M → ((j1 : Int) - (j0 : Int), G j1 - F j0) ∈ P_GF) :
    triSqrt M * triSqrt M ≤ P_FF.length * P_GF.length := by
  let δOf : Nat → Int := fun u => (u : Int) - ((M - 1 : Nat) : Int)
  let sliceFF : Nat → List (Int × Int) := fun u => P_FF.filter (fun p => decide (p.1 = δOf u))
  let sliceGF : Nat → List (Int × Int) := fun u => P_GF.filter (fun p => decide (p.1 = δOf u))
  let cnt : Nat → Nat := fun u => M - (δOf u).natAbs
  have hSliceProd : ∀ u, u < 2 * M - 1 → cnt u ≤ (sliceFF u).length * (sliceGF u).length := by
    intro u hu
    let δ := δOf u
    let j1Of : Nat → Nat := fun t => if δ < 0 then t else t + δ.natAbs
    let j0Of : Nat → Nat := fun t => if δ < 0 then t + δ.natAbs else t
    let ψ : Nat → (Int × Int) × (Int × Int) := fun t =>
      ((δ, F (j1Of t) - F (j0Of t)), (δ, G (j1Of t) - F (j0Of t)))
    have hj_props : ∀ t, t < cnt u →
        j0Of t < M ∧ j1Of t < M ∧ (j1Of t : Int) - (j0Of t : Int) = δ := by
      intro t ht
      dsimp [j0Of, j1Of, cnt, δ, δOf] at ht ⊢
      split <;> omega
    have hψ_inj : ∀ t1 ∈ List.range (cnt u), ∀ t2 ∈ List.range (cnt u), ψ t1 = ψ t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      have hp1 := hj_props t1 (List.mem_range.mp ht1)
      have hp2 := hj_props t2 (List.mem_range.mp ht2)
      have hA : (δ, F (j1Of t1) - F (j0Of t1)) = (δ, F (j1Of t2) - F (j0Of t2)) := by injection heq
      have hB : (δ, G (j1Of t1) - F (j0Of t1)) = (δ, G (j1Of t2) - F (j0Of t2)) := by injection heq
      have hF : F (j1Of t1) - F (j0Of t1) = F (j1Of t2) - F (j0Of t2) := by injection hA
      have hG : G (j1Of t1) - F (j0Of t1) = G (j1Of t2) - F (j0Of t2) := by injection hB
      have hdiff : G (j1Of t1) - F (j1Of t1) = G (j1Of t2) - F (j1Of t2) := by omega
      have hj1_eq := hinj (j1Of t1) (j1Of t2) hp1.2.1 hp2.2.1 hdiff
      dsimp [j1Of] at hj1_eq
      split at hj1_eq <;> omega
    let box := (sliceFF u).flatMap (fun a => (sliceGF u).map (fun b => (a, b)))
    have hbox_len : box.length = (sliceFF u).length * (sliceGF u).length := by
      dsimp [box]
      have hgen : ∀ (A B : List (Int × Int)),
          (A.flatMap (fun a => B.map (fun b => (a, b)))).length = A.length * B.length := by
        intro A B; induction A with
        | nil => simp
        | cons _ _ ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
      exact hgen (sliceFF u) (sliceGF u)
    have hsub : ∀ q ∈ (List.range (cnt u)).map ψ, q ∈ box := by
      intro q hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      have hp := hj_props t (List.mem_range.mp ht)
      dsimp [box, ψ]
      rw [List.mem_flatMap]
      refine ⟨(δ, F (j1Of t) - F (j0Of t)), ?_, ?_⟩
      · dsimp [sliceFF]; rw [List.mem_filter]
        exact ⟨hp.2.2 ▸ hFF_cov (j0Of t) (j1Of t) hp.1 hp.2.1, decide_eq_true rfl⟩
      · rw [List.mem_map]
        refine ⟨(δ, G (j1Of t) - F (j0Of t)), ?_, rfl⟩
        dsimp [sliceGF]; rw [List.mem_filter]
        exact ⟨hp.2.2 ▸ hGF_cov (j0Of t) (j1Of t) hp.1 hp.2.1, decide_eq_true rfl⟩
    have hnd := nodup_map_on ψ (List.range (cnt u)) List.nodup_range hψ_inj
    have hle := nodup_length_le_of_subset _ box hnd hsub
    simp only [List.length_map, List.length_range, hbox_len] at hle
    exact hle
  have hcs := nat_sqrt_cauchy_schwarz (2 * M - 1)
    (fun u => (sliceFF u).length) (fun u => (sliceGF u).length) (fun u => Nat.sqrt (cnt u))
    (fun u hu => Nat.le_trans (Nat.sqrt_le (cnt u)) (hSliceProd u hu))
  have hTri : sumNat (2 * M - 1) (fun u => Nat.sqrt (cnt u)) = triSqrt M := by
    have hsplit_nat : ∀ a b (f : Nat → Nat), sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
      intro a b f
      induction b with
      | zero => simp [sumNat]
      | succ b ihb =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e, sumNat, sumNat, ihb]; omega
    have h1 : 2 * M - 1 = (M - 1) + (1 + (M - 1)) := by omega
    rw [h1, hsplit_nat, hsplit_nat]
    have hA : sumNat (M - 1) (fun u => Nat.sqrt (cnt u)) = sumSqrt (M - 1) := by
      unfold sumSqrt; apply sumNat_congr; intro u hu
      congr 1; dsimp [cnt, δOf]; omega
    have hMid : sumNat 1 (fun i => Nat.sqrt (cnt ((M - 1) + i))) = Nat.sqrt M := by
      simp only [sumNat, Nat.zero_add, Nat.add_zero]
      congr 1; dsimp [cnt, δOf]
      have h0 : ((M - 1 : Nat) : Int) - ((M - 1 : Nat) : Int) = 0 := by omega
      rw [h0]; simp
    have hB : sumNat (M - 1) (fun i => Nat.sqrt (cnt ((M - 1) + (1 + i)))) = sumSqrt (M - 1) := by
      have hcon : sumNat (M - 1) (fun i => Nat.sqrt (cnt ((M - 1) + (1 + i)))) =
          sumNat (M - 1) (fun i => Nat.sqrt ((M - 1 - 1 - i) + 1)) :=
        sumNat_congr (M - 1) _ _ (fun i hi => by congr 1; dsimp [cnt, δOf]; omega)
      rw [hcon, sumNat_rev (M - 1) (fun t => Nat.sqrt (t + 1))]; rfl
    rw [hA, hMid, hB]; unfold triSqrt; omega
  rw [hTri] at hcs
  have hprod_le := Nat.mul_le_mul
    (sumNat_filter_shift_le (2 * M - 1) ((M - 1 : Nat) : Int) P_FF)
    (sumNat_filter_shift_le (2 * M - 1) ((M - 1 : Nat) : Int) P_GF)
  exact Nat.le_trans hcs hprod_le

/-- Zero-error cube bound for ALL `M ≥ 1` (including `M = 1, 2, 3`):
    `M³ ≤ |P_FF| · |P_GF|`. -/
theorem planar_bichromatic_cube_floor (M : Nat) (hM : 1 ≤ M) (F G : Nat → Int)
    (hinj : ∀ j1 j2, j1 < M → j2 < M → G j1 - F j1 = G j2 - F j2 → j1 = j2)
    (P_FF P_GF : List (Int × Int))
    (hFF_cov : ∀ j0 j1, j0 < M → j1 < M → ((j1 : Int) - (j0 : Int), F j1 - F j0) ∈ P_FF)
    (hGF_cov : ∀ j0 j1, j0 < M → j1 < M → ((j1 : Int) - (j0 : Int), G j1 - F j0) ∈ P_GF) :
    M * M * M ≤ P_FF.length * P_GF.length := by
  by_cases h4 : 4 ≤ M
  · exact Nat.le_trans (triSqrt_sq_ge_cube M h4)
      (planar_bichromatic_triSqrt_floor M hM F G hinj P_FF P_GF hFF_cov hGF_cov)
  · have htri := planar_bichromatic_triSqrt_floor M hM F G hinj P_FF P_GF hFF_cov hGF_cov
    have hsq1 : Nat.sqrt 1 = 1 := nat_sqrt_sq_eq 1
    have hsq2 : Nat.sqrt 2 = 1 := by
      have h1 := nat_le_sqrt_of_sq_le (s := 1) (n := 2) (by decide)
      have h2 := nat_sqrt_lt_of_lt_sq (s := 2) (n := 2) (by decide)
      omega
    have hM123 : M = 1 ∨ M = 2 ∨ M = 3 := by omega
    rcases hM123 with rfl | rfl | rfl
    · have : triSqrt 1 = 1 := by simp [triSqrt, sumSqrt, sumNat, hsq1]
      rw [this] at htri; omega
    · have : triSqrt 2 = 3 := by simp [triSqrt, sumSqrt, sumNat, hsq1, hsq2]
      rw [this] at htri; omega
    · -- M = 3: slice products give a_0 c_0 ≥ 1, a_1 c_1 ≥ 2, a_2 c_2 ≥ 3, a_3 c_3 ≥ 2, a_4 c_4 ≥ 1;
      -- multiply by 4: 4 a_i c_i ≥ 4 m_i ≥ r_i² with r = (2, 2, 3, 2, 2), sum = 11, 11² = 121 ≥ 4·27 = 108!
      let δOf : Nat → Int := fun u => (u : Int) - 2
      let a : Nat → Nat := fun u => (P_FF.filter (fun p => decide (p.1 = δOf u))).length
      let c : Nat → Nat := fun u => (P_GF.filter (fun p => decide (p.1 = δOf u))).length
      let r : Nat → Nat := fun u => if u = 2 then 3 else 2
      have hsc : ∀ u, u < 5 → r u * r u ≤ (2 * a u) * (2 * c u) := by
        intro u hu
        have hcnt : 3 - (δOf u).natAbs ≤ a u * c u := by
          let δ := δOf u
          let j1Of : Nat → Nat := fun t => if δ < 0 then t else t + δ.natAbs
          let j0Of : Nat → Nat := fun t => if δ < 0 then t + δ.natAbs else t
          let ψ : Nat → (Int × Int) × (Int × Int) := fun t =>
            ((δ, F (j1Of t) - F (j0Of t)), (δ, G (j1Of t) - F (j0Of t)))
          have hjp : ∀ t, t < 3 - δ.natAbs → j0Of t < 3 ∧ j1Of t < 3 ∧ (j1Of t : Int) - (j0Of t : Int) = δ := by
            intro t ht; dsimp [j0Of, j1Of, δ, δOf] at ht ⊢; split <;> omega
          have hψ_inj : ∀ t1 ∈ List.range (3 - δ.natAbs), ∀ t2 ∈ List.range (3 - δ.natAbs),
              ψ t1 = ψ t2 → t1 = t2 := by
            intro t1 ht1 t2 ht2 heq
            have hp1 := hjp t1 (List.mem_range.mp ht1)
            have hp2 := hjp t2 (List.mem_range.mp ht2)
            have hA : (δ, F (j1Of t1) - F (j0Of t1)) = (δ, F (j1Of t2) - F (j0Of t2)) := by injection heq
            have hB : (δ, G (j1Of t1) - F (j0Of t1)) = (δ, G (j1Of t2) - F (j0Of t2)) := by injection heq
            have hF : F (j1Of t1) - F (j0Of t1) = F (j1Of t2) - F (j0Of t2) := by injection hA
            have hG : G (j1Of t1) - F (j0Of t1) = G (j1Of t2) - F (j0Of t2) := by injection hB
            have hj1 := hinj (j1Of t1) (j1Of t2) hp1.2.1 hp2.2.1 (by omega)
            dsimp [j1Of] at hj1; split at hj1 <;> omega
          let sF := P_FF.filter (fun p => decide (p.1 = δ))
          let sG := P_GF.filter (fun p => decide (p.1 = δ))
          let box := sF.flatMap (fun p1 => sG.map (fun p2 => (p1, p2)))
          have hbl : box.length = sF.length * sG.length := by
            dsimp [box]
            have hgen : ∀ (A B : List (Int × Int)),
                (A.flatMap (fun p1 => B.map (fun p2 => (p1, p2)))).length = A.length * B.length := by
              intro A B; induction A with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
            exact hgen sF sG
          have hsub : ∀ q ∈ (List.range (3 - δ.natAbs)).map ψ, q ∈ box := by
            intro q hq; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
            have hp := hjp t (List.mem_range.mp ht)
            dsimp [box, ψ]; rw [List.mem_flatMap]
            refine ⟨(δ, F (j1Of t) - F (j0Of t)), ?_, ?_⟩
            · dsimp [sF]; rw [List.mem_filter]; exact ⟨hp.2.2 ▸ hFF_cov _ _ hp.1 hp.2.1, decide_eq_true rfl⟩
            · rw [List.mem_map]; refine ⟨(δ, G (j1Of t) - F (j0Of t)), ?_, rfl⟩
              dsimp [sG]; rw [List.mem_filter]; exact ⟨hp.2.2 ▸ hGF_cov _ _ hp.1 hp.2.1, decide_eq_true rfl⟩
          have hle := nodup_length_le_of_subset _ box (nodup_map_on ψ _ List.nodup_range hψ_inj) hsub
          simp only [List.length_map, List.length_range, hbl] at hle; exact hle
        have h4m : r u * r u ≤ 4 * (3 - (δOf u).natAbs) := by
          dsimp [r, δOf]
          have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        have e4 : (2 * a u) * (2 * c u) = 4 * (a u * c u) := by grind
        omega
      have hcs := nat_sqrt_cauchy_schwarz 5 (fun u => 2 * a u) (fun u => 2 * c u) r hsc
      have hr5 : sumNat 5 r = 11 := by decide
      have ha_sum : sumNat 5 (fun u => 2 * a u) ≤ 2 * P_FF.length := by
        have h2 : sumNat 5 (fun u => 2 * a u) = 2 * sumNat 5 a := by simp only [sumNat]; omega
        have hle := sumNat_filter_shift_le 5 2 P_FF
        change sumNat 5 a ≤ P_FF.length at hle
        omega
      have hc_sum : sumNat 5 (fun u => 2 * c u) ≤ 2 * P_GF.length := by
        have h2 : sumNat 5 (fun u => 2 * c u) = 2 * sumNat 5 c := by simp only [sumNat]; omega
        have hle := sumNat_filter_shift_le 5 2 P_GF
        change sumNat 5 c ≤ P_GF.length at hle
        omega
      have hle := Nat.le_trans hcs (Nat.mul_le_mul ha_sum hc_sum)
      rw [hr5] at hle
      have e4 : 2 * P_FF.length * (2 * P_GF.length) = 4 * (P_FF.length * P_GF.length) := by grind
      omega

/-- **Corollary 5a (`digit_single_level_product_floor` — Direct 5-Line Single-Level Strengthening of `CNT-25 ✓`):**
    For EVERY `b ≥ 2` and EVERY `ValidPattern b pi e` (ZERO `k`-level blow-up, ZERO Bernoulli!):
      `b³ ≤ |tablePairs b (ffPair pi e)| · |tablePairs b (gfPair pi e)|`,
      `b³ ≤ |tablePairs b (ggPair pi e)| · |tablePairs b (gfPair pi e)|`,
    and hence `b³ ≤ (max FF (max GG GF))²` (`CNT-25 ✓`). -/
theorem digit_single_level_FF_GF_floor (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    b * b * b ≤ (tablePairs b (ffPair pi e)).length * (tablePairs b (gfPair pi e)).length := by
  have hb : 2 ≤ b := hpat.1
  let F : Nat → Int := fun d => (prefPE pi e d : Int)
  let G : Nat → Int := fun d => ((prefPE pi e d + pi d : Nat) : Int)
  have hinj : ∀ j1 j2, j1 < b → j2 < b → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    dsimp [F, G] at heq
    exact hpat.2.2.1 j1 j2 h1 h2 (by omega)
  exact planar_bichromatic_cube_floor b (by omega) F G hinj
    (tablePairs b (ffPair pi e)) (tablePairs b (gfPair pi e))
    (fun j0 j1 h0 h1 => mem_tablePairs b (ffPair pi e) j0 j1 h0 h1)
    (fun j0 j1 h0 h1 => mem_tablePairs b (gfPair pi e) j0 j1 h0 h1)

theorem digit_single_level_GG_GF_floor (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    b * b * b ≤ (tablePairs b (ggPair pi e)).length * (tablePairs b (gfPair pi e)).length := by
  have hb : 2 ≤ b := hpat.1
  let F : Nat → Int := fun d => -((prefPE pi e d + pi d : Nat) : Int)
  let G : Nat → Int := fun d => -(prefPE pi e d : Int)
  have hinj : ∀ j1 j2, j1 < b → j2 < b → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    dsimp [F, G] at heq
    exact hpat.2.2.1 j1 j2 h1 h2 (by omega)
  let P_GG_neg := (tablePairs b (ggPair pi e)).map (fun p => (p.1, -p.2))
  let P_GF_swap := (tablePairs b (gfPair pi e)).map (fun p => (-p.1, p.2))
  have h1 := planar_bichromatic_cube_floor b (by omega) F G hinj P_GG_neg P_GF_swap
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

theorem digit_single_level_max_floor (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    let m := max (tablePairs b (ffPair pi e)).length
      (max (tablePairs b (ggPair pi e)).length (tablePairs b (gfPair pi e)).length)
    b * b * b ≤ m * m := by
  intro m
  have h1 := digit_single_level_FF_GF_floor b pi e hpat
  have hle1 : (tablePairs b (ffPair pi e)).length ≤ m := Nat.le_max_left _ _
  have hle2 : (tablePairs b (gfPair pi e)).length ≤ m :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact Nat.le_trans h1 (Nat.mul_le_mul hle1 hle2)

/-- **Corollary 5b (`digit_multilevel_FF_GF_floor` & `digit_multilevel_GG_GF_floor` — Sharp Fractal-Dimension Law `θ_FF + θ_GF ≥ 3`, `θ_GG + θ_GF ≥ 3`, Strictly Strengthening `METH-110 (c)`):**
    For EVERY `b ≥ 2`, EVERY level `k ≥ 1`, EVERY `ValidPattern b pi e`, and ANY planar difference
    lists `P_FF, P_GG, P_GF` covering the `k`-level `(Δidx, Δval)` pairs of `minDigitSeq b k pi e`
    (`F_k(j) = rangeSum seq 0 (2*j)`, `G_k(j) = rangeSum seq 0 (2*j + 1)`):
      - `b^(3k) ≤ |P_FF| · |P_GF|` AND `b^(3k) ≤ |P_GG| · |P_GF|`, AND
      - `triSqrt (b^k)² ≤ |P_FF| · |P_GF|` (asymptotically `(16/9) · b^(3k)`!). -/
theorem digit_multilevel_FF_GF_triSqrt (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (P_FF P_GF : List (Int × Int))
    (hFF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_FF)
    (hGF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_GF) :
    triSqrt (b ^ k) * triSqrt (b ^ k) ≤ P_FF.length * P_GF.length := by
  have hb : 2 ≤ b := hpat.1
  have hM : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  let seq := minDigitSeq b k pi e
  let F : Nat → Int := fun j => (rangeSum seq 0 (2 * j) : Int)
  let G : Nat → Int := fun j => (rangeSum seq 0 (2 * j + 1) : Int)
  have hinj : ∀ j1 j2, j1 < b ^ k → j2 < b ^ k → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have hg1 : rangeSum seq 0 (2 * j1 + 1) = rangeSum seq 0 (2 * j1) + seq (2 * j1) := by simp [rangeSum]
    have hg2 : rangeSum seq 0 (2 * j2 + 1) = rangeSum seq 0 (2 * j2) + seq (2 * j2) := by simp [rangeSum]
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
  exact planar_bichromatic_triSqrt_floor (b ^ k) hM F G hinj P_FF P_GF hFF_cov hGF_cov

theorem digit_multilevel_FF_GF_floor (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (P_FF P_GF : List (Int × Int))
    (hFF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_FF)
    (hGF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_GF) :
    b ^ (3 * k) ≤ P_FF.length * P_GF.length := by
  have hb : 2 ≤ b := hpat.1
  have hM : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  let seq := minDigitSeq b k pi e
  let F : Nat → Int := fun j => (rangeSum seq 0 (2 * j) : Int)
  let G : Nat → Int := fun j => (rangeSum seq 0 (2 * j + 1) : Int)
  have hinj : ∀ j1 j2, j1 < b ^ k → j2 < b ^ k → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have hg1 : rangeSum seq 0 (2 * j1 + 1) = rangeSum seq 0 (2 * j1) + seq (2 * j1) := by simp [rangeSum]
    have hg2 : rangeSum seq 0 (2 * j2 + 1) = rangeSum seq 0 (2 * j2) + seq (2 * j2) := by simp [rangeSum]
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
  have hcube := planar_bichromatic_cube_floor (b ^ k) hM F G hinj P_FF P_GF hFF_cov hGF_cov
  have he : b ^ (3 * k) = b ^ k * b ^ k * b ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [he]; exact hcube

theorem digit_multilevel_GG_GF_floor (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (P_GG P_GF : List (Int × Int))
    (hGG_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0 + 1) : Int)) ∈ P_GG)
    (hGF_cov : ∀ j0 j1, j0 < b ^ k → j1 < b ^ k →
      ((j1 : Int) - (j0 : Int),
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j1 + 1) : Int) -
       (rangeSum (minDigitSeq b k pi e) 0 (2 * j0) : Int)) ∈ P_GF) :
    b ^ (3 * k) ≤ P_GG.length * P_GF.length := by
  have hb : 2 ≤ b := hpat.1
  have hM : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  let seq := minDigitSeq b k pi e
  let F : Nat → Int := fun j => -(rangeSum seq 0 (2 * j + 1) : Int)
  let G : Nat → Int := fun j => -(rangeSum seq 0 (2 * j) : Int)
  have hinj : ∀ j1 j2, j1 < b ^ k → j2 < b ^ k → G j1 - F j1 = G j2 - F j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    have hg1 : rangeSum seq 0 (2 * j1 + 1) = rangeSum seq 0 (2 * j1) + seq (2 * j1) := by simp [rangeSum]
    have hg2 : rangeSum seq 0 (2 * j2 + 1) = rangeSum seq 0 (2 * j2) + seq (2 * j2) := by simp [rangeSum]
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
  have hcube := planar_bichromatic_cube_floor (b ^ k) hM F G hinj P_GG_neg P_GF_swap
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
  simp only [P_GG_neg, P_GF_swap, List.length_map] at hcube
  have he : b ^ (3 * k) = b ^ k * b ^ k * b ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [he]; exact hcube

/-! ## Axiom Verification -/
#print axioms bichromatic_subset_transition_threshold
#print axioms bichromatic_subset_transition_sq
#print axioms length_parity_product_floor
#print axioms odd_problem_parity_product_floor
#print axioms perm_sum_parity_product_floor
#print axioms mod_zero_class_floor
#print axioms sameLen_parity_product_floor
#print axioms sameLen_total_floor
#print axioms digit_single_level_FF_GF_floor
#print axioms digit_single_level_GG_GF_floor
#print axioms digit_single_level_max_floor
#print axioms digit_multilevel_FF_GF_triSqrt
#print axioms digit_multilevel_FF_GF_floor
#print axioms digit_multilevel_GG_GF_floor

end E34BichromaticMinFloor

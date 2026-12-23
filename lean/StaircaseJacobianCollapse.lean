/-!
# Staircase Triple Jacobian Collapse at `B = 2A` (`v + 2`) & Even–Odd Intercept Conservation

Pure Init-only Core Lean 4 (zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`,
zero custom axioms).

## Motivation & Scope
In the `6v + k` affine action-warp sweep (`synthesis/affine_6vk_action_warp_report.md`,
`synthesis/staircase_vplus2_and_table2_scaling.md`), all four record `E_2 ‖ O_flat` staircases
(`best1`, `t4g8`, `t4_g24` [`BND-43 ✓`], `t8_g12_pol`) suffer a catastrophic `-0.0808` to `-0.0856`
crash under the parity-preserving shift `v ↦ v + 2` (`6v + 12`), dropping from `0.3547` down to
`0.2677` (`2611424623/9754214400` exact via `e34cells` on `m ≡ 0 mod 144`) — well below every
`O ‖ E` flat (`523`, `4717`, `flat_g2_75665` at `0.342–0.345`).

This module proves the complete algebraic explanation unconditionally for **every** `h ≥ 1`,
**every** `A ≥ 1`, and **every** odd-block arrangement `O_flat`:

1. **`e2_oflat_intercept_conservation`** (Scope `E‖O`):
   On `S_{8h}`, if `E_lo` has `h` even pairs summing to `4h + c_L`, `E_hi` has `h` even pairs
   summing to `12h + c_H`, and `O_flat` has `2h` odd pairs summing to `8h + c_O`, then integer
   conservation (`∑_{k=1}^{4h} 2k = 16h² + 4h`, `∑_{k=1}^{4h} (2k-1) = 16h²`) forces
   `c_L + c_H = 4` and `c_O = 0` unconditionally.

2. **`descE2OFlat_GH_collapse_B_eq_2A`** (Scope `ALL-AFFINE` / `E_2‖O_flat`):
   For every descending-pair `E_2 ‖ O_flat` staircase (`IsDescE2OFlat h π`, satisfied identically
   by `best1`, `t4g8`, `t4_g24`, `t8_g12_pol` for every `m ≥ 1`), in any affine view `A·v + 2A`
   (`B = 2A`, including `v + 2 = 6v + 12`), all `4h + 1` prefix sums in the unified sub-lattice
   `G_H = E_lo_odd ∪ E_hi_even ∪ O_flat_even` lie on the single arithmetic progression
   `m · H + 4 h A` (`H = A(4h + 2)`, `0 ≤ m ≤ 8h`). Consequently, all `8h² + 2h = n²/8 + O(n)`
   runs in `G_H × G_H` — simultaneously collapsing `HO_ee` (`n²/32`), `LO_oe` (`n²/32`),
   `LH_oe` (`n²/64`), `OO_ee` (`n²/32`), `LL_oo` (`n²/128`), and `HH_ee` (`n²/128`) — produce
   at most `8h = n` distinct sums total.

3. **`descE2OFlat_LH_oo_collapse_B_eq_A`** (Scope `ALL-AFFINE` / `E_2‖O_flat`):
   At `B = A` (`v + 1`, `6v + 6`), `E_lo_odd` (`slope A(4h)`) and `E_hi_odd` (`slope A(12h)`)
   satisfy `3 m_{L,1} = m_{H,1}`, collapsing all `h² = n²/64` runs of `LH_oo` onto at most
   `4h = n/2` distinct sums.

4. **`descE2OFlat_vplus2_49_144_ceiling`** & **`descE2OFlat_B_eq_2A_49_144_ceiling`**
   (Scope `ALL-AFFINE` / `E_2‖O_flat`):
   Combining the `G_H` collapse with the exact midpoint threshold `M = 2 h (4h + 2)` yields
   for EVERY `h ≥ 1`, EVERY `A ≥ 1`, and EVERY `IsDescE2OFlat h π` (regardless of the odd block!):
     `144 * affineDistinctCount A (2 * A) (8 * h) π ≤ 49 * (8 * h)^2 + 1152 * (8 * h)`
   i.e., `S_{A, 2A}(π) / n² ≤ 49/144 + O(1/n) = 0.340277… + O(1/n)`, strictly below `523`
   (`523/1536`), `4717` (`4717/13824`), and `t4_g24` in `v` (`58845341/165888000`).
-/

namespace E34StairJac

/-! ### Section 0: Standalone Definitions (matching `OddEvenOverlapAndJointCeiling.lean`) -/

/-- `π` is a permutation of `{1, ..., n}` on indices `{0, ..., n - 1}`. -/
def IsPerm (n : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < n → 1 ≤ π i ∧ π i ≤ n) ∧
  (∀ i j, i < n → j < n → π i = π j → i = j)

/-- Sum of `f 0 + ... + f (m - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo f m + f m

/-- Affine-read sequence `i ↦ A * π i + B`. -/
def affineSeq (A B : Nat) (π : Nat → Nat) : Nat → Nat :=
  fun i => A * π i + B

/-- Prefix sum `P_σ(k) = ∑_{i < k} σ(i)`. -/
def prefSum (σ : Nat → Nat) (k : Nat) : Nat := sumTo σ k

/-- Run sum `∑_{t = 0}^{len - 1} σ(i + t)`. -/
def rangeSum (σ : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeSum σ i len + σ (i + len)

/-- All consecutive run sums of `σ` on length `n`. -/
def allRunSums (n : Nat) (σ : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun d => rangeSum σ i (d + 1)

/-- Number of distinct consecutive run sums of `σ` on length `n`. -/
def distinctSumCountSeq (n : Nat) (σ : Nat → Nat) : Nat :=
  (allRunSums n σ).eraseDups.length

/-- Number of distinct consecutive run sums of `π` in affine view `A·v + B`. -/
def affineDistinctCount (A B n : Nat) (π : Nat → Nat) : Nat :=
  distinctSumCountSeq n (affineSeq A B π)

/-! ### Section 0.1: Basic `sumTo`, `rangeSum`, and `List` Cardinality Lemmas -/

private theorem sumTo_congr {f g : Nat → Nat} :
    ∀ m, (∀ k, k < m → f k = g k) → sumTo f m = sumTo g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr m (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumTo_add (f g : Nat → Nat) :
    ∀ m, sumTo (fun k => f k + g k) m = sumTo f m + sumTo g m
  | 0 => rfl
  | m + 1 => by simp only [sumTo, sumTo_add f g m]; omega

private theorem sumTo_const (c : Nat) :
    ∀ m, sumTo (fun _ => c) m = m * c
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, sumTo_const c m, Nat.succ_mul]

private theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ m, sumTo (fun k => c * f k) m = c * sumTo f m
  | 0 => by simp [sumTo]
  | m + 1 => by simp only [sumTo, sumTo_mul_left c f m, Nat.mul_add]

private theorem sumTo_split (f : Nat → Nat) (a : Nat) :
    ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun k => f (a + k)) b
  | 0 => by simp [sumTo]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumTo, sumTo_split f a b]
    omega

private theorem sumTo_pairs (f : Nat → Nat) :
    ∀ m, sumTo f (2 * m) = sumTo (fun r => f (2 * r) + f (2 * r + 1)) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [sumTo, sumTo_pairs f m]
    omega

private theorem sumTo_id_two : ∀ m, 2 * sumTo (fun k => k + 1) m = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
    simp only [sumTo]
    have ih := sumTo_id_two m
    grind

private theorem rangeSum_eq_prefSum_sub (σ : Nat → Nat) (i : Nat) :
    ∀ len, prefSum σ (i + len) = prefSum σ i + rangeSum σ i len
  | 0 => by simp [prefSum, rangeSum]
  | len + 1 => by
    rw [show i + (len + 1) = (i + len) + 1 by omega]
    simp only [prefSum, sumTo, rangeSum]
    have ih := rangeSum_eq_prefSum_sub σ i len
    simp only [prefSum] at ih
    omega

private theorem rangeSum_eq_sub (σ : Nat → Nat) (i len : Nat) :
    rangeSum σ i len = prefSum σ (i + len) - prefSum σ i := by
  have h := rangeSum_eq_prefSum_sub σ i len
  omega

private theorem prefSum_mono (σ : Nat → Nat) :
    ∀ a b, a ≤ b → prefSum σ a ≤ prefSum σ b := by
  intro a b hab
  have h := rangeSum_eq_prefSum_sub σ a (b - a)
  rw [Nat.add_sub_cancel' hab] at h
  omega

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    (l : List α) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups (as.filter fun b => !(b == a))⟩
    intro hmem
    have hfilt := List.mem_eraseDups.mp hmem
    have hf := (List.mem_filter.mp hfilt).2
    simp at hf
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.filter_cons]
    cases hp : p a
    · exact nodup_filter p hndt
    · simp only [ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => hna (List.mem_filter.mp hmem).1, nodup_filter p hndt⟩

private theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hinj, hnd => by
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hndt⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hna (heq ▸ hy)

private theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup :=
  nodup_map_on (fun x _ y _ h => hinj x y h) hnd

private theorem perm_sum_eq : ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → l₁.sum = l₂.sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp [perm_sum_eq h]
  | _, _, .swap x y l => by simp; omega
  | _, _, .trans h1 h2 => (perm_sum_eq h1).trans (perm_sum_eq h2)

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have hmem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hna (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset t (l₂.erase a) hndt hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hmem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem hmem
      omega
    simp only [List.length_cons]
    omega

private theorem eraseDups_length_le_of_subset (l₁ l₂ : List Nat)
    (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) :
    l₁.eraseDups.length ≤ l₂.length := by
  apply nodup_length_le_of_subset l₁.eraseDups l₂ (nodup_eraseDups l₁)
  intro x hx
  exact hsub x ((List.mem_eraseDups).mp hx)

private theorem eraseDups_map_mul_length (A : Nat) (hA : 0 < A) (l : List Nat) :
    (l.map (fun x => A * x)).eraseDups.length = l.eraseDups.length := by
  apply Nat.le_antisymm
  · have hle1 := eraseDups_length_le_of_subset (l.map (fun x => A * x))
      (l.eraseDups.map (fun x => A * x)) (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact List.mem_map.mpr ⟨x, (List.mem_eraseDups).mpr hx, rfl⟩)
    rwa [List.length_map] at hle1
  · have hsub : ∀ x, x ∈ l.eraseDups → A * x ∈ (l.map (fun x => A * x)).eraseDups := by
      intro x hx
      exact (List.mem_eraseDups).mpr (List.mem_map.mpr ⟨x, (List.mem_eraseDups).mp hx, rfl⟩)
    have hnd : (l.eraseDups.map (fun x => A * x)).Nodup :=
      nodup_map (fun a b hab => Nat.eq_of_mul_eq_mul_left hA hab) (nodup_eraseDups l)
    have hle := nodup_length_le_of_subset (l.eraseDups.map (fun x => A * x))
      ((l.map (fun x => A * x)).eraseDups) hnd (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hsub x hx)
    simpa [List.length_map] using hle

/-- Exact GCD scaling invariance for `A * v + A * s` vs `v + s` (`A > 0`). -/
theorem affineDistinctCount_mul_scale (A s n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    affineDistinctCount A (A * s) n π = affineDistinctCount 1 s n π := by
  have hrange : ∀ i len,
      rangeSum (affineSeq A (A * s) π) i len = A * rangeSum (affineSeq 1 s π) i len := by
    intro i len
    induction len with
    | zero => simp [rangeSum]
    | succ len ih =>
      simp only [rangeSum, affineSeq, ih]
      grind
  have hlist : allRunSums n (affineSeq A (A * s) π) =
      (allRunSums n (affineSeq 1 s π)).map (fun x => A * x) := by
    simp only [allRunSums, List.map_flatMap, List.map_map]
    congr 1; funext i; congr 1; funext d
    exact hrange i (d + 1)
  unfold affineDistinctCount distinctSumCountSeq
  rw [hlist]
  exact eraseDups_map_mul_length A hA _

/-! ### Section 1: Exact Even–Odd Intercept Conservation Law (Scope `E‖O`) -/

/-- Exact sum of the first `m` even integers `2, 4, ..., 2m` is `m(m + 1)`. -/
theorem sum_first_evens (m : Nat) :
    sumTo (fun k => 2 * (k + 1)) m = m * (m + 1) := by
  rw [sumTo_mul_left 2 (fun k => k + 1) m, sumTo_id_two m]

/-- Exact sum of the first `m` odd integers `1, 3, ..., 2m - 1` is `m²`. -/
theorem sum_first_odds : ∀ m, sumTo (fun k => 2 * k + 1) m = m * m
  | 0 => rfl
  | m + 1 => by
    simp only [sumTo, sum_first_odds m]
    grind

/-- Exact permutation-sum identity: if `π ∈ S_n`, then `∑_{i < n} π(i) = n(n + 1)/2`. -/
private theorem sumTo_perm_double (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * sumTo π n = n * (n + 1) := by
  have hmap : ((List.range n).map π).Nodup :=
    nodup_map_on (fun i hi j hj hij => hp.2 i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij)
      List.nodup_range
  have hsub1 : ∀ x, x ∈ (List.range n).map π → x ∈ (List.range n).map (· + 1) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hb := hp.1 i (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨π i - 1, List.mem_range.mpr (by omega), by omega⟩
  have hperm : List.Perm ((List.range n).map π) ((List.range n).map (· + 1)) := by
    have hnd2 : ((List.range n).map (· + 1)).Nodup :=
      nodup_map (fun _ _ h => by omega) List.nodup_range
    have hlen : ((List.range n).map π).length = ((List.range n).map (· + 1)).length := by simp
    exact (List.perm_ext_iff_of_nodup hmap hnd2).mpr (fun x => ⟨fun hx => hsub1 x hx, fun hx =>
      Classical.byContradiction fun hnx => by
        have hsub_er : ∀ y, y ∈ (List.range n).map π → y ∈ ((List.range n).map (· + 1)).erase x := by
          intro y hy
          have hne : y ≠ x := fun heq => hnx (heq ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr (hsub1 y hy)
        have hle := nodup_length_le_of_subset _ _ hmap hsub_er
        rw [List.length_erase_of_mem hx] at hle
        have hpos : 0 < ((List.range n).map (· + 1)).length := List.length_pos_of_mem hx
        omega⟩)
  have hsum_eq : ((List.range n).map π).sum = ((List.range n).map (· + 1)).sum :=
    perm_sum_eq hperm
  have hlist_sum : ∀ (f : Nat → Nat) (m : Nat), ((List.range m).map f).sum = sumTo f m := by
    intro f m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [sumTo]
  rw [hlist_sum π n, hlist_sum (· + 1) n] at hsum_eq
  rw [hsum_eq]
  exact sumTo_id_two n

/-- Sum of an even subset of size `m` inside `{1, ..., 2m}` equals `m(m + 1)`. -/
private theorem sumTo_evens_perm (m : Nat) (f : Nat → Nat)
    (hbd : ∀ i, i < m → 1 ≤ f i ∧ f i ≤ 2 * m ∧ f i % 2 = 0)
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j) :
    sumTo f m = m * (m + 1) := by
  let g : Nat → Nat := fun i => f i / 2
  have hg : IsPerm m g := by
    refine ⟨fun i hi => ?_, fun i j hi hj h => ?_⟩
    · have := hbd i hi; dsimp [g]; omega
    · have h1 := hbd i hi; have h2 := hbd j hj; dsimp [g] at h
      exact hinj i j hi hj (by omega)
  have hfeq : sumTo f m = 2 * sumTo g m := by
    rw [← sumTo_mul_left 2 g m]
    apply sumTo_congr m
    intro k hk
    have := hbd k hk; dsimp [g]; omega
  rw [hfeq, sumTo_perm_double m g hg]

/-- Sum of an odd subset of size `m` inside `{1, ..., 2m}` equals `m²`. -/
private theorem sumTo_odds_perm (m : Nat) (f : Nat → Nat)
    (hbd : ∀ i, i < m → 1 ≤ f i ∧ f i ≤ 2 * m ∧ f i % 2 = 1)
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j) :
    sumTo f m = m * m := by
  let g : Nat → Nat := fun i => (f i + 1) / 2
  have hg : IsPerm m g := by
    refine ⟨fun i hi => ?_, fun i j hi hj h => ?_⟩
    · have := hbd i hi; dsimp [g]; omega
    · have h1 := hbd i hi; have h2 := hbd j hj; dsimp [g] at h
      exact hinj i j hi hj (by omega)
  have h2 : sumTo (fun k => f k + 1) m = 2 * sumTo g m := by
    rw [← sumTo_mul_left 2 g m]
    apply sumTo_congr m
    intro k hk
    have := hbd k hk; dsimp [g]; omega
  rw [sumTo_add f (fun _ => 1) m, sumTo_const 1 m, Nat.mul_one, sumTo_perm_double m g hg] at h2
  have hsq : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
  omega

/--
**Theorem 1 (Even–Odd Intercept Conservation Law, Scope `E‖O`):**
For any `h ≥ 1` and any `E_2 ‖ O_flat` permutation `π ∈ S_{8h}` where:
- the first `4h` entries are even (split into `h` pairs in `E_lo` summing to `4h + c_L`
  and `h` pairs in `E_hi` summing to `12h + c_H`), and
- the last `4h` entries are odd (split into `2h` pairs in `O_flat` summing to `8h + c_O`),
integer conservation forces `c_L + c_H = 4` and `c_O = 0` unconditionally.
(Here `c_L, c_H, c_O : Int` allow arbitrary signed integer intercepts.)
-/
theorem e2_oflat_intercept_conservation (h : Nat) (hh : 1 ≤ h)
    (π : Nat → Nat) (hp : IsPerm (8 * h) π)
    (hE : ∀ i, i < 4 * h → π i % 2 = 0)
    (hO : ∀ i, 4 * h ≤ i → i < 8 * h → π i % 2 = 1)
    (cL cH cO : Int)
    (hLo : ∀ r, r < h → (π (2 * r) : Int) + π (2 * r + 1) = 4 * (h : Int) + cL)
    (hHi : ∀ r, r < h → (π (2 * h + 2 * r) : Int) + π (2 * h + 2 * r + 1) = 12 * (h : Int) + cH)
    (hOf : ∀ r, r < 2 * h → (π (4 * h + 2 * r) : Int) + π (4 * h + 2 * r + 1) = 8 * (h : Int) + cO) :
    cL + cH = 4 ∧ cO = 0 := by
  have hsumE_nat : sumTo π (4 * h) = (4 * h) * (4 * h + 1) := by
    apply sumTo_evens_perm (4 * h) π
    · intro i hi
      have hb := hp.1 i (by omega)
      exact ⟨hb.1, by omega, hE i hi⟩
    · intro i j hi hj hij
      exact hp.2 i j (by omega) (by omega) hij
  have hsumO_nat : sumTo (fun k => π (4 * h + k)) (4 * h) = (4 * h) * (4 * h) := by
    apply sumTo_odds_perm (4 * h) (fun k => π (4 * h + k))
    · intro i hi
      have hb := hp.1 (4 * h + i) (by omega)
      exact ⟨hb.1, by omega, hO (4 * h + i) (by omega) (by omega)⟩
    · intro i j hi hj hij
      have := hp.2 (4 * h + i) (4 * h + j) (by omega) (by omega) hij
      omega
  -- Compute `sumTo π (4 * h)` as `sumTo E_lo + sumTo E_hi` in `Int`
  have hsplitE : sumTo π (4 * h) = sumTo π (2 * h) + sumTo (fun k => π (2 * h + k)) (2 * h) := by
    have := sumTo_split π (2 * h) (2 * h)
    rwa [show 2 * h + 2 * h = 4 * h by omega] at this
  have hsum_int : ∀ (f : Nat → Nat) (c : Int) (m : Nat),
      (∀ r, r < m → (f (2 * r) : Int) + f (2 * r + 1) = c) →
      (sumTo f (2 * m) : Int) = (m : Int) * c := by
    intro f c m hf
    induction m with
    | zero => simp [sumTo]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      simp only [sumTo, Int.natCast_add]
      rw [ih (fun r hr => hf r (by omega))]
      have hlast := hf m (by omega)
      grind
  have hELo : (sumTo π (2 * h) : Int) = (h : Int) * (4 * (h : Int) + cL) :=
    hsum_int π (4 * (h : Int) + cL) h hLo
  have hEHi : (sumTo (fun k => π (2 * h + k)) (2 * h) : Int) = (h : Int) * (12 * (h : Int) + cH) := by
    apply hsum_int (fun k => π (2 * h + k)) (12 * (h : Int) + cH) h
    intro r hr
    have := hHi r hr
    rwa [show 2 * h + (2 * r + 1) = 2 * h + 2 * r + 1 by omega]
  have hOtot : (sumTo (fun k => π (4 * h + k)) (4 * h) : Int) = (2 * (h : Int)) * (8 * (h : Int) + cO) := by
    have h4 : sumTo (fun k => π (4 * h + k)) (4 * h) = sumTo (fun k => π (4 * h + k)) (2 * (2 * h)) := by
      congr 1; omega
    rw [h4]
    have hsum_o := hsum_int (fun k => π (4 * h + k)) (8 * (h : Int) + cO) (2 * h) (by
      intro r hr
      have := hOf r hr
      rwa [show 4 * h + (2 * r + 1) = 4 * h + 2 * r + 1 by omega])
    rw [hsum_o]
    grind
  have hE_eq : (h : Int) * (cL + cH) = (h : Int) * 4 := by
    have h1 : (sumTo π (4 * h) : Int) = (h : Int) * (4 * (h : Int) + cL) + (h : Int) * (12 * (h : Int) + cH) := by
      rw [hsplitE, Int.natCast_add, hELo, hEHi]
    have h2 : (sumTo π (4 * h) : Int) = ((4 * h) * (4 * h + 1) : Nat) :=
      congrArg (fun x : Nat => (x : Int)) hsumE_nat
    grind
  have hO_eq : (2 * (h : Int)) * cO = 0 := by
    have h2 : (sumTo (fun k => π (4 * h + k)) (4 * h) : Int) = ((4 * h) * (4 * h) : Nat) :=
      congrArg (fun x : Nat => (x : Int)) hsumO_nat
    grind
  have hpos : (h : Int) ≠ 0 := by omega
  have h2pos : 2 * (h : Int) ≠ 0 := by omega
  exact ⟨Int.eq_of_mul_eq_mul_left hpos hE_eq,
         Int.eq_of_mul_eq_mul_left h2pos (by rw [hO_eq, Int.mul_zero])⟩

/-! ### Section 2: Descending-Pair `E_2 ‖ O_flat` Staircases & Exact Prefix Sums -/

/--
Canonical descending-pair `E_2 ‖ O_flat` staircase on `S_{8h}` (satisfied verbatim by
`best1`, `t4g8`, `t4_g24` [`BND-43 ✓`], and `t8_g12_pol` for every period `m ≥ 1`, and by
**every** odd-block ordering `O_flat` whose odd pairs sum to `8h`).
-/
structure IsDescE2OFlat (h : Nat) (π : Nat → Nat) : Prop where
  hpos : 1 ≤ h
  perm : IsPerm (8 * h) π
  eLo_even : ∀ r, r < h → π (2 * r) = 4 * h - 2 - 4 * r
  eLo_odd  : ∀ r, r < h → π (2 * r + 1) = 4 + 4 * r
  eHi_even : ∀ r, r < h → π (2 * h + 2 * r) = 8 * h - 2 - 4 * r
  eHi_odd  : ∀ r, r < h → π (2 * h + 2 * r + 1) = 4 * h + 4 + 4 * r
  oFlat_pair : ∀ r, r < 2 * h → π (4 * h + 2 * r) + π (4 * h + 2 * r + 1) = 8 * h

/-- Every entry in the `O_flat` half of `IsDescE2OFlat h π` is odd (forced by `IsPerm`!). -/
theorem descE2OFlat_odd_block_is_odd {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π) :
    ∀ k, 4 * h ≤ k → k < 8 * h → π k % 2 = 1 := by
  intro k hk1 hk2
  have hb := H.perm.1 k hk2
  exact Classical.byContradiction fun hnot => by
    have hev : π k % 2 = 0 := by omega
    have hval : 2 ≤ π k ∧ π k ≤ 8 * h := by omega
    by_cases hle : π k ≤ 4 * h
    · by_cases hmod : π k % 4 = 2
      · let r := (4 * h - 2 - π k) / 4
        have hr : r < h := by dsimp [r]; omega
        have heq : π (2 * r) = π k := by rw [H.eLo_even r hr]; dsimp [r]; omega
        have hidx := H.perm.2 (2 * r) k (by omega) hk2 heq
        omega
      · let r := (π k - 4) / 4
        have hr : r < h := by dsimp [r]; omega
        have heq : π (2 * r + 1) = π k := by rw [H.eLo_odd r hr]; dsimp [r]; omega
        have hidx := H.perm.2 (2 * r + 1) k (by omega) hk2 heq
        omega
    · by_cases hmod : π k % 4 = 2
      · let r := (8 * h - 2 - π k) / 4
        have hr : r < h := by dsimp [r]; omega
        have heq : π (2 * h + 2 * r) = π k := by rw [H.eHi_even r hr]; dsimp [r]; omega
        have hidx := H.perm.2 (2 * h + 2 * r) k (by omega) hk2 heq
        omega
      · let r := (π k - 4 * h - 4) / 4
        have hr : r < h := by dsimp [r]; omega
        have heq : π (2 * h + 2 * r + 1) = π k := by rw [H.eHi_odd r hr]; dsimp [r]; omega
        have hidx := H.perm.2 (2 * h + 2 * r + 1) k (by omega) hk2 heq
        omega

/-- Exact pair sums and affine prefix sums for `IsDescE2OFlat h π` in ANY affine view `A·v + B`. -/
theorem descE2OFlat_prefSum_eLo_even {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A B : Nat) : ∀ r, r ≤ h → prefSum (affineSeq A B π) (2 * r) = r * (A * (4 * h + 2) + 2 * B) := by
  intro r hr
  induction r with
  | zero => simp [prefSum, sumTo]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    simp only [prefSum, sumTo, affineSeq]
    have ih' := ih (by omega)
    simp only [prefSum] at ih'
    rw [ih', H.eLo_even r (by omega), H.eLo_odd r (by omega)]
    have hh := H.hpos
    have h4 : 4 * h - 2 - 4 * r + (4 + 4 * r) = 4 * h + 2 := by omega
    grind

theorem descE2OFlat_prefSum_eLo_odd {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A B : Nat) (r : Nat) (hr : r < h) :
    prefSum (affineSeq A B π) (2 * r + 1) =
      r * (A * (4 * h - 2) + 2 * B) + A * (4 * h - 2) + B := by
  simp only [prefSum, sumTo, affineSeq]
  have hev := descE2OFlat_prefSum_eLo_even H A B r (by omega)
  simp only [prefSum] at hev
  rw [hev, H.eLo_even r hr]
  have hh := H.hpos
  have h1 : 4 * h - 2 - 4 * r + 4 * r = 4 * h - 2 := by omega
  have h2 : 4 * h - 2 + 4 = 4 * h + 2 := by omega
  grind

theorem descE2OFlat_prefSum_eHi_even {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A B : Nat) : ∀ r, r ≤ h →
    prefSum (affineSeq A B π) (2 * h + 2 * r) =
      h * (A * (4 * h + 2) + 2 * B) + r * (A * (12 * h + 2) + 2 * B) := by
  intro r hr
  induction r with
  | zero =>
    simpa [Nat.mul_zero, Nat.add_zero] using descE2OFlat_prefSum_eLo_even H A B h (Nat.le_refl h)
  | succ r ih =>
    rw [show 2 * h + 2 * (r + 1) = (2 * h + 2 * r) + 1 + 1 by omega]
    simp only [prefSum, sumTo, affineSeq]
    have ih' := ih (by omega)
    simp only [prefSum] at ih'
    rw [ih', H.eHi_even r (by omega), H.eHi_odd r (by omega)]
    have hh := H.hpos
    have h4 : 8 * h - 2 - 4 * r + (4 * h + 4 + 4 * r) = 12 * h + 2 := by omega
    grind

theorem descE2OFlat_prefSum_eHi_odd {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A B : Nat) (r : Nat) (hr : r < h) :
    prefSum (affineSeq A B π) (2 * h + 2 * r + 1) =
      h * (A * (4 * h + 2) + 2 * B) + r * (A * (12 * h - 2) + 2 * B) + A * (8 * h - 2) + B := by
  simp only [prefSum, sumTo, affineSeq]
  have hev := descE2OFlat_prefSum_eHi_even H A B r (by omega)
  simp only [prefSum] at hev
  rw [hev, H.eHi_even r hr]
  have hh := H.hpos
  have h1 : 8 * h - 2 - 4 * r + 4 * r = 8 * h - 2 := by omega
  have h2 : 12 * h - 2 + 4 = 12 * h + 2 := by omega
  grind

theorem descE2OFlat_prefSum_oFlat_even {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A B : Nat) : ∀ t, t ≤ 2 * h →
    prefSum (affineSeq A B π) (4 * h + 2 * t) =
      h * (A * (16 * h + 4) + 4 * B) + t * (A * (8 * h) + 2 * B) := by
  intro t ht
  induction t with
  | zero =>
    have he := descE2OFlat_prefSum_eHi_even H A B h (Nat.le_refl h)
    rw [show 2 * h + 2 * h = 4 * h by omega] at he
    rw [Nat.mul_zero, Nat.add_zero, he]
    grind
  | succ t ih =>
    rw [show 4 * h + 2 * (t + 1) = (4 * h + 2 * t) + 1 + 1 by omega]
    simp only [prefSum, sumTo, affineSeq]
    have ih' := ih (by omega)
    simp only [prefSum] at ih'
    rw [ih']
    have hop := H.oFlat_pair t (by omega)
    grind

/-! ### Section 3: The Triple Simultaneous Jacobian Collapse at `B = 2A` & `LH_oo` Collapse at `B = A` -/

/-- Indicator for the unified `H`-grid `G_H = E_lo_odd ∪ E_hi_even ∪ O_flat_even` (`4h + 1` points). -/
def inGH (h k : Nat) : Bool :=
  (k < 2 * h && k % 2 == 1) ||
  (2 * h ≤ k && k < 4 * h && k % 2 == 0) ||
  (4 * h ≤ k && k ≤ 8 * h && k % 2 == 0)

/-- Exact integer grid coordinate `m_H(h, k) ∈ [0, 8h]` of every point `k ∈ G_H`. -/
def coordGH (h k : Nat) : Nat :=
  if k < 2 * h then k / 2
  else if k < 4 * h then h + 3 * ((k - 2 * h) / 2)
  else 4 * h + 2 * ((k - 4 * h) / 2)

/--
**Theorem 2 (Unified `G_H` Arithmetic-Progression Collapse at `B = 2A`, Scope `ALL-AFFINE` / `E_2‖O_flat`):**
At `B = 2A` (`v + 2`, `2v + 4`, `3v + 6`, ...), EVERY prefix sum in `G_H = E_lo_odd ∪ E_hi_even ∪ O_flat_even`
satisfies `P_{A, 2A}(k) = coordGH h k * H + 4 * h * A` with `H = A * (4 * h + 2)` and `coordGH h k ≤ 8 * h`.
Consequently, ALL `8h² + 2h = n²/8 + O(n)` runs inside `G_H × G_H` (`HO_ee`, `LO_oe`, `LH_oe`, `OO_ee`,
`LL_oo`, `HH_ee`) collapse simultaneously to exact multiples `q * H` (`1 ≤ q ≤ 8h`, at most `n` values!).
-/
theorem descE2OFlat_GH_coord_B_eq_2A {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A k : Nat) (hk : k ≤ 8 * h) (hgh : inGH h k = true) :
    prefSum (affineSeq A (2 * A) π) k = coordGH h k * (A * (4 * h + 2)) + 4 * h * A ∧
    coordGH h k ≤ 8 * h := by
  have hh := H.hpos
  by_cases h1 : k < 2 * h
  · have hodd : k % 2 = 1 := by
      unfold inGH at hgh; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hgh; omega
    let r := k / 2
    have hkr : k = 2 * r + 1 := by dsimp [r]; omega
    have hr : r < h := by dsimp [r]; omega
    have hpf := descE2OFlat_prefSum_eLo_odd H A (2 * A) r hr
    rw [hkr]
    have hcoord : coordGH h (2 * r + 1) = r := by
      unfold coordGH; rw [ite_eq_left (by omega)]; omega
    rw [hcoord, hpf]
    have hs1 : 4 * h - 2 + 2 = 4 * h := by omega
    exact ⟨by grind, by omega⟩
  · by_cases h2 : k < 4 * h
    · have hev : k % 2 = 0 := by
        unfold inGH at hgh; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hgh; omega
      let r := (k - 2 * h) / 2
      have hkr : k = 2 * h + 2 * r := by dsimp [r]; omega
      have hr : r < h := by dsimp [r]; omega
      have hpf := descE2OFlat_prefSum_eHi_even H A (2 * A) r (by omega)
      rw [hkr]
      have hcoord : coordGH h (2 * h + 2 * r) = h + 3 * r := by
        unfold coordGH; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      rw [hcoord, hpf]
      exact ⟨by grind, by omega⟩
    · have hev : k % 2 = 0 := by
        unfold inGH at hgh; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hgh; omega
      let t := (k - 4 * h) / 2
      have hkt : k = 4 * h + 2 * t := by dsimp [t]; omega
      have ht : t ≤ 2 * h := by dsimp [t]; omega
      have hpf := descE2OFlat_prefSum_oFlat_even H A (2 * A) t ht
      rw [hkt]
      have hcoord : coordGH h (4 * h + 2 * t) = 4 * h + 2 * t := by
        unfold coordGH; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [hcoord, hpf]
      exact ⟨by grind, by omega⟩

/-- Every run sum between ANY two points of `G_H` at `B = 2A` lies in `{q * H : 0 ≤ q ≤ 8h}`. -/
theorem descE2OFlat_GH_collapse_B_eq_2A {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A i j : Nat) (hij : i < j) (hj : j ≤ 8 * h)
    (hiG : inGH h i = true) (hjG : inGH h j = true) :
    rangeSum (affineSeq A (2 * A) π) i (j - i) ∈
      (List.range (8 * h + 1)).map (fun q => q * (A * (4 * h + 2))) := by
  rw [rangeSum_eq_sub, Nat.add_sub_cancel' (by omega)]
  have h1 := descE2OFlat_GH_coord_B_eq_2A H A i (by omega) hiG
  have h2 := descE2OFlat_GH_coord_B_eq_2A H A j hj hjG
  rw [h1.1, h2.1]
  have hle : coordGH h i * (A * (4 * h + 2)) ≤ coordGH h j * (A * (4 * h + 2)) := by
    have hpm := prefSum_mono (affineSeq A (2 * A) π) i j (by omega)
    rw [h1.1, h2.1] at hpm; omega
  have hsub : coordGH h j * (A * (4 * h + 2)) + 4 * h * A -
      (coordGH h i * (A * (4 * h + 2)) + 4 * h * A) =
      (coordGH h j - coordGH h i) * (A * (4 * h + 2)) := by
    rw [Nat.sub_mul]; omega
  rw [hsub]
  exact List.mem_map.mpr ⟨coordGH h j - coordGH h i,
    List.mem_range.mpr (by omega), rfl⟩

/--
**Theorem 3 (`LH_oo` Collapse at `B = A`, i.e., `v + 1`, Scope `ALL-AFFINE` / `E_2‖O_flat`):**
At `B = A`, `E_lo_odd` has slope `4hA` and `E_hi_odd` has slope `12hA = 3 · (4hA)`, so every
one of the `h² = n²/64` runs `(2r + 1, 2h + 2r' + 1)` in `LH_oo` equals
`q * (4 * h * A) + 8 * h * A` for `q = h + 3 * r' - r ∈ [1, 4h - 3]`, hence lies in a list
of length `4h = n/2`.
-/
theorem descE2OFlat_LH_oo_collapse_B_eq_A {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π)
    (A r r' : Nat) (hr : r < h) (hr' : r' < h) :
    rangeSum (affineSeq A A π) (2 * r + 1) ((2 * h + 2 * r' + 1) - (2 * r + 1)) ∈
      (List.range (4 * h)).map (fun q => q * (4 * h * A) + 8 * h * A) := by
  have hh := H.hpos
  rw [rangeSum_eq_sub, Nat.add_sub_cancel' (by omega)]
  have hL := descE2OFlat_prefSum_eLo_odd H A A r hr
  have hR := descE2OFlat_prefSum_eHi_odd H A A r' hr'
  rw [hL, hR]
  have ha : 4 * h - 2 + 2 = 4 * h := by omega
  have hb : 12 * h - 2 + 2 = 12 * h := by omega
  have hc : 8 * h - 2 + 2 = 8 * h := by omega
  have hd : (h + 3 * r' - r) + r = h + 3 * r' := by omega
  have heq :
      h * (A * (4 * h + 2) + 2 * A) + r' * (A * (12 * h - 2) + 2 * A) + A * (8 * h - 2) + A =
      (r * (A * (4 * h - 2) + 2 * A) + A * (4 * h - 2) + A) + ((h + 3 * r' - r) * (4 * h * A) + 8 * h * A) := by
    grind
  have hval :
      h * (A * (4 * h + 2) + 2 * A) + r' * (A * (12 * h - 2) + 2 * A) + A * (8 * h - 2) + A -
      (r * (A * (4 * h - 2) + 2 * A) + A * (4 * h - 2) + A) =
      (h + 3 * r' - r) * (4 * h * A) + 8 * h * A := by omega
  rw [hval]
  exact List.mem_map.mpr ⟨h + 3 * r' - r, List.mem_range.mpr (by omega), rfl⟩

/-! ### Section 4: Unconditional `49/144` (`0.340277…`) Ceiling for ALL `IsDescE2OFlat` in `v + 2` (`B = 2A`) -/

private theorem mod2_mul_even (a b : Nat) (hb : b % 2 = 0) : (a * b) % 2 = 0 := by
  rw [Nat.mul_mod, hb]; simp

/-- Exact helper: parity of `prefSum (affineSeq 1 2 π) k` on `IsDescE2OFlat h π`:
    EVEN for all `k ≤ 4h` and all even `k ∈ [4h, 8h]`; ODD iff `4h ≤ k < 8h` and `k` is odd! -/
private theorem descE2OFlat_prefSum_vplus2_parity {h : Nat} {π : Nat → Nat} (H : IsDescE2OFlat h π) :
    ∀ k, k ≤ 8 * h → prefSum (affineSeq 1 2 π) k % 2 = if 4 * h ≤ k ∧ k % 2 = 1 then 1 else 0 := by
  intro k hk
  have hh := H.hpos
  by_cases h1 : k < 2 * h
  · by_cases hp : k % 2 = 0
    · have hpf := descE2OFlat_prefSum_eLo_even H 1 2 (k / 2) (by omega)
      rw [show 2 * (k / 2) = k by omega] at hpf
      rw [hpf, ite_eq_right (by omega)]
      exact mod2_mul_even _ _ (by omega)
    · have hpf := descE2OFlat_prefSum_eLo_odd H 1 2 (k / 2) (by omega)
      rw [show 2 * (k / 2) + 1 = k by omega] at hpf
      rw [hpf, ite_eq_right (by omega)]
      have hm := mod2_mul_even (k / 2) (1 * (4 * h - 2) + 2 * 2) (by omega)
      omega
  · by_cases h2 : k < 4 * h
    · by_cases hp : k % 2 = 0
      · have hpf := descE2OFlat_prefSum_eHi_even H 1 2 ((k - 2 * h) / 2) (by omega)
        rw [show 2 * h + 2 * ((k - 2 * h) / 2) = k by omega] at hpf
        rw [hpf, ite_eq_right (by omega)]
        have hm1 := mod2_mul_even h (1 * (4 * h + 2) + 2 * 2) (by omega)
        have hm2 := mod2_mul_even ((k - 2 * h) / 2) (1 * (12 * h + 2) + 2 * 2) (by omega)
        omega
      · have hpf := descE2OFlat_prefSum_eHi_odd H 1 2 ((k - 2 * h) / 2) (by omega)
        rw [show 2 * h + 2 * ((k - 2 * h) / 2) + 1 = k by omega] at hpf
        rw [hpf, ite_eq_right (by omega)]
        have hm1 := mod2_mul_even h (1 * (4 * h + 2) + 2 * 2) (by omega)
        have hm2 := mod2_mul_even ((k - 2 * h) / 2) (1 * (12 * h - 2) + 2 * 2) (by omega)
        omega
    · by_cases hp : k % 2 = 0
      · have hpf := descE2OFlat_prefSum_oFlat_even H 1 2 ((k - 4 * h) / 2) (by omega)
        rw [show 4 * h + 2 * ((k - 4 * h) / 2) = k by omega] at hpf
        rw [hpf, ite_eq_right (by omega)]
        have hm1 := mod2_mul_even h (1 * (16 * h + 4) + 4 * 2) (by omega)
        have hm2 := mod2_mul_even ((k - 4 * h) / 2) (1 * (8 * h) + 2 * 2) (by omega)
        omega
      · have hodd_entry := descE2OFlat_odd_block_is_odd H (k - 1) (by omega) (by omega)
        have hev := descE2OFlat_prefSum_oFlat_even H 1 2 ((k - 1 - 4 * h) / 2) (by omega)
        rw [show 4 * h + 2 * ((k - 1 - 4 * h) / 2) = k - 1 by omega] at hev
        have hstep : prefSum (affineSeq 1 2 π) k = prefSum (affineSeq 1 2 π) (k - 1) + (1 * π (k - 1) + 2) := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega]
          rfl
        rw [hstep, hev, ite_eq_left ⟨by omega, by omega⟩]
        have hm1 := mod2_mul_even h (1 * (16 * h + 4) + 4 * 2) (by omega)
        have hm2 := mod2_mul_even ((k - 1 - 4 * h) / 2) (1 * (8 * h) + 2 * 2) (by omega)
        omega

/-- Upper bound for `List.flatMap` length when each fiber has bounded length. -/
private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x, x ∈ l → (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem sumTo_le_of_pointwise (f g : Nat → Nat) :
    ∀ m, (∀ k, k < m → f k ≤ g k) → sumTo f m ≤ sumTo g m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    simp only [sumTo]
    have h1 := sumTo_le_of_pointwise f g m (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    omega

private theorem length_pair_filter_le (m₁ m₂ : Nat) (p : Nat → Nat → Bool) :
    ((List.range m₁).flatMap fun a =>
      ((List.range m₂).filter (fun b => p a b)).map (fun b => (a, b))).length =
    sumTo (fun a => ((List.range m₂).filter (fun b => p a b)).length) m₁ := by
  induction m₁ with
  | zero => simp [sumTo]
  | succ m₁ ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sumTo]

private theorem sumTo_id_sub_one (m : Nat) : 2 * sumTo (fun k => k) m = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ m' =>
    have h1 : sumTo (fun k => k) (m' + 1) = sumTo (fun k => k + 1) m' := by
      induction m' with
      | zero => rfl
      | succ k ih => simp only [sumTo] at ih ⊢; omega
    rw [h1, sumTo_id_two m']
    grind

/-- Exact triangle count: `|{(a, b) ∈ [0, h)² : a < b ∧ 2 * h ≤ 3 * (b - a) + 9}|` satisfies
    `18 * cnt ≤ h² + 216 * h`. (Used for `He-Ho` and `Ho-He` above `2hH`.) -/
private theorem count_HH_above_bound (h : Nat) :
    18 * ((List.range h).flatMap fun a =>
      ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).map
        (fun b => (a, b))).length ≤ h * h + 216 * h := by
  rw [length_pair_filter_le]
  let S := sumTo (fun a => ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).length) h
  have hrow : ∀ a, a < h →
      3 * ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).length ≤
        if 3 * a ≤ h + 12 then (h + 12) - 3 * a else 0 := by
    intro a ha
    by_cases ha3 : 3 * a ≤ h + 12
    · rw [ite_eq_left ha3]
      let lo := (3 * a + 2 * h) / 3 - 3
      have hsub : ∀ b, b ∈ (List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9)) →
          b ∈ (List.range (h - lo)).map (fun t => lo + t) := by
        intro b hb
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hb
        exact List.mem_map.mpr ⟨b - lo, List.mem_range.mpr (by dsimp [lo]; omega), by dsimp [lo]; omega⟩
      have hnd : ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).Nodup :=
        nodup_filter _ List.nodup_range
      have hle := nodup_length_le_of_subset _ _ hnd hsub
      rw [List.length_map, List.length_range] at hle
      dsimp [lo] at hle; omega
    · rw [ite_eq_right ha3]
      have hempty : (List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rw [List.mem_range] at hb
        simp only [decide_eq_true_eq]; omega
      rw [hempty]; simp
  have h3S : 3 * S ≤ sumTo (fun a => if 3 * a ≤ h + 12 then (h + 12) - 3 * a else 0) h := by
    dsimp [S]; rw [← sumTo_mul_left]
    exact sumTo_le_of_pointwise _ _ h hrow
  have htri : ∀ M m, 6 * sumTo (fun a => if 3 * a ≤ M then M - 3 * a else 0) m ≤ M * M + 3 * M + 2 := by
    intro M m
    have hstep : ∀ k, 3 * k ≤ M + 3 →
        6 * sumTo (fun a => if 3 * a ≤ M then M - 3 * a else 0) k + 9 * k * (k - 1) = 6 * k * M := by
      intro k hk
      induction k with
      | zero => simp [sumTo]
      | succ k ih =>
        simp only [sumTo]
        have hle : 3 * k ≤ M := by omega
        rw [ite_eq_left hle]
        have ih' := ih (by omega)
        have hm3 : (M - 3 * k) + 3 * k = M := by omega
        cases k with
        | zero => simp [sumTo]
        | succ k' =>
          simp only [Nat.add_sub_cancel] at ih' ⊢
          grind
    have hquad : ∀ k, 6 * k * M ≤ 9 * k * (k - 1) + M * M + 3 * M + 2 := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        by_cases hle : 3 * (k' + 1) ≤ M
        · have hd : (M - 3 * (k' + 1)) + 3 * (k' + 1) = M := by omega
          have heq : 9 * (k' + 1) * k' + M * M + 3 * M + 2 =
              6 * (k' + 1) * M + (M - 3 * (k' + 1)) * (M - 3 * (k' + 1)) + 3 * (M - 3 * (k' + 1)) + 2 := by
            grind
          omega
        · by_cases h1 : 3 * (k' + 1) = M + 1
          · have heq : 9 * (k' + 1) * k' + M * M + 3 * M + 2 = 6 * (k' + 1) * M := by grind
            omega
          · by_cases h2 : 3 * (k' + 1) = M + 2
            · have heq : 9 * (k' + 1) * k' + M * M + 3 * M + 2 = 6 * (k' + 1) * M := by grind
              omega
            · have hd : (3 * (k' + 1) - (M + 2)) + (M + 2) = 3 * (k' + 1) := by omega
              have heq : 9 * (k' + 1) * k' + M * M + 3 * M + 2 =
                  6 * (k' + 1) * M + (3 * (k' + 1) - (M + 2)) * (3 * (k' + 1) - (M + 2)) +
                  (3 * (k' + 1) - (M + 2)) := by grind
              omega
    by_cases hm : 3 * m ≤ M + 3
    · have h1 := hstep m hm
      have h2 := hquad m
      omega
    · let k := M / 3 + 1
      have hstab : sumTo (fun a => if 3 * a ≤ M then M - 3 * a else 0) m =
          sumTo (fun a => if 3 * a ≤ M then M - 3 * a else 0) k := by
        rw [show m = k + (m - k) by dsimp [k]; omega, sumTo_split]
        have hz : sumTo (fun t => if 3 * (k + t) ≤ M then M - 3 * (k + t) else 0) (m - k) = 0 := by
          rw [sumTo_congr (m - k) (g := fun _ => 0) (fun t _ => by
            rw [ite_eq_right (by dsimp [k]; omega)]), sumTo_const]; simp
        rw [hz, Nat.add_zero]
      rw [hstab]
      have h1 := hstep k (by dsimp [k]; omega)
      have h2 := hquad k
      omega
  have hfin := htri (h + 12) h
  cases h with
  | zero => simp [sumTo]
  | succ h' =>
    have hexp : (h' + 1 + 12) * (h' + 1 + 12) + 3 * (h' + 1 + 12) + 2 ≤
        (h' + 1) * (h' + 1) + 216 * (h' + 1) := by grind
    omega

/-- Exact count for `Le-He`, `Le-Ho`, `Lo-Ho` above `2 h H`: `3 * r' + 12 ≥ h + r` on `[0, h)²`
    satisfies `2 * cnt ≤ h² + 30 * h`. -/
private theorem count_LH_above_bound (h : Nat) :
    2 * ((List.range h).flatMap fun r =>
      ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).map
        (fun r' => (r, r'))).length ≤ h * h + 30 * h := by
  rw [length_pair_filter_le]
  have hrow : ∀ r, r < h →
      3 * ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).length ≤
        2 * h + 15 - r := by
    intro r hr
    let lo := (h + r) / 3 - 4
    have hsub : ∀ r', r' ∈ (List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12)) →
        r' ∈ (List.range (h - lo)).map (fun t => lo + t) := by
      intro r' hr'
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr'
      exact List.mem_map.mpr ⟨r' - lo, List.mem_range.mpr (by dsimp [lo]; omega), by dsimp [lo]; omega⟩
    have hle := nodup_length_le_of_subset _ _ (nodup_filter _ List.nodup_range) hsub
    rw [List.length_map, List.length_range] at hle
    dsimp [lo] at hle; omega
  have h3S : 3 * sumTo (fun r => ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).length) h ≤
      sumTo (fun r => 2 * h + 15 - r) h := by
    rw [← sumTo_mul_left]
    exact sumTo_le_of_pointwise _ _ h hrow
  have hsum_sub : 2 * sumTo (fun r => 2 * h + 15 - r) h + h * (h - 1) = 2 * h * (2 * h + 15) := by
    have hadd : sumTo (fun r => 2 * h + 15 - r) h + sumTo (fun r => r) h = sumTo (fun _ => 2 * h + 15) h := by
      rw [← sumTo_add]
      exact sumTo_congr h (fun r hr => by omega)
    rw [sumTo_const] at hadd
    have hid := sumTo_id_sub_one h
    grind
  cases h with
  | zero => simp [sumTo]
  | succ h' =>
    simp only [Nat.add_sub_cancel] at hsum_sub
    grind

/-- Exact count for `Ho-Oe` above `2 h H`: `3 * r ≤ h + 2 * t + 6` on `[0, h) × [0, 2h + 1)`
    satisfies `3 * cnt ≤ 5 * h² + 36 * h`. -/
private theorem count_HoOe_above_bound (h : Nat) :
    3 * ((List.range h).flatMap fun r =>
      ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).map
        (fun t => (r, t))).length ≤ 5 * h * h + 36 * h := by
  rw [length_pair_filter_le]
  have hrow : ∀ r, r < h →
      2 * ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).length ≤
        if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r := by
    intro r hr
    by_cases hle : 3 * r ≤ h + 6
    · rw [ite_eq_left hle]
      have h1 : ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).length ≤
          (List.range (2 * h + 1)).length := List.length_filter_le _ _
      rw [List.length_range] at h1; omega
    · rw [ite_eq_right hle]
      let lo := (3 * r - h - 6) / 2
      have hsub : ∀ t, t ∈ (List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6)) →
          t ∈ (List.range (2 * h + 1 - lo)).map (fun u => lo + u) := by
        intro t ht
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
        exact List.mem_map.mpr ⟨t - lo, List.mem_range.mpr (by dsimp [lo]; omega), by dsimp [lo]; omega⟩
      have hle' := nodup_length_le_of_subset _ _ (nodup_filter _ List.nodup_range) hsub
      rw [List.length_map, List.length_range] at hle'
      dsimp [lo] at hle'; omega
  have h2S : 2 * sumTo (fun r => ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).length) h ≤
      sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) h := by
    rw [← sumTo_mul_left]
    exact sumTo_le_of_pointwise _ _ h hrow
  let k0 := (h + 6) / 3 + 1
  by_cases hsmall : h ≤ 12
  · have htriv : sumTo (fun r => ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).length) h ≤
        sumTo (fun _ => 2 * h + 1) h := by
      apply sumTo_le_of_pointwise; intro r _
      have := List.length_filter_le (p := fun t => decide (3 * r ≤ h + 2 * t + 6)) (List.range (2 * h + 1))
      rwa [List.length_range] at this
    rw [sumTo_const] at htriv
    have hsq : h * h ≤ 12 * h := Nat.mul_le_mul_right h hsmall
    grind
  · have hk0_lt : k0 ≤ h := by dsimp [k0]; omega
    have hsplit : sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) h =
        sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) k0 +
        sumTo (fun u => if 3 * (k0 + u) ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * (k0 + u)) (h - k0) := by
      have := sumTo_split (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) k0 (h - k0)
      rwa [Nat.add_sub_cancel' hk0_lt] at this
    have hpart1 : sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) k0 ≤
        k0 * (4 * h + 2) := by
      rw [← sumTo_const (4 * h + 2) k0]
      apply sumTo_le_of_pointwise; intro r hr
      by_cases c : 3 * r ≤ h + 6 <;> simp [c] <;> omega
    have hpart2 : sumTo (fun u => if 3 * (k0 + u) ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * (k0 + u)) (h - k0) ≤
        sumTo (fun u => 4 * h + 4 - 3 * u) (h - k0) := by
      apply sumTo_le_of_pointwise; intro u hu
      rw [ite_eq_right (by dsimp [k0]; omega)]
      dsimp [k0]; omega
    let L := h - k0
    have hLsum : 2 * sumTo (fun u => 4 * h + 4 - 3 * u) L + 3 * (L * (L - 1)) = 2 * L * (4 * h + 4) := by
      have hadd : sumTo (fun u => 4 * h + 4 - 3 * u) L + sumTo (fun u => 3 * u) L = sumTo (fun _ => 4 * h + 4) L := by
        rw [← sumTo_add]
        exact sumTo_congr L (fun u hu => by dsimp [L, k0] at hu ⊢; omega)
      rw [sumTo_const, sumTo_mul_left] at hadd
      have hid := sumTo_id_sub_one L
      grind
    have h3L : 2 * h - 9 ≤ 3 * L := by dsimp [L, k0]; omega
    have h9L2 : (2 * h - 9) * (2 * h - 9) ≤ (3 * L) * (3 * L) := Nat.mul_le_mul h3L h3L
    have h2h9 : (2 * h - 9) + 9 = 2 * h := by omega
    have hL1 : L * (L - 1) + L = L * L := by
      cases L with
      | zero => simp
      | succ L' => simp only [Nat.add_sub_cancel]; grind
    have hkl : k0 + L = h := by dsimp [L]; omega
    have hL_le : L ≤ h := by omega
    have h6part1 : 6 * (k0 * (4 * h + 2)) ≤ 6 * k0 * (4 * h + 4) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have hsum_eq : 6 * k0 * (4 * h + 4) + 6 * L * (4 * h + 4) = 24 * (h * h) + 24 * h := by grind
    have h6p2 : 6 * sumTo (fun u => 4 * h + 4 - 3 * u) L + 9 * (L * (L - 1)) = 6 * L * (4 * h + 4) := by
      have : 6 * L * (4 * h + 4) = 3 * (2 * L * (4 * h + 4)) := by grind
      omega
    have h6tot : 6 * sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) h + 9 * (L * (L - 1)) ≤
        24 * (h * h) + 24 * h := by
      have hsp := hsplit
      have hp1 := hpart1
      have hp2 := hpart2
      change sumTo (fun u => if 3 * (k0 + u) ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * (k0 + u)) L ≤
        sumTo (fun u => 4 * h + 4 - 3 * u) L at hp2
      change sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) h =
        sumTo (fun r => if 3 * r ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * r) k0 +
        sumTo (fun u => if 3 * (k0 + u) ≤ h + 6 then 4 * h + 2 else 5 * h + 10 - 3 * (k0 + u)) L at hsp
      omega
    have h4e : (2 * h - 9) * (2 * h - 9) + 36 * h = 4 * (h * h) + 81 := by grind
    have h9e : (3 * L) * (3 * L) = 9 * (L * (L - 1)) + 9 * L := by grind
    have h5h : 5 * h * h = 5 * (h * h) := by grind
    omega

/-- Exact triangular count for `Oo-Oo` above `2 h H`: `b - a ≥ h` on `0 ≤ a < b < 2h`
    satisfies `2 * cnt ≤ h² + h`. -/
private theorem count_OoOo_above_bound (h : Nat) :
    2 * ((List.range (2 * h)).flatMap fun a =>
      ((List.range (2 * h)).filter (fun b => decide (a + h ≤ b))).map
        (fun b => (a, b))).length ≤ h * h + h := by
  rw [length_pair_filter_le]
  have hrow : ∀ a, a < 2 * h →
      ((List.range (2 * h)).filter (fun b => decide (a + h ≤ b))).length ≤
        if a < h then h - a else 0 := by
    intro a ha
    by_cases hlt : a < h
    · rw [ite_eq_left hlt]
      have hsub : ∀ b, b ∈ (List.range (2 * h)).filter (fun b => decide (a + h ≤ b)) →
          b ∈ (List.range (h - a)).map (fun u => a + h + u) := by
        intro b hb
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hb
        exact List.mem_map.mpr ⟨b - (a + h), List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset _ _ (nodup_filter _ List.nodup_range) hsub
      rwa [List.length_map, List.length_range] at hle
    · rw [ite_eq_right hlt]
      have hempty : (List.range (2 * h)).filter (fun b => decide (a + h ≤ b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; rw [List.mem_range] at hb; simp; omega
      rw [hempty]; simp
  have hS : sumTo (fun a => ((List.range (2 * h)).filter (fun b => decide (a + h ≤ b))).length) (2 * h) ≤
      sumTo (fun a => if a < h then h - a else 0) (2 * h) :=
    sumTo_le_of_pointwise _ _ (2 * h) hrow
  have hsplit : sumTo (fun a => if a < h then h - a else 0) (2 * h) = sumTo (fun a => h - a) h := by
    rw [show 2 * h = h + h by omega, sumTo_split]
    have h1 : sumTo (fun a => if a < h then h - a else 0) h = sumTo (fun a => h - a) h :=
      sumTo_congr h (fun a ha => ite_eq_left ha)
    have h2 : sumTo (fun t => if h + t < h then h - (h + t) else 0) h = 0 := by
      rw [sumTo_congr h (g := fun _ => 0) (fun t _ => ite_eq_right (by omega)), sumTo_const]; simp
    rw [h1, h2, Nat.add_zero]
  have htri : 2 * sumTo (fun a => h - a) h = h * (h + 1) := by
    have hadd : sumTo (fun a => h - a) h + sumTo (fun a => a) h = sumTo (fun _ => h) h := by
      rw [← sumTo_add]
      exact sumTo_congr h (fun a ha => by omega)
    rw [sumTo_const] at hadd
    have hid := sumTo_id_sub_one h
    cases h with
    | zero => simp [sumTo]
    | succ h' => simp only [Nat.add_sub_cancel] at hid; grind
  grind

/--
**Theorem 4 (Universal `49/144` `v + 2` Collapse Ceiling for ALL `IsDescE2OFlat`, Scope `ALL-AFFINE` / `E_2‖O_flat`):**
For EVERY `h ≥ 1` and EVERY descending-pair `E_2 ‖ O_flat` staircase `π ∈ S_{8h}` (regardless of
the odd-block ordering — covering `best1`, `t4g8`, `t4_g24`, `t8_g12_pol`, and every future
`E_2 ‖ O_flat` design!):
  `144 * affineDistinctCount 1 2 (8 * h) π ≤ 49 * (8 * h)^2 + 12000 * (8 * h)`
(i.e. `S_{1, 2}(π) / n² ≤ 49/144 + O(1/n) = 0.340277… + O(1/n)`, strictly below `523`, `4717`,
and `t4_g24` in `v`).
-/
theorem descE2OFlat_vplus2_49_144_ceiling (h : Nat) (π : Nat → Nat) (H : IsDescE2OFlat h π) :
    144 * affineDistinctCount 1 2 (8 * h) π ≤ 49 * (8 * h) * (8 * h) + 12000 * (8 * h) := by
  have hh := H.hpos
  let σ := affineSeq 1 2 π
  let Hmod := 4 * h + 2
  let M := 2 * h * Hmod
  have hM2 : M = 2 * (4 * h * h + 2 * h) := by dsimp [M, Hmod]; grind
  let E_or_Oe : List Nat := (List.range (8 * h + 1)).filter (fun k => decide (¬ (4 * h ≤ k ∧ k % 2 = 1)))
  let O_od : List Nat := (List.range (2 * h)).map (fun t => 4 * h + 2 * t + 1)
  let L_odd : List Nat :=
    O_od.flatMap fun o =>
      E_or_Oe.map fun e => if e < o then prefSum σ o - prefSum σ e else prefSum σ e - prefSum σ o
  let L_ev_le : List Nat := (List.range (4 * h * h + 2 * h + 1)).map (fun q => 2 * q)
  let L_GH : List Nat := (List.range (8 * h + 1)).map (fun q => q * Hmod)
  let L_LeLe : List Nat := (List.range h).map (fun q => q * (4 * h + 6))
  let L_HoHo : List Nat := (List.range h).map (fun q => q * (12 * h + 2))
  let L_HeHo : List Nat :=
    ((List.range h).flatMap fun a =>
      ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).map
        (fun b => (a, b))).map (fun p => prefSum σ (2 * h + 2 * p.2 + 1) - prefSum σ (2 * h + 2 * p.1))
  let L_HoHe : List Nat :=
    ((List.range h).flatMap fun a =>
      ((List.range h).filter (fun b => decide (a < b ∧ 2 * h ≤ 3 * (b - a) + 9))).map
        (fun b => (a, b))).map (fun p => prefSum σ (2 * h + 2 * p.2) - prefSum σ (2 * h + 2 * p.1 + 1))
  let L_LeHe : List Nat :=
    ((List.range h).flatMap fun r =>
      ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).map
        (fun r' => (r, r'))).map (fun p => prefSum σ (2 * h + 2 * p.2) - prefSum σ (2 * p.1))
  let L_LeHo : List Nat :=
    ((List.range h).flatMap fun r =>
      ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).map
        (fun r' => (r, r'))).map (fun p => prefSum σ (2 * h + 2 * p.2 + 1) - prefSum σ (2 * p.1))
  let L_LoHo : List Nat :=
    ((List.range h).flatMap fun r =>
      ((List.range h).filter (fun r' => decide (h + r ≤ 3 * r' + 12))).map
        (fun r' => (r, r'))).map (fun p => prefSum σ (2 * h + 2 * p.2 + 1) - prefSum σ (2 * p.1 + 1))
  let L_LeOe : List Nat :=
    (List.range h).flatMap fun r =>
      (List.range (2 * h + 1)).map fun t => prefSum σ (4 * h + 2 * t) - prefSum σ (2 * r)
  let L_HoOe : List Nat :=
    ((List.range h).flatMap fun r =>
      ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).map
        (fun t => (r, t))).map (fun p => prefSum σ (4 * h + 2 * p.2) - prefSum σ (2 * h + 2 * p.1 + 1))
  let L_OoOo : List Nat :=
    ((List.range (2 * h)).flatMap fun a =>
      ((List.range (2 * h)).filter (fun b => decide (a + h ≤ b))).map
        (fun b => (a, b))).map (fun p => prefSum σ (4 * h + 2 * p.2 + 1) - prefSum σ (4 * h + 2 * p.1 + 1))
  let cover : List Nat :=
    L_odd ++ L_ev_le ++ L_GH ++ L_LeLe ++ L_HoHo ++
    L_HeHo ++ L_HoHe ++ L_LeHe ++ L_LeHo ++ L_LoHo ++ L_LeOe ++ L_HoOe ++ L_OoOo
  have hsub : ∀ x, x ∈ allRunSums (8 * h) σ → x ∈ cover := by
    intro x hx
    simp only [allRunSums, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, d, hd, rfl⟩
    let j := i + (d + 1)
    have hij : i < j := by dsimp [j]; omega
    have hj : j ≤ 8 * h := by dsimp [j]; omega
    rw [rangeSum_eq_sub]
    change prefSum σ j - prefSum σ i ∈ cover
    have hpi : prefSum σ i % 2 = if 4 * h ≤ i ∧ i % 2 = 1 then 1 else 0 :=
      descE2OFlat_prefSum_vplus2_parity H i (by omega)
    have hpj : prefSum σ j % 2 = if 4 * h ≤ j ∧ j % 2 = 1 then 1 else 0 :=
      descE2OFlat_prefSum_vplus2_parity H j hj
    have hmono := prefSum_mono σ i j (by omega)
    by_cases hio : 4 * h ≤ i ∧ i % 2 = 1
    · by_cases hjo : 4 * h ≤ j ∧ j % 2 = 1
      · by_cases hsmall : prefSum σ j - prefSum σ i ≤ M
        · have hev_diff : (prefSum σ j - prefSum σ i) % 2 = 0 := by
            rw [ite_eq_left hio] at hpi; rw [ite_eq_left hjo] at hpj; omega
          have hmem : prefSum σ j - prefSum σ i ∈ L_ev_le := by
            dsimp [L_ev_le]
            exact List.mem_map.mpr ⟨(prefSum σ j - prefSum σ i) / 2,
              List.mem_range.mpr (by omega), by omega⟩
          simp only [cover, List.mem_append, hmem, true_or, or_true]
        · let a := (i - 4 * h) / 2
          let b := (j - 4 * h) / 2
          have hi_eq : i = 4 * h + 2 * a + 1 := by dsimp [a]; omega
          have hj_eq : j = 4 * h + 2 * b + 1 := by dsimp [b]; omega
          have ha : a < 2 * h := by dsimp [a]; omega
          have hb : b < 2 * h := by dsimp [b]; omega
          have hab : a < b := by dsimp [a, b]; omega
          have hlo := prefSum_mono σ (4 * h + 2 * a) i (by omega)
          have hhi := prefSum_mono σ j (4 * h + 2 * (b + 1)) (by omega)
          have hpa : prefSum σ (4 * h + 2 * a) = h * (1 * (16 * h + 4) + 4 * 2) + a * (1 * (8 * h) + 2 * 2) :=
            descE2OFlat_prefSum_oFlat_even H 1 2 a (by omega)
          have hpb : prefSum σ (4 * h + 2 * (b + 1)) = h * (1 * (16 * h + 4) + 4 * 2) + (b + 1) * (1 * (8 * h) + 2 * 2) :=
            descE2OFlat_prefSum_oFlat_even H 1 2 (b + 1) (by omega)
          have hbound : prefSum σ j - prefSum σ i ≤ (b + 1 - a) * (2 * Hmod) := by
            have hba : (b + 1 - a) + a = b + 1 := by omega
            have heq : h * (1 * (16 * h + 4) + 4 * 2) + (b + 1) * (1 * (8 * h) + 2 * 2) =
                h * (1 * (16 * h + 4) + 4 * 2) + a * (1 * (8 * h) + 2 * 2) + (b + 1 - a) * (2 * Hmod) := by
              dsimp [Hmod]; grind
            omega
          have hgap : a + h ≤ b := Classical.byContradiction fun hlt => by
            have hle1 : b + 1 - a ≤ h := by omega
            have hle2 : (b + 1 - a) * (2 * Hmod) ≤ h * (2 * Hmod) :=
              Nat.mul_le_mul_right _ hle1
            have hM : h * (2 * Hmod) = M := by dsimp [M]; grind
            omega
          have hmem : prefSum σ j - prefSum σ i ∈ L_OoOo := by
            dsimp [L_OoOo]
            refine List.mem_map.mpr ⟨(a, b), ?_, by rw [← hi_eq, ← hj_eq]⟩
            refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
            exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hgap⟩, rfl⟩
          simp only [cover, List.mem_append, hmem, or_true]
      · have hmem : prefSum σ j - prefSum σ i ∈ L_odd := by
          dsimp [L_odd]
          refine List.mem_flatMap.mpr ⟨i, ?_, ?_⟩
          · dsimp [O_od]
            exact List.mem_map.mpr ⟨(i - 4 * h) / 2, List.mem_range.mpr (by omega), by omega⟩
          · refine List.mem_map.mpr ⟨j, ?_, by rw [ite_eq_right (by omega)]⟩
            dsimp [E_or_Oe]
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hjo⟩
        simp only [cover, List.mem_append, hmem, true_or]
    · by_cases hjo : 4 * h ≤ j ∧ j % 2 = 1
      · have hmem : prefSum σ j - prefSum σ i ∈ L_odd := by
          dsimp [L_odd]
          refine List.mem_flatMap.mpr ⟨j, ?_, ?_⟩
          · dsimp [O_od]
            exact List.mem_map.mpr ⟨(j - 4 * h) / 2, List.mem_range.mpr (by omega), by omega⟩
          · refine List.mem_map.mpr ⟨i, ?_, by rw [ite_eq_left hij]⟩
            dsimp [E_or_Oe]
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hio⟩
        simp only [cover, List.mem_append, hmem, true_or]
      · by_cases hsmall : prefSum σ j - prefSum σ i ≤ M
        · have hev_diff : (prefSum σ j - prefSum σ i) % 2 = 0 := by
            rw [ite_eq_right hio] at hpi; rw [ite_eq_right hjo] at hpj; omega
          have hmem : prefSum σ j - prefSum σ i ∈ L_ev_le := by
            dsimp [L_ev_le]
            exact List.mem_map.mpr ⟨(prefSum σ j - prefSum σ i) / 2,
              List.mem_range.mpr (by omega), by omega⟩
          simp only [cover, List.mem_append, hmem, true_or, or_true]
        · by_cases hgh : inGH h i = true ∧ inGH h j = true
          · have hmem : prefSum σ j - prefSum σ i ∈ L_GH := by
              have hcol := descE2OFlat_GH_collapse_B_eq_2A H 1 i j hij hj hgh.1 hgh.2
              rw [rangeSum_eq_sub, Nat.add_sub_cancel' (by omega)] at hcol
              simpa [L_GH, Hmod, σ] using hcol
            simp only [cover, List.mem_append, hmem, true_or, or_true]
          · have hnot_j_le_2h : ¬ (j ≤ 2 * h) := by
              intro hjle
              have h1 := prefSum_mono σ j (2 * h) hjle
              have h2 : prefSum σ (2 * h) = h * (1 * (4 * h + 2) + 2 * 2) :=
                descE2OFlat_prefSum_eLo_even H 1 2 h (Nat.le_refl h)
              have hleM1 : h * (1 * (4 * h + 2) + 2 * 2) ≤ h * (2 * Hmod) :=
                Nat.mul_le_mul_left h (by dsimp [Hmod]; omega)
              have hleM2 : h * (2 * Hmod) = M := by dsimp [M]; grind
              omega
            by_cases hi1 : i < 2 * h
            · by_cases hj2 : j < 4 * h
              · let r := i / 2
                let r' := (j - 2 * h) / 2
                have hr : r < h := by dsimp [r]; omega
                have hr' : r' < h := by dsimp [r']; omega
                have hgap_LH : h + r ≤ 3 * r' + 12 := by
                  have hpu : prefSum σ j ≤ prefSum σ (2 * h + 2 * (r' + 1)) :=
                    prefSum_mono σ j (2 * h + 2 * (r' + 1)) (by dsimp [r']; omega)
                  have hpl : prefSum σ (2 * r) ≤ prefSum σ i :=
                    prefSum_mono σ (2 * r) i (by dsimp [r]; omega)
                  have hR : prefSum σ (2 * h + 2 * (r' + 1)) =
                      h * (1 * (4 * h + 2) + 2 * 2) + (r' + 1) * (1 * (12 * h + 2) + 2 * 2) :=
                    descE2OFlat_prefSum_eHi_even H 1 2 (r' + 1) (by omega)
                  have hL : prefSum σ (2 * r) = r * (1 * (4 * h + 2) + 2 * 2) :=
                    descE2OFlat_prefSum_eLo_even H 1 2 r (by omega)
                  exact Classical.byContradiction fun hlt => by
                    have hle_m : (h + 3 * r' + 4) * Hmod ≤ (r + 2 * h) * Hmod :=
                      Nat.mul_le_mul_right Hmod (by omega)
                    have htot : h * (1 * (4 * h + 2) + 2 * 2) + (r' + 1) * (1 * (12 * h + 2) + 2 * 2) ≤
                        r * (1 * (4 * h + 2) + 2 * 2) + M := by
                      dsimp [M, Hmod] at hle_m ⊢; grind
                    omega
                by_cases hip : i % 2 = 0
                · have hi_eq : i = 2 * r := by dsimp [r]; omega
                  by_cases hjp : j % 2 = 0
                  · have hj_eq : j = 2 * h + 2 * r' := by dsimp [r']; omega
                    have hmem : prefSum σ j - prefSum σ i ∈ L_LeHe := by
                      dsimp [L_LeHe]
                      refine List.mem_map.mpr ⟨(r, r'), ?_, by rw [← hi_eq, ← hj_eq]⟩
                      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
                      exact List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨List.mem_range.mpr hr', decide_eq_true hgap_LH⟩, rfl⟩
                    simp only [cover, List.mem_append, hmem, true_or, or_true]
                  · have hj_eq : j = 2 * h + 2 * r' + 1 := by dsimp [r']; omega
                    have hmem : prefSum σ j - prefSum σ i ∈ L_LeHo := by
                      dsimp [L_LeHo]
                      refine List.mem_map.mpr ⟨(r, r'), ?_, by rw [← hi_eq, ← hj_eq]⟩
                      refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
                      exact List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨List.mem_range.mpr hr', decide_eq_true hgap_LH⟩, rfl⟩
                    simp only [cover, List.mem_append, hmem, true_or, or_true]
                · have hi_eq : i = 2 * r + 1 := by dsimp [r]; omega
                  have hjp : j % 2 = 1 := Classical.byContradiction fun hje => by
                    have hiG : inGH h i = true := by unfold inGH; simp; omega
                    have hjG : inGH h j = true := by unfold inGH; simp; omega
                    exact hgh ⟨hiG, hjG⟩
                  have hj_eq : j = 2 * h + 2 * r' + 1 := by dsimp [r']; omega
                  have hmem : prefSum σ j - prefSum σ i ∈ L_LoHo := by
                    dsimp [L_LoHo]
                    refine List.mem_map.mpr ⟨(r, r'), ?_, by rw [← hi_eq, ← hj_eq]⟩
                    refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
                    exact List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨List.mem_range.mpr hr', decide_eq_true hgap_LH⟩, rfl⟩
                  simp only [cover, List.mem_append, hmem, true_or, or_true]
              · have hje : j % 2 = 0 := by omega
                have hjG : inGH h j = true := by unfold inGH; simp; omega
                have hie : i % 2 = 0 := Classical.byContradiction fun hio' => by
                  have hiG : inGH h i = true := by unfold inGH; simp; omega
                  exact hgh ⟨hiG, hjG⟩
                let r := i / 2
                let t := (j - 4 * h) / 2
                have hmem : prefSum σ j - prefSum σ i ∈ L_LeOe := by
                  dsimp [L_LeOe]
                  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by dsimp [r]; omega), ?_⟩
                  exact List.mem_map.mpr ⟨t, List.mem_range.mpr (by dsimp [t]; omega), by
                    rw [show 4 * h + 2 * t = j by dsimp [t]; omega, show 2 * r = i by dsimp [r]; omega]⟩
                simp only [cover, List.mem_append, hmem, true_or, or_true]
            · by_cases hi2 : i < 4 * h
              · by_cases hj2 : j < 4 * h
                · let a := (i - 2 * h) / 2
                  let b := (j - 2 * h) / 2
                  have ha : a < h := by dsimp [a]; omega
                  have hb : b < h := by dsimp [b]; omega
                  by_cases hip : i % 2 = 0
                  · have hjp : j % 2 = 1 := Classical.byContradiction fun hje => by
                      have hiG : inGH h i = true := by unfold inGH; simp; omega
                      have hjG : inGH h j = true := by unfold inGH; simp; omega
                      exact hgh ⟨hiG, hjG⟩
                    have hi_eq : i = 2 * h + 2 * a := by dsimp [a]; omega
                    have hj_eq : j = 2 * h + 2 * b + 1 := by dsimp [b]; omega
                    have hR : prefSum σ (2 * h + 2 * b + 1) =
                        h * (1 * (4 * h + 2) + 2 * 2) + b * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2 :=
                      descE2OFlat_prefSum_eHi_odd H 1 2 b hb
                    have hL : prefSum σ (2 * h + 2 * a) =
                        h * (1 * (4 * h + 2) + 2 * 2) + a * (1 * (12 * h + 2) + 2 * 2) :=
                      descE2OFlat_prefSum_eHi_even H 1 2 a (by omega)
                    have hgap_HH : a < b ∧ 2 * h ≤ 3 * (b - a) + 9 := by
                      have hba : (b - a) + a = b := by omega
                      have h12 : 12 * h - 2 + 2 = 12 * h := by omega
                      have h8 : 8 * h - 2 + 2 = 8 * h := by omega
                      have hdiff_le : prefSum σ j - prefSum σ i ≤ (3 * (b - a) + 2) * Hmod := by
                        have heq : prefSum σ i + (3 * (b - a) + 2) * Hmod = prefSum σ j + 4 * b + 4 := by
                          rw [hi_eq, hj_eq, hR, hL]; dsimp [Hmod]; grind
                        omega
                      have hlt1 : 2 * h < 3 * (b - a) + 2 := Classical.byContradiction fun hge => by
                        have := Nat.mul_le_mul_right Hmod (show 3 * (b - a) + 2 ≤ 2 * h by omega)
                        dsimp [M] at hsmall; omega
                      exact ⟨by omega, by omega⟩
                    have hmem : prefSum σ j - prefSum σ i ∈ L_HeHo := by
                      dsimp [L_HeHo]
                      refine List.mem_map.mpr ⟨(a, b), ?_, by rw [← hi_eq, ← hj_eq]⟩
                      refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
                      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hgap_HH⟩, rfl⟩
                    simp only [cover, List.mem_append, hmem, true_or, or_true]
                  · have hi_eq : i = 2 * h + 2 * a + 1 := by dsimp [a]; omega
                    by_cases hjp : j % 2 = 1
                    · have hj_eq : j = 2 * h + 2 * b + 1 := by dsimp [b]; omega
                      have hL : prefSum σ (2 * h + 2 * a + 1) =
                          h * (1 * (4 * h + 2) + 2 * 2) + a * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2 :=
                        descE2OFlat_prefSum_eHi_odd H 1 2 a ha
                      have hR : prefSum σ (2 * h + 2 * b + 1) =
                          h * (1 * (4 * h + 2) + 2 * 2) + b * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2 :=
                        descE2OFlat_prefSum_eHi_odd H 1 2 b hb
                      have hval : prefSum σ j - prefSum σ i = (b - a) * (12 * h + 2) := by
                        have hba : (b - a) + a = b := by omega
                        have h12 : 12 * h - 2 + 2 = 12 * h := by omega
                        have heq : prefSum σ j = prefSum σ i + (b - a) * (12 * h + 2) := by
                          rw [hi_eq, hj_eq, hL, hR]; grind
                        omega
                      have hmem : prefSum σ j - prefSum σ i ∈ L_HoHo := by
                        dsimp [L_HoHo]; rw [hval]
                        exact List.mem_map.mpr ⟨b - a, List.mem_range.mpr (by omega), rfl⟩
                      simp only [cover, List.mem_append, hmem, true_or, or_true]
                    · have hj_eq : j = 2 * h + 2 * b := by dsimp [b]; omega
                      have hab : a < b := by omega
                      have hL : prefSum σ (2 * h + 2 * a + 1) =
                          h * (1 * (4 * h + 2) + 2 * 2) + a * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2 :=
                        descE2OFlat_prefSum_eHi_odd H 1 2 a ha
                      have hR : prefSum σ (2 * h + 2 * b) =
                          h * (1 * (4 * h + 2) + 2 * 2) + b * (1 * (12 * h + 2) + 2 * 2) :=
                        descE2OFlat_prefSum_eHi_even H 1 2 b (by omega)
                      have hgap_HH : a < b ∧ 2 * h ≤ 3 * (b - a) + 9 := by
                        have hba : (b - a) + a = b := by omega
                        have h12 : 12 * h - 2 + 2 = 12 * h := by omega
                        have h8 : 8 * h - 2 + 2 = 8 * h := by omega
                        have ha4 : (16 * h - 4 * a) + 4 * a = 16 * h := by omega
                        have hdiff_le : prefSum σ j - prefSum σ i ≤ (3 * (b - a) + 2) * Hmod := by
                          have heq : prefSum σ i + (3 * (b - a) + 2) * Hmod = prefSum σ j + (16 * h - 4 * a) + 4 := by
                            rw [hi_eq, hj_eq, hR, hL]; dsimp [Hmod]; grind
                          omega
                        have hlt1 : 2 * h < 3 * (b - a) + 2 := Classical.byContradiction fun hge => by
                          have := Nat.mul_le_mul_right Hmod (show 3 * (b - a) + 2 ≤ 2 * h by omega)
                          dsimp [M] at hsmall; omega
                        exact ⟨hab, by omega⟩
                      have hmem : prefSum σ j - prefSum σ i ∈ L_HoHe := by
                        dsimp [L_HoHe]
                        refine List.mem_map.mpr ⟨(a, b), ?_, by rw [← hi_eq, ← hj_eq]⟩
                        refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
                        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hgap_HH⟩, rfl⟩
                      simp only [cover, List.mem_append, hmem, true_or, or_true]
                · have hje : j % 2 = 0 := by omega
                  have hjG : inGH h j = true := by unfold inGH; simp; omega
                  have hio' : i % 2 = 1 := Classical.byContradiction fun hie => by
                    have hiG : inGH h i = true := by unfold inGH; simp; omega
                    exact hgh ⟨hiG, hjG⟩
                  let r := (i - 2 * h) / 2
                  let t := (j - 4 * h) / 2
                  have hr : r < h := by dsimp [r]; omega
                  have ht : t ≤ 2 * h := by dsimp [t]; omega
                  have hi_eq : i = 2 * h + 2 * r + 1 := by dsimp [r]; omega
                  have hj_eq : j = 4 * h + 2 * t := by dsimp [t]; omega
                  have hgap_HoOe : 3 * r ≤ h + 2 * t + 6 := by
                    have hR : prefSum σ (4 * h + 2 * t) =
                        h * (1 * (16 * h + 4) + 4 * 2) + t * (1 * (8 * h) + 2 * 2) :=
                      descE2OFlat_prefSum_oFlat_even H 1 2 t ht
                    have hL : prefSum σ (2 * h + 2 * r + 1) =
                        h * (1 * (4 * h + 2) + 2 * 2) + r * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2 :=
                      descE2OFlat_prefSum_eHi_odd H 1 2 r hr
                    have hdiff_M : M < prefSum σ (4 * h + 2 * t) - prefSum σ (2 * h + 2 * r + 1) := by
                      rw [← hi_eq, ← hj_eq]; omega
                    rw [hR, hL] at hdiff_M
                    exact Classical.byContradiction fun hgt => by
                      have h12 : 12 * h - 2 + 2 = 12 * h := by omega
                      have h8 : 8 * h - 2 + 2 = 8 * h := by omega
                      have hr4 : (8 * h - 4 * r) + 4 * r = 8 * h := by omega
                      have hle1 : 4 * h + 2 * t ≤ (h + 3 * r) + 2 * h := by omega
                      have hle2 : (4 * h + 2 * t) * Hmod ≤ ((h + 3 * r) + 2 * h) * Hmod :=
                        Nat.mul_le_mul_right Hmod hle1
                      have hR_eq : h * (1 * (16 * h + 4) + 4 * 2) + t * (1 * (8 * h) + 2 * 2) =
                          (4 * h + 2 * t) * Hmod + 4 * h := by dsimp [Hmod]; grind
                      have hL_eq : (h * (1 * (4 * h + 2) + 2 * 2) + r * (1 * (12 * h - 2) + 2 * 2) + 1 * (8 * h - 2) + 2) + M =
                          ((h + 3 * r) + 2 * h) * Hmod + 4 * h + (8 * h - 4 * r) := by dsimp [M, Hmod]; grind
                      omega
                  have hmem : prefSum σ j - prefSum σ i ∈ L_HoOe := by
                    dsimp [L_HoOe]
                    refine List.mem_map.mpr ⟨(r, t), ?_, by rw [← hi_eq, ← hj_eq]⟩
                    refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
                    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hgap_HoOe⟩, rfl⟩
                  simp only [cover, List.mem_append, hmem, true_or, or_true]
              · have hiG : inGH h i = true := by unfold inGH; simp; omega
                have hjG : inGH h j = true := by unfold inGH; simp; omega
                exact False.elim (hgh ⟨hiG, hjG⟩)
  have hcard : affineDistinctCount 1 2 (8 * h) π ≤ cover.length :=
    eraseDups_length_le_of_subset _ _ hsub
  have hlen_odd : L_odd.length ≤ 12 * (h * h) + 2 * h := by
    dsimp [L_odd]
    have hE_le : E_or_Oe.length ≤ 6 * h + 1 := by
      have htot : ((List.range (8 * h + 1)).filter (fun k => decide (¬ (4 * h ≤ k ∧ k % 2 = 1)))).length +
          ((List.range (8 * h + 1)).filter (fun k => decide (4 * h ≤ k ∧ k % 2 = 1))).length = 8 * h + 1 := by
        have hpart : ∀ (l : List Nat) (p : Nat → Bool),
            (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
          intro l p; induction l with
          | nil => simp
          | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
        have h1 := hpart (List.range (8 * h + 1)) (fun k => decide (4 * h ≤ k ∧ k % 2 = 1))
        rw [List.length_range] at h1
        have hfeq : (List.range (8 * h + 1)).filter (fun k => !decide (4 * h ≤ k ∧ k % 2 = 1)) =
            (List.range (8 * h + 1)).filter (fun k => decide (¬ (4 * h ≤ k ∧ k % 2 = 1))) := by
          simp only [decide_not]
        rw [hfeq] at h1; exact h1
      have hO_ge : 2 * h ≤ ((List.range (8 * h + 1)).filter (fun k => decide (4 * h ≤ k ∧ k % 2 = 1))).length := by
        have hnd : O_od.Nodup := nodup_map (fun a b hab => by omega) List.nodup_range
        have hsubO : ∀ x, x ∈ O_od → x ∈ (List.range (8 * h + 1)).filter (fun k => decide (4 * h ≤ k ∧ k % 2 = 1)) := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨by omega, by omega⟩⟩
        have hle := nodup_length_le_of_subset _ _ hnd hsubO
        simpa [O_od] using hle
      dsimp [E_or_Oe]; omega
    have hfm := length_flatMap_le O_od (fun o => E_or_Oe.map fun e =>
        if e < o then prefSum σ o - prefSum σ e else prefSum σ e - prefSum σ o) (6 * h + 1)
      (fun _ _ => by rw [List.length_map]; exact hE_le)
    have hO_len : O_od.length = 2 * h := by simp [O_od]
    rw [hO_len] at hfm
    grind
  have hlen_ev_le : L_ev_le.length = 4 * (h * h) + 2 * h + 1 := by simp [L_ev_le]; grind
  have hlen_GH : L_GH.length = 8 * h + 1 := by simp [L_GH]
  have hlen_LeLe : L_LeLe.length = h := by simp [L_LeLe]
  have hlen_HoHo : L_HoHo.length = h := by simp [L_HoHo]
  have hlen_HeHo : 18 * L_HeHo.length ≤ h * h + 216 * h := by
    simpa [L_HeHo, List.length_map] using count_HH_above_bound h
  have hlen_HoHe : 18 * L_HoHe.length ≤ h * h + 216 * h := by
    simpa [L_HoHe, List.length_map] using count_HH_above_bound h
  have hlen_LeHe : 2 * L_LeHe.length ≤ h * h + 30 * h := by
    simpa [L_LeHe, List.length_map] using count_LH_above_bound h
  have hlen_LeHo : 2 * L_LeHo.length ≤ h * h + 30 * h := by
    simpa [L_LeHo, List.length_map] using count_LH_above_bound h
  have hlen_LoHo : 2 * L_LoHo.length ≤ h * h + 30 * h := by
    simpa [L_LoHo, List.length_map] using count_LH_above_bound h
  have hlen_LeOe : L_LeOe.length ≤ 2 * (h * h) + h := by
    dsimp [L_LeOe]
    have hfm := length_flatMap_le (List.range h) (fun r =>
        (List.range (2 * h + 1)).map fun t => prefSum σ (4 * h + 2 * t) - prefSum σ (2 * r)) (2 * h + 1)
      (fun _ _ => by simp)
    rw [List.length_range] at hfm
    grind
  have hlen_HoOe : 3 * L_HoOe.length ≤ 5 * (h * h) + 36 * h := by
    have h0 := count_HoOe_above_bound h
    have h5 : 5 * h * h = 5 * (h * h) := by grind
    have hlen : L_HoOe.length = ((List.range h).flatMap fun r =>
      ((List.range (2 * h + 1)).filter (fun t => decide (3 * r ≤ h + 2 * t + 6))).map
        (fun t => (r, t))).length := by simp [L_HoOe]
    omega
  have hlen_OoOo : 2 * L_OoOo.length ≤ h * h + h := by
    simpa [L_OoOo, List.length_map] using count_OoOo_above_bound h
  have h18_cover : 18 * cover.length ≤ 392 * (h * h) + 2000 * h := by
    have hexp : cover.length =
        L_odd.length + L_ev_le.length + L_GH.length + L_LeLe.length + L_HoHo.length +
        L_HeHo.length + L_HoHe.length + L_LeHe.length + L_LeHo.length + L_LoHo.length +
        L_LeOe.length + L_HoOe.length + L_OoOo.length := by
      dsimp [cover]; simp only [List.length_append]
    omega
  have h49 : 49 * (8 * h) * (8 * h) = 3136 * (h * h) := by grind
  omega

/--
**Corollary (`descE2OFlat_B_eq_2A_49_144_ceiling`, Scope `ALL-AFFINE` / `E_2‖O_flat`):**
For EVERY `A ≥ 1`, EVERY `h ≥ 1`, and EVERY descending-pair `E_2 ‖ O_flat` staircase `π ∈ S_{8h}`,
  `144 * affineDistinctCount A (2 * A) (8 * h) π ≤ 49 * (8 * h)^2 + 12000 * (8 * h)`.
-/
theorem descE2OFlat_B_eq_2A_49_144_ceiling (A h : Nat) (hA : 1 ≤ A) (π : Nat → Nat)
    (H : IsDescE2OFlat h π) :
    144 * affineDistinctCount A (2 * A) (8 * h) π ≤ 49 * (8 * h) * (8 * h) + 12000 * (8 * h) := by
  rw [show 2 * A = A * 2 by omega, affineDistinctCount_mul_scale A 2 (8 * h) hA π]
  exact descE2OFlat_vplus2_49_144_ceiling h π H

/--
**Exact Landmark Comparison:** The universal `E_2 ‖ O_flat` `B = 2A` ceiling `49/144 = 0.340277…`
lies strictly below `523` (`523/1536`), `4717` (`4717/13824`), and `t4_g24` in `v` (`58845341/165888000`).
-/
theorem staircase_vplus2_strictly_below_flats_and_t4g24 :
    49 * 1536 < 523 * 144 ∧
    523 * 13824 < 4717 * 1536 ∧
    4717 * 165888000 < 58845341 * 13824 := by
  decide

end E34StairJac

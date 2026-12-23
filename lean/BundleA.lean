import OEUpper
import DigitAdditiveDefect

/-!
# Bundle A — Four Classic Elementary Structural Theorems in Core Lean 4

Init-only Core Lean 4 (`v4.37.0`), zero Mathlib, zero `Real`, zero `AnalyticBridge`,
zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`.

Contents:
- **Section 1 (`METH-41 ✓`):** Exact planar difference-set blow-up identity
  `|(vX + C) - (vX + C)|_+ = v · |X - X|_+ + (v - 1)/2`, exact `3/8` attainment without
  distinct gaps (`X = {0, 1}`, `2 · S = 3v - 1`), and certified Singer examples `v = 7, 13, 21, 31`.
- **Section 2 (`FAM-41 ✓`):** Exact identity-permutation run-sum characterization
  `R(n) = {d · e : d odd, e ≥ 1, d + 2e ≤ 2n + 1}`, multiplication-table inclusions
  `D(⌊2n/3⌋) ≤ S(id_n) ≤ A(2n)`, and exact Ford dyadic reduction
  `A(N) ≤ D(2^I · N) + A(⌊N / 2^(I+1)⌋)`.
- **Section 3 (`FAM-149 ✓`):** Colour-level proof of the `1/3` flat cap in `#34`
  (exact `FAM-149` cutoff formula `2S ≤ 2m + 2(J+1)(C-1) + 3(m-J)(m-1-J)` for every `J ≤ m`,
  exact `1/3` cap for `C = 2m + 1`, direct sharpening of `CNT-18`'s `pair_sum_n_zero_defect`
  from `3/8` to `1/3`, and odd-problem parity separation between element and difference runs).
- **Section 4 (`BND-16 ✓` & `FAM-39 ✓`):** Universal constant-`L`-block-sum cap
  `2S + m(m - 1) ≤ (Lm)(Lm + 1)` (`1/2 - 1/(2L²)`), and exact odd-problem Welch-pair
  count `2 · S_odd(2(p - 1)) = 3(p - 1)p` (`3n²/8 + 3n/4`) for every odd prime `p` and
  primitive root `g` mod `p` (via the Costas property of `g^k mod p`), plus all-`n` prefix
  extension and certified prime witnesses.
-/

set_option autoImplicit false

namespace E34BundleA

open E34OE E34DigitAdditiveDefect

/-! ## Common Pure-Init List & Arithmetic Helpers -/

private theorem mem_range'_iff (s len x : Nat) :
    x ∈ List.range' s len ↔ s ≤ x ∧ x < s + len := by
  induction len generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    simp only [List.range', List.mem_cons]
    rw [ih (s + 1)]
    omega

private theorem range'_nodup (s len : Nat) : (List.range' s len).Nodup := by
  induction len generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    simp only [List.range', List.nodup_cons]
    refine ⟨?_, ih (s + 1)⟩
    intro hmem
    have := (mem_range'_iff (s + 1) k s).mp hmem
    omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
    have hp := List.perm_cons_erase ha_in
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hx2 : x ∈ l2 := hsub x (List.Mem.tail _ hx)
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact (List.mem_cons.mp (hp.subset hx2)).resolve_left hne
    have hle := ih (l2.erase a) hnd_t hsub_t
    have hlen := hp.length_eq
    simp only [List.length_cons] at hlen ⊢
    omega

private theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset l1 l2 h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset l2 l1 h2 (fun x hx => (hiff x).mpr hx))

private theorem nodup_map_inj {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_t (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have heq := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
    exact ha_not (heq ▸ hb)

private theorem nodup_append_disj {α : Type} (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd_t (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1' | h2'
    · exact ha_not h1'
    · exact hdisj a (List.Mem.head _) h2'

private theorem nodup_flatMap_disj {α β : Type} (l : List α) (f : α → List β)
    (hnd : l.Nodup)
    (hinner : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    apply nodup_append_disj
    · exact hinner a (List.Mem.head _)
    · exact ih hnd_t
        (fun b hb => hinner b (List.Mem.tail _ hb))
        (fun b hb c hc hbc => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc) hbc)
    · intro x hx hmem
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hmem
      have hne : a ≠ b := fun heq => ha_not (heq ▸ hb)
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hne x hx hxb

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hlen : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hlen a (List.Mem.head _), ih (fun b hb => hlen b (List.Mem.tail _ hb)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih ht
    · exact List.nodup_cons.mpr ⟨fun h => ha (List.mem_filter.mp h).1, ih ht⟩

private theorem mem_eraseDups_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ l.eraseDups ↔ x ∈ l :=
  List.mem_eraseDups

private theorem eraseDups_nodup {α : Type} [DecidableEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := eraseDups_nodup (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem eraseDups_length_le_of_subset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.eraseDups.length ≤ l2.eraseDups.length :=
  nodup_length_le_of_subset l1.eraseDups l2.eraseDups (eraseDups_nodup l1)
    (fun x hx => (mem_eraseDups_iff l2 x).mpr (hsub x ((mem_eraseDups_iff l1 x).mp hx)))

private theorem eraseDups_length_le_list {α : Type} [DecidableEq α] (l : List α) :
    l.eraseDups.length ≤ l.length :=
  nodup_length_le_of_subset l.eraseDups l (eraseDups_nodup l)
    (fun x hx => (mem_eraseDups_iff l x).mp hx)

private theorem eraseDups_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) :
    (l.map f).eraseDups.length ≤ l.eraseDups.length := by
  have hsub : ∀ y ∈ (l.map f).eraseDups, y ∈ l.eraseDups.map f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_eraseDups_iff (l.map f) y).mp hy)
    exact List.mem_map.mpr ⟨x, (mem_eraseDups_iff l x).mpr hx, rfl⟩
  have hle := nodup_length_le_of_subset (l.map f).eraseDups (l.eraseDups.map f)
    (eraseDups_nodup _) hsub
  rwa [List.length_map] at hle

private theorem eraseDups_length_le_union {α : Type} [DecidableEq α]
    (l a b : List α) (hcov : ∀ x ∈ l, x ∈ a ∨ x ∈ b) :
    l.eraseDups.length ≤ a.eraseDups.length + b.eraseDups.length := by
  have hsub : ∀ x ∈ l.eraseDups, x ∈ a.eraseDups ++ b.eraseDups := by
    intro x hx
    rcases hcov x ((mem_eraseDups_iff l x).mp hx) with ha | hb
    · exact List.mem_append_left _ ((mem_eraseDups_iff a x).mpr ha)
    · exact List.mem_append_right _ ((mem_eraseDups_iff b x).mpr hb)
  have hle := nodup_length_le_of_subset l.eraseDups (a.eraseDups ++ b.eraseDups)
    (eraseDups_nodup l) hsub
  rwa [List.length_append] at hle

private theorem nodup_length_le_eraseDups {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.eraseDups.length :=
  nodup_length_le_of_subset l1 l2.eraseDups hnd
    (fun x hx => (mem_eraseDups_iff l2 x).mpr (hsub x hx))

private theorem sum_range_len (m : Nat) :
    2 * ((List.range m).map (fun i => i + 1)).sum = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_add, ih]
    rw [Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) k]
    omega

private theorem range_eq_range' (t : Nat) : List.range t = List.range' 0 t := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem sum_desc_range (k : Nat) :
    2 * ((List.range k).map (fun i => k - i)).sum = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have hfn : ((fun i => r + 1 - i) ∘ Nat.succ) = (fun i => r - i) := by
      funext i; dsimp; omega
    rw [hfn, Nat.sub_zero, Nat.mul_add, ih]
    rw [Nat.mul_add (r + 1) r 2, Nat.mul_comm (r + 1) r]
    omega

private theorem surj_of_inj_range (m : Nat) (f : Nat → Nat)
    (hbnd : ∀ k < m, 1 ≤ f k ∧ f k ≤ m)
    (hinj : ∀ a b, a < m → b < m → f a = f b → a = b) :
    ∀ y, 1 ≤ y → y ≤ m → ∃ k < m, f k = y := by
  intro y hy1 hym
  by_cases hmem : y ∈ (List.range m).map f
  · obtain ⟨k, hk, hfk⟩ := List.mem_map.mp hmem
    exact ⟨k, List.mem_range.mp hk, hfk⟩
  · exfalso
    have hnd : ((List.range m).map f).Nodup :=
      nodup_map_inj f (List.range m) List.nodup_range (fun a ha b hb hfab =>
        hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb) hfab)
    have hy_in : y ∈ List.range' 1 m := (mem_range'_iff 1 m y).mpr (by omega)
    have hsub : ∀ x ∈ (List.range m).map f, x ∈ (List.range' 1 m).erase y := by
      intro x hx
      have hne : x ≠ y := fun hxy => hmem (hxy ▸ hx)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have ⟨h1, h2⟩ := hbnd k (List.mem_range.mp hk)
      have hx_in : f k ∈ List.range' 1 m := (mem_range'_iff 1 m (f k)).mpr (by omega)
      exact (List.mem_erase_of_ne hne).mpr hx_in
    have hle := nodup_length_le_of_subset ((List.range m).map f)
      ((List.range' 1 m).erase y) hnd hsub
    rw [List.length_map, List.length_range, List.length_erase_of_mem hy_in,
        List.length_range'] at hle
    omega

private theorem mem_allConsecSums_iff (n : Nat) (v : Nat → Nat) (s : Nat) :
    s ∈ allConsecSums n v ↔ ∃ i len, 1 ≤ len ∧ i + len ≤ n ∧ rangeSum v i len = s := by
  unfold allConsecSums segSum
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
    have hi_lt : i < n := List.mem_range.mp hi
    obtain ⟨d, hd, hs⟩ := List.mem_map.mp hm
    have hd_lt : d < n - i := List.mem_range.mp hd
    rw [show i + d + 1 - i = d + 1 from by omega] at hs
    exact ⟨i, d + 1, by omega, by omega, hs⟩
  · rintro ⟨i, len, hlen1, hile, hs⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_map.mpr
    refine ⟨len - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show i + (len - 1) + 1 - i = len from by omega]
    exact hs

private theorem rangeSum_split (v : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    rangeSum v 0 a + rangeSum v a (b - a) = rangeSum v 0 b := by
  have h := rangeSum_add v 0 a (b - a)
  rw [Nat.zero_add, Nat.add_sub_cancel' hab] at h
  exact h.symm

private theorem rangeSum_eq_sub (v : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    rangeSum v a (b - a) = rangeSum v 0 b - rangeSum v 0 a := by
  have h := rangeSum_split v a b hab
  omega

private theorem rangeSum_mono_prefix (v : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    rangeSum v 0 a ≤ rangeSum v 0 b := by
  have h := rangeSum_split v a b hab
  omega

/-! ============================================================================
    SECTION 1: `METH-41 ✓` — Exact Planar Difference-Set Blow-Up & 3/8 Attainment
    ============================================================================ -/

/-- A planar difference set modulo `v` written in `[0, v)`: every non-zero residue
    `ρ ∈ {1, …, v - 1}` has a UNIQUE ordered pair `(c1, c2) ∈ C × C` with
    `(c1 + v - c2) % v = ρ`. -/
def IsPlanarDiffSet (v : Nat) (C : List Nat) : Prop :=
  2 ≤ v ∧
  C.Nodup ∧
  (∀ c ∈ C, c < v) ∧
  (∀ ρ, 1 ≤ ρ → ρ < v →
    (∃ c1 ∈ C, ∃ c2 ∈ C, (c1 + v - c2) % v = ρ) ∧
    (∀ c1 ∈ C, ∀ c2 ∈ C, ∀ d1 ∈ C, ∀ d2 ∈ C,
      (c1 + v - c2) % v = ρ → (d1 + v - d2) % v = ρ → c1 = d1 ∧ c2 = d2))

/-- Decidable check for concrete planar difference sets. -/
def checkPlanarDiffSet (v : Nat) (C : List Nat) : Bool :=
  decide (2 ≤ v) &&
  decide C.Nodup &&
  C.all (fun c => decide (c < v)) &&
  (List.range' 1 (v - 1)).all (fun ρ =>
    let hits := C.flatMap (fun c1 => C.filterMap (fun c2 =>
      if (c1 + v - c2) % v == ρ then some (c1, c2) else none))
    decide (hits.length = 1))

theorem checkPlanarDiffSet_sound (v : Nat) (C : List Nat)
    (h : checkPlanarDiffSet v C = true) : IsPlanarDiffSet v C := by
  unfold checkPlanarDiffSet at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hv, hnd⟩, hlt⟩, hhits⟩
  refine ⟨hv, hnd, hlt, ?_⟩
  intro ρ hρ1 hρv
  have hρ_mem : ρ ∈ List.range' 1 (v - 1) := (mem_range'_iff 1 (v - 1) ρ).mpr ⟨hρ1, by omega⟩
  have hlen1 := hhits ρ hρ_mem
  let hits := C.flatMap (fun c1 => C.filterMap (fun c2 =>
    if (c1 + v - c2) % v == ρ then some (c1, c2) else none))
  change hits.length = 1 at hlen1
  have hmem_hits : ∀ p : Nat × Nat, p ∈ hits ↔ p.1 ∈ C ∧ p.2 ∈ C ∧ (p.1 + v - p.2) % v = ρ := by
    intro ⟨a, b⟩
    simp only [hits, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨c1, hc1, c2, hc2, hopt⟩
      by_cases heq : (c1 + v - c2) % v = ρ
      · simp [heq] at hopt
        rcases hopt with ⟨rfl, rfl⟩
        exact ⟨hc1, hc2, heq⟩
      · simp [heq] at hopt
    · rintro ⟨ha, hb, hmod⟩
      refine ⟨a, ha, b, hb, ?_⟩
      simp [hmod]
  cases hh : hits with
  | nil => rw [hh] at hlen1; simp at hlen1
  | cons p0 rest =>
    rw [hh] at hlen1
    have hrest : rest = [] := by simpa using hlen1
    subst hrest
    have hp0 := (hmem_hits p0).mp (by rw [hh]; exact List.Mem.head _)
    constructor
    · exact ⟨p0.1, hp0.1, p0.2, hp0.2.1, hp0.2.2⟩
    · intro c1 hc1 c2 hc2 d1 hd1 d2 hd2 h1 h2
      have hm1 : (c1, c2) ∈ [p0] := by rw [← hh]; exact (hmem_hits (c1, c2)).mpr ⟨hc1, hc2, h1⟩
      have hm2 : (d1, d2) ∈ [p0] := by rw [← hh]; exact (hmem_hits (d1, d2)).mpr ⟨hd1, hd2, h2⟩
      simp only [List.mem_singleton] at hm1 hm2
      have heq := hm1.trans hm2.symm
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Deduplicated list of all strictly positive differences `a - b > 0` of a finite integer list `A`. -/
def posDiffsInt (A : List Int) : List Int :=
  (A.flatMap (fun a => A.filterMap (fun b => if b < a then some (a - b) else none))).eraseDups

/-- Planar blow-up set `vX + C = {v·x + c : x ∈ X, c ∈ C}`. -/
def blowUpSet (v : Nat) (X : List Int) (C : List Nat) : List Int :=
  X.flatMap (fun x => C.map (fun (c : Nat) => (v : Int) * x + (c : Int)))

theorem mem_posDiffsInt_iff (A : List Int) (z : Int) :
    z ∈ posDiffsInt A ↔ 0 < z ∧ ∃ a ∈ A, ∃ b ∈ A, a - b = z := by
  unfold posDiffsInt
  rw [mem_eraseDups_iff, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    obtain ⟨b, hb, hopt⟩ := List.mem_filterMap.mp hm
    by_cases hlt : b < a
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hopt
      exact ⟨by omega, a, ha, b, hb, hopt⟩
    · simp only [hlt, ↓reduceIte, reduceCtorEq] at hopt
  · rintro ⟨hz, a, ha, b, hb, hab⟩
    refine ⟨a, ha, List.mem_filterMap.mpr ⟨b, hb, ?_⟩⟩
    have hlt : b < a := by omega
    simp only [hlt, ↓reduceIte, hab]

private theorem planar_mod_cases {v c1 c2 ρ : Nat}
    (hc1 : c1 < v) (hc2 : c2 < v) (hρ1 : 1 ≤ ρ) (_hρv : ρ < v)
    (hmod : (c1 + v - c2) % v = ρ) :
    (c2 < c1 ∧ c1 - c2 = ρ) ∨ (c1 < c2 ∧ c1 + v - c2 = ρ) := by
  by_cases hcmp : c2 < c1
  · left
    have hge : c1 + v - c2 = v + (c1 - c2) := by omega
    rw [hge, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
    exact ⟨hcmp, hmod⟩
  · by_cases heq : c1 = c2
    · subst heq
      have hge : c1 + v - c1 = v := by omega
      rw [hge, Nat.mod_self] at hmod
      omega
    · right
      have hlt : c1 < c2 := by omega
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact ⟨hlt, hmod⟩

private theorem planar_diff_set_odd_and_nonempty {v : Nat} {C : List Nat}
    (hP : IsPlanarDiffSet v C) :
    v % 2 = 1 ∧ 3 ≤ v ∧ C ≠ [] := by
  rcases hP with ⟨hv, _, hlt, huniq⟩
  have hodd : v % 2 = 1 := by
    by_cases hev : v % 2 = 0
    · let ρ := v / 2
      have hρ1 : 1 ≤ ρ := by omega
      have hρv : ρ < v := by omega
      obtain ⟨c1, hc1, c2, hc2, hmod⟩ := (huniq ρ hρ1 hρv).1
      have hc1lt := hlt c1 hc1
      have hc2lt := hlt c2 hc2
      have hmod_rev : (c2 + v - c1) % v = ρ := by
        rcases planar_mod_cases hc1lt hc2lt hρ1 hρv hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : c2 + v - c1 = ρ := by omega
          rw [this, Nat.mod_eq_of_lt hρv]
        · have : c2 + v - c1 = v + ρ := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hρv]
      have ⟨heq, _⟩ := (huniq ρ hρ1 hρv).2 c1 hc1 c2 hc2 c2 hc2 c1 hc1 hmod hmod_rev
      subst heq
      have : c1 + v - c1 = v := by omega
      rw [this, Nat.mod_self] at hmod; omega
    · omega
  have hv3 : 3 ≤ v := by omega
  obtain ⟨c1, hc1, _, _, _⟩ := (huniq 1 (by omega) (by omega)).1
  have hne : C ≠ [] := fun h0 => by rw [h0] at hc1; cases hc1
  exact ⟨hodd, hv3, hne⟩

/-- **Theorem 1.1 (`planar_blowup_exact`, `METH-41 ✓`):**
    For EVERY planar difference set `C` modulo `v` in `[0, v)` and EVERY nonempty finite
    set `X ⊂ ℤ`, the blow-up `vX + C` has **EXACTLY**
      `|(vX + C) - (vX + C)|_+ = v · |X - X|_+ + (v - 1)/2`
    distinct positive differences. -/
theorem planar_blowup_exact (v : Nat) (X : List Int) (C : List Nat)
    (hP : IsPlanarDiffSet v C) (hX : X ≠ []) :
    (posDiffsInt (blowUpSet v X C)).length =
      v * (posDiffsInt X).length + (v - 1) / 2 := by
  have ⟨hodd, hv3, hCne⟩ := planar_diff_set_odd_and_nonempty hP
  rcases hP with ⟨hv, _, hClt, huniq⟩
  obtain ⟨x0, hx0⟩ : ∃ x, x ∈ X := by
    cases X with
    | nil => exact absurd rfl hX
    | cons a _ => exact ⟨a, List.Mem.head _⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c ∈ C := by
    cases C with
    | nil => exact absurd rfl hCne
    | cons a _ => exact ⟨a, List.Mem.head _⟩
  let DX := posDiffsInt X
  have hDX_nd : DX.Nodup := eraseDups_nodup _
  have h0_not_DX : (0 : Int) ∉ DX := by
    intro h0; have := (mem_posDiffsInt_iff X 0).mp h0; omega
  let isPosRes (ρ : Nat) : Bool :=
    C.any (fun c1 => C.any (fun c2 => decide (c2 < c1 ∧ c1 - c2 = ρ)))
  let isNegRes (ρ : Nat) : Bool :=
    C.any (fun c1 => C.any (fun c2 => decide (c1 < c2 ∧ c1 + v - c2 = ρ)))
  let Rall := List.range' 1 (v - 1)
  let Rpos := Rall.filter isPosRes
  let Rneg := Rall.filter isNegRes
  have hpos_iff : ∀ ρ, 1 ≤ ρ → ρ < v →
      (isPosRes ρ = true ↔ ∃ c1 ∈ C, ∃ c2 ∈ C, c2 < c1 ∧ c1 - c2 = ρ) := by
    intro ρ _ _
    simp [isPosRes, List.any_eq_true]
  have hneg_iff : ∀ ρ, 1 ≤ ρ → ρ < v →
      (isNegRes ρ = true ↔ ∃ c1 ∈ C, ∃ c2 ∈ C, c1 < c2 ∧ c1 + v - c2 = ρ) := by
    intro ρ _ _
    simp [isNegRes, List.any_eq_true]
  -- Every ρ ∈ [1, v - 1] is in EXACTLY ONE of Rpos and Rneg, and ρ ↦ v - ρ swaps them!
  have hpart : ∀ ρ, 1 ≤ ρ → ρ < v →
      (isPosRes ρ = true ∨ isNegRes ρ = true) ∧
      ¬(isPosRes ρ = true ∧ isNegRes ρ = true) ∧
      (isPosRes ρ = true ↔ isNegRes (v - ρ) = true) := by
    intro ρ hρ1 hρv
    obtain ⟨c1, hc1, c2, hc2, hmod⟩ := (huniq ρ hρ1 hρv).1
    have hcases := planar_mod_cases (hClt c1 hc1) (hClt c2 hc2) hρ1 hρv hmod
    have hor : isPosRes ρ = true ∨ isNegRes ρ = true := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact (hpos_iff ρ hρ1 hρv).mpr ⟨c1, hc1, c2, hc2, h1, h2⟩
      · right; exact (hneg_iff ρ hρ1 hρv).mpr ⟨c1, hc1, c2, hc2, h1, h2⟩
    have hdisj : ¬(isPosRes ρ = true ∧ isNegRes ρ = true) := by
      rintro ⟨hp, hn⟩
      obtain ⟨a1, ha1, a2, ha2, ha_lt, ha_eq⟩ := (hpos_iff ρ hρ1 hρv).mp hp
      obtain ⟨b1, hb1, b2, hb2, hb_lt, hb_eq⟩ := (hneg_iff ρ hρ1 hρv).mp hn
      have hm1 : (a1 + v - a2) % v = ρ := by
        have : a1 + v - a2 = v + ρ := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hρv]
      have hm2 : (b1 + v - b2) % v = ρ := by
        rw [hb_eq, Nat.mod_eq_of_lt hρv]
      have ⟨h1, h2⟩ := (huniq ρ hρ1 hρv).2 a1 ha1 a2 ha2 b1 hb1 b2 hb2 hm1 hm2
      omega
    have hswap : isPosRes ρ = true ↔ isNegRes (v - ρ) = true := by
      rw [hpos_iff ρ hρ1 hρv, hneg_iff (v - ρ) (by omega) (by omega)]
      constructor
      · rintro ⟨a1, ha1, a2, ha2, hlt, heq⟩
        exact ⟨a2, ha2, a1, ha1, hlt, by omega⟩
      · rintro ⟨a1, ha1, a2, ha2, hlt, heq⟩
        exact ⟨a2, ha2, a1, ha1, hlt, by omega⟩
    exact ⟨hor, hdisj, hswap⟩
  have hRpos_nd : Rpos.Nodup := nodup_filter _ _ (range'_nodup 1 (v - 1))
  have hRneg_nd : Rneg.Nodup := nodup_filter _ _ (range'_nodup 1 (v - 1))
  have hR_disj : ∀ ρ ∈ Rpos, ρ ∉ Rneg := by
    intro ρ h1 h2
    have h1' := List.mem_filter.mp h1
    have h2' := List.mem_filter.mp h2
    have hρb := (mem_range'_iff 1 (v - 1) ρ).mp h1'.1
    exact (hpart ρ hρb.1 (by omega)).2.1 ⟨h1'.2, h2'.2⟩
  have hR_sum : Rpos.length + Rneg.length = v - 1 := by
    have heq := nodup_length_eq_of_iff (Rpos ++ Rneg) Rall
      (nodup_append_disj Rpos Rneg hRpos_nd hRneg_nd hR_disj)
      (range'_nodup 1 (v - 1))
      (fun ρ => by
        rw [List.mem_append, List.mem_filter, List.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hρb := (mem_range'_iff 1 (v - 1) ρ).mp h
          rcases (hpart ρ hρb.1 (by omega)).1 with hp | hn
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hn⟩)
    rw [List.length_append, List.length_range'] at heq
    exact heq
  have hR_eq : Rpos.length = Rneg.length := by
    have hmap_nd : (Rpos.map (fun ρ => v - ρ)).Nodup := by
      apply nodup_map_inj _ _ hRpos_nd
      intro a ha b hb heq
      have hab := (mem_range'_iff 1 (v - 1) a).mp (List.mem_filter.mp ha).1
      have hbb := (mem_range'_iff 1 (v - 1) b).mp (List.mem_filter.mp hb).1
      omega
    have heq := nodup_length_eq_of_iff (Rpos.map (fun ρ => v - ρ)) Rneg hmap_nd hRneg_nd (fun y => by
      rw [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        have ⟨hρ_mem, hρ_p⟩ := List.mem_filter.mp hρ
        have hρb := (mem_range'_iff 1 (v - 1) ρ).mp hρ_mem
        exact ⟨(mem_range'_iff 1 (v - 1) (v - ρ)).mpr ⟨by omega, by omega⟩,
               (hpart ρ hρb.1 (by omega)).2.2.mp hρ_p⟩
      · rintro ⟨hy_mem, hy_n⟩
        have hyb := (mem_range'_iff 1 (v - 1) y).mp hy_mem
        have hsub : v - (v - y) = y := by omega
        refine ⟨v - y, List.mem_filter.mpr
          ⟨(mem_range'_iff 1 (v - 1) (v - y)).mpr ⟨by omega, by omega⟩,
           (hpart (v - y) (by omega) (by omega)).2.2.mpr (by rw [hsub]; exact hy_n)⟩, hsub⟩)
    rwa [List.length_map] at heq
  have hRpos_len : Rpos.length = (v - 1) / 2 := by omega
  have hRneg_len : Rneg.length = (v - 1) / 2 := by omega
  -- Explicit disjoint decomposition of `posDiffsInt (blowUpSet v X C)`!
  let L0 : List Int := DX.map (fun d => (v : Int) * d)
  let Lpos : List Int := Rpos.flatMap (fun (ρ : Nat) => ((0 : Int) :: DX).map (fun d => (v : Int) * d + (ρ : Int)))
  let Lneg : List Int := Rneg.flatMap (fun (ρ : Nat) => DX.map (fun d => (v : Int) * (d - 1) + (ρ : Int)))
  let target := L0 ++ Lpos ++ Lneg
  have hv_int_pos : (0 : Int) < (v : Int) := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hv)
  have hmod_lin : ∀ (q : Int) (ρ : Nat), ρ < v → ((v : Int) * q + (ρ : Int)) % (v : Int) = (ρ : Int) := by
    intro q ρ hρ
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg ρ) (Int.ofNat_lt.mpr hρ)]
  have hinj_lin : ∀ (q1 q2 : Int) (ρ : Nat),
      (v : Int) * q1 + (ρ : Int) = (v : Int) * q2 + (ρ : Int) → q1 = q2 := by
    intro q1 q2 ρ heq
    have hmul : (v : Int) * q1 = (v : Int) * q2 := by omega
    have hne : (v : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hne hmul
  have hL0_nd : L0.Nodup := nodup_map_inj _ _ hDX_nd (fun a _ b _ h => by
    have hne : (v : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hne h)
  have hLpos_nd : Lpos.Nodup := by
    apply nodup_flatMap_disj Rpos _ hRpos_nd
    · intro ρ _
      exact nodup_map_inj _ _ (List.nodup_cons.mpr ⟨h0_not_DX, hDX_nd⟩)
        (fun a _ b _ h => hinj_lin a b ρ h)
    · intro r1 hr1 r2 hr2 hne z hz1 hz2
      obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨d2, _, heq⟩ := List.mem_map.mp hz2
      have hr1b := (mem_range'_iff 1 (v - 1) r1).mp (List.mem_filter.mp hr1).1
      have hr2b := (mem_range'_iff 1 (v - 1) r2).mp (List.mem_filter.mp hr2).1
      have hm1 := hmod_lin d1 r1 (by omega)
      have hm2 := hmod_lin d2 r2 (by omega)
      rw [heq] at hm2
      have : (r1 : Int) = (r2 : Int) := hm1.symm.trans hm2
      exact hne (Int.ofNat.inj this)
  have hLneg_nd : Lneg.Nodup := by
    apply nodup_flatMap_disj Rneg _ hRneg_nd
    · intro ρ _
      exact nodup_map_inj _ _ hDX_nd (fun a _ b _ h => by
        have := hinj_lin (a - 1) (b - 1) ρ h; omega)
    · intro r1 hr1 r2 hr2 hne z hz1 hz2
      obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨d2, _, heq⟩ := List.mem_map.mp hz2
      have hr1b := (mem_range'_iff 1 (v - 1) r1).mp (List.mem_filter.mp hr1).1
      have hr2b := (mem_range'_iff 1 (v - 1) r2).mp (List.mem_filter.mp hr2).1
      have hm1 := hmod_lin (d1 - 1) r1 (by omega)
      have hm2 := hmod_lin (d2 - 1) r2 (by omega)
      rw [heq] at hm2
      have : (r1 : Int) = (r2 : Int) := hm1.symm.trans hm2
      exact hne (Int.ofNat.inj this)
  have htarget_nd : target.Nodup := by
    have h0_pos : ∀ z ∈ L0, z ∉ Lpos := by
      intro z hz0 hzp
      obtain ⟨d0, _, rfl⟩ := List.mem_map.mp hz0
      obtain ⟨ρ, hρ, hm⟩ := List.mem_flatMap.mp hzp
      obtain ⟨d1, _, heq⟩ := List.mem_map.mp hm
      have hρb := (mem_range'_iff 1 (v - 1) ρ).mp (List.mem_filter.mp hρ).1
      have hm1 : ((v : Int) * d0) % (v : Int) = 0 := Int.mul_emod_right (v : Int) d0
      have hm2 := hmod_lin d1 ρ (by omega)
      rw [heq, hm1] at hm2; omega
    have h0p_neg : ∀ z ∈ L0 ++ Lpos, z ∉ Lneg := by
      intro z hz hzn
      obtain ⟨ρn, hρn, hmn⟩ := List.mem_flatMap.mp hzn
      obtain ⟨dn, _, heqn⟩ := List.mem_map.mp hmn
      have hρnb := (mem_range'_iff 1 (v - 1) ρn).mp (List.mem_filter.mp hρn).1
      have hmod_n := hmod_lin (dn - 1) ρn (by omega)
      rw [heqn] at hmod_n
      rcases List.mem_append.mp hz with hz0 | hzp
      · obtain ⟨d0, _, rfl⟩ := List.mem_map.mp hz0
        have hm0 : ((v : Int) * d0) % (v : Int) = 0 := Int.mul_emod_right (v : Int) d0
        rw [hm0] at hmod_n; omega
      · obtain ⟨ρp, hρp, hmp⟩ := List.mem_flatMap.mp hzp
        obtain ⟨dp, _, heqp⟩ := List.mem_map.mp hmp
        have hρpb := (mem_range'_iff 1 (v - 1) ρp).mp (List.mem_filter.mp hρp).1
        have hmod_p := hmod_lin dp ρp (by omega)
        rw [heqp] at hmod_p
        have heq_r : ρp = ρn := Int.ofNat.inj (hmod_p.symm.trans hmod_n)
        exact hR_disj ρp hρp (heq_r ▸ hρn)
    exact nodup_append_disj (L0 ++ Lpos) Lneg
      (nodup_append_disj L0 Lpos hL0_nd hLpos_nd h0_pos) hLneg_nd h0p_neg
  -- Membership equivalence: `z ∈ target ↔ z ∈ posDiffsInt (blowUpSet v X C)`
  have hmem_blow : ∀ w, w ∈ blowUpSet v X C ↔ ∃ x ∈ X, ∃ c ∈ C, (v : Int) * x + (c : Int) = w := by
    intro w
    simp [blowUpSet]
  have hiff : ∀ z : Int, z ∈ posDiffsInt (blowUpSet v X C) ↔ z ∈ target := by
    intro z
    rw [mem_posDiffsInt_iff]
    constructor
    · rintro ⟨hz_pos, w1, hw1, w2, hw2, hw_eq⟩
      obtain ⟨x1, hx1, c1, hc1, rfl⟩ := (hmem_blow w1).mp hw1
      obtain ⟨x2, hx2, c2, hc2, rfl⟩ := (hmem_blow w2).mp hw2
      have hc1lt := hClt c1 hc1
      have hc2lt := hClt c2 hc2
      by_cases hceq : c1 = c2
      · subst hceq
        have hz_eq : z = (v : Int) * (x1 - x2) := by
          rw [Int.mul_sub]; omega
        have hd_pos : 0 < x1 - x2 := by
          have : (0 : Int) < (v : Int) * (x1 - x2) := hz_eq ▸ hz_pos
          by_cases hle : x1 - x2 ≤ 0
          · have : (v : Int) * (x1 - x2) ≤ (v : Int) * 0 := Int.mul_le_mul_of_nonneg_left hle (by omega)
            simp at this; omega
          · omega
        have hd_in : x1 - x2 ∈ DX := (mem_posDiffsInt_iff X _).mpr ⟨hd_pos, x1, hx1, x2, hx2, rfl⟩
        apply List.mem_append_left
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨x1 - x2, hd_in, hz_eq.symm⟩
      · by_cases hclt : c2 < c1
        · let ρ := c1 - c2
          have hρ1 : 1 ≤ ρ := by omega
          have hρv : ρ < v := by omega
          have hρ_pos : ρ ∈ Rpos := List.mem_filter.mpr
            ⟨(mem_range'_iff 1 (v - 1) ρ).mpr ⟨hρ1, by omega⟩,
             (hpos_iff ρ hρ1 hρv).mpr ⟨c1, hc1, c2, hc2, hclt, rfl⟩⟩
          have hz_eq : z = (v : Int) * (x1 - x2) + (ρ : Int) := by
            rw [Int.mul_sub]; omega
          have hd_nonneg : 0 ≤ x1 - x2 := by
            by_cases hneg : x1 - x2 ≤ -1
            · have : (v : Int) * (x1 - x2) ≤ (v : Int) * (-1) :=
                Int.mul_le_mul_of_nonneg_left hneg (by omega)
              omega
            · omega
          have hd_mem : x1 - x2 ∈ (0 : Int) :: DX := by
            by_cases hd0 : x1 - x2 = 0
            · rw [hd0]; exact List.Mem.head _
            · exact List.Mem.tail _ ((mem_posDiffsInt_iff X _).mpr ⟨by omega, x1, hx1, x2, hx2, rfl⟩)
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨ρ, hρ_pos, List.mem_map.mpr ⟨x1 - x2, hd_mem, hz_eq.symm⟩⟩
        · have hclt' : c1 < c2 := by omega
          let ρ := c1 + v - c2
          have hρ1 : 1 ≤ ρ := by omega
          have hρv : ρ < v := by omega
          have hρ_neg : ρ ∈ Rneg := List.mem_filter.mpr
            ⟨(mem_range'_iff 1 (v - 1) ρ).mpr ⟨hρ1, by omega⟩,
             (hneg_iff ρ hρ1 hρv).mpr ⟨c1, hc1, c2, hc2, hclt', rfl⟩⟩
          have hz_eq : z = (v : Int) * ((x1 - x2) - 1) + (ρ : Int) := by
            rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
          have hd_pos : 0 < x1 - x2 := by
            by_cases hle : x1 - x2 ≤ 0
            · have hmul : (v : Int) * (x1 - x2) ≤ (v : Int) * 0 :=
                Int.mul_le_mul_of_nonneg_left hle (by omega)
              rw [Int.mul_zero] at hmul
              have hz_exp : z = (v : Int) * (x1 - x2) - (v : Int) + (ρ : Int) := by
                rw [Int.mul_sub, Int.mul_one] at hz_eq; exact hz_eq
              omega
            · omega
          have hd_mem : x1 - x2 ∈ DX := (mem_posDiffsInt_iff X _).mpr ⟨hd_pos, x1, hx1, x2, hx2, rfl⟩
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨ρ, hρ_neg, List.mem_map.mpr ⟨x1 - x2, hd_mem, hz_eq.symm⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with h0p | hn
      · rcases List.mem_append.mp h0p with h0 | hp
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h0
          obtain ⟨hd_pos, x1, hx1, x2, hx2, rfl⟩ := (mem_posDiffsInt_iff X d).mp hd
          refine ⟨Int.mul_pos hv_int_pos hd_pos,
            (v : Int) * x1 + (c0 : Int), (hmem_blow _).mpr ⟨x1, hx1, c0, hc0, rfl⟩,
            (v : Int) * x2 + (c0 : Int), (hmem_blow _).mpr ⟨x2, hx2, c0, hc0, rfl⟩, ?_⟩
          rw [Int.mul_sub]; omega
        · obtain ⟨ρ, hρ, hm⟩ := List.mem_flatMap.mp hp
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
          have ⟨hρ_r, hρ_p⟩ := List.mem_filter.mp hρ
          have hρb := (mem_range'_iff 1 (v - 1) ρ).mp hρ_r
          obtain ⟨c1, hc1, c2, hc2, hclt, hceq⟩ := (hpos_iff ρ hρb.1 (by omega)).mp hρ_p
          rcases List.mem_cons.mp hd with rfl | hd_in
          · refine ⟨by omega,
              (v : Int) * x0 + (c1 : Int), (hmem_blow _).mpr ⟨x0, hx0, c1, hc1, rfl⟩,
              (v : Int) * x0 + (c2 : Int), (hmem_blow _).mpr ⟨x0, hx0, c2, hc2, rfl⟩, ?_⟩
            omega
          · obtain ⟨hd_pos, x1, hx1, x2, hx2, rfl⟩ := (mem_posDiffsInt_iff X d).mp hd_in
            have hmul_pos : 0 < (v : Int) * (x1 - x2) := Int.mul_pos hv_int_pos hd_pos
            refine ⟨by omega,
              (v : Int) * x1 + (c1 : Int), (hmem_blow _).mpr ⟨x1, hx1, c1, hc1, rfl⟩,
              (v : Int) * x2 + (c2 : Int), (hmem_blow _).mpr ⟨x2, hx2, c2, hc2, rfl⟩, ?_⟩
            rw [Int.mul_sub]; omega
      · obtain ⟨ρ, hρ, hm⟩ := List.mem_flatMap.mp hn
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        have ⟨hρ_r, hρ_n⟩ := List.mem_filter.mp hρ
        have hρb := (mem_range'_iff 1 (v - 1) ρ).mp hρ_r
        obtain ⟨c1, hc1, c2, hc2, hclt, hceq⟩ := (hneg_iff ρ hρb.1 (by omega)).mp hρ_n
        obtain ⟨hd_pos, x1, hx1, x2, hx2, rfl⟩ := (mem_posDiffsInt_iff X d).mp hd
        have hmul_nn : 0 ≤ (v : Int) * (x1 - x2 - 1) := Int.mul_nonneg (by omega) (by omega)
        refine ⟨by omega,
          (v : Int) * x1 + (c1 : Int), (hmem_blow _).mpr ⟨x1, hx1, c1, hc1, rfl⟩,
          (v : Int) * x2 + (c2 : Int), (hmem_blow _).mpr ⟨x2, hx2, c2, hc2, rfl⟩, ?_⟩
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
  have hlen_eq := nodup_length_eq_of_iff (posDiffsInt (blowUpSet v X C)) target
    (eraseDups_nodup _) htarget_nd hiff
  have hL0_len : L0.length = DX.length := by simp [L0]
  have hLpos_len : Lpos.length = Rpos.length * (DX.length + 1) :=
    length_flatMap_const Rpos _ (DX.length + 1) (fun _ _ => by simp)
  have hLneg_len : Lneg.length = Rneg.length * DX.length :=
    length_flatMap_const Rneg _ DX.length (fun _ _ => by simp)
  have htlen : target.length = L0.length + Lpos.length + Lneg.length := by
    simp [target, List.length_append]; omega
  rw [hlen_eq, htlen, hL0_len, hLpos_len, hLneg_len, hRpos_len, hRneg_len]
  have hv_split : 1 + (v - 1) / 2 + (v - 1) / 2 = v := by omega
  calc DX.length + (v - 1) / 2 * (DX.length + 1) + (v - 1) / 2 * DX.length
    _ = 1 * DX.length + (v - 1) / 2 * DX.length + (v - 1) / 2 * DX.length + (v - 1) / 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    _ = (1 + (v - 1) / 2 + (v - 1) / 2) * DX.length + (v - 1) / 2 := by
      rw [Nat.add_mul, Nat.add_mul]
    _ = v * DX.length + (v - 1) / 2 := by rw [hv_split]

/-- **Theorem 1.2 (`planar_blowup_3_8_attainment`, `METH-41 ✓`):**
    Taking `X = [0, 1]` with any planar difference set `C` mod `v` gives a `Nodup` set
    `A = v·{0, 1} + C ⊂ [0, 2v)` of `2 · |C|` points with **EXACTLY** `(3v - 1)/2` distinct
    positive differences (`2 · S = 3v - 1`). For Singer sets `|C| = q + 1, v = q² + q + 1`,
    this attains `S / N² = 3/8 - O(1/N)` — proving that without the distinct-gaps condition,
    the flat shape bound `3/8` is attained. -/
theorem planar_blowup_3_8_attainment (v : Nat) (C : List Nat) (hP : IsPlanarDiffSet v C) :
    let A := blowUpSet v [0, 1] C
    A.Nodup ∧
    A.length = 2 * C.length ∧
    (∀ a ∈ A, 0 ≤ a ∧ a < 2 * (v : Int)) ∧
    2 * (posDiffsInt A).length = 3 * v - 1 := by
  have ⟨hodd, hv3, _⟩ := planar_diff_set_odd_and_nonempty hP
  have ⟨hv, hCnd, hClt, _⟩ := hP
  have hD01 : (posDiffsInt [0, 1]).length = 1 := by decide
  have hex := planar_blowup_exact v [0, 1] C hP (by decide)
  rw [hD01, Nat.mul_one] at hex
  have hAlen : (blowUpSet v [0, 1] C).length = 2 * C.length := by
    simp [blowUpSet, List.length_append, List.length_map]; omega
  have hAnd : (blowUpSet v [0, 1] C).Nodup := by
    apply nodup_flatMap_disj [0, 1] _ (by decide)
    · intro x _
      exact nodup_map_inj _ _ hCnd (fun a _ b _ heq => Int.ofNat.inj (Int.add_left_cancel heq))
    · intro x hx y hy hne z hz1 hz2
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨c2, hc2, heq⟩ := List.mem_map.mp hz2
      have hc1lt := hClt c1 hc1; have hc2lt := hClt c2 hc2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hAbnd : ∀ a ∈ blowUpSet v [0, 1] C, 0 ≤ a ∧ a < 2 * (v : Int) := by
    intro a ha
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have hclt := hClt c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  exact ⟨hAnd, hAlen, hAbnd, by omega⟩

/-- Concrete certified Singer planar difference sets for `q = 2, 3, 4, 5` (`v = 7, 13, 21, 31`). -/
theorem planar_diff_set_examples :
    IsPlanarDiffSet 7 [0, 1, 3] ∧
    IsPlanarDiffSet 13 [0, 1, 3, 9] ∧
    IsPlanarDiffSet 21 [0, 1, 4, 14, 16] ∧
    IsPlanarDiffSet 31 [0, 1, 3, 8, 12, 18] :=
  ⟨checkPlanarDiffSet_sound 7 [0, 1, 3] (by decide),
   checkPlanarDiffSet_sound 13 [0, 1, 3, 9] (by decide),
   checkPlanarDiffSet_sound 21 [0, 1, 4, 14, 16] (by decide),
   checkPlanarDiffSet_sound 31 [0, 1, 3, 8, 12, 18] (by decide)⟩

/-! ============================================================================
    SECTION 2: `FAM-41 ✓` — Exact Identity Run-Sum Set & Ford Dyadic Reduction
    ============================================================================ -/

/-- The identity permutation `i ↦ i + 1` on `{0, …, n - 1}`. -/
def idPerm (i : Nat) : Nat := i + 1

theorem idPerm_isPerm (n : Nat) : IsPerm n idPerm :=
  ⟨fun i hi => ⟨by unfold idPerm; omega, by unfold idPerm; omega⟩,
   fun i j _ _ h => by unfold idPerm at h; omega,
   fun y hy1 hy2 => ⟨y - 1, by omega, by unfold idPerm; omega⟩⟩

theorem rangeSum_idPerm (i len : Nat) :
    2 * rangeSum idPerm i len = len * (2 * i + len + 1) := by
  induction len with
  | zero => simp [rangeSum]
  | succ k ih =>
    rw [rangeSum, Nat.mul_add, ih]
    unfold idPerm
    have h1 : 2 * i + (k + 1) + 1 = (2 * i + k + 1) + 1 := by omega
    rw [h1, Nat.add_mul k 1, Nat.one_mul, Nat.mul_add k (2 * i + k + 1) 1, Nat.mul_one]
    omega

/-- **Theorem 2.1 (`id_run_sums_iff`, `FAM-41 ✓` Step 1):**
    The consecutive run sums of the identity permutation `1, 2, …, n` are **EXACTLY**
      `R(n) = { d · e : d odd, e ≥ 1, d + 2e ≤ 2n + 1 }`. -/
theorem id_run_sums_iff (n s : Nat) :
    s ∈ allConsecSums n idPerm ↔
      ∃ d e : Nat, d % 2 = 1 ∧ 1 ≤ e ∧ d + 2 * e ≤ 2 * n + 1 ∧ s = d * e := by
  rw [mem_allConsecSums_iff]
  constructor
  · rintro ⟨i, len, hlen1, hile, rfl⟩
    have h2s := rangeSum_idPerm i len
    by_cases hpar : len % 2 = 1
    · let e := (2 * i + len + 1) / 2
      have he_eq : 2 * i + len + 1 = 2 * e := by omega
      have hs_eq : rangeSum idPerm i len = len * e := by
        rw [he_eq] at h2s
        have hmul : 2 * (len * e) = len * (2 * e) := by rw [Nat.mul_left_comm]
        omega
      exact ⟨len, e, hpar, by omega, by omega, hs_eq⟩
    · let e := len / 2
      have hlen_eq : len = 2 * e := by omega
      let d := 2 * i + len + 1
      have hs_eq : rangeSum idPerm i len = d * e := by
        have h2s' : 2 * rangeSum idPerm i len = 2 * e * d := by
          dsimp only [d]; rw [← hlen_eq]; exact h2s
        have hmul : 2 * (d * e) = 2 * e * d := by rw [Nat.mul_comm d e, Nat.mul_assoc]
        omega
      exact ⟨d, e, by omega, by omega, by omega, hs_eq⟩
  · rintro ⟨d, e, hd_odd, he1, hsum_le, rfl⟩
    by_cases hcmp : d < 2 * e
    · let len := d
      let i := (2 * e - d - 1) / 2
      have hi_eq : 2 * i + len + 1 = 2 * e := by omega
      refine ⟨i, len, by omega, by omega, ?_⟩
      have h2s := rangeSum_idPerm i len
      rw [hi_eq] at h2s
      have hmul : 2 * (d * e) = len * (2 * e) := by dsimp only [len]; rw [Nat.mul_left_comm]
      omega
    · let len := 2 * e
      let i := (d - 2 * e - 1) / 2
      have hi_eq : 2 * i + len + 1 = d := by omega
      refine ⟨i, len, by omega, by omega, ?_⟩
      have h2s := rangeSum_idPerm i len
      rw [hi_eq] at h2s
      have hmul : 2 * (d * e) = len * d := by dsimp only [len]; rw [Nat.mul_comm d e, Nat.mul_assoc]
      omega

/-- Multiplication table `{a · b : 1 ≤ a ≤ A, 1 ≤ b ≤ B}` and its distinct cardinality `A(N)`. -/
def multTable (A B : Nat) : List Nat :=
  (List.range' 1 A).flatMap (fun a => (List.range' 1 B).map (fun b => a * b))

def multTableCount (N : Nat) : Nat := (multTable N N).eraseDups.length

/-- Odd-factor multiplication table `D(M) = {d · e : 1 ≤ d, e ≤ M, d odd}` and its cardinality. -/
def oddMultTable (M : Nat) : List Nat :=
  (List.range' 1 M).flatMap (fun d =>
    if d % 2 = 1 then (List.range' 1 M).map (fun e => d * e) else [])

def oddMultCount (M : Nat) : Nat := (oddMultTable M).eraseDups.length

theorem mem_multTable_iff (A B x : Nat) :
    x ∈ multTable A B ↔ ∃ a b, 1 ≤ a ∧ a ≤ A ∧ 1 ≤ b ∧ b ≤ B ∧ a * b = x := by
  unfold multTable
  simp only [List.mem_flatMap, List.mem_map, mem_range'_iff]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
    exact ⟨a, b, ha1, by omega, hb1, by omega, rfl⟩
  · rintro ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
    exact ⟨a, ⟨ha1, by omega⟩, b, ⟨hb1, by omega⟩, rfl⟩

theorem mem_oddMultTable_iff (M x : Nat) :
    x ∈ oddMultTable M ↔ ∃ d e, 1 ≤ d ∧ d ≤ M ∧ d % 2 = 1 ∧ 1 ≤ e ∧ e ≤ M ∧ d * e = x := by
  unfold oddMultTable
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hm⟩
    have hdb := (mem_range'_iff 1 M d).mp hd
    by_cases hodd : d % 2 = 1
    · simp only [hodd, ↓reduceIte, List.mem_map] at hm
      obtain ⟨e, he, rfl⟩ := hm
      have heb := (mem_range'_iff 1 M e).mp he
      exact ⟨d, e, hdb.1, by omega, hodd, heb.1, by omega, rfl⟩
    · simp only [hodd, ↓reduceIte, List.not_mem_nil] at hm
  · rintro ⟨d, e, hd1, hdM, hodd, he1, heM, rfl⟩
    refine ⟨d, (mem_range'_iff 1 M d).mpr ⟨hd1, by omega⟩, ?_⟩
    simp only [hodd, ↓reduceIte, List.mem_map]
    exact ⟨e, (mem_range'_iff 1 M e).mpr ⟨he1, by omega⟩, rfl⟩

/-- **Theorem 2.2 (`id_run_sums_sandwich`, `FAM-41 ✓` Steps 2–3):**
    For EVERY `n : Nat`,
      `|D(⌊2n/3⌋)| ≤ S(id_n) ≤ |M(2n, n)| ≤ A(2n)`. -/
theorem id_run_sums_sandwich (n : Nat) :
    oddMultCount (2 * n / 3) ≤ distinctSumCount n idPerm ∧
    distinctSumCount n idPerm ≤ (multTable (2 * n) n).eraseDups.length ∧
    (multTable (2 * n) n).eraseDups.length ≤ multTableCount (2 * n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply eraseDups_length_le_of_subset
    intro s hs
    obtain ⟨d, e, _, hdM, hodd, he1, heM, rfl⟩ := (mem_oddMultTable_iff (2 * n / 3) s).mp hs
    exact (id_run_sums_iff n (d * e)).mpr ⟨d, e, hodd, he1, by omega, rfl⟩
  · apply eraseDups_length_le_of_subset
    intro s hs
    obtain ⟨d, e, hodd, he1, hle, rfl⟩ := (id_run_sums_iff n s).mp hs
    exact (mem_multTable_iff (2 * n) n (d * e)).mpr ⟨d, e, by omega, by omega, he1, by omega, rfl⟩
  · apply eraseDups_length_le_of_subset
    intro s hs
    obtain ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩ := (mem_multTable_iff (2 * n) n s).mp hs
    exact (mem_multTable_iff (2 * n) (2 * n) (a * b)).mpr ⟨a, b, ha1, ha2, hb1, by omega, rfl⟩

/-- Factor out powers of 2 from any positive `Nat`: `x = 2 ^ k * y` with `y` odd. -/
private theorem factor_pow2 (x : Nat) (hx : 1 ≤ x) :
    ∃ k y : Nat, y % 2 = 1 ∧ x = 2 ^ k * y := by
  induction x using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have hm2 : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := by omega
      obtain ⟨k, y, hy, heq⟩ := ih (m / 2) hlt hm2
      refine ⟨k + 1, y, hy, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, ← heq]
      omega

private theorem pow2_monotone_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-- **Theorem 2.3 (`ford_dyadic_reduction`, `FAM-41 ✓` Lemma):**
    For EVERY `N : Nat` and EVERY `I : Nat`,
      `A(N) ≤ |D(2^I · N)| + A(⌊N / 2^(I + 1)⌋)`.
    Combined with Ford's multiplication-table estimate and `id_run_sums_sandwich`, this
    reduces the lower bound on `S(id_n)` directly to Ford (2008). -/
theorem ford_dyadic_reduction (N I : Nat) :
    multTableCount N ≤ oddMultCount (2 ^ I * N) + multTableCount (N / 2 ^ (I + 1)) := by
  let scale := 2 ^ (I + 1) * 2 ^ (I + 1)
  let shifted := (multTable (N / 2 ^ (I + 1)) (N / 2 ^ (I + 1))).map (fun z => scale * z)
  have hcov : ∀ x ∈ multTable N N, x ∈ oddMultTable (2 ^ I * N) ∨ x ∈ shifted := by
    intro x hx
    obtain ⟨a, b, ha1, haN, hb1, hbN, rfl⟩ := (mem_multTable_iff N N x).mp hx
    obtain ⟨ka, a', ha_odd, ha_eq⟩ := factor_pow2 a ha1
    obtain ⟨kb, b', hb_odd, hb_eq⟩ := factor_pow2 b hb1
    by_cases hka : ka ≤ I
    · left
      apply (mem_oddMultTable_iff (2 ^ I * N) (a * b)).mpr
      have ha'_pos : 1 ≤ a' := by omega
      have ha'_le : a' ≤ 2 ^ I * N := by
        have h1 : 1 ≤ 2 ^ ka := Nat.pow_pos (by decide : 0 < 2)
        have h2 : a' ≤ a := by
          calc a' = 1 * a' := (Nat.one_mul _).symm
            _ ≤ 2 ^ ka * a' := Nat.mul_le_mul_right a' h1
            _ = a := ha_eq.symm
        have h3 : 1 ≤ 2 ^ I := Nat.pow_pos (by decide : 0 < 2)
        calc a' ≤ N := Nat.le_trans h2 haN
          _ = 1 * N := (Nat.one_mul N).symm
          _ ≤ 2 ^ I * N := Nat.mul_le_mul_right N h3
      have heb_pos : 1 ≤ 2 ^ ka * b := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hb1
      have heb_le : 2 ^ ka * b ≤ 2 ^ I * N :=
        Nat.mul_le_mul (pow2_monotone_le hka) hbN
      refine ⟨a', 2 ^ ka * b, ha'_pos, ha'_le, ha_odd, heb_pos, heb_le, ?_⟩
      rw [ha_eq]; ac_rfl
    · by_cases hkb : kb ≤ I
      · left
        apply (mem_oddMultTable_iff (2 ^ I * N) (a * b)).mpr
        have hb'_pos : 1 ≤ b' := by omega
        have hb'_le : b' ≤ 2 ^ I * N := by
          have h1 : 1 ≤ 2 ^ kb := Nat.pow_pos (by decide : 0 < 2)
          have h2 : b' ≤ b := by
            calc b' = 1 * b' := (Nat.one_mul _).symm
              _ ≤ 2 ^ kb * b' := Nat.mul_le_mul_right b' h1
              _ = b := hb_eq.symm
          have h3 : 1 ≤ 2 ^ I := Nat.pow_pos (by decide : 0 < 2)
          calc b' ≤ N := Nat.le_trans h2 hbN
            _ = 1 * N := (Nat.one_mul N).symm
            _ ≤ 2 ^ I * N := Nat.mul_le_mul_right N h3
        have hea_pos : 1 ≤ 2 ^ kb * a := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ha1
        have hea_le : 2 ^ kb * a ≤ 2 ^ I * N :=
          Nat.mul_le_mul (pow2_monotone_le hkb) haN
        refine ⟨b', 2 ^ kb * a, hb'_pos, hb'_le, hb_odd, hea_pos, hea_le, ?_⟩
        rw [hb_eq]; ac_rfl
      · right
        have hka1 : I + 1 ≤ ka := by omega
        have hkb1 : I + 1 ≤ kb := by omega
        let a'' := 2 ^ (ka - (I + 1)) * a'
        let b'' := 2 ^ (kb - (I + 1)) * b'
        have ha_fac : a = 2 ^ (I + 1) * a'' := by
          have hpow : 2 ^ ka = 2 ^ (I + 1) * 2 ^ (ka - (I + 1)) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hka1]
          rw [ha_eq, hpow, Nat.mul_assoc]
        have hb_fac : b = 2 ^ (I + 1) * b'' := by
          have hpow : 2 ^ kb = 2 ^ (I + 1) * 2 ^ (kb - (I + 1)) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hkb1]
          rw [hb_eq, hpow, Nat.mul_assoc]
        have hp_pos : 0 < 2 ^ (I + 1) := Nat.pow_pos (by decide : 0 < 2)
        have ha''_pos : 1 ≤ a'' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega)
        have hb''_pos : 1 ≤ b'' := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega)
        have ha''_le : a'' ≤ N / 2 ^ (I + 1) := by
          have h1 : 2 ^ (I + 1) * a'' ≤ N := ha_fac ▸ haN
          have h2 := Nat.div_le_div_right (c := 2 ^ (I + 1)) h1
          rwa [Nat.mul_div_right _ hp_pos] at h2
        have hb''_le : b'' ≤ N / 2 ^ (I + 1) := by
          have h1 : 2 ^ (I + 1) * b'' ≤ N := hb_fac ▸ hbN
          have h2 := Nat.div_le_div_right (c := 2 ^ (I + 1)) h1
          rwa [Nat.mul_div_right _ hp_pos] at h2
        apply List.mem_map.mpr
        refine ⟨a'' * b'', (mem_multTable_iff _ _ _).mpr ⟨a'', b'', ha''_pos, ha''_le, hb''_pos, hb''_le, rfl⟩, ?_⟩
        rw [ha_fac, hb_fac]; dsimp only [scale]; ac_rfl
  have hunion := eraseDups_length_le_union (multTable N N) (oddMultTable (2 ^ I * N)) shifted hcov
  have hshift := eraseDups_map_le (fun z => scale * z) (multTable (N / 2 ^ (I + 1)) (N / 2 ^ (I + 1)))
  exact Nat.le_trans hunion (Nat.add_le_add_left hshift _)

/-! ============================================================================
    SECTION 3: `FAM-149 ✓` — Colour-Level `1/3` Flat Cap (`C = n + 1` & `C = n`)
               and Odd-Problem Parity Separation
    ============================================================================ -/

private theorem rangeSum_paired_even (v : Nat → Nat) (m C : Nat)
    (hpair : ∀ a < m, v (2 * a) + v (2 * a + 1) = C) (k : Nat) (hk : k ≤ m) :
    rangeSum v 0 (2 * k) = k * C := by
  induction k with
  | zero => simp [rangeSum]
  | succ r ih =>
    have h1 := rangeSum_add v 0 (2 * r) 2
    rw [Nat.zero_add] at h1
    have h2 : rangeSum v (2 * r) 2 = v (2 * r) + v (2 * r + 1) := by
      simp [rangeSum]
    have hmul : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [hmul, h1, ih (by omega), h2, hpair r (by omega), Nat.add_mul, Nat.one_mul]

private theorem rangeSum_paired_odd (v : Nat → Nat) (m C : Nat)
    (hpair : ∀ a < m, v (2 * a) + v (2 * a + 1) = C) (k : Nat) (hk : k < m) :
    rangeSum v 0 (2 * k + 1) = k * C + v (2 * k) := by
  have h1 := rangeSum_add v 0 (2 * k) 1
  rw [Nat.zero_add] at h1
  have h2 : rangeSum v (2 * k) 1 = v (2 * k) := by simp [rangeSum]
  rw [h1, rangeSum_paired_even v m C hpair k (by omega), h2]

private theorem pair_range_count (m J : Nat) (hJm : J ≤ m) :
    2 * ((List.range m).flatMap (fun a =>
      (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (a, b)))).length =
      (m - J) * (m - 1 - J) := by
  let L := m - J
  have hsub : ∀ a, m - (a + J + 1) = L - 1 - a := fun a => by omega
  have hgen : ∀ (k : Nat),
      2 * ((List.range k).flatMap (fun a => List.range' (a + J + 1) (L - 1 - a))).length =
      2 * ((List.range k).map (fun a => L - 1 - a)).sum := by
    intro k; induction k with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, List.length_range',
          List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
          Nat.add_zero, Nat.mul_add, ih, ← Nat.mul_add]
  have hmap_len : ((List.range m).flatMap (fun a =>
      (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (a, b)))).length =
      ((List.range m).flatMap (fun a => List.range' (a + J + 1) (L - 1 - a))).length := by
    have hinner : ∀ l : List Nat,
        (l.flatMap (fun a => (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (a, b)))).length =
        (l.flatMap (fun a => List.range' (a + J + 1) (L - 1 - a))).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range', hsub a]
        omega
    exact hinner (List.range m)
  rw [hmap_len, hgen m]
  have hsum_tail : ((List.range m).map (fun a => L - 1 - a)).sum =
      ((List.range L).map (fun a => L - 1 - a)).sum := by
    have hsplit : List.range m = List.range L ++ List.range' L (m - L) := by
      have hr := List.range'_append (s := 0) (m := L) (n := m - L) (step := 1)
      have ha : 0 + 1 * L = L := by omega
      have hb : L + (m - L) = m := by omega
      rw [ha, hb] at hr
      rw [range_eq_range' m, range_eq_range' L]; exact hr.symm
    rw [hsplit, List.map_append, List.sum_append]
    have hz : ((List.range' L (m - L)).map (fun a => L - 1 - a)).sum = 0 := by
      have hgen0 : ∀ l : List Nat, (∀ a ∈ l, L - 1 - a = 0) → (l.map (fun a => L - 1 - a)).sum = 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          simp only [List.map_cons, List.sum_cons]
          rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
      apply hgen0
      intro a ha
      have := (mem_range'_iff L (m - L) a).mp ha
      omega
    rw [hz, Nat.add_zero]
  rw [hsum_tail]
  have hrev_sum : ∀ t : Nat, 2 * ((List.range t).map (fun a => t - 1 - a)).sum = t * (t - 1) := by
    intro t; induction t with
    | zero => simp
    | succ r ih =>
      cases r with
      | zero => simp [List.range_succ]
      | succ q =>
        have hstep : ((List.range (q + 2)).map (fun a => q + 2 - 1 - a)).sum =
            (q + 1) + ((List.range (q + 1)).map (fun a => q + 1 - 1 - a)).sum := by
          have hcons : List.range (q + 2) = 0 :: (List.range (q + 1)).map (· + 1) := by
            have hmap_r : ∀ s u, List.range' (s + 1) u = (List.range' s u).map (· + 1) := by
              intro s u; induction u generalizing s with
              | zero => rfl
              | succ k ihk => simp only [List.range', List.map_cons, ihk (s + 1)]
            rw [range_eq_range' (q + 2), range_eq_range' (q + 1), ← hmap_r 0 (q + 1)]
            simp only [List.range']
          rw [hcons, List.map_cons, List.sum_cons, List.map_map]
          have hhead : q + 2 - 1 - 0 = q + 1 := by omega
          have htail : List.map ((fun a => q + 2 - 1 - a) ∘ fun x => x + 1) (List.range (q + 1)) =
              List.map (fun a => q + 1 - 1 - a) (List.range (q + 1)) := by
            apply List.map_congr_left
            intro a _; simp [Function.comp]
          rw [hhead, htail]
        rw [hstep, Nat.mul_add, ih]
        have halg : 2 * (q + 1) + (q + 1) * (q + 1 - 1) = (q + 2) * (q + 2 - 1) := by
          have h1 : q + 1 - 1 = q := by omega
          have h2 : q + 2 - 1 = q + 1 := by omega
          rw [h1, h2]
          rw [Nat.add_mul (q + 1) 1 (q + 1), Nat.mul_add (q + 1) q 1, Nat.one_mul, Nat.mul_one]
          omega
        exact halg
  have hL_eq : L * (L - 1) = (m - J) * (m - 1 - J) := by
    dsimp [L]; congr 1; omega
  exact (hrev_sum L).trans hL_eq

/-- **Theorem 3.1 (`flat_colour_level_exact_cap`, `FAM-149 ✓` Core Colour-Level Ceiling):**
    For ANY sequence `v` of `2m` values in `{1, …, C - 1}` whose adjacent pairs all sum to `C`
    (`v(2a) + v(2a+1) = C` for `a < m`), and EVERY level cutoff `J ≤ m`:
      `2 · distinctSumCount (2m) v ≤ 2m + 2(J + 1)(C - 1) + 3(m - J)(m - 1 - J)`.
    Proof by partitioning sums into levels `0 … J` (at most `J` multiples of `C` plus
    `(J + 1)(C - 1)` non-zero residues) and levels `≥ J + 1` (at most `m - J` whole-pair sums,
    plus `3 · C(m - J, 2)` element-first, element-second, and difference runs). -/
theorem flat_colour_level_exact_cap (m C : Nat) (hC : 1 ≤ C) (v : Nat → Nat)
    (hbnd : ∀ i < 2 * m, 1 ≤ v i ∧ v i < C)
    (hpair : ∀ a < m, v (2 * a) + v (2 * a + 1) = C)
    (J : Nat) (hJm : J ≤ m) :
    2 * distinctSumCount (2 * m) v ≤
      2 * m + 2 * (J + 1) * (C - 1) + 3 * ((m - J) * (m - 1 - J)) := by
  let lowNonZero := (List.range (J + 1)).flatMap (fun lv =>
    (List.range' 1 (C - 1)).map (fun r => lv * C + r))
  let allMultC := (List.range' 1 m).map (fun k => k * C)
  let highE1 := (List.range m).flatMap (fun a =>
    (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (b - a) * C + v (2 * b)))
  let highE2 := (List.range m).flatMap (fun a =>
    (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (b - a) * C + v (2 * a + 1)))
  let highDiff := (List.range m).flatMap (fun a =>
    (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b =>
      (b - a) * C + v (2 * b) - v (2 * a)))
  let cover := lowNonZero ++ allMultC ++ highE1 ++ highE2 ++ highDiff
  have hsub : ∀ s ∈ allConsecSums (2 * m) v, s ∈ cover := by
    intro s hs
    obtain ⟨i, len, hlen1, hile, rfl⟩ := (mem_allConsecSums_iff (2 * m) v s).mp hs
    let j := i + len
    have hij : i < j := by omega
    have hj_le : j ≤ 2 * m := hile
    have hsum_eq : rangeSum v i len = rangeSum v 0 j - rangeSum v 0 i := by
      have h := rangeSum_eq_sub v i j (by omega)
      have hsub' : j - i = len := by omega
      rwa [hsub'] at h
    have hmem_low : ∀ x, 1 ≤ x → x < (J + 1) * C → x % C ≠ 0 → x ∈ lowNonZero := by
      intro x hx1 hxlim hmod0
      apply List.mem_flatMap.mpr
      have hq_lt : x / C < J + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxlim)
      have hr_lt : x % C < C := Nat.mod_lt x (by omega)
      refine ⟨x / C, List.mem_range.mpr hq_lt, List.mem_map.mpr
        ⟨x % C, (mem_range'_iff 1 (C - 1) (x % C)).mpr ⟨by omega, by omega⟩, ?_⟩⟩
      have hdm := Nat.div_add_mod x C
      rw [Nat.mul_comm C (x / C)] at hdm
      exact hdm
    have hmem_mult : ∀ k, 1 ≤ k → k ≤ m → k * C ∈ allMultC := fun k hk1 hkm =>
      List.mem_map.mpr ⟨k, (mem_range'_iff 1 m k).mpr ⟨hk1, by omega⟩, rfl⟩
    rw [hsum_eq]
    by_cases hi_even : i % 2 = 0
    · let a := i / 2
      have hi_eq : i = 2 * a := by omega
      by_cases hj_even : j % 2 = 0
      · -- Whole pairs: 2a → 2b, sum = (b - a) * C ∈ allMultC
        let b := j / 2
        have hj_eq : j = 2 * b := by omega
        rw [hi_eq, hj_eq, rangeSum_paired_even v m C hpair b (by omega),
            rangeSum_paired_even v m C hpair a (by omega), ← Nat.sub_mul]
        apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_right
        exact hmem_mult (b - a) (by omega) (by omega)
      · -- Element-first: 2a → 2b + 1, sum = (b - a) * C + v (2 * b)
        let b := j / 2
        have hj_eq : j = 2 * b + 1 := by omega
        have hvb := hbnd (2 * b) (by omega)
        rw [hi_eq, hj_eq, rangeSum_paired_odd v m C hpair b (by omega),
            rangeSum_paired_even v m C hpair a (by omega)]
        have hval : b * C + v (2 * b) - a * C = (b - a) * C + v (2 * b) := by
          have : a * C ≤ b * C := Nat.mul_le_mul_right C (by omega)
          rw [Nat.sub_mul]; omega
        rw [hval]
        by_cases hgap : b - a ≤ J
        · apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_append_left; apply List.mem_append_left
          apply hmem_low
          · omega
          · have hmul : (b - a) * C ≤ J * C := Nat.mul_le_mul_right C hgap
            rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvb.2]; omega
        · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr
            ⟨b, (mem_range'_iff (a + J + 1) (m - (a + J + 1)) b).mpr ⟨by omega, by omega⟩, rfl⟩⟩
    · let a := i / 2
      have hi_eq : i = 2 * a + 1 := by omega
      have hva := hbnd (2 * a) (by omega)
      have hva1 := hbnd (2 * a + 1) (by omega)
      have hpa := hpair a (by omega)
      by_cases hj_even : j % 2 = 0
      · -- Element-second: 2a + 1 → 2b, sum = (b - a - 1) * C + v (2 * a + 1)
        let b := j / 2
        have hj_eq : j = 2 * b := by omega
        rw [hi_eq, hj_eq, rangeSum_paired_even v m C hpair b (by omega),
            rangeSum_paired_odd v m C hpair a (by omega)]
        have hval : b * C - (a * C + v (2 * a)) = (b - 1 - a) * C + v (2 * a + 1) := by
          have h1 : (b - 1 - a) * C + C = (b - a) * C := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, show b - 1 - a + 1 = b - a by omega]
          have h2 : a * C + (b - a) * C = b * C := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        rw [hval]
        by_cases hgap : b - 1 - a ≤ J
        · apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_append_left; apply List.mem_append_left
          apply hmem_low
          · omega
          · have hmul : (b - 1 - a) * C ≤ J * C := Nat.mul_le_mul_right C hgap
            rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hva1.2]; omega
        · apply List.mem_append_left; apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr
            ⟨b - 1, (mem_range'_iff (a + J + 1) (m - (a + J + 1)) (b - 1)).mpr ⟨by omega, by omega⟩, rfl⟩⟩
      · -- Difference run: 2a + 1 → 2b + 1, sum = (b - a) * C + v (2 * b) - v (2 * a)
        let b := j / 2
        have hj_eq : j = 2 * b + 1 := by omega
        have hvb := hbnd (2 * b) (by omega)
        rw [hi_eq, hj_eq, rangeSum_paired_odd v m C hpair b (by omega),
            rangeSum_paired_odd v m C hpair a (by omega)]
        have hval : b * C + v (2 * b) - (a * C + v (2 * a)) = (b - a) * C + v (2 * b) - v (2 * a) := by
          have h2 : a * C + (b - a) * C = b * C := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        rw [hval]
        by_cases hgap : b - a ≤ J
        · have hlt_top : (b - a) * C + v (2 * b) - v (2 * a) < (J + 1) * C := by
            have hmul : (b - a) * C ≤ J * C := Nat.mul_le_mul_right C hgap
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hpos : 1 ≤ (b - a) * C + v (2 * b) - v (2 * a) := by
            have hmul : C ≤ (b - a) * C := by
              calc C = 1 * C := (Nat.one_mul C).symm
                _ ≤ (b - a) * C := Nat.mul_le_mul_right C (by omega)
            omega
          by_cases hmod0 : ((b - a) * C + v (2 * b) - v (2 * a)) % C = 0
          · -- Multiple of C, happens only if v(2b) = v(2a), giving (b - a) * C ∈ allMultC
            have hveq : v (2 * b) = v (2 * a) := by
              by_cases hlt : v (2 * a) < v (2 * b)
              · have heq : (b - a) * C + v (2 * b) - v (2 * a) = (b - a) * C + (v (2 * b) - v (2 * a)) := by omega
                rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod0
                omega
              · by_cases hgt : v (2 * b) < v (2 * a)
                · have h1 : (b - a - 1) * C + C = (b - a) * C := by
                    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
                  have heq : (b - a) * C + v (2 * b) - v (2 * a) =
                      (b - a - 1) * C + (C + v (2 * b) - v (2 * a)) := by omega
                  rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod0
                  omega
                · omega
            have hsimp : (b - a) * C + v (2 * b) - v (2 * a) = (b - a) * C := by omega
            rw [hsimp]
            apply List.mem_append_left; apply List.mem_append_left
            apply List.mem_append_left; apply List.mem_append_right
            exact hmem_mult (b - a) (by omega) (by omega)
          · apply List.mem_append_left; apply List.mem_append_left
            apply List.mem_append_left; apply List.mem_append_left
            exact hmem_low _ hpos hlt_top hmod0
        · apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr
            ⟨b, (mem_range'_iff (a + J + 1) (m - (a + J + 1)) b).mpr ⟨by omega, by omega⟩, rfl⟩⟩
  have hle_cov : distinctSumCount (2 * m) v ≤ cover.length :=
    nodup_length_le_of_subset (allConsecSums (2 * m) v).eraseDups cover
      (eraseDups_nodup _) (fun x hx => hsub x ((mem_eraseDups_iff _ x).mp hx))
  have hlen_low : lowNonZero.length = (J + 1) * (C - 1) := by
    have := length_flatMap_const (List.range (J + 1))
      (fun lv => (List.range' 1 (C - 1)).map (fun r => lv * C + r)) (C - 1)
      (fun _ _ => by simp)
    simpa [lowNonZero] using this
  have hlen_mult : allMultC.length = m := by simp [allMultC]
  have hlen_pair : ∀ (f : Nat → Nat → Nat),
      2 * ((List.range m).flatMap (fun a =>
        (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => f a b))).length =
      (m - J) * (m - 1 - J) := by
    intro f
    have hmap : ((List.range m).flatMap (fun a =>
        (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => f a b))).length =
        ((List.range m).flatMap (fun a =>
        (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (a, b)))).length := by
      have hgen : ∀ l : List Nat,
          (l.flatMap (fun a => (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => f a b))).length =
          (l.flatMap (fun a => (List.range' (a + J + 1) (m - (a + J + 1))).map (fun b => (a, b)))).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_map]; omega
      exact hgen (List.range m)
    rw [hmap]; exact pair_range_count m J hJm
  have hcov_len : cover.length =
      lowNonZero.length + allMultC.length + highE1.length + highE2.length + highDiff.length := by
    simp [cover, List.length_append]; omega
  have h2e1 := hlen_pair (fun a b => (b - a) * C + v (2 * b))
  have h2e2 := hlen_pair (fun a b => (b - a) * C + v (2 * a + 1))
  have h2df := hlen_pair (fun a b => (b - a) * C + v (2 * b) - v (2 * a))
  change 2 * highE1.length = (m - J) * (m - 1 - J) at h2e1
  change 2 * highE2.length = (m - J) * (m - 1 - J) at h2e2
  change 2 * highDiff.length = (m - J) * (m - 1 - J) at h2df
  have h2low : 2 * lowNonZero.length = 2 * (J + 1) * (C - 1) := by
    rw [hlen_low, Nat.mul_assoc]
  omega

/-- **Theorem 3.2 (`flat_n_plus_1_one_third_via_colours`, `FAM-149 ✓`):**
    For EVERY `m ≥ 1` and EVERY `IsPerm (2 * m) π` with constant pair sum `2m + 1`:
    (1) Exact `FAM-149` cutoff bound for every `J ≤ m` (attained at `n = 4, 8, 10`);
    (2) `3 · distinctSumCount (2m) π ≤ (2m)² + 7(2m)` (`S ≤ n²/3 + 7n/6`). -/
theorem flat_n_plus_1_one_third_via_colours (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair : ∀ a < m, π (2 * a) + π (2 * a + 1) = 2 * m + 1) :
    (∀ J ≤ m, 2 * distinctSumCount (2 * m) π ≤
      2 * m + 4 * m * (J + 1) + 3 * ((m - J) * (m - 1 - J))) ∧
    3 * distinctSumCount (2 * m) π ≤ (2 * m) * (2 * m) + 7 * (2 * m) := by
  have hbnd : ∀ i < 2 * m, 1 ≤ π i ∧ π i < 2 * m + 1 := fun i hi =>
    ⟨(hp.1 i hi).1, by have := (hp.1 i hi).2; omega⟩
  have hcut : ∀ J ≤ m, 2 * distinctSumCount (2 * m) π ≤
      2 * m + 4 * m * (J + 1) + 3 * ((m - J) * (m - 1 - J)) := by
    intro J hJm
    have h := flat_colour_level_exact_cap m (2 * m + 1) (by omega) π hbnd hpair J hJm
    simp only [Nat.add_sub_cancel] at h
    have hre : 2 * (J + 1) * (2 * m) = 4 * m * (J + 1) := by
      rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    rwa [hre] at h
  refine ⟨hcut, ?_⟩
  let q := m / 3
  let r := m % 3
  have hdm : 3 * q + r = m := by have := Nat.div_add_mod m 3; omega
  have hr_lt : r < 3 := Nat.mod_lt m (by decide)
  have h := hcut q (by omega)
  have h3 := Nat.mul_le_mul_left 3 h
  -- Expand algebraically in terms of q and r (r ∈ {0, 1, 2})!
  have hpoly : 3 * (2 * m + 4 * m * (q + 1) + 3 * ((m - q) * (m - 1 - q))) ≤
      2 * ((2 * m) * (2 * m) + 7 * (2 * m)) := by
    have hmq : m - q = 2 * q + r := by omega
    have hmq1 : m - 1 - q ≤ 2 * q + r := by omega
    have hle1 : (m - q) * (m - 1 - q) ≤ (2 * q + r) * (2 * q + r) :=
      Nat.mul_le_mul (by omega) hmq1
    have hsq1 : (2 * q + r) * (2 * q + r) = 4 * (q * q) + 4 * r * q + r * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 2 * q * (2 * q) = 4 * (q * q) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      have a2 : 2 * q * r = 2 * r * q := by ac_rfl
      have a3 : r * (2 * q) = 2 * r * q := by ac_rfl
      have a4 : 2 * r * q + 2 * r * q = 4 * r * q := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hm_sq : (2 * m) * (2 * m) = 36 * (q * q) + 24 * r * q + 4 * (r * r) := by
      rw [← hdm]
      have h2m : 2 * (3 * q + r) = 6 * q + 2 * r := by omega
      rw [h2m, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 6 * q * (6 * q) = 36 * (q * q) := by rw [show (36 : Nat) = 6 * 6 from rfl]; ac_rfl
      have a2 : 6 * q * (2 * r) = 12 * r * q := by rw [show (12 : Nat) = 6 * 2 from rfl]; ac_rfl
      have a3 : 2 * r * (6 * q) = 12 * r * q := by rw [show (12 : Nat) = 2 * 6 from rfl]; ac_rfl
      have a4 : 2 * r * (2 * r) = 4 * (r * r) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      have a5 : 12 * r * q + 12 * r * q = 24 * r * q := by rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have h4mq : 4 * m * (q + 1) = 12 * (q * q) + 4 * r * q + 12 * q + 4 * r := by
      rw [← hdm, Nat.mul_add (4 * (3 * q + r)) q 1, Nat.mul_one]
      have a1 : 4 * (3 * q + r) * q = 12 * (q * q) + 4 * r * q := by
        rw [Nat.mul_add, Nat.add_mul]
        have b1 : 4 * (3 * q) * q = 12 * (q * q) := by rw [show (12 : Nat) = 4 * 3 from rfl]; ac_rfl
        rw [b1]
      omega
    have hle2 : (m - q) * (m - 1 - q) ≤ 4 * (q * q) + 4 * r * q + r * r := hsq1 ▸ hle1
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · rw [hr0] at hle2 hm_sq h4mq hdm; simp at hle2 hm_sq h4mq hdm; omega
    · rw [hr1] at hle2 hm_sq h4mq hdm; simp at hle2 hm_sq h4mq hdm; omega
    · rw [hr2] at hle2 hm_sq h4mq hdm; simp at hle2 hm_sq h4mq hdm; omega
  omega

/-- Helper: adding a prefix of `p` elements and a suffix of `s` elements to a length-`L` block
    adds at most `(p + s) * (L + p + s)` distinct run sums. -/
private theorem distinctSumCount_shift_pad (L p s : Nat) (v : Nat → Nat) :
    distinctSumCount (p + L + s) v ≤
      distinctSumCount L (fun i => v (p + i)) + (p + s) * (p + L + s) := by
  let inner := allConsecSums L (fun i => v (p + i))
  let touchPref := (List.range p).flatMap (fun i =>
    (List.range (p + L + s - i)).map (fun d => rangeSum v i (d + 1)))
  let touchSuff := (List.range (p + L + s)).flatMap (fun i =>
    (List.range' (p + L) s).map (fun j => rangeSum v i (j + 1 - i)))
  have hcov : ∀ x ∈ allConsecSums (p + L + s) v, x ∈ inner ∨ x ∈ touchPref ++ touchSuff := by
    intro x hx
    obtain ⟨i, len, hlen1, hile, rfl⟩ := (mem_allConsecSums_iff (p + L + s) v x).mp hx
    by_cases hi : i < p
    · right
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_range.mpr hi, List.mem_map.mpr
        ⟨len - 1, List.mem_range.mpr (by omega), ?_⟩⟩
      have : len - 1 + 1 = len := by omega
      rw [this]
    · by_cases hj : i + len ≤ p + L
      · left
        apply (mem_allConsecSums_iff L (fun k => v (p + k)) _).mpr
        refine ⟨i - p, len, hlen1, by omega, ?_⟩
        have hshift : ∀ t, rangeSum (fun k => v (p + k)) (i - p) t = rangeSum v i t := by
          intro t; induction t with
          | zero => rfl
          | succ r ih =>
            simp only [rangeSum, ih]
            have : p + (i - p + r) = i + r := by omega
            rw [this]
        exact hshift len
      · right
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr
          ⟨i + len - 1, (mem_range'_iff (p + L) s (i + len - 1)).mpr ⟨by omega, by omega⟩, ?_⟩⟩
        have : i + len - 1 + 1 - i = len := by omega
        rw [this]
  have hunion := eraseDups_length_le_union _ inner (touchPref ++ touchSuff) hcov
  have hle_ts := eraseDups_length_le_list (touchPref ++ touchSuff)
  have htp_len : touchPref.length ≤ p * (p + L + s) := by
    have hgen : ∀ l : List Nat,
        (l.flatMap (fun i => (List.range (p + L + s - i)).map (fun d => rangeSum v i (d + 1)))).length ≤
        l.length * (p + L + s) := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
                   List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have := hgen (List.range p)
    rwa [List.length_range] at this
  have hts_len : touchSuff.length = (p + L + s) * s := by
    have := length_flatMap_const (List.range (p + L + s))
      (fun i => (List.range' (p + L) s).map (fun j => rangeSum v i (j + 1 - i))) s
      (fun _ _ => by simp)
    simpa [touchSuff] using this
  have htot : (touchPref ++ touchSuff).length ≤ (p + s) * (p + L + s) := by
    rw [List.length_append, hts_len, Nat.mul_comm (p + L + s) s, Nat.add_mul]
    omega
  exact Nat.le_trans hunion (Nat.add_le_add_left (Nat.le_trans hle_ts htot) _)

/-- **Theorem 3.3 (`pair_sum_n_one_third_sharpening`, `FAM-149 ✓` sharpening `CNT-18 ✓`):**
    Under the EXACT hypothesis of `E34DigitAdditiveDefect.pair_sum_n_zero_defect` (`CNT-18 ✓`, which
    proved `3/8 + 3/(4n)` from colour class 0 alone), the colour-level proof of `FAM-149`
    sharpens the ceiling to **`1/3 + O(1/n)`**:
      `3 · distinctSumCount (2m) π ≤ (2m)² + 14 · (2m)`. -/
theorem pair_sum_n_one_third_sharpening (m : Nat) (hm : 2 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π)
    (hpair :
      ((∀ j, j < m - 1 → π (2 * j) + π (2 * j + 1) = 2 * m) ∧
        π (2 * m - 2) = m ∧ π (2 * m - 1) = 2 * m) ∨
      (π 0 = m ∧ (∀ j, j < m - 1 → π (2 * j + 1) + π (2 * j + 2) = 2 * m) ∧
        π (2 * m - 1) = 2 * m)) :
    3 * distinctSumCount (2 * m) π ≤ (2 * m) * (2 * m) + 14 * (2 * m) := by
  -- Extract the contiguous length `2 * (m - 1)` paired block with pair sum `C = 2 * m`!
  have hcore : ∀ (p s : Nat), p + s = 2 →
      (∀ a < m - 1, π (p + 2 * a) + π (p + 2 * a + 1) = 2 * m) →
      (∀ i < 2 * (m - 1), 1 ≤ π (p + i) ∧ π (p + i) < 2 * m) →
      3 * distinctSumCount (2 * m) π ≤ (2 * m) * (2 * m) + 14 * (2 * m) := by
    intro p s hps hpr hbnd
    let m' := m - 1
    let w : Nat → Nat := fun i => π (p + i)
    have h2m_eq : p + 2 * m' + s = 2 * m := by omega
    have hpad := distinctSumCount_shift_pad (2 * m') p s π
    rw [h2m_eq, hps] at hpad
    change distinctSumCount (2 * m) π ≤ distinctSumCount (2 * m') w + 2 * (2 * m) at hpad
    have hcap := flat_colour_level_exact_cap m' (2 * m) (by omega) w hbnd
      (fun a ha => by
        dsimp only [w]
        have : p + (2 * a + 1) = p + 2 * a + 1 := by omega
        rw [this]; exact hpr a ha)
      (m' / 3) (Nat.div_le_self m' 3)
    let q := m' / 3
    let r := m' % 3
    have hdm : 3 * q + r = m' := by have := Nat.div_add_mod m' 3; omega
    have hr_lt : r < 3 := Nat.mod_lt m' (by decide)
    have h2m_m' : 2 * m - 1 ≤ 2 * m' + 1 := by omega
    have hcap2 : 2 * distinctSumCount (2 * m') w ≤
        2 * m' + 2 * (q + 1) * (2 * m' + 1) + 3 * ((m' - q) * (m' - 1 - q)) :=
      Nat.le_trans hcap (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * (q + 1)) h2m_m') _) _)
    have hmq1 : (m' - q) * (m' - 1 - q) ≤ (2 * q + r) * (2 * q + r) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq1 : (2 * q + r) * (2 * q + r) = 4 * (q * q) + 4 * r * q + r * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 2 * q * (2 * q) = 4 * (q * q) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      have a2 : 2 * q * r = 2 * r * q := by ac_rfl
      have a3 : r * (2 * q) = 2 * r * q := by ac_rfl
      have a4 : 2 * r * q + 2 * r * q = 4 * r * q := by rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hle2 : (m' - q) * (m' - 1 - q) ≤ 4 * (q * q) + 4 * r * q + r * r := hsq1 ▸ hmq1
    have hm_sq : (2 * m) * (2 * m) ≥ (2 * m') * (2 * m') :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm'_sq : (2 * m') * (2 * m') = 36 * (q * q) + 24 * r * q + 4 * (r * r) := by
      rw [← hdm]
      have h2m' : 2 * (3 * q + r) = 6 * q + 2 * r := by omega
      rw [h2m', Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 6 * q * (6 * q) = 36 * (q * q) := by rw [show (36 : Nat) = 6 * 6 from rfl]; ac_rfl
      have a2 : 6 * q * (2 * r) = 12 * r * q := by rw [show (12 : Nat) = 6 * 2 from rfl]; ac_rfl
      have a3 : 2 * r * (6 * q) = 12 * r * q := by rw [show (12 : Nat) = 2 * 6 from rfl]; ac_rfl
      have a4 : 2 * r * (2 * r) = 4 * (r * r) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      have a5 : 12 * r * q + 12 * r * q = 24 * r * q := by rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hterm : 2 * (q + 1) * (2 * m' + 1) = 12 * (q * q) + 4 * r * q + 14 * q + 4 * r + 2 := by
      rw [← hdm]
      have h1 : 2 * (q + 1) = 2 * q + 2 := by omega
      have h2 : 2 * (3 * q + r) + 1 = 6 * q + (2 * r + 1) := by omega
      rw [h1, h2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 2 * q * (6 * q) = 12 * (q * q) := by rw [show (12 : Nat) = 2 * 6 from rfl]; ac_rfl
      have a2 : 2 * q * (2 * r) = 4 * r * q := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      rw [a1, a2]; omega
    have hpoly : 3 * (2 * m' + 2 * (q + 1) * (2 * m' + 1) + 3 * ((m' - q) * (m' - 1 - q))) ≤
        2 * ((2 * m) * (2 * m) + 8 * (2 * m)) := by
      have hm_eq : m = m' + 1 := by omega
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr0 | hr1 | hr2
      · rw [hr0] at hle2 hm'_sq hterm hdm; simp at hle2 hm'_sq hterm hdm; omega
      · rw [hr1] at hle2 hm'_sq hterm hdm; simp at hle2 hm'_sq hterm hdm; omega
      · rw [hr2] at hle2 hm'_sq hterm hdm; simp at hle2 hm'_sq hterm hdm; omega
    omega
  rcases hpair with ⟨hp0, hlast0, hlast1⟩ | ⟨hfirst, hp1, hlast1⟩
  · apply hcore 0 2 rfl
    · intro a ha; simpa using hp0 a ha
    · intro i hi
      have hb := hp.1 i (by omega)
      have hne : π i ≠ 2 * m := by
        intro heq
        have hinj := hp.2.1 i (2 * m - 1) (by omega) (by omega) (heq.trans hlast1.symm)
        omega
      simpa using (⟨hb.1, by omega⟩ : 1 ≤ π i ∧ π i < 2 * m)
  · apply hcore 1 1 rfl
    · intro a ha
      have h2 : 1 + 2 * a + 1 = 2 * a + 2 := by omega
      have h1 : 1 + 2 * a = 2 * a + 1 := by omega
      rw [h2, h1]; exact hp1 a ha
    · intro i hi
      have hb := hp.1 (1 + i) (by omega)
      have hne : π (1 + i) ≠ 2 * m := by
        intro heq
        have hinj := hp.2.1 (1 + i) (2 * m - 1) (by omega) (by omega) (heq.trans hlast1.symm)
        omega
      exact ⟨hb.1, by omega⟩

/-- **Theorem 3.4 (`odd_flat_colour_separation`, `FAM-149 ✓` §4):**
    When every entry `v i` is odd (the odd problem `2π(i) + 1`) and every adjacent pair has
    constant sum `C` (necessarily even), element runs (`2a → 2b + 1` and `2a + 1 → 2b`)
    strictly land on ODD sums, while whole-pair (`2a → 2b`) and difference (`2a + 1 → 2b + 1`)
    runs strictly land on EVEN sums — so element and difference runs never collide. -/
theorem odd_flat_colour_separation (m C : Nat) (v : Nat → Nat)
    (hodd : ∀ i < 2 * m, v i % 2 = 1)
    (hpair : ∀ a < m, v (2 * a) + v (2 * a + 1) = C) :
    (m ≥ 1 → C % 2 = 0) ∧
    (∀ a b, a < b → b ≤ m → (rangeSum v (2 * a) (2 * b - 2 * a)) % 2 = 0) ∧
    (∀ a b, a < b → b < m → (rangeSum v (2 * a + 1) (2 * b - 2 * a)) % 2 = 0) ∧
    (∀ a b, a ≤ b → b < m → (rangeSum v (2 * a) (2 * b + 1 - 2 * a)) % 2 = 1) ∧
    (∀ a b, a < b → b ≤ m → (rangeSum v (2 * a + 1) (2 * b - (2 * a + 1))) % 2 = 1) := by
  have hCeven : m ≥ 1 → C % 2 = 0 := fun hm => by
    have h0 := hpair 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at h0
    have h1 := hodd 0 (by omega)
    have h2 := hodd 1 (by omega)
    omega
  have hpre_even : ∀ k ≤ m, (rangeSum v 0 (2 * k)) % 2 = 0 := by
    intro k hk
    by_cases hm0 : m = 0
    · have hk0 : k = 0 := by omega
      subst hk0; simp [rangeSum]
    · rw [rangeSum_paired_even v m C hpair k hk]
      have := hCeven (by omega)
      rw [Nat.mul_mod, this]; simp
  have hpre_odd : ∀ k < m, (rangeSum v 0 (2 * k + 1)) % 2 = 1 := by
    intro k hk
    have h1 := hpre_even k (by omega)
    have h2 := hodd (2 * k) (by omega)
    have h3 := rangeSum_add v 0 (2 * k) 1
    rw [Nat.zero_add] at h3
    have h4 : rangeSum v (2 * k) 1 = v (2 * k) := by simp [rangeSum]
    rw [h3, h4]; omega
  refine ⟨hCeven, ?_, ?_, ?_, ?_⟩
  · intro a b hab hbm
    have h := rangeSum_split v (2 * a) (2 * b) (by omega)
    have ha := hpre_even a (by omega); have hb := hpre_even b hbm; omega
  · intro a b hab hbm
    have h := rangeSum_split v (2 * a + 1) (2 * b + 1) (by omega)
    have hsub : 2 * b + 1 - (2 * a + 1) = 2 * b - 2 * a := by omega
    rw [hsub] at h
    have ha := hpre_odd a (by omega); have hb := hpre_odd b hbm; omega
  · intro a b hab hbm
    have h := rangeSum_split v (2 * a) (2 * b + 1) (by omega)
    have ha := hpre_even a (by omega); have hb := hpre_odd b hbm; omega
  · intro a b hab hbm
    have h := rangeSum_split v (2 * a + 1) (2 * b) (by omega)
    have ha := hpre_odd a (by omega); have hb := hpre_even b hbm; omega

/-! ============================================================================
    SECTION 4: `BND-16 ✓` & `FAM-39 ✓` — Constant `L`-Block-Sum Cap (`1/2 - 1/(2L²)`)
               and Exact Odd-Problem Welch Pairs (`3n²/8 + 3n/4`)
    ============================================================================ -/

private theorem rangeSum_const_L_block (L m C : Nat) (v : Nat → Nat)
    (hblk : ∀ b < m, rangeSum v (L * b) L = C) (k : Nat) (hk : k ≤ m) :
    rangeSum v 0 (L * k) = k * C := by
  induction k with
  | zero => simp [rangeSum]
  | succ r ih =>
    have h1 := rangeSum_add v 0 (L * r) L
    rw [Nat.zero_add] at h1
    have hmul : L * (r + 1) = L * r + L := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, h1, ih (by omega), hblk r (by omega), Nat.add_mul, Nat.one_mul]

/-- **Theorem 4.1 (`const_L_block_sum_cap`, `FAM-39 ✓`):**
    For EVERY `L ≥ 1`, `m ≥ 1`, `C : Nat`, and ANY sequence `v : Nat → Nat` whose aligned
    `L`-blocks all sum to `C` (`rangeSum v (L * b) L = C` for `b < m`),
      `2 · distinctSumCount (L * m) v + m · (m - 1) ≤ (L * m) · (L * m + 1)`,
    i.e., `S ≤ (1/2 - 1/(2 L²)) n² + O(n)` (`3/8` for `L = 2`, `4/9` for `L = 3`, `15/32` for `L = 4`). -/
theorem const_L_block_sum_cap (L m C : Nat) (hL : 1 ≤ L) (v : Nat → Nat)
    (hblk : ∀ b < m, rangeSum v (L * b) L = C) :
    2 * distinctSumCount (L * m) v + m * (m - 1) ≤ (L * m) * (L * m + 1) := by
  let n := L * m
  let allPairs := (List.range n).flatMap (fun i =>
    (List.range (n - i)).map (fun d => (i, d + 1)))
  let isBlockRun (p : Nat × Nat) : Bool := decide (p.1 % L = 0 ∧ p.2 % L = 0)
  let nonBlkRuns := allPairs.filter (fun p => !isBlockRun p)
  let blkVals := (List.range' 1 m).map (fun k => k * C)
  let cover := blkVals ++ nonBlkRuns.map (fun p => rangeSum v p.1 p.2)
  have hall_len : 2 * allPairs.length = n * (n + 1) := by
    have hgen : ∀ k, 2 * ((List.range k).flatMap (fun i => (List.range (n - i)).map (fun d => (i, d + 1)))).length =
        2 * ((List.range k).map (fun i => n - i)).sum := by
      intro k; induction k with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, List.length_map, List.length_range,
            List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
            Nat.add_zero, Nat.mul_add, ih, ← Nat.mul_add]
    rw [show allPairs.length = ((List.range n).flatMap (fun i => (List.range (n - i)).map (fun d => (i, d + 1)))).length from rfl, hgen n]
    exact sum_desc_range n
  -- Count block runs inside `allPairs`:
  let blkPairsFull := (List.range m).flatMap (fun a =>
    (List.range' (a + 1) (m - a)).map (fun b => (L * a, L * (b - a))))
  have hblkF_nd : blkPairsFull.Nodup := by
    apply nodup_flatMap_disj (List.range m) _ List.nodup_range
    · intro a _
      exact nodup_map_inj _ _ (range'_nodup (a + 1) (m - a)) (fun b1 hb1 b2 hb2 heq => by
        have h1 := (mem_range'_iff (a + 1) (m - a) b1).mp hb1
        have h2 := (mem_range'_iff (a + 1) (m - a) b2).mp hb2
        have hsub : b1 - a = b2 - a := Nat.eq_of_mul_eq_mul_left hL (congrArg Prod.snd heq)
        omega)
    · intro a1 _ a2 _ hne p hp1 hp2
      obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨b2, _, heq⟩ := List.mem_map.mp hp2
      exact hne (Nat.eq_of_mul_eq_mul_left hL (congrArg Prod.fst heq.symm))
  have hblkF_sub : ∀ p ∈ blkPairsFull, p ∈ allPairs.filter isBlockRun := by
    intro p hp
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have ha_lt := List.mem_range.mp ha
    have hbb := (mem_range'_iff (a + 1) (m - a) b).mp hb
    have hba : 1 ≤ b - a := by omega
    have hlen_pos : 1 ≤ L * (b - a) := Nat.mul_pos hL hba
    have hsum_le : L * a + L * (b - a) ≤ L * m := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      exact Nat.mul_le_mul_left L (by omega)
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨L * a, List.mem_range.mpr (by
          have : L * a < L * b := Nat.mul_lt_mul_of_pos_left (by omega) hL
          have : L * b ≤ L * m := Nat.mul_le_mul_left L (by omega)
          omega),
        List.mem_map.mpr ⟨L * (b - a) - 1, List.mem_range.mpr (by omega), ?_⟩⟩
      ext
      · rfl
      · dsimp only; omega
    · simp only [isBlockRun, decide_eq_true_eq]
      exact ⟨Nat.mul_mod_right L a, Nat.mul_mod_right L (b - a)⟩
  have hblkF_len : 2 * blkPairsFull.length = m * (m + 1) := by
    have hgen : ∀ k, 2 * ((List.range k).flatMap (fun a =>
        (List.range' (a + 1) (m - a)).map (fun b => (L * a, L * (b - a))))).length =
        2 * ((List.range k).map (fun a => m - a)).sum := by
      intro k; induction k with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, List.length_map, List.length_range',
            List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
            Nat.add_zero, Nat.mul_add, ih, ← Nat.mul_add]
    rw [show blkPairsFull.length = ((List.range m).flatMap (fun a =>
        (List.range' (a + 1) (m - a)).map (fun b => (L * a, L * (b - a))))).length from rfl, hgen m]
    exact sum_desc_range m
  have hfilt_split : (allPairs.filter isBlockRun).length + nonBlkRuns.length = allPairs.length := by
    have hgen : ∀ (l : List (Nat × Nat)) (p : Nat × Nat → Bool),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro l p; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        cases p a <;> simp <;> omega
    exact hgen allPairs isBlockRun
  have hblkF_le := nodup_length_le_of_subset blkPairsFull (allPairs.filter isBlockRun) hblkF_nd hblkF_sub
  -- Every sum in `allConsecSums (L * m) v` lies in `cover`!
  have hcov : ∀ s ∈ allConsecSums (L * m) v, s ∈ cover := by
    intro s hs
    obtain ⟨i, len, hlen1, hile, rfl⟩ := (mem_allConsecSums_iff (L * m) v s).mp hs
    have hp_mem : (i, len) ∈ allPairs := by
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr
        ⟨len - 1, List.mem_range.mpr (by omega), ?_⟩⟩
      ext
      · rfl
      · dsimp only; omega
    by_cases hbr : isBlockRun (i, len) = true
    · apply List.mem_append_left
      simp only [isBlockRun, decide_eq_true_eq] at hbr
      let a := i / L
      let d := len / L
      have hi_eq : i = L * a := by
        have h := Nat.div_add_mod i L; rw [hbr.1, Nat.add_zero] at h; exact h.symm
      have hlen_eq : len = L * d := by
        have h := Nat.div_add_mod len L; rw [hbr.2, Nat.add_zero] at h; exact h.symm
      have hd_pos : 1 ≤ d := by
        by_cases hd0 : d = 0
        · rw [hd0, Nat.mul_zero] at hlen_eq; omega
        · exact Nat.pos_of_ne_zero hd0
      have had_le : a + d ≤ m := by
        have hmul : L * (a + d) ≤ L * m := by rw [Nat.mul_add, ← hi_eq, ← hlen_eq]; exact hile
        exact Nat.le_of_mul_le_mul_left hmul hL
      have hsum_eq : rangeSum v i len = d * C := by
        have hsp := rangeSum_split v (L * a) (L * (a + d)) (Nat.mul_le_mul_left L (by omega))
        have hsub : L * (a + d) - L * a = L * d := by rw [Nat.mul_add]; omega
        rw [hsub, rangeSum_const_L_block L m C v hblk a (by omega),
            rangeSum_const_L_block L m C v hblk (a + d) had_le, Nat.add_mul] at hsp
        rw [hi_eq, hlen_eq]; omega
      rw [hsum_eq]
      have hd_le_m : d ≤ m := Nat.le_trans (Nat.le_add_left d a) had_le
      exact List.mem_map.mpr ⟨d, (mem_range'_iff 1 m d).mpr ⟨hd_pos, by omega⟩, rfl⟩
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨(i, len), List.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
      simp [hbr]
  have hle_cov : distinctSumCount (L * m) v ≤ cover.length :=
    nodup_length_le_of_subset (allConsecSums (L * m) v).eraseDups cover
      (eraseDups_nodup _) (fun x hx => hcov x ((mem_eraseDups_iff _ x).mp hx))
  have hcov_len : cover.length = m + nonBlkRuns.length := by
    simp [cover, blkVals, List.length_append, List.length_map, List.length_range']
  have hm_diff : m * (m - 1) + 2 * m = m * (m + 1) := by
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add (r + 1) r 2, Nat.mul_comm (r + 1) 2]
  have hblk_eq : 2 * blkPairsFull.length = m * (m - 1) + 2 * m := hblkF_len.trans hm_diff.symm
  dsimp only [n] at hall_len
  omega

/-! ### Odd-Problem Welch Pairs (`BND-16 ✓` & `FAM-39 ✓` Exact Attainment) -/

/-- Pure Core-Lean primality predicate. -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

/-- Primitive root modulo `p`: `1 ≤ g < p`, `g^(p-1) ≡ 1 (mod p)`, and `g^d ≢ 1 (mod p)`
    for all `1 ≤ d < p - 1`. -/
def IsPrimRoot (p g : Nat) : Prop :=
  1 ≤ g ∧ g < p ∧ g ^ (p - 1) % p = 1 ∧ ∀ d, 1 ≤ d → d < p - 1 → g ^ d % p ≠ 1

def checkPrimeNat (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d => decide (p % d ≠ 0))

def checkPrimRoot (p g : Nat) : Bool :=
  decide (1 ≤ g) && decide (g < p) && decide (g ^ (p - 1) % p = 1) &&
  (List.range' 1 (p - 2)).all (fun d => decide (g ^ d % p ≠ 1))

theorem checkPrimeNat_sound (p : Nat) (h : checkPrimeNat p = true) : PrimeNat p := by
  unfold checkPrimeNat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun d hd1 hd2 => h.2 d ((mem_range'_iff 2 (p - 2) d).mpr ⟨hd1, by omega⟩)⟩

theorem checkPrimRoot_sound (p g : Nat) (h : checkPrimRoot p g = true) : IsPrimRoot p g := by
  unfold checkPrimRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun d hd1 hd2 =>
    h.2 d ((mem_range'_iff 1 (p - 2) d).mpr ⟨hd1, by omega⟩)⟩

/-- Euclid's lemma (prime divides product → prime divides a factor), pure Core `Nat`. -/
private theorem prime_dvd_mul {p a b : Nat} (hp : PrimeNat p) (hdvd : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  -- Use Bezout via `Nat.gcd`! If `a % p ≠ 0`, then `Nat.gcd a p = 1`.
  by_cases ha : a % p = 0
  · exact Or.inl ha
  · right
    have hp2 : 2 ≤ p := hp.1
    have hgcd1 : Nat.gcd a p = 1 := by
      let g := Nat.gcd a p
      have hgp : p % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a p)
      have hga : a % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a p)
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a (by omega)
      have hg_le : g ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a p)
      by_cases hge : g = p
      · rw [hge] at hga; exact absurd hga ha
      · by_cases hg2 : 2 ≤ g
        · exact absurd hgp (hp.2 g hg2 (by omega))
        · omega
    -- If `Nat.gcd a p = 1` and `p ∣ a * b`, then `p ∣ b` via `Nat.Coprime.dvd_of_dvd_mul_left`!
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd1
    have hpdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hdvd
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hpdvd)

/-- Distinctness of `g^k mod p` for `0 ≤ k < p - 1`, and Costas property of Welch pairs. -/
private theorem primRoot_pow_inj {p g : Nat} (hp : PrimeNat p) (hpr : IsPrimRoot p g)
    {a b : Nat} (ha : a < p - 1) (hb : b < p - 1) (heq : g ^ a % p = g ^ b % p) :
    a = b := by
  have hpow_nz : ∀ k, g ^ k % p ≠ 0 := by
    intro k; induction k with
    | zero => simp; have := hp.1; omega
    | succ r ih =>
      rw [Nat.pow_succ]
      intro h0
      rcases prime_dvd_mul hp h0 with h1 | h2
      · exact ih h1
      · rw [Nat.mod_eq_of_lt hpr.2.1] at h2; have := hpr.1; omega
  have hlt_contra : ∀ u v, u < v → v < p - 1 → g ^ u % p = g ^ v % p → False := by
    intro u v huv hv hmod
    have hsub : v = u + (v - u) := by omega
    have h1 : (g ^ u * (g ^ (v - u) + p - 1)) % p = 0 := by
      have hpow_ge : 1 ≤ g ^ (v - u) := Nat.pow_pos hpr.1
      have hexp : g ^ u * (g ^ (v - u) + p - 1) + g ^ u = g ^ v + g ^ u * p := by
        have ha : g ^ u * (g ^ (v - u) + p - 1) + g ^ u = g ^ u * (g ^ (v - u) + p) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        rw [ha, Nat.mul_add, ← Nat.pow_add, ← hsub]
      have hmod1 : (g ^ u * (g ^ (v - u) + p - 1) + g ^ u) % p = g ^ u % p := by
        rw [hexp, Nat.add_mul_mod_self_right, hmod]
      have hmod2 : (g ^ u * (g ^ (v - u) + p - 1) + g ^ u) % p =
          ((g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p) % p := Nat.add_mod _ _ _
      rw [hmod1] at hmod2
      have hp_pos : 0 < p := by have := hp.1; omega
      have hm1 := Nat.mod_lt (g ^ u * (g ^ (v - u) + p - 1)) hp_pos
      have hm2 := Nat.mod_lt (g ^ u) hp_pos
      by_cases h0 : (g ^ u * (g ^ (v - u) + p - 1)) % p = 0
      · exact h0
      · have hlt_or : (g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p < p ∨
            p ≤ (g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p := by omega
        rcases hlt_or with hsmall | hbig
        · rw [Nat.mod_eq_of_lt hsmall] at hmod2; omega
        · have heq2 : ((g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p) % p =
              (g ^ u * (g ^ (v - u) + p - 1)) % p + g ^ u % p - p := by
            rw [Nat.mod_eq_sub_mod hbig, Nat.mod_eq_of_lt (by omega)]
          rw [heq2] at hmod2; omega
    rcases prime_dvd_mul hp h1 with hgu | hgd
    · exact hpow_nz u hgu
    · have hpow_ge : 1 ≤ g ^ (v - u) := Nat.pow_pos hpr.1
      have hmod_gd : g ^ (v - u) % p = 1 := by
        have hsum : (g ^ (v - u) + p - 1) + 1 = g ^ (v - u) + p := by omega
        have hstep : ((g ^ (v - u) + p - 1) + 1) % p = 1 := by
          rw [Nat.add_mod, hgd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        rw [hsum, Nat.add_mod_right] at hstep
        exact hstep
      exact hpr.2.2.2 (v - u) (by omega) (by omega) hmod_gd
  by_cases h1 : a < b
  · exact absurd heq (hlt_contra a b h1 hb)
  · by_cases h2 : b < a
    · exact absurd heq.symm (hlt_contra b a h2 ha)
    · omega

/-- Welch permutation on `{0, …, 2(p - 1) - 1}`:
    `2k ↦ g^(k + 1) mod p`, `2k + 1 ↦ (2(p - 1) + 1) - (g^(k + 1) mod p)`. -/
def welchPerm (p g i : Nat) : Nat :=
  let m := p - 1
  let y := g ^ (i / 2 + 1) % p
  if i % 2 = 0 then y else 2 * m + 1 - y

/-- Odd-problem reading `2 · welchPerm p g i + 1` in `{3, 5, …, 4(p - 1) + 1}`. -/
def welchOdd (p g i : Nat) : Nat := 2 * welchPerm p g i + 1

theorem welchPerm_isPerm (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) :
    IsPerm (2 * (p - 1)) (welchPerm p g) := by
  let m := p - 1
  have hy_pos : ∀ k < m, 1 ≤ g ^ (k + 1) % p ∧ g ^ (k + 1) % p ≤ m := by
    intro k hk
    have hlt : g ^ (k + 1) % p < p := Nat.mod_lt _ (by omega)
    have hnz : g ^ (k + 1) % p ≠ 0 := by
      have hgen : ∀ r, g ^ r % p ≠ 0 := by
        intro r; induction r with
        | zero => simp; omega
        | succ t ih =>
          rw [Nat.pow_succ]; intro h0
          rcases prime_dvd_mul hp h0 with h1 | h2
          · exact ih h1
          · rw [Nat.mod_eq_of_lt hpr.2.1] at h2; have := hpr.1; omega
      exact hgen (k + 1)
    exact ⟨by omega, by omega⟩
  have hy_inj : ∀ a b, a < m → b < m → g ^ (a + 1) % p = g ^ (b + 1) % p → a = b := by
    intro a b ha hb heq
    by_cases ha_top : a = m - 1
    · by_cases hb_top : b = m - 1
      · rw [ha_top, hb_top]
      · rw [ha_top, show m - 1 + 1 = p - 1 by omega, hpr.2.2.1] at heq
        exact absurd heq.symm (hpr.2.2.2 (b + 1) (by omega) (by omega))
    · by_cases hb_top : b = m - 1
      · rw [hb_top, show m - 1 + 1 = p - 1 by omega, hpr.2.2.1] at heq
        exact absurd heq (hpr.2.2.2 (a + 1) (by omega) (by omega))
      · have heq' := primRoot_pow_inj hp hpr (by omega : a + 1 < p - 1) (by omega : b + 1 < p - 1) heq
        omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold welchPerm
    have hk : i / 2 < m := by omega
    have hy := hy_pos (i / 2) hk
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceIte]; exact ⟨hy.1, by omega⟩
    · simp only [hev, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · intro i j hi hj heq
    unfold welchPerm at heq
    have hki : i / 2 < m := by omega
    have hkj : j / 2 < m := by omega
    have hyi := hy_pos (i / 2) hki
    have hyj := hy_pos (j / 2) hkj
    by_cases hei : i % 2 = 0 <;> by_cases hej : j % 2 = 0
    · simp only [hei, hej, ↓reduceIte] at heq
      have := hy_inj (i / 2) (j / 2) hki hkj heq; omega
    · simp only [hei, hej, ↓reduceIte] at heq; omega
    · simp only [hei, hej, ↓reduceIte] at heq; omega
    · simp only [hei, hej, ↓reduceIte] at heq
      have hyeq : g ^ (i / 2 + 1) % p = g ^ (j / 2 + 1) % p := by omega
      have := hy_inj (i / 2) (j / 2) hki hkj hyeq; omega
  · intro y hy1 hy2
    have hsurj := surj_of_inj_range m (fun k => g ^ (k + 1) % p) hy_pos hy_inj
    by_cases hle : y ≤ m
    · obtain ⟨k, hk, hval⟩ := hsurj y hy1 hle
      refine ⟨2 * k, by omega, ?_⟩
      unfold welchPerm
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]; exact hval
    · obtain ⟨k, hk, hval⟩ := hsurj (2 * m + 1 - y) (by omega) (by omega)
      refine ⟨2 * k + 1, by omega, ?_⟩
      unfold welchPerm
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [hval]; omega

/-- **Theorem 4.2 (`odd_welch_pairs_exact`, `BND-16 ✓` & `FAM-39 ✓`):**
    For EVERY odd prime `p` and EVERY primitive root `g` modulo `p`, the Welch-pair
    permutation `welchPerm p g` of `{1, …, 2(p - 1)}` has odd-problem run-sum count
      `2 · distinctSumCount (2(p - 1)) (welchOdd p g) = 3 · (p - 1) · p`,
    equivalently `8 · S_odd(n) = 3n² + 6n` (`S_odd(n) = 3n²/8 + 3n/4`), attaining
    `FAM-39`'s constant-pair-sum ceiling with **EXACT EQUALITY**! -/
theorem odd_welch_pairs_exact (p g : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p) (hpr : IsPrimRoot p g) :
    IsPerm (2 * (p - 1)) (welchPerm p g) ∧
    2 * distinctSumCount (2 * (p - 1)) (welchOdd p g) = 3 * (p - 1) * p := by
  let m := p - 1
  let C := 4 * m + 4
  let v := welchOdd p g
  have hperm := welchPerm_isPerm p g hp hp3 hpr
  have hy_pos : ∀ k < m, 1 ≤ g ^ (k + 1) % p ∧ g ^ (k + 1) % p ≤ m := by
    intro k hk
    have hlt : g ^ (k + 1) % p < p := Nat.mod_lt _ (by omega)
    have hnz : g ^ (k + 1) % p ≠ 0 := by
      have hgen : ∀ r, g ^ r % p ≠ 0 := by
        intro r; induction r with
        | zero => simp; omega
        | succ t ih =>
          rw [Nat.pow_succ]; intro h0
          rcases prime_dvd_mul hp h0 with h1 | h2
          · exact ih h1
          · rw [Nat.mod_eq_of_lt hpr.2.1] at h2; have := hpr.1; omega
      exact hgen (k + 1)
    exact ⟨by omega, by omega⟩
  have hy_inj : ∀ a b, a < m → b < m → g ^ (a + 1) % p = g ^ (b + 1) % p → a = b := by
    intro a b ha hb heq
    by_cases ha_top : a = m - 1
    · by_cases hb_top : b = m - 1
      · rw [ha_top, hb_top]
      · rw [ha_top, show m - 1 + 1 = p - 1 by omega, hpr.2.2.1] at heq
        exact absurd heq.symm (hpr.2.2.2 (b + 1) (by omega) (by omega))
    · by_cases hb_top : b = m - 1
      · rw [hb_top, show m - 1 + 1 = p - 1 by omega, hpr.2.2.1] at heq
        exact absurd heq (hpr.2.2.2 (a + 1) (by omega) (by omega))
      · have := primRoot_pow_inj hp hpr (by omega : a + 1 < p - 1) (by omega : b + 1 < p - 1) heq
        omega
  have hv_even_val : ∀ k < m, v (2 * k) = 2 * (g ^ (k + 1) % p) + 1 := by
    intro k _
    simp [v, welchOdd, welchPerm]
  have hv_odd_val : ∀ k < m, v (2 * k + 1) = C - v (2 * k) := by
    intro k hk
    have hy := hy_pos k hk
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [v, welchOdd, welchPerm, hdiv, hmod, show ¬(1 = 0) by decide, ↓reduceIte]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  have hpair : ∀ k < m, v (2 * k) + v (2 * k + 1) = C := by
    intro k hk
    have hy := hy_pos k hk
    rw [hv_odd_val k hk, hv_even_val k hk]; omega
  -- Upper bound from Theorem 4.1 (`const_L_block_sum_cap` at `L = 2`)!
  have hub : 2 * distinctSumCount (2 * m) v ≤ 3 * m * (m + 1) := by
    have hblk : ∀ b < m, rangeSum v (2 * b) 2 = C := by
      intro b hb; simp [rangeSum]; exact hpair b hb
    have hcap := const_L_block_sum_cap 2 m C (by decide) v hblk
    have h1 : (2 * m) * (2 * m + 1) = 4 * (m * m) + 2 * m := by
      rw [Nat.mul_add, Nat.mul_one]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    have h2 : m * (m - 1) + m = m * m := by
      cases m with
      | zero => simp
      | succ r => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one]
    have h3 : 3 * m * (m + 1) = 3 * (m * m) + 3 * m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega
  -- Lower bound: construct the 4 pairwise-disjoint `Nodup` lists of types A, B, C, D!
  -- Type A: (j - i) * C + x_j (0 ≤ i ≤ j < m), odd, mod C in (0, C/2)
  let listA := (List.range m).flatMap (fun i =>
    (List.range' i (m - i)).map (fun j => (j - i) * C + v (2 * j)))
  -- Type B: (j - i - 1) * C + (C - x_i) (0 ≤ i < j ≤ m), odd, mod C in (C/2, C)
  let listB := (List.range m).flatMap (fun i =>
    (List.range' (i + 1) (m - i)).map (fun j => (j - i - 1) * C + (C - v (2 * i))))
  -- Type C: k * C (1 ≤ k ≤ m), even, mod C = 0
  let listC := (List.range' 1 m).map (fun k => k * C)
  -- Type D: (j - i) * C + x_j - x_i (0 ≤ i < j < m), even, mod C ≠ 0 (Costas property!)
  let listD := (List.range m).flatMap (fun i =>
    (List.range' (i + 1) (m - (i + 1))).map (fun j => (j - i) * C + v (2 * j) - v (2 * i)))
  have hx_rng : ∀ k < m, 3 ≤ v (2 * k) ∧ v (2 * k) ≤ 2 * m + 1 ∧ v (2 * k) % 2 = 1 := by
    intro k hk
    rw [hv_even_val k hk]
    have hy := hy_pos k hk
    exact ⟨by omega, by omega, by omega⟩
  -- Every element of listA, listB, listC, listD is in `allConsecSums (2 * m) v`
  have hA_sub : ∀ s ∈ listA, s ∈ allConsecSums (2 * m) v := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hi_lt := List.mem_range.mp hi
    have hjb := (mem_range'_iff i (m - i) j).mp hj
    apply (mem_allConsecSums_iff (2 * m) v _).mpr
    refine ⟨2 * i, 2 * j + 1 - 2 * i, by omega, by omega, ?_⟩
    rw [rangeSum_eq_sub v (2 * i) (2 * j + 1) (by omega),
        rangeSum_paired_odd v m C hpair j (by omega),
        rangeSum_paired_even v m C hpair i (by omega)]
    have : i * C ≤ j * C := Nat.mul_le_mul_right C (by omega)
    rw [Nat.sub_mul]; omega
  have hB_sub : ∀ s ∈ listB, s ∈ allConsecSums (2 * m) v := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hi_lt := List.mem_range.mp hi
    have hjb := (mem_range'_iff (i + 1) (m - i) j).mp hj
    have hx := hx_rng i hi_lt
    apply (mem_allConsecSums_iff (2 * m) v _).mpr
    refine ⟨2 * i + 1, 2 * j - (2 * i + 1), by omega, by omega, ?_⟩
    rw [rangeSum_eq_sub v (2 * i + 1) (2 * j) (by omega),
        rangeSum_paired_even v m C hpair j (by omega),
        rangeSum_paired_odd v m C hpair i (by omega)]
    have h1 : (j - i - 1) * C + C = (j - i) * C := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : i * C + (j - i) * C = j * C := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    omega
  have hC_sub : ∀ s ∈ listC, s ∈ allConsecSums (2 * m) v := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    have hkb := (mem_range'_iff 1 m k).mp hk
    apply (mem_allConsecSums_iff (2 * m) v _).mpr
    refine ⟨0, 2 * k, by omega, by omega, ?_⟩
    exact rangeSum_paired_even v m C hpair k (by omega)
  have hD_sub : ∀ s ∈ listD, s ∈ allConsecSums (2 * m) v := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hi_lt := List.mem_range.mp hi
    have hjb := (mem_range'_iff (i + 1) (m - (i + 1)) j).mp hj
    apply (mem_allConsecSums_iff (2 * m) v _).mpr
    refine ⟨2 * i + 1, 2 * j + 1 - (2 * i + 1), by omega, by omega, ?_⟩
    rw [rangeSum_eq_sub v (2 * i + 1) (2 * j + 1) (by omega),
        rangeSum_paired_odd v m C hpair j (by omega),
        rangeSum_paired_odd v m C hpair i (by omega)]
    have h2 : i * C + (j - i) * C = j * C := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    omega
  -- Nodup of listA, listB, listC, listD!
  have hA_inj : ∀ i1 j1 i2 j2, i1 ≤ j1 → j1 < m → i2 ≤ j2 → j2 < m →
      (j1 - i1) * C + v (2 * j1) = (j2 - i2) * C + v (2 * j2) → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 hij1 hj1 hij2 hj2 heq
    have hx1 := hx_rng j1 hj1; have hx2 := hx_rng j2 hj2
    have hmod1 : ((j1 - i1) * C + v (2 * j1)) % C = v (2 * j1) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : ((j2 - i2) * C + v (2 * j2)) % C = v (2 * j2) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hveq : v (2 * j1) = v (2 * j2) := by rw [← hmod1, heq, hmod2]
    rw [hv_even_val j1 hj1, hv_even_val j2 hj2] at hveq
    have hj_eq : j1 = j2 := hy_inj j1 j2 hj1 hj2 (by omega)
    subst hj_eq
    have hmul : (j1 - i1) * C = (j1 - i2) * C := by omega
    have hsub : j1 - i1 = j1 - i2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < C) hmul
    exact ⟨by omega, rfl⟩
  have hA_nd : listA.Nodup := by
    apply nodup_flatMap_disj (List.range m) _ List.nodup_range
    · intro i hi
      exact nodup_map_inj _ _ (range'_nodup i (m - i)) (fun j1 hj1 j2 hj2 heq =>
        (hA_inj i j1 i j2 ((mem_range'_iff i (m - i) j1).mp hj1).1 (by have := (mem_range'_iff i (m - i) j1).mp hj1; omega)
          ((mem_range'_iff i (m - i) j2).mp hj2).1 (by have := (mem_range'_iff i (m - i) j2).mp hj2; omega) heq).2)
    · intro i1 hi1 i2 hi2 hne s hs1 hs2
      obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨j2, hj2, heq⟩ := List.mem_map.mp hs2
      have hb1 := (mem_range'_iff i1 (m - i1) j1).mp hj1
      have hb2 := (mem_range'_iff i2 (m - i2) j2).mp hj2
      exact hne (hA_inj i1 j1 i2 j2 hb1.1 (by omega) hb2.1 (by omega) heq.symm).1
  have hB_inj : ∀ i1 j1 i2 j2, i1 < j1 → j1 ≤ m → i2 < j2 → j2 ≤ m →
      (j1 - i1 - 1) * C + (C - v (2 * i1)) = (j2 - i2 - 1) * C + (C - v (2 * i2)) → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 hij1 hj1 hij2 hj2 heq
    have hx1 := hx_rng i1 (by omega); have hx2 := hx_rng i2 (by omega)
    have hmod1 : ((j1 - i1 - 1) * C + (C - v (2 * i1))) % C = C - v (2 * i1) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : ((j2 - i2 - 1) * C + (C - v (2 * i2))) % C = C - v (2 * i2) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hveq : C - v (2 * i1) = C - v (2 * i2) := by rw [← hmod1, heq, hmod2]
    have hveq' : v (2 * i1) = v (2 * i2) := by omega
    rw [hv_even_val i1 (by omega), hv_even_val i2 (by omega)] at hveq'
    have hi_eq : i1 = i2 := hy_inj i1 i2 (by omega) (by omega) (by omega)
    subst hi_eq
    have hmul : (j1 - i1 - 1) * C = (j2 - i1 - 1) * C := by omega
    have hsub : j1 - i1 - 1 = j2 - i1 - 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < C) hmul
    exact ⟨rfl, by omega⟩
  have hB_nd : listB.Nodup := by
    apply nodup_flatMap_disj (List.range m) _ List.nodup_range
    · intro i hi
      exact nodup_map_inj _ _ (range'_nodup (i + 1) (m - i)) (fun j1 hj1 j2 hj2 heq =>
        (hB_inj i j1 i j2 (by have := (mem_range'_iff (i + 1) (m - i) j1).mp hj1; omega)
          (by have := (mem_range'_iff (i + 1) (m - i) j1).mp hj1; omega)
          (by have := (mem_range'_iff (i + 1) (m - i) j2).mp hj2; omega)
          (by have := (mem_range'_iff (i + 1) (m - i) j2).mp hj2; omega) heq).2)
    · intro i1 hi1 i2 hi2 hne s hs1 hs2
      obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨j2, hj2, heq⟩ := List.mem_map.mp hs2
      have hb1 := (mem_range'_iff (i1 + 1) (m - i1) j1).mp hj1
      have hb2 := (mem_range'_iff (i2 + 1) (m - i2) j2).mp hj2
      exact hne (hB_inj i1 j1 i2 j2 (by omega) (by omega) (by omega) (by omega) heq.symm).1
  have hC_nd : listC.Nodup :=
    nodup_map_inj _ _ (range'_nodup 1 m) (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < C) h)
  -- Costas injectivity for Type D!
  have hD_inj : ∀ i1 j1 i2 j2, i1 < j1 → j1 < m → i2 < j2 → j2 < m →
      (j1 - i1) * C + v (2 * j1) - v (2 * i1) = (j2 - i2) * C + v (2 * j2) - v (2 * i2) →
      i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 hij1 hj1 hij2 hj2 heq
    have hx_i1 := hx_rng i1 (by omega); have hx_j1 := hx_rng j1 hj1
    have hx_i2 := hx_rng i2 (by omega); have hx_j2 := hx_rng j2 hj2
    -- Since |v(2j) - v(2i)| ≤ 2m - 2 < C / 2 = 2m + 2, the nearest multiple of C determines d = j - i!
    have hd_eq : j1 - i1 = j2 - i2 := by
      by_cases h1 : j1 - i1 < j2 - i2
      · have hstep : (j1 - i1 + 1) * C ≤ (j2 - i2) * C := Nat.mul_le_mul_right C (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      · by_cases h2 : j2 - i2 < j1 - i1
        · have hstep : (j2 - i2 + 1) * C ≤ (j1 - i1) * C := Nat.mul_le_mul_right C (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hstep; omega
        · omega
    let d := j1 - i1
    have hd1 : 1 ≤ d := by omega
    have hdm : d < m := by omega
    have hdiff_eq : (v (2 * j1) : Int) - (v (2 * i1) : Int) = (v (2 * j2) : Int) - (v (2 * i2) : Int) := by
      have hmul : (j1 - i1) * C = (j2 - i2) * C := congrArg (· * C) hd_eq
      have hpos1 : v (2 * i1) ≤ (j1 - i1) * C + v (2 * j1) := by
        have : C ≤ (j1 - i1) * C := by
          calc C = 1 * C := (Nat.one_mul C).symm
            _ ≤ (j1 - i1) * C := Nat.mul_le_mul_right C (by omega)
        omega
      have hpos2 : v (2 * i2) ≤ (j2 - i2) * C + v (2 * j2) := by
        have : C ≤ (j2 - i2) * C := by
          calc C = 1 * C := (Nat.one_mul C).symm
            _ ≤ (j2 - i2) * C := Nat.mul_le_mul_right C (by omega)
        omega
      omega
    rw [hv_even_val j1 hj1, hv_even_val i1 (by omega), hv_even_val j2 hj2, hv_even_val i2 (by omega)] at hdiff_eq
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hdiff_eq
    -- Rewrite in `Nat` mod `p`: `(g^d - 1) * (g^(i1+1) - g^(i2+1)) ≡ 0 (mod p)`!
    have hj1_eq : j1 + 1 = (i1 + 1) + d := by omega
    have hj2_eq : j2 + 1 = (i2 + 1) + d := by omega
    -- Direct Nat congruence: `g^(j1+1) + g^(i2+1) ≡ g^(j2+1) + g^(i1+1) (mod p)`!
    have hnat_eq : g ^ (j1 + 1) % p + g ^ (i2 + 1) % p = g ^ (j2 + 1) % p + g ^ (i1 + 1) % p := by omega
    -- Show `g^(i1+1) % p = g^(i2+1) % p`!
    have hi_mod : g ^ (i1 + 1) % p = g ^ (i2 + 1) % p := by
      -- Let `D1 = (g^(i1+1) + p - g^(i2+1) % p)` so `D1 ≡ g^(i1+1) - g^(i2+1) (mod p)`.
      -- And `D2 = g^d + p - 1` so `D2 ≡ g^d - 1 (mod p)`.
      -- Then `D2 * D1 ≡ g^(j1+1) - g^(j2+1) - g^(i1+1) + g^(i2+1) ≡ 0 (mod p)`!
      let A1 := g ^ (i1 + 1) % p
      let A2 := g ^ (i2 + 1) % p
      let gd := g ^ d % p
      have hp_pos : 0 < p := by omega
      have hA1 : A1 < p := Nat.mod_lt _ hp_pos
      have hA2 : A2 < p := Nat.mod_lt _ hp_pos
      have hgd : gd < p := Nat.mod_lt _ hp_pos
      have hgd_ne1 : gd ≠ 1 := hpr.2.2.2 d hd1 hdm
      have hprod_mod : ((gd + p - 1) * (A1 + p - A2)) % p = 0 := by
        have hLHS_mod : (gd * A1 + A2) % p = (gd * A2 + A1) % p := by
          have h1 : (gd * A1) % p = g ^ (j1 + 1) % p := by
            rw [hj1_eq, Nat.pow_add, Nat.mul_comm (g ^ (i1 + 1)) (g ^ d)]
            simp only [gd, A1, Nat.mod_mul_mod, Nat.mul_mod_mod]
          have h2 : (gd * A2) % p = g ^ (j2 + 1) % p := by
            rw [hj2_eq, Nat.pow_add, Nat.mul_comm (g ^ (i2 + 1)) (g ^ d)]
            simp only [gd, A2, Nat.mod_mul_mod, Nat.mul_mod_mod]
          rw [Nat.add_mod, h1, Nat.mod_mod, Nat.add_mod (gd * A2), h2, Nat.mod_mod]
          simp only [hnat_eq]
        -- Expand `(gd + p - 1) * (A1 + p - A2) + (gd * A2 + A1) = (gd * A1 + A2) + p * (...)`!
        have hexp : (gd + p - 1) * (A1 + p - A2) + (gd * A2 + A1) + p * (A2 + 1) =
            (gd * A1 + A2) + p * (gd + A1 + p) := by
          -- Work in `Int` to avoid `Nat` subtraction gymnastics!
          have hint : (((gd + p - 1) * (A1 + p - A2) + (gd * A2 + A1) + p * (A2 + 1) : Nat) : Int) =
              (((gd * A1 + A2) + p * (gd + A1 + p) : Nat) : Int) := by
            have h1 : ((gd + p - 1 : Nat) : Int) = (gd : Int) + (p : Int) - 1 := by omega
            have h2 : ((A1 + p - A2 : Nat) : Int) = (A1 : Int) + (p : Int) - (A2 : Int) := by omega
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, h1, h2]
            -- Pure polynomial identity in Int!
            have lhs_e : ((gd : Int) + (p : Int) - 1) * ((A1 : Int) + (p : Int) - (A2 : Int)) =
                (gd : Int) * (A1 : Int) + (gd : Int) * (p : Int) - (gd : Int) * (A2 : Int) +
                (p : Int) * (A1 : Int) + (p : Int) * (p : Int) - (p : Int) * (A2 : Int) -
                (A1 : Int) - (p : Int) + (A2 : Int) := by
              rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add,
                  Int.mul_sub, Int.mul_add, Int.one_mul, Int.one_mul, Int.one_mul]
              omega
            have rhs_e1 : (p : Int) * ((A2 : Int) + 1) = (p : Int) * (A2 : Int) + (p : Int) := by
              rw [Int.mul_add, Int.mul_one]
            have rhs_e2 : (p : Int) * ((gd : Int) + (A1 : Int) + (p : Int)) =
                (p : Int) * (gd : Int) + (p : Int) * (A1 : Int) + (p : Int) * (p : Int) := by
              rw [Int.mul_add, Int.mul_add]
            have hcomm : (gd : Int) * (p : Int) = (p : Int) * (gd : Int) := Int.mul_comm _ _
            rw [lhs_e, rhs_e1, rhs_e2, hcomm]; omega
          exact Int.ofNat.inj hint
        have hmod_eq : ((gd + p - 1) * (A1 + p - A2) + (gd * A2 + A1)) % p = (gd * A2 + A1) % p := by
          have h1 : (((gd + p - 1) * (A1 + p - A2) + (gd * A2 + A1)) + p * (A2 + 1)) % p =
              ((gd * A1 + A2) + p * (gd + A1 + p)) % p := congrArg (· % p) hexp
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hLHS_mod] at h1
          exact h1
        rw [Nat.add_mod] at hmod_eq
        have hm1 := Nat.mod_lt ((gd + p - 1) * (A1 + p - A2)) hp_pos
        have hm2 := Nat.mod_lt (gd * A2 + A1) hp_pos
        by_cases h0 : ((gd + p - 1) * (A1 + p - A2)) % p = 0
        · exact h0
        · by_cases hlt : ((gd + p - 1) * (A1 + p - A2)) % p + (gd * A2 + A1) % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hmod_eq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
      rcases prime_dvd_mul hp hprod_mod with h1 | h2
      · -- `gd + p - 1 ≡ 0 (mod p)` forces `gd = 1`, impossible!
        have hsum : (gd + p - 1) + 1 = gd + p := by omega
        have hst : ((gd + p - 1) + 1) % p = 1 := by
          rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hgd] at hst
        exact absurd hst hgd_ne1
      · -- `A1 + p - A2 ≡ 0 (mod p)` with `A1, A2 < p` forces `A1 = A2`!
        by_cases hlt : A1 < A2
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have : A1 + p - A2 = p + (A1 - A2) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
          omega
    have hi_eq : i1 = i2 := hy_inj i1 i2 (by omega) (by omega) hi_mod
    exact ⟨hi_eq, by omega⟩
  have hD_nd : listD.Nodup := by
    apply nodup_flatMap_disj (List.range m) _ List.nodup_range
    · intro i hi
      exact nodup_map_inj _ _ (range'_nodup (i + 1) (m - (i + 1))) (fun j1 hj1 j2 hj2 heq =>
        (hD_inj i j1 i j2 (by have := (mem_range'_iff (i + 1) (m - (i + 1)) j1).mp hj1; omega)
          (by have := (mem_range'_iff (i + 1) (m - (i + 1)) j1).mp hj1; omega)
          (by have := (mem_range'_iff (i + 1) (m - (i + 1)) j2).mp hj2; omega)
          (by have := (mem_range'_iff (i + 1) (m - (i + 1)) j2).mp hj2; omega) heq).2)
    · intro i1 hi1 i2 hi2 hne s hs1 hs2
      obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨j2, hj2, heq⟩ := List.mem_map.mp hs2
      have hb1 := (mem_range'_iff (i1 + 1) (m - (i1 + 1)) j1).mp hj1
      have hb2 := (mem_range'_iff (i2 + 1) (m - (i2 + 1)) j2).mp hj2
      exact hne (hD_inj i1 j1 i2 j2 (by omega) (by omega) (by omega) (by omega) heq.symm).1
  -- Pairwise disjointness of A, B, C, D by parity + residue mod C!
  have hA_prop : ∀ s ∈ listA, s % 2 = 1 ∧ 0 < s % C ∧ s % C < C / 2 := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hjb := (mem_range'_iff i (m - i) j).mp hj
    have hx := hx_rng j (by omega)
    have hmod : ((j - i) * C + v (2 * j)) % C = v (2 * j) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hpar : ((j - i) * C + v (2 * j)) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show C % 2 = 0 by omega]; omega
    exact ⟨hpar, by rw [hmod]; omega, by rw [hmod]; omega⟩
  have hB_prop : ∀ s ∈ listB, s % 2 = 1 ∧ C / 2 < s % C := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hi_lt := List.mem_range.mp hi
    have hx := hx_rng i hi_lt
    have hmod : ((j - i - 1) * C + (C - v (2 * i))) % C = C - v (2 * i) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hpar : ((j - i - 1) * C + (C - v (2 * i))) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, show C % 2 = 0 by omega]; omega
    exact ⟨hpar, by rw [hmod]; omega⟩
  have hC_prop : ∀ s ∈ listC, s % 2 = 0 ∧ s % C = 0 := by
    intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨by rw [Nat.mul_mod, show C % 2 = 0 by omega]; simp, Nat.mul_mod_left k C⟩
  have hD_prop : ∀ s ∈ listD, s % 2 = 0 ∧ s % C ≠ 0 := by
    intro s hs
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hi_lt := List.mem_range.mp hi
    have hjb := (mem_range'_iff (i + 1) (m - (i + 1)) j).mp hj
    have hxi := hx_rng i hi_lt; have hxj := hx_rng j (by omega)
    have hne_v : v (2 * j) ≠ v (2 * i) := by
      intro heq
      rw [hv_even_val j (by omega), hv_even_val i hi_lt] at heq
      have := hy_inj j i (by omega) hi_lt (by omega)
      omega
    have hpar : ((j - i) * C + v (2 * j) - v (2 * i)) % 2 = 0 := by
      have hge : v (2 * i) ≤ (j - i) * C + v (2 * j) := by
        have : C ≤ (j - i) * C := by
          calc C = 1 * C := (Nat.one_mul C).symm
            _ ≤ (j - i) * C := Nat.mul_le_mul_right C (by omega)
        omega
      have hC2 : ((j - i) * C) % 2 = 0 := by rw [Nat.mul_mod, show C % 2 = 0 by omega]; simp
      omega
    have hmod_nz : ((j - i) * C + v (2 * j) - v (2 * i)) % C ≠ 0 := by
      by_cases hlt : v (2 * i) < v (2 * j)
      · have heq : (j - i) * C + v (2 * j) - v (2 * i) = (j - i) * C + (v (2 * j) - v (2 * i)) := by omega
        rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hgt : v (2 * j) < v (2 * i) := by omega
        have h1 : (j - i - 1) * C + C = (j - i) * C := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        have heq : (j - i) * C + v (2 * j) - v (2 * i) =
            (j - i - 1) * C + (C + v (2 * j) - v (2 * i)) := by omega
        rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨hpar, hmod_nz⟩
  let all4 := listA ++ listB ++ listC ++ listD
  have hall4_nd : all4.Nodup := by
    have hAB : (listA ++ listB).Nodup := nodup_append_disj listA listB hA_nd hB_nd (fun s hsA hsB => by
      have := (hA_prop s hsA).2.2; have := (hB_prop s hsB).2; omega)
    have hCD : (listC ++ listD).Nodup := nodup_append_disj listC listD hC_nd hD_nd (fun s hsC hsD =>
      (hD_prop s hsD).2 (hC_prop s hsC).2)
    have hABCD : ((listA ++ listB) ++ (listC ++ listD)).Nodup :=
      nodup_append_disj _ _ hAB hCD (fun s hs1 hs2 => by
        have hodd_s : s % 2 = 1 := by
          rcases List.mem_append.mp hs1 with hA | hB
          · exact (hA_prop s hA).1
          · exact (hB_prop s hB).1
        have heven_s : s % 2 = 0 := by
          rcases List.mem_append.mp hs2 with hC | hD
          · exact (hC_prop s hC).1
          · exact (hD_prop s hD).1
        omega)
    simpa [all4, List.append_assoc] using hABCD
  have hall4_sub : ∀ s ∈ all4, s ∈ allConsecSums (2 * m) v := by
    intro s hs
    simp only [all4, List.mem_append] at hs
    rcases hs with ((hA | hB) | hC) | hD
    · exact hA_sub s hA
    · exact hB_sub s hB
    · exact hC_sub s hC
    · exact hD_sub s hD
  have hlb : all4.length ≤ distinctSumCount (2 * m) v :=
    nodup_length_le_eraseDups all4 (allConsecSums (2 * m) v) hall4_nd hall4_sub
  -- Compute exact lengths of listA, listB, listC, listD!
  have hlen_flat_m : ∀ (f : Nat → List Nat), (∀ i < m, (f i).length = m - i) →
      2 * ((List.range m).flatMap f).length = m * (m + 1) := by
    intro f hf
    have hgen : ∀ k ≤ m, ((List.range k).flatMap f).length = ((List.range k).map (fun i => m - i)).sum := by
      intro k hk; induction k with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, hf r (by omega), ih (by omega),
            List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hgen m (Nat.le_refl m)]; exact sum_desc_range m
  have h2A : 2 * listA.length = m * (m + 1) := hlen_flat_m _ (fun _ _ => by simp)
  have h2B : 2 * listB.length = m * (m + 1) := hlen_flat_m _ (fun _ _ => by simp)
  have hC_len : listC.length = m := by simp [listC]
  have h2D : 2 * listD.length = m * (m - 1) := by
    have hmap : listD.length =
        ((List.range m).flatMap (fun a => (List.range' (a + 1) (m - (a + 1))).map (fun b => (a, b)))).length := by
      have hgen : ∀ l : List Nat,
          (l.flatMap (fun i => (List.range' (i + 1) (m - (i + 1))).map (fun j => (j - i) * C + v (2 * j) - v (2 * i)))).length =
          (l.flatMap (fun i => (List.range' (i + 1) (m - (i + 1))).map (fun j => (i, j)))).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_map]; omega
      exact hgen (List.range m)
    rw [hmap]
    have h0 := pair_range_count m 0 (Nat.zero_le m)
    simpa using h0
  have hall4_len : all4.length = listA.length + listB.length + listC.length + listD.length := by
    simp [all4, List.length_append]; omega
  have h2_all4 : 2 * all4.length = 3 * m * (m + 1) := by
    have h1 : m * (m - 1) + 2 * m = m * (m + 1) := by
      cases m with
      | zero => simp
      | succ r => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add (r + 1) r 2, Nat.mul_comm (r + 1) 2]
    have h2 : 3 * m * (m + 1) = m * (m + 1) + m * (m + 1) + m * (m + 1) := by
      rw [Nat.mul_assoc]; omega
    omega
  have hmp : m + 1 = p := by omega
  rw [hmp] at hub h2_all4
  have heq_cnt : 2 * distinctSumCount (2 * (p - 1)) (welchOdd p g) = 3 * (p - 1) * p := by
    change all4.length ≤ distinctSumCount (2 * (p - 1)) (welchOdd p g) at hlb
    change 2 * distinctSumCount (2 * (p - 1)) (welchOdd p g) ≤ 3 * (p - 1) * p at hub
    change 2 * all4.length = 3 * (p - 1) * p at h2_all4
    omega
  exact ⟨hperm, heq_cnt⟩

/-- **Theorem 4.3 (`odd_welch_all_n_extension`, `BND-16 ✓`):**
    For EVERY odd prime `p`, primitive root `g` mod `p`, and EVERY `n ≥ 2(p - 1)`,
    extending `welchPerm p g` by `{2(p - 1) + 1, …, n}` produces a genuine permutation
    `IsPerm n π` with `2 · distinctSumCount n (fun i => 2 * π i + 1) ≥ 3(p - 1)p`. -/
theorem odd_welch_all_n_extension (p g n : Nat) (hp : PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : IsPrimRoot p g) (hn : 2 * (p - 1) ≤ n) :
    ∃ π : Nat → Nat, IsPerm n π ∧
      3 * (p - 1) * p ≤ 2 * distinctSumCount n (fun i => 2 * π i + 1) := by
  let L := 2 * (p - 1)
  let π : Nat → Nat := fun i => if i < L then welchPerm p g i else i + 1
  have ⟨hw_perm, hw_cnt⟩ := odd_welch_pairs_exact p g hp hp3 hpr
  have hπ_perm : IsPerm n π := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      dsimp only [π]
      by_cases h : i < L
      · simp only [h, ↓reduceIte]
        have := hw_perm.1 i h; exact ⟨this.1, by omega⟩
      · simp only [h, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · intro i j hi hj heq
      dsimp only [π] at heq
      by_cases h1 : i < L <;> by_cases h2 : j < L
      · simp only [h1, h2, ↓reduceIte] at heq; exact hw_perm.2.1 i j h1 h2 heq
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hw_perm.1 i h1).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hw_perm.1 j h2).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; omega
    · intro y hy1 hy2
      by_cases hyl : y ≤ L
      · obtain ⟨i, hi, hval⟩ := hw_perm.2.2 y hy1 hyl
        refine ⟨i, by omega, ?_⟩
        dsimp only [π]; simp only [show i < L from hi, ↓reduceIte]; exact hval
      · refine ⟨y - 1, by omega, ?_⟩
        dsimp only [π]; simp only [show ¬(y - 1 < L) by omega, ↓reduceIte]; omega
  have hsub : ∀ s ∈ allConsecSums L (welchOdd p g), s ∈ allConsecSums n (fun i => 2 * π i + 1) := by
    intro s hs
    obtain ⟨i, len, hlen1, hile, rfl⟩ := (mem_allConsecSums_iff L (welchOdd p g) s).mp hs
    apply (mem_allConsecSums_iff n (fun k => 2 * π k + 1) _).mpr
    refine ⟨i, len, hlen1, by omega, ?_⟩
    have hcongr : ∀ t, i + t ≤ L → rangeSum (fun k => 2 * π k + 1) i t = rangeSum (welchOdd p g) i t := by
      intro t ht; induction t with
      | zero => rfl
      | succ r ih =>
        simp only [rangeSum, ih (by omega), π, welchOdd, show i + r < L by omega, ↓reduceIte]
    exact hcongr len hile
  have hle : distinctSumCount (2 * (p - 1)) (welchOdd p g) ≤ distinctSumCount n (fun i => 2 * π i + 1) :=
    eraseDups_length_le_of_subset _ _ hsub
  exact ⟨π, hπ_perm, by omega⟩

/-- Concrete certified prime + primitive-root witnesses for `BND-16 ✓` (`p = 3, 5, 7, 11, 13, 17, 19, 23`). -/
theorem odd_welch_concrete_primes :
    (PrimeNat 3 ∧ IsPrimRoot 3 2) ∧
    (PrimeNat 5 ∧ IsPrimRoot 5 2) ∧
    (PrimeNat 7 ∧ IsPrimRoot 7 3) ∧
    (PrimeNat 11 ∧ IsPrimRoot 11 2) ∧
    (PrimeNat 13 ∧ IsPrimRoot 13 2) ∧
    (PrimeNat 17 ∧ IsPrimRoot 17 3) ∧
    (PrimeNat 19 ∧ IsPrimRoot 19 2) ∧
    (PrimeNat 23 ∧ IsPrimRoot 23 5) :=
  ⟨⟨checkPrimeNat_sound 3 (by decide), checkPrimRoot_sound 3 2 (by decide)⟩,
   ⟨checkPrimeNat_sound 5 (by decide), checkPrimRoot_sound 5 2 (by decide)⟩,
   ⟨checkPrimeNat_sound 7 (by decide), checkPrimRoot_sound 7 3 (by decide)⟩,
   ⟨checkPrimeNat_sound 11 (by decide), checkPrimRoot_sound 11 2 (by decide)⟩,
   ⟨checkPrimeNat_sound 13 (by decide), checkPrimRoot_sound 13 2 (by decide)⟩,
   ⟨checkPrimeNat_sound 17 (by decide), checkPrimRoot_sound 17 3 (by decide)⟩,
   ⟨checkPrimeNat_sound 19 (by decide), checkPrimRoot_sound 19 2 (by decide)⟩,
   ⟨checkPrimeNat_sound 23 (by decide), checkPrimRoot_sound 23 5 (by decide)⟩⟩

end E34BundleA

#print axioms E34BundleA.planar_blowup_exact
#print axioms E34BundleA.planar_blowup_3_8_attainment
#print axioms E34BundleA.planar_diff_set_examples
#print axioms E34BundleA.id_run_sums_iff
#print axioms E34BundleA.id_run_sums_sandwich
#print axioms E34BundleA.ford_dyadic_reduction
#print axioms E34BundleA.flat_colour_level_exact_cap
#print axioms E34BundleA.flat_n_plus_1_one_third_via_colours
#print axioms E34BundleA.pair_sum_n_one_third_sharpening
#print axioms E34BundleA.odd_flat_colour_separation
#print axioms E34BundleA.const_L_block_sum_cap
#print axioms E34BundleA.odd_welch_pairs_exact
#print axioms E34BundleA.odd_welch_all_n_extension
#print axioms E34BundleA.odd_welch_concrete_primes

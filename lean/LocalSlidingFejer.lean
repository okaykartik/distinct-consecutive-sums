import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import SlidingBlockFejer
import OddLiftAndModObstruction

/-!
# Local Sliding-Block Fejér, Arbitrary-Slope Detrended Sub-Interval & Piecewise-Linear Partition
# Ceilings, Non-Contiguous Good-Window Floors, Exact Prime-AP Zero-SameLen Theorem, and the
# Ubiquitous Sharp Mesoscopic Flat Trap (`ALL-AFFINE`, `ODD-ALL`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34TwoAxis.sameLenCount`, `E34TwoAxis.affineDistinctCount`, `E34CompressedDrift.permDrift2`,
`E34OddFlat.IsMacroFlatOdd`, `E34SlidingFejer.qstrand_sliding_fejer_master`, and
`E34OddLift.odd_perm_single_res_bias_ceiling` (ZERO Mathlib, ZERO `Real`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

## Mathematical Summary (`CNT-48`, `METH-125`, `L133`)

`SlidingBlockFejer.lean` (`CNT-46 ✓`) closed global drift compression all the way to the sharp
threshold `H < 2 n` (`K/n < 1`), and `OddLiftAndModObstruction.lean` (`CNT-47 ✓`) killed all
modular residue biases and `k`-lifts (`79/160` for `k = 2`). Here we push the Sliding-Block Fejér
method from **global** flat drift to **local, piecewise, arbitrary-slope, and non-contiguous**
mesoscopic structures across EVERY affine reading `A·v + B`:

1. **Exact Superadditivity of Same-Length Collisions & Linear-Slope Detrending Invariance
   (`sameLenCollZ_subinterval_le`, `sameLenCollZ_disjoint_list_le`, `sameLenCountZ_detrend2_eq`):**
   - Same-length collisions `sameLenCollZ` are strictly superadditive across arbitrarily many
     pairwise-disjoint contiguous sub-intervals `[a_m, a_m + L_m] ⊆ [0, n]`.
   - On any sub-interval `[a0, a0 + L]`, subtracting ANY integer linear slope `c ∈ ℤ`
     (`detrend2 π a0 c k = 2 * rangeSum π a0 k - c * k`) leaves `sameLenCountZ` and `sameLenCollZ`
     100% invariant and preserves `HasConstantDiffParity`.

2. **Arbitrary-Slope Detrended Sub-Interval & Multi-Block Piecewise-Linear Partition Ceilings
   (`detrended_subinterval_all_affine_ceiling`, `piecewise_compressed_partition_all_affine_ceiling`):**
   - If ANY single sub-interval `[a0, a0 + L] ⊆ [0, n]` (inside an arbitrarily curved or wild
     permutation — e.g. `f^*`, `5:3`, `camel`, `mountain`, or hybrid!) stays within detrended
     band `H ≤ (2 - r/s) L` around ANY integer slope `c ∈ ℤ`, it alone forces
     `500 s³ · C_same(π) + 600 s³ (L + 1) ≥ r³ L²` across EVERY affine view `A·v + B`.
   - If `[0, n]` is partitioned into `M ≥ 1` disjoint blocks `[a_m, a_m + L_m]`, each with its OWN
     independent local slope `c_m ∈ ℤ` and detrended height `H_m ≤ (2 - r/s) L_m`, superadditivity
     + Cauchy–Schwarz forces
     `1000 M s³ · S_{A,B}(π) ≤ (500 M s³ - 2 r³) n² + 1700 M s³ n + 1200 M² s³`
     across EVERY affine reading (killing ALL finite-piecewise-compressed curved approximations!).

3. **Non-Contiguous Local-Window Master, Linear-Scale Ceiling, & Constant-`T` `C_same = 0` Floor
   (`good_windows_local_drift_master`, `good_windows_linear_scale_all_affine_ceiling`,
   `zero_sameLen_constant_window_drift_floor`):**
   - Applying `qstrand_sliding_fejer_master` (`q = 1`) with automatic global bounds on bad windows
     yields the 1-line master inequality `(2 M - H - Wz) * T * Wz ≤ (H + Wz) * (2(n+1-T) + 4 C_same)`
     for ANY non-contiguous subset of `M` good `T`-windows of local height `≤ H` (ZERO constraint
     on the remaining windows!).
   - At any linear window scale `T = n / K_T` (`K_T ≥ 2`), `M ≥ (u/v) n` good windows with
     `H ≤ (2 - r/s) M` force `256 K_T s² v · S_{A,B}(π) ≤ (128 K_T s² v - 2 r² u) n² + 256 K_T s² v n`
     for ALL `n : Nat` (ZERO `n₀`!).
   - At a **FIXED CONSTANT** window length `T` (`32 s² v < r² u T`, independent of `n`!), ANY
     permutation with `C_same = 0` CANNOT have `M ≥ (u/v) n` sliding `T`-windows of height `≤ (2 - r/s) M`.

4. **Exact Prime-AP Zero-SameLen Theorem & Constant-Window Discrepancy Floor (`FAM-70 ✓`,
   `primeAP_isPerm`, `primeAP_zero_sameLen`, `primeAP_constant_window_drift_floor`):**
   - Proves Euclid's lemma via Init-only Bézout induction (`isPrimeNat_dvd_mul`), proves `primeAP p d`
     is a valid permutation of `{1, …, p}` with **ZERO same-length collisions** (`E = p(p+1)/2`)
     for EVERY prime `p` and EVERY `1 ≤ d < p`, and deduces that EVERY prime AP must violate
     `H ≤ (2 - r/s) M` even on constant-length sliding windows `T = O(s² v / (r² u))`.

5. **Ubiquitous Sharp Mesoscopic Flat Trap (`odd_ubiquitous_mesoscopic_trap`,
   `ubiquitous_flat_anti_tiling_implies_below_half`):**
   - Unifies all four Lean modules (`OddFlatShapeReduction`, `SlidingBlockFejer`,
     `OddLiftAndModObstruction`, `LocalSlidingFejer`) into a 4-branch unconditional `< 1/2` trap
     plus a zero-axiom conditional `c_odd < 1/2` reduction restricted solely to
     `InUbiquitousFlatStrip`.
-/

set_option autoImplicit false

namespace E34LocalFejer

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34SlidingFejer
open E34OddLift

/-! ## Section 1: List EraseDups Superadditivity & Disjoint Sub-Interval Collision Superadditivity -/

private theorem nodup_length_le_of_subset_poly {α : Type} :
    ∀ (A B : List α), A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    obtain ⟨B1, B2, hB⟩ := List.append_of_mem haB
    have hsub' : ∀ x, x ∈ as → x ∈ B1 ++ B2 := by
      intro x hx
      have hxB : x ∈ B := hsub x (List.mem_cons_of_mem a hx)
      rw [hB] at hxB
      rcases List.mem_append.mp hxB with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd hx hnd.1
        · exact List.mem_append.mpr (Or.inr h3)
    have hih := nodup_length_le_of_subset_poly as (B1 ++ B2) hnd.2 hsub'
    rw [hB, List.length_append, List.length_cons]
    rw [List.length_append] at hih
    simp only [List.length_cons]
    omega

private theorem nodup_eraseDups_poly {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups_poly (as.filter (fun b => !(b == a)))⟩
    intro hm
    have hm' := List.mem_eraseDups.mp hm
    have hfilt := List.mem_filter.mp hm'
    simp at hfilt
termination_by L.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == a)) as
  simp_wf; omega

private theorem eraseDups_length_le_poly {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    L.eraseDups.length ≤ L.length :=
  nodup_length_le_of_subset_poly L.eraseDups L (nodup_eraseDups_poly L)
    (fun _ hx => List.mem_eraseDups.mp hx)

theorem eraseDups_append_le {α : Type} [BEq α] [LawfulBEq α] (A B : List α) :
    (A ++ B).eraseDups.length ≤ A.eraseDups.length + B.eraseDups.length := by
  have h1 : (A ++ B).eraseDups.length ≤ (A.eraseDups ++ B.eraseDups).length := by
    apply nodup_length_le_of_subset_poly _ _ (nodup_eraseDups_poly (A ++ B))
    intro x hx
    have hxAB : x ∈ A ++ B := List.mem_eraseDups.mp hx
    rcases List.mem_append.mp hxAB with hA | hB
    · exact List.mem_append.mpr (Or.inl (List.mem_eraseDups.mpr hA))
    · exact List.mem_append.mpr (Or.inr (List.mem_eraseDups.mpr hB))
  rw [List.length_append] at h1
  exact h1

/-- Exact collision count of a list: `L.length - L.eraseDups.length`. -/
def collList {α : Type} [BEq α] (L : List α) : Nat :=
  L.length - L.eraseDups.length

theorem collList_append_ge {α : Type} [BEq α] [LawfulBEq α] (A B : List α) :
    collList A + collList B ≤ collList (A ++ B) := by
  unfold collList
  have hA := eraseDups_length_le_poly A
  have hB := eraseDups_length_le_poly B
  have hAB := eraseDups_append_le A B
  rw [List.length_append]
  omega

theorem eraseDups_map_inj_length {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (L : List α) :
    (L.map f).eraseDups.length = L.eraseDups.length := by
  have hle1 : (L.map f).eraseDups.length ≤ L.eraseDups.length := by
    have h1 : (L.map f).eraseDups.length ≤ (L.eraseDups.map f).length := by
      apply nodup_length_le_of_subset_poly _ _ (nodup_eraseDups_poly (L.map f))
      intro y hy
      have hyM : y ∈ L.map f := List.mem_eraseDups.mp hy
      obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hyM
      exact List.mem_map.mpr ⟨x, List.mem_eraseDups.mpr hxL, rfl⟩
    rw [List.length_map] at h1
    exact h1
  have hle2 : L.eraseDups.length ≤ (L.map f).eraseDups.length := by
    have hnd : (L.eraseDups.map f).Nodup :=
      nodup_map_of_inj f L.eraseDups (nodup_eraseDups_poly L) (fun x _ y _ h => hf x y h)
    have h1 : (L.eraseDups.map f).length ≤ (L.map f).eraseDups.length := by
      apply nodup_length_le_of_subset_poly _ _ hnd
      intro y hy
      obtain ⟨x, hxE, rfl⟩ := List.mem_map.mp hy
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, List.mem_eraseDups.mp hxE, rfl⟩)
    rw [List.length_map] at h1
    exact h1
  omega

/-- Range of length-`ℓ` differences of `z` strictly inside `[lo, hi]`. -/
def rangeDiffList (lo hi ℓ : Nat) (z : Nat → Int) : List Int :=
  if ℓ ≤ hi - lo then
    (List.range (hi - lo + 1 - ℓ)).map (fun k => z (lo + k + ℓ) - z (lo + k))
  else
    []

theorem list_range_add (m k : Nat) :
    List.range (m + k) = List.range m ++ (List.range k).map (fun t => m + t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc]

theorem rangeDiffList_eraseDups_eq_lenDiffList_shift (a L ℓ : Nat) (hℓ : ℓ ≤ L) (z : Nat → Int) :
    (rangeDiffList a (a + L) ℓ z).eraseDups = lenDiffList L (fun k => z (a + k)) ℓ := by
  unfold rangeDiffList lenDiffList
  have hsub : a + L - a = L := by omega
  rw [hsub]
  simp only [hℓ, ↓reduceIte]
  congr 1
  apply List.map_congr_left
  intro k _
  have heq : a + k + ℓ = a + (k + ℓ) := by omega
  rw [heq]

theorem collList_rangeDiffList_eq_lenColl (a L ℓ : Nat) (_hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (z : Nat → Int) :
    collList (rangeDiffList a (a + L) ℓ z) =
      (L + 1 - ℓ) - lenDiffCount L (fun k => z (a + k)) ℓ := by
  unfold collList lenDiffCount
  rw [rangeDiffList_eraseDups_eq_lenDiffList_shift a L ℓ hℓL z]
  unfold rangeDiffList
  have hsub : a + L - a = L := by omega
  rw [hsub]
  simp only [hℓL, ↓reduceIte, List.length_map, List.length_range]

theorem collList_rangeDiffList_sub (lo a L hi ℓ : Nat)
    (hlo : lo ≤ a) (hhi : a + L ≤ hi) (hℓ : 1 ≤ ℓ) (z : Nat → Int) :
    collList (rangeDiffList a (a + L) ℓ z) ≤ collList (rangeDiffList lo hi ℓ z) := by
  by_cases hL : ℓ ≤ L
  · have hH : ℓ ≤ hi - lo := by omega
    unfold rangeDiffList
    have hsub : a + L - a = L := by omega
    rw [hsub]
    simp only [hL, hH, ↓reduceIte]
    -- Split `List.range (hi - lo + 1 - ℓ)` into `[0, a - lo) ++ [a - lo, a - lo + (L + 1 - ℓ)) ++ rest`
    let m1 : Nat := a - lo
    let m2 : Nat := L + 1 - ℓ
    let m3 : Nat := hi - (a + L)
    have hsum : hi - lo + 1 - ℓ = (m1 + m2) + m3 := by dsimp [m1, m2, m3]; omega
    rw [hsum, list_range_add (m1 + m2) m3, list_range_add m1 m2, List.map_append, List.map_append]
    have hmid : ((List.range m2).map (fun t => m1 + t)).map (fun k => z (lo + k + ℓ) - z (lo + k)) =
        (List.range (L + 1 - ℓ)).map (fun k => z (a + k + ℓ) - z (a + k)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      have heq : lo + (m1 + k) = a + k := by dsimp [m1]; omega
      simp only [Function.comp_apply, heq]
    rw [hmid]
    have h1 := collList_append_ge
      ((List.range m1).map (fun k => z (lo + k + ℓ) - z (lo + k)))
      ((List.range (L + 1 - ℓ)).map (fun k => z (a + k + ℓ) - z (a + k)))
    have h2 := collList_append_ge
      (((List.range m1).map (fun k => z (lo + k + ℓ) - z (lo + k))) ++
       ((List.range (L + 1 - ℓ)).map (fun k => z (a + k + ℓ) - z (a + k))))
      (((List.range m3).map (fun t => m1 + m2 + t)).map (fun k => z (lo + k + ℓ) - z (lo + k)))
    omega
  · unfold rangeDiffList
    have hsub : a + L - a = L := by omega
    rw [hsub]
    simp only [hL, ↓reduceIte, collList, List.length_nil, Nat.zero_sub, Nat.zero_le]

theorem collList_rangeDiffList_split (lo mid hi ℓ : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (hℓ : 1 ≤ ℓ) (z : Nat → Int) :
    collList (rangeDiffList lo mid ℓ z) + collList (rangeDiffList mid hi ℓ z) ≤
      collList (rangeDiffList lo hi ℓ z) := by
  by_cases hL : ℓ ≤ mid - lo
  · by_cases hR : ℓ ≤ hi - mid
    · have hH : ℓ ≤ hi - lo := by omega
      unfold rangeDiffList
      simp only [hL, hR, hH, ↓reduceIte]
      let m1 : Nat := mid - lo + 1 - ℓ
      let m2 : Nat := ℓ - 1
      let m3 : Nat := hi - mid + 1 - ℓ
      have hsum : hi - lo + 1 - ℓ = (m1 + m2) + m3 := by dsimp [m1, m2, m3]; omega
      rw [hsum, list_range_add (m1 + m2) m3, list_range_add m1 m2, List.map_append, List.map_append]
      have hright : ((List.range m3).map (fun t => m1 + m2 + t)).map (fun k => z (lo + k + ℓ) - z (lo + k)) =
          (List.range (hi - mid + 1 - ℓ)).map (fun k => z (mid + k + ℓ) - z (mid + k)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k _
        have heq : lo + (m1 + m2 + k) = mid + k := by dsimp [m1, m2]; omega
        simp only [Function.comp_apply, heq]
      rw [hright]
      have hc1 := collList_append_ge
        ((List.range m1).map (fun k => z (lo + k + ℓ) - z (lo + k)))
        (((List.range m2).map (fun t => m1 + t)).map (fun k => z (lo + k + ℓ) - z (lo + k)))
      have hc2 := collList_append_ge
        (((List.range m1).map (fun k => z (lo + k + ℓ) - z (lo + k))) ++
         (((List.range m2).map (fun t => m1 + t)).map (fun k => z (lo + k + ℓ) - z (lo + k))))
        ((List.range (hi - mid + 1 - ℓ)).map (fun k => z (mid + k + ℓ) - z (mid + k)))
      dsimp [m1] at hc1 hc2 ⊢
      omega
    · have hR0 : collList (rangeDiffList mid hi ℓ z) = 0 := by
        unfold rangeDiffList; simp [hR, collList]
      rw [hR0, Nat.add_zero]
      have hsub := collList_rangeDiffList_sub lo lo (mid - lo) hi ℓ (Nat.le_refl lo) (by omega) hℓ z
      have heq : lo + (mid - lo) = mid := by omega
      rw [heq] at hsub
      exact hsub
  · have hL0 : collList (rangeDiffList lo mid ℓ z) = 0 := by
      unfold rangeDiffList; simp [hL, collList]
    rw [hL0, Nat.zero_add]
    have hsub := collList_rangeDiffList_sub lo mid (hi - mid) hi ℓ h1 (by omega) hℓ z
    have heq : mid + (hi - mid) = hi := by omega
    rw [heq] at hsub
    exact hsub

/-- **Theorem 1 (`sameLenCollZ_subinterval_le`, Exact Sub-Interval Collision Monotonicity):**
    For EVERY `a0 + L ≤ n` and ANY `z : Nat → Int`, same-length collisions inside `[a0, a0 + L]`
    cannot exceed same-length collisions of the full sequence `[0, n]`. -/
theorem sameLenCollZ_subinterval_le (n a0 L : Nat) (hle : a0 + L ≤ n) (z : Nat → Int) :
    sameLenCollZ L (fun k => z (a0 + k)) ≤ sameLenCollZ n z := by
  rw [← sumN_sameLenColl L (fun k => z (a0 + k)), ← sumN_sameLenColl n z]
  have h1 : sumN L (fun r => (L - r) - lenDiffCount L (fun k => z (a0 + k)) (r + 1)) ≤
      sumN L (fun r => (n - r) - lenDiffCount n z (r + 1)) := by
    apply sumN_le
    intro r hr
    have hsub := collList_rangeDiffList_sub 0 a0 L n (r + 1) (Nat.zero_le a0) hle (by omega) z
    have hL := collList_rangeDiffList_eq_lenColl a0 L (r + 1) (by omega) (by omega) z
    have hN := collList_rangeDiffList_eq_lenColl 0 n (r + 1) (by omega) (by omega) z
    have hN' : (fun k => z (0 + k)) = z := by funext k; simp
    rw [Nat.zero_add, hN'] at hN
    rw [hL, hN] at hsub
    have heq1 : L + 1 - (r + 1) = L - r := by omega
    have heq2 : n + 1 - (r + 1) = n - r := by omega
    rw [heq1, heq2] at hsub
    exact hsub
  have h2 : sumN L (fun r => (n - r) - lenDiffCount n z (r + 1)) ≤
      sumN n (fun r => (n - r) - lenDiffCount n z (r + 1)) := by
    have hLn : L ≤ n := by omega
    have hsplit : ∀ k, sumN L (fun r => (n - r) - lenDiffCount n z (r + 1)) ≤
        sumN (L + k) (fun r => (n - r) - lenDiffCount n z (r + 1)) := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        have : L + (k + 1) = (L + k) + 1 := by omega
        rw [this]; simp only [sumN]; omega
    have := hsplit (n - L)
    have heq : L + (n - L) = n := by omega
    rw [heq] at this
    exact this
  exact Nat.le_trans h1 h2

/-- A list of contiguous sub-intervals `(a, L)` ordered disjointly inside `[lo, hi]`. -/
def OrderedDisjoint (lo hi : Nat) : List (Nat × Nat) → Prop
  | [] => lo ≤ hi
  | (a, L) :: rest => lo ≤ a ∧ a + L ≤ hi ∧ OrderedDisjoint (a + L) hi rest

private theorem sumN_rangeDiffList_eq_sameLenCollZ (a L : Nat) (z : Nat → Int) :
    sumN L (fun r => collList (rangeDiffList a (a + L) (r + 1) z)) =
      sameLenCollZ L (fun k => z (a + k)) := by
  rw [← sumN_sameLenColl L (fun k => z (a + k))]
  apply sumN_congr
  intro r hr
  have h := collList_rangeDiffList_eq_lenColl a L (r + 1) (by omega) (by omega) z
  have heq : L + 1 - (r + 1) = L - r := by omega
  rw [h, heq]

private theorem sumN_rangeDiffList_pad (a L m : Nat) (hLm : L ≤ m) (z : Nat → Int) :
    sumN m (fun r => collList (rangeDiffList a (a + L) (r + 1) z)) =
      sumN L (fun r => collList (rangeDiffList a (a + L) (r + 1) z)) := by
  have haux : ∀ k, sumN (L + k) (fun r => collList (rangeDiffList a (a + L) (r + 1) z)) =
      sumN L (fun r => collList (rangeDiffList a (a + L) (r + 1) z)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have : L + (k + 1) = (L + k) + 1 := by omega
      rw [this]; simp only [sumN, ih]
      have h0 : collList (rangeDiffList a (a + L) (L + k + 1) z) = 0 := by
        unfold rangeDiffList
        have hsub : a + L - a = L := by omega
        have hnot : ¬ (L + k + 1 ≤ L) := by omega
        rw [hsub]; simp [hnot, collList]
      rw [h0, Nat.add_zero]
  have := haux (m - L)
  have heq : L + (m - L) = m := by omega
  rw [heq] at this
  exact this

/-- Local Nat list sum (avoids ambiguity across imported namespaces). -/
def sumListN : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListN xs

private theorem collList_orderedDisjoint_per_len (ℓ : Nat) (hℓ : 1 ≤ ℓ) (z : Nat → Int) :
    ∀ (blocks : List (Nat × Nat)) (lo hi : Nat),
      OrderedDisjoint lo hi blocks →
      sumListN (blocks.map (fun b => collList (rangeDiffList b.1 (b.1 + b.2) ℓ z))) ≤
        collList (rangeDiffList lo hi ℓ z)
  | [], lo, hi, _ => by simp [sumListN]
  | (a, L) :: rest, lo, hi, ⟨hlo, hhi, hrest⟩ => by
    simp only [List.map_cons, sumListN]
    have hih := collList_orderedDisjoint_per_len ℓ hℓ z rest (a + L) hi hrest
    have hsplit := collList_rangeDiffList_split lo (a + L) hi ℓ (by omega) hhi hℓ z
    have hsub := collList_rangeDiffList_sub lo a L (a + L) ℓ hlo (Nat.le_refl _) hℓ z
    omega

private theorem sumN_sumListN_swap (m : Nat) (f : Nat × Nat → Nat → Nat) :
    ∀ (blocks : List (Nat × Nat)),
      sumN m (fun r => sumListN (blocks.map (fun b => f b r))) =
        sumListN (blocks.map (fun b => sumN m (fun r => f b r)))
  | [] => by
    simp only [List.map_nil, sumListN]
    induction m with
    | zero => rfl
    | succ m ih => simp [sumN, ih]
  | b :: rest => by
    simp only [List.map_cons, sumListN]
    rw [sumN_add, sumN_sumListN_swap m f rest]

private theorem orderedDisjoint_block_len_le :
    ∀ (blocks : List (Nat × Nat)) (lo hi : Nat),
      OrderedDisjoint lo hi blocks → ∀ b ∈ blocks, b.2 ≤ hi
  | [], _, _, _, _, hmem => absurd hmem (List.not_mem_nil)
  | (a, L) :: rest, lo, hi, ⟨_, hhi, hrest⟩, b, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact Nat.le_trans (Nat.le_add_left L a) hhi
    · exact orderedDisjoint_block_len_le rest (a + L) hi hrest b hr

/-- **Theorem 2 (`sameLenCollZ_disjoint_list_le`, Multi-Block Collision Superadditivity):**
    For ANY ordered list of pairwise-disjoint sub-intervals `blocks` inside `[0, n]` and ANY
    `z : Nat → Int`, the sum of same-length collisions inside the blocks cannot exceed
    `sameLenCollZ n z`. -/
theorem sameLenCollZ_disjoint_list_le (n : Nat) (blocks : List (Nat × Nat))
    (hord : OrderedDisjoint 0 n blocks) (z : Nat → Int) :
    sumListN (blocks.map (fun b => sameLenCollZ b.2 (fun k => z (b.1 + k)))) ≤
      sameLenCollZ n z := by
  have hper : sumN n (fun r =>
      sumListN (blocks.map (fun b => collList (rangeDiffList b.1 (b.1 + b.2) (r + 1) z)))) ≤
      sumN n (fun r => collList (rangeDiffList 0 n (r + 1) z)) :=
    sumN_le n _ _ (fun r _ => collList_orderedDisjoint_per_len (r + 1) (by omega) z blocks 0 n hord)
  rw [sumN_sumListN_swap n (fun b r => collList (rangeDiffList b.1 (b.1 + b.2) (r + 1) z)) blocks] at hper
  have hRHS : sumN n (fun r => collList (rangeDiffList 0 n (r + 1) z)) = sameLenCollZ n z := by
    have h := sumN_rangeDiffList_eq_sameLenCollZ 0 n z
    have hz : (fun k => z (0 + k)) = z := by funext k; simp
    rw [Nat.zero_add, hz] at h
    exact h
  have hLHS : sumListN (blocks.map (fun b =>
      sumN n (fun r => collList (rangeDiffList b.1 (b.1 + b.2) (r + 1) z)))) =
      sumListN (blocks.map (fun b => sameLenCollZ b.2 (fun k => z (b.1 + k)))) := by
    have hmap : blocks.map (fun b => sumN n (fun r => collList (rangeDiffList b.1 (b.1 + b.2) (r + 1) z))) =
        blocks.map (fun b => sameLenCollZ b.2 (fun k => z (b.1 + k))) := by
      apply List.map_congr_left
      intro b hb
      have hb_le : b.2 ≤ n := orderedDisjoint_block_len_le blocks 0 n hord b hb
      rw [sumN_rangeDiffList_pad b.1 b.2 n hb_le z, sumN_rangeDiffList_eq_sameLenCollZ b.1 b.2 z]
    rw [hmap]
  rw [hLHS, hRHS] at hper
  exact hper

/-! ## Section 2: Arbitrary-Slope Detrending Invariance & Piecewise-Linear Partition Ceilings -/

/-- Local prefix-sum drift on `[a0, a0 + L]` detrended around an arbitrary integer slope `c ∈ ℤ`
    (representing local mean `c / 2`). -/
def detrend2 (π : Nat → Nat) (a0 : Nat) (c : Int) (k : Nat) : Int :=
  2 * ((rangeSum π a0 k : Nat) : Int) - c * (k : Int)

theorem detrend2_diff (π : Nat → Nat) (a0 : Nat) (c : Int) (i ℓ : Nat) :
    detrend2 π a0 c (i + ℓ) - detrend2 π a0 c i =
      2 * ((rangeSum π (a0 + i) ℓ : Nat) : Int) - c * (ℓ : Int) := by
  unfold detrend2
  have hadd := E34OE.rangeSum_add π a0 i ℓ
  rw [hadd]
  push_cast
  grind

theorem detrend2_const_diff_parity (L a0 : Nat) (c : Int) (π : Nat → Nat) :
    HasConstantDiffParity L (detrend2 π a0 c) := by
  intro ℓ i j _ _ _
  rw [detrend2_diff, detrend2_diff]
  omega

/-- **Theorem 3 (`sameLenCountZ_detrend2_eq`, Arbitrary-Slope Linear Detrending Invariance):**
    On any sub-interval `[a0, a0 + L]`, subtracting ANY integer slope `c ∈ ℤ` preserves
    `sameLenCountZ` and `sameLenCollZ` identically relative to `permDrift2 n π (a0 + ·)`. -/
theorem sameLenCountZ_detrend2_eq (n a0 L : Nat) (c : Int) (π : Nat → Nat) :
    sameLenCountZ L (detrend2 π a0 c) = sameLenCountZ L (fun k => permDrift2 n π (a0 + k)) := by
  unfold sameLenCountZ
  apply sumN_congr
  intro r _
  let ℓ : Nat := r + 1
  unfold lenDiffCount lenDiffList
  let shift : Int := (((n + 1 : Nat) : Int) - c) * (ℓ : Int)
  have hmap : ((List.range (L + 1 - ℓ)).map (fun i => detrend2 π a0 c (i + ℓ) - detrend2 π a0 c i)) =
      (((List.range (L + 1 - ℓ)).map (fun i =>
        permDrift2 n π (a0 + (i + ℓ)) - permDrift2 n π (a0 + i))).map (fun x => x + shift)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [detrend2_diff]
    unfold permDrift2
    have h1 := E34OE.rangeSum_add π 0 (a0 + i) ℓ
    have h2 : rangeSum π 0 (a0 + (i + ℓ)) = rangeSum π 0 (a0 + i) + rangeSum π (a0 + i) ℓ := by
      have ha : a0 + (i + ℓ) = a0 + i + ℓ := by omega
      rw [ha]; simpa using h1
    rw [h2]
    dsimp [shift]
    push_cast
    grind
  rw [hmap]
  exact eraseDups_map_inj_length (fun x => x + shift) (fun x y h => by omega) _

theorem sameLenCollZ_detrend2_eq (n a0 L : Nat) (c : Int) (π : Nat → Nat) :
    sameLenCollZ L (detrend2 π a0 c) = sameLenCollZ L (fun k => permDrift2 n π (a0 + k)) := by
  unfold sameLenCollZ
  rw [sameLenCountZ_detrend2_eq n a0 L c π]

/-- **Theorem 4 (`detrended_subinterval_coll_floor`, Arbitrary-Slope Sub-Interval Collision Floor):**
    For EVERY `n`, EVERY sub-interval `[a0, a0 + L] ⊆ [0, n]`, EVERY integer slope `c ∈ ℤ`,
    EVERY `0 < r ≤ 2 * s`, EVERY `H` with `s * H ≤ (2 * s - r) * L`, and ANY `π : Nat → Nat`:
    if `detrend2 π a0 c` stays in `[z0, z0 + H]` on `[0, L]`, then
      `r³ * L² ≤ 500 * s³ * sameLenCollZ n (permDrift2 n π) + 600 * s³ * (L + 1)`. -/
theorem detrended_subinterval_coll_floor (n a0 L r s H : Nat) (c z0 : Int)
    (hle : a0 + L ≤ n) (hr : 0 < r) (hrs : r ≤ 2 * s) (hH : s * H ≤ (2 * s - r) * L)
    (π : Nat → Nat)
    (hbnd : ∀ k, k ≤ L → z0 ≤ detrend2 π a0 c k ∧ detrend2 π a0 c k ≤ z0 + (H : Int)) :
    r ^ 3 * (L * L) ≤ 500 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 600 * s ^ 3 * (L + 1) := by
  have hloc := qstrand_uniform_coll_floor L 1 r s H (by omega) hr hrs hH
    (detrend2 π a0 c) (detrend2_const_diff_parity L a0 c π) (fun _ => z0)
    (fun j hj t ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      have ht' : t ≤ L := by omega
      simpa using hbnd t ht')
  rw [Nat.mul_one, Nat.mul_one, sameLenCollZ_detrend2_eq n a0 L c π] at hloc
  have hmono := sameLenCollZ_subinterval_le n a0 L hle (permDrift2 n π)
  have hmul := Nat.mul_le_mul_left (500 * s ^ 3) hmono
  omega

/-- Helper linking `sameLenCollZ n (permDrift2 n π)` to `sameLenCount n π` and `affineDistinctCount`. -/
theorem two_mul_sameLen_add_coll (n : Nat) (π : Nat → Nat) :
    2 * sameLenCount n π + 2 * sameLenCollZ n (permDrift2 n π) = n * (n + 1) := by
  have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h; exact h
  have hLe := sameLenCountZ_le n (permDrift2 n π)
  rw [hEeq] at hLe
  have h2tri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have hd : 2 ∣ n * (n + 1) := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; grind⟩
      · exact ⟨n * (k + 1), by rw [hk]; grind⟩
    exact Nat.mul_div_cancel' hd
  unfold sameLenCollZ
  rw [hEeq]
  omega

/-- **Theorem 5 (`detrended_subinterval_all_affine_ceiling`, Arbitrary-Slope Sub-Interval Ceiling):**
    Under the hypotheses of `detrended_subinterval_coll_floor`, for EVERY affine reading `A·v + B`
    (`A ≥ 1`):
      `1000 s³ · S_{A,B}(π) + 2 r³ · L² ≤ 500 s³ · (n² + n) + 1200 s³ · (L + 1)`.
    In particular, whenever `L ≥ n / M` (i.e. `M * L ≥ n`),
      `1000 M² s³ · S_{A,B}(π) ≤ (500 M² s³ - 2 r³) n² + 1700 M² s³ n + 1200 M² s³`. -/
theorem detrended_subinterval_all_affine_ceiling (n a0 L r s H A B : Nat) (c z0 : Int)
    (hle : a0 + L ≤ n) (hr : 0 < r) (hrs : r ≤ 2 * s) (hH : s * H ≤ (2 * s - r) * L)
    (_hA : 1 ≤ A) (π : Nat → Nat)
    (hbnd : ∀ k, k ≤ L → z0 ≤ detrend2 π a0 c k ∧ detrend2 π a0 c k ≤ z0 + (H : Int)) :
    1000 * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * s ^ 3 * sameLenCount n π ∧
    1000 * s ^ 3 * sameLenCount n π + 2 * r ^ 3 * (L * L) ≤
      500 * s ^ 3 * (n * n + n) + 1200 * s ^ 3 * (L + 1) := by
  have hAff := affine_le_sameLen A B n π
  have h1 : 1000 * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * s ^ 3 * sameLenCount n π :=
    Nat.mul_le_mul_left (1000 * s ^ 3) hAff
  have hColl := detrended_subinterval_coll_floor n a0 L r s H c z0 hle hr hrs hH π hbnd
  have h2E := two_mul_sameLen_add_coll n π
  have hmulE : 1000 * s ^ 3 * sameLenCount n π + 1000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) =
      500 * s ^ 3 * (n * n + n) := by
    have := congrArg (fun x => 500 * s ^ 3 * x) h2E
    grind
  have h2C : 2 * r ^ 3 * (L * L) ≤
      1000 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 1200 * s ^ 3 * (L + 1) := by
    have := Nat.mul_le_mul_left 2 hColl
    grind
  exact ⟨h1, by omega⟩

/-- Discrete Cauchy–Schwarz on `List Nat`: `(∑ x)² ≤ len * ∑ x²`. -/
theorem list_cs_nat : ∀ (xs : List Nat),
    sumListN xs * sumListN xs ≤ xs.length * sumListN (xs.map (fun x => x * x))
  | [] => by simp [sumListN]
  | x :: xs => by
    simp only [sumListN, List.map_cons, List.length_cons]
    have hih := list_cs_nat xs
    have hcross : 2 * x * sumListN xs ≤ xs.length * (x * x) + sumListN (xs.map (fun y => y * y)) := by
      clear hih
      induction xs with
      | nil => simp [sumListN]
      | cons y ys ih =>
        simp only [sumListN, List.map_cons, List.length_cons]
        have hxy : 2 * x * y ≤ x * x + y * y := by
          have hsq : (0 : Int) ≤ ((x : Int) - (y : Int)) ^ 2 := sq_nonneg _
          have hexp : ((x : Int) - (y : Int)) ^ 2 = (x : Int) * (x : Int) - 2 * (x : Int) * (y : Int) + (y : Int) * (y : Int) := by grind
          have hle : (2 * x * y : Int) ≤ (x * x + y * y : Int) := by omega
          exact Int.ofNat_le.mp (by push_cast; omega)
        grind
    grind

private theorem sumListN_mul_left (c : Nat) : ∀ (xs : List Nat),
    c * sumListN xs = sumListN (xs.map (fun x => c * x))
  | [] => by simp [sumListN]
  | x :: xs => by simp [sumListN, Nat.mul_add, sumListN_mul_left c xs]

private theorem sumListN_add_map {α : Type} (f g : α → Nat) : ∀ (xs : List α),
    sumListN (xs.map (fun x => f x + g x)) = sumListN (xs.map f) + sumListN (xs.map g)
  | [] => by simp [sumListN]
  | x :: xs => by simp only [List.map_cons, sumListN, sumListN_add_map f g xs]; omega

private theorem sumListN_const_map {α : Type} (c : Nat) : ∀ (xs : List α),
    sumListN (xs.map (fun _ => c)) = xs.length * c
  | [] => by simp [sumListN]
  | _ :: xs => by simp only [List.map_cons, sumListN, List.length_cons, sumListN_const_map c xs]; grind

private theorem sumListN_map_le {α : Type} (f g : α → Nat) : ∀ (xs : List α),
    (∀ x ∈ xs, f x ≤ g x) → sumListN (xs.map f) ≤ sumListN (xs.map g)
  | [], _ => by simp [sumListN]
  | x :: xs, h => by
    simp only [List.map_cons, sumListN]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sumListN_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- **Theorem 6 (`piecewise_compressed_partition_coll_floor`, Multi-Block Piecewise-Linear Floor):**
    Suppose `blocks` is ANY ordered disjoint collection of `M = blocks.length` sub-intervals
    `[a_m, a_m + L_m] ⊆ [0, n]` with total length `Ltot = ∑ L_m`, where EACH block `b = (a, L)`
    has its OWN independent local slope `c_b ∈ ℤ` and local detrended height `H_b ≤ (2 - r/s) L`.
    Then:
      `r³ * Ltot² ≤ 500 * M * s³ * sameLenCollZ n (permDrift2 n π) + 600 * M * s³ * (Ltot + M)`. -/
theorem piecewise_compressed_partition_coll_floor (n r s : Nat) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (blocks : List (Nat × Nat)) (hord : OrderedDisjoint 0 n blocks)
    (π : Nat → Nat)
    (hblk : ∀ b ∈ blocks, ∃ c z0 : Int, ∃ H : Nat, s * H ≤ (2 * s - r) * b.2 ∧
      ∀ k, k ≤ b.2 → z0 ≤ detrend2 π b.1 c k ∧ detrend2 π b.1 c k ≤ z0 + (H : Int)) :
    let M := blocks.length
    let Ltot := sumListN (blocks.map Prod.snd)
    r ^ 3 * (Ltot * Ltot) ≤
      500 * M * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 600 * M * s ^ 3 * (Ltot + M) := by
  intro M Ltot
  have hEach : sumListN (blocks.map (fun b => r ^ 3 * (b.2 * b.2))) ≤
      sumListN (blocks.map (fun b =>
        500 * s ^ 3 * sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)) +
        600 * s ^ 3 * (b.2 + 1))) := by
    apply sumListN_map_le
    intro b hb
    obtain ⟨c, z0, H, hH, hbd⟩ := hblk b hb
    have hloc := qstrand_uniform_coll_floor b.2 1 r s H (by omega) hr hrs hH
      (detrend2 π b.1 c) (detrend2_const_diff_parity b.2 b.1 c π) (fun _ => z0)
      (fun j hj t ht => by
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hbd t (by omega))
    rw [Nat.mul_one, Nat.mul_one, sameLenCollZ_detrend2_eq n b.1 b.2 c π] at hloc
    exact hloc
  -- Rewrite LHS and RHS sums
  have hLHS_eq : sumListN (blocks.map (fun b => r ^ 3 * (b.2 * b.2))) =
      r ^ 3 * sumListN ((blocks.map Prod.snd).map (fun x => x * x)) := by
    rw [sumListN_mul_left, List.map_map, List.map_map]
    rfl
  have hRHS_eq : sumListN (blocks.map (fun b =>
      500 * s ^ 3 * sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)) +
      600 * s ^ 3 * (b.2 + 1))) =
      500 * s ^ 3 * sumListN (blocks.map (fun b => sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)))) +
      600 * s ^ 3 * (Ltot + M) := by
    rw [sumListN_add_map]
    have hA : sumListN (blocks.map (fun b => 500 * s ^ 3 * sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)))) =
        500 * s ^ 3 * sumListN (blocks.map (fun b => sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)))) := by
      rw [sumListN_mul_left, List.map_map]; rfl
    have hB : sumListN (blocks.map (fun b => 600 * s ^ 3 * (b.2 + 1))) =
        600 * s ^ 3 * (Ltot + M) := by
      have h1 : sumListN (blocks.map (fun b => 600 * s ^ 3 * (b.2 + 1))) =
          600 * s ^ 3 * sumListN (blocks.map (fun b => b.2 + 1)) := by
        rw [sumListN_mul_left, List.map_map]; rfl
      rw [h1, sumListN_add_map (fun b : Nat × Nat => b.2) (fun _ => 1) blocks, sumListN_const_map]
      dsimp [Ltot, M]; grind
    rw [hA, hB]
  rw [hLHS_eq, hRHS_eq] at hEach
  have hSuper := sameLenCollZ_disjoint_list_le n blocks hord (permDrift2 n π)
  have hCS := list_cs_nat (blocks.map Prod.snd)
  rw [List.length_map] at hCS
  -- Multiply hEach by M and combine with hCS and hSuper
  have hstep1 : r ^ 3 * (Ltot * Ltot) ≤
      M * (r ^ 3 * sumListN ((blocks.map Prod.snd).map (fun x => x * x))) := by
    have := Nat.mul_le_mul_left (r ^ 3) hCS
    dsimp [M, Ltot] at this ⊢
    grind
  have hstep2 : M * (r ^ 3 * sumListN ((blocks.map Prod.snd).map (fun x => x * x))) ≤
      M * (500 * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 600 * s ^ 3 * (Ltot + M)) := by
    have hsub : 500 * s ^ 3 * sumListN (blocks.map (fun b => sameLenCollZ b.2 (fun k => permDrift2 n π (b.1 + k)))) ≤
        500 * s ^ 3 * sameLenCollZ n (permDrift2 n π) :=
      Nat.mul_le_mul_left (500 * s ^ 3) hSuper
    exact Nat.mul_le_mul_left M (Nat.le_trans hEach (by omega))
  have hcomb := Nat.le_trans hstep1 hstep2
  grind

/-- **Theorem 7 (`piecewise_compressed_partition_all_affine_ceiling`, Killing All Finite-Piecewise
    Compressed Approximations to Curved Shapes Across Every Affine Reading):**
    If `[0, n]` is covered (`∑ L_m = n`) by `M = blocks.length ≥ 1` disjoint blocks, each compressed
    (`H_m ≤ (2 - r/s) L_m`) around its OWN independent local slope `c_m ∈ ℤ`, then for EVERY affine
    reading `A·v + B` (`A ≥ 1`):
      `1000 M s³ · S_{A,B}(π) ≤ 1000 M s³ · E(π) ≤ (500 M s³ - 2 r³) n² + 1700 M s³ n + 1200 M² s³`. -/
theorem piecewise_compressed_partition_all_affine_ceiling (n r s A B : Nat)
    (hr : 0 < r) (hrs : r ≤ 2 * s) (_hA : 1 ≤ A)
    (blocks : List (Nat × Nat)) (hM : 1 ≤ blocks.length)
    (hord : OrderedDisjoint 0 n blocks)
    (hcov : sumListN (blocks.map Prod.snd) = n)
    (π : Nat → Nat)
    (hblk : ∀ b ∈ blocks, ∃ c z0 : Int, ∃ H : Nat, s * H ≤ (2 * s - r) * b.2 ∧
      ∀ k, k ≤ b.2 → z0 ≤ detrend2 π b.1 c k ∧ detrend2 π b.1 c k ≤ z0 + (H : Int)) :
    let M := blocks.length
    1000 * M * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * M * s ^ 3 * sameLenCount n π ∧
    1000 * M * s ^ 3 * sameLenCount n π ≤
      (500 * M * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * M * s ^ 3 * n + 1200 * M * M * s ^ 3 := by
  intro M
  have hAff := affine_le_sameLen A B n π
  have h1 : 1000 * M * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * M * s ^ 3 * sameLenCount n π :=
    Nat.mul_le_mul_left (1000 * M * s ^ 3) hAff
  have hColl := piecewise_compressed_partition_coll_floor n r s hr hrs blocks hord π hblk
  dsimp only at hColl
  rw [hcov] at hColl
  have h2E := two_mul_sameLen_add_coll n π
  have hmulE : 1000 * M * s ^ 3 * sameLenCount n π +
      1000 * M * s ^ 3 * sameLenCollZ n (permDrift2 n π) = 500 * M * s ^ 3 * (n * n + n) := by
    have := congrArg (fun x => 500 * M * s ^ 3 * x) h2E
    grind
  have h2C : 2 * r ^ 3 * (n * n) ≤
      1000 * M * s ^ 3 * sameLenCollZ n (permDrift2 n π) + 1200 * M * s ^ 3 * (n + M) := by
    have := Nat.mul_le_mul_left 2 hColl
    grind
  have hle_sub : 2 * r ^ 3 ≤ 500 * M * s ^ 3 := by
    have hr2s : r ^ 3 ≤ 8 * s ^ 3 := by
      have hsq : r * r ≤ 4 * (s * s) := by
        have := Nat.mul_le_mul hrs hrs; grind
      have hcb : r * r * r ≤ 8 * (s * s * s) := by
        have := Nat.mul_le_mul hsq hrs; grind
      have e1 : r ^ 3 = r * r * r := by grind
      have e2 : s ^ 3 = s * s * s := by grind
      omega
    have hM1 : 16 * s ^ 3 ≤ 500 * M * s ^ 3 := by
      have := Nat.mul_le_mul_right (s ^ 3) (by omega : 16 ≤ 500 * M)
      grind
    omega
  have hsub_mul : (500 * M * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
      500 * M * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle_sub]
  refine ⟨h1, ?_⟩
  have hdist1 : 500 * M * s ^ 3 * (n * n + n) = 500 * M * s ^ 3 * (n * n) + 500 * M * s ^ 3 * n := by grind
  have hdist2 : 1200 * M * s ^ 3 * (n + M) = 1200 * M * s ^ 3 * n + 1200 * M * M * s ^ 3 := by grind
  have hlin : 500 * M * s ^ 3 * n + 1200 * M * s ^ 3 * n = 1700 * M * s ^ 3 * n := by grind
  omega

/-! ## Section 3: Non-Contiguous Good-Window Local-Drift Master, Linear-Scale Ceiling & Constant-`T` Floor -/

/-- Every integer sequence `z : Nat → Int` has a finite global bounding box on `0 … n`. -/
theorem exists_global_range (n : Nat) (z : Nat → Int) :
    ∃ lo : Int, ∃ H : Nat, ∀ k, k ≤ n → lo ≤ z k ∧ z k ≤ lo + (H : Int) := by
  induction n with
  | zero =>
    exact ⟨z 0, 0, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; omega⟩
  | succ n ih =>
    obtain ⟨lo, H, h⟩ := ih
    let lo' : Int := min lo (z (n + 1))
    let hi' : Int := max (lo + (H : Int)) (z (n + 1))
    have hle : lo' ≤ hi' := by
      dsimp [lo', hi']
      have h1 : lo ≤ lo + (H : Int) := by omega
      omega
    refine ⟨lo', (hi' - lo').toNat, fun k hk => ?_⟩
    have hcast : lo' + ((hi' - lo').toNat : Int) = hi' := by omega
    rw [hcast]
    by_cases hkn : k ≤ n
    · have ⟨h1, h2⟩ := h k hkn
      dsimp [lo', hi']; omega
    · have heq : k = n + 1 := by omega
      subst heq; dsimp [lo', hi']; omega

/-- Count of good sliding windows `a < m` where `good a = true`. -/
def countGood (m : Nat) (good : Nat → Bool) : Nat :=
  sumN m (fun a => if good a then 1 else 0)

private theorem countGood_le (m : Nat) (good : Nat → Bool) : countGood m good ≤ m := by
  unfold countGood
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    simp only [sumN]
    cases good m <;> simp <;> omega

private theorem sumI_good_const (m : Nat) (good : Nat → Bool) (c : Int) :
    sumI m (fun a => if good a then c else 0) = (countGood m good : Int) * c := by
  unfold countGood
  induction m with
  | zero => simp [sumI, sumN]
  | succ m ih =>
    simp only [sumI, sumN, ih]
    cases good m <;> simp <;> grind

private theorem binSqSum_nonneg (m H Wz : Nat) (s : Nat → Int) :
    0 ≤ binSqSum m H Wz s := by
  unfold binSqSum
  exact sumI_nonneg _ _ (fun _ _ => sq_nonneg _)

/-- **Theorem 8 (`good_windows_local_drift_master`, 1-Line Non-Contiguous Local-Window Master):**
    For EVERY `T ≥ 2` (`T ≤ n + 1`), `W ≥ 1` (`Wz = 2 W`), ANY parity-consistent `z : Nat → Int`,
    and ANY (not necessarily contiguous!) subset `good : Nat → Bool` of `M = countGood (n+1-T) good`
    sliding `T`-windows on each of which `lo a ≤ z (a + t) ≤ lo a + H` (ZERO constraint on bad windows!):
      `(2 * M - H - Wz) * T * Wz ≤ (H + Wz) * (2 * (n + 1 - T) + 4 * sameLenCollZ n z)`. -/
theorem good_windows_local_drift_master (n T W H : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hW : 1 ≤ W)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (lo : Nat → Int)
    (hGood : ∀ a, a < n + 1 - T → good a = true → ∀ t, t < T →
      lo a ≤ z (a + t) ∧ z (a + t) ≤ lo a + (H : Int)) :
    let Wz : Nat := 2 * W
    let M : Nat := countGood (n + 1 - T) good
    (2 * (M : Int) - (H : Int) - (Wz : Int)) * (T : Int) * (Wz : Int) ≤
      ((H + Wz : Nat) : Int) * (2 * ((n + 1 - T : Nat) : Int) + 4 * (sameLenCollZ n z : Int)) := by
  intro Wz M
  obtain ⟨loG, HG, hG⟩ := exists_global_range n z
  let nb : Nat → Nat := fun _ => n + 1 - T
  let loBlk : Nat → Nat → Int := fun _ a => if good a then lo a else loG
  let HBlk : Nat → Nat → Nat := fun _ a => if good a then H else HG
  have hMaster := qstrand_sliding_fejer_master n 1 T W (by omega) hT hW (by omega) z hpar
    nb loBlk HBlk
    (fun r hr a ha t ht => by dsimp [nb] at ha; omega)
    (fun r hr a ha t ht => by
      have hr0 : r = 0 := by omega
      subst hr0
      dsimp [nb, loBlk, HBlk] at ha ⊢
      cases hga : good a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hidx : 1 * (a + t) + 0 ≤ n := by omega
        exact hG (1 * (a + t) + 0) hidx
      · simp only [↓reduceIte]
        have heq : 1 * (a + t) = a + t := by omega
        rw [heq]
        exact hGood a ha hga t ht)
  dsimp only at hMaster
  -- Simplify sumI 1
  have hLHS_simp : sumI 1 (fun r => sumI (nb r) (fun a =>
      binSqSum (T - 1) (HBlk r a) Wz (fun t => z (1 * (a + t) + r) - loBlk r a))) =
      sumI (n + 1 - T) (fun a =>
        binSqSum (T - 1) (HBlk 0 a) Wz (fun t => z (a + t) - loBlk 0 a)) := by
    simp only [sumI, Int.zero_add, nb]
    apply sumI_congr; intro a _
    have hfn : (fun t => z (1 * (a + t) + 0) - loBlk 0 a) = (fun t => z (a + t) - loBlk 0 a) := by
      funext t; congr 2; omega
    rw [hfn]
  have hnb_simp : sumI 1 (fun r => (nb r : Int)) = ((n + 1 - T : Nat) : Int) := by
    simp [sumI, nb]
  rw [hLHS_simp, hnb_simp] at hMaster
  -- Lower bound LHS by keeping only `good a = true` blocks and applying single_block_cs
  have hWz_pos : 1 ≤ Wz := by dsimp [Wz]; omega
  have hHWz_pos : (0 : Int) < ((H + Wz : Nat) : Int) := by omega
  have hCS_sum : (M : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
      ((H + Wz : Nat) : Int) * sumI (n + 1 - T) (fun a =>
        binSqSum (T - 1) (HBlk 0 a) Wz (fun t => z (a + t) - loBlk 0 a)) := by
    rw [← sumI_good_const (n + 1 - T) good (((T : Int) * (Wz : Int)) ^ 2), ← sumI_mul_left]
    apply sumI_le; intro a ha
    cases hga : good a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.mul_nonneg (Int.le_of_lt hHWz_pos) (binSqSum_nonneg _ _ _ _)
    · simp only [↓reduceIte]
      dsimp [HBlk, loBlk]
      rw [hga]; simp only [↓reduceIte]
      exact single_block_cs T H Wz (by omega) hWz_pos (fun t => z (a + t)) (lo a) (hGood a ha hga)
  -- Bound sameLenCollStep 1 n T z ≤ sameLenCollZ n z
  have hStep := sameLenCollStep_le_sameLenCollZ 1 n T (by omega) (by omega) z
  have hRHS_le : 2 * ((n + 1 - T : Nat) : Int) * (T : Int) * (Wz : Int) +
      (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
      4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 1 n T z : Int) ≤
      (T : Int) * (Wz : Int) * (2 * ((n + 1 - T : Nat) : Int) + (T : Int) * (Wz : Int) +
        4 * (sameLenCollZ n z : Int)) := by
    have hT1 : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
    have h1 : (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 ≤
        (T : Int) * (T : Int) * (Wz : Int) ^ 2 := by
      have hsq : 0 ≤ (Wz : Int) ^ 2 := sq_nonneg _
      have ha : (T : Int) * ((T - 1 : Nat) : Int) ≤ (T : Int) * (T : Int) :=
        Int.mul_le_mul_of_nonneg_left hT1 (by omega)
      exact Int.mul_le_mul_of_nonneg_right ha hsq
    have h2 : 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 1 n T z : Int) ≤
        4 * (T : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
      have ha : ((T - 1 : Nat) : Int) * (sameLenCollStep 1 n T z : Int) ≤
          (T : Int) * (sameLenCollZ n z : Int) :=
        Int.mul_le_mul hT1 (Int.ofNat_le.mpr hStep) (by omega) (by omega)
      have hb := Int.mul_le_mul_of_nonneg_left ha (by omega : (0 : Int) ≤ 4 * (Wz : Int))
      grind
    grind
  -- Combine: 2 * M * (T * Wz)^2 ≤ (H + Wz) * (T * Wz) * (2(n+1-T) + T*Wz + 4 C_same)
  have hComb : 2 * (M : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
      ((H + Wz : Nat) : Int) * ((T : Int) * (Wz : Int) *
        (2 * ((n + 1 - T : Nat) : Int) + (T : Int) * (Wz : Int) + 4 * (sameLenCollZ n z : Int))) := by
    have hA : 2 * ((M : Int) * ((T : Int) * (Wz : Int)) ^ 2) ≤
        ((H + Wz : Nat) : Int) * (2 * sumI (n + 1 - T) (fun a =>
          binSqSum (T - 1) (HBlk 0 a) Wz (fun t => z (a + t) - loBlk 0 a))) := by
      have := Int.mul_le_mul_of_nonneg_left hCS_sum (by omega : (0 : Int) ≤ 2)
      grind
    have hB := Int.mul_le_mul_of_nonneg_left (Int.le_trans hMaster hRHS_le) (Int.le_of_lt hHWz_pos)
    grind
  -- Cancel T * Wz > 0!
  have hTW_pos : (0 : Int) < (T : Int) * (Wz : Int) := Int.mul_pos (by omega) (by omega)
  have hFact : ((T : Int) * (Wz : Int)) * (2 * (M : Int) * ((T : Int) * (Wz : Int))) ≤
      ((T : Int) * (Wz : Int)) * (((H + Wz : Nat) : Int) *
        (2 * ((n + 1 - T : Nat) : Int) + (T : Int) * (Wz : Int) + 4 * (sameLenCollZ n z : Int))) := by
    grind
  have hCanc := Int.le_of_mul_le_mul_left hFact hTW_pos
  grind

/-- Core algebraic step shared by linear-scale and constant-`T` corollaries:
    choosing `W = r * M / (4 * s)` cancels `M` cleanly whenever `4 * s ≤ r * M`. -/
theorem good_windows_cancelled_TW (n T r s H : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n + 1) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (lo : Nat → Int)
    (hH : s * H ≤ (2 * s - r) * countGood (n + 1 - T) good)
    (hM4 : 4 * s ≤ r * countGood (n + 1 - T) good)
    (hGood : ∀ a, a < n + 1 - T → good a = true → ∀ t, t < T →
      lo a ≤ z (a + t) ∧ z (a + t) ≤ lo a + (H : Int)) :
    let M := countGood (n + 1 - T) good
    let W := r * M / (4 * s)
    4 * s * (2 * W) ≥ r * M ∧
    r * T * (2 * W) ≤ 4 * s * (2 * n + 4 * sameLenCollZ n z) := by
  intro M W
  have hs_pos : 0 < s := by omega
  have hW_ge1 : 1 ≤ W := by
    dsimp [W, M]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * s)).mpr (by omega)
  have hW_up : 4 * s * W ≤ r * M := Nat.mul_div_le (r * M) (4 * s)
  have hW_lo : r * M ≤ 4 * s * (2 * W) := by
    have hdiv : 4 * s * W + r * M % (4 * s) = r * M := Nat.div_add_mod (r * M) (4 * s)
    have hmod : r * M % (4 * s) < 4 * s := Nat.mod_lt (r * M) (by omega : 0 < 4 * s)
    have h2 : 4 * s * W + 4 * s ≤ 4 * s * (2 * W) := by
      have := Nat.mul_le_mul_left (4 * s) (by omega : W + 1 ≤ 2 * W)
      grind
    omega
  have hMaster := good_windows_local_drift_master n T W H hT hTn hW_ge1 z hpar good lo hGood
  dsimp only at hMaster
  -- Show 2*s*(2*M - H - 2*W) ≥ r*M and 2*s*(H + 2*W) ≤ 4*s*M
  have hM_pos : (0 : Int) < (M : Int) := by
    have : 0 < M := by
      by_cases hm : M = 0
      · have hM4' : 4 * s ≤ r * M := hM4
        rw [hm, Nat.mul_zero] at hM4'; omega
      · omega
    omega
  have hL_ge : (r : Int) * (M : Int) ≤ 2 * (s : Int) * (2 * (M : Int) - (H : Int) - ((2 * W : Nat) : Int)) := by
    have hH_I : (s : Int) * (H : Int) ≤ (2 * (s : Int) - (r : Int)) * (M : Int) := by
      have h1 : ((s * H : Nat) : Int) ≤ (((2 * s - r) * M : Nat) : Int) := Int.ofNat_le.mpr hH
      have h2 : (((2 * s - r : Nat) : Int)) = 2 * (s : Int) - (r : Int) := by omega
      push_cast at h1; rw [h2] at h1; exact h1
    have hW_I : 2 * (s : Int) * ((2 * W : Nat) : Int) ≤ (r : Int) * (M : Int) := by
      have h1 : ((4 * s * W : Nat) : Int) ≤ ((r * M : Nat) : Int) := Int.ofNat_le.mpr hW_up
      push_cast at h1; grind
    grind
  have hR_le : 2 * (s : Int) * ((H + 2 * W : Nat) : Int) ≤ 4 * (s : Int) * (M : Int) := by
    have hH_I : (s : Int) * (H : Int) ≤ (2 * (s : Int) - (r : Int)) * (M : Int) := by
      have h1 : ((s * H : Nat) : Int) ≤ (((2 * s - r) * M : Nat) : Int) := Int.ofNat_le.mpr hH
      have h2 : (((2 * s - r : Nat) : Int)) = 2 * (s : Int) - (r : Int) := by omega
      push_cast at h1; rw [h2] at h1; exact h1
    have hW_I : 2 * (s : Int) * ((2 * W : Nat) : Int) ≤ (r : Int) * (M : Int) := by
      have h1 : ((4 * s * W : Nat) : Int) ≤ ((r * M : Nat) : Int) := Int.ofNat_le.mpr hW_up
      push_cast at h1; grind
    push_cast; grind
  have hTW_nn : (0 : Int) ≤ (T : Int) * ((2 * W : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
  have h1 : (r : Int) * (M : Int) * ((T : Int) * ((2 * W : Nat) : Int)) ≤
      2 * (s : Int) * (((2 * (M : Int) - (H : Int) - ((2 * W : Nat) : Int)) * (T : Int) * ((2 * W : Nat) : Int))) := by
    have := Int.mul_le_mul_of_nonneg_right hL_ge hTW_nn
    grind
  have h2 : 2 * (s : Int) * (((2 * (M : Int) - (H : Int) - ((2 * W : Nat) : Int)) * (T : Int) * ((2 * W : Nat) : Int))) ≤
      2 * (s : Int) * (((H + 2 * W : Nat) : Int) * (2 * ((n + 1 - T : Nat) : Int) + 4 * (sameLenCollZ n z : Int))) :=
    Int.mul_le_mul_of_nonneg_left hMaster (by omega)
  have h3 : 2 * (s : Int) * (((H + 2 * W : Nat) : Int) * (2 * ((n + 1 - T : Nat) : Int) + 4 * (sameLenCollZ n z : Int))) ≤
      4 * (s : Int) * (M : Int) * (2 * (n : Int) + 4 * (sameLenCollZ n z : Int)) := by
    have hA : (2 * (s : Int) * ((H + 2 * W : Nat) : Int)) * (2 * ((n + 1 - T : Nat) : Int) + 4 * (sameLenCollZ n z : Int)) ≤
        (4 * (s : Int) * (M : Int)) * (2 * (n : Int) + 4 * (sameLenCollZ n z : Int)) :=
      Int.mul_le_mul hR_le (by omega) (by omega) (Int.mul_nonneg (by omega) (Int.le_of_lt hM_pos))
    grind
  have hComb : (M : Int) * ((r : Int) * (T : Int) * ((2 * W : Nat) : Int)) ≤
      (M : Int) * (4 * (s : Int) * (2 * (n : Int) + 4 * (sameLenCollZ n z : Int))) := by
    have := Int.le_trans (Int.le_trans h1 h2) h3
    grind
  have hCanc := Int.le_of_mul_le_mul_left hComb hM_pos
  have hNat : r * T * (2 * W) ≤ 4 * s * (2 * n + 4 * sameLenCollZ n z) := by
    exact Int.ofNat_le.mp (by push_cast; exact hCanc)
  exact ⟨hW_lo, hNat⟩

/-- **Theorem 9 (`good_windows_linear_scale_coll_floor`, Zero-`n₀` Non-Contiguous Linear-Scale Floor):**
    For EVERY `n : Nat` (ZERO `n₀`!), EVERY window scale `K_T ≥ 2` (`T = n / K_T`), EVERY
    `0 < r ≤ 2 * s`, EVERY `0 < u ≤ v`, and ANY parity-consistent `z : Nat → Int`:
    if ANY (not necessarily contiguous!) subset of `M = countGood (n + 1 - n / K_T) good` sliding
    windows has density `v * M ≥ u * n` and local drift height `s * H ≤ (2 * s - r) * M`
    (with ZERO constraint on all other windows!), then:
      `r² * u * n² ≤ 128 * K_T * s² * v * sameLenCollZ n z + 64 * K_T * s² * v * n`. -/
theorem good_windows_linear_scale_coll_floor (n K_T r s u v H : Nat)
    (hKT : 2 ≤ K_T) (hr : 0 < r) (hrs : r ≤ 2 * s) (_hu : 0 < u) (huv : u ≤ v)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (good : Nat → Bool) (lo : Nat → Int)
    (hDens : u * n ≤ v * countGood (n + 1 - n / K_T) good)
    (hH : s * H ≤ (2 * s - r) * countGood (n + 1 - n / K_T) good)
    (hGood : ∀ a, a < n + 1 - n / K_T → good a = true → ∀ t, t < n / K_T →
      lo a ≤ z (a + t) ∧ z (a + t) ≤ lo a + (H : Int)) :
    r ^ 2 * u * (n * n) ≤
      128 * K_T * s ^ 2 * v * sameLenCollZ n z + 64 * K_T * s ^ 2 * v * n := by
  let T : Nat := n / K_T
  let M : Nat := countGood (n + 1 - T) good
  have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
    have hmul : r * r ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hrs hrs
    have e1 : r ^ 2 = r * r := by grind
    have e2 : (2 * s) * (2 * s) = 4 * s ^ 2 := by grind
    omega
  by_cases hn_sm : n < 2 * K_T
  · -- Small n < 2 * K_T: r^2 * u * n^2 ≤ 4 s^2 v * (2 K_T * n) = 8 K_T s^2 v n ≤ 64 K_T s^2 v n
    have h1 : r ^ 2 * u ≤ 4 * s ^ 2 * v := Nat.mul_le_mul hr2 huv
    have h2 : n * n ≤ 2 * K_T * n := Nat.mul_le_mul_right n (by omega)
    have h3 : r ^ 2 * u * (n * n) ≤ (4 * s ^ 2 * v) * (2 * K_T * n) := Nat.mul_le_mul h1 h2
    have h4 : (4 * s ^ 2 * v) * (2 * K_T * n) = 8 * (K_T * s ^ 2 * v * n) := by grind
    have h5 : 64 * K_T * s ^ 2 * v * n = 64 * (K_T * s ^ 2 * v * n) := by grind
    omega
  · by_cases hM_sm : r * M < 4 * s
    · -- Small r * M < 4 * s ⇒ r * u * n ≤ r * v * M < 4 * s * v ⇒ r^2 u n^2 ≤ 8 s^2 v n
      have hrun : r * u * n ≤ 4 * s * v := by
        have h1 : r * (u * n) ≤ r * (v * M) := Nat.mul_le_mul_left r hDens
        have h2 : v * (r * M) ≤ v * (4 * s) := Nat.mul_le_mul_left v (by omega)
        grind
      have hprod : (r * n) * (r * u * n) ≤ (2 * s * n) * (4 * s * v) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right n hrs) hrun
      have hL : (r * n) * (r * u * n) = r ^ 2 * u * (n * n) := by grind
      have hR : (2 * s * n) * (4 * s * v) = 8 * s ^ 2 * v * n := by grind
      have hK : 8 * s ^ 2 * v * n ≤ 64 * K_T * s ^ 2 * v * n := by
        have := Nat.mul_le_mul_right (s ^ 2 * v * n) (by omega : 8 ≤ 64 * K_T)
        grind
      omega
    · -- Main regime: n ≥ 2 * K_T and r * M ≥ 4 * s
      have hT_ge2 : 2 ≤ T := (Nat.le_div_iff_mul_le (by omega : 0 < K_T)).mpr (by omega)
      have hTn : T ≤ n + 1 := by
        have : n / K_T ≤ n := Nat.div_le_self n K_T
        omega
      have hM4 : 4 * s ≤ r * countGood (n + 1 - T) good := by dsimp [M] at hM_sm; omega
      have hres := good_windows_cancelled_TW n T r s H hT_ge2 hTn hr hrs z hpar good lo
        hH hM4 hGood
      have hW_lo : 4 * s * (2 * (r * M / (4 * s))) ≥ r * M := hres.1
      have hTW_up : r * T * (2 * (r * M / (4 * s))) ≤ 4 * s * (2 * n + 4 * sameLenCollZ n z) := hres.2
      let W : Nat := r * M / (4 * s)
      -- 2 * K_T * T ≥ n (since T = n / K_T ≥ 2 ⇒ n = K_T * T + n % K_T < K_T * (T + 1) ≤ 2 K_T * T)
      have hT_lo : n ≤ 2 * K_T * T := by
        have hdiv : K_T * T + n % K_T = n := Nat.div_add_mod n K_T
        have hmod : n % K_T < K_T := Nat.mod_lt n (by omega : 0 < K_T)
        have h1 : K_T * T + K_T ≤ 2 * K_T * T := by
          have := Nat.mul_le_mul_left K_T (by omega : T + 1 ≤ 2 * T)
          grind
        omega
      -- 4 * s * v * (2 * W) ≥ r * v * M ≥ r * u * n
      have hWv_lo : r * u * n ≤ 4 * s * v * (2 * W) := by
        have h1 : r * (u * n) ≤ r * (v * M) := Nat.mul_le_mul_left r hDens
        have h2 : v * (r * M) ≤ v * (4 * s * (2 * W)) := Nat.mul_le_mul_left v hW_lo
        grind
      -- Multiply hT_lo and hWv_lo: r * u * n^2 ≤ 8 * K_T * s * v * T * (2 * W)
      have hMul1 : n * (r * u * n) ≤ (2 * K_T * T) * (4 * s * v * (2 * W)) :=
        Nat.mul_le_mul hT_lo hWv_lo
      have hMul2 : r * (n * (r * u * n)) ≤ r * ((2 * K_T * T) * (4 * s * v * (2 * W))) :=
        Nat.mul_le_mul_left r hMul1
      have hMul3 : (8 * K_T * s * v) * (r * T * (2 * W)) ≤
          (8 * K_T * s * v) * (4 * s * (2 * n + 4 * sameLenCollZ n z)) :=
        Nat.mul_le_mul_left (8 * K_T * s * v) hTW_up
      have hL : r * (n * (r * u * n)) = r ^ 2 * u * (n * n) := by grind
      have hM_eq : r * ((2 * K_T * T) * (4 * s * v * (2 * W))) =
          (8 * K_T * s * v) * (r * T * (2 * W)) := by grind
      have hR : (8 * K_T * s * v) * (4 * s * (2 * n + 4 * sameLenCollZ n z)) =
          128 * K_T * s ^ 2 * v * sameLenCollZ n z + 64 * K_T * s ^ 2 * v * n := by grind
      omega

/-- **Theorem 10 (`good_windows_linear_scale_all_affine_ceiling`, Non-Contiguous All-Affine Ceiling):**
    Under the hypotheses of `good_windows_linear_scale_coll_floor` for `permDrift2 n π`,
    across EVERY affine reading `A·v + B` (`A ≥ 1`) and EVERY `n : Nat` (ZERO `n₀`!):
      `256 K_T s² v · S_{A,B}(π) ≤ 256 K_T s² v · E(π) ≤ (128 K_T s² v - 2 r² u) n² + 256 K_T s² v · n`. -/
theorem good_windows_linear_scale_all_affine_ceiling (n K_T r s u v H A B : Nat)
    (hKT : 2 ≤ K_T) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u) (huv : u ≤ v) (_hA : 1 ≤ A)
    (π : Nat → Nat) (good : Nat → Bool) (lo : Nat → Int)
    (hDens : u * n ≤ v * countGood (n + 1 - n / K_T) good)
    (hH : s * H ≤ (2 * s - r) * countGood (n + 1 - n / K_T) good)
    (hGood : ∀ a, a < n + 1 - n / K_T → good a = true → ∀ t, t < n / K_T →
      lo a ≤ permDrift2 n π (a + t) ∧ permDrift2 n π (a + t) ≤ lo a + (H : Int)) :
    256 * K_T * s ^ 2 * v * affineDistinctCount A B n π ≤ 256 * K_T * s ^ 2 * v * sameLenCount n π ∧
    256 * K_T * s ^ 2 * v * sameLenCount n π ≤
      (128 * K_T * s ^ 2 * v - 2 * r ^ 2 * u) * (n * n) + 256 * K_T * s ^ 2 * v * n := by
  have hAff := affine_le_sameLen A B n π
  have h1 : 256 * K_T * s ^ 2 * v * affineDistinctCount A B n π ≤
      256 * K_T * s ^ 2 * v * sameLenCount n π :=
    Nat.mul_le_mul_left (256 * K_T * s ^ 2 * v) hAff
  have hColl := good_windows_linear_scale_coll_floor n K_T r s u v H hKT hr hrs hu huv
    (permDrift2 n π) (permDrift2_const_diff_parity n π) good lo hDens hH hGood
  have h2E := two_mul_sameLen_add_coll n π
  have hmulE : 256 * K_T * s ^ 2 * v * sameLenCount n π +
      256 * K_T * s ^ 2 * v * sameLenCollZ n (permDrift2 n π) =
      128 * K_T * s ^ 2 * v * (n * n + n) := by
    have := congrArg (fun x => 128 * K_T * s ^ 2 * v * x) h2E
    grind
  have h2C : 2 * r ^ 2 * u * (n * n) ≤
      256 * K_T * s ^ 2 * v * sameLenCollZ n (permDrift2 n π) + 128 * K_T * s ^ 2 * v * n := by
    have := Nat.mul_le_mul_left 2 hColl
    grind
  have hsub_le : 2 * r ^ 2 * u ≤ 128 * K_T * s ^ 2 * v := by
    have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
      have hmul : r * r ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hrs hrs
      have e1 : r ^ 2 = r * r := by grind
      have e2 : (2 * s) * (2 * s) = 4 * s ^ 2 := by grind
      omega
    have h1' : 2 * r ^ 2 * u ≤ 8 * s ^ 2 * v := by
      have := Nat.mul_le_mul hr2 huv; grind
    have h2' : 8 * s ^ 2 * v ≤ 128 * K_T * s ^ 2 * v := by
      have := Nat.mul_le_mul_right (s ^ 2 * v) (by omega : 8 ≤ 128 * K_T)
      grind
    omega
  have hsub_mul : (128 * K_T * s ^ 2 * v - 2 * r ^ 2 * u) * (n * n) + 2 * r ^ 2 * u * (n * n) =
      128 * K_T * s ^ 2 * v * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsub_le]
  have hdist : 128 * K_T * s ^ 2 * v * (n * n + n) =
      128 * K_T * s ^ 2 * v * (n * n) + 128 * K_T * s ^ 2 * v * n := by grind
  have hlin : 128 * K_T * s ^ 2 * v * n + 128 * K_T * s ^ 2 * v * n =
      256 * K_T * s ^ 2 * v * n := by grind
  exact ⟨h1, by omega⟩

/-- **Theorem 11 (`zero_sameLen_constant_window_drift_floor`, Constant-Window-Length `C_same = 0` Floor):**
    For ANY **FIXED CONSTANT** window length `T ≥ 2` satisfying `32 * s² * v < r² * u * T`
    (INDEPENDENT of `n`!), ANY `n ≥ T` with `4 * s * v ≤ r * u * n`, and ANY `π` with ZERO
    same-length collisions (`sameLenCount n π = n * (n + 1) / 2`):
    NO subset of `M` sliding `T`-windows with density `v * M ≥ u * n` can all stay within local
    drift diameter `H` satisfying `s * H ≤ (2 * s - r) * M`! -/
theorem zero_sameLen_constant_window_drift_floor (n T r s u v H : Nat)
    (hT : 2 ≤ T) (hTn : T ≤ n) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u)
    (hTbig : 32 * s ^ 2 * v < r ^ 2 * u * T)
    (hn : 4 * s * v ≤ r * u * n)
    (π : Nat → Nat) (hZero : sameLenCount n π = n * (n + 1) / 2)
    (good : Nat → Bool) (lo : Nat → Int)
    (hDens : u * n ≤ v * countGood (n + 1 - T) good)
    (hGood : ∀ a, a < n + 1 - T → good a = true → ∀ t, t < T →
      lo a ≤ permDrift2 n π (a + t) ∧ permDrift2 n π (a + t) ≤ lo a + (H : Int)) :
    (2 * s - r) * countGood (n + 1 - T) good < s * H := by
  apply Classical.byContradiction
  intro hnot
  have hH : s * H ≤ (2 * s - r) * countGood (n + 1 - T) good := by omega
  let M := countGood (n + 1 - T) good
  have hv_pos : 0 < v := by
    by_cases hv : v = 0
    · rw [hv, Nat.zero_mul] at hDens
      have : 0 < u * n := Nat.mul_pos hu (by omega)
      omega
    · omega
  have hM4 : 4 * s ≤ r * M := by
    have h1 : 4 * s * v ≤ r * (u * n) := by grind
    have h2 : r * (u * n) ≤ r * (v * M) := Nat.mul_le_mul_left r hDens
    have h3 : v * (4 * s) ≤ v * (r * M) := by grind
    exact Nat.le_of_mul_le_mul_left h3 hv_pos
  have hres := good_windows_cancelled_TW n T r s H hT (by omega) hr hrs
    (permDrift2 n π) (permDrift2_const_diff_parity n π) good lo hH hM4 hGood
  let W := r * M / (4 * s)
  have hW_lo : 4 * s * (2 * W) ≥ r * M := hres.1
  have hTW_up : r * T * (2 * W) ≤ 4 * s * (2 * n + 4 * sameLenCollZ n (permDrift2 n π)) := hres.2
  have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h; exact h
  have hC0 : sameLenCollZ n (permDrift2 n π) = 0 := by
    unfold sameLenCollZ; rw [hEeq, hZero]; omega
  rw [hC0, Nat.mul_zero, Nat.add_zero] at hTW_up
  -- 4*s*v * (2*W) ≥ r*v*M ≥ r*u*n, multiply by r*T:
  -- r^2 * u * T * n ≤ 4*s*v * (r * T * (2*W)) ≤ 4*s*v * (4*s * (2*n)) = 32*s^2*v * n
  have hWv_lo : r * u * n ≤ 4 * s * v * (2 * W) := by
    have h1 : r * (u * n) ≤ r * (v * M) := Nat.mul_le_mul_left r hDens
    have h2 : v * (r * M) ≤ v * (4 * s * (2 * W)) := Nat.mul_le_mul_left v hW_lo
    grind
  have hL : r * T * (r * u * n) ≤ r * T * (4 * s * v * (2 * W)) :=
    Nat.mul_le_mul_left (r * T) hWv_lo
  have hR : 4 * s * v * (r * T * (2 * W)) ≤ 4 * s * v * (4 * s * (2 * n)) :=
    Nat.mul_le_mul_left (4 * s * v) hTW_up
  have hComb : n * (r ^ 2 * u * T) ≤ n * (32 * s ^ 2 * v) := by
    have e1 : r * T * (r * u * n) = n * (r ^ 2 * u * T) := by grind
    have e2 : r * T * (4 * s * v * (2 * W)) = 4 * s * v * (r * T * (2 * W)) := by grind
    have e3 : 4 * s * v * (4 * s * (2 * n)) = n * (32 * s ^ 2 * v) := by grind
    omega
  have hFin := Nat.le_of_mul_le_mul_left hComb (by omega : 0 < n)
  omega

/-! ## Section 4: Exact Prime-AP Zero-SameLen Theorem & Constant-Window Discrepancy Floor (`FAM-70 ✓`) -/

/-- Elementary primality predicate (pure Init-only, zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Init-only Bézout identity for `Nat.gcd`: `∃ x y : Int, x * a + y * b = gcd a b`. -/
theorem nat_gcd_bezout (a b : Nat) :
    ∃ x y : Int, x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      obtain ⟨x', y', hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        exact Nat.gcd_comm _ _
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have h' : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Nat.cast h
        push_cast at h'; grind
      refine ⟨y', x' - y' * ((a / b : Nat) : Int), ?_⟩
      rw [hgcd, ← hxy]
      grind

theorem coprime_dvd_mul_right (p a b : Nat) (hcop : Nat.gcd a p = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.gcd_zero_right] at hcop
    rw [hcop, Nat.one_mul] at hdvd
    exact hdvd
  · obtain ⟨x, y, hxy⟩ := nat_gcd_bezout a p
    rw [hcop] at hxy
    obtain ⟨k, hk⟩ := hdvd
    have hEq : (b : Int) = (p : Int) * (x * (k : Int) + y * (b : Int)) := by
      have hkI : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have := congrArg (fun t : Nat => (t : Int)) hk
        push_cast at this; exact this
      have hb1 : x * ((a : Int) * (b : Int)) + y * (p : Int) * (b : Int) = (b : Int) := by
        have := congrArg (fun t => t * (b : Int)) hxy
        grind
      rw [hkI] at hb1
      grind
    let qI : Int := x * (k : Int) + y * (b : Int)
    have hq_nn : 0 ≤ qI := by
      have hp_pos : (0 : Int) < (p : Int) := by omega
      by_cases hlt : qI < 0
      · have hneg : (p : Int) * qI < 0 := by
          have := Int.mul_pos hp_pos (by omega : 0 < -qI)
          grind
        have hEq' : (b : Int) = (p : Int) * qI := hEq
        omega
      · omega
    refine ⟨qI.toNat, ?_⟩
    have hcast : ((p * qI.toNat : Nat) : Int) = (b : Int) := by
      push_cast
      have : (qI.toNat : Int) = qI := by omega
      rw [this]; exact hEq.symm
    exact Int.ofNat.inj hcast.symm

/-- Euclid's lemma for `IsPrimeNat`: `p ∣ a * b → p ∣ a ∨ p ∣ b`. -/
theorem isPrimeNat_dvd_mul (p a b : Nat) (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg_dvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hg_dvd with h1 | hp_eq
  · exact Or.inr (coprime_dvd_mul_right p a b h1 hdvd)
  · left
    have hga : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp_eq] at hga
    exact hga

private theorem dvd_of_add_mod_eq (p a b : Nat) (hp : 0 < p) (h : (a + b) % p = a % p) : p ∣ b := by
  have h1 : (a % p + b % p) % p = (a % p + 0) % p := by
    rw [← Nat.add_mod, Nat.add_zero, Nat.mod_mod]
    exact h
  have h2 := nat_mod_add_eq_cancel p (a % p) (b % p) 0 (Nat.mod_lt b hp) hp h1
  exact Nat.dvd_of_mod_eq_zero h2

/-- Prime arithmetic-progression permutation (`FAM-70`): `v_i = 1 + (d * (i + 1)) % p`. -/
def primeAP (p d i : Nat) : Nat :=
  1 + (d * (i + 1)) % p

/-- **Theorem 12 (`primeAP_isPerm`, Prime APs Are Valid Permutations for Every Prime `p`, `1 ≤ d < p`):** -/
theorem primeAP_isPerm (p d : Nat) (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p) :
    IsPerm p (primeAP p d) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hBnd : ∀ i, i < p → 1 ≤ primeAP p d i ∧ primeAP p d i ≤ p := by
    intro i _
    unfold primeAP
    have hlt := Nat.mod_lt (d * (i + 1)) hp_pos
    omega
  have hInj : ∀ i j, i < p → j < p → primeAP p d i = primeAP p d j → i = j := by
    intro i j hi hj heq
    unfold primeAP at heq
    have hmod : (d * (i + 1)) % p = (d * (j + 1)) % p := by omega
    by_cases hij : i ≤ j
    · have hsub : d * (j + 1) = d * (i + 1) + d * (j - i) := by
        have : j + 1 = (i + 1) + (j - i) := by omega
        rw [this, Nat.mul_add]
      have hdvd : p ∣ d * (j - i) :=
        dvd_of_add_mod_eq p (d * (i + 1)) (d * (j - i)) hp_pos (by rw [← hsub]; exact hmod.symm)
      rcases isPrimeNat_dvd_mul p d (j - i) hp hdvd with hpd | hpji
      · have hle := Nat.le_of_dvd (by omega) hpd; omega
      · by_cases h0 : j - i = 0
        · omega
        · have hle := Nat.le_of_dvd (by omega) hpji; omega
    · have hsub : d * (i + 1) = d * (j + 1) + d * (i - j) := by
        have : i + 1 = (j + 1) + (i - j) := by omega
        rw [this, Nat.mul_add]
      have hdvd : p ∣ d * (i - j) :=
        dvd_of_add_mod_eq p (d * (j + 1)) (d * (i - j)) hp_pos (by rw [← hsub]; exact hmod)
      rcases isPrimeNat_dvd_mul p d (i - j) hp hdvd with hpd | hpij
      · have hle := Nat.le_of_dvd (by omega) hpd; omega
      · have hle := Nat.le_of_dvd (by omega) hpij; omega
  have hSurj : ∀ v, 1 ≤ v → v ≤ p → ∃ i, i < p ∧ primeAP p d i = v := by
    intro v hv1 hvp
    apply Classical.byContradiction
    intro hno
    let vals := (List.range p).map (primeAP p d)
    have hnd : vals.Nodup :=
      nodup_map_of_inj (primeAP p d) (List.range p) List.nodup_range (fun a ha b hb h =>
        hInj a b (List.mem_range.mp ha) (List.mem_range.mp hb) h)
    let target := ((List.range p).map (· + 1)).filter (· != v)
    have hsub : ∀ x, x ∈ vals → x ∈ target := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      have ⟨h1, h2⟩ := hBnd i hi'
      have hne : primeAP p d i ≠ v := fun h => hno ⟨i, hi', h⟩
      refine List.mem_filter.mpr ⟨?_, by simp [hne]⟩
      exact List.mem_map.mpr ⟨primeAP p d i - 1, List.mem_range.mpr (by omega), by omega⟩
    have hlen_le := nodup_length_le_of_subset_poly vals target hnd hsub
    have hvals_len : vals.length = p := by simp [vals]
    have hv_in : v ∈ (List.range p).map (· + 1) :=
      List.mem_map.mpr ⟨v - 1, List.mem_range.mpr (by omega), by omega⟩
    have hfilt_lt : target.length < ((List.range p).map (· + 1)).length := by
      have hAux : ∀ (L : List Nat), v ∈ L → (L.filter (· != v)).length < L.length := by
        intro L hm
        induction L with
        | nil => exact absurd hm List.not_mem_nil
        | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hav : a = v
          · subst hav; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le (· != a) as; omega
          · have hne : (a != v) = true := by simp [hav]
            rw [hne]; simp only [↓reduceIte, List.length_cons]
            rcases List.mem_cons.mp hm with rfl | hmem
            · exact absurd rfl hav
            · have := ih hmem; omega
      exact hAux _ hv_in
    have hfull_len : ((List.range p).map (· + 1)).length = p := by simp
    omega
  exact ⟨hBnd, hInj, hSurj⟩

private theorem rangeSum_primeAP_mod (p d i L : Nat) :
    rangeSum (primeAP p d) i L % p =
      (L + d * L * i + d * sumN L (fun t => t + 1)) % p := by
  induction L with
  | zero => simp [rangeSum, sumN]
  | succ L ih =>
    have hstep : rangeSum (primeAP p d) i (L + 1) =
        rangeSum (primeAP p d) i L + primeAP p d (i + L) := by
      have h := E34OE.rangeSum_add (primeAP p d) i L 1
      have h1 : rangeSum (primeAP p d) (i + L) 1 = primeAP p d (i + L) := by
        simp [rangeSum]
      rw [h, h1]
    rw [hstep, Nat.add_mod, ih]
    unfold primeAP
    have hA : (1 + (d * (i + L + 1)) % p) % p = (1 + d * (i + L + 1)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hA, ← Nat.add_mod]
    simp only [sumN]
    congr 1
    grind

/-- **Theorem 13 (`primeAP_zero_sameLen`, Exact Zero Same-Length Collisions for ALL Prime APs `FAM-70 ✓`):**
    For EVERY prime `p` and EVERY `1 ≤ d < p`, `primeAP p d` has ZERO same-length collisions:
      `sameLenCount p (primeAP p d) = p * (p + 1) / 2`. -/
theorem primeAP_zero_sameLen (p d : Nat) (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p) :
    sameLenCount p (primeAP p d) = p * (p + 1) / 2 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hEeq : sameLenCountZ p (permDrift2 p (primeAP p d)) = sameLenCount p (primeAP p d) := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount p (primeAP p d) 0
    have hcon : (fun k => permDrift2 p (primeAP p d) k - 0) = permDrift2 p (primeAP p d) := by
      funext k; omega
    rw [hcon] at h; exact h
  rw [← hEeq]
  -- Show lenDiffCount p (permDrift2 p (primeAP p d)) (r + 1) = p - r for every r < p!
  have hPerLen : ∀ r, r < p → lenDiffCount p (permDrift2 p (primeAP p d)) (r + 1) = p - r := by
    intro r hr
    let ℓ : Nat := r + 1
    unfold lenDiffCount lenDiffList
    have hnd : ((List.range (p + 1 - ℓ)).map
        (fun i => permDrift2 p (primeAP p d) (i + ℓ) - permDrift2 p (primeAP p d) i)).Nodup := by
      apply nodup_map_of_inj _ _ List.nodup_range
      intro i hi j hj heq
      have hi' : i < p + 1 - ℓ := List.mem_range.mp hi
      have hj' : j < p + 1 - ℓ := List.mem_range.mp hj
      -- permDrift2 diff equality implies rangeSum equality
      have hRS : rangeSum (primeAP p d) i ℓ = rangeSum (primeAP p d) j ℓ := by
        unfold permDrift2 at heq
        have ha : rangeSum (primeAP p d) 0 (i + ℓ) =
            rangeSum (primeAP p d) 0 i + rangeSum (primeAP p d) i ℓ := by
          simpa using E34OE.rangeSum_add (primeAP p d) 0 i ℓ
        have hb : rangeSum (primeAP p d) 0 (j + ℓ) =
            rangeSum (primeAP p d) 0 j + rangeSum (primeAP p d) j ℓ := by
          simpa using E34OE.rangeSum_add (primeAP p d) 0 j ℓ
        rw [ha, hb] at heq
        push_cast at heq
        have : ((rangeSum (primeAP p d) i ℓ : Nat) : Int) = ((rangeSum (primeAP p d) j ℓ : Nat) : Int) := by
          grind
        exact Int.ofNat.inj this
      by_cases hℓp : ℓ = p
      · omega
      · have hℓ_lt : ℓ < p := by omega
        have hmod := congrArg (· % p) hRS
        rw [rangeSum_primeAP_mod, rangeSum_primeAP_mod] at hmod
        by_cases hij : i ≤ j
        · have hsub : ℓ + d * ℓ * j + d * sumN ℓ (fun t => t + 1) =
              (ℓ + d * ℓ * i + d * sumN ℓ (fun t => t + 1)) + d * ℓ * (j - i) := by
            have : j = i + (j - i) := by omega
            conv => lhs; rw [this]
            grind
          have hdvd : p ∣ d * ℓ * (j - i) :=
            dvd_of_add_mod_eq p _ (d * ℓ * (j - i)) hp_pos (by rw [← hsub]; exact hmod.symm)
          rcases isPrimeNat_dvd_mul p (d * ℓ) (j - i) hp hdvd with hpdl | hpji
          · rcases isPrimeNat_dvd_mul p d ℓ hp hpdl with hpd | hpℓ
            · have := Nat.le_of_dvd (by omega) hpd; omega
            · have := Nat.le_of_dvd (by omega) hpℓ; omega
          · by_cases h0 : j - i = 0
            · omega
            · have := Nat.le_of_dvd (by omega) hpji; omega
        · have hsub : ℓ + d * ℓ * i + d * sumN ℓ (fun t => t + 1) =
              (ℓ + d * ℓ * j + d * sumN ℓ (fun t => t + 1)) + d * ℓ * (i - j) := by
            have : i = j + (i - j) := by omega
            conv => lhs; rw [this]
            grind
          have hdvd : p ∣ d * ℓ * (i - j) :=
            dvd_of_add_mod_eq p _ (d * ℓ * (i - j)) hp_pos (by rw [← hsub]; exact hmod)
          rcases isPrimeNat_dvd_mul p (d * ℓ) (i - j) hp hdvd with hpdl | hpij
          · rcases isPrimeNat_dvd_mul p d ℓ hp hpdl with hpd | hpℓ
            · have := Nat.le_of_dvd (by omega) hpd; omega
            · have := Nat.le_of_dvd (by omega) hpℓ; omega
          · have := Nat.le_of_dvd (by omega) hpij; omega
    rw [eraseDups_eq_of_nodup _ hnd, List.length_map, List.length_range]
    dsimp [ℓ]; omega
  unfold sameLenCountZ
  rw [sumN_congr p _ (fun r => p - r) hPerLen]
  have htri := sumN_tri p
  omega

/-- **Theorem 14 (`primeAP_constant_window_drift_floor`, Universal Constant-Window Discrepancy Floor
    for ALL Prime APs):**
    For EVERY fixed constant window length `T ≥ 2` with `32 * s² * v < r² * u * T`, EVERY prime
    `p ≥ T` with `4 * s * v ≤ r * u * p`, and EVERY step `1 ≤ d < p`:
    NO subset of `M` sliding `T`-windows (`v * M ≥ u * p`) of `primeAP p d` can all stay within
    local drift height `H` satisfying `s * H ≤ (2 * s - r) * M`. -/
theorem primeAP_constant_window_drift_floor (p d T r s u v H : Nat)
    (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hT : 2 ≤ T) (hTp : T ≤ p) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u)
    (hTbig : 32 * s ^ 2 * v < r ^ 2 * u * T)
    (hpn : 4 * s * v ≤ r * u * p)
    (good : Nat → Bool) (lo : Nat → Int)
    (hDens : u * p ≤ v * countGood (p + 1 - T) good)
    (hGood : ∀ a, a < p + 1 - T → good a = true → ∀ t, t < T →
      lo a ≤ permDrift2 p (primeAP p d) (a + t) ∧
      permDrift2 p (primeAP p d) (a + t) ≤ lo a + (H : Int)) :
    (2 * s - r) * countGood (p + 1 - T) good < s * H :=
  zero_sameLen_constant_window_drift_floor p T r s u v H hT hTp hr hrs hu hTbig hpn
    (primeAP p d) (primeAP_zero_sameLen p d hp hd1 hdp) good lo hDens hGood

/-! ## Section 5: The Ubiquitous Sharp Mesoscopic Flat Strip & Master Zero-Axiom Conditional `c_odd < 1/2` -/

/-- `π` has a single-residue mod-`m` bias of at least `pm/qm` at residue `r0 < m`. -/
def HasSingleModBias (m r0 pm qm n : Nat) (π : Nat → Nat) : Prop :=
  (pm : Int) * ((n + 1 : Nat) : Int) ≤
    (qm : Int) * ((m : Int) * resCount n (oddPrefix π) m r0 - ((n + 1 : Nat) : Int)) ∨
  (pm : Int) * ((n + 1 : Nat) : Int) ≤
    -((qm : Int) * ((m : Int) * resCount n (oddPrefix π) m r0 - ((n + 1 : Nat) : Int)))

/-- `π` contains a contiguous sub-interval `[a0, a0 + L]` of length `M * L ≥ n` whose detrended
    drift around SOME arbitrary integer slope `c ∈ ℤ` has diameter `≤ (2 - r/s) L`. -/
def HasCompressedDetrendedBlock (M r s n : Nat) (π : Nat → Nat) : Prop :=
  ∃ a0 L : Nat, a0 + L ≤ n ∧ n ≤ M * L ∧
    ∃ c z0 : Int, ∃ H : Nat, s * H ≤ (2 * s - r) * L ∧
      ∀ k, k ≤ L → z0 ≤ detrend2 π a0 c k ∧ detrend2 π a0 c k ≤ z0 + (H : Int)

/-- `π` has a (not necessarily contiguous) subset of `M` sliding windows of length `n / K_T`
    with density `v * M ≥ u * n` and local drift height `≤ (2 - r/s) M`. -/
def HasDenseCompressedWindows (K_T r s u v n : Nat) (π : Nat → Nat) : Prop :=
  ∃ good : Nat → Bool, ∃ lo : Nat → Int, ∃ H : Nat,
    u * n ≤ v * countGood (n + 1 - n / K_T) good ∧
    s * H ≤ (2 * s - r) * countGood (n + 1 - n / K_T) good ∧
    ∀ a, a < n + 1 - n / K_T → good a = true → ∀ t, t < n / K_T →
      lo a ≤ permDrift2 n π (a + t) ∧ permDrift2 n π (a + t) ≤ lo a + (H : Int)

/-- **The Ubiquitous Sharp Mesoscopic Flat Strip (`InUbiquitousFlatStrip`):**
    Simultaneously traps `π ∈ S_n` inside ALL FOUR proved obstructions:
    1. Macroscopically flat (`max |permDrift2| < (p/q)(n² + 2n)`),
    2. Modularly unbiased at `(m, r0)` (`|m A_{r0} - (n+1)| < (pm/qm)(n+1)`),
    3. NO contiguous block of length `≥ n/M` is detrended-compressed (`≤ (2-r/s) L`) around ANY slope `c ∈ ℤ`,
    4. NO non-contiguous `(u/v) n` subset of `(n/K_T)`-windows has local drift `≤ (2-r/s) M`. -/
def InUbiquitousFlatStrip (p q m r0 pm qm M K_T r s u v n : Nat) (π : Nat → Nat) : Prop :=
  IsMacroFlatOdd p q n π ∧
  ¬ HasSingleModBias m r0 pm qm n π ∧
  ¬ HasCompressedDetrendedBlock M r s n π ∧
  ¬ HasDenseCompressedWindows K_T r s u v n π

/-- **Theorem 15 (`odd_ubiquitous_mesoscopic_trap`, Unified 4-Mechanism Trap Across ALL `n : Nat`):**
    Combines `OddFlatShapeReduction`, `OddLiftAndModObstruction`, `SlidingBlockFejer`, and
    `LocalSlidingFejer`: every `IsPerm n π` either breaks `1/2` via one of the 4 explicit
    unconditional mechanisms, or lies inside `InUbiquitousFlatStrip`. -/
theorem odd_ubiquitous_mesoscopic_trap (n p q m r0 pm qm M K_T r s u v : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q)
    (hm : 2 ≤ m) (hr0 : r0 < m) (hpm : 1 ≤ pm) (hqm : 1 ≤ qm)
    (hM : 1 ≤ M) (hKT : 2 ≤ K_T) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u) (huv : u ≤ v)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    -- Branch 1: Macro-nonflat (OddFlatShapeReduction)
    (10 * q ^ 4 * affineDistinctCount 2 1 n π ≤
      (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) ∨
    -- Branch 2: Single-residue mod-m bias (OddLiftAndModObstruction)
    (let a := pm * pm
     let b := (m - 1) * (qm * qm)
     let C := 4 * b * m * (2 * b + a)
     let δ2 := min (a * a) (C / 2)
     2 * C * affineDistinctCount 2 1 n π ≤
       (C - 2 * δ2) * (n * n) + (2 * C) * n + (4 * a * b + C)) ∨
    -- Branch 3: Arbitrary-slope detrended sub-interval compression (LocalSlidingFejer)
    (1000 * M * M * s ^ 3 * affineDistinctCount 2 1 n π ≤
      (500 * M * M * s ^ 3 - 2 * r ^ 3) * (n * n) +
      1700 * M * M * s ^ 3 * n + 1200 * M * M * s ^ 3) ∨
    -- Branch 4: Non-contiguous dense local-window compression (LocalSlidingFejer)
    (256 * K_T * s ^ 2 * v * affineDistinctCount 2 1 n π ≤
      (128 * K_T * s ^ 2 * v - 2 * r ^ 2 * u) * (n * n) + 256 * K_T * s ^ 2 * v * n) ∨
    -- Branch 5: Trapped inside InUbiquitousFlatStrip
    InUbiquitousFlatStrip p q m r0 pm qm M K_T r s u v n π := by
  by_cases hflat : IsMacroFlatOdd p q n π
  · by_cases hmod : HasSingleModBias m r0 pm qm n π
    · refine Or.inr (Or.inl ?_)
      have hraw := odd_perm_single_res_bias_ceiling n m r0 pm qm hm hr0 hpm hqm π hperm hmod
      dsimp only at hraw ⊢
      let a := pm * pm
      let b := (m - 1) * (qm * qm)
      let C := 4 * b * m * (2 * b + a)
      let δ2 := min (a * a) (C / 2)
      have hC_even : 2 * (C / 2) = C :=
        Nat.mul_div_cancel' ⟨2 * b * m * (2 * b + a), by dsimp [C]; grind⟩
      have hLead : ((C : Int) - 2 * (a : Int) ^ 2) * (n : Int) ^ 2 ≤
          (((C - 2 * δ2) * (n * n) : Nat) : Int) := by
        have hsq : (n : Int) ^ 2 = ((n * n : Nat) : Int) := by push_cast; grind
        have ha2 : (a : Int) ^ 2 = ((a * a : Nat) : Int) := by push_cast; grind
        rw [hsq, ha2]
        have hcoeff : (C : Int) - 2 * ((a * a : Nat) : Int) ≤ ((C - 2 * δ2 : Nat) : Int) := by
          dsimp [δ2]
          by_cases hle : a * a ≤ C / 2
          · have : min (a * a) (C / 2) = a * a := Nat.min_eq_left hle
            rw [this]; omega
          · have : min (a * a) (C / 2) = C / 2 := Nat.min_eq_right (by omega)
            rw [this]; omega
        have hmul := Int.mul_le_mul_of_nonneg_right hcoeff (by omega : (0 : Int) ≤ ((n * n : Nat) : Int))
        push_cast; exact hmul
      have hLin : ((C : Int) + 4 * (b : Int) * (m : Int) * (2 * (b : Int) + (a : Int)) -
          4 * (a : Int) ^ 2) * (n : Int) ≤ (((2 * C) * n : Nat) : Int) := by
        have hCI : (C : Int) = 4 * (b : Int) * (m : Int) * (2 * (b : Int) + (a : Int)) := by dsimp [C]
        have ha_nn : (0 : Int) ≤ 4 * (a : Int) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg _)
        have hc : (C : Int) + 4 * (b : Int) * (m : Int) * (2 * (b : Int) + (a : Int)) - 4 * (a : Int) ^ 2 ≤
            2 * (C : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hc (by omega : (0 : Int) ≤ (n : Int))
        push_cast; grind
      have hConst : 4 * (a : Int) * (b : Int) + 4 * (b : Int) * (m : Int) * (2 * (b : Int) + (a : Int)) =
          ((4 * a * b + C : Nat) : Int) := by dsimp [C]
      have hInt : ((2 * C * affineDistinctCount 2 1 n π : Nat) : Int) ≤
          (((C - 2 * δ2) * (n * n) + (2 * C) * n + (4 * a * b + C) : Nat) : Int) := by
        push_cast at hLead hLin hConst ⊢
        dsimp [a, b, C] at hraw hLead hLin hConst ⊢
        omega
      exact Int.ofNat_le.mp hInt
    · by_cases hblk : HasCompressedDetrendedBlock M r s n π
      · obtain ⟨a0, L, hle, hML, c, z0, H, hH, hbd⟩ := hblk
        have ⟨hA1, hA2⟩ := detrended_subinterval_all_affine_ceiling n a0 L r s H 2 1 c z0
          hle hr hrs hH (by omega) π hbd
        have hS : 1000 * s ^ 3 * affineDistinctCount 2 1 n π + 2 * r ^ 3 * (L * L) ≤
            500 * s ^ 3 * (n * n + n) + 1200 * s ^ 3 * (L + 1) := by omega
        have hM2 := Nat.mul_le_mul_left (M * M) hS
        have hML2 : n * n ≤ M * M * (L * L) := by
          have := Nat.mul_le_mul hML hML; grind
        have hL_le : L ≤ n := by omega
        have h2r3_le : 2 * r ^ 3 ≤ 500 * M * M * s ^ 3 := by
          have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
            have hsq : r * r ≤ 4 * (s * s) := by have := Nat.mul_le_mul hrs hrs; grind
            have hcb : r * r * r ≤ 8 * (s * s * s) := by have := Nat.mul_le_mul hsq hrs; grind
            have e1 : r ^ 3 = r * r * r := by grind
            have e2 : s ^ 3 = s * s * s := by grind
            omega
          have hMM : 1 ≤ M * M := Nat.mul_pos hM hM
          have h16 : 16 * s ^ 3 ≤ 500 * M * M * s ^ 3 := by
            have := Nat.mul_le_mul_right (s ^ 3) (by omega : 16 ≤ 500 * (M * M))
            grind
          omega
        have hsub : (500 * M * M * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
            500 * M * M * s ^ 3 * (n * n) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h2r3_le]
        have hstepL : 2 * r ^ 3 * (n * n) ≤ M * M * (2 * r ^ 3 * (L * L)) := by
          have := Nat.mul_le_mul_left (2 * r ^ 3) hML2; grind
        have hstepR : M * M * (1200 * s ^ 3 * (L + 1)) ≤
            1200 * M * M * s ^ 3 * n + 1200 * M * M * s ^ 3 := by
          have := Nat.mul_le_mul_left (1200 * M * M * s ^ 3) (by omega : L + 1 ≤ n + 1)
          grind
        refine Or.inr (Or.inr (Or.inl ?_))
        have hEq1 : M * M * (1000 * s ^ 3 * affineDistinctCount 2 1 n π + 2 * r ^ 3 * (L * L)) =
            1000 * M * M * s ^ 3 * affineDistinctCount 2 1 n π + M * M * (2 * r ^ 3 * (L * L)) := by grind
        have hEq2 : M * M * (500 * s ^ 3 * (n * n + n) + 1200 * s ^ 3 * (L + 1)) =
            500 * M * M * s ^ 3 * (n * n) + 500 * M * M * s ^ 3 * n + M * M * (1200 * s ^ 3 * (L + 1)) := by grind
        have hlin : 500 * M * M * s ^ 3 * n + 1200 * M * M * s ^ 3 * n = 1700 * M * M * s ^ 3 * n := by grind
        omega
      · by_cases hwin : HasDenseCompressedWindows K_T r s u v n π
        · obtain ⟨good, lo, H, hDens, hH, hGood⟩ := hwin
          have ⟨h1, h2⟩ := good_windows_linear_scale_all_affine_ceiling n K_T r s u v H 2 1
            hKT hr hrs hu huv (by omega) π good lo hDens hH hGood
          exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.le_trans h1 h2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hflat, hmod, hblk, hwin⟩)))
  · have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
        (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hflat
      intro k hk
      apply Classical.byContradiction
      intro hge
      exact hno ⟨k, hk, by omega⟩
    exact Or.inl (odd_flat_shape_stability n p q hp hpq π hperm hdev)

/-- **The Ubiquitous Flat-Odd Anti-Tiling Bolt (pure `Prop`, ZERO custom axioms):** -/
def UbiquitousFlatOddAntiTiling (p q m r0 pm qm M K_T r s u v c_num c_den : Nat) : Prop :=
  ∃ C : Nat, ∀ n π, IsPerm n π →
    InUbiquitousFlatStrip p q m r0 pm qm M K_T r s u v n π →
    2 * c_den * affineDistinctCount 2 1 n π ≤ (c_den - 2 * c_num) * (n * n) + C * n

/-- Helper for combining two positive-gain `2 D S ≤ (D - 2 δ) n² + B n + K` bounds. -/
private theorem rescale_ceiling (S n D1 δ1 B1 K1 F D δ B K : Nat)
    (h1 : 2 * D1 * S ≤ (D1 - 2 * δ1) * (n * n) + B1 * n + K1)
    (hD : F * D1 = D) (hδ : 2 * δ ≤ F * (2 * δ1)) (_h2δ1 : 2 * δ1 ≤ D1)
    (hB : F * B1 ≤ B) (hK : F * K1 ≤ K) :
    2 * D * S ≤ (D - 2 * δ) * (n * n) + B * n + K := by
  have hmul := Nat.mul_le_mul_left F h1
  have hL : F * (2 * D1 * S) = 2 * D * S := by rw [← hD]; grind
  have hsub : F * (D1 - 2 * δ1) = D - F * (2 * δ1) := by
    rw [Nat.mul_sub_left_distrib, hD]
  have hsub_le : D - F * (2 * δ1) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ D
  have hR1 : F * ((D1 - 2 * δ1) * (n * n)) ≤ (D - 2 * δ) * (n * n) := by
    have : F * ((D1 - 2 * δ1) * (n * n)) = (D - F * (2 * δ1)) * (n * n) := by
      rw [← Nat.mul_assoc, hsub]
    rw [this]
    exact Nat.mul_le_mul_right (n * n) hsub_le
  have hR2 : F * (B1 * n) ≤ B * n := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n hB
  grind

/-- **Theorem 16 (`ubiquitous_flat_anti_tiling_implies_below_half`, Zero-Axiom Master Reduction):**
    Assuming `UbiquitousFlatOddAntiTiling` as a pure `Prop` hypothesis (ZERO custom axioms!)
    discharges an explicit uniform ceiling strictly below `1/2` (`BND-13`) across ALL `n : Nat`
    and ALL `IsPerm n π`. -/
theorem ubiquitous_flat_anti_tiling_implies_below_half
    (p q m r0 pm qm M K_T r s u v c_num c_den : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q)
    (hm : 2 ≤ m) (hr0 : r0 < m) (hpm : 1 ≤ pm) (hqm : 1 ≤ qm)
    (hM : 1 ≤ M) (hKT : 2 ≤ K_T) (hr : 0 < r) (hrs : r ≤ 2 * s) (hu : 0 < u) (huv : u ≤ v)
    (hcn : 0 < c_num) (hcd : 2 * c_num < c_den)
    (hBolt : UbiquitousFlatOddAntiTiling p q m r0 pm qm M K_T r s u v c_num c_den) :
    ∃ D δ B K : Nat, 0 < δ ∧ 2 * δ < D ∧
      ∀ n π, IsPerm n π →
        2 * D * affineDistinctCount 2 1 n π ≤ (D - 2 * δ) * (n * n) + B * n + K := by
  obtain ⟨C5, hC5⟩ := hBolt
  -- 5 branch denominators (each scaled so LHS is `2 * D_i * S`):
  let D1 : Nat := 5 * q ^ 4
  let a2 : Nat := pm * pm
  let b2 : Nat := (m - 1) * (qm * qm)
  let D2 : Nat := 4 * b2 * m * (2 * b2 + a2)
  let D3 : Nat := 500 * M * M * s ^ 3
  let D4 : Nat := 128 * K_T * s ^ 2 * v
  let D5 : Nat := c_den
  -- 5 branch half-gains (so coefficient of n^2 is `D_i - 2 * δ_i`):
  let δ1 : Nat := p ^ 4
  let δ2 : Nat := min (a2 * a2) (D2 / 2)
  let δ3 : Nat := r ^ 3
  let δ4 : Nat := r ^ 2 * u
  let δ5 : Nat := c_num
  -- Common product denominator D = D1 * D2 * D3 * D4 * D5
  let F1 : Nat := D2 * D3 * D4 * D5
  let F2 : Nat := D1 * D3 * D4 * D5
  let F3 : Nat := D1 * D2 * D4 * D5
  let F4 : Nat := D1 * D2 * D3 * D5
  let F5 : Nat := D1 * D2 * D3 * D4
  let D : Nat := D1 * D2 * D3 * D4 * D5
  let δ : Nat := min (F1 * δ1) (min (F2 * δ2) (min (F3 * δ3) (min (F4 * δ4) (F5 * δ5))))
  -- Positivity of all denominators and gains
  have hD1p : 0 < D1 := Nat.mul_pos (by omega) (Nat.pow_pos (n := 4) (by omega))
  have ha2p : 0 < a2 := Nat.mul_pos hpm hpm
  have hb2p : 0 < b2 := Nat.mul_pos (by omega) (Nat.mul_pos hqm hqm)
  have hD2p : 0 < D2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb2p) (by omega)) (by omega)
  have hD2_ge2 : 2 ≤ D2 := by
    have : 4 * b2 * m ≥ 8 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb2p) hm; omega
    have h1 : 1 ≤ 2 * b2 + a2 := by omega
    have := Nat.mul_le_mul this h1
    dsimp [D2]; omega
  have hs_pos : 0 < s := by omega
  have hD3p : 0 < D3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM) hM) (Nat.pow_pos (n := 3) hs_pos)
  have hv_pos : 0 < v := by omega
  have hD4p : 0 < D4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (n := 2) hs_pos)) hv_pos
  have hD5p : 0 < D5 := by omega
  have hF1p : 0 < F1 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD2p hD3p) hD4p) hD5p
  have hF2p : 0 < F2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD1p hD3p) hD4p) hD5p
  have hF3p : 0 < F3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD1p hD2p) hD4p) hD5p
  have hF4p : 0 < F4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD1p hD2p) hD3p) hD5p
  have hF5p : 0 < F5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD1p hD2p) hD3p) hD4p
  have hδ1p : 0 < δ1 := Nat.pow_pos (n := 4) hp
  have hδ2p : 0 < δ2 := Nat.lt_min.mpr ⟨Nat.mul_pos ha2p ha2p, by omega⟩
  have hδ3p : 0 < δ3 := Nat.pow_pos (n := 3) hr
  have hδ4p : 0 < δ4 := Nat.mul_pos (Nat.pow_pos (n := 2) hr) hu
  have hδ5p : 0 < δ5 := hcn
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact Nat.lt_min.mpr ⟨Nat.mul_pos hF1p hδ1p,
      Nat.lt_min.mpr ⟨Nat.mul_pos hF2p hδ2p,
        Nat.lt_min.mpr ⟨Nat.mul_pos hF3p hδ3p,
          Nat.lt_min.mpr ⟨Nat.mul_pos hF4p hδ4p, Nat.mul_pos hF5p hδ5p⟩⟩⟩⟩
  have h2δ_lt : 2 * δ < D := by
    have hle : δ ≤ F5 * δ5 := by
      dsimp [δ]
      exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
    have h1 : 2 * δ ≤ F5 * (2 * δ5) := by have := Nat.mul_le_mul_left 2 hle; grind
    have h2 : F5 * (2 * δ5) < F5 * D5 := Nat.mul_lt_mul_of_pos_left hcd hF5p
    have h3 : F5 * D5 = D := by dsimp [F5, D]
    omega
  -- Linear & constant upper envelopes across the 5 branches
  let B1 : Nat := 13 * q ^ 4
  let B2 : Nat := 2 * D2
  let K2 : Nat := 4 * a2 * b2 + D2
  let B3 : Nat := 1700 * M * M * s ^ 3
  let K3 : Nat := 1200 * M * M * s ^ 3
  let B4 : Nat := 256 * K_T * s ^ 2 * v
  let B5 : Nat := C5
  let B : Nat := max (F1 * B1) (max (F2 * B2) (max (F3 * B3) (max (F4 * B4) (F5 * B5))))
  let K : Nat := max (F2 * K2) (F3 * K3)
  refine ⟨D, δ, B, K, hδ_pos, h2δ_lt, fun n π hperm => ?_⟩
  rcases odd_ubiquitous_mesoscopic_trap n p q m r0 pm qm M K_T r s u v
      hp hpq hm hr0 hpm hqm hM hKT hr hrs hu huv π hperm with h1 | h2 | h3 | h4 | h5
  · -- Branch 1: Macro-nonflat
    have h2δ1 : 2 * δ1 ≤ D1 := by
      have hle : p ≤ q := by omega
      have hsq : p * p ≤ q * q := Nat.mul_le_mul hle hle
      have h4 : p * p * (p * p) ≤ q * q * (q * q) := Nat.mul_le_mul hsq hsq
      have e1 : p ^ 4 = p * p * (p * p) := by grind
      have e2 : q ^ 4 = q * q * (q * q) := by grind
      dsimp [δ1, D1]; omega
    have hδ_le : 2 * δ ≤ F1 * (2 * δ1) := by
      have : δ ≤ F1 * δ1 := Nat.min_le_left _ _
      grind
    have h1' : 2 * D1 * affineDistinctCount 2 1 n π ≤ (D1 - 2 * δ1) * (n * n) + B1 * n + 0 := by
      dsimp [D1, δ1, B1]; grind
    exact rescale_ceiling _ n D1 δ1 B1 0 F1 D δ B K h1'
      (by dsimp [F1, D]; grind) hδ_le h2δ1 (Nat.le_max_left _ _) (Nat.zero_le _)
  · -- Branch 2: Single-residue mod-m bias
    dsimp only at h2
    have h2δ2 : 2 * δ2 ≤ D2 := by
      have : δ2 ≤ D2 / 2 := Nat.min_le_right _ _
      omega
    have hδ_le : 2 * δ ≤ F2 * (2 * δ2) := by
      have : δ ≤ F2 * δ2 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      grind
    have hB_le : F2 * B2 ≤ B :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    exact rescale_ceiling _ n D2 δ2 B2 K2 F2 D δ B K h2
      (by dsimp [F2, D]; grind) hδ_le h2δ2 hB_le (Nat.le_max_left _ _)
  · -- Branch 3: Arbitrary-slope detrended sub-interval compression
    have h2δ3 : 2 * δ3 ≤ D3 := by
      have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
        have hsq : r * r ≤ 4 * (s * s) := by have := Nat.mul_le_mul hrs hrs; grind
        have hcb : r * r * r ≤ 8 * (s * s * s) := by have := Nat.mul_le_mul hsq hrs; grind
        have e1 : r ^ 3 = r * r * r := by grind
        have e2 : s ^ 3 = s * s * s := by grind
        omega
      have hMM : 1 ≤ M * M := Nat.mul_pos hM hM
      have h16 : 16 * s ^ 3 ≤ 500 * (M * M) * s ^ 3 :=
        Nat.mul_le_mul_right (s ^ 3) (by omega : 16 ≤ 500 * (M * M))
      dsimp [δ3, D3]; grind
    have h3' : 2 * D3 * affineDistinctCount 2 1 n π ≤ (D3 - 2 * δ3) * (n * n) + B3 * n + K3 := by
      dsimp [D3, δ3, B3, K3]; grind
    have hδ_le : 2 * δ ≤ F3 * (2 * δ3) := by
      have : δ ≤ F3 * δ3 :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
      grind
    have hB_le : F3 * B3 ≤ B :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    exact rescale_ceiling _ n D3 δ3 B3 K3 F3 D δ B K h3'
      (by dsimp [F3, D]; grind) hδ_le h2δ3 hB_le (Nat.le_max_right _ _)
  · -- Branch 4: Non-contiguous dense local-window compression
    have h2δ4 : 2 * δ4 ≤ D4 := by
      have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
        have hmul : r * r ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hrs hrs
        have e1 : r ^ 2 = r * r := by grind
        have e2 : (2 * s) * (2 * s) = 4 * s ^ 2 := by grind
        omega
      have h1 : 2 * (r ^ 2 * u) ≤ 8 * s ^ 2 * v := by
        have := Nat.mul_le_mul hr2 huv; grind
      have h2 : 8 * s ^ 2 * v ≤ 128 * K_T * s ^ 2 * v := by
        have := Nat.mul_le_mul_right (s ^ 2 * v) (by omega : 8 ≤ 128 * K_T); grind
      dsimp [δ4, D4]; omega
    have h4' : 2 * D4 * affineDistinctCount 2 1 n π ≤ (D4 - 2 * δ4) * (n * n) + B4 * n + 0 := by
      dsimp [D4, δ4, B4]; grind
    have hδ_le : 2 * δ ≤ F4 * (2 * δ4) := by
      have : δ ≤ F4 * δ4 :=
        Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))
      grind
    have hB_le : F4 * B4 ≤ B :=
      Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    exact rescale_ceiling _ n D4 δ4 B4 0 F4 D δ B K h4'
      (by dsimp [F4, D]; grind) hδ_le h2δ4 hB_le (Nat.zero_le _)
  · -- Branch 5: Ubiquitous flat strip (`hBolt`)
    have hb := hC5 n π hperm h5
    have h5' : 2 * D5 * affineDistinctCount 2 1 n π ≤ (D5 - 2 * δ5) * (n * n) + B5 * n + 0 := by
      dsimp [D5, δ5, B5]; omega
    have hδ_le : 2 * δ ≤ F5 * (2 * δ5) := by
      have : δ ≤ F5 * δ5 :=
        Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
      grind
    have hB_le : F5 * B5 ≤ B :=
      Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    exact rescale_ceiling _ n D5 δ5 B5 0 F5 D δ B K h5'
      (by dsimp [F5, D]) hδ_le (by omega) hB_le (Nat.zero_le _)

/-! ## Axiom Verification -/
#print axioms sameLenCollZ_subinterval_le
#print axioms sameLenCollZ_disjoint_list_le
#print axioms sameLenCountZ_detrend2_eq
#print axioms detrended_subinterval_coll_floor
#print axioms detrended_subinterval_all_affine_ceiling
#print axioms piecewise_compressed_partition_coll_floor
#print axioms piecewise_compressed_partition_all_affine_ceiling
#print axioms good_windows_local_drift_master
#print axioms good_windows_linear_scale_coll_floor
#print axioms good_windows_linear_scale_all_affine_ceiling
#print axioms zero_sameLen_constant_window_drift_floor
#print axioms primeAP_isPerm
#print axioms primeAP_zero_sameLen
#print axioms primeAP_constant_window_drift_floor
#print axioms odd_ubiquitous_mesoscopic_trap
#print axioms ubiquitous_flat_anti_tiling_implies_below_half

end E34LocalFejer

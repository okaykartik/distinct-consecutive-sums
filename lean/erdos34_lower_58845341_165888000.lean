/-
  Formal End-to-End Lean 4 Proof of the Lower Bound on Erdős Problem #34:
      lim inf_{n -> inf} f(n) / n^2 >= 58845341 / 165888000 = 0.3547293414834105...

  Pure Lean 4 (Init only, zero external dependencies, zero `sorry`, zero `native_decide`).

  Construction (`t4_g24`, 2-step 4-track 24-cell (16-segment) design):
    For any n : Nat, let t = if n < 6912 then 0 else 240 * ((n - 6912) / 92160) + 18,
    m = 48 * t (so 8 * m = 384 * t <= n):
    - Block E_lo (length 2m): pairs (4*(m-1-i)+2, 4*i+4), pair sum 4m + 2.
    - Block E_hi (length 2m): pairs (4m + 4*(m-1-i)+2, 4m + 4*i+4), pair sum 12m + 2.
    - Block O    (length 4m): 2m pairs of sum 8m = 384t arranged across TR = 4 tracks
      and G = 24 cells (16 merged affine segments) according to `cellTable` (`cells_t4_g24.txt`).
    - Tail T (length n - 8*m): identity padding (8*m + 1, ..., n).
-/

set_option autoImplicit false

namespace Erdos34LowerT4G24

-- ============================================================================
-- SECTION 1: CORE DEFINITIONS (Standard Erdős #34 Interface)
-- ============================================================================

/-- Sum of `len` consecutive entries of `π` starting at 0-based index `u`. -/
def rangeSum (π : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rangeSum π u k + π (u + k)

/-- Prefix sum `P(k) = π(0) + ... + π(k-1)`. -/
def prefSum (π : Nat → Nat) (k : Nat) : Nat :=
  rangeSum π 0 k

/-- Consecutive sum `∑_{i=u}^{v} π(i)` for 0-based indices `u ≤ v`. -/
def segSum (π : Nat → Nat) (u v : Nat) : Nat :=
  rangeSum π u (v + 1 - u)

/-- `π` restricts to a bijection from `{0, ..., n-1}` onto `{1, ..., n}`. -/
def IsPerm (n : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < n → 1 ≤ π i ∧ π i ≤ n) ∧
  (∀ i j, i < n → j < n → π i = π j → i = j) ∧
  (∀ y, 1 ≤ y → y ≤ n → ∃ i, i < n ∧ π i = y)

/-- All `n(n+1)/2` consecutive sums of `π` on `{0, ..., n-1}`. -/
def allConsecSums (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u =>
    (List.range (n - u)).map fun d => segSum π u (u + d)

/-- `S(π)`: exact number of distinct consecutive sums of `π`. -/
def distinctSumCount (n : Nat) (π : Nat → Nat) : Nat :=
  (allConsecSums n π).eraseDups.length

/-- `s` is a consecutive sum of `π` on `{0, ..., n-1}`. -/
def IsConsecSum (n : Nat) (π : Nat → Nat) (s : Nat) : Prop :=
  ∃ u v, u ≤ v ∧ v < n ∧ segSum π u v = s

theorem rangeSum_add (π : Nat → Nat) (u a b : Nat) :
    rangeSum π u (a + b) = rangeSum π u a + rangeSum π (u + a) b := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
    rw [← Nat.add_assoc, rangeSum, rangeSum, ih]
    have h : u + (a + b) = u + a + b := by omega
    rw [h]; omega

theorem prefSum_sub_eq_segSum (π : Nat → Nat) (u v : Nat) (huv : u < v) :
    prefSum π v - prefSum π u = segSum π u (v - 1) := by
  unfold prefSum segSum
  have hv : v = u + (v - u) := by omega
  have hv1 : v - 1 + 1 - u = v - u := by omega
  rw [hv1]
  conv => lhs; arg 1; rw [hv]
  rw [rangeSum_add]
  have h0 : 0 + u = u := Nat.zero_add u
  rw [h0]; omega

theorem isConsecSum_of_prefDiff {n : Nat} {π : Nat → Nat} {u v s : Nat}
    (huv : u < v) (hvn : v ≤ n) (heq : prefSum π v - prefSum π u = s) :
    IsConsecSum n π s := by
  refine ⟨u, v - 1, by omega, by omega, ?_⟩
  rw [← prefSum_sub_eq_segSum π u v huv, heq]

theorem isConsecSum_mem_allConsecSums {n : Nat} {π : Nat → Nat} {s : Nat}
    (h : IsConsecSum n π s) : s ∈ allConsecSums n π := by
  rcases h with ⟨u, v, huv, hvn, rfl⟩
  unfold allConsecSums
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨u, by omega, v - u, by omega, by congr 1; omega⟩

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hnd' : x ∉ xs ∧ xs.Nodup := by
      simpa [List.nodup_cons] using hnd
    have hx : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz => by
      have hne : z ≠ x := fun h => hnd'.1 (h ▸ hz)
      exact List.mem_erase_of_ne hne |>.mpr (hsub z (by simp [hz]))
    have ih := length_le_of_nodup_subset hnd'.2 hsub'
    have her : (ys.erase x).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem hx
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem length_le_distinctSumCount {n : Nat} {π : Nat → Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hmem : ∀ s ∈ xs, IsConsecSum n π s) :
    xs.length ≤ distinctSumCount n π := by
  have hsub : ∀ s ∈ xs, s ∈ (allConsecSums n π).eraseDups :=
    fun s hs => List.mem_eraseDups.mpr (isConsecSum_mem_allConsecSums (hmem s hs))
  exact length_le_of_nodup_subset hnd hsub

-- ============================================================================
-- SECTION 2: T4_G24 PERMUTATION & BIJECTION PROOF
-- ============================================================================

structure CellSpec where
  fam : Nat
  h   : Nat
  dir : Nat
  ori : Nat
  deriving Repr, DecidableEq

structure InvCellSpec where
  tr  : Nat
  g   : Nat
  dir : Nat
  ori : Nat
  deriving Repr, DecidableEq

def cellTable : List CellSpec := [
  ⟨3, 18, 0, 0⟩,
  ⟨3, 19, 0, 0⟩,
  ⟨3, 20, 0, 0⟩,
  ⟨3, 21, 0, 0⟩,
  ⟨3, 22, 0, 0⟩,
  ⟨3, 23, 0, 0⟩,
  ⟨2, 18, 0, 0⟩,
  ⟨2, 19, 0, 0⟩,
  ⟨2, 20, 0, 0⟩,
  ⟨2, 21, 0, 0⟩,
  ⟨2, 22, 0, 0⟩,
  ⟨2, 23, 0, 0⟩,
  ⟨3, 5, 1, 1⟩,
  ⟨3, 4, 1, 1⟩,
  ⟨3, 3, 1, 1⟩,
  ⟨3, 2, 1, 1⟩,
  ⟨3, 1, 1, 1⟩,
  ⟨3, 0, 1, 1⟩,
  ⟨0, 12, 0, 1⟩,
  ⟨2, 13, 0, 0⟩,
  ⟨2, 14, 0, 0⟩,
  ⟨2, 15, 0, 0⟩,
  ⟨2, 16, 0, 0⟩,
  ⟨2, 17, 0, 0⟩,
  ⟨3, 11, 1, 1⟩,
  ⟨3, 10, 1, 1⟩,
  ⟨3, 9, 1, 1⟩,
  ⟨3, 8, 1, 1⟩,
  ⟨3, 7, 1, 1⟩,
  ⟨3, 6, 1, 1⟩,
  ⟨1, 23, 1, 0⟩,
  ⟨1, 22, 1, 0⟩,
  ⟨1, 21, 1, 0⟩,
  ⟨1, 20, 1, 0⟩,
  ⟨1, 19, 1, 0⟩,
  ⟨1, 18, 1, 0⟩,
  ⟨1, 17, 1, 0⟩,
  ⟨1, 16, 1, 0⟩,
  ⟨1, 15, 1, 0⟩,
  ⟨1, 14, 1, 0⟩,
  ⟨1, 13, 1, 0⟩,
  ⟨1, 12, 1, 0⟩,
  ⟨0, 0, 0, 0⟩,
  ⟨0, 1, 0, 0⟩,
  ⟨0, 2, 0, 0⟩,
  ⟨2, 2, 1, 1⟩,
  ⟨2, 1, 1, 1⟩,
  ⟨2, 0, 1, 1⟩,
  ⟨0, 6, 0, 1⟩,
  ⟨0, 7, 0, 1⟩,
  ⟨0, 8, 0, 1⟩,
  ⟨0, 9, 0, 1⟩,
  ⟨0, 10, 0, 1⟩,
  ⟨0, 11, 0, 1⟩,
  ⟨3, 12, 0, 0⟩,
  ⟨3, 13, 0, 0⟩,
  ⟨3, 14, 0, 0⟩,
  ⟨3, 15, 0, 0⟩,
  ⟨3, 16, 0, 0⟩,
  ⟨3, 17, 0, 0⟩,
  ⟨0, 23, 1, 0⟩,
  ⟨0, 22, 1, 0⟩,
  ⟨0, 21, 1, 0⟩,
  ⟨0, 20, 1, 0⟩,
  ⟨0, 19, 1, 0⟩,
  ⟨0, 18, 1, 0⟩,
  ⟨0, 17, 1, 0⟩,
  ⟨0, 16, 1, 0⟩,
  ⟨0, 15, 1, 0⟩,
  ⟨0, 14, 1, 0⟩,
  ⟨0, 13, 1, 0⟩,
  ⟨2, 12, 0, 0⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨1, 1, 0, 1⟩,
  ⟨1, 2, 0, 1⟩,
  ⟨1, 3, 0, 1⟩,
  ⟨1, 4, 0, 1⟩,
  ⟨1, 5, 0, 1⟩,
  ⟨1, 6, 0, 1⟩,
  ⟨1, 7, 0, 1⟩,
  ⟨1, 8, 0, 1⟩,
  ⟨1, 9, 0, 1⟩,
  ⟨1, 10, 0, 1⟩,
  ⟨1, 11, 0, 1⟩,
  ⟨2, 11, 1, 1⟩,
  ⟨2, 10, 1, 1⟩,
  ⟨2, 9, 1, 1⟩,
  ⟨2, 8, 1, 1⟩,
  ⟨2, 7, 1, 1⟩,
  ⟨2, 6, 1, 1⟩,
  ⟨2, 5, 1, 1⟩,
  ⟨2, 4, 1, 1⟩,
  ⟨2, 3, 1, 1⟩,
  ⟨0, 3, 0, 1⟩,
  ⟨0, 4, 0, 1⟩,
  ⟨0, 5, 0, 1⟩
]

def invCellTable : List InvCellSpec := [
  ⟨1, 18, 0, 0⟩,
  ⟨1, 19, 0, 0⟩,
  ⟨1, 20, 0, 0⟩,
  ⟨3, 21, 0, 1⟩,
  ⟨3, 22, 0, 1⟩,
  ⟨3, 23, 0, 1⟩,
  ⟨2, 0, 0, 1⟩,
  ⟨2, 1, 0, 1⟩,
  ⟨2, 2, 0, 1⟩,
  ⟨2, 3, 0, 1⟩,
  ⟨2, 4, 0, 1⟩,
  ⟨2, 5, 0, 1⟩,
  ⟨0, 18, 0, 1⟩,
  ⟨2, 22, 1, 0⟩,
  ⟨2, 21, 1, 0⟩,
  ⟨2, 20, 1, 0⟩,
  ⟨2, 19, 1, 0⟩,
  ⟨2, 18, 1, 0⟩,
  ⟨2, 17, 1, 0⟩,
  ⟨2, 16, 1, 0⟩,
  ⟨2, 15, 1, 0⟩,
  ⟨2, 14, 1, 0⟩,
  ⟨2, 13, 1, 0⟩,
  ⟨2, 12, 1, 0⟩,
  ⟨3, 0, 0, 1⟩,
  ⟨3, 1, 0, 1⟩,
  ⟨3, 2, 0, 1⟩,
  ⟨3, 3, 0, 1⟩,
  ⟨3, 4, 0, 1⟩,
  ⟨3, 5, 0, 1⟩,
  ⟨3, 6, 0, 1⟩,
  ⟨3, 7, 0, 1⟩,
  ⟨3, 8, 0, 1⟩,
  ⟨3, 9, 0, 1⟩,
  ⟨3, 10, 0, 1⟩,
  ⟨3, 11, 0, 1⟩,
  ⟨1, 17, 1, 0⟩,
  ⟨1, 16, 1, 0⟩,
  ⟨1, 15, 1, 0⟩,
  ⟨1, 14, 1, 0⟩,
  ⟨1, 13, 1, 0⟩,
  ⟨1, 12, 1, 0⟩,
  ⟨1, 11, 1, 0⟩,
  ⟨1, 10, 1, 0⟩,
  ⟨1, 9, 1, 0⟩,
  ⟨1, 8, 1, 0⟩,
  ⟨1, 7, 1, 0⟩,
  ⟨1, 6, 1, 0⟩,
  ⟨1, 23, 1, 1⟩,
  ⟨1, 22, 1, 1⟩,
  ⟨1, 21, 1, 1⟩,
  ⟨3, 20, 1, 1⟩,
  ⟨3, 19, 1, 1⟩,
  ⟨3, 18, 1, 1⟩,
  ⟨3, 17, 1, 1⟩,
  ⟨3, 16, 1, 1⟩,
  ⟨3, 15, 1, 1⟩,
  ⟨3, 14, 1, 1⟩,
  ⟨3, 13, 1, 1⟩,
  ⟨3, 12, 1, 1⟩,
  ⟨2, 23, 0, 0⟩,
  ⟨0, 19, 0, 0⟩,
  ⟨0, 20, 0, 0⟩,
  ⟨0, 21, 0, 0⟩,
  ⟨0, 22, 0, 0⟩,
  ⟨0, 23, 0, 0⟩,
  ⟨0, 6, 0, 0⟩,
  ⟨0, 7, 0, 0⟩,
  ⟨0, 8, 0, 0⟩,
  ⟨0, 9, 0, 0⟩,
  ⟨0, 10, 0, 0⟩,
  ⟨0, 11, 0, 0⟩,
  ⟨0, 17, 1, 1⟩,
  ⟨0, 16, 1, 1⟩,
  ⟨0, 15, 1, 1⟩,
  ⟨0, 14, 1, 1⟩,
  ⟨0, 13, 1, 1⟩,
  ⟨0, 12, 1, 1⟩,
  ⟨1, 5, 1, 1⟩,
  ⟨1, 4, 1, 1⟩,
  ⟨1, 3, 1, 1⟩,
  ⟨1, 2, 1, 1⟩,
  ⟨1, 1, 1, 1⟩,
  ⟨1, 0, 1, 1⟩,
  ⟨2, 6, 0, 0⟩,
  ⟨2, 7, 0, 0⟩,
  ⟨2, 8, 0, 0⟩,
  ⟨2, 9, 0, 0⟩,
  ⟨2, 10, 0, 0⟩,
  ⟨2, 11, 0, 0⟩,
  ⟨0, 0, 0, 0⟩,
  ⟨0, 1, 0, 0⟩,
  ⟨0, 2, 0, 0⟩,
  ⟨0, 3, 0, 0⟩,
  ⟨0, 4, 0, 0⟩,
  ⟨0, 5, 0, 0⟩
]

def cellTableBijective : Bool :=
  (cellTable.length == 96) &&
  (invCellTable.length == 96) &&
  ((List.range 96).all fun cid =>
    let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
    let tr := cid / 24
    let g := cid % 24
    (c.fam < 4) && (c.h < 24) && (c.dir < 2) && (c.ori < 2) &&
    (invCellTable.getD (c.fam * 24 + c.h) ⟨0, 0, 0, 0⟩ == ⟨tr, g, c.dir, c.ori⟩)) &&
  ((List.range 96).all fun fid =>
    let ic := invCellTable.getD fid ⟨0, 0, 0, 0⟩
    let fam := fid / 24
    let h := fid % 24
    (ic.tr < 4) && (ic.g < 24) && (ic.dir < 2) && (ic.ori < 2) &&
    (cellTable.getD (ic.tr * 24 + ic.g) ⟨0, 0, 0, 0⟩ == ⟨fam, h, ic.dir, ic.ori⟩))

theorem cert_cellTable_bij : cellTableBijective = true := by decide

def tParam (n : Nat) : Nat :=
  if n < 6912 then 0 else 240 * ((n - 6912) / 92160) + 18

theorem tParam_le (n : Nat) : 384 * tParam n ≤ n := by
  unfold tParam; split <;> omega

theorem tParam_ge_of_ge (n : Nat) (hn : 6912 ≤ n) : 18 ≤ tParam n := by
  unfold tParam
  have h1 : ¬ n < 6912 := by omega
  simp only [h1, ↓reduceIte]; omega

theorem tParam_mod240 (n : Nat) (hn : 6912 ≤ n) : tParam n % 240 = 18 := by
  unfold tParam
  have h1 : ¬ n < 6912 := by omega
  simp only [h1, ↓reduceIte]; omega

theorem n_lt_384t_plus (n : Nat) (hn : 6912 ≤ n) : n < 384 * tParam n + 92160 := by
  unfold tParam
  have h1 : ¬ n < 6912 := by omega
  simp only [h1, ↓reduceIte]; omega

def piT4G24 (n p : Nat) : Nat :=
  let t := tParam n
  let m := 48 * t
  if p < 2 * m then
    let i := p / 2
    if p % 2 = 0 then 4 * (m - 1 - i) + 2 else 4 * i + 4
  else if p < 4 * m then
    let q := p - 2 * m
    let i := q / 2
    if q % 2 = 0 then 4 * m + 4 * (m - 1 - i) + 2 else 4 * m + 4 * i + 4
  else if p < 8 * m then
    let q := p - 4 * m
    let pairIdx := q / 2
    let oriBit := q % 2
    let g := pairIdx / (4 * t)
    let rem := pairIdx % (4 * t)
    let u := rem / 4
    let tr := rem % 4
    let c := cellTable.getD (tr * 24 + g) ⟨0, 0, 0, 0⟩
    let ab := c.fam / 2
    let rho := c.fam % 2
    let u' := if c.dir = 1 then t - 1 - u else u
    let idx := 2 * (c.h * t + u') + rho
    let lo := 4 * idx + (if ab = 1 then 1 else 3)
    if oriBit == c.ori then lo else 8 * m - lo
  else
    p + 1

def invPiT4G24 (n y : Nat) : Nat :=
  let t := tParam n
  let m := 48 * t
  if 8 * m < y then
    y - 1
  else if y % 2 = 0 then
    if y ≤ 4 * m then
      if y % 4 = 2 then
        let i := m - 1 - (y - 2) / 4
        2 * i
      else
        let i := (y - 4) / 4
        2 * i + 1
    else
      let y' := y - 4 * m
      if y' % 4 = 2 then
        let i := m - 1 - (y' - 2) / 4
        2 * m + 2 * i
      else
        let i := (y' - 4) / 4
        2 * m + 2 * i + 1
  else
    let lo := if y < 4 * m then y else 8 * m - y
    let ab := if lo % 4 = 1 then 1 else 0
    let idx := lo / 4
    let rho := idx % 2
    let h := (idx / 2) / t
    let u' := (idx / 2) % t
    let fam := 2 * ab + rho
    let ic := invCellTable.getD (fam * 24 + h) ⟨0, 0, 0, 0⟩
    let u := if ic.dir = 1 then t - 1 - u' else u'
    let pairIdx := 4 * (ic.g * t + u) + ic.tr
    let oriBit := if (y < 4 * m) == (ic.ori = 0) then 0 else 1
    4 * m + 2 * pairIdx + oriBit

private theorem cellTable_fwd (cid : Nat) (hcid : cid < 96) :
    let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
    c.fam < 4 ∧ c.h < 24 ∧ c.dir < 2 ∧ c.ori < 2 ∧
    invCellTable.getD (c.fam * 24 + c.h) ⟨0, 0, 0, 0⟩ = ⟨cid / 24, cid % 24, c.dir, c.ori⟩ := by
  have h := cert_cellTable_bij
  unfold cellTableBijective at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.1.2 cid (List.mem_range.mpr hcid)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩

private theorem cellTable_bwd (fid : Nat) (hfid : fid < 96) :
    let ic := invCellTable.getD fid ⟨0, 0, 0, 0⟩
    ic.tr < 4 ∧ ic.g < 24 ∧ ic.dir < 2 ∧ ic.ori < 2 ∧
    cellTable.getD (ic.tr * 24 + ic.g) ⟨0, 0, 0, 0⟩ = ⟨fid / 24, fid % 24, ic.dir, ic.ori⟩ := by
  have h := cert_cellTable_bij
  unfold cellTableBijective at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.2 fid (List.mem_range.mpr hfid)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩

theorem piT4G24_bounds (n p : Nat) (hp : p < n) : 1 ≤ piT4G24 n p ∧ piT4G24 n p ≤ n := by
  have h8m : 8 * (48 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold piT4G24; dsimp only
  split
  · split <;> omega
  · split
    · split <;> omega
    · split
      · rename_i h1 h2 h3
        have htpos : 0 < tParam n := by omega
        let cid := ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) % 4 * 24 +
            (p - 4 * (48 * tParam n)) / 2 / (4 * tParam n)
        have hcid : cid < 96 := by
          dsimp only [cid]
          have : (p - 4 * (48 * tParam n)) / 2 < 2 * (48 * tParam n) := by omega
          have : (p - 4 * (48 * tParam n)) / 2 / (4 * tParam n) < 24 := by
            exact Nat.div_lt_of_lt_mul (by omega)
          omega
        have hc := cellTable_fwd cid hcid
        dsimp only at hc
        let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
        have hu : ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) / 4 < tParam n := by
          exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
        let idx := 2 * (c.h * tParam n +
            if c.dir = 1 then tParam n - 1 - ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) / 4
            else ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) / 4) +
            c.fam % 2
        have hidx : idx < 48 * tParam n := by
          dsimp only [idx]
          have := hc.1; have := hc.2.1
          have hch : c.h * tParam n ≤ 23 * tParam n := by
            have hh : c.h ≤ 23 := by dsimp only [c]; omega
            exact Nat.mul_le_mul_right _ hh
          have : (if c.dir = 1 then tParam n - 1 - ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) / 4
            else ((p - 4 * (48 * tParam n)) / 2 % (4 * tParam n)) / 4) < tParam n := by split <;> omega
          omega
        let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
        have hlo : 1 ≤ lo ∧ lo < 4 * (48 * tParam n) := by dsimp only [lo]; split <;> omega
        dsimp only [lo, idx, c, cid] at hlo
        split <;> omega
      · omega

theorem invPiT4G24_bounds (n y : Nat) (hy1 : 1 ≤ y) (hyn : y ≤ n) : invPiT4G24 n y < n := by
  have h8m : 8 * (48 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold invPiT4G24; dsimp only
  split
  · omega
  · split
    · split
      · split <;> omega
      · split <;> omega
    · rename_i hle hodd
      have htpos : 0 < tParam n :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0] at hle; omega
      let lo := if y < 4 * (48 * tParam n) then y else 8 * (48 * tParam n) - y
      have hlo : 1 ≤ lo ∧ lo < 4 * (48 * tParam n) := by
        dsimp only [lo]; split <;> omega
      have hidx : lo / 4 < 48 * tParam n := by omega
      have hh : (lo / 4 / 2) / tParam n < 24 := by
        exact Nat.div_lt_of_lt_mul (by omega)
      have hbit : (if lo % 4 = 1 then 1 else 0) ≤ 1 := by
        split <;> omega
      have hfid' : (2 * (if lo % 4 = 1 then 1 else 0) + (lo / 4) % 2) * 24 +
          (lo / 4 / 2) / tParam n < 96 := by
        omega
      let fid := (2 * (if lo % 4 = 1 then 1 else 0) + (lo / 4) % 2) * 24 + (lo / 4 / 2) / tParam n
      have hic := cellTable_bwd fid hfid'
      dsimp only at hic
      let ic := invCellTable.getD fid ⟨0, 0, 0, 0⟩
      have hu' : (lo / 4 / 2) % tParam n < tParam n :=
        Nat.mod_lt _ htpos
      have hu : (if ic.dir = 1 then tParam n - 1 - (lo / 4 / 2) % tParam n
          else (lo / 4 / 2) % tParam n) < tParam n := by
        split <;> omega
      have hpidx : 4 * (ic.g * tParam n +
          if ic.dir = 1 then tParam n - 1 - (lo / 4 / 2) % tParam n
          else (lo / 4 / 2) % tParam n) +
          ic.tr < 96 * tParam n := by
        have := hic.1; have := hic.2.1
        have hcg : ic.g * tParam n ≤ 23 * tParam n := by
          have hg23 : ic.g ≤ 23 := by dsimp only [ic]; omega
          exact Nat.mul_le_mul_right _ hg23
        dsimp only [ic] at *; omega
      have hob : (if (decide (y < 4 * (48 * tParam n)) == decide (ic.ori = 0)) then 0 else 1) < 2 := by
        split <;> omega
      dsimp only [ic, fid, lo] at hpidx hob
      omega

theorem piT4G24_left_inv (n p : Nat) (hp : p < n) : invPiT4G24 n (piT4G24 n p) = p := by
  have h8m : 8 * (48 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold piT4G24; dsimp only
  by_cases h1 : p < 2 * (48 * tParam n)
  · simp only [h1, ↓reduceIte]
    unfold invPiT4G24; dsimp only
    by_cases hp0 : p % 2 = 0
    · have hge1 : ¬ 8 * (48 * tParam n) < 4 * (48 * tParam n - 1 - p / 2) + 2 := by omega
      have hev : (4 * (48 * tParam n - 1 - p / 2) + 2) % 2 = 0 := by omega
      have hle4 : 4 * (48 * tParam n - 1 - p / 2) + 2 ≤ 4 * (48 * tParam n) := by omega
      have hmod2 : (4 * (48 * tParam n - 1 - p / 2) + 2) % 4 = 2 := by omega
      simp only [hp0, hge1, hev, hle4, hmod2, ↓reduceIte]; omega
    · have hge1 : ¬ 8 * (48 * tParam n) < 4 * (p / 2) + 4 := by omega
      have hev : (4 * (p / 2) + 4) % 2 = 0 := by omega
      have hle4 : 4 * (p / 2) + 4 ≤ 4 * (48 * tParam n) := by omega
      have hmod0 : ¬ (4 * (p / 2) + 4) % 4 = 2 := by omega
      simp only [hp0, hge1, hev, hle4, hmod0, ↓reduceIte]; omega
  · by_cases h2 : p < 4 * (48 * tParam n)
    · simp only [h1, h2, ↓reduceIte]
      unfold invPiT4G24; dsimp only
      by_cases hp0 : (p - 2 * (48 * tParam n)) % 2 = 0
      · have hge1 : ¬ 8 * (48 * tParam n) < 4 * (48 * tParam n) + 4 * (48 * tParam n - 1 - (p - 2 * (48 * tParam n)) / 2) + 2 := by omega
        have hev : (4 * (48 * tParam n) + 4 * (48 * tParam n - 1 - (p - 2 * (48 * tParam n)) / 2) + 2) % 2 = 0 := by omega
        have hgt4 : ¬ 4 * (48 * tParam n) + 4 * (48 * tParam n - 1 - (p - 2 * (48 * tParam n)) / 2) + 2 ≤ 4 * (48 * tParam n) := by omega
        have hmod2 : (4 * (48 * tParam n) + 4 * (48 * tParam n - 1 - (p - 2 * (48 * tParam n)) / 2) + 2 - 4 * (48 * tParam n)) % 4 = 2 := by omega
        simp only [hp0, hge1, hev, hgt4, hmod2, ↓reduceIte]; omega
      · have hge1 : ¬ 8 * (48 * tParam n) < 4 * (48 * tParam n) + 4 * ((p - 2 * (48 * tParam n)) / 2) + 4 := by omega
        have hev : (4 * (48 * tParam n) + 4 * ((p - 2 * (48 * tParam n)) / 2) + 4) % 2 = 0 := by omega
        have hgt4 : ¬ 4 * (48 * tParam n) + 4 * ((p - 2 * (48 * tParam n)) / 2) + 4 ≤ 4 * (48 * tParam n) := by omega
        have hmod0 : ¬ (4 * (48 * tParam n) + 4 * ((p - 2 * (48 * tParam n)) / 2) + 4 - 4 * (48 * tParam n)) % 4 = 2 := by omega
        simp only [hp0, hge1, hev, hgt4, hmod0, ↓reduceIte]; omega
    · by_cases h3 : p < 8 * (48 * tParam n)
      · simp only [h1, h2, h3, ↓reduceIte]
        have htpos : 0 < tParam n := by omega
        let t := tParam n
        let m := 48 * t
        let q := p - 4 * m
        let pairIdx := q / 2
        let oriBit := q % 2
        let g := pairIdx / (4 * t)
        let rem := pairIdx % (4 * t)
        let u := rem / 4
        let tr := rem % 4
        have hpair : pairIdx < 96 * t := by dsimp only [pairIdx, q, m, t]; omega
        have hg : g < 24 := Nat.div_lt_of_lt_mul (by omega)
        have hrem : rem < 4 * t := Nat.mod_lt _ (by omega)
        have hu : u < t := Nat.div_lt_of_lt_mul (by omega)
        have htr : tr < 4 := Nat.mod_lt _ (by omega)
        have hcid : tr * 24 + g < 96 := by omega
        have hc := cellTable_fwd (tr * 24 + g) hcid
        dsimp only at hc
        let c := cellTable.getD (tr * 24 + g) ⟨0, 0, 0, 0⟩
        let u' := if c.dir = 1 then t - 1 - u else u
        have hu' : u' < t := by dsimp only [u']; split <;> omega
        let idx := 2 * (c.h * t + u') + c.fam % 2
        have hidx : idx < m := by
          dsimp only [idx, m]; have := hc.1; have := hc.2.1
          have hch : c.h * t ≤ 23 * t := by
            have hh : c.h ≤ 23 := by dsimp only [c]; omega
            exact Nat.mul_le_mul_right _ hh
          omega
        let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
        have hlo : 1 ≤ lo ∧ lo < 4 * m ∧ lo % 2 = 1 := by
          dsimp only [lo]; split <;> omega
        have hy_le : (if oriBit == c.ori then lo else 8 * m - lo) ≤ 8 * m := by
          split <;> omega
        have hy_odd : (if oriBit == c.ori then lo else 8 * m - lo) % 2 = 1 := by
          split <;> omega
        have hnotgt : ¬ 8 * (48 * tParam n) < (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo) := by
          dsimp only [m, t] at hy_le; omega
        have hnotev : ¬ (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo) % 2 = 0 := by
          dsimp only [m, t] at hy_odd; omega
        change invPiT4G24 n (if oriBit == c.ori then lo else 8 * m - lo) = p
        unfold invPiT4G24; dsimp only
        have hnotgt' : ¬ 8 * (48 * tParam n) < (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo) := hnotgt
        dsimp only [m, t]
        simp only [hnotgt', hnotev, ↓reduceIte]
        have hlo_rec : (if (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo) < 4 * (48 * tParam n)
            then (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo)
            else 8 * (48 * tParam n) - (if oriBit == c.ori then lo else 8 * (48 * tParam n) - lo)) = lo := by
          split <;> split <;> omega
        rw [hlo_rec]
        have hab_rec : (if lo % 4 = 1 then 1 else 0) = c.fam / 2 := by
          have hfam4 : c.fam < 4 := by have := hc.1; dsimp only [c]; omega
          dsimp only [lo]
          by_cases hab1 : c.fam / 2 = 1
          · have hmod1 : (4 * idx + 1) % 4 = 1 := by omega
            simp only [hab1, ↓reduceIte, hmod1]
          · have hmod3 : ¬ (4 * idx + 3) % 4 = 1 := by omega
            simp only [hab1, ↓reduceIte, hmod3]; omega
        have hidx_rec : lo / 4 = idx := by
          dsimp only [lo]; split <;> omega
        have hrho_rec : idx % 2 = c.fam % 2 := by
          dsimp only [idx]; omega
        have hh_rec : (idx / 2) / t = c.h := by
          have heq : idx / 2 = c.h * t + u' := by dsimp only [idx]; omega
          rw [heq, Nat.mul_comm c.h t, Nat.mul_add_div htpos, Nat.div_eq_of_lt hu']; omega
        have hu'_rec : (idx / 2) % t = u' := by
          have heq : idx / 2 = c.h * t + u' := by dsimp only [idx]; omega
          rw [heq, Nat.mul_comm c.h t, Nat.mul_add_mod, Nat.mod_eq_of_lt hu']
        have hfam_rec : 2 * (if lo % 4 = 1 then 1 else 0) + idx % 2 = c.fam := by
          rw [hab_rec, hrho_rec]; have := hc.1; omega
        rw [hidx_rec, hh_rec, hu'_rec, hfam_rec]
        have hic_eq : invCellTable.getD (c.fam * 24 + c.h) ⟨0, 0, 0, 0⟩ = ⟨tr, g, c.dir, c.ori⟩ := by
          have h1 := hc.2.2.2.2
          have hd24 : (tr * 24 + g) / 24 = tr := by
            rw [Nat.mul_comm tr 24, Nat.mul_add_div (by omega : 0 < 24), Nat.div_eq_of_lt hg]; omega
          have hm24 : (tr * 24 + g) % 24 = g := by
            rw [Nat.mul_comm tr 24, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
          rw [hd24, hm24] at h1; exact h1
        rw [hic_eq]
        dsimp only
        have hu_rec : (if c.dir = 1 then t - 1 - u' else u') = u := by
          dsimp only [u']; split <;> omega
        rw [hu_rec]
        have hpair_rec : 4 * (g * t + u) + tr = pairIdx := by
          have h1 : pairIdx = 4 * t * g + rem := (Nat.div_add_mod pairIdx (4 * t)).symm
          have h2 : rem = 4 * u + tr := (Nat.div_add_mod rem 4).symm
          have h3 : 4 * (g * t + u) + tr = 4 * t * g + (4 * u + tr) := by grind
          omega
        rw [hpair_rec]
        have hob_rec : (if (decide ((if oriBit == c.ori then lo else 8 * m - lo) < 4 * m) == decide (c.ori = 0))
            then 0 else 1) = oriBit := by
          have ho : oriBit = 0 ∨ oriBit = 1 := by omega
          have hco : c.ori = 0 ∨ c.ori = 1 := by have := hc.2.2.2.1; dsimp only [c]; omega
          have hlo1 : lo < 4 * m := by omega
          have hlo2 : ¬ (8 * m - lo < 4 * m) := by omega
          rcases ho with ho' | ho' <;> rcases hco with hc' | hc' <;>
            simp only [ho', hc', beq_self_eq_true, show ((0 : Nat) == 1) = false by rfl,
              show ((1 : Nat) == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte, hlo1, hlo2] <;> rfl
        rw [hob_rec]
        dsimp only [pairIdx, oriBit, q, m, t]; omega
      · have hgt : 8 * (48 * tParam n) < p + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        unfold invPiT4G24; dsimp only
        simp only [hgt, ↓reduceIte]; omega

theorem piT4G24_right_inv (n y : Nat) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    piT4G24 n (invPiT4G24 n y) = y := by
  have h8m : 8 * (48 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold invPiT4G24; dsimp only
  by_cases hgt : 8 * (48 * tParam n) < y
  · have h1 : ¬ y - 1 < 2 * (48 * tParam n) := by omega
    have h2 : ¬ y - 1 < 4 * (48 * tParam n) := by omega
    have h3 : ¬ y - 1 < 8 * (48 * tParam n) := by omega
    simp only [hgt, ↓reduceIte]
    unfold piT4G24; dsimp only
    simp only [h1, h2, h3, ↓reduceIte]; omega
  · by_cases hev : y % 2 = 0
    · simp only [hgt, hev, ↓reduceIte]
      unfold piT4G24; dsimp only
      by_cases hy4m : y ≤ 4 * (48 * tParam n)
      · simp only [hy4m, ↓reduceIte]
        by_cases hmod2 : y % 4 = 2
        · have : 2 * (48 * tParam n - 1 - (y - 2) / 4) < 2 * (48 * tParam n) := by omega
          have h0 : (2 * (48 * tParam n - 1 - (y - 2) / 4)) % 2 = 0 := by omega
          simp only [hmod2, this, h0, ↓reduceIte]; omega
        · have : 2 * ((y - 4) / 4) + 1 < 2 * (48 * tParam n) := by omega
          have h0 : ¬ (2 * ((y - 4) / 4) + 1) % 2 = 0 := by omega
          simp only [hmod2, this, h0, ↓reduceIte]; omega
      · simp only [hy4m, ↓reduceIte]
        by_cases hmod2 : (y - 4 * (48 * tParam n)) % 4 = 2
        · have hnot : ¬ 2 * (48 * tParam n) + 2 * (48 * tParam n - 1 - (y - 4 * (48 * tParam n) - 2) / 4) < 2 * (48 * tParam n) := by omega
          have hlt : 2 * (48 * tParam n) + 2 * (48 * tParam n - 1 - (y - 4 * (48 * tParam n) - 2) / 4) < 4 * (48 * tParam n) := by omega
          have h0 : (2 * (48 * tParam n) + 2 * (48 * tParam n - 1 - (y - 4 * (48 * tParam n) - 2) / 4) - 2 * (48 * tParam n)) % 2 = 0 := by omega
          simp only [hmod2, hnot, hlt, h0, ↓reduceIte]; omega
        · have hnot : ¬ 2 * (48 * tParam n) + 2 * ((y - 4 * (48 * tParam n) - 4) / 4) + 1 < 2 * (48 * tParam n) := by omega
          have hlt : 2 * (48 * tParam n) + 2 * ((y - 4 * (48 * tParam n) - 4) / 4) + 1 < 4 * (48 * tParam n) := by omega
          have h0 : ¬ (2 * (48 * tParam n) + 2 * ((y - 4 * (48 * tParam n) - 4) / 4) + 1 - 2 * (48 * tParam n)) % 2 = 0 := by omega
          simp only [hmod2, hnot, hlt, h0, ↓reduceIte]; omega
    · simp only [hgt, hev, ↓reduceIte]
      have hle : y ≤ 8 * (48 * tParam n) := by omega
      have hodd : y % 2 ≠ 0 := hev
      have htpos : 0 < tParam n :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0] at hle; omega
      let t := tParam n
      let m := 48 * t
      let lo := if y < 4 * m then y else 8 * m - y
      have hlo : 1 ≤ lo ∧ lo < 4 * m ∧ lo % 2 = 1 := by dsimp only [lo]; split <;> omega
      let ab := if lo % 4 = 1 then 1 else 0
      let idx := lo / 4
      let rho := idx % 2
      let h := (idx / 2) / t
      let u' := (idx / 2) % t
      let fam := 2 * ab + rho
      have hidx : idx < m := by dsimp only [idx]; omega
      have hh : h < 24 := Nat.div_lt_of_lt_mul (by omega)
      have hu' : u' < t := Nat.mod_lt _ htpos
      have hfam : fam < 4 := by dsimp only [fam, ab, rho]; split <;> omega
      have hfid : fam * 24 + h < 96 := by omega
      have hic := cellTable_bwd (fam * 24 + h) hfid
      dsimp only at hic
      let ic := invCellTable.getD (fam * 24 + h) ⟨0, 0, 0, 0⟩
      let u := if ic.dir = 1 then t - 1 - u' else u'
      have hu : u < t := by dsimp only [u]; split <;> omega
      let pairIdx := 4 * (ic.g * t + u) + ic.tr
      have hpair : pairIdx < 2 * m := by
        dsimp only [pairIdx, m]; have := hic.1; have := hic.2.1
        have htr : ic.tr ≤ 3 := by dsimp only [ic]; omega
        have hcg : ic.g * t ≤ 23 * t := by
          have hg23 : ic.g ≤ 23 := by dsimp only [ic]; omega
          exact Nat.mul_le_mul_right _ hg23
        omega
      let oriBit := if (decide (y < 4 * m) == decide (ic.ori = 0)) then 0 else 1
      have hob : oriBit < 2 := by dsimp only [oriBit]; split <;> omega
      let p := 4 * m + 2 * pairIdx + oriBit
      have hp1 : ¬ p < 2 * (48 * tParam n) := by dsimp only [p, m, t]; omega
      have hp2 : ¬ p < 4 * (48 * tParam n) := by dsimp only [p, m, t]; omega
      have hp3 : p < 8 * (48 * tParam n) := by dsimp only [p, m, t]; omega
      change piT4G24 n p = y
      unfold piT4G24; dsimp only
      simp only [hp1, hp2, hp3, ↓reduceIte]
      have hq : (p - 4 * m) / 2 = pairIdx := by dsimp only [p]; omega
      have ho : (p - 4 * m) % 2 = oriBit := by dsimp only [p]; omega
      have htr4 : ic.tr < 4 := by have := hic.1; dsimp only [ic]; omega
      have hg_rec : pairIdx / (4 * t) = ic.g := by
        have heq : pairIdx = 4 * t * ic.g + (4 * u + ic.tr) := by
          dsimp only [pairIdx]; rw [Nat.mul_comm ic.g t]; grind
        rw [heq, Nat.mul_add_div (by omega : 0 < 4 * t), Nat.div_eq_of_lt (by omega)]; omega
      have hrem_rec : pairIdx % (4 * t) = 4 * u + ic.tr := by
        have heq : pairIdx = 4 * t * ic.g + (4 * u + ic.tr) := by
          dsimp only [pairIdx]; rw [Nat.mul_comm ic.g t]; grind
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hu_rec : (pairIdx % (4 * t)) / 4 = u := by rw [hrem_rec]; omega
      have htr_rec : (pairIdx % (4 * t)) % 4 = ic.tr := by rw [hrem_rec]; omega
      change (let q := p - 4 * m; let pairIdx' := q / 2; let oriBit' := q % 2;
        let g := pairIdx' / (4 * t); let rem := pairIdx' % (4 * t); let u'' := rem / 4; let tr := rem % 4;
        let c := cellTable.getD (tr * 24 + g) ⟨0, 0, 0, 0⟩;
        let ab' := c.fam / 2; let rho' := c.fam % 2;
        let u''' := if c.dir = 1 then t - 1 - u'' else u'';
        let idx' := 2 * (c.h * t + u''') + rho';
        let lo' := 4 * idx' + (if ab' = 1 then 1 else 3);
        if oriBit' == c.ori then lo' else 8 * m - lo') = y
      dsimp only
      rw [hq, ho, hg_rec, hu_rec, htr_rec]
      have hc_eq : cellTable.getD (ic.tr * 24 + ic.g) ⟨0, 0, 0, 0⟩ = ⟨fam, h, ic.dir, ic.ori⟩ := by
        have h1 := hic.2.2.2.2
        have hd24 : (fam * 24 + h) / 24 = fam := by
          rw [Nat.mul_comm fam 24, Nat.mul_add_div (by omega : 0 < 24), Nat.div_eq_of_lt hh]; omega
        have hm24 : (fam * 24 + h) % 24 = h := by
          rw [Nat.mul_comm fam 24, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
        rw [hd24, hm24] at h1; exact h1
      rw [hc_eq]
      dsimp only
      have hu'''_eq : (if ic.dir = 1 then t - 1 - u else u) = u' := by
        dsimp only [u]; split <;> omega
      rw [hu'''_eq]
      have hidx'_eq : 2 * (h * t + u') + fam % 2 = idx := by
        have h1 : idx / 2 = h * t + u' := by
          rw [Nat.mul_comm h t]; exact (Nat.div_add_mod (idx / 2) t).symm
        have h2 : fam % 2 = rho := by dsimp only [fam]; omega
        omega
      rw [hidx'_eq]
      have hlo'_eq : 4 * idx + (if fam / 2 = 1 then 1 else 3) = lo := by
        have h1 : fam / 2 = ab := by dsimp only [fam]; omega
        have h2 : lo % 2 = 1 := hlo.2.2
        rw [h1]; dsimp only [ab, idx]
        by_cases h4 : lo % 4 = 1
        · simp only [h4, ↓reduceIte, show (1 = 1) ↔ True by decide]; omega
        · simp only [h4, ↓reduceIte, show (0 = 1) ↔ False by decide]; omega
      rw [hlo'_eq]
      have hco : ic.ori = 0 ∨ ic.ori = 1 := by have := hic.2.2.2.1; dsimp only [ic]; omega
      rcases hco with hc' | hc' <;> by_cases hlt : y < 4 * m
      · have hori0 : oriBit = 0 := by dsimp only [oriBit]; simp only [hlt, hc', decide_true, beq_self_eq_true, ↓reduceIte]
        simp only [hori0, hc', beq_self_eq_true, ↓reduceIte, lo, hlt]
      · have hori1 : oriBit = 1 := by dsimp only [oriBit]; simp only [hlt, hc', decide_false, decide_true, show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        simp only [hori1, hc', show ((1 : Nat) == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte, lo, hlt]; omega
      · have hori1 : oriBit = 1 := by dsimp only [oriBit]; simp only [hlt, hc', decide_true, show (1 : Nat) = 0 ↔ False by simp, decide_false, show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        simp only [hori1, hc', beq_self_eq_true, ↓reduceIte, lo, hlt]
      · have hori0 : oriBit = 0 := by dsimp only [oriBit]; simp only [hlt, hc', decide_false, show (1 : Nat) = 0 ↔ False by simp, beq_self_eq_true, ↓reduceIte]
        simp only [hori0, hc', show ((0 : Nat) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte, lo, hlt]; omega

theorem piT4G24_isPerm (n : Nat) : IsPerm n (piT4G24 n) := by
  refine ⟨fun i hi => piT4G24_bounds n i hi, ?_, ?_⟩
  · intro i j hi hj heq
    have h1 := piT4G24_left_inv n i hi
    have h2 := piT4G24_left_inv n j hj
    rw [heq] at h1; omega
  · intro y hy1 hyn
    exact ⟨invPiT4G24 n y, invPiT4G24_bounds n y hy1 hyn, piT4G24_right_inv n y hy1 hyn⟩

-- ============================================================================
-- SECTION 3: EXACT PIECEWISE-LINEAR PREFIX SUMS & 16-SEGMENT FAMILY EVALUATION
-- ============================================================================

private theorem piT4G24_L0 (n i : Nat) (hi : i < 48 * tParam n) :
    piT4G24 n (2 * i) = 4 * (48 * tParam n - 1 - i) + 2 := by
  unfold piT4G24; dsimp only
  have h1 : 2 * i < 2 * (48 * tParam n) := by omega
  have h2 : (2 * i) % 2 = 0 := by omega
  have h3 : (2 * i) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3]

private theorem piT4G24_L1 (n i : Nat) (hi : i < 48 * tParam n) :
    piT4G24 n (2 * i + 1) = 4 * i + 4 := by
  unfold piT4G24; dsimp only
  have h1 : 2 * i + 1 < 2 * (48 * tParam n) := by omega
  have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3]

private theorem piT4G24_H0 (n i : Nat) (hi : i < 48 * tParam n) :
    piT4G24 n (2 * (48 * tParam n) + 2 * i) = 4 * (48 * tParam n) + 4 * (48 * tParam n - 1 - i) + 2 := by
  unfold piT4G24; dsimp only
  have h1 : ¬ 2 * (48 * tParam n) + 2 * i < 2 * (48 * tParam n) := by omega
  have h2 : 2 * (48 * tParam n) + 2 * i < 4 * (48 * tParam n) := by omega
  have h3 : (2 * (48 * tParam n) + 2 * i - 2 * (48 * tParam n)) % 2 = 0 := by omega
  have h4 : (2 * (48 * tParam n) + 2 * i - 2 * (48 * tParam n)) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]

private theorem piT4G24_H1 (n i : Nat) (hi : i < 48 * tParam n) :
    piT4G24 n (2 * (48 * tParam n) + 2 * i + 1) = 4 * (48 * tParam n) + 4 * i + 4 := by
  unfold piT4G24; dsimp only
  have h1 : ¬ 2 * (48 * tParam n) + 2 * i + 1 < 2 * (48 * tParam n) := by omega
  have h2 : 2 * (48 * tParam n) + 2 * i + 1 < 4 * (48 * tParam n) := by omega
  have h3 : (2 * (48 * tParam n) + 2 * i + 1 - 2 * (48 * tParam n)) % 2 ≠ 0 := by omega
  have h4 : (2 * (48 * tParam n) + 2 * i + 1 - 2 * (48 * tParam n)) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]

private theorem piT4G24_O_pair_sum (n k : Nat) (hk : k < 96 * tParam n) :
    piT4G24 n (4 * (48 * tParam n) + 2 * k) + piT4G24 n (4 * (48 * tParam n) + 2 * k + 1) =
    8 * (48 * tParam n) := by
  have htpos : 0 < tParam n := by omega
  let t := tParam n
  let m := 48 * t
  have h0_1 : ¬ 4 * (48 * tParam n) + 2 * k < 2 * (48 * tParam n) := by omega
  have h0_2 : ¬ 4 * (48 * tParam n) + 2 * k < 4 * (48 * tParam n) := by omega
  have h0_3 : 4 * (48 * tParam n) + 2 * k < 8 * (48 * tParam n) := by omega
  have h1_1 : ¬ 4 * (48 * tParam n) + 2 * k + 1 < 2 * (48 * tParam n) := by omega
  have h1_2 : ¬ 4 * (48 * tParam n) + 2 * k + 1 < 4 * (48 * tParam n) := by omega
  have h1_3 : 4 * (48 * tParam n) + 2 * k + 1 < 8 * (48 * tParam n) := by omega
  have hq0 : (4 * (48 * tParam n) + 2 * k - 4 * (48 * tParam n)) / 2 = k := by omega
  have hr0 : (4 * (48 * tParam n) + 2 * k - 4 * (48 * tParam n)) % 2 = 0 := by omega
  have hq1 : (4 * (48 * tParam n) + 2 * k + 1 - 4 * (48 * tParam n)) / 2 = k := by omega
  have hr1 : (4 * (48 * tParam n) + 2 * k + 1 - 4 * (48 * tParam n)) % 2 = 1 := by omega
  have hcid : (k % (4 * t)) % 4 * 24 + k / (4 * t) < 96 := by
    have : k / (4 * t) < 24 := Nat.div_lt_of_lt_mul (by dsimp only [t]; omega)
    omega
  have hc := cellTable_fwd _ hcid
  dsimp only at hc
  let c := cellTable.getD ((k % (4 * t)) % 4 * 24 + k / (4 * t)) ⟨0, 0, 0, 0⟩
  let u' := if c.dir = 1 then t - 1 - (k % (4 * t)) / 4 else (k % (4 * t)) / 4
  have hu : (k % (4 * t)) / 4 < t := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
  have hu' : u' < t := by dsimp only [u']; split <;> omega
  let idx := 2 * (c.h * t + u') + c.fam % 2
  have hidx : idx < m := by
    dsimp only [idx, m]; have := hc.1; have := hc.2.1
    have hch : c.h * t ≤ 23 * t := by
      have hh : c.h ≤ 23 := by dsimp only [c]; omega
      exact Nat.mul_le_mul_right _ hh
    omega
  let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
  have hlo : lo < 4 * m := by dsimp only [lo]; split <;> omega
  unfold piT4G24; dsimp only
  simp only [h0_1, h0_2, h0_3, h1_1, h1_2, h1_3, ↓reduceIte, hq0, hr0, hq1, hr1]
  change (let c' := cellTable.getD ((k % (4 * t)) % 4 * 24 + k / (4 * t)) ⟨0, 0, 0, 0⟩;
    let lo' := 4 * (2 * (c'.h * t + (if c'.dir = 1 then t - 1 - (k % (4 * t)) / 4 else (k % (4 * t)) / 4)) + c'.fam % 2) +
      (if c'.fam / 2 = 1 then 1 else 3);
    (if 0 == c'.ori then lo' else 8 * m - lo') + (if 1 == c'.ori then lo' else 8 * m - lo')) = 8 * m
  dsimp only
  have hco : c.ori = 0 ∨ c.ori = 1 := by
    have := hc.2.2.2.1; dsimp only [c]; omega
  rcases hco with hco' | hco'
  · have hc0 : (cellTable.getD ((k % (4 * t)) % 4 * 24 + k / (4 * t)) ⟨0, 0, 0, 0⟩).ori = 0 := hco'
    simp only [hc0, beq_self_eq_true, show ((1 : Nat) == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    change lo + (8 * m - lo) = 8 * m; omega
  · have hc1 : (cellTable.getD ((k % (4 * t)) % 4 * 24 + k / (4 * t)) ⟨0, 0, 0, 0⟩).ori = 1 := hco'
    simp only [hc1, show ((0 : Nat) == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    change (8 * m - lo) + lo = 8 * m; omega

theorem pref_L0 (n i : Nat) (hi : i ≤ 48 * tParam n) :
    prefSum (piT4G24 n) (2 * i) = (4 * (48 * tParam n) + 2) * i := by
  induction i with
  | zero => simp [prefSum, rangeSum]
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega), piT4G24_L0 n k (by omega), piT4G24_L1 n k (by omega)]
    have hk : k + 1 ≤ 48 * tParam n := hi
    grind

theorem pref_L1 (n i : Nat) (hi : i < 48 * tParam n) :
    (prefSum (piT4G24 n) (2 * i + 1) : Int) =
      192 * (tParam n : Int) - 2 + (192 * (tParam n : Int) - 2) * (i : Int) := by
  have h0 := pref_L0 n i (by omega)
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piT4G24_L0 n i hi]
  have hm : 1 ≤ 48 * tParam n - i := by omega
  grind

theorem pref_H0 (n i : Nat) (hi : i ≤ 48 * tParam n) :
    let m := 48 * tParam n
    prefSum (piT4G24 n) (2 * m + 2 * i) = (4 * m * m + 2 * m) + (12 * m + 2) * i := by
  dsimp only
  induction i with
  | zero =>
    have h := pref_L0 n (48 * tParam n) (Nat.le_refl _)
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [h]; grind
  | succ k ih =>
    let m := 48 * tParam n
    have hstep : 2 * m + 2 * (k + 1) = (2 * m + 2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega), piT4G24_H0 n k (by omega), piT4G24_H1 n k (by omega)]
    grind

theorem pref_H1 (n i : Nat) (hi : i < 48 * tParam n) :
    let t : Int := tParam n
    (prefSum (piT4G24 n) (2 * (48 * tParam n) + 2 * i + 1) : Int) =
      9216 * t * t + 480 * t - 2 + (576 * t - 2) * (i : Int) := by
  dsimp only
  have h0 := pref_H0 n i (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piT4G24_H0 n i hi]
  have hm : 1 ≤ 48 * tParam n - i := by omega
  grind

theorem pref_Oev (n k : Nat) (hk : k ≤ 96 * tParam n) :
    let t := tParam n
    prefSum (piT4G24 n) (4 * (48 * t) + 2 * k) =
      36864 * t * t + 192 * t + 384 * t * k := by
  dsimp only
  induction k with
  | zero =>
    have h := pref_H0 n (48 * tParam n) (Nat.le_refl _)
    dsimp only at h
    have heq : 4 * (48 * tParam n) + 2 * 0 = 2 * (48 * tParam n) + 2 * (48 * tParam n) := by omega
    rw [heq, h]; grind
  | succ s ih =>
    let t := tParam n
    let m := 48 * t
    have hstep : 4 * m + 2 * (s + 1) = (4 * m + 2 * s + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega)]
    have hsum := piT4G24_O_pair_sum n s (by omega)
    dsimp only [t, m] at hsum ⊢
    grind

structure SegSpec where
  tr  : Nat
  g0  : Nat
  len : Nat
  fam : Nat
  h0  : Nat
  dir : Nat
  ori : Nat
  deriving Repr, DecidableEq

def segTable : List SegSpec := [
  ⟨0, 0, 6, 3, 18, 0, 0⟩,
  ⟨0, 6, 6, 2, 18, 0, 0⟩,
  ⟨0, 12, 6, 3, 5, 1, 1⟩,
  ⟨0, 18, 1, 0, 12, 0, 1⟩,
  ⟨0, 19, 5, 2, 13, 0, 0⟩,
  ⟨1, 0, 6, 3, 11, 1, 1⟩,
  ⟨1, 6, 12, 1, 23, 1, 0⟩,
  ⟨1, 18, 3, 0, 0, 0, 0⟩,
  ⟨1, 21, 3, 2, 2, 1, 1⟩,
  ⟨2, 0, 6, 0, 6, 0, 1⟩,
  ⟨2, 6, 6, 3, 12, 0, 0⟩,
  ⟨2, 12, 11, 0, 23, 1, 0⟩,
  ⟨2, 23, 1, 2, 12, 0, 0⟩,
  ⟨3, 0, 12, 1, 0, 0, 1⟩,
  ⟨3, 12, 9, 2, 11, 1, 1⟩,
  ⟨3, 21, 3, 0, 3, 0, 1⟩
]

def segTableConsistent : Bool :=
  (segTable.length == 16) &&
  ((List.range 16).all fun sid =>
    let s := segTable.getD sid ⟨0, 0, 0, 0, 0, 0, 0⟩
    (s.tr < 4) && (0 < s.len) && (s.g0 + s.len ≤ 24) &&
    (s.fam < 4) && (s.dir < 2) && (s.ori < 2) &&
    (if s.dir = 1 then (s.len - 1 ≤ s.h0) && (s.h0 < 24) else s.h0 + s.len ≤ 24) &&
    ((List.range s.len).all fun dg =>
      let expH := if s.dir = 1 then s.h0 - dg else s.h0 + dg
      cellTable.getD (s.tr * 24 + (s.g0 + dg)) ⟨0, 0, 0, 0⟩ == ⟨s.fam, expH, s.dir, s.ori⟩))

theorem cert_segTable_ok : segTableConsistent = true := by decide

private theorem segTable_spec (sid : Nat) (hsid : sid < 16) :
    let s := segTable.getD sid ⟨0, 0, 0, 0, 0, 0, 0⟩
    s.tr < 4 ∧ 0 < s.len ∧ s.g0 + s.len ≤ 24 ∧ s.fam < 4 ∧ s.dir < 2 ∧ s.ori < 2 ∧
    (if s.dir = 1 then s.len - 1 ≤ s.h0 ∧ s.h0 < 24 else s.h0 + s.len ≤ 24) ∧
    (∀ dg, dg < s.len →
      cellTable.getD (s.tr * 24 + (s.g0 + dg)) ⟨0, 0, 0, 0⟩ =
        ⟨s.fam, if s.dir = 1 then s.h0 - dg else s.h0 + dg, s.dir, s.ori⟩) := by
  have h := cert_segTable_ok
  unfold segTableConsistent at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.2 sid (List.mem_range.mpr hsid)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  refine ⟨hall.1.1.1.1.1.1.1, hall.1.1.1.1.1.1.2, hall.1.1.1.1.1.2,
          hall.1.1.1.1.2, hall.1.1.1.2, hall.1.1.2, ?_, ?_⟩
  · have hhb := hall.1.2
    by_cases hd : (segTable.getD sid ⟨0, 0, 0, 0, 0, 0, 0⟩).dir = 1
    · simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hhb ⊢; exact hhb
    · simp only [hd, ↓reduceIte, decide_eq_true_eq] at hhb ⊢; exact hhb
  · intro dg hdg
    have hcell := List.all_eq_true.mp hall.2 dg (List.mem_range.mpr hdg)
    simp only [beq_iff_eq] at hcell
    exact hcell

structure FamSpec where
  id     : Nat
  grp    : Nat
  A      : Int
  B      : Int
  C      : Int
  D      : Int
  E      : Int
  loS    : Nat
  hiS    : Nat
  pbase  : Nat
  pslope : Nat
  poff   : Nat
  deriving Repr

def segFamSpec (sid : Nat) : FamSpec :=
  let s := segTable.getD sid ⟨0, 0, 0, 0, 0, 0, 0⟩
  let rho : Int := (s.fam % 2 : Nat)
  let h : Int := s.h0
  let idx_t : Int := if s.dir = 1 then 2 * (h + 1) else 2 * h
  let idx_c : Int := if s.dir = 1 then rho - 2 else rho
  let idx_u : Int := if s.dir = 1 then -2 else 2
  let lo_t : Int := 4 * idx_t
  let lo_c : Int := 4 * idx_c + (if s.fam / 2 = 1 then (1 : Int) else 3)
  let lo_u : Int := 4 * idx_u
  let x_t : Int := if s.ori = 1 then 384 - lo_t else lo_t
  let x_c : Int := if s.ori = 1 then -lo_c else lo_c
  let x_u : Int := if s.ori = 1 then -lo_u else lo_u
  ⟨5 + sid, 2, 36864 + 1536 * (s.g0 : Int), 192 + 384 * (s.tr : Int) + x_t, x_c, 1536, x_u, 0, s.len, 192 + 8 * s.g0, 8, 2 * s.tr + 1⟩

def famOfId (fid : Nat) : FamSpec :=
  match fid with
  | 0 => ⟨0, 0, 0, 0, 0, 192, 2, 0, 48, 0, 2, 0⟩
  | 1 => ⟨1, 0, 0, 192, -2, 192, -2, 0, 48, 0, 2, 1⟩
  | 2 => ⟨2, 1, 9216, 96, 0, 576, 2, 0, 48, 96, 2, 0⟩
  | 3 => ⟨3, 1, 9216, 480, -2, 576, -2, 0, 48, 96, 2, 1⟩
  | 4 => ⟨4, 2, 36864, 192, 0, 384, 0, 0, 96, 192, 2, 0⟩
  | 5 => ⟨5, 2, 36864, 336, 5, 1536, 8, 0, 6, 192, 8, 1⟩
  | 6 => ⟨6, 2, 46080, 336, 1, 1536, 8, 0, 6, 240, 8, 1⟩
  | 7 => ⟨7, 2, 55296, 528, 3, 1536, 8, 0, 6, 288, 8, 1⟩
  | 8 => ⟨8, 2, 64512, 480, -3, 1536, -8, 0, 1, 336, 8, 1⟩
  | 9 => ⟨9, 2, 66048, 296, 1, 1536, 8, 0, 5, 344, 8, 1⟩
  | 10 => ⟨10, 2, 36864, 864, 3, 1536, 8, 0, 6, 192, 8, 3⟩
  | 11 => ⟨11, 2, 46080, 768, -1, 1536, -8, 0, 12, 240, 8, 3⟩
  | 12 => ⟨12, 2, 64512, 576, 3, 1536, 8, 0, 3, 336, 8, 3⟩
  | 13 => ⟨13, 2, 69120, 936, 7, 1536, 8, 0, 3, 360, 8, 3⟩
  | 14 => ⟨14, 2, 36864, 1296, -3, 1536, -8, 0, 6, 192, 8, 5⟩
  | 15 => ⟨15, 2, 46080, 1056, 5, 1536, 8, 0, 6, 240, 8, 5⟩
  | 16 => ⟨16, 2, 55296, 1152, -5, 1536, -8, 0, 11, 288, 8, 5⟩
  | 17 => ⟨17, 2, 72192, 1056, 1, 1536, 8, 0, 1, 376, 8, 5⟩
  | 18 => ⟨18, 2, 36864, 1728, -7, 1536, -8, 0, 12, 192, 8, 7⟩
  | 19 => ⟨19, 2, 55296, 1632, 7, 1536, 8, 0, 9, 288, 8, 7⟩
  | 20 => ⟨20, 2, 69120, 1704, -3, 1536, -8, 0, 3, 360, 8, 7⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem famOfId_eq_segFamSpec (sid : Nat) (hsid : sid < 16) :
    famOfId (sid + 5) = segFamSpec sid := by
  have h : sid = 0 ∨ sid = 1 ∨ sid = 2 ∨ sid = 3 ∨ sid = 4 ∨ sid = 5 ∨ sid = 6 ∨ sid = 7 ∨
           sid = 8 ∨ sid = 9 ∨ sid = 10 ∨ sid = 11 ∨ sid = 12 ∨ sid = 13 ∨ sid = 14 ∨ sid = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def famPos (f : FamSpec) (t idx : Nat) : Nat :=
  f.pbase * t + f.pslope * idx + f.poff

def famVal (f : FamSpec) (t idx : Nat) : Int :=
  let tt : Int := t
  f.A * tt * tt + f.B * tt + f.C + (f.D * tt + f.E) * (idx : Int)

theorem fam_eval (fid n idx : Nat) (hfid : fid < 21)
    (hlo : (famOfId fid).loS * tParam n ≤ idx)
    (hhi : idx < (famOfId fid).hiS * tParam n) :
    (prefSum (piT4G24 n) (famPos (famOfId fid) (tParam n) idx) : Int) =
      famVal (famOfId fid) (tParam n) idx ∧
    famPos (famOfId fid) (tParam n) idx ≤ n := by
  have h8m : 8 * (48 * tParam n) ≤ n := by have := tParam_le n; omega
  rcases Nat.lt_or_ge fid 5 with hlt5 | hge5
  · have hc : fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 ∨ fid = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_L0 n idx (by omega)
      constructor
      · have hp : 0 * tParam n + 2 * idx + 0 = 2 * idx := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_L1 n idx (by omega)
      constructor
      · have hp : 0 * tParam n + 2 * idx + 1 = 2 * idx + 1 := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_H0 n idx (by omega); dsimp only at h
      constructor
      · have hp : 96 * tParam n + 2 * idx + 0 = 2 * (48 * tParam n) + 2 * idx := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_H1 n idx (by omega); dsimp only at h
      constructor
      · have hp : 96 * tParam n + 2 * idx + 1 = 2 * (48 * tParam n) + 2 * idx + 1 := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_Oev n idx (by omega); dsimp only at h
      constructor
      · have hp : 192 * tParam n + 2 * idx + 0 = 4 * (48 * tParam n) + 2 * idx := by omega
        rw [hp, h]; grind
      · omega
  · obtain ⟨sid, rfl⟩ : ∃ sid, fid = sid + 5 := ⟨fid - 5, by omega⟩
    have hsid : sid < 16 := by omega
    have hfam_eq : famOfId (sid + 5) = segFamSpec sid := famOfId_eq_segFamSpec sid hsid
    rw [hfam_eq] at hlo hhi ⊢
    unfold segFamSpec at hlo hhi ⊢
    dsimp only at hlo hhi ⊢
    have hs := segTable_spec sid hsid
    dsimp only at hs
    let s := segTable.getD sid ⟨0, 0, 0, 0, 0, 0, 0⟩
    let t := tParam n
    let m := 48 * t
    have htr : s.tr < 4 := hs.1
    have hlen_pos : 0 < s.len := hs.2.1
    have hg0len : s.g0 + s.len ≤ 24 := hs.2.2.1
    have hfam4 : s.fam < 4 := hs.2.2.2.1
    have hdir2 : s.dir < 2 := hs.2.2.2.2.1
    have hori2 : s.ori < 2 := hs.2.2.2.2.2.1
    have htpos : 0 < t :=
      Nat.pos_of_ne_zero fun htz => by
        have : s.len * t = 0 := by rw [htz]; simp
        dsimp only [s, t] at hhi this; omega
    let dg := idx / t
    let u := idx % t
    have hdg : dg < s.len := Nat.div_lt_of_lt_mul (by dsimp only [s, t]; rw [Nat.mul_comm]; exact hhi)
    have hu : u < t := Nat.mod_lt _ htpos
    have hidx_decomp : dg * t + u = idx := by
      dsimp only [dg, u]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx t
    let g := s.g0 + dg
    have hg24 : g < 24 := by dsimp only [g]; omega
    have hgt : g * t ≤ 23 * t := Nat.mul_le_mul_right t (by omega)
    let k := 4 * (s.g0 * t + idx) + s.tr
    have hk_eq : k = 4 * (g * t + u) + s.tr := by
      have : g * t + u = s.g0 * t + idx := by
        dsimp only [g]; rw [Nat.add_mul, Nat.add_assoc, hidx_decomp]
      dsimp only [k]; rw [this]
    have hk : k < 96 * t := by rw [hk_eq]; omega
    have hpos_eq : (192 + 8 * s.g0) * t + 8 * idx + (2 * s.tr + 1) = 4 * m + 2 * k + 1 := by
      have h192 : (192 + 8 * s.g0) * t = 192 * t + 8 * (s.g0 * t) := by grind
      dsimp only [m, k]; omega
    have hpos_le : (192 + 8 * s.g0) * t + 8 * idx + (2 * s.tr + 1) ≤ n := by
      rw [hpos_eq]; omega
    refine ⟨?_, hpos_le⟩
    unfold famPos famVal; dsimp only
    rw [hpos_eq]
    have hpev := pref_Oev n k (by omega)
    dsimp only at hpev
    unfold prefSum at hpev ⊢
    rw [rangeSum]; simp only [Nat.zero_add]
    rw [hpev]
    have hcell_eq := hs.2.2.2.2.2.2.2 dg hdg
    have hpi : piT4G24 n (4 * m + 2 * k) =
        let expH := if s.dir = 1 then s.h0 - dg else s.h0 + dg
        let ab := s.fam / 2; let rho := s.fam % 2
        let u' := if s.dir = 1 then t - 1 - u else u
        let ix := 2 * (expH * t + u') + rho
        let lo := 4 * ix + (if ab = 1 then 1 else 3)
        if 0 == s.ori then lo else 8 * m - lo := by
      unfold piT4G24; dsimp only [t, m]
      have hp1 : ¬ 4 * (48 * tParam n) + 2 * k < 2 * (48 * tParam n) := by omega
      have hp2 : ¬ 4 * (48 * tParam n) + 2 * k < 4 * (48 * tParam n) := by omega
      have hp3 : 4 * (48 * tParam n) + 2 * k < 8 * (48 * tParam n) := by omega
      have hq : (4 * (48 * tParam n) + 2 * k - 4 * (48 * tParam n)) / 2 = k := by omega
      have hr : (4 * (48 * tParam n) + 2 * k - 4 * (48 * tParam n)) % 2 = 0 := by omega
      have hgk : k / (4 * tParam n) = g := by
        have heq : k = 4 * tParam n * g + (4 * u + s.tr) := by
          rw [hk_eq]; dsimp only [t]; rw [Nat.mul_comm g (tParam n)]; grind
        rw [heq, Nat.mul_add_div (by omega : 0 < 4 * tParam n), Nat.div_eq_of_lt (by omega)]; omega
      have hremk : k % (4 * tParam n) = 4 * u + s.tr := by
        have heq : k = 4 * tParam n * g + (4 * u + s.tr) := by
          rw [hk_eq]; dsimp only [t]; rw [Nat.mul_comm g (tParam n)]; grind
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have huk : (k % (4 * tParam n)) / 4 = u := by rw [hremk]; omega
      have htrk : (k % (4 * tParam n)) % 4 = s.tr := by rw [hremk]; omega
      simp only [hp1, hp2, hp3, ↓reduceIte, hq, hr, hgk, huk, htrk]
      change (let c := cellTable.getD (s.tr * 24 + (s.g0 + dg)) ⟨0, 0, 0, 0⟩; _) = _
      rw [hcell_eq]
    rw [hpi]
    have hdir : s.dir = 0 ∨ s.dir = 1 := by omega
    have hori : s.ori = 0 ∨ s.ori = 1 := by omega
    have hab : s.fam / 2 = 0 ∨ s.fam / 2 = 1 := by omega
    have hhb : if s.dir = 1 then s.len - 1 ≤ s.h0 ∧ s.h0 < 24 else s.h0 + s.len ≤ 24 := hs.2.2.2.2.2.2.1
    have hlin_h : ((if s.dir = 1 then s.h0 - dg else s.h0 + dg) * t +
        (if s.dir = 1 then t - 1 - u else u) : Nat) =
        if s.dir = 1 then (s.h0 + 1) * t - 1 - idx else s.h0 * t + idx := by
      rcases hdir with hd | hd
      · simp only [hd, show (0 : Nat) = 1 ↔ False by simp, ↓reduceIte]
        rw [Nat.add_mul, Nat.add_assoc, hidx_decomp]
      · simp only [hd, ↓reduceIte] at hhb ⊢
        have hdgle : dg ≤ s.h0 := by omega
        have hsub : (s.h0 - dg) * t + (t - 1 - u) + (dg * t + u + 1) = (s.h0 + 1) * t := by
          have : (s.h0 - dg) * t + dg * t = s.h0 * t := by rw [← Nat.add_mul, Nat.sub_add_cancel hdgle]
          have : (s.h0 + 1) * t = s.h0 * t + t := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hidx_decomp] at hsub; omega
    have hlo_le : 4 * (2 * ((if s.dir = 1 then s.h0 - dg else s.h0 + dg) * t +
        (if s.dir = 1 then t - 1 - u else u)) + s.fam % 2) +
        (if s.fam / 2 = 1 then 1 else 3) ≤ 8 * m := by
      have hexpH : (if s.dir = 1 then s.h0 - dg else s.h0 + dg) ≤ 23 := by
        rcases hdir with hd | hd
        · simp only [hd, show (0 : Nat) = 1 ↔ False by simp, ↓reduceIte] at hhb ⊢; omega
        · simp only [hd, ↓reduceIte] at hhb ⊢; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ hhb.2)
      have hch : (if s.dir = 1 then s.h0 - dg else s.h0 + dg) * t ≤ 23 * t := Nat.mul_le_mul_right t hexpH
      have hmod2 : s.fam % 2 ≤ 1 := by omega
      have hdiv2 : (if s.fam / 2 = 1 then 1 else 3) ≤ 3 := by split <;> omega
      have hu' : (if s.dir = 1 then t - 1 - u else u) < t := by split <;> omega
      dsimp only [m, t] at *; omega
    have hsub_c : s.dir = 1 →
        (((s.h0 + 1) * t - 1 - idx : Nat) : Int) = ((s.h0 : Int) + 1) * (t : Int) - 1 - (idx : Int) := by
      intro hd
      simp only [hd, ↓reduceIte] at hhb
      have h1 : s.len * t ≤ (s.h0 + 1) * t := Nat.mul_le_mul_right t (by omega)
      have h2 : idx + 1 ≤ (s.h0 + 1) * t := by dsimp only [s, t] at hhi h1 ⊢; omega
      have h3 : (((s.h0 + 1) * t : Nat) : Int) = ((s.h0 : Int) + 1) * (t : Int) := by
        simp only [Int.natCast_mul, Int.natCast_add]; rfl
      omega
    have hk_cast : ((384 : Nat) : Int) * (tParam n : Int) * (k : Int) =
        1536 * (s.g0 : Int) * (t : Int) * (t : Int) + 1536 * (t : Int) * (idx : Int) + 384 * (t : Int) * (s.tr : Int) := by
      dsimp only [k, t]; grind
    rcases hdir with hd | hd <;> rcases hori with ho | ho <;> rcases hab with ha | ha
    all_goals {
      have hlin_c := hlin_h
      have hlo_c := hlo_le
      dsimp only [s] at hd ho ha hlin_c hlo_c ⊢
      simp only [hd, ho, ha, ↓reduceIte, beq_self_eq_true,
        show ((0 : Nat) == 1) = false by rfl, Bool.false_eq_true,
        show (0 : Nat) = 1 ↔ False by simp] at hlin_c hlo_c ⊢
      rw [hlin_c] at hlo_c ⊢
      simp only [Int.natCast_add, Int.natCast_mul]
      try rw [Int.natCast_sub hlo_c]
      try simp only [Int.natCast_add, Int.natCast_mul]
      try rw [hsub_c hd]
      dsimp only [t, m] at *
      rw [hk_cast]
      have h36864 : ((36864 : Nat) : Int) = 36864 := rfl
      have h384 : ((384 : Nat) : Int) = 384 := rfl
      have h192 : ((192 : Nat) : Int) = 192 := rfl
      have h8 : ((8 : Nat) : Int) = 8 := rfl
      have h48 : ((48 : Nat) : Int) = 48 := rfl
      have h4 : ((4 : Nat) : Int) = 4 := rfl
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have h3 : ((3 : Nat) : Int) = 3 := rfl
      try rw [h36864]
      try rw [h384]
      try rw [h192]
      try rw [h8]
      try rw [h48]
      try rw [h4]
      try rw [h2]
      try rw [h1]
      try rw [h3]
      grind
    }

private theorem famOfId_grp_le2 (fid : Nat) (hf : fid < 21) : (famOfId fid).grp ≤ 2 := by
  have h : fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 ∨ fid = 4 ∨ fid = 5 ∨ fid = 6 ∨
           fid = 7 ∨ fid = 8 ∨ fid = 9 ∨ fid = 10 ∨ fid = 11 ∨ fid = 12 ∨ fid = 13 ∨
           fid = 14 ∨ fid = 15 ∨ fid = 16 ∨ fid = 17 ∨ fid = 18 ∨ fid = 19 ∨ fid = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem famOfId_pbase_grp_ge1 (fid : Nat) (hf : fid < 21) (hg : 1 ≤ (famOfId fid).grp) :
    96 ≤ (famOfId fid).pbase := by
  have h : fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 ∨ fid = 4 ∨ fid = 5 ∨ fid = 6 ∨
           fid = 7 ∨ fid = 8 ∨ fid = 9 ∨ fid = 10 ∨ fid = 11 ∨ fid = 12 ∨ fid = 13 ∨
           fid = 14 ∨ fid = 15 ∨ fid = 16 ∨ fid = 17 ∨ fid = 18 ∨ fid = 19 ∨ fid = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [famOfId] at hg ⊢ <;> omega

private theorem famOfId_pbase_grp_ge2 (fid : Nat) (hf : fid < 21) (hg : 2 ≤ (famOfId fid).grp) :
    192 ≤ (famOfId fid).pbase := by
  have h : fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 ∨ fid = 4 ∨ fid = 5 ∨ fid = 6 ∨
           fid = 7 ∨ fid = 8 ∨ fid = 9 ∨ fid = 10 ∨ fid = 11 ∨ fid = 12 ∨ fid = 13 ∨
           fid = 14 ∨ fid = 15 ∨ fid = 16 ∨ fid = 17 ∨ fid = 18 ∨ fid = 19 ∨ fid = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [famOfId] at hg ⊢ <;> omega

theorem famPos_lt_of_grp_lt (uid vid t i j : Nat)
    (hu : uid < 21) (hv : vid < 21)
    (hgrp : (famOfId uid).grp < (famOfId vid).grp)
    (hi : i < (famOfId uid).hiS * t) :
    famPos (famOfId uid) t i < famPos (famOfId vid) t j := by
  have hvle := famOfId_grp_le2 vid hv
  rcases Nat.lt_or_ge uid 4 with hu4 | hu4
  · have hcu : uid = 0 ∨ uid = 1 ∨ uid = 2 ∨ uid = 3 := by omega
    rcases hcu with rfl | rfl | rfl | rfl
    · have hg0 : (famOfId 0).grp = 0 := rfl
      have hhi0 : (famOfId 0).hiS = 48 := rfl
      have hpos0 : famPos (famOfId 0) t i = 2 * i := by simp only [famPos, famOfId]; omega
      have hp := famOfId_pbase_grp_ge1 vid hv (by rw [hg0] at hgrp; omega)
      have hmul : 96 * t ≤ (famOfId vid).pbase * t := Nat.mul_le_mul_right t hp
      rw [hhi0] at hi; rw [hpos0]; unfold famPos; omega
    · have hg1 : (famOfId 1).grp = 0 := rfl
      have hhi1 : (famOfId 1).hiS = 48 := rfl
      have hpos1 : famPos (famOfId 1) t i = 2 * i + 1 := by simp only [famPos, famOfId]; omega
      have hp := famOfId_pbase_grp_ge1 vid hv (by rw [hg1] at hgrp; omega)
      have hmul : 96 * t ≤ (famOfId vid).pbase * t := Nat.mul_le_mul_right t hp
      rw [hhi1] at hi; rw [hpos1]; unfold famPos; omega
    · have hg2 : (famOfId 2).grp = 1 := rfl
      have hhi2 : (famOfId 2).hiS = 48 := rfl
      have hpos2 : famPos (famOfId 2) t i = 96 * t + 2 * i := by simp only [famPos, famOfId]; omega
      have hp := famOfId_pbase_grp_ge2 vid hv (by rw [hg2] at hgrp; omega)
      have hmul : 192 * t ≤ (famOfId vid).pbase * t := Nat.mul_le_mul_right t hp
      rw [hhi2] at hi; rw [hpos2]; unfold famPos; omega
    · have hg3 : (famOfId 3).grp = 1 := rfl
      have hhi3 : (famOfId 3).hiS = 48 := rfl
      have hpos3 : famPos (famOfId 3) t i = 96 * t + 2 * i + 1 := rfl
      have hp := famOfId_pbase_grp_ge2 vid hv (by rw [hg3] at hgrp; omega)
      have hmul : 192 * t ≤ (famOfId vid).pbase * t := Nat.mul_le_mul_right t hp
      rw [hhi3] at hi; rw [hpos3]; unfold famPos; omega
  · have hge2 : 2 ≤ (famOfId uid).grp := by
      have h : uid = 4 ∨ uid = 5 ∨ uid = 6 ∨ uid = 7 ∨ uid = 8 ∨ uid = 9 ∨ uid = 10 ∨
               uid = 11 ∨ uid = 12 ∨ uid = 13 ∨ uid = 14 ∨ uid = 15 ∨ uid = 16 ∨
               uid = 17 ∨ uid = 18 ∨ uid = 19 ∨ uid = 20 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega

theorem famPos_lt_of_same_grp (uid vid t i j : Nat)
    (hu : uid < 21) (hv : vid < 21)
    (hgrp : (famOfId uid).grp = (famOfId vid).grp)
    (hstep : (famOfId uid).pbase * t + (famOfId uid).pslope * i + (famOfId uid).poff <
             (famOfId vid).pbase * t + (famOfId vid).pslope * j + (famOfId vid).poff) :
    famPos (famOfId uid) t i < famPos (famOfId vid) t j := by
  exact hstep

-- ============================================================================
-- SECTION 4: WITNESS SPECIFICATION & UNIVERSAL AFFINE SOUNDNESS
-- ============================================================================

structure WitnessSpec where
  uid   : Nat
  vid   : Nat
  delta : Int
  d2    : Nat
  d3    : Nat
  d5    : Nat
  m2    : Nat
  m3    : Nat
  m5    : Nat
  deriving Repr

def wAl (w : WitnessSpec) : Int := (famOfId w.vid).D / 192
def wBe (w : WitnessSpec) : Int := (famOfId w.uid).D / 192
def wGa (w : WitnessSpec) : Int := ((famOfId w.vid).A - (famOfId w.uid).A) / 192
def wdB (w : WitnessSpec) : Int := (famOfId w.vid).B - (famOfId w.uid).B
def wdC (w : WitnessSpec) : Int := (famOfId w.vid).C - (famOfId w.uid).C
def wEV (w : WitnessSpec) : Int := (famOfId w.vid).E
def wEU (w : WitnessSpec) : Int := (famOfId w.uid).E
def wDet (w : WitnessSpec) : Int := wBe w * wEV w - wAl w * wEU w
def wSgn (w : WitnessSpec) : Int := if 0 < wDet w then 1 else -1
def wAbsDet (w : WitnessSpec) : Int := wSgn w * wDet w

def wSlackI (w : WitnessSpec) : Int :=
  let BI := wSgn w * wAl w; let AI := -wSgn w * wEV w
  ((if BI != 0 then BI.natAbs else AI.natAbs) * 512 : Nat)

def wSlackJ (w : WitnessSpec) : Int :=
  let BJ := wSgn w * wBe w; let AJ := -wSgn w * wEU w
  ((if BJ != 0 then BJ.natAbs else AJ.natAbs) * 512 : Nat)

def wSlackP (w : WitnessSpec) : Int :=
  let u := famOfId w.uid; let v := famOfId w.vid
  let AP := (u.pslope : Int) * (-wSgn w * wEV w) - (v.pslope : Int) * (-wSgn w * wEU w)
  let BP := (u.pslope : Int) * (wSgn w * wAl w) - (v.pslope : Int) * (wSgn w * wBe w)
  ((if BP != 0 then BP.natAbs else AP.natAbs) * 512 : Nat)

def gridPairs (a b : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap fun i => (List.range b).map fun j => (i, j)

def wHitsModCore (al be ga db dc ev eu delta q0 r0 modD : Int) : Bool :=
  let qp0 := q0 - ga * 18 - delta
  let rp0 := r0 + (192 * delta - db) * 18 - dc
  ((al * rp0 - ev * qp0) % modD == 0) &&
  ((be * rp0 - eu * qp0) % modD == 0)

def wHitsMod (w : WitnessSpec) (q0 r0 : Int) (modD : Int) : Bool :=
  wHitsModCore (wAl w) (wBe w) (wGa w) (wdB w) (wdC w) (wEV w) (wEU w) w.delta q0 r0 modD

def wStructOk (w : WitnessSpec) : Bool :=
  let u := famOfId w.uid; let v := famOfId w.vid
  (w.uid < 21) && (w.vid < 21) && (wDet w != 0) && (0 < wAbsDet w) &&
  (192 * wAl w == v.D) && (192 * wBe w == u.D) && (192 * wGa w == v.A - u.A)

def wModOk (w : WitnessSpec) : Bool :=
  (w.d2 * w.d3 * w.d5 == (wAbsDet w).natAbs) &&
  (w.d2 == 4 || w.d2 == 8 || w.d2 == 16 || w.d2 == 128) &&
  (w.d3 == 1 || w.d3 == 3) && (w.d5 == 1 || w.d5 == 5) &&
  !(w.d3 == 3 && w.d5 == 5) &&
  (if w.d2 == 128 then (wAl w % 8 == 0 && wBe w % 8 == 0 && wEV w % 8 == 0 && wEU w % 8 == 0) else true)

def toMod (x : Int) (m : Nat) : Nat := (x % (m : Int)).toNat

def wHitsModNat (a1 b1 c1 a2 b2 c2 m q0 r0 : Nat) : Bool :=
  ((a1 * r0 + b1 * q0 + c1) % m == 0) &&
  ((a2 * r0 + b2 * q0 + c2) % m == 0)

def wMasksOk (w : WitnessSpec) : Bool :=
  let al := wAl w; let be := wBe w; let ga := wGa w
  let db := wdB w; let dc := wdC w; let ev := wEV w; let eu := wEU w
  let dl := w.delta
  let cI : Int := al * ((192 * dl - db) * 18 - dc) + ev * (ga * 18 + dl)
  let cJ : Int := be * ((192 * dl - db) * 18 - dc) + eu * (ga * 18 + dl)
  let d2 := w.d2
  let a1_2 := toMod al d2; let b1_2 := toMod (-ev) d2; let c1_2 := toMod cI d2
  let a2_2 := toMod be d2; let b2_2 := toMod (-eu) d2; let c2_2 := toMod cJ d2
  let a1_3 := toMod al 3; let b1_3 := toMod (-ev) 3; let c1_3 := toMod cI 3
  let a2_3 := toMod be 3; let b2_3 := toMod (-eu) 3; let c2_3 := toMod cJ 3
  let a1_5 := toMod al 5; let b1_5 := toMod (-ev) 5; let c1_5 := toMod cI 5
  let a2_5 := toMod be 5; let b2_5 := toMod (-eu) 5; let c2_5 := toMod cJ 5
  ((gridPairs 16 16).all fun p => (((w.m2 >>> (16 * p.1 + p.2)) &&& 1) == 1) == wHitsModNat a1_2 b1_2 c1_2 a2_2 b2_2 c2_2 d2 p.1 p.2) &&
  ((gridPairs 3 3).all fun p => (((w.m3 >>> (3 * p.1 + p.2)) &&& 1) == 1) == (if w.d3 == 3 then wHitsModNat a1_3 b1_3 c1_3 a2_3 b2_3 c2_3 3 p.1 p.2 else true)) &&
  ((gridPairs 5 5).all fun p => (((w.m5 >>> (5 * p.1 + p.2)) &&& 1) == 1) == (if w.d5 == 5 then wHitsModNat a1_5 b1_5 c1_5 a2_5 b2_5 c2_5 5 p.1 p.2 else true))

def wSlackOk (w : WitnessSpec) : Bool :=
  let u := famOfId w.uid; let v := famOfId w.vid
  let offI : Int := ((-wAl w * wdC w + wEV w * w.delta).natAbs : Nat)
  let offJ : Int := ((-wBe w * wdC w + wEU w * w.delta).natAbs : Nat)
  let posOk :=
    if u.grp == v.grp then
      let offP : Int :=
        (((u.pslope : Int) * wSgn w * (-wAl w * wdC w + wEV w * w.delta) -
          (v.pslope : Int) * wSgn w * (-wBe w * wdC w + wEU w * w.delta)).natAbs : Nat) +
        wAbsDet w * ((u.poff + v.poff + 1 : Nat) : Int)
      offP <= wSlackP w
    else u.grp < v.grp
  (offI + wAbsDet w <= wSlackI w) && (offJ + wAbsDet w <= wSlackJ w) && posOk

def witnessWellFormed (w : WitnessSpec) : Bool :=
  wStructOk w && wModOk w && wSlackOk w && wMasksOk w

def wMacroI (w : WitnessSpec) (t : Nat) (q r : Int) : Int :=
  let tt : Int := t
  wSgn w * (wAl w * (r + (192 * w.delta - wdB w) * tt) - wEV w * (q - wGa w * tt))

def wMacroJ (w : WitnessSpec) (t : Nat) (q r : Int) : Int :=
  let tt : Int := t
  wSgn w * (wBe w * (r + (192 * w.delta - wdB w) * tt) - wEU w * (q - wGa w * tt))

def wCornerOkCore (u v : FamSpec) (sgn ad al be ga db ev eu delta X Y : Int) : Bool :=
  let mI := sgn * (al * (Y + (192 * delta - db) * 45) - ev * (X - ga * 45))
  let mJ := sgn * (be * (Y + (192 * delta - db) * 45) - eu * (X - ga * 45))
  let okI := ((45 * (u.loS : Int)) * ad <= mI) && (mI <= (45 * (u.hiS : Int)) * ad)
  let okJ := ((45 * (v.loS : Int)) * ad <= mJ) && (mJ <= (45 * (v.hiS : Int)) * ad)
  let okP :=
    if u.grp == v.grp then
      (45 * ((u.pbase : Int) - (v.pbase : Int))) * ad + (u.pslope : Int) * mI <= (v.pslope : Int) * mJ
    else true
  okI && okJ && okP

def wCornerOk4 (w : WitnessSpec) (x0 y0l y0h x1 y1l y1h : Int) : Bool :=
  let u := famOfId w.uid
  let v := famOfId w.vid
  let al := v.D / 192
  let be := u.D / 192
  let ga := (v.A - u.A) / 192
  let db := v.B - u.B
  let ev := v.E
  let eu := u.E
  let det := be * ev - al * eu
  let sgn := if 0 < det then (1 : Int) else -1
  let ad := sgn * det
  let dl := w.delta
  let aI := sgn * al
  let bI := sgn * ev
  let cI := sgn * (al * ((192 * dl - db) * 45) + ev * (ga * 45))
  let aJ := sgn * be
  let bJ := sgn * eu
  let cJ := sgn * (be * ((192 * dl - db) * 45) + eu * (ga * 45))
  let loI := (45 * (u.loS : Int)) * ad
  let hiI := (45 * (u.hiS : Int)) * ad
  let loJ := (45 * (v.loS : Int)) * ad
  let hiJ := (45 * (v.hiS : Int)) * ad
  let sameG := u.grp == v.grp
  let cP := (45 * ((u.pbase : Int) - (v.pbase : Int))) * ad
  let usl := (u.pslope : Int)
  let vsl := (v.pslope : Int)
  let bx0I := bI * x0 - cI
  let bx1I := bI * x1 - cI
  let bx0J := bJ * x0 - cJ
  let bx1J := bJ * x1 - cJ
  let chk := fun mI mJ =>
    (loI <= mI) && (mI <= hiI) && (loJ <= mJ) && (mJ <= hiJ) &&
    (if sameG then cP + usl * mI <= vsl * mJ else true)
  chk (aI * y0l - bx0I) (aJ * y0l - bx0J) &&
  chk (aI * y0h - bx0I) (aJ * y0h - bx0J) &&
  chk (aI * y1l - bx1I) (aJ * y1l - bx1J) &&
  chk (aI * y1h - bx1I) (aJ * y1h - bx1J)


structure WGeom where
  aI    : Int
  bI    : Int
  cI    : Int
  aJ    : Int
  bJ    : Int
  cJ    : Int
  loI   : Int
  hiI   : Int
  loJ   : Int
  hiJ   : Int
  sameG : Bool
  cP    : Int
  usl   : Int
  vsl   : Int
  deriving Repr

def wGeomEq (a b : WGeom) : Bool :=
  (a.aI == b.aI) && (a.bI == b.bI) && (a.cI == b.cI) &&
  (a.aJ == b.aJ) && (a.bJ == b.bJ) && (a.cJ == b.cJ) &&
  (a.loI == b.loI) && (a.hiI == b.hiI) && (a.loJ == b.loJ) && (a.hiJ == b.hiJ) &&
  (a.sameG == b.sameG) && (a.cP == b.cP) && (a.usl == b.usl) && (a.vsl == b.vsl)

private theorem wGeomEq_sound (a b : WGeom) (h : wGeomEq a b = true) : a = b := by
  cases a; cases b
  unfold wGeomEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14; rfl

def wToGeom (w : WitnessSpec) : WGeom :=
  let u := famOfId w.uid
  let v := famOfId w.vid
  let al := v.D / 192
  let be := u.D / 192
  let ga := (v.A - u.A) / 192
  let db := v.B - u.B
  let ev := v.E
  let eu := u.E
  let det := be * ev - al * eu
  let sgn := if 0 < det then (1 : Int) else -1
  let ad := sgn * det
  let dl := w.delta
  ⟨sgn * al, sgn * ev, sgn * (al * ((192 * dl - db) * 45) + ev * (ga * 45)),
   sgn * be, sgn * eu, sgn * (be * ((192 * dl - db) * 45) + eu * (ga * 45)),
   (45 * (u.loS : Int)) * ad, (45 * (u.hiS : Int)) * ad,
   (45 * (v.loS : Int)) * ad, (45 * (v.hiS : Int)) * ad,
   u.grp == v.grp, (45 * ((u.pbase : Int) - (v.pbase : Int))) * ad, (u.pslope : Int), (v.pslope : Int)⟩

def geomCornerOk4 (g : WGeom) (x0 y0l y0h x1 y1l y1h : Int) : Bool :=
  let bx0I := g.bI * x0 - g.cI
  let bx1I := g.bI * x1 - g.cI
  let bx0J := g.bJ * x0 - g.cJ
  let bx1J := g.bJ * x1 - g.cJ
  let chk := fun mI mJ =>
    (g.loI <= mI) && (mI <= g.hiI) && (g.loJ <= mJ) && (mJ <= g.hiJ) &&
    (if g.sameG then g.cP + g.usl * mI <= g.vsl * mJ else true)
  chk (g.aI * y0l - bx0I) (g.aJ * y0l - bx0J) &&
  (y0l == y0h || chk (g.aI * y0h - bx0I) (g.aJ * y0h - bx0J)) &&
  chk (g.aI * y1l - bx1I) (g.aJ * y1l - bx1J) &&
  (y1l == y1h || chk (g.aI * y1h - bx1I) (g.aJ * y1h - bx1J))

private theorem geomCornerOk4_sound (w : WitnessSpec) (x0 y0l y0h x1 y1l y1h : Int)
    (h : geomCornerOk4 (wToGeom w) x0 y0l y0h x1 y1l y1h = true) :
    wCornerOk4 w x0 y0l y0h x1 y1l y1h = true := by
  unfold geomCornerOk4 wToGeom at h; unfold wCornerOk4
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, ?_⟩
  · rcases h.1.1.2 with heq | hok
    · rw [← heq]; exact h.1.1.1
    · exact hok
  · rcases h.2 with heq | hok
    · rw [← heq]; exact h.1.2
    · exact hok

def wCornerOk (w : WitnessSpec) (X Y : Int) : Bool :=
  let u := famOfId w.uid
  let v := famOfId w.vid
  let ad := wAbsDet w
  let mI := wMacroI w 45 X Y
  let mJ := wMacroJ w 45 X Y
  let okI := ((45 * (u.loS : Int)) * ad <= mI) && (mI <= (45 * (u.hiS : Int)) * ad)
  let okJ := ((45 * (v.loS : Int)) * ad <= mJ) && (mJ <= (45 * (v.hiS : Int)) * ad)
  let okP :=
    if u.grp == v.grp then
      (45 * ((u.pbase : Int) - (v.pbase : Int))) * ad + (u.pslope : Int) * mI <= (v.pslope : Int) * mJ
    else true
  okI && okJ && okP

private theorem int_mul_emod_zero (k d : Int) : (d * k) % d = 0 := by
  rw [Int.mul_comm]; exact Int.mul_emod_left k d

private theorem linear_mod_congr (a b r1 r2 q1 q2 d : Int)
    (hr : (r1 - r2) % d = 0) (hq : (q1 - q2) % d = 0)
    (h2 : (a * r2 - b * q2) % d = 0) :
    (a * r1 - b * q1) % d = 0 := by
  have hrk : d * ((r1 - r2) / d) = r1 - r2 := by have := Int.mul_ediv_add_emod (r1 - r2) d; omega
  have hqk : d * ((q1 - q2) / d) = q1 - q2 := by have := Int.mul_ediv_add_emod (q1 - q2) d; omega
  have h2k : d * ((a * r2 - b * q2) / d) = a * r2 - b * q2 := by have := Int.mul_ediv_add_emod (a * r2 - b * q2) d; omega
  have hexp : a * r1 - b * q1 =
      d * ((a * r2 - b * q2) / d + a * ((r1 - r2) / d) - b * ((q1 - q2) / d)) := by grind
  rw [hexp]; exact int_mul_emod_zero _ d

private theorem linear_mod_128 (a b r1 r2 q1 q2 : Int)
    (ha : a % 8 = 0) (hb : b % 8 = 0)
    (hr : (r1 - r2) % 16 = 0) (hq : (q1 - q2) % 16 = 0)
    (h2 : (a * r2 - b * q2) % 128 = 0) :
    (a * r1 - b * q1) % 128 = 0 := by
  have hak : 8 * (a / 8) = a := by have := Int.mul_ediv_add_emod a 8; omega
  have hbk : 8 * (b / 8) = b := by have := Int.mul_ediv_add_emod b 8; omega
  have hrk : 16 * ((r1 - r2) / 16) = r1 - r2 := by have := Int.mul_ediv_add_emod (r1 - r2) 16; omega
  have hqk : 16 * ((q1 - q2) / 16) = q1 - q2 := by have := Int.mul_ediv_add_emod (q1 - q2) 16; omega
  have h2k : 128 * ((a * r2 - b * q2) / 128) = a * r2 - b * q2 := by
    have := Int.mul_ediv_add_emod (a * r2 - b * q2) 128; omega
  have hexp : a * r1 - b * q1 =
      128 * ((a * r2 - b * q2) / 128 + (a / 8) * ((r1 - r2) / 16) - (b / 8) * ((q1 - q2) / 16)) := by
    grind
  rw [hexp]; exact int_mul_emod_zero _ 128

private theorem diff_mod_of_m240 (x c k : Int) (w : Nat) (d : Int)
    (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 8 ∨ d = 16) (hx : (x - c) % d = 0) :
    ((x + k * (240 * (w : Int))) - c) % d = 0 := by
  have hm : (240 * (w : Int)) % d = 0 := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hxk : d * ((x - c) / d) = x - c := by have := Int.mul_ediv_add_emod (x - c) d; omega
  have hmk : d * ((240 * (w : Int)) / d) = 240 * (w : Int) := by
    have := Int.mul_ediv_add_emod (240 * (w : Int)) d; omega
  have hexp : (x + k * (240 * (w : Int))) - c =
      d * ((x - c) / d + k * ((240 * (w : Int)) / d)) := by grind
  rw [hexp]; exact int_mul_emod_zero _ d

private theorem dvd_mul_235 (x : Int) (d2 d3 d5 : Nat)
    (hd2 : d2 = 4 ∨ d2 = 8 ∨ d2 = 16 ∨ d2 = 128)
    (hd3 : d3 = 1 ∨ d3 = 3) (hd5 : d5 = 1 ∨ d5 = 5)
    (h2 : x % (d2 : Int) = 0) (h3 : x % (d3 : Int) = 0) (h5 : x % (d5 : Int) = 0) :
    x % ((d2 * d3 * d5 : Nat) : Int) = 0 := by
  rcases hd2 with rfl | rfl | rfl | rfl <;>
  rcases hd3 with rfl | rfl <;>
  rcases hd5 with rfl | rfl <;> omega

private theorem witness_div_ok (w : WitnessSpec) (n q r : Nat) (hn : 6912 ≤ n)
    (hmod : wModOk w = true) (hadpos : 0 < wAbsDet w)
    (hc2 : wHitsMod w ((q % 16 : Nat) : Int) ((r % 16 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true) :
    let t : Int := tParam n
    let qp : Int := (q : Int) - wGa w * t - w.delta
    let rp : Int := (r : Int) + (192 * w.delta - wdB w) * t - wdC w
    (wAl w * rp - wEV w * qp) % wAbsDet w = 0 ∧
    (wBe w * rp - wEU w * qp) % wAbsDet w = 0 := by
  dsimp only
  unfold wModOk at hmod
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hmod
  rcases hmod with ⟨⟨⟨⟨⟨hdprod, hd2c⟩, hd3c⟩, hd5c⟩, _⟩, hd128⟩
  let wN := (n - 6912) / 92160
  have ht_eq : (tParam n : Int) = 240 * (wN : Int) + 18 := by
    unfold tParam
    have h1 : ¬ n < 6912 := by omega
    simp only [h1, ↓reduceIte]; dsimp only [wN]; omega
  let t : Int := tParam n
  let qp : Int := (q : Int) - wGa w * t - w.delta
  let rp : Int := (r : Int) + (192 * w.delta - wdB w) * t - wdC w
  have hmod2 : (wAl w * rp - wEV w * qp) % (w.d2 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d2 : Int) = 0 := by
    unfold wHitsMod wHitsModCore at hc2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
    have hq_exp : ∀ d : Int, (d = 4 ∨ d = 8 ∨ d = 16) →
        (qp - (((q % 16 : Nat) : Int) - wGa w * 18 - w.delta)) % d = 0 := by
      intro d hd
      have : qp - (((q % 16 : Nat) : Int) - wGa w * 18 - w.delta) =
          (((q : Int) - wGa w * 18 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
          (((q % 16 : Nat) : Int) - wGa w * 18 - w.delta) := by
        dsimp only [qp, t]; rw [ht_eq]; grind
      rw [this]
      exact diff_mod_of_m240 _ _ (-wGa w) wN d (by rcases hd with rfl | rfl | rfl <;> omega) (by
        rcases hd with rfl | rfl | rfl <;> omega)
    have hr_exp : ∀ d : Int, (d = 4 ∨ d = 8 ∨ d = 16) →
        (rp - (((r % 16 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w)) % d = 0 := by
      intro d hd
      have : rp - (((r % 16 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) =
          (((r : Int) + (192 * w.delta - wdB w) * 18 - wdC w) + (192 * w.delta - wdB w) * (240 * (wN : Int))) -
          (((r % 16 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) := by
        dsimp only [rp, t]; rw [ht_eq]; grind
      rw [this]
      exact diff_mod_of_m240 _ _ (192 * w.delta - wdB w) wN d (by rcases hd with rfl | rfl | rfl <;> omega) (by
        rcases hd with rfl | rfl | rfl <;> omega)
    rcases hd2c with ((h2 | h2) | h2) | h2
    · rw [h2] at hc2 ⊢
      exact ⟨linear_mod_congr _ _ _ _ _ _ 4 (hr_exp 4 (Or.inl rfl)) (hq_exp 4 (Or.inl rfl)) hc2.1,
             linear_mod_congr _ _ _ _ _ _ 4 (hr_exp 4 (Or.inl rfl)) (hq_exp 4 (Or.inl rfl)) hc2.2⟩
    · rw [h2] at hc2 ⊢
      exact ⟨linear_mod_congr _ _ _ _ _ _ 8 (hr_exp 8 (Or.inr (Or.inl rfl))) (hq_exp 8 (Or.inr (Or.inl rfl))) hc2.1,
             linear_mod_congr _ _ _ _ _ _ 8 (hr_exp 8 (Or.inr (Or.inl rfl))) (hq_exp 8 (Or.inr (Or.inl rfl))) hc2.2⟩
    · rw [h2] at hc2 ⊢
      exact ⟨linear_mod_congr _ _ _ _ _ _ 16 (hr_exp 16 (Or.inr (Or.inr rfl))) (hq_exp 16 (Or.inr (Or.inr rfl))) hc2.1,
             linear_mod_congr _ _ _ _ _ _ 16 (hr_exp 16 (Or.inr (Or.inr rfl))) (hq_exp 16 (Or.inr (Or.inr rfl))) hc2.2⟩
    · rw [h2] at hc2 hd128 ⊢
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hd128
      rcases hd128 with ⟨⟨⟨hal8, hbe8⟩, hEV8⟩, hEU8⟩
      exact ⟨linear_mod_128 _ _ _ _ _ _ hal8 hEV8 (hr_exp 16 (Or.inr (Or.inr rfl))) (hq_exp 16 (Or.inr (Or.inr rfl))) hc2.1,
             linear_mod_128 _ _ _ _ _ _ hbe8 hEU8 (hr_exp 16 (Or.inr (Or.inr rfl))) (hq_exp 16 (Or.inr (Or.inr rfl))) hc2.2⟩
  have hmod3 : (wAl w * rp - wEV w * qp) % (w.d3 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d3 : Int) = 0 := by
    unfold wHitsMod wHitsModCore at hc3; simp only [Bool.and_eq_true, beq_iff_eq] at hc3
    rcases hd3c with h3 | h3
    · rw [h3]; simp
    · rw [h3] at hc3 ⊢
      have hq3 : (qp - (((q % 3 : Nat) : Int) - wGa w * 18 - w.delta)) % 3 = 0 := by
        have : qp - (((q % 3 : Nat) : Int) - wGa w * 18 - w.delta) =
            (((q : Int) - wGa w * 18 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
            (((q % 3 : Nat) : Int) - wGa w * 18 - w.delta) := by dsimp only [qp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (-wGa w) wN 3 (Or.inl rfl) (by omega)
      have hr3 : (rp - (((r % 3 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w)) % 3 = 0 := by
        have : rp - (((r % 3 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) =
            (((r : Int) + (192 * w.delta - wdB w) * 18 - wdC w) + (192 * w.delta - wdB w) * (240 * (wN : Int))) -
            (((r % 3 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) := by dsimp only [rp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (192 * w.delta - wdB w) wN 3 (Or.inl rfl) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.1, linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.2⟩
  have hmod5 : (wAl w * rp - wEV w * qp) % (w.d5 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d5 : Int) = 0 := by
    unfold wHitsMod wHitsModCore at hc5; simp only [Bool.and_eq_true, beq_iff_eq] at hc5
    rcases hd5c with h5 | h5
    · rw [h5]; simp
    · rw [h5] at hc5 ⊢
      have hq5 : (qp - (((q % 5 : Nat) : Int) - wGa w * 18 - w.delta)) % 5 = 0 := by
        have : qp - (((q % 5 : Nat) : Int) - wGa w * 18 - w.delta) =
            (((q : Int) - wGa w * 18 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
            (((q % 5 : Nat) : Int) - wGa w * 18 - w.delta) := by dsimp only [qp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (-wGa w) wN 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
      have hr5 : (rp - (((r % 5 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w)) % 5 = 0 := by
        have : rp - (((r % 5 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) =
            (((r : Int) + (192 * w.delta - wdB w) * 18 - wdC w) + (192 * w.delta - wdB w) * (240 * (wN : Int))) -
            (((r % 5 : Nat) : Int) + (192 * w.delta - wdB w) * 18 - wdC w) := by dsimp only [rp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (192 * w.delta - wdB w) wN 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 5 hr5 hq5 hc5.1, linear_mod_congr _ _ _ _ _ _ 5 hr5 hq5 hc5.2⟩
  have hd2c' : w.d2 = 4 ∨ w.d2 = 8 ∨ w.d2 = 16 ∨ w.d2 = 128 := by
    rcases hd2c with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have had_eq : ((w.d2 * w.d3 * w.d5 : Nat) : Int) = wAbsDet w := by omega
  constructor
  · rw [← had_eq]; exact dvd_mul_235 _ w.d2 w.d3 w.d5 hd2c' hd3c hd5c hmod2.1 hmod3.1 hmod5.1
  · rw [← had_eq]; exact dvd_mul_235 _ w.d2 w.d3 w.d5 hd2c' hd3c hd5c hmod2.2 hmod3.2 hmod5.2

private theorem fam_diff_alg
    (tt qq rr ii jj AU BU CU DU EU AV BV CV DV EV al be ga dl : Int)
    (hal : 192 * al = DV) (hbe : 192 * be = DU) (hga : 192 * ga = AV - AU)
    (hqp : al * jj - be * ii = qq - ga * tt - dl)
    (hrp : EV * jj - EU * ii = rr + (192 * dl - (BV - BU)) * tt - (CV - CU)) :
    (AV * tt * tt + BV * tt + CV + (DV * tt + EV) * jj) -
    (AU * tt * tt + BU * tt + CU + (DU * tt + EU) * ii) =
    192 * tt * qq + rr := by
  grind

theorem witness_achieves_sum (w : WitnessSpec) (n q r : Nat) (hn : 6912 ≤ n)
    (hwf : witnessWellFormed w = true)
    (hc2 : wHitsMod w ((q % 16 : Nat) : Int) ((r % 16 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true)
    (hIlo : (((famOfId w.uid).loS * tParam n : Nat) : Int) * wAbsDet w + wSlackI w ≤ wMacroI w (tParam n) q r)
    (hIhi : wMacroI w (tParam n) q r + wSlackI w ≤ (((famOfId w.uid).hiS * tParam n : Nat) : Int) * wAbsDet w)
    (hJlo : (((famOfId w.vid).loS * tParam n : Nat) : Int) * wAbsDet w + wSlackJ w ≤ wMacroJ w (tParam n) q r)
    (hJhi : wMacroJ w (tParam n) q r + wSlackJ w ≤ (((famOfId w.vid).hiS * tParam n : Nat) : Int) * wAbsDet w)
    (hPos : (famOfId w.uid).grp = (famOfId w.vid).grp →
            (((famOfId w.uid).pbase : Int) - ((famOfId w.vid).pbase : Int)) * (tParam n : Int) * wAbsDet w +
            ((famOfId w.uid).pslope : Int) * wMacroI w (tParam n) q r + wSlackP w ≤
            ((famOfId w.vid).pslope : Int) * wMacroJ w (tParam n) q r) :
    IsConsecSum n (piT4G24 n) (192 * tParam n * q + r) := by
  unfold witnessWellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨hstr, hmod⟩, hslk⟩, _⟩
  unfold wStructOk at hstr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstr
  rcases hstr with ⟨⟨⟨⟨⟨⟨huid, hvid⟩, hdet0⟩, hadpos⟩, hal192⟩, hbe192⟩, hga192⟩
  unfold wSlackOk at hslk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hslk
  rcases hslk with ⟨⟨hokI, hokJ⟩, hposOk⟩
  let t := tParam n
  let tt : Int := t
  let qp : Int := (q : Int) - wGa w * tt - w.delta
  let rp : Int := (r : Int) + (192 * w.delta - wdB w) * tt - wdC w
  let numI : Int := wAl w * rp - wEV w * qp
  let numJ : Int := wBe w * rp - wEU w * qp
  have hdiv := witness_div_ok w n q r hn hmod hadpos hc2 hc3 hc5
  dsimp only at hdiv
  have hdiv1 : numI % wAbsDet w = 0 := hdiv.1
  have hdiv2 : numJ % wAbsDet w = 0 := hdiv.2
  let sNumI : Int := wSgn w * numI
  let sNumJ : Int := wSgn w * numJ
  have hI_eq_macro : sNumI = wMacroI w t q r + wSgn w * (-wAl w * wdC w + wEV w * w.delta) := by
    simp only [sNumI, numI, rp, qp, wMacroI, tt, t]; grind
  have hJ_eq_macro : sNumJ = wMacroJ w t q r + wSgn w * (-wBe w * wdC w + wEU w * w.delta) := by
    simp only [sNumJ, numJ, rp, qp, wMacroJ, tt, t]; grind
  have hsgn_abs : wSgn w = 1 ∨ wSgn w = -1 := by
    unfold wSgn; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsI_dvd : sNumI % wAbsDet w = 0 := by
    rcases hsgn_abs with h1 | h1 <;> simp only [sNumI, h1]
    · simpa using hdiv1
    · have hk : wAbsDet w * (numI / wAbsDet w) = numI := by have := Int.mul_ediv_add_emod numI (wAbsDet w); omega
      have : (-1 : Int) * numI = wAbsDet w * (-(numI / wAbsDet w)) := by grind
      rw [this]; exact int_mul_emod_zero _ _
  have hsJ_dvd : sNumJ % wAbsDet w = 0 := by
    rcases hsgn_abs with h1 | h1 <;> simp only [sNumJ, h1]
    · simpa using hdiv2
    · have hk : wAbsDet w * (numJ / wAbsDet w) = numJ := by have := Int.mul_ediv_add_emod numJ (wAbsDet w); omega
      have : (-1 : Int) * numJ = wAbsDet w * (-(numJ / wAbsDet w)) := by grind
      rw [this]; exact int_mul_emod_zero _ _
  have hI_bounds : (((famOfId w.uid).loS * t : Nat) : Int) * wAbsDet w ≤ sNumI ∧
                   sNumI + wAbsDet w ≤ (((famOfId w.uid).hiS * t : Nat) : Int) * wAbsDet w := by
    dsimp only [t] at hI_eq_macro ⊢
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hI_eq_macro <;> omega
  have hJ_bounds : (((famOfId w.vid).loS * t : Nat) : Int) * wAbsDet w ≤ sNumJ ∧
                   sNumJ + wAbsDet w ≤ (((famOfId w.vid).hiS * t : Nat) : Int) * wAbsDet w := by
    dsimp only [t] at hJ_eq_macro ⊢
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hJ_eq_macro <;> omega
  let iInt : Int := sNumI / wAbsDet w
  let jInt : Int := sNumJ / wAbsDet w
  have hi_mul : wAbsDet w * iInt = sNumI := by dsimp only [iInt]; have := Int.mul_ediv_add_emod sNumI (wAbsDet w); omega
  have hj_mul : wAbsDet w * jInt = sNumJ := by dsimp only [jInt]; have := Int.mul_ediv_add_emod sNumJ (wAbsDet w); omega
  have hi_lo : (((famOfId w.uid).loS * t : Nat) : Int) ≤ iInt := by
    by_cases h : (((famOfId w.uid).loS * t : Nat) : Int) ≤ iInt
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : iInt + 1 ≤ (((famOfId w.uid).loS * t : Nat) : Int)) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hi_hi : iInt < (((famOfId w.uid).hiS * t : Nat) : Int) := by
    by_cases h : iInt < (((famOfId w.uid).hiS * t : Nat) : Int)
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : (((famOfId w.uid).hiS * t : Nat) : Int) ≤ iInt) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hj_lo : (((famOfId w.vid).loS * t : Nat) : Int) ≤ jInt := by
    by_cases h : (((famOfId w.vid).loS * t : Nat) : Int) ≤ jInt
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : jInt + 1 ≤ (((famOfId w.vid).loS * t : Nat) : Int)) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hj_hi : jInt < (((famOfId w.vid).hiS * t : Nat) : Int) := by
    by_cases h : jInt < (((famOfId w.vid).hiS * t : Nat) : Int)
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : (((famOfId w.vid).hiS * t : Nat) : Int) ≤ jInt) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  let i : Nat := iInt.toNat
  let j : Nat := jInt.toNat
  have hi_cast : (i : Int) = iInt := by dsimp only [i]; omega
  have hj_cast : (j : Int) = jInt := by dsimp only [j]; omega
  have hdet_i : wDet w * (i : Int) = numI := by
    rw [hi_cast]
    have hmul : wSgn w * (wDet w * iInt) = wSgn w * numI := by
      have : wSgn w * (wDet w * iInt) = wAbsDet w * iInt := by unfold wAbsDet; grind
      rw [this, hi_mul]
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hmul <;> omega
  have hdet_j : wDet w * (j : Int) = numJ := by
    rw [hj_cast]
    have hmul : wSgn w * (wDet w * jInt) = wSgn w * numJ := by
      have : wSgn w * (wDet w * jInt) = wAbsDet w * jInt := by unfold wAbsDet; grind
      rw [this, hj_mul]
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hmul <;> omega
  have heq_qp : wAl w * (j : Int) - wBe w * (i : Int) = qp := by
    have h0 : wDet w * (wAl w * (j : Int) - wBe w * (i : Int) - qp) = 0 := by
      have h1 : wDet w * (wAl w * (j : Int) - wBe w * (i : Int) - qp) =
                wAl w * (wDet w * (j : Int)) - wBe w * (wDet w * (i : Int)) - wDet w * qp := by grind
      rw [h1, hdet_i, hdet_j]; simp only [numI, numJ, wDet]; grind
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact absurd h hdet0
    · omega
  have heq_rp : wEV w * (j : Int) - wEU w * (i : Int) = rp := by
    have h0 : wDet w * (wEV w * (j : Int) - wEU w * (i : Int) - rp) = 0 := by
      have h1 : wDet w * (wEV w * (j : Int) - wEU w * (i : Int) - rp) =
                wEV w * (wDet w * (j : Int)) - wEU w * (wDet w * (i : Int)) - wDet w * rp := by grind
      rw [h1, hdet_i, hdet_j]; simp only [numI, numJ, wDet]; grind
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact absurd h hdet0
    · omega
  have hUeval := fam_eval w.uid n i huid (by dsimp only [t] at hi_lo; omega) (by dsimp only [t] at hi_hi; omega)
  have hVeval := fam_eval w.vid n j hvid (by dsimp only [t] at hj_lo; omega) (by dsimp only [t] at hj_hi; omega)
  have hPosLt : famPos (famOfId w.uid) t i < famPos (famOfId w.vid) t j := by
    by_cases hsg : (famOfId w.uid).grp = (famOfId w.vid).grp
    · refine famPos_lt_of_same_grp w.uid w.vid t i j huid hvid hsg ?_
      simp only [hsg, beq_self_eq_true, ↓reduceIte] at hposOk
      have hPmacro := hPos hsg
      have hPstep : (((famOfId w.uid).pbase : Int) - ((famOfId w.vid).pbase : Int)) * tt * wAbsDet w +
                    ((famOfId w.uid).pslope : Int) * sNumI +
                    (((famOfId w.uid).poff : Int) + 1) * wAbsDet w ≤
                    ((famOfId w.vid).pslope : Int) * sNumJ +
                    ((famOfId w.vid).poff : Int) * wAbsDet w := by
        have h1 : ((famOfId w.uid).pslope : Int) * sNumI - ((famOfId w.vid).pslope : Int) * sNumJ =
            (((famOfId w.uid).pslope : Int) * wMacroI w t q r -
             ((famOfId w.vid).pslope : Int) * wMacroJ w t q r) +
            (((famOfId w.uid).pslope : Int) * wSgn w * (-wAl w * wdC w + wEV w * w.delta) -
             ((famOfId w.vid).pslope : Int) * wSgn w * (-wBe w * wdC w + wEU w * w.delta)) := by
          rw [hI_eq_macro, hJ_eq_macro]; grind
        have hpo : (((famOfId w.uid).poff : Int) + 1) * wAbsDet w - ((famOfId w.vid).poff : Int) * wAbsDet w ≤
                   wAbsDet w * (((famOfId w.uid).poff + (famOfId w.vid).poff + 1 : Nat) : Int) := by
          have hle := Int.mul_le_mul_of_nonneg_left
            (by omega : ((famOfId w.uid).poff : Int) + 1 - ((famOfId w.vid).poff : Int) ≤
                        (((famOfId w.uid).poff + (famOfId w.vid).poff + 1 : Nat) : Int))
            (by omega : (0 : Int) ≤ wAbsDet w)
          have hl : (((famOfId w.uid).poff : Int) + 1) * wAbsDet w - ((famOfId w.vid).poff : Int) * wAbsDet w =
                    wAbsDet w * (((famOfId w.uid).poff : Int) + 1 - ((famOfId w.vid).poff : Int)) := by grind
          omega
        dsimp only [t, tt] at hPmacro h1 ⊢
        omega
      have hmulP : wAbsDet w * (((famOfId w.uid).pbase * t + (famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int) ≤
                   wAbsDet w * (((famOfId w.vid).pbase * t + (famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) := by
        have hl : wAbsDet w * (((famOfId w.uid).pbase * t + (famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int) =
                  ((famOfId w.uid).pbase : Int) * tt * wAbsDet w + ((famOfId w.uid).pslope : Int) * (wAbsDet w * iInt) +
                  (((famOfId w.uid).poff : Int) + 1) * wAbsDet w := by
          rw [← hi_cast]; dsimp only [tt]; grind
        have hr' : wAbsDet w * (((famOfId w.vid).pbase * t + (famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) =
                   ((famOfId w.vid).pbase : Int) * tt * wAbsDet w + ((famOfId w.vid).pslope : Int) * (wAbsDet w * jInt) +
                   ((famOfId w.vid).poff : Int) * wAbsDet w := by
          rw [← hj_cast]; dsimp only [tt]; grind
        rw [hl, hr', hi_mul, hj_mul]; grind
      by_cases hlt : (famOfId w.uid).pbase * t + (famOfId w.uid).pslope * i + (famOfId w.uid).poff <
                     (famOfId w.vid).pbase * t + (famOfId w.vid).pslope * j + (famOfId w.vid).poff
      · exact hlt
      · have := Int.mul_le_mul_of_nonneg_left
          (by omega : (((famOfId w.vid).pbase * t + (famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) + 1 ≤
                      (((famOfId w.uid).pbase * t + (famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int))
          (by omega : (0 : Int) ≤ wAbsDet w)
        grind
    · have hbe : ((famOfId w.uid).grp == (famOfId w.vid).grp) = false := beq_false_of_ne hsg
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hposOk
      exact famPos_lt_of_grp_lt w.uid w.vid t i j huid hvid hposOk (by omega)
  dsimp only [t] at hPosLt
  refine isConsecSum_of_prefDiff hPosLt hVeval.2 ?_
  have hdiffInt : (prefSum (piT4G24 n) (famPos (famOfId w.vid) (tParam n) j) : Int) -
                  (prefSum (piT4G24 n) (famPos (famOfId w.uid) (tParam n) i) : Int) =
                  ((192 * tParam n * q + r : Nat) : Int) := by
    rw [hVeval.1, hUeval.1]
    simp only [famVal]
    have h0 := fam_diff_alg (tParam n : Int)
      (q : Int) (r : Int) (i : Int) (j : Int)
      (famOfId w.uid).A (famOfId w.uid).B (famOfId w.uid).C (famOfId w.uid).D (famOfId w.uid).E
      (famOfId w.vid).A (famOfId w.vid).B (famOfId w.vid).C (famOfId w.vid).D (famOfId w.vid).E
      (wAl w) (wBe w) (wGa w) w.delta hal192 hbe192 hga192 heq_qp heq_rp
    rw [h0]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl
  omega

-- ============================================================================
-- SECTION 5: EXACT FAST BITMASK CRT RESIDUE COUNTING ON [0, 240) x [0, 240)
-- ============================================================================

def crt240 (a16 a3 a5 : Nat) : Nat :=
  (225 * a16 + 160 * a3 + 96 * a5) % 240

theorem crt240_lt (a16 a3 a5 : Nat) : crt240 a16 a3 a5 < 240 := by unfold crt240; omega
theorem crt240_mod16 (a16 a3 a5 : Nat) (h16 : a16 < 16) : crt240 a16 a3 a5 % 16 = a16 := by unfold crt240; omega
theorem crt240_mod3 (a16 a3 a5 : Nat) (h3 : a3 < 3) : crt240 a16 a3 a5 % 3 = a3 := by unfold crt240; omega
theorem crt240_mod5 (a16 a3 a5 : Nat) (h5 : a5 < 5) : crt240 a16 a3 a5 % 5 = a5 := by unfold crt240; omega

theorem crt240_inj {a16 a3 a5 b16 b3 b5 : Nat}
    (ha16 : a16 < 16) (ha3 : a3 < 3) (ha5 : a5 < 5)
    (hb16 : b16 < 16) (hb3 : b3 < 3) (hb5 : b5 < 5)
    (heq : crt240 a16 a3 a5 = crt240 b16 b3 b5) :
    a16 = b16 ∧ a3 = b3 ∧ a5 = b5 := by
  have h16 := congrArg (· % 16) heq
  have h3 := congrArg (· % 3) heq
  have h5 := congrArg (· % 5) heq
  rw [crt240_mod16 _ _ _ ha16, crt240_mod16 _ _ _ hb16] at h16
  rw [crt240_mod3 _ _ _ ha3, crt240_mod3 _ _ _ hb3] at h3
  rw [crt240_mod5 _ _ _ ha5, crt240_mod5 _ _ _ hb5] at h5
  exact ⟨h16, h3, h5⟩

private theorem nodup_append_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    have ⟨hnot, hxt⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_, ih hxt (fun a ha => hdisj a (by simp [ha]))⟩
    intro hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hnot h1
    · exact hdisj x (by simp) h2

private theorem nodup_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hnot, hxt⟩ := List.nodup_cons.mp hxs
    simp only [List.flatMap_cons]
    refine nodup_append_disj (hf x (by simp))
      (ih hxt (fun a ha => hf a (by simp [ha]))
        (fun a ha b hb hne => hdisj a (by simp [ha]) b (by simp [hb]) hne)) ?_
    intro y hy hmem
    rcases List.mem_flatMap.mp hmem with ⟨b, hb, hyb⟩
    exact hdisj x (by simp) b (by simp [hb]) (fun h => hnot (h ▸ hb)) y hy hyb

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hnot, hxt⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hp : p x
    · exact nodup_filter p hxt
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p hxt⟩
      intro hm; exact hnot (List.mem_filter.mp hm).1

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ xs : List α, (∀ a ∈ xs, (f a).length = c) → (xs.flatMap f).length = xs.length * c
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), length_flatMap_const f c xs (fun a ha => h a (by simp [ha]))]; grind

theorem gridPairs_length (a b : Nat) : (gridPairs a b).length = a * b := by
  unfold gridPairs
  rw [length_flatMap_const _ b (List.range a) (fun _ _ => by simp), List.length_range]

theorem gridPairs_mem (a b i j : Nat) :
    (i, j) ∈ gridPairs a b ↔ i < a ∧ j < b := by
  unfold gridPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', rfl, rfl⟩; exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩; exact ⟨i, hi, j, hj, rfl, rfl⟩

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj f hinj h.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
    exact h.1 (hinj b a hab ▸ hb)

theorem gridPairs_nodup (a b : Nat) : (gridPairs a b).Nodup := by
  unfold gridPairs
  refine nodup_flatMap List.nodup_range (fun i _ => ?_) (fun i _ j _ hne y hy1 hy2 => ?_)
  · exact nodup_map_of_inj (fun k => (i, k)) (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range
  · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else (n &&& 1) + popcountAux fuel (n >>> 1)

def pop9 (n : Nat) : Nat := popcountAux 9 n
def pop25 (n : Nat) : Nat := popcountAux 25 n

private theorem popcountAux_eq_filter :
    ∀ (k m : Nat), popcountAux k m = ((List.range k).filter fun idx => ((m >>> idx) &&& 1) == 1).length
  | 0, m => by simp [popcountAux]
  | k + 1, m => by
    unfold popcountAux
    by_cases hm : m = 0
    · subst hm
      have h0 : (0 : Nat) == 0 := rfl
      simp only [h0, ↓reduceIte]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro idx _; simp [Nat.zero_shiftRight]
    · have hm0 : (m == 0) = false := beq_false_of_ne hm
      simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      have ih := popcountAux_eq_filter k (m >>> 1)
      rw [ih]
      have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
        clear ih hm hm0
        induction k with
        | zero => rfl
        | succ j ihj =>
          calc List.range (j + 1 + 1)
              = List.range (j + 1) ++ [j + 1] := List.range_succ
            _ = (0 :: (List.range j).map (· + 1)) ++ [j + 1] := by rw [ihj]
            _ = 0 :: ((List.range j).map (· + 1) ++ [j + 1]) := rfl
            _ = 0 :: (List.range j ++ [j]).map (· + 1) := by rw [List.map_append, List.map_singleton]
            _ = 0 :: (List.range (j + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange, List.filter_cons]
      have hshift : ∀ idx : Nat, ((m >>> (idx + 1)) &&& 1 == 1) = (((m >>> 1) >>> idx) &&& 1 == 1) := by
        intro idx
        rw [Nat.add_comm idx 1, Nat.shiftRight_add]
      have hflen : ((List.map (· + 1) (List.range k)).filter fun idx => ((m >>> idx) &&& 1) == 1).length =
          ((List.range k).filter fun idx => (((m >>> 1) >>> idx) &&& 1) == 1).length := by
        clear ih hm hm0
        induction List.range k with
        | nil => simp
        | cons x xs ihx =>
          rw [List.map_cons, List.filter_cons, List.filter_cons, hshift x]
          by_cases hx : (((m >>> 1) >>> x) &&& 1 == 1) = true
          · simp only [hx, ↓reduceIte, List.length_cons, ihx]
          · have hxf : (((m >>> 1) >>> x) &&& 1 == 1) = false := by
              cases h' : (((m >>> 1) >>> x) &&& 1 == 1); rfl; exact absurd h' hx
            simp only [hxf, Bool.false_eq_true, ↓reduceIte, ihx]
      have hbit0 : (m >>> 0) &&& 1 = m &&& 1 := by simp
      have hmod2 : m &&& 1 = m % 2 := by rw [Nat.and_one_is_mod]
      rw [hbit0]
      by_cases hb0 : ((m &&& 1) == 1) = true
      · simp only [hb0, ↓reduceIte, List.length_cons, hflen]
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
        · exfalso; rw [hmod2, hm2] at hb0; contradiction
        · omega
      · have hb0f : ((m &&& 1) == 1) = false := by cases h : ((m &&& 1) == 1); rfl; exact absurd h hb0
        simp only [hb0f, Bool.false_eq_true, ↓reduceIte, hflen]
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
        · omega
        · exfalso; rw [hmod2, hm2] at hb0; exact hb0 rfl

private theorem range_map_gridPairs_3 :
    (List.range 9).map (fun idx => (idx / 3, idx % 3)) = gridPairs 3 3 := by decide

private theorem range_map_gridPairs_5 :
    (List.range 25).map (fun idx => (idx / 5, idx % 5)) = gridPairs 5 5 := by decide

private theorem filter_gridPairs_eq_pop (b : Nat) (hr : (List.range (b * b)).map (fun idx => (idx / b, idx % b)) = gridPairs b b)
    (hb : 0 < b) (m : Nat) :
    ((gridPairs b b).filter fun p => ((m >>> (b * p.1 + p.2)) &&& 1) == 1).length = popcountAux (b * b) m := by
  rw [popcountAux_eq_filter, ← hr]
  have hgen : ∀ (l : List Nat),
      ((l.map fun idx => (idx / b, idx % b)).filter fun p => ((m >>> (b * p.1 + p.2)) &&& 1) == 1).length =
      (l.filter fun idx => ((m >>> idx) &&& 1) == 1).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, Nat.div_add_mod x b]
      by_cases hbx : (((m >>> x) &&& 1) == 1) = true
      · simp only [hbx, ↓reduceIte, List.length_cons, ih]
      · have hbxf : (((m >>> x) &&& 1) == 1) = false := by cases h : (((m >>> x) &&& 1) == 1); rfl; exact absurd h hbx
        simp only [hbxf, Bool.false_eq_true, ↓reduceIte, ih]
  exact hgen (List.range (b * b))

def crtCellCount (ws : List WitnessSpec) (bit : Nat) : Nat :=
  let pass2 := ws.filter fun w => ((w.m2 >>> bit) &&& 1) == 1
  if pass2.any (fun w => w.d3 == 1 && w.d5 == 1) then
    225
  else
    let m3 := pass2.foldl (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) 0
    let m5 := pass2.foldl (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) 0
    let c3 := pop9 m3
    let c5 := pop25 m5
    c3 * 25 + (9 - c3) * c5

def sumNatList (f : (Nat × Nat) → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => f x + sumNatList f xs

def crtCount (ws : List WitnessSpec) : Nat :=
  sumNatList (fun p => crtCellCount ws (16 * p.1 + p.2)) (gridPairs 16 16)

def crtCellFastGo (bit : Nat) : List WitnessSpec → Nat → Nat → Nat
  | [], m3, m5 =>
    let c3 := pop9 m3
    c3 * 25 + (9 - c3) * pop25 m5
  | w :: rest, m3, m5 =>
    if ((w.m2 >>> bit) &&& 1) == 1 then
      if w.d3 == 1 && w.d5 == 1 then 225
      else crtCellFastGo bit rest (if w.d3 == 3 then m3 ||| w.m3 else m3) (if w.d5 == 5 then m5 ||| w.m5 else m5)
    else crtCellFastGo bit rest m3 m5

def sumRow16 (f : Nat → Nat) (base acc : Nat) : Nat :=
  f base + (f (base + 1) + (f (base + 2) + (f (base + 3) +
  (f (base + 4) + (f (base + 5) + (f (base + 6) + (f (base + 7) +
  (f (base + 8) + (f (base + 9) + (f (base + 10) + (f (base + 11) +
  (f (base + 12) + (f (base + 13) + (f (base + 14) + (f (base + 15) + acc)))))))))))))))

def sum256 (f : Nat → Nat) : Nat :=
  sumRow16 f 0 (sumRow16 f 16 (sumRow16 f 32 (sumRow16 f 48
  (sumRow16 f 64 (sumRow16 f 80 (sumRow16 f 96 (sumRow16 f 112
  (sumRow16 f 128 (sumRow16 f 144 (sumRow16 f 160 (sumRow16 f 176
  (sumRow16 f 192 (sumRow16 f 208 (sumRow16 f 224 (sumRow16 f 240 0)))))))))))))))

def crtCellPartGo (bit : Nat) : List WitnessSpec → Nat → Nat → Nat
  | [], m3, m5 =>
    let c3 := pop9 m3
    c3 * 25 + (9 - c3) * pop25 m5
  | w :: rest, m3, m5 =>
    if ((w.m2 >>> bit) &&& 1) == 1 then
      crtCellPartGo bit rest (if w.d3 == 3 then m3 ||| w.m3 else m3) (if w.d5 == 5 then m5 ||| w.m5 else m5)
    else crtCellPartGo bit rest m3 m5

private theorem or_bit_eq (a b bit : Nat) :
    ((((a ||| b) >>> bit) &&& 1) == 1) =
    ((((a >>> bit) &&& 1) == 1) || (((b >>> bit) &&& 1) == 1)) := by
  have h1 : ∀ x : Nat, (((x >>> bit) &&& 1) == 1) = x.testBit bit := by
    intro x
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    by_cases h : (x / 2 ^ bit) % 2 = 1 <;> simp [h]
  rw [h1 (a ||| b), h1 a, h1 b, Nat.testBit_or]

private theorem fullM_bit_eq (bit : Nat) :
    ∀ (ws : List WitnessSpec) (acc : Nat),
      ((((ws.foldl (fun acc w => if w.d3 == 1 && w.d5 == 1 then acc ||| w.m2 else acc) acc) >>> bit) &&& 1) == 1) =
      ((((acc >>> bit) &&& 1) == 1) ||
       (ws.filter fun w => ((w.m2 >>> bit) &&& 1) == 1).any (fun w => w.d3 == 1 && w.d5 == 1))
  | [], acc => by simp
  | w :: rest, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    rw [fullM_bit_eq bit rest]
    by_cases h11 : (w.d3 == 1 && w.d5 == 1) = true
    · simp only [h11, ↓reduceIte, or_bit_eq]
      by_cases hw2 : (((w.m2 >>> bit) &&& 1) == 1) = true
      · simp only [hw2, ↓reduceIte, List.any_cons, h11, Bool.or_true, Bool.true_or]
      · have hw2f : (((w.m2 >>> bit) &&& 1) == 1) = false := by cases h : (((w.m2 >>> bit) &&& 1) == 1); rfl; exact absurd h hw2
        simp only [hw2f, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    · have h11f : (w.d3 == 1 && w.d5 == 1) = false := by cases h : (w.d3 == 1 && w.d5 == 1); rfl; exact absurd h h11
      simp only [h11f, Bool.false_eq_true, ↓reduceIte]
      by_cases hw2 : (((w.m2 >>> bit) &&& 1) == 1) = true
      · simp only [hw2, ↓reduceIte, List.any_cons, h11f, Bool.false_or]
      · have hw2f : (((w.m2 >>> bit) &&& 1) == 1) = false := by cases h : (((w.m2 >>> bit) &&& 1) == 1); rfl; exact absurd h hw2
        simp only [hw2f, Bool.false_eq_true, ↓reduceIte]

private theorem crtCellPartGo_eq (bit : Nat) :
    ∀ (ws : List WitnessSpec) (m3 m5 : Nat),
      crtCellPartGo bit (ws.filter fun w => !(w.d3 == 1 && w.d5 == 1)) m3 m5 =
        let pass2 := ws.filter fun w => ((w.m2 >>> bit) &&& 1) == 1
        let fm3 := pass2.foldl (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) m3
        let fm5 := pass2.foldl (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) m5
        let c3 := pop9 fm3
        c3 * 25 + (9 - c3) * pop25 fm5
  | [], m3, m5 => by simp [crtCellPartGo]
  | w :: rest, m3, m5 => by
    simp only [List.filter_cons]
    by_cases h11 : (w.d3 == 1 && w.d5 == 1) = true
    · have hnot : (!(w.d3 == 1 && w.d5 == 1)) = false := by simp [h11]
      have hd3 : (w.d3 == 3) = false := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h11; simp [h11.1]
      have hd5 : (w.d5 == 5) = false := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h11; simp [h11.2]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      rw [crtCellPartGo_eq bit rest m3 m5]
      by_cases hw2 : (((w.m2 >>> bit) &&& 1) == 1) = true
      · simp only [hw2, ↓reduceIte, List.foldl_cons, hd3, hd5, Bool.false_eq_true]
      · have hw2f : (((w.m2 >>> bit) &&& 1) == 1) = false := by cases h : (((w.m2 >>> bit) &&& 1) == 1); rfl; exact absurd h hw2
        simp only [hw2f, Bool.false_eq_true, ↓reduceIte]
    · have h11f : (w.d3 == 1 && w.d5 == 1) = false := by cases h : (w.d3 == 1 && w.d5 == 1); rfl; exact absurd h h11
      have hnot : (!(w.d3 == 1 && w.d5 == 1)) = true := by simp [h11f]
      simp only [hnot, ↓reduceIte, crtCellPartGo]
      by_cases hw2 : (((w.m2 >>> bit) &&& 1) == 1) = true
      · simp only [hw2, ↓reduceIte, List.foldl_cons]
        exact crtCellPartGo_eq bit rest _ _
      · have hw2f : (((w.m2 >>> bit) &&& 1) == 1) = false := by cases h : (((w.m2 >>> bit) &&& 1) == 1); rfl; exact absurd h hw2
        simp only [hw2f, Bool.false_eq_true, ↓reduceIte]
        exact crtCellPartGo_eq bit rest m3 m5

def crtCountFast (ws : List WitnessSpec) : Nat :=
  let fullM := ws.foldl (fun acc w => if w.d3 == 1 && w.d5 == 1 then acc ||| w.m2 else acc) 0
  let partWs := ws.filter (fun w => !(w.d3 == 1 && w.d5 == 1))
  sum256 (fun bit =>
    if ((fullM >>> bit) &&& 1) == 1 then 225
    else crtCellPartGo bit partWs 0 0)

private theorem crtCellFastGo_eq (bit : Nat) :
    ∀ (ws : List WitnessSpec) (m3 m5 : Nat),
      crtCellFastGo bit ws m3 m5 =
        let pass2 := ws.filter fun w => ((w.m2 >>> bit) &&& 1) == 1
        if pass2.any (fun w => w.d3 == 1 && w.d5 == 1) then 225
        else
          let fm3 := pass2.foldl (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) m3
          let fm5 := pass2.foldl (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) m5
          let c3 := pop9 fm3
          c3 * 25 + (9 - c3) * pop25 fm5
  | [], m3, m5 => by simp [crtCellFastGo]
  | w :: rest, m3, m5 => by
    unfold crtCellFastGo
    by_cases hw2 : (((w.m2 >>> bit) &&& 1) == 1) = true
    · simp only [hw2, ↓reduceIte, List.filter_cons, List.any_cons]
      by_cases h11 : (w.d3 == 1 && w.d5 == 1) = true
      · simp [h11]
      · have h11f : (w.d3 == 1 && w.d5 == 1) = false := by cases h : (w.d3 == 1 && w.d5 == 1); rfl; exact absurd h h11
        simp only [h11f, Bool.false_or, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
        exact crtCellFastGo_eq bit rest _ _
    · have hw2f : (((w.m2 >>> bit) &&& 1) == 1) = false := by cases h : (((w.m2 >>> bit) &&& 1) == 1); rfl; exact absurd h hw2
      simp only [hw2f, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact crtCellFastGo_eq bit rest m3 m5

private theorem sumNatList_append (g : (Nat × Nat) → Nat) :
    ∀ a b : List (Nat × Nat), sumNatList g (a ++ b) = sumNatList g a + sumNatList g b
  | [], b => by simp [sumNatList]
  | x :: xs, b => by simp [sumNatList, sumNatList_append g xs b, Nat.add_assoc]

private theorem sumRow16_eq (f : Nat → Nat) (q acc : Nat) (L : List (Nat × Nat))
    (hL : sumNatList (fun p => f (16 * p.1 + p.2)) L = acc) :
    sumRow16 f (16 * q) acc =
    sumNatList (fun p => f (16 * p.1 + p.2)) (((List.range 16).map fun j => (q, j)) ++ L) := by
  rw [sumNatList_append, hL]
  have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  rw [hr16]
  simp only [List.map_cons, List.map_nil, sumNatList, sumRow16, Nat.add_assoc, Nat.add_zero]

private theorem sumRows_eq (f : Nat → Nat) :
    ∀ qs : List Nat,
      qs.foldr (fun q acc => sumRow16 f (16 * q) acc) 0 =
      sumNatList (fun p => f (16 * p.1 + p.2)) (qs.flatMap fun q => (List.range 16).map fun r => (q, r))
  | [] => rfl
  | q :: qs => by
    simp only [List.foldr_cons, List.flatMap_cons]
    exact sumRow16_eq f q _ _ (sumRows_eq f qs).symm

private theorem crtCountFast_eq (ws : List WitnessSpec) :
    crtCountFast ws = crtCount ws := by
  unfold crtCountFast crtCount
  dsimp only
  have hcell : ∀ b,
      (if (((ws.foldl (fun acc w => if w.d3 == 1 && w.d5 == 1 then acc ||| w.m2 else acc) 0) >>> b) &&& 1) == 1
       then 225 else crtCellPartGo b (ws.filter fun w => !(w.d3 == 1 && w.d5 == 1)) 0 0) =
      crtCellCount ws b := by
    intro b
    rw [fullM_bit_eq b ws 0, crtCellPartGo_eq b ws 0 0]
    have h0 : (((0 >>> b) &&& 1) == 1) = false := by simp
    simp only [h0, Bool.false_or]
    unfold crtCellCount; rfl
  have hsum : ∀ f : Nat → Nat, sum256 f = sumNatList (fun p => f (16 * p.1 + p.2)) (gridPairs 16 16) := by
    intro f
    unfold gridPairs
    have hfold : sum256 f = (List.range 16).foldr (fun q acc => sumRow16 f (16 * q) acc) 0 := by
      have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
      rw [hr16]
      simp only [sum256, List.foldr_cons, List.foldr_nil,
        show 16 * 0 = 0 by decide, show 16 * 1 = 16 by decide, show 16 * 2 = 32 by decide,
        show 16 * 3 = 48 by decide, show 16 * 4 = 64 by decide, show 16 * 5 = 80 by decide,
        show 16 * 6 = 96 by decide, show 16 * 7 = 112 by decide, show 16 * 8 = 128 by decide,
        show 16 * 9 = 144 by decide, show 16 * 10 = 160 by decide, show 16 * 11 = 176 by decide,
        show 16 * 12 = 192 by decide, show 16 * 13 = 208 by decide, show 16 * 14 = 224 by decide,
        show 16 * 15 = 240 by decide]
    rw [hfold]
    exact sumRows_eq f (List.range 16)
  rw [hsum]
  have hcongr : ∀ xs : List (Nat × Nat),
      sumNatList (fun p => if (((ws.foldl (fun acc w => if w.d3 == 1 && w.d5 == 1 then acc ||| w.m2 else acc) 0) >>> (16 * p.1 + p.2)) &&& 1) == 1
        then 225 else crtCellPartGo (16 * p.1 + p.2) (ws.filter fun w => !(w.d3 == 1 && w.d5 == 1)) 0 0) xs =
      sumNatList (fun p => crtCellCount ws (16 * p.1 + p.2)) xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [sumNatList]; rw [hcell, ih]
  exact hcongr (gridPairs 16 16)

def crtCellResidues (ws : List WitnessSpec) (q16 r16 : Nat) : List (Nat × Nat) :=
  let pass2 := ws.filter fun w => ((w.m2 >>> (16 * q16 + r16)) &&& 1) == 1
  if pass2.any (fun w => w.d3 == 1 && w.d5 == 1) then
    (gridPairs 3 3).flatMap fun p3 =>
      (gridPairs 5 5).map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2)
  else
    let m3 := pass2.foldl (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) 0
    let m5 := pass2.foldl (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) 0
    let p3hit := fun p : Nat × Nat => ((m3 >>> (3 * p.1 + p.2)) &&& 1) == 1
    let p5hit := fun p : Nat × Nat => ((m5 >>> (5 * p.1 + p.2)) &&& 1) == 1
    let L3 := (gridPairs 3 3).filter p3hit
    let nL3 := (gridPairs 3 3).filter (fun p => !p3hit p)
    let L5 := (gridPairs 5 5).filter p5hit
    (L3.flatMap fun p3 => (gridPairs 5 5).map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2)) ++
    (nL3.flatMap fun p3 => L5.map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2))

def profileResidues (ws : List WitnessSpec) : List (Nat × Nat) :=
  (gridPairs 16 16).flatMap fun p16 => crtCellResidues ws p16.1 p16.2

private theorem flatMap_length_sum {α β : Type} (f : α → List β) (g : α → Nat) :
    ∀ xs : List α, (∀ a ∈ xs, (f a).length = g a) →
      (xs.flatMap f).length = xs.foldr (fun a acc => g a + acc) 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.foldr_cons]
    rw [h x (by simp), flatMap_length_sum f g xs (fun a ha => h a (by simp [ha]))]

private theorem sumNatList_eq_foldr (f : (Nat × Nat) → Nat) :
    ∀ xs : List (Nat × Nat), sumNatList f xs = xs.foldr (fun a acc => f a + acc) 0
  | [] => rfl
  | x :: xs => by simp [sumNatList, sumNatList_eq_foldr f xs]

theorem crtCellResidues_length (ws : List WitnessSpec) (q16 r16 : Nat) :
    (crtCellResidues ws q16 r16).length = crtCellCount ws (16 * q16 + r16) := by
  unfold crtCellResidues crtCellCount
  dsimp only
  split
  · rw [length_flatMap_const _ 25 (gridPairs 3 3) (fun _ _ => by simp [gridPairs_length]), gridPairs_length]
  · simp only [List.length_append]
    let pass2 := ws.filter fun w => ((w.m2 >>> (16 * q16 + r16)) &&& 1) == 1
    let m3 := pass2.foldl (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) 0
    let m5 := pass2.foldl (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) 0
    let p3hit := fun p : Nat × Nat => ((m3 >>> (3 * p.1 + p.2)) &&& 1) == 1
    let p5hit := fun p : Nat × Nat => ((m5 >>> (5 * p.1 + p.2)) &&& 1) == 1
    have hL3 : ((gridPairs 3 3).filter p3hit).length = pop9 m3 :=
      filter_gridPairs_eq_pop 3 range_map_gridPairs_3 (by omega) m3
    have hL5 : ((gridPairs 5 5).filter p5hit).length = pop25 m5 :=
      filter_gridPairs_eq_pop 5 range_map_gridPairs_5 (by omega) m5
    have hcomp := length_filter_add_not p3hit (gridPairs 3 3)
    rw [gridPairs_length] at hcomp
    have hlen1 := length_flatMap_const
      (fun p3 : Nat × Nat => (gridPairs 5 5).map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2))
      25 ((gridPairs 3 3).filter p3hit) (fun _ _ => by simp [gridPairs_length])
    have hlen2 := length_flatMap_const
      (fun p3 : Nat × Nat => ((gridPairs 5 5).filter p5hit).map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2))
      ((gridPairs 5 5).filter p5hit).length ((gridPairs 3 3).filter (fun p => !p3hit p)) (fun _ _ => by simp)
    change (((gridPairs 3 3).filter p3hit).flatMap _).length +
           (((gridPairs 3 3).filter (fun p => !p3hit p)).flatMap _).length = _
    rw [hlen1, hlen2, hL5]
    have hnL3 : ((gridPairs 3 3).filter (fun p => !p3hit p)).length = 9 - pop9 m3 := by omega
    rw [hnL3, hL3]

theorem profileResidues_length (ws : List WitnessSpec) :
    (profileResidues ws).length = crtCount ws := by
  unfold profileResidues crtCount
  rw [sumNatList_eq_foldr]
  exact flatMap_length_sum (fun p : Nat × Nat => crtCellResidues ws p.1 p.2)
    (fun p : Nat × Nat => crtCellCount ws (16 * p.1 + p.2)) (gridPairs 16 16)
    (fun p _ => crtCellResidues_length ws p.1 p.2)

private theorem crt_pair_nodup (q16 r16 : Nat) (hq16 : q16 < 16) (hr16 : r16 < 16)
    (L3 L5 : List (Nat × Nat))
    (hnd3 : L3.Nodup) (hnd5 : L5.Nodup)
    (hb3 : ∀ p ∈ L3, p.1 < 3 ∧ p.2 < 3)
    (hb5 : ∀ p ∈ L5, p.1 < 5 ∧ p.2 < 5) :
    (L3.flatMap fun p3 => L5.map fun p5 => (crt240 q16 p3.1 p5.1, crt240 r16 p3.2 p5.2)).Nodup := by
  refine nodup_flatMap hnd3 (fun p3 hp3 => ?_) (fun a ha b hb hne y hy1 hy2 => ?_)
  · have ⟨ha3, hb3'⟩ := hb3 p3 hp3
    clear hnd3 hb3 hp3
    induction L5 with
    | nil => simp
    | cons x xs ih =>
      have ⟨hnot, hxt⟩ := List.nodup_cons.mp hnd5
      have hx := hb5 x (by simp)
      refine List.nodup_cons.mpr ⟨?_, ih hxt (fun z hz => hb5 z (by simp [hz]))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨z, hz, heq⟩
      have hzb := hb5 z (by simp [hz])
      have ⟨h1, h2⟩ := Prod.mk.inj heq
      have c1 := crt240_inj hq16 ha3 hzb.1 hq16 ha3 hx.1 h1
      have c2 := crt240_inj hr16 hb3' hzb.2 hr16 hb3' hx.2 h2
      have hzx : z = x := Prod.ext c1.2.2 c2.2.2
      exact hnot (hzx ▸ hz)
  · rcases List.mem_map.mp hy1 with ⟨p5a, hp5a, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨p5b, hp5b, heq⟩
    have ha' := hb3 a ha; have hb' := hb3 b hb
    have hp5a' := hb5 p5a hp5a; have hp5b' := hb5 p5b hp5b
    have ⟨h1, h2⟩ := Prod.mk.inj heq
    have c1 := crt240_inj hq16 hb'.1 hp5b'.1 hq16 ha'.1 hp5a'.1 h1
    have c2 := crt240_inj hr16 hb'.2 hp5b'.2 hr16 ha'.2 hp5a'.2 h2
    exact hne (Prod.ext c1.2.1.symm c2.2.1.symm)

theorem crtCellResidues_mem_bounds (ws : List WitnessSpec) (q16 r16 q0 r0 : Nat)
    (hq16 : q16 < 16) (hr16 : r16 < 16) (hm : (q0, r0) ∈ crtCellResidues ws q16 r16) :
    q0 < 240 ∧ r0 < 240 ∧ q0 % 16 = q16 ∧ r0 % 16 = r16 := by
  unfold crtCellResidues at hm; dsimp only at hm
  split at hm
  · rcases List.mem_flatMap.mp hm with ⟨p3, _, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
    have ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1, ← h2]
    exact ⟨crt240_lt _ _ _, crt240_lt _ _ _, crt240_mod16 _ _ _ hq16, crt240_mod16 _ _ _ hr16⟩
  · rcases List.mem_append.mp hm with hm1 | hm1
    · rcases List.mem_flatMap.mp hm1 with ⟨p3, _, hm2⟩
      rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
      have ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1, ← h2]
      exact ⟨crt240_lt _ _ _, crt240_lt _ _ _, crt240_mod16 _ _ _ hq16, crt240_mod16 _ _ _ hr16⟩
    · rcases List.mem_flatMap.mp hm1 with ⟨p3, _, hm2⟩
      rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
      have ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1, ← h2]
      exact ⟨crt240_lt _ _ _, crt240_lt _ _ _, crt240_mod16 _ _ _ hq16, crt240_mod16 _ _ _ hr16⟩

theorem profileResidues_nodup (ws : List WitnessSpec) :
    (profileResidues ws).Nodup := by
  unfold profileResidues
  refine nodup_flatMap (gridPairs_nodup 16 16) (fun p16 hp16 => ?_) (fun a ha b hb hne y hy1 hy2 => ?_)
  · have ⟨hq16, hr16⟩ := (gridPairs_mem 16 16 p16.1 p16.2).mp hp16
    unfold crtCellResidues; dsimp only
    split
    · exact crt_pair_nodup p16.1 p16.2 hq16 hr16 (gridPairs 3 3) (gridPairs 5 5)
        (gridPairs_nodup 3 3) (gridPairs_nodup 5 5)
        (fun p hp => (gridPairs_mem 3 3 p.1 p.2).mp hp)
        (fun p hp => (gridPairs_mem 5 5 p.1 p.2).mp hp)
    · refine nodup_append_disj ?_ ?_ ?_
      · exact crt_pair_nodup p16.1 p16.2 hq16 hr16 _ _ (nodup_filter _ (gridPairs_nodup 3 3)) (gridPairs_nodup 5 5)
          (fun p hp => (gridPairs_mem 3 3 p.1 p.2).mp (List.mem_filter.mp hp).1)
          (fun p hp => (gridPairs_mem 5 5 p.1 p.2).mp hp)
      · exact crt_pair_nodup p16.1 p16.2 hq16 hr16 _ _ (nodup_filter _ (gridPairs_nodup 3 3)) (nodup_filter _ (gridPairs_nodup 5 5))
          (fun p hp => (gridPairs_mem 3 3 p.1 p.2).mp (List.mem_filter.mp hp).1)
          (fun p hp => (gridPairs_mem 5 5 p.1 p.2).mp (List.mem_filter.mp hp).1)
      · intro z hz1 hz2
        rcases List.mem_flatMap.mp hz1 with ⟨p3a, hp3a, hza⟩
        rcases List.mem_map.mp hza with ⟨p5a, hp5a, rfl⟩
        rcases List.mem_flatMap.mp hz2 with ⟨p3b, hp3b, hzb⟩
        rcases List.mem_map.mp hzb with ⟨p5b, hp5b, heq⟩
        have ha3 := (gridPairs_mem 3 3 p3a.1 p3a.2).mp (List.mem_filter.mp hp3a).1
        have hb3 := (gridPairs_mem 3 3 p3b.1 p3b.2).mp (List.mem_filter.mp hp3b).1
        have ha5 := (gridPairs_mem 5 5 p5a.1 p5a.2).mp hp5a
        have hb5 := (gridPairs_mem 5 5 p5b.1 p5b.2).mp (List.mem_filter.mp hp5b).1
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        have c1 := crt240_inj hq16 hb3.1 hb5.1 hq16 ha3.1 ha5.1 h1
        have c2 := crt240_inj hr16 hb3.2 hb5.2 hr16 ha3.2 ha5.2 h2
        have hp3eq : p3b = p3a := Prod.ext c1.2.1 c2.2.1
        have hf1 := (List.mem_filter.mp hp3a).2
        have hf2 := (List.mem_filter.mp hp3b).2
        rw [hp3eq] at hf2; rw [hf1] at hf2; exact Bool.noConfusion hf2
  · have ha' := (gridPairs_mem 16 16 a.1 a.2).mp ha
    have hb' := (gridPairs_mem 16 16 b.1 b.2).mp hb
    have h1 := crtCellResidues_mem_bounds ws a.1 a.2 y.1 y.2 ha'.1 ha'.2 hy1
    have h2 := crtCellResidues_mem_bounds ws b.1 b.2 y.1 y.2 hb'.1 hb'.2 hy2
    exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))

private theorem wHitsMod_one (w : WitnessSpec) (q0 r0 : Int) :
    wHitsMod w q0 r0 1 = true := by
  unfold wHitsMod wHitsModCore; simp

private theorem testBit_lor_foldl_3 (ws : List WitnessSpec) (bit : Nat) :
    ∀ (acc : Nat),
      ((((ws.foldl (fun a w => if w.d3 == 3 then a ||| w.m3 else a) acc) >>> bit) &&& 1) == 1) = true →
      (((acc >>> bit) &&& 1) == 1) = true ∨ ∃ w ∈ ws, w.d3 = 3 ∧ (((w.m3 >>> bit) &&& 1) == 1) = true := by
  intro acc
  induction ws generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons w ws ih =>
    simp only [List.foldl_cons]
    intro h
    rcases ih (if w.d3 == 3 then acc ||| w.m3 else acc) h with hacc | ⟨w', hw', hd3, hm⟩
    · by_cases hd : (w.d3 == 3) = true
      · simp only [hd, ↓reduceIte] at hacc
        have hbit : (((acc ||| w.m3) >>> bit) &&& 1) =
            (((acc >>> bit) &&& 1) ||| ((w.m3 >>> bit) &&& 1)) := by
          rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
        rw [hbit] at hacc
        rcases Nat.mod_two_eq_zero_or_one (acc >>> bit) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (w.m3 >>> bit) with hw | hw
        · have ha' : (acc >>> bit) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact ha
          have hw' : (w.m3 >>> bit) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact hw
          rw [ha', hw'] at hacc; exact absurd hacc (by decide)
        · have hw' : (w.m3 >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact hw
          exact Or.inr ⟨w, by simp, by simpa using hd, by rw [hw']; rfl⟩
        · have ha' : (acc >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact ha
          exact Or.inl (by rw [ha']; rfl)
        · have ha' : (acc >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact ha
          exact Or.inl (by rw [ha']; rfl)
      · have hdf : (w.d3 == 3) = false := by cases h' : (w.d3 == 3); rfl; exact absurd h' hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hacc
        exact Or.inl hacc
    · exact Or.inr ⟨w', by simp [hw'], hd3, hm⟩

private theorem testBit_lor_foldl_5 (ws : List WitnessSpec) (bit : Nat) :
    ∀ (acc : Nat),
      ((((ws.foldl (fun a w => if w.d5 == 5 then a ||| w.m5 else a) acc) >>> bit) &&& 1) == 1) = true →
      (((acc >>> bit) &&& 1) == 1) = true ∨ ∃ w ∈ ws, w.d5 = 5 ∧ (((w.m5 >>> bit) &&& 1) == 1) = true := by
  intro acc
  induction ws generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons w ws ih =>
    simp only [List.foldl_cons]
    intro h
    rcases ih (if w.d5 == 5 then acc ||| w.m5 else acc) h with hacc | ⟨w', hw', hd5, hm⟩
    · by_cases hd : (w.d5 == 5) = true
      · simp only [hd, ↓reduceIte] at hacc
        have hbit : (((acc ||| w.m5) >>> bit) &&& 1) =
            (((acc >>> bit) &&& 1) ||| ((w.m5 >>> bit) &&& 1)) := by
          rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
        rw [hbit] at hacc
        rcases Nat.mod_two_eq_zero_or_one (acc >>> bit) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (w.m5 >>> bit) with hw | hw
        · have ha' : (acc >>> bit) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact ha
          have hw' : (w.m5 >>> bit) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact hw
          rw [ha', hw'] at hacc; exact absurd hacc (by decide)
        · have hw' : (w.m5 >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact hw
          exact Or.inr ⟨w, by simp, by simpa using hd, by rw [hw']; rfl⟩
        · have ha' : (acc >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact ha
          exact Or.inl (by rw [ha']; rfl)
        · have ha' : (acc >>> bit) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact ha
          exact Or.inl (by rw [ha']; rfl)
      · have hdf : (w.d5 == 5) = false := by cases h' : (w.d5 == 5); rfl; exact absurd h' hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hacc
        exact Or.inl hacc
    · exact Or.inr ⟨w', by simp [hw'], hd5, hm⟩

private theorem toMod_cast (x : Int) (m : Nat) (hm : 0 < m) :
    ((toMod x m : Nat) : Int) = x % (m : Int) := by
  unfold toMod
  have hnn := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
  omega

private theorem mod_zero_of_diff_mul (A B m K : Int) (hdiff : A - B = m * K) :
    (A % m == 0) = (B % m == 0) := by
  have hiff : A % m = 0 ↔ B % m = 0 := by
    constructor <;> intro h
    · have hk := Int.mul_ediv_add_emod A m
      have hB : B = m * (A / m - K) := by grind
      rw [hB]; exact int_mul_emod_zero _ m
    · have hk := Int.mul_ediv_add_emod B m
      have hA : A = m * (B / m + K) := by grind
      rw [hA]; exact int_mul_emod_zero _ m
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact hiff)

private theorem nat_lin_mod_eq (al ev cI : Int) (m : Nat) (hm : 0 < m) (q0 r0 : Nat) :
    ((toMod al m * r0 + toMod (-ev) m * q0 + toMod cI m) % m == 0) =
    ((al * (r0 : Int) + (-ev) * (q0 : Int) + cI) % (m : Int) == 0) := by
  have hal := toMod_cast al m hm
  have hev := toMod_cast (-ev) m hm
  have hcI := toMod_cast cI m hm
  have hmul1 := Int.mul_ediv_add_emod al (m : Int)
  have hmul2 := Int.mul_ediv_add_emod (-ev) (m : Int)
  have hmul3 := Int.mul_ediv_add_emod cI (m : Int)
  have hdiff : ((toMod al m * r0 + toMod (-ev) m * q0 + toMod cI m : Nat) : Int) -
               (al * (r0 : Int) + (-ev) * (q0 : Int) + cI) =
      (m : Int) * (-((al / (m : Int)) * (r0 : Int) + ((-ev) / (m : Int)) * (q0 : Int) + cI / (m : Int))) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [hal, hev, hcI]; grind
  have hmod := mod_zero_of_diff_mul _ _ (m : Int) _ hdiff
  have hnat : ((toMod al m * r0 + toMod (-ev) m * q0 + toMod cI m) % m == 0) =
              (((toMod al m * r0 + toMod (-ev) m * q0 + toMod cI m : Nat) : Int) % (m : Int) == 0) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)
  exact hnat.trans hmod

private theorem wHitsModNat_eq (al be ga db dc ev eu delta : Int) (m : Nat) (hm : 0 < m) (q0 r0 : Nat) :
    let cI := al * ((192 * delta - db) * 18 - dc) + ev * (ga * 18 + delta)
    let cJ := be * ((192 * delta - db) * 18 - dc) + eu * (ga * 18 + delta)
    wHitsModNat (toMod al m) (toMod (-ev) m) (toMod cI m)
                (toMod be m) (toMod (-eu) m) (toMod cJ m) m q0 r0 =
    wHitsModCore al be ga db dc ev eu delta (q0 : Int) (r0 : Int) (m : Int) := by
  dsimp only
  unfold wHitsModNat wHitsModCore
  dsimp only
  have h1 := nat_lin_mod_eq al ev (al * ((192 * delta - db) * 18 - dc) + ev * (ga * 18 + delta)) m hm q0 r0
  have h2 := nat_lin_mod_eq be eu (be * ((192 * delta - db) * 18 - dc) + eu * (ga * 18 + delta)) m hm q0 r0
  have heq1 : (al * ((r0 : Int) + (192 * delta - db) * 18 - dc) - ev * ((q0 : Int) - ga * 18 - delta)) =
      al * (r0 : Int) + (-ev) * (q0 : Int) + (al * ((192 * delta - db) * 18 - dc) + ev * (ga * 18 + delta)) := by grind
  have heq2 : (be * ((r0 : Int) + (192 * delta - db) * 18 - dc) - eu * ((q0 : Int) - ga * 18 - delta)) =
      be * (r0 : Int) + (-eu) * (q0 : Int) + (be * ((192 * delta - db) * 18 - dc) + eu * (ga * 18 + delta)) := by grind
  rw [heq1, heq2, ← h1, ← h2]

private theorem mask_m2_sound (w : WitnessSpec) (hwf : witnessWellFormed w = true)
    (q16 r16 : Nat) (hq : q16 < 16) (hr : r16 < 16)
    (hm : (((w.m2 >>> (16 * q16 + r16)) &&& 1) == 1) = true) :
    wHitsMod w (q16 : Int) (r16 : Int) (w.d2 : Int) = true := by
  have hmod := hwf
  unfold witnessWellFormed at hmod
  simp only [Bool.and_eq_true] at hmod
  have hd2 : 0 < w.d2 := by
    have hm' := hmod.1.1.2
    unfold wModOk at hm'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm'
    rcases hm'.1.1.1.1.2 with ((h | h) | h) | h <;> omega
  unfold witnessWellFormed wMasksOk at hwf
  simp only [Bool.and_eq_true] at hwf
  have hall := List.all_eq_true.mp hwf.2.1.1 (q16, r16) ((gridPairs_mem 16 16 q16 r16).mpr ⟨hq, hr⟩)
  simp only [beq_iff_eq] at hall
  have hnat : wHitsModNat _ _ _ _ _ _ w.d2 q16 r16 = true := Eq.mp (congrArg (· = true) hall) hm
  have heq := wHitsModNat_eq (wAl w) (wBe w) (wGa w) (wdB w) (wdC w) (wEV w) (wEU w) w.delta w.d2 hd2 q16 r16
  unfold wHitsMod
  exact heq.symm.trans hnat

private theorem mask_m3_sound (w : WitnessSpec) (hwf : witnessWellFormed w = true)
    (q3 r3 : Nat) (hq : q3 < 3) (hr : r3 < 3) (hd3 : w.d3 = 3)
    (hm : (((w.m3 >>> (3 * q3 + r3)) &&& 1) == 1) = true) :
    wHitsMod w (q3 : Int) (r3 : Int) 3 = true := by
  unfold witnessWellFormed wMasksOk at hwf
  simp only [Bool.and_eq_true] at hwf
  have hall := List.all_eq_true.mp hwf.2.1.2 (q3, r3) ((gridPairs_mem 3 3 q3 r3).mpr ⟨hq, hr⟩)
  simp only [hd3, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
  have hnat : wHitsModNat _ _ _ _ _ _ 3 q3 r3 = true := Eq.mp (congrArg (· = true) hall) hm
  have heq := wHitsModNat_eq (wAl w) (wBe w) (wGa w) (wdB w) (wdC w) (wEV w) (wEU w) w.delta 3 (by omega) q3 r3
  unfold wHitsMod
  exact heq.symm.trans hnat

private theorem mask_m5_sound (w : WitnessSpec) (hwf : witnessWellFormed w = true)
    (q5 r5 : Nat) (hq : q5 < 5) (hr : r5 < 5) (hd5 : w.d5 = 5)
    (hm : (((w.m5 >>> (5 * q5 + r5)) &&& 1) == 1) = true) :
    wHitsMod w (q5 : Int) (r5 : Int) 5 = true := by
  unfold witnessWellFormed wMasksOk at hwf
  simp only [Bool.and_eq_true] at hwf
  have hall := List.all_eq_true.mp hwf.2.2 (q5, r5) ((gridPairs_mem 5 5 q5 r5).mpr ⟨hq, hr⟩)
  simp only [hd5, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
  have hnat : wHitsModNat _ _ _ _ _ _ 5 q5 r5 = true := Eq.mp (congrArg (· = true) hall) hm
  have heq := wHitsModNat_eq (wAl w) (wBe w) (wGa w) (wdB w) (wdC w) (wEV w) (wEU w) w.delta 5 (by omega) q5 r5
  unfold wHitsMod
  exact heq.symm.trans hnat

theorem profileResidues_sound (ws : List WitnessSpec)
    (hwf : ∀ w ∈ ws, witnessWellFormed w = true)
    (q0 r0 : Nat) (hm : (q0, r0) ∈ profileResidues ws) :
    q0 < 240 ∧ r0 < 240 ∧
    ∃ w ∈ ws,
      wHitsMod w ((q0 % 16 : Nat) : Int) ((r0 % 16 : Nat) : Int) (w.d2 : Int) = true ∧
      wHitsMod w ((q0 % 3 : Nat) : Int) ((r0 % 3 : Nat) : Int) (w.d3 : Int) = true ∧
      wHitsMod w ((q0 % 5 : Nat) : Int) ((r0 % 5 : Nat) : Int) (w.d5 : Int) = true := by
  unfold profileResidues at hm
  rcases List.mem_flatMap.mp hm with ⟨p16, hp16, hcell⟩
  have ⟨hq16, hr16⟩ := (gridPairs_mem 16 16 p16.1 p16.2).mp hp16
  have hb := crtCellResidues_mem_bounds ws p16.1 p16.2 q0 r0 hq16 hr16 hcell
  refine ⟨hb.1, hb.2.1, ?_⟩
  unfold crtCellResidues at hcell; dsimp only at hcell
  split at hcell
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨w, hw_pass, hw11⟩
    have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_pass
    simp only [Bool.and_eq_true, beq_iff_eq] at hw11
    refine ⟨w, hw_ws, ?_, ?_, ?_⟩
    · rw [hb.2.2.1, hb.2.2.2]
      exact mask_m2_sound w (hwf w hw_ws) p16.1 p16.2 hq16 hr16 hw_d2
    · rw [hw11.1]; exact wHitsMod_one w _ _
    · rw [hw11.2]; exact wHitsMod_one w _ _
  · rcases List.mem_append.mp hcell with hA | hB
    · rcases List.mem_flatMap.mp hA with ⟨p3, hp3, hmap⟩
      rcases List.mem_map.mp hmap with ⟨p5, hp5, heq⟩
      have hp3b := (gridPairs_mem 3 3 p3.1 p3.2).mp (List.mem_filter.mp hp3).1
      have hp3ok := (List.mem_filter.mp hp3).2
      have ⟨hq_eq, hr_eq⟩ := Prod.mk.inj heq
      have hq3 : q0 % 3 = p3.1 := by rw [← hq_eq]; exact crt240_mod3 _ _ _ hp3b.1
      have hr3 : r0 % 3 = p3.2 := by rw [← hr_eq]; exact crt240_mod3 _ _ _ hp3b.2
      rcases testBit_lor_foldl_3 _ (3 * p3.1 + p3.2) 0 hp3ok with hzero | ⟨w, hw_pass, hd3eq, hm3⟩
      · simp [Nat.zero_shiftRight] at hzero
      · have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_pass
        have hwf_w := hwf w hw_ws
        have hwf_w' := hwf_w
        unfold witnessWellFormed wModOk at hwf_w
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_iff_eq, beq_eq_false_iff_ne] at hwf_w
        have hd5eq : w.d5 = 1 := by omega
        refine ⟨w, hw_ws, ?_, ?_, ?_⟩
        · rw [hb.2.2.1, hb.2.2.2]
          exact mask_m2_sound w hwf_w' p16.1 p16.2 hq16 hr16 hw_d2
        · rw [hq3, hr3, hd3eq]
          exact mask_m3_sound w hwf_w' p3.1 p3.2 hp3b.1 hp3b.2 hd3eq hm3
        · rw [hd5eq]; exact wHitsMod_one w _ _
    · rcases List.mem_flatMap.mp hB with ⟨p3, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨p5, hp5, heq⟩
      have hp5b := (gridPairs_mem 5 5 p5.1 p5.2).mp (List.mem_filter.mp hp5).1
      have hp5ok := (List.mem_filter.mp hp5).2
      have ⟨hq_eq, hr_eq⟩ := Prod.mk.inj heq
      have hq5 : q0 % 5 = p5.1 := by rw [← hq_eq]; exact crt240_mod5 _ _ _ hp5b.1
      have hr5 : r0 % 5 = p5.2 := by rw [← hr_eq]; exact crt240_mod5 _ _ _ hp5b.2
      rcases testBit_lor_foldl_5 _ (5 * p5.1 + p5.2) 0 hp5ok with hzero | ⟨w, hw_pass, hd5eq, hm5⟩
      · simp [Nat.zero_shiftRight] at hzero
      · have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_pass
        have hwf_w := hwf w hw_ws
        have hwf_w' := hwf_w
        unfold witnessWellFormed wModOk at hwf_w
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_iff_eq, beq_eq_false_iff_ne] at hwf_w
        have hd3eq : w.d3 = 1 := by omega
        refine ⟨w, hw_ws, ?_, ?_, ?_⟩
        · rw [hb.2.2.1, hb.2.2.2]
          exact mask_m2_sound w hwf_w' p16.1 p16.2 hq16 hr16 hw_d2
        · rw [hd3eq]; exact wHitsMod_one w _ _
        · rw [hq5, hr5, hd5eq]
          exact mask_m5_sound w hwf_w' p5.1 p5.2 hp5b.1 hp5b.2 hd5eq hm5

-- ============================================================================
-- SECTION 6: TRAPEZOID CONVEXITY, 240x240 TILING (SCALE 45), DISJOINTNESS & AREA
-- ============================================================================

structure TrapSpec where
  x0     : Nat
  x1     : Nat
  y0l    : Nat
  y1l    : Nat
  y0h    : Nat
  y1h    : Nat
  profId : Nat
  deriving Repr

def trapValid (T : TrapSpec) : Bool :=
  (T.x0 < T.x1) && (T.x1 <= 17280) &&
  (T.y0l <= T.y0h) && (T.y0h <= 8640) &&
  (T.y1l <= T.y1h) && (T.y1h <= 8640)

def trapLoNum (T : TrapSpec) (t : Nat) (q45 : Int) : Int :=
  (T.y0l : Int) * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) +
  ((T.y1l : Int) - (T.y0l : Int)) * (q45 - (T.x0 : Int) * (t : Int))

def trapHiNum (T : TrapSpec) (t : Nat) (q45 : Int) : Int :=
  (T.y0h : Int) * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) +
  ((T.y1h : Int) - (T.y0h : Int)) * (q45 - (T.x0 : Int) * (t : Int))

private theorem trap_convex_bound (T : TrapSpec) (t : Nat) (A B C q45 r45 : Int)
    (hdx : T.x0 < T.x1)
    (hc0l : A * (T.x0 : Int) + B * (T.y0l : Int) ≤ C)
    (hc0h : A * (T.x0 : Int) + B * (T.y0h : Int) ≤ C)
    (hc1l : A * (T.x1 : Int) + B * (T.y1l : Int) ≤ C)
    (hc1h : A * (T.x1 : Int) + B * (T.y1h : Int) ≤ C)
    (hq0 : (T.x0 : Int) * (t : Int) ≤ q45)
    (hq1 : q45 ≤ (T.x1 : Int) * (t : Int))
    (hr0 : trapLoNum T t q45 ≤ r45 * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : r45 * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t q45) :
    A * q45 + B * r45 ≤ C * (t : Int) := by
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  have hdxp : 0 < dx := by dsimp only [dx]; omega
  let lam : Int := q45 - (T.x0 : Int) * (t : Int)
  let mu : Int := (T.x1 : Int) * (t : Int) - q45
  have hlam : 0 ≤ lam := by omega
  have hmu : 0 ≤ mu := by omega
  have hlmu : lam + mu = dx * (t : Int) := by
    have hdx_eq : dx = (T.x1 : Int) - (T.x0 : Int) := by dsimp only [dx]; omega
    rw [hdx_eq]; dsimp only [lam, mu]; grind
  have hq_comb : q45 * dx = mu * (T.x0 : Int) + lam * (T.x1 : Int) := by
    dsimp only [lam, mu, dx]; grind
  have hlo_comb : trapLoNum T t q45 = mu * (T.y0l : Int) + lam * (T.y1l : Int) := by
    unfold trapLoNum; dsimp only [lam, mu, dx]; grind
  have hhi_comb : trapHiNum T t q45 = mu * (T.y0h : Int) + lam * (T.y1h : Int) := by
    unfold trapHiNum; dsimp only [lam, mu, dx]; grind
  have hbd_lo : A * (q45 * dx) + B * trapLoNum T t q45 ≤ C * (dx * (t : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hc0l hmu
    have h2 := Int.mul_le_mul_of_nonneg_left hc1l hlam
    rw [hq_comb, hlo_comb, ← hlmu]; grind
  have hbd_hi : A * (q45 * dx) + B * trapHiNum T t q45 ≤ C * (dx * (t : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hc0h hmu
    have h2 := Int.mul_le_mul_of_nonneg_left hc1h hlam
    rw [hq_comb, hhi_comb, ← hlmu]; grind
  have hmul : (A * q45 + B * r45) * dx ≤ (C * (t : Int)) * dx := by
    by_cases hB : 0 ≤ B
    · have hBr := Int.mul_le_mul_of_nonneg_left hr1 hB; grind
    · have hBr := Int.mul_le_mul_of_nonneg_left hr0 (by omega : 0 ≤ -B); grind
  by_cases hok : A * q45 + B * r45 ≤ C * (t : Int)
  · exact hok
  · have := Int.mul_le_mul_of_nonneg_right (by omega : C * (t : Int) + 1 ≤ A * q45 + B * r45) (by omega : 0 ≤ dx)
    grind

theorem trap_interior_linear_slack (T : TrapSpec) (t : Nat) (A B C q r : Int)
    (hdx : T.x0 < T.x1)
    (hc0l : A * (T.x0 : Int) + B * (T.y0l : Int) ≤ C)
    (hc0h : A * (T.x0 : Int) + B * (T.y0h : Int) ≤ C)
    (hc1l : A * (T.x1 : Int) + B * (T.y1l : Int) ≤ C)
    (hc1h : A * (T.x1 : Int) + B * (T.y1h : Int) ≤ C)
    (hq0 : (T.x0 : Int) * (t : Int) + 23040 ≤ 45 * q)
    (hq1 : 45 * q + 23040 ≤ (T.x1 : Int) * (t : Int))
    (hr0 : trapLoNum T t (45 * q) + 23040 * ((T.x1 - T.x0 : Nat) : Int) ≤ 45 * r * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : (45 * r + 23040) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t (45 * q)) :
    45 * (A * q + B * r) + (45 * ((if B != 0 then B.natAbs else A.natAbs) * 512 : Nat) : Int) ≤ C * (t : Int) := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero] at hc0l hc1l ⊢
    have hlin : ∀ q' : Int, (T.x0 : Int) * (t : Int) ≤ q' → q' ≤ (T.x1 : Int) * (t : Int) → A * q' ≤ C * (t : Int) := by
      intro q' h1 h2
      let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
      have hdxp : 0 < dx := by dsimp only [dx]; omega
      let lam : Int := q' - (T.x0 : Int) * (t : Int)
      let mu : Int := (T.x1 : Int) * (t : Int) - q'
      have hmul1 := Int.mul_le_mul_of_nonneg_left hc0l (by omega : 0 ≤ mu)
      have hmul2 := Int.mul_le_mul_of_nonneg_left hc1l (by omega : 0 ≤ lam)
      have hcomb : (A * q') * dx ≤ (C * (t : Int)) * dx := by
        have : (A * q') * dx = mu * (A * (T.x0 : Int)) + lam * (A * (T.x1 : Int)) := by dsimp only [lam, mu, dx]; grind
        have : (C * (t : Int)) * dx = mu * C + lam * C := by dsimp only [lam, mu, dx]; grind
        omega
      by_cases hok : A * q' ≤ C * (t : Int)
      · exact hok
      · have := Int.mul_le_mul_of_nonneg_right (by omega : C * (t : Int) + 1 ≤ A * q') (by omega : 0 ≤ dx)
        grind
    by_cases hA : 0 ≤ A
    · have h := hlin (45 * q + 23040) (by omega) (by omega)
      have : ((45 * (A.natAbs * 512) : Nat) : Int) = A * 23040 := by omega
      grind
    · have h := hlin (45 * q - 23040) (by omega) (by omega)
      have : ((45 * (A.natAbs * 512) : Nat) : Int) = (-A) * 23040 := by omega
      grind
  · have hBne : (B != 0) = true := bne_iff_ne.mpr hB0
    simp only [hBne, ↓reduceIte]
    by_cases hBp : 0 < B
    · have h := trap_convex_bound T t A B C (45 * q) (45 * r + 23040) hdx hc0l hc0h hc1l hc1h (by omega) (by omega)
        (by grind) hr1
      have : ((45 * (B.natAbs * 512) : Nat) : Int) = B * 23040 := by omega
      grind
    · have hBn : B < 0 := by omega
      have h := trap_convex_bound T t A B C (45 * q) (45 * r - 23040) hdx hc0l hc0h hc1l hc1h (by omega) (by omega)
        (by grind) (by grind)
      have : ((45 * (B.natAbs * 512) : Nat) : Int) = (-B) * 23040 := by omega
      grind

theorem witness_of_trap_interior (w : WitnessSpec) (T : TrapSpec) (n q r : Nat) (hn : 6912 ≤ n)
    (hwf : witnessWellFormed w = true)
    (hdx : T.x0 < T.x1)
    (hc0l : wCornerOk w T.x0 T.y0l = true) (hc0h : wCornerOk w T.x0 T.y0h = true)
    (hc1l : wCornerOk w T.x1 T.y1l = true) (hc1h : wCornerOk w T.x1 T.y1h = true)
    (hc2 : wHitsMod w ((q % 16 : Nat) : Int) ((r % 16 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true)
    (hq0 : (T.x0 : Int) * (tParam n : Int) + 23040 ≤ 45 * (q : Int))
    (hq1 : 45 * (q : Int) + 23040 ≤ (T.x1 : Int) * (tParam n : Int))
    (hr0 : trapLoNum T (tParam n) (45 * (q : Int)) + 23040 * ((T.x1 - T.x0 : Nat) : Int) ≤ 45 * (r : Int) * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : (45 * (r : Int) + 23040) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T (tParam n) (45 * (q : Int))) :
    IsConsecSum n (piT4G24 n) (192 * tParam n * q + r) := by
  let t := tParam n
  let u := famOfId w.uid; let v := famOfId w.vid
  let AI : Int := -wSgn w * wEV w; let BI : Int := wSgn w * wAl w
  let CI0 : Int := wSgn w * (wAl w * (192 * w.delta - wdB w) + wEV w * wGa w)
  let AJ : Int := -wSgn w * wEU w; let BJ : Int := wSgn w * wBe w
  let CJ0 : Int := wSgn w * (wBe w * (192 * w.delta - wdB w) + wEU w * wGa w)
  have hMI : ∀ (k : Nat) (qq rr : Int), wMacroI w k qq rr = AI * qq + BI * rr + CI0 * (k : Int) := by
    intro k qq rr; unfold wMacroI; dsimp only [AI, BI, CI0]; grind
  have hMJ : ∀ (k : Nat) (qq rr : Int), wMacroJ w k qq rr = AJ * qq + BJ * rr + CJ0 * (k : Int) := by
    intro k qq rr; unfold wMacroJ; dsimp only [AJ, BJ, CJ0]; grind
  unfold wCornerOk at hc0l hc0h hc1l hc1h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0l hc0h hc1l hc1h
  have hneg_sl : ∀ (A B : Int),
      (45 * ((if (-B != 0) then (-B).natAbs else (-A).natAbs) * 512 : Nat) : Int) =
      (45 * ((if (B != 0) then B.natAbs else A.natAbs) * 512 : Nat) : Int) := by
    intro A B
    have h1 : (-B != 0) = (B != 0) := by
      by_cases h : B = 0
      · subst h; decide
      · rw [bne_iff_ne.mpr (by omega : -B ≠ 0), bne_iff_ne.mpr h]
    rw [h1, Int.natAbs_neg, Int.natAbs_neg]
  have hlo_c : ∀ (A B C0 L xx yy : Int),
      L ≤ A * xx + B * yy + C0 * (45 : Nat) → (-A) * xx + (-B) * yy ≤ 45 * C0 - L := by
    intro A B C0 L xx yy h; simp only [Int.neg_mul]; omega
  have hhi_c : ∀ (A B C0 H xx yy : Int),
      A * xx + B * yy + C0 * (45 : Nat) ≤ H → A * xx + B * yy ≤ H - 45 * C0 := by
    intro A B C0 H xx yy h; omega
  have hlo_end : ∀ (A B C0 sl : Int) (s : Nat) (ad qq rr : Int),
      45 * ((-A) * qq + (-B) * rr) + 45 * sl ≤ (45 * C0 - (45 * (s : Int)) * ad) * (t : Int) →
      ((s * t : Nat) : Int) * ad + sl ≤ A * qq + B * rr + C0 * (t : Int) := by
    intro A B C0 sl s ad qq rr h
    have hcast : ((s * t : Nat) : Int) * ad = (s : Int) * ad * (t : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (t : Int) ad, ← Int.mul_assoc]
    have hdiv : 45 * (((s * t : Nat) : Int) * ad + sl) ≤ 45 * (A * qq + B * rr + C0 * (t : Int)) := by
      rw [hcast]; grind
    omega
  have hhi_end : ∀ (A B C0 sl : Int) (s : Nat) (ad qq rr : Int),
      45 * (A * qq + B * rr) + 45 * sl ≤ ((45 * (s : Int)) * ad - 45 * C0) * (t : Int) →
      A * qq + B * rr + C0 * (t : Int) + sl ≤ ((s * t : Nat) : Int) * ad := by
    intro A B C0 sl s ad qq rr h
    have hcast : ((s * t : Nat) : Int) * ad = (s : Int) * ad * (t : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (t : Int) ad, ← Int.mul_assoc]
    have hdiv : 45 * (A * qq + B * rr + C0 * (t : Int) + sl) ≤ 45 * (((s * t : Nat) : Int) * ad) := by
      rw [hcast]; grind
    omega
  refine witness_achieves_sum w n q r hn hwf hc2 hc3 hc5 ?_ ?_ ?_ ?_ ?_
  · have h0 := trap_interior_linear_slack T t (-AI) (-BI) (45 * CI0 - (45 * (u.loS : Int)) * wAbsDet w) q r hdx
      (hlo_c AI BI CI0 _ _ _ (by have := hc0l.1.1.1; rw [hMI 45] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc0h.1.1.1; rw [hMI 45] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc1l.1.1.1; rw [hMI 45] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc1h.1.1.1; rw [hMI 45] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hneg_sl] at h0; rw [hMI t]
    exact hlo_end AI BI CI0 (wSlackI w) u.loS (wAbsDet w) q r h0
  · have h0 := trap_interior_linear_slack T t AI BI ((45 * (u.hiS : Int)) * wAbsDet w - 45 * CI0) q r hdx
      (hhi_c AI BI CI0 _ _ _ (by have := hc0l.1.1.2; rw [hMI 45] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc0h.1.1.2; rw [hMI 45] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc1l.1.1.2; rw [hMI 45] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc1h.1.1.2; rw [hMI 45] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hMI t]
    exact hhi_end AI BI CI0 (wSlackI w) u.hiS (wAbsDet w) q r h0
  · have h0 := trap_interior_linear_slack T t (-AJ) (-BJ) (45 * CJ0 - (45 * (v.loS : Int)) * wAbsDet w) q r hdx
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc0l.1.2.1; rw [hMJ 45] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc0h.1.2.1; rw [hMJ 45] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc1l.1.2.1; rw [hMJ 45] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc1h.1.2.1; rw [hMJ 45] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hneg_sl] at h0; rw [hMJ t]
    exact hlo_end AJ BJ CJ0 (wSlackJ w) v.loS (wAbsDet w) q r h0
  · have h0 := trap_interior_linear_slack T t AJ BJ ((45 * (v.hiS : Int)) * wAbsDet w - 45 * CJ0) q r hdx
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc0l.1.2.2; rw [hMJ 45] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc0h.1.2.2; rw [hMJ 45] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc1l.1.2.2; rw [hMJ 45] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc1h.1.2.2; rw [hMJ 45] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hMJ t]
    exact hhi_end AJ BJ CJ0 (wSlackJ w) v.hiS (wAbsDet w) q r h0
  · intro hsg
    have hbe : ((famOfId w.uid).grp == (famOfId w.vid).grp) = true := beq_iff_eq.mpr hsg
    have hp0l := hc0l.2; have hp0h := hc0h.2; have hp1l := hc1l.2; have hp1h := hc1h.2
    simp only [hbe, ↓reduceIte] at hp0l hp0h hp1l hp1h
    let AP : Int := (u.pslope : Int) * AI - (v.pslope : Int) * AJ
    let BP : Int := (u.pslope : Int) * BI - (v.pslope : Int) * BJ
    let CP : Int := (v.pslope : Int) * (45 * CJ0) - (u.pslope : Int) * (45 * CI0) -
                    (45 * ((u.pbase : Int) - (v.pbase : Int))) * wAbsDet w
    have mul_add3 : ∀ (p a x b y c z : Int),
        p * (a * x + b * y + c * z) = p * a * x + p * b * y + p * c * z := by
      intro p a x b y c z; grind
    have hp_c : ∀ (xx yy : Int),
        (45 * ((u.pbase : Int) - (v.pbase : Int))) * wAbsDet w +
        (u.pslope : Int) * (AI * xx + BI * yy + CI0 * (45 : Nat)) ≤
        (v.pslope : Int) * (AJ * xx + BJ * yy + CJ0 * (45 : Nat)) →
        AP * xx + BP * yy ≤ CP := by
      intro xx yy h
      have hL := mul_add3 (u.pslope : Int) AI xx BI yy CI0 (45 : Nat)
      have hR := mul_add3 (v.pslope : Int) AJ xx BJ yy CJ0 (45 : Nat)
      have hA : AP * xx = (u.pslope : Int) * AI * xx - (v.pslope : Int) * AJ * xx := Int.sub_mul _ _ _
      have hB : BP * yy = (u.pslope : Int) * BI * yy - (v.pslope : Int) * BJ * yy := Int.sub_mul _ _ _
      rw [hL, hR] at h
      rw [hA, hB]
      dsimp only [CP]; grind
    have h0 := trap_interior_linear_slack T t AP BP CP q r hdx
      (hp_c _ _ (by rw [hMI 45, hMJ 45] at hp0l; exact hp0l))
      (hp_c _ _ (by rw [hMI 45, hMJ 45] at hp0h; exact hp0h))
      (hp_c _ _ (by rw [hMI 45, hMJ 45] at hp1l; exact hp1l))
      (hp_c _ _ (by rw [hMI 45, hMJ 45] at hp1h; exact hp1h)) hq0 hq1 hr0 hr1
    rw [hMI t, hMJ t]
    have hL := mul_add3 (u.pslope : Int) AI q BI r CI0 (t : Int)
    have hR := mul_add3 (v.pslope : Int) AJ q BJ r CJ0 (t : Int)
    have hA : AP * q = (u.pslope : Int) * AI * q - (v.pslope : Int) * AJ * q := Int.sub_mul _ _ _
    have hB : BP * r = (u.pslope : Int) * BI * r - (v.pslope : Int) * BJ * r := Int.sub_mul _ _ _
    have hC : CP * (t : Int) = 45 * (((v.pslope : Int) * CJ0 - (u.pslope : Int) * CI0 - ((u.pbase : Int) - (v.pbase : Int)) * wAbsDet w) * (t : Int)) := by
      dsimp only [CP]; grind
    have hdiv : 45 * (((u.pbase : Int) - (v.pbase : Int)) * (t : Int) * wAbsDet w +
                (u.pslope : Int) * (AI * q + BI * r + CI0 * (t : Int)) + wSlackP w) ≤
                45 * ((v.pslope : Int) * (AJ * q + BJ * r + CJ0 * (t : Int))) := by
      change 45 * (AP * q + BP * r) + 45 * wSlackP w ≤ CP * (t : Int) at h0
      rw [hC, hA, hB] at h0; grind
    dsimp only [u, v, t] at hdiv ⊢
    omega

def trapUMin (T : TrapSpec) (t : Nat) : Nat := (T.x0 * t + 33839) / 10800
def trapUMax (T : TrapSpec) (t : Nat) : Nat := (T.x1 * t - 33840) / 10800

def trapVMin (T : TrapSpec) (t u : Nat) : Nat :=
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  let loL := trapLoNum T t (10800 * (u : Int))
  let loR := trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
  let loM := if loL ≤ loR then loR else loL
  ((loM + 33840 * dx - 1) / (10800 * dx)).toNat

def trapVMax (T : TrapSpec) (t u : Nat) : Nat :=
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  let hiL := trapHiNum T t (10800 * (u : Int))
  let hiR := trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
  let hiM := if hiL ≤ hiR then hiL else hiR
  let num := hiM - 23040 * dx
  if num ≤ 0 then 0 else (num / (10800 * dx)).toNat

def trapTiles (T : TrapSpec) (t : Nat) : List (Nat × Nat) :=
  let u0 := trapUMin T t
  let u1 := trapUMax T t
  (List.range (u1 - u0)).flatMap fun du =>
    let u := u0 + du
    let v0 := trapVMin T t u
    let v1 := trapVMax T t u
    (List.range (v1 - v0)).map fun dv => (u, v0 + dv)

theorem trapTiles_nodup (T : TrapSpec) (t : Nat) : (trapTiles T t).Nodup := by
  unfold trapTiles
  refine nodup_flatMap List.nodup_range (fun du _ => ?_) (fun a _ b _ hne y hy1 hy2 => ?_)
  · exact nodup_map_of_inj (fun dv => (trapUMin T t + du, trapVMin T t (trapUMin T t + du) + dv))
      (fun _ _ h => by have := (Prod.mk.inj h).2; omega) List.nodup_range
  · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨_, _, h2⟩
    have := (Prod.mk.inj h2).1; omega

theorem tile_mem_interior (T : TrapSpec) (t u v q0 r0 : Nat)
    (hval : trapValid T = true)
    (htile : (u, v) ∈ trapTiles T t) (hq0 : q0 < 240) (hr0 : r0 < 240) :
    let q : Nat := 240 * u + q0
    let r : Nat := 240 * v + r0
    (T.x0 : Int) * (t : Int) + 23040 ≤ 45 * (q : Int) ∧
    45 * (q : Int) + 23040 ≤ (T.x1 : Int) * (t : Int) ∧
    trapLoNum T t (45 * (q : Int)) + 23040 * ((T.x1 - T.x0 : Nat) : Int) ≤ 45 * (r : Int) * ((T.x1 - T.x0 : Nat) : Int) ∧
    (45 * (r : Int) + 23040) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t (45 * (q : Int)) ∧
    q < 384 * t ∧ r < 192 * t := by
  unfold trapValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨hdx, hx1⟩, hy0⟩, hy0h⟩, hy1⟩, hy1h⟩
  unfold trapTiles at htile
  rcases List.mem_flatMap.mp htile with ⟨du, hdu, hm2⟩
  rcases List.mem_map.mp hm2 with ⟨dv, hdv, heq⟩
  have ⟨hu_eq, hv_eq⟩ := Prod.mk.inj heq
  have hdu_lt := List.mem_range.mp hdu
  have hdv_lt := List.mem_range.mp hdv
  rw [hu_eq] at hv_eq hdv_lt
  have hu_lo : T.x0 * t + 23040 ≤ 10800 * u := by unfold trapUMin at hu_eq; omega
  have hu_hi : 10800 * (u + 1) + 23040 ≤ T.x1 * t := by unfold trapUMax at hdu_lt; omega
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  have hdxp : 0 < dx := by dsimp only [dx]; omega
  have hTdx : 0 < 10800 * dx := by omega
  have hlo_nn : 0 ≤ trapLoNum T t (10800 * (u : Int)) ∧ 0 ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) := by
    constructor
    · unfold trapLoNum
      have h1 : 0 ≤ (10800 * (u : Int) - (T.x0 : Int) * (t : Int)) := by omega
      have h2 : 0 ≤ ((T.x1 : Int) * (t : Int) - 10800 * (u : Int)) := by omega
      have hcomb : (T.y0l : Int) * dx * (t : Int) + ((T.y1l : Int) - (T.y0l : Int)) * (10800 * (u : Int) - (T.x0 : Int) * (t : Int)) =
          ((T.x1 : Int) * (t : Int) - 10800 * (u : Int)) * (T.y0l : Int) +
          (10800 * (u : Int) - (T.x0 : Int) * (t : Int)) * (T.y1l : Int) := by dsimp only [dx]; grind
      have := Int.mul_nonneg h2 (by omega : (0 : Int) ≤ (T.y0l : Int))
      have := Int.mul_nonneg h1 (by omega : (0 : Int) ≤ (T.y1l : Int))
      dsimp only [dx] at hcomb; omega
    · unfold trapLoNum
      have h1 : 0 ≤ (10800 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) := by omega
      have h2 : 0 ≤ ((T.x1 : Int) * (t : Int) - 10800 * ((u + 1 : Nat) : Int)) := by omega
      have hcomb : (T.y0l : Int) * dx * (t : Int) + ((T.y1l : Int) - (T.y0l : Int)) * (10800 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) =
          ((T.x1 : Int) * (t : Int) - 10800 * ((u + 1 : Nat) : Int)) * (T.y0l : Int) +
          (10800 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) * (T.y1l : Int) := by dsimp only [dx]; grind
      have := Int.mul_nonneg h2 (by omega : (0 : Int) ≤ (T.y0l : Int))
      have := Int.mul_nonneg h1 (by omega : (0 : Int) ≤ (T.y1l : Int))
      dsimp only [dx] at hcomb; omega
  have hv_lo : (if trapLoNum T t (10800 * (u : Int)) ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
                then trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) else trapLoNum T t (10800 * (u : Int))) +
               23040 * dx ≤ (10800 * (v : Int)) * dx := by
    have hvge : trapVMin T t u ≤ v := by omega
    unfold trapVMin at hvge; dsimp only at hvge
    let loM := if trapLoNum T t (10800 * (u : Int)) ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
               then trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) else trapLoNum T t (10800 * (u : Int))
    have hvge' : ((loM + 33840 * dx - 1) / (10800 * dx)).toNat ≤ v := hvge
    have hloM_nn : 0 ≤ loM := by dsimp only [loM]; split <;> omega
    have hq_nn : 0 ≤ (loM + 33840 * dx - 1) / (10800 * dx) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv := Int.mul_ediv_add_emod (loM + 33840 * dx - 1) (10800 * dx)
    have hrem : (loM + 33840 * dx - 1) % (10800 * dx) < 10800 * dx := Int.emod_lt_of_pos _ hTdx
    have h1 : loM + 23040 * dx ≤ (10800 * dx) * ((loM + 33840 * dx - 1) / (10800 * dx)) := by omega
    have h2 : (10800 * dx) * ((loM + 33840 * dx - 1) / (10800 * dx)) ≤ (10800 * dx) * (v : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    change loM + 23040 * dx ≤ (10800 * (v : Int)) * dx; grind
  have hv_hi : (10800 * ((v + 1 : Nat) : Int) + 23040) * dx ≤
               (if trapHiNum T t (10800 * (u : Int)) ≤ trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
                then trapHiNum T t (10800 * (u : Int)) else trapHiNum T t (10800 * ((u + 1 : Nat) : Int))) := by
    have hvlt : v + 1 ≤ trapVMax T t u := by omega
    unfold trapVMax at hvlt; dsimp only at hvlt
    let hiM := if trapHiNum T t (10800 * (u : Int)) ≤ trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
               then trapHiNum T t (10800 * (u : Int)) else trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
    have hvlt' : v + 1 ≤ (if hiM - 23040 * dx ≤ 0 then 0 else ((hiM - 23040 * dx) / (10800 * dx)).toNat) := hvlt
    change (10800 * ((v + 1 : Nat) : Int) + 23040) * dx ≤ hiM
    by_cases hneg : hiM - 23040 * dx ≤ 0
    · simp only [hneg, ↓reduceIte] at hvlt'; omega
    · simp only [hneg, ↓reduceIte] at hvlt'
      have hdiv := Int.mul_ediv_add_emod (hiM - 23040 * dx) (10800 * dx)
      have hrem : 0 ≤ (hiM - 23040 * dx) % (10800 * dx) := Int.emod_nonneg _ (by omega)
      have hq_nn : 0 ≤ (hiM - 23040 * dx) / (10800 * dx) := Int.ediv_nonneg (by omega) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_left (by omega : ((v + 1 : Nat) : Int) ≤ (hiM - 23040 * dx) / (10800 * dx)) (by omega : 0 ≤ 10800 * dx)
      grind
  let q45 : Int := (45 * (240 * u + q0) : Nat)
  have hlo_q : trapLoNum T t q45 ≤
      (if trapLoNum T t (10800 * (u : Int)) ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
       then trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) else trapLoNum T t (10800 * (u : Int))) := by
    let X := trapLoNum T t (10800 * (u : Int))
    let Y := trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
    have hlin : 240 * trapLoNum T t q45 = (240 - (q0 : Int)) * X + (q0 : Int) * Y := by
      unfold trapLoNum; dsimp only [X, Y, q45, trapLoNum]; grind
    change trapLoNum T t q45 ≤ (if X ≤ Y then Y else X)
    split
    · rename_i hXY; have := Int.mul_le_mul_of_nonneg_left hXY (by omega : 0 ≤ 240 - (q0 : Int)); grind
    · rename_i hYX; have := Int.mul_le_mul_of_nonneg_left (by omega : Y ≤ X) (by omega : 0 ≤ (q0 : Int)); grind
  have hhi_q :
      (if trapHiNum T t (10800 * (u : Int)) ≤ trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
       then trapHiNum T t (10800 * (u : Int)) else trapHiNum T t (10800 * ((u + 1 : Nat) : Int))) ≤
      trapHiNum T t q45 := by
    let X := trapHiNum T t (10800 * (u : Int))
    let Y := trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
    have hlin : 240 * trapHiNum T t q45 = (240 - (q0 : Int)) * X + (q0 : Int) * Y := by
      unfold trapHiNum; dsimp only [X, Y, q45, trapHiNum]; grind
    change (if X ≤ Y then X else Y) ≤ trapHiNum T t q45
    split
    · rename_i hXY; have := Int.mul_le_mul_of_nonneg_left hXY (by omega : 0 ≤ (q0 : Int)); grind
    · rename_i hYX; have := Int.mul_le_mul_of_nonneg_left (by omega : Y ≤ X) (by omega : 0 ≤ 240 - (q0 : Int)); grind
  have hhi_cap : trapHiNum T t q45 ≤ (8640 * (t : Int)) * dx := by
    unfold trapHiNum
    have h1 : 0 ≤ q45 - (T.x0 : Int) * (t : Int) := by dsimp only [q45]; omega
    have h2 : 0 ≤ (T.x1 : Int) * (t : Int) - q45 := by dsimp only [q45]; omega
    have hcomb : (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q45 - (T.x0 : Int) * (t : Int)) =
        ((T.x1 : Int) * (t : Int) - q45) * (T.y0h : Int) + (q45 - (T.x0 : Int) * (t : Int)) * (T.y1h : Int) := by
      dsimp only [dx]; grind
    have hle1 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y0h : Int) ≤ 8640) h2
    have hle2 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y1h : Int) ≤ 8640) h1
    have htot : ((T.x1 : Int) * (t : Int) - q45) * 8640 + (q45 - (T.x0 : Int) * (t : Int)) * 8640 = (8640 * (t : Int)) * dx := by
      dsimp only [dx]; grind
    change (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q45 - (T.x0 : Int) * (t : Int)) ≤ (8640 * (t : Int)) * dx
    rw [hcomb]; grind
  have hr_lt : 240 * v + r0 < 192 * t := by
    have hle_dx : (45 * ((240 * v + r0 : Nat) : Int)) * dx + 23040 * dx ≤ (8640 * (t : Int)) * dx := by
      have h1 : 45 * ((240 * v + r0 : Nat) : Int) + 23040 ≤ 10800 * ((v + 1 : Nat) : Int) + 23040 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ dx)
      grind
    by_cases hok : 240 * v + r0 < 192 * t
    · exact hok
    · have := Int.mul_le_mul_of_nonneg_right (by omega : (8640 * (t : Int)) ≤ 45 * ((240 * v + r0 : Nat) : Int)) (by omega : 0 ≤ dx)
      grind
  have hq_lt : 240 * u + q0 < 384 * t := by
    have hx1t := Nat.mul_le_mul_right t hx1; omega
  refine ⟨by omega, by omega, ?_, ?_, hq_lt, hr_lt⟩
  · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : 10800 * (v : Int) ≤ 45 * ((240 * v + r0 : Nat) : Int)) (by omega : 0 ≤ dx)
    have h2 : trapLoNum T t q45 + 23040 * dx ≤ (10800 * (v : Int)) * dx :=
      Int.le_trans (Int.add_le_add_right hlo_q (23040 * dx)) hv_lo
    dsimp only [dx, q45] at h1 h2 ⊢
    exact Int.le_trans h2 h1
  · have h1 : (45 * ((240 * v + r0 : Nat) : Int) + 23040) * dx ≤ (10800 * ((v + 1 : Nat) : Int) + 23040) * dx :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ dx)
    have h2 : (10800 * ((v + 1 : Nat) : Int) + 23040) * dx ≤ trapHiNum T t q45 :=
      Int.le_trans hv_hi hhi_q
    dsimp only [dx, q45] at h1 h2 ⊢
    exact Int.le_trans h1 h2

def trapsDisjoint (a b : TrapSpec) : Bool :=
  if a.x1 <= b.x0 || b.x1 <= a.x0 then true
  else if (a.y0h <= b.y0l && a.y0h <= b.y1l && a.y1h <= b.y0l && a.y1h <= b.y1l) ||
          (b.y0h <= a.y0l && b.y0h <= a.y1l && b.y1h <= a.y0l && b.y1h <= a.y1l) then true
  else
    let ox0 : Int := if a.x0 <= b.x0 then b.x0 else a.x0
    let ox1 : Int := if a.x1 <= b.x1 then a.x1 else b.x1
    let dxa : Int := ((a.x1 - a.x0 : Nat) : Int)
    let dxb : Int := ((b.x1 - b.x0 : Nat) : Int)
    let aLeB := fun (x : Int) =>
      ((a.y0h : Int) * dxa + ((a.y1h : Int) - (a.y0h : Int)) * (x - (a.x0 : Int))) * dxb <=
      ((b.y0l : Int) * dxb + ((b.y1l : Int) - (b.y0l : Int)) * (x - (b.x0 : Int))) * dxa
    let bLeA := fun (x : Int) =>
      ((b.y0h : Int) * dxb + ((b.y1h : Int) - (b.y0h : Int)) * (x - (b.x0 : Int))) * dxa <=
      ((a.y0l : Int) * dxa + ((a.y1l : Int) - (a.y0l : Int)) * (x - (a.x0 : Int))) * dxb
    (aLeB ox0 && aLeB ox1) || (bLeA ox0 && bLeA ox1)

private theorem trap_disj_pt_alg (y0h y1h x0a dxa y0l y1l x0b dxb x : Int) :
    ((y0h * dxa + (y1h - y0h) * (x - x0a)) * dxb) -
    ((y0l * dxb + (y1l - y0l) * (x - x0b)) * dxa) =
    (((y1h - y0h) * dxb - (y1l - y0l) * dxa) * x +
     ((y0h * dxa - (y1h - y0h) * x0a) * dxb - (y0l * dxb - (y1l - y0l) * x0b) * dxa)) := by
  grind

private theorem trap_disj_scaled_alg (y0h y1h x0a dxa y0l y1l x0b dxb t q45 : Int) :
    ((y0h * dxa * t + (y1h - y0h) * (q45 - x0a * t)) * dxb) -
    ((y0l * dxb * t + (y1l - y0l) * (q45 - x0b * t)) * dxa) =
    (((y1h - y0h) * dxb - (y1l - y0l) * dxa) * q45 +
     ((y0h * dxa - (y1h - y0h) * x0a) * dxb - (y0l * dxb - (y1l - y0l) * x0b) * dxa) * t) := by
  grind

private theorem trap_disj_strict_alg (r45 dxa dxb hiA loB : Int)
    (h1 : (r45 + 23040) * dxa * dxb ≤ hiA * dxb)
    (h2 : (loB + 23040 * dxb) * dxa ≤ r45 * dxb * dxa)
    (hpos : 0 < 23040 * dxa * dxb) :
    loB * dxa < hiA * dxb := by
  grind

theorem trapsDisjoint_sound (a b : TrapSpec) (t u v : Nat)
    (ha : trapValid a = true) (hb : trapValid b = true)
    (hdisj : trapsDisjoint a b = true)
    (hma : (u, v) ∈ trapTiles a t) (hmb : (u, v) ∈ trapTiles b t) : False := by
  have hia := tile_mem_interior a t u v 0 0 ha hma (by omega) (by omega)
  have hib := tile_mem_interior b t u v 0 0 hb hmb (by omega) (by omega)
  dsimp only at hia hib
  unfold trapValid at ha hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
  have hdxa : 0 < ((a.x1 - a.x0 : Nat) : Int) := by omega
  have hdxb : 0 < ((b.x1 - b.x0 : Nat) : Int) := by omega
  have htpos : 0 < t := by omega
  unfold trapsDisjoint at hdisj
  split at hdisj
  · rename_i hsep
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsep
    rcases hsep with h1 | h1
    · have := Int.mul_le_mul_of_nonneg_right (by omega : (a.x1 : Int) ≤ (b.x0 : Int)) (by omega : (0 : Int) ≤ (t : Int))
      omega
    · have := Int.mul_le_mul_of_nonneg_right (by omega : (b.x1 : Int) ≤ (a.x0 : Int)) (by omega : (0 : Int) ≤ (t : Int))
      omega
  · rename_i hnotsep
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hnotsep
    split at hdisj
    · rename_i hysep
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hysep
      let q45 : Int := 45 * ((240 * u + 0 : Nat) : Int)
      let r45 : Int := 45 * ((240 * v + 0 : Nat) : Int)
      let dxa : Int := ((a.x1 - a.x0 : Nat) : Int)
      let dxb : Int := ((b.x1 - b.x0 : Nat) : Int)
      have hhi_le : ∀ (T : TrapSpec) (M : Int),
          (T.x0 : Int) * (t : Int) ≤ q45 → q45 ≤ (T.x1 : Int) * (t : Int) →
          T.x0 < T.x1 → (T.y0h : Int) ≤ M → (T.y1h : Int) ≤ M →
          trapHiNum T t q45 ≤ M * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) := by
        intro T M hq0 hq1 hlt h0 h1
        unfold trapHiNum
        have h1m := Int.mul_le_mul_of_nonneg_right h0 (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - q45)
        have h2m := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ q45 - (T.x0 : Int) * (t : Int))
        have hd : ((T.x1 - T.x0 : Nat) : Int) = (T.x1 : Int) - (T.x0 : Int) := by omega
        rw [hd]; grind
      have hlo_ge : ∀ (T : TrapSpec) (M : Int),
          (T.x0 : Int) * (t : Int) ≤ q45 → q45 ≤ (T.x1 : Int) * (t : Int) →
          T.x0 < T.x1 → M ≤ (T.y0l : Int) → M ≤ (T.y1l : Int) →
          M * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) ≤ trapLoNum T t q45 := by
        intro T M hq0 hq1 hlt h0 h1
        unfold trapLoNum
        have h1m := Int.mul_le_mul_of_nonneg_right h0 (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - q45)
        have h2m := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ q45 - (T.x0 : Int) * (t : Int))
        have hd : ((T.x1 - T.x0 : Nat) : Int) = (T.x1 : Int) - (T.x0 : Int) := by omega
        rw [hd]; grind
      rcases hysep with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ | ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      · let M : Int := if a.y0h ≤ a.y1h then (a.y1h : Int) else (a.y0h : Int)
        have haM := hhi_le a M (by omega) (by omega) ha.1.1.1.1.1 (by dsimp only [M]; split <;> omega) (by dsimp only [M]; split <;> omega)
        have hbM := hlo_ge b M (by omega) (by omega) hb.1.1.1.1.1 (by dsimp only [M]; split <;> omega) (by dsimp only [M]; split <;> omega)
        have hle1 := Int.mul_le_mul_of_nonneg_right haM (by omega : 0 ≤ dxb)
        have hle2 := Int.mul_le_mul_of_nonneg_right hbM (by omega : 0 ≤ dxa)
        have h1s := Int.mul_le_mul_of_nonneg_right hia.2.2.2.1 (by omega : 0 ≤ dxb)
        have h2s := Int.mul_le_mul_of_nonneg_right hib.2.2.1 (by omega : 0 ≤ dxa)
        have hpos : 0 < 23040 * dxa * dxb := Int.mul_pos (Int.mul_pos (by omega) hdxa) hdxb
        have hstrict := trap_disj_strict_alg r45 dxa dxb (trapHiNum a t q45) (trapLoNum b t q45) h1s h2s hpos
        dsimp only [dxa, dxb] at hle1 hle2 hstrict; grind
      · let M : Int := if b.y0h ≤ b.y1h then (b.y1h : Int) else (b.y0h : Int)
        have hbM := hhi_le b M (by omega) (by omega) hb.1.1.1.1.1 (by dsimp only [M]; split <;> omega) (by dsimp only [M]; split <;> omega)
        have haM := hlo_ge a M (by omega) (by omega) ha.1.1.1.1.1 (by dsimp only [M]; split <;> omega) (by dsimp only [M]; split <;> omega)
        have hle1 := Int.mul_le_mul_of_nonneg_right hbM (by omega : 0 ≤ dxa)
        have hle2 := Int.mul_le_mul_of_nonneg_right haM (by omega : 0 ≤ dxb)
        have h1s := Int.mul_le_mul_of_nonneg_right hib.2.2.2.1 (by omega : 0 ≤ dxa)
        have h2s := Int.mul_le_mul_of_nonneg_right hia.2.2.1 (by omega : 0 ≤ dxb)
        have hpos : 0 < 23040 * dxb * dxa := Int.mul_pos (Int.mul_pos (by omega) hdxb) hdxa
        have hstrict := trap_disj_strict_alg r45 dxb dxa (trapHiNum b t q45) (trapLoNum a t q45) h1s h2s hpos
        dsimp only [dxa, dxb] at hle1 hle2 hstrict; grind
    · dsimp only at hdisj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      let ox0 : Int := if a.x0 <= b.x0 then b.x0 else a.x0
      let ox1 : Int := if a.x1 <= b.x1 then a.x1 else b.x1
      have hox : ox0 < ox1 := by dsimp only [ox0, ox1]; split <;> split <;> omega
      let q45 : Int := 45 * ((240 * u + 0 : Nat) : Int)
      let r45 : Int := 45 * ((240 * v + 0 : Nat) : Int)
      have hq_ox0 : ox0 * (t : Int) ≤ q45 := by dsimp only [ox0, q45]; split <;> omega
      have hq_ox1 : q45 ≤ ox1 * (t : Int) := by dsimp only [ox1, q45]; split <;> omega
      let dxa : Int := ((a.x1 - a.x0 : Nat) : Int)
      let dxb : Int := ((b.x1 - b.x0 : Nat) : Int)
      have hinterp : ∀ (A0 B0 : Int),
          A0 * ox0 + B0 ≤ 0 → A0 * ox1 + B0 ≤ 0 → A0 * q45 + B0 * (t : Int) ≤ 0 := by
        intro A0 B0 h0 h1
        let lam : Int := q45 - ox0 * (t : Int)
        let mu : Int := ox1 * (t : Int) - q45
        have hmul0 := Int.mul_le_mul_of_nonneg_left h0 (by omega : 0 ≤ mu)
        have hmul1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ lam)
        have hcomb : (A0 * q45 + B0 * (t : Int)) * (ox1 - ox0) ≤ 0 := by
          have : (A0 * q45 + B0 * (t : Int)) * (ox1 - ox0) = mu * (A0 * ox0 + B0) + lam * (A0 * ox1 + B0) := by
            dsimp only [lam, mu]; grind
          omega
        by_cases hok : A0 * q45 + B0 * (t : Int) ≤ 0
        · exact hok
        · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ A0 * q45 + B0 * (t : Int)) (by omega : 0 ≤ ox1 - ox0)
          grind
      rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · let A0 : Int := ((a.y1h : Int) - (a.y0h : Int)) * dxb - ((b.y1l : Int) - (b.y0l : Int)) * dxa
        let B0 : Int := ((a.y0h : Int) * dxa - ((a.y1h : Int) - (a.y0h : Int)) * (a.x0 : Int)) * dxb -
                        ((b.y0l : Int) * dxb - ((b.y1l : Int) - (b.y0l : Int)) * (b.x0 : Int)) * dxa
        have h0' : A0 * ox0 + B0 ≤ 0 := by
          have := trap_disj_pt_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb ox0
          dsimp only [A0, B0, dxa, dxb, ox0] at h0 this ⊢; omega
        have h1' : A0 * ox1 + B0 ≤ 0 := by
          have := trap_disj_pt_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb ox1
          dsimp only [A0, B0, dxa, dxb, ox1] at h1 this ⊢; omega
        have hle := hinterp A0 B0 h0' h1'
        have heq : trapHiNum a t q45 * dxb - trapLoNum b t q45 * dxa = A0 * q45 + B0 * (t : Int) := by
          unfold trapHiNum trapLoNum; exact trap_disj_scaled_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb t q45
        have hstrict : trapLoNum b t q45 * dxa < trapHiNum a t q45 * dxb := by
          have h1s := Int.mul_le_mul_of_nonneg_right hia.2.2.2.1 (by omega : 0 ≤ dxb)
          have h2s := Int.mul_le_mul_of_nonneg_right hib.2.2.1 (by omega : 0 ≤ dxa)
          have hpos : 0 < 23040 * dxa * dxb := Int.mul_pos (Int.mul_pos (by omega) hdxa) hdxb
          exact trap_disj_strict_alg r45 dxa dxb (trapHiNum a t q45) (trapLoNum b t q45) h1s h2s hpos
        omega
      · let A0 : Int := ((b.y1h : Int) - (b.y0h : Int)) * dxa - ((a.y1l : Int) - (a.y0l : Int)) * dxb
        let B0 : Int := ((b.y0h : Int) * dxb - ((b.y1h : Int) - (b.y0h : Int)) * (b.x0 : Int)) * dxa -
                        ((a.y0l : Int) * dxa - ((a.y1l : Int) - (a.y0l : Int)) * (a.x0 : Int)) * dxb
        have h0' : A0 * ox0 + B0 ≤ 0 := by
          have := trap_disj_pt_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa ox0
          dsimp only [A0, B0, dxa, dxb, ox0] at h0 this ⊢; omega
        have h1' : A0 * ox1 + B0 ≤ 0 := by
          have := trap_disj_pt_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa ox1
          dsimp only [A0, B0, dxa, dxb, ox1] at h1 this ⊢; omega
        have hle := hinterp A0 B0 h0' h1'
        have heq : trapHiNum b t q45 * dxa - trapLoNum a t q45 * dxb = A0 * q45 + B0 * (t : Int) := by
          unfold trapHiNum trapLoNum; exact trap_disj_scaled_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa t q45
        have hstrict : trapLoNum a t q45 * dxb < trapHiNum b t q45 * dxa := by
          have h1s := Int.mul_le_mul_of_nonneg_right hib.2.2.2.1 (by omega : 0 ≤ dxa)
          have h2s := Int.mul_le_mul_of_nonneg_right hia.2.2.1 (by omega : 0 ≤ dxb)
          have hpos : 0 < 23040 * dxb * dxa := Int.mul_pos (Int.mul_pos (by omega) hdxb) hdxa
          exact trap_disj_strict_alg r45 dxb dxa (trapHiNum b t q45) (trapLoNum a t q45) h1s h2s hpos
        omega

private theorem sum_linear_range (a b : Int) :
    ∀ K : Nat,
      2 * ((List.range K).foldr (fun (k : Nat) (acc : Int) => (a + b * (k : Int)) + acc) 0) =
      (K : Int) * (2 * a + b * ((K : Int) - 1))
  | 0 => by simp
  | K + 1 => by
    have ih := sum_linear_range a b K
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Int.add_zero]
    have hfold : ∀ (xs : List Nat) (c : Int),
        xs.foldr (fun (k : Nat) (acc : Int) => (a + b * (k : Int)) + acc) c =
        xs.foldr (fun (k : Nat) (acc : Int) => (a + b * (k : Int)) + acc) 0 + c := by
      intro xs c; induction xs with | nil => simp | cons x xs ihx => simp only [List.foldr_cons]; rw [ihx]; omega
    rw [hfold]; grind

private theorem flatMap_length_ge_sum {α β : Type} (f : α → List β) (g : α → Int) (M : Int) (hM : 0 ≤ M) :
    ∀ xs : List α,
      (∀ x ∈ xs, g x ≤ M * ((f x).length : Int)) →
      xs.foldr (fun x acc => g x + acc) 0 ≤ M * (((xs.flatMap f).length : Nat) : Int)
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := flatMap_length_ge_sum f g M hM xs (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.foldr_cons, Int.natCast_add]; grind

private theorem area_step_alg (y0 y1 x0 dx t u : Int) :
    (y0 * dx * t + (y1 - y0) * (10800 * (u + 1) - x0 * t)) -
    (y0 * dx * t + (y1 - y0) * (10800 * u - x0 * t)) = 10800 * (y1 - y0) := by
  grind

private theorem area_nn_alg (y0 y1 x0 x1 t q : Int) :
    y0 * (x1 - x0) * t + (y1 - y0) * (q - x0 * t) =
    (x1 * t - q) * y0 + (q - x0 * t) * y1 := by
  grind

private theorem area_pt_alg (y0l y1l y0h y1h x0 dx t u0 du : Int) :
    (y0h * dx * t + (y1h - y0h) * (10800 * (u0 + du) - x0 * t)) -
    (y0l * dx * t + (y1l - y0l) * (10800 * (u0 + du) - x0 * t)) - 2000000000 =
    ((y0h - y0l) * dx * t + ((y1h - y1l) - (y0h - y0l)) * (10800 * u0 - x0 * t) - 2000000000) +
    (10800 * ((y1h - y1l) - (y0h - y0l))) * du := by
  grind

private theorem area_ident_alg (h0 h1 x0 x1 t u0 u1 : Int) :
    2 * (h0 * (x1 - x0) * t + (h1 - h0) * (10800 * u0 - x0 * t) - 2000000000) +
    (10800 * (h1 - h0)) * ((u1 - u0) - 1) =
    (h0 + h1) * (x1 - x0) * t + (h1 - h0) * ((10800 * u0 - x0 * t) + (10800 * u1 - x1 * t) - 10800) - 4000000000 := by
  grind

private theorem area_quad_combine (dx hh t K len : Int)
    (hprod : (10800 * K) * (hh * dx * t - 5000000000) ≤ (2 * 116640000 * dx) * len)
    (hb1 : (dx * t - 80000) * (hh * dx * t) ≤ (10800 * K) * (hh * dx * t))
    (hb2 : (10800 * K) * 5000000000 ≤ (dx * t) * 5000000000)
    (hb3 : 80000 * (hh * dx * t) ≤ 80000 * (17280 * dx * t))
    (hb4 : 80000 * (17280 * dx * t) + (dx * t) * 5000000000 ≤ dx * (30000000000000 * t)) :
    dx * ((dx * hh) * (t * t)) ≤ dx * (2 * 116640000 * len + 30000000000000 * t) := by
  grind

theorem trapTiles_area_lower (T : TrapSpec) (t : Nat) (hval : trapValid T = true) :
    ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) ≤
      2 * 116640000 * (trapTiles T t).length + 30000000000000 * t := by
  unfold trapValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨hdx, hx1⟩, hy0⟩, hy0h⟩, hy1⟩, hy1h⟩
  by_cases ht : t < 80000
  · have hA : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) ≤ 17280 * 17280 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) * (t * t) ≤ (17280 * 17280) * (t * t) :=
      Nat.mul_le_mul_right (t * t) hA
    have hsmall : (17280 * 17280) * (t * t) ≤ (17280 * 17280 * 80000) * t := by
      have : t * t ≤ 80000 * t := Nat.mul_le_mul_right t (by omega)
      calc (17280 * 17280) * (t * t) ≤ (17280 * 17280) * (80000 * t) := Nat.mul_le_mul_left _ this
        _ = (17280 * 17280 * 80000) * t := by rw [← Nat.mul_assoc]
    omega
  · have htge : 80000 ≤ t := by omega
    let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
    have hdx_eq : dx = (T.x1 : Int) - (T.x0 : Int) := by dsimp only [dx]; omega
    have hdxp : 0 < dx := by dsimp only [dx]; omega
    let u0 := trapUMin T t
    let u1 := trapUMax T t
    let K := u1 - u0
    have hx1t : 80000 ≤ T.x1 * t := Nat.mul_le_mul (by omega : 1 ≤ T.x1) htge
    have hu_bounds : (T.x0 : Int) * (t : Int) + 23040 ≤ 10800 * (u0 : Int) ∧
                     10800 * (u0 : Int) ≤ (T.x0 : Int) * (t : Int) + 33839 ∧
                     (T.x1 : Int) * (t : Int) - 44639 ≤ 10800 * (u1 : Int) ∧
                     10800 * (u1 : Int) ≤ (T.x1 : Int) * (t : Int) - 33840 := by
      dsimp only [u0, u1, trapUMin, trapUMax]; omega
    have hsub_t : (T.x1 : Int) * (t : Int) - (T.x0 : Int) * (t : Int) = dx * (t : Int) := by
      rw [hdx_eq, Int.sub_mul]
    have hK_eq : (K : Int) = (u1 : Int) - (u0 : Int) := by
      have hdxt : 80000 ≤ (T.x1 - T.x0) * t := by
        have := Nat.mul_le_mul (by omega : 1 ≤ T.x1 - T.x0) htge; omega
      have hdxt_i : (80000 : Int) ≤ dx * (t : Int) := by
        have : (((T.x1 - T.x0) * t : Nat) : Int) = dx * (t : Int) := by dsimp only [dx]; rw [Int.natCast_mul]
        omega
      have : u0 ≤ u1 := by omega
      dsimp only [K]; omega
    have hK_bounds : dx * (t : Int) - 80000 ≤ 10800 * (K : Int) ∧ 10800 * (K : Int) ≤ dx * (t : Int) := by
      omega
    have hcol : ∀ du ∈ List.range K,
        (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 2000000000) ≤
        (10800 * dx) * (((((List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
          fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Nat) : Int)) := by
      intro du hdu
      have hdu_lt := List.mem_range.mp hdu
      let u := u0 + du
      simp only [List.length_map, List.length_range]
      have hTdx : 0 < 10800 * dx := by omega
      have hlo_step : trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) - trapLoNum T t (10800 * (u : Int)) ≤ 10800 * 8640 := by
        unfold trapLoNum; simp only [Int.natCast_add, Int.natCast_one]
        have := area_step_alg T.y0l T.y1l T.x0 dx t u
        dsimp only [dx] at this; omega
      have hhi_step : trapHiNum T t (10800 * (u : Int)) - trapHiNum T t (10800 * ((u + 1 : Nat) : Int)) ≤ 10800 * 8640 := by
        unfold trapHiNum; simp only [Int.natCast_add, Int.natCast_one]
        have := area_step_alg T.y0h T.y1h T.x0 dx t u
        dsimp only [dx] at this; omega
      have hlo_nn : 0 ≤ trapLoNum T t (10800 * (u : Int)) ∧ 0 ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) := by
        have hq1 : (T.x0 : Int) * (t : Int) ≤ 10800 * (u : Int) := by dsimp only [u]; omega
        have hq2 : 10800 * ((u + 1 : Nat) : Int) ≤ (T.x1 : Int) * (t : Int) := by dsimp only [u, K]; omega
        constructor
        · unfold trapLoNum
          have hc := area_nn_alg T.y0l T.y1l T.x0 T.x1 t (10800 * (u : Int))
          rw [← hdx_eq] at hc; dsimp only [dx] at hc
          have hp1 := Int.mul_nonneg (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - 10800 * (u : Int)) (by omega : (0 : Int) ≤ T.y0l)
          have hp2 := Int.mul_nonneg (by omega : 0 ≤ 10800 * (u : Int) - (T.x0 : Int) * (t : Int)) (by omega : (0 : Int) ≤ T.y1l)
          have hsum_nn := Int.add_nonneg hp1 hp2
          rw [← hc] at hsum_nn
          exact hsum_nn
        · unfold trapLoNum
          have hc := area_nn_alg T.y0l T.y1l T.x0 T.x1 t (10800 * ((u + 1 : Nat) : Int))
          rw [← hdx_eq] at hc; dsimp only [dx] at hc
          have hp1 := Int.mul_nonneg (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - 10800 * ((u + 1 : Nat) : Int)) (by omega : (0 : Int) ≤ T.y0l)
          have hp2 := Int.mul_nonneg (by omega : 0 ≤ 10800 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) (by omega : (0 : Int) ≤ T.y1l)
          have hsum_nn := Int.add_nonneg hp1 hp2
          rw [← hc] at hsum_nn
          exact hsum_nn
      have hvMin_ub : (10800 * dx) * (trapVMin T t u : Int) ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 8640 + 33840 * dx := by
        unfold trapVMin; dsimp only
        let loM := if trapLoNum T t (10800 * (u : Int)) ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
                   then trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) else trapLoNum T t (10800 * (u : Int))
        change (10800 * dx) * (((loM + 33840 * dx - 1) / (10800 * dx)).toNat : Int) ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 8640 + 33840 * dx
        have hloM_le : loM ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 8640 := by
          dsimp only [loM]; split <;> omega
        have hloM_nn : 0 ≤ loM := by dsimp only [loM]; split <;> omega
        have hq_nn : 0 ≤ (loM + 33840 * dx - 1) / (10800 * dx) := Int.ediv_nonneg (by omega) (by omega)
        have hdiv := Int.mul_ediv_add_emod (loM + 33840 * dx - 1) (10800 * dx)
        have hrem : 0 ≤ (loM + 33840 * dx - 1) % (10800 * dx) := Int.emod_nonneg _ (by omega)
        have hto : (((loM + 33840 * dx - 1) / (10800 * dx)).toNat : Int) = (loM + 33840 * dx - 1) / (10800 * dx) := by omega
        rw [hto]; omega
      have hvMax_lb : trapHiNum T t (10800 * (u : Int)) - 10800 * 8640 - 33840 * dx ≤ (10800 * dx) * (trapVMax T t u : Int) := by
        unfold trapVMax; dsimp only
        let hiM := if trapHiNum T t (10800 * (u : Int)) ≤ trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
                   then trapHiNum T t (10800 * (u : Int)) else trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
        change trapHiNum T t (10800 * (u : Int)) - 10800 * 8640 - 33840 * dx ≤
          (10800 * dx) * ((if hiM - 23040 * dx ≤ 0 then 0 else ((hiM - 23040 * dx) / (10800 * dx)).toNat : Nat) : Int)
        have hhiM_ge : trapHiNum T t (10800 * (u : Int)) - 10800 * 8640 ≤ hiM := by
          dsimp only [hiM]; split <;> omega
        by_cases hneg : hiM - 23040 * dx ≤ 0
        · simp only [hneg, ↓reduceIte]; omega
        · simp only [hneg, ↓reduceIte]
          have hq_nn : 0 ≤ (hiM - 23040 * dx) / (10800 * dx) := Int.ediv_nonneg (by omega) (by omega)
          have hdiv := Int.mul_ediv_add_emod (hiM - 23040 * dx) (10800 * dx)
          have hrem : (hiM - 23040 * dx) % (10800 * dx) < 10800 * dx := Int.emod_lt_of_pos _ hTdx
          have hto : (((hiM - 23040 * dx) / (10800 * dx)).toNat : Int) = (hiM - 23040 * dx) / (10800 * dx) := by omega
          rw [hto]; omega
      have hdiff_le : (trapVMax T t u : Int) - (trapVMin T t u : Int) ≤ ((trapVMax T t u - trapVMin T t u : Nat) : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hdiff_le (by omega : 0 ≤ 10800 * dx)
      rw [Int.mul_sub] at hmul
      have hdx_cap : dx ≤ 17280 := by dsimp only [dx]; omega
      have hC : 2 * (10800 * 8640) + 2 * 33840 * dx ≤ 2000000000 := by omega
      change trapHiNum T t (10800 * (u : Int)) - trapLoNum T t (10800 * (u : Int)) - 2000000000 ≤
             (10800 * dx) * ((trapVMax T t u - trapVMin T t u : Nat) : Int)
      omega
    have hsum := flatMap_length_ge_sum
      (fun du => (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
        fun dv => (u0 + du, trapVMin T t (u0 + du) + dv))
      (fun du => trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 2000000000)
      (10800 * dx) (by omega) (List.range K) hcol
    let h0 : Int := ((T.y0h - T.y0l : Nat) : Int)
    let h1 : Int := ((T.y1h - T.y1l : Nat) : Int)
    have hh0_eq : h0 = (T.y0h : Int) - (T.y0l : Int) := by dsimp only [h0]; omega
    have hh1_eq : h1 = (T.y1h : Int) - (T.y1l : Int) := by dsimp only [h1]; omega
    let aL : Int := h0 * dx * (t : Int) + (h1 - h0) * (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) - 2000000000
    let bL : Int := 10800 * (h1 - h0)
    have hfold_eq : (List.range K).foldr
        (fun du acc => (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 2000000000) + acc) 0 =
        (List.range K).foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
      have hpt : ∀ du : Nat,
          trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 2000000000 =
          aL + bL * (du : Int) := by
        intro du; unfold trapHiNum trapLoNum
        have hp := area_pt_alg T.y0l T.y1l T.y0h T.y1h T.x0 dx t u0 du
        dsimp only [aL, bL]
        rw [hh0_eq, hh1_eq]; simp only [Int.natCast_add]; exact hp
      have hcongr : ∀ xs : List Nat,
          xs.foldr (fun du acc => (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 2000000000) + acc) 0 =
          xs.foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [List.foldr_cons]; rw [hpt x, ih]
      exact hcongr (List.range K)
    rw [hfold_eq] at hsum
    have hser := sum_linear_range aL bL K
    have h2a_b : (h0 + h1) * dx * (t : Int) - 5000000000 ≤ 2 * aL + bL * ((K : Int) - 1) := by
      have hident : 2 * aL + bL * ((K : Int) - 1) =
          (h0 + h1) * dx * (t : Int) + (h1 - h0) * ((10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
            (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800) - 4000000000 := by
        dsimp only [aL, bL]; rw [hdx_eq, hK_eq]; exact area_ident_alg h0 h1 T.x0 T.x1 t u0 u1
      have hdiff_bd : -40000 ≤ (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800 ∧
                      (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800 ≤ 40000 := by omega
      have hh_bd : -8640 ≤ h1 - h0 ∧ h1 - h0 ≤ 8640 := by dsimp only [h0, h1]; omega
      have hprod_ge : -(8640 * 40000) ≤ (h1 - h0) * ((10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800) := by
        by_cases hs : 0 ≤ h1 - h0
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.1 hs; omega
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.2 (by omega : 0 ≤ -(h1 - h0))
          rw [Int.neg_mul] at this; omega
      omega
    have hK_nn : 0 ≤ (K : Int) := by omega
    have hprod_lb : (10800 * (K : Int)) * ((h0 + h1) * dx * (t : Int) - 5000000000) ≤
                    (2 * 116640000 * dx) * ((trapTiles T t).length : Int) := by
      have h1' := Int.mul_le_mul_of_nonneg_left h2a_b hK_nn
      have h2' : (K : Int) * (2 * aL + bL * ((K : Int) - 1)) ≤ (21600 * dx) * ((trapTiles T t).length : Int) := by
        have hlen_eq : (trapTiles T t).length = ((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length := rfl
        rw [hlen_eq]
        have hm2 := Int.mul_le_mul_of_nonneg_left hsum (by omega : (0 : Int) ≤ 2)
        have hassoc : 2 * (10800 * dx * (((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Int)) =
            (21600 * dx) * (((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Int) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
        rw [hser, hassoc] at hm2
        exact hm2
      have h3' := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1' h2') (by omega : (0 : Int) ≤ 10800)
      rw [← Int.mul_assoc, ← Int.mul_assoc] at h3'
      have h2t : 10800 * (21600 * dx) = 2 * 116640000 * dx := by rw [← Int.mul_assoc]; rfl
      rw [h2t] at h3'; exact h3'
    have hquad_dx : dx * ((dx * (h0 + h1)) * ((t : Int) * (t : Int))) ≤
                    dx * (2 * 116640000 * ((trapTiles T t).length : Int) + 30000000000000 * (t : Int)) := by
      have h_ht : 0 ≤ (h0 + h1) * dx * (t : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by dsimp only [h0, h1]; omega) (by omega)) (by omega)
      have h_b1 : (dx * (t : Int) - 80000) * ((h0 + h1) * dx * (t : Int)) ≤
                  (10800 * (K : Int)) * ((h0 + h1) * dx * (t : Int)) :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.1 h_ht
      have h_b2 : (10800 * (K : Int)) * 5000000000 ≤ (dx * (t : Int)) * 5000000000 :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.2 (by omega)
      have h_b3 : 80000 * ((h0 + h1) * dx * (t : Int)) ≤ 80000 * (17280 * dx * (t : Int)) := by
        have h1s := Int.mul_le_mul_of_nonneg_right (by dsimp only [h0, h1]; omega : h0 + h1 ≤ 17280) (by omega : 0 ≤ dx)
        have h2s := Int.mul_le_mul_of_nonneg_right h1s (by omega : (0 : Int) ≤ (t : Int))
        exact Int.mul_le_mul_of_nonneg_left h2s (by omega : (0 : Int) ≤ 80000)
      have h_b4 : 80000 * (17280 * dx * (t : Int)) + (dx * (t : Int)) * 5000000000 ≤ dx * (30000000000000 * (t : Int)) := by
        have hdxt_nn := Int.mul_nonneg (by omega : 0 ≤ dx) (by omega : (0 : Int) ≤ (t : Int))
        have hmul_b := Int.mul_le_mul_of_nonneg_right (by omega : (6382400000 : Int) ≤ 30000000000000) hdxt_nn
        have hl : 80000 * (17280 * dx * (t : Int)) + (dx * (t : Int)) * 5000000000 = 6382400000 * (dx * (t : Int)) := by
          rw [Int.mul_comm (dx * (t : Int)) 5000000000, Int.mul_assoc 17280 dx (t : Int), ← Int.mul_assoc 80000 17280, ← Int.add_mul]; rfl
        have hr : dx * (30000000000000 * (t : Int)) = 30000000000000 * (dx * (t : Int)) := by
          rw [Int.mul_comm 30000000000000 (t : Int), ← Int.mul_assoc, Int.mul_comm (dx * (t : Int)) 30000000000000]
        omega
      exact area_quad_combine dx (h0 + h1) t K (trapTiles T t).length hprod_lb h_b1 h_b2 h_b3 h_b4
    have hfinal_int : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                      2 * 116640000 * ((trapTiles T t).length : Int) + 30000000000000 * (t : Int) := by
      by_cases hok : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                     2 * 116640000 * ((trapTiles T t).length : Int) + 30000000000000 * (t : Int)
      · exact hok
      · have := Int.mul_le_mul_of_nonneg_left
          (by omega : 2 * 116640000 * ((trapTiles T t).length : Int) + 30000000000000 * (t : Int) + 1 ≤
                      (dx * (h0 + h1)) * ((t : Int) * (t : Int))) (by omega : 0 ≤ dx)
        rw [Int.mul_add, Int.mul_one] at this; omega
    dsimp only [dx, h0, h1] at hfinal_int
    have hcast : ((((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) : Nat) : Int) =
        (((T.x1 - T.x0 : Nat) : Int) * (((T.y0h - T.y0l : Nat) : Int) + ((T.y1h - T.y1l : Nat) : Int))) *
        ((t : Int) * (t : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_add]
    omega

-- ============================================================================
-- SECTION 7: EXACT 204-WITNESS, 923-PROFILE, 2411-TRAPEZOID CERTIFICATE
-- ============================================================================

inductive BTree (α : Type) where
  | chunk : List α → BTree α
  | node : Nat → BTree α → BTree α → BTree α

def BTree.toList {α : Type} : BTree α → List α
  | .chunk xs => xs
  | .node _ l r => l.toList ++ r.toList

def BTree.size {α : Type} : BTree α → Nat
  | .chunk xs => xs.length
  | .node _ l r => l.size + r.size

def BTree.wf {α : Type} : BTree α → Bool
  | .chunk _ => true
  | .node mid l r => (mid == l.size) && l.wf && r.wf

def BTree.getD {α : Type} (dflt : α) : BTree α → Nat → α
  | .chunk xs, i => xs.getD i dflt
  | .node mid l r, i => if i < mid then l.getD dflt i else r.getD dflt (i - mid)

def BTree.allCheck {α : Type} (p : α → Bool) : BTree α → Bool
  | .chunk xs => xs.all p
  | .node _ l r => l.allCheck p && r.allCheck p

private theorem BTree.toList_length {α : Type} : ∀ (t : BTree α), t.toList.length = t.size
  | .chunk _ => rfl
  | .node _ l r => by simp [BTree.toList, BTree.size, BTree.toList_length l, BTree.toList_length r]

private theorem BTree.getD_mem {α : Type} (dflt : α) :
    ∀ (t : BTree α) (i : Nat), t.wf = true → i < t.size → t.getD dflt i ∈ t.toList
  | .chunk xs, i, _, hi => by
    unfold BTree.getD BTree.toList
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  | .node mid l r, i, hwf, hi => by
    unfold BTree.wf at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    unfold BTree.size at hi
    unfold BTree.getD BTree.toList
    by_cases h : i < mid
    · simp only [h, ↓reduceIte]
      exact List.mem_append_left _ (BTree.getD_mem dflt l i hwf.1.2 (by omega))
    · simp only [h, ↓reduceIte]
      exact List.mem_append_right _ (BTree.getD_mem dflt r (i - mid) hwf.2 (by omega))

private theorem BTree.allCheck_sound {α : Type} (p : α → Bool) :
    ∀ (t : BTree α), t.allCheck p = true → t.toList.all p = true
  | .chunk _, h => h
  | .node _ l r, h => by
    unfold BTree.allCheck at h
    simp only [Bool.and_eq_true] at h
    unfold BTree.toList
    rw [List.all_append, BTree.allCheck_sound p l h.1, BTree.allCheck_sound p r h.2]; rfl

private def witnessTable_chunk_0 : List WitnessSpec := [
  ⟨0, 1, 0, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨0, 2, 0, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩,
  ⟨0, 3, 1, 8, 1, 1, 1816325718064813099771655430032489979221106021872012459626539423319675899920, 511, 33554431⟩,
  ⟨0, 3, 2, 8, 1, 1, 454523134542411204237673678094005072860013125708721522491286543582507303940, 511, 33554431⟩,
  ⟨0, 4, 0, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩,
  ⟨0, 5, 1, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 6, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 7, 2, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 8, 1, 8, 3, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 266, 33554431⟩,
  ⟨0, 8, 2, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 9, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 10, 4, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 11, 3, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 12, 2, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 12, 3, 8, 1, 1, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 33554431⟩,
  ⟨0, 13, 4, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 14, 6, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 15, 5, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 16, 5, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 17, 5, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 18, 8, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 266, 33554431⟩,
  ⟨0, 19, 8, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 20, 8, 8, 3, 1, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 84, 33554431⟩,
  ⟨1, 0, -1, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩
]

private def witnessTable_chunk_1 : List WitnessSpec := [
  ⟨1, 2, -1, 8, 1, 1, 1816429648659190767260879589810116451771351927921547170291967828556343410945, 511, 33554431⟩,
  ⟨1, 2, 0, 8, 1, 1, 7265718567677227778032208864622510125775711988015519692007252133824509838340, 511, 33554431⟩,
  ⟨1, 3, 1, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨1, 4, 0, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨1, 5, 0, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 5, 1, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 6, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩,
  ⟨1, 6, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 7, 1, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 7, 2, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 8, 1, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 9, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩,
  ⟨1, 9, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 10, 3, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 140, 33554431⟩,
  ⟨1, 10, 4, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 98, 33554431⟩,
  ⟨1, 11, 2, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 11, 3, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 12, 2, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 13, 3, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 273, 33554431⟩,
  ⟨1, 13, 4, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 140, 33554431⟩,
  ⟨1, 14, 5, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 14, 6, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 15, 4, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 273, 33554431⟩,
  ⟨1, 15, 5, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 140, 33554431⟩
]

private def witnessTable_chunk_2 : List WitnessSpec := [
  ⟨1, 16, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 16, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 17, 4, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 140, 33554431⟩,
  ⟨1, 17, 5, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 98, 33554431⟩,
  ⟨1, 18, 7, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 18, 8, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 19, 7, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 140, 33554431⟩,
  ⟨1, 19, 8, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 98, 33554431⟩,
  ⟨1, 20, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 20, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 3, 1, 4, 3, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 56, 33554431⟩,
  ⟨2, 4, 0, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩,
  ⟨2, 5, 0, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 5, 1, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 6, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 6, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 7, 1, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 7, 2, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 8, 1, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 16812168⟩,
  ⟨2, 9, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 9, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 10, 3, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 10, 4, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 11, 2, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 4472866⟩
]

private def witnessTable_chunk_3 : List WitnessSpec := [
  ⟨2, 11, 3, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 4472866⟩,
  ⟨2, 12, 2, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 13, 3, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 13, 4, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 14, 5, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 1118480⟩,
  ⟨2, 14, 6, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 1118480⟩,
  ⟨2, 15, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 15, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 16, 4, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 16812168⟩,
  ⟨2, 16, 5, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 16812168⟩,
  ⟨2, 17, 4, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 17, 5, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 18, 7, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 4472866⟩,
  ⟨2, 18, 8, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 4472866⟩,
  ⟨2, 19, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 19, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 20, 7, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 8913988⟩,
  ⟨2, 20, 8, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 8913988⟩,
  ⟨3, 2, -2, 4, 3, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 56, 33554431⟩,
  ⟨3, 4, -2, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨3, 5, -1, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 17043521⟩,
  ⟨3, 6, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 2146564⟩,
  ⟨3, 7, 0, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 8521776⟩,
  ⟨3, 8, -1, 8, 1, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 33554431⟩
]

private def witnessTable_chunk_4 : List WitnessSpec := [
  ⟨3, 8, 0, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 9, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 17043521⟩,
  ⟨3, 10, 2, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 1581186⟩,
  ⟨3, 11, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 12, 0, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 8521776⟩,
  ⟨3, 12, 1, 8, 1, 5, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 2146564⟩,
  ⟨3, 13, 2, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 2146564⟩,
  ⟨3, 14, 4, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 15, 3, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 4261384⟩,
  ⟨3, 16, 3, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 17, 3, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 1581186⟩,
  ⟨3, 18, 6, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 19, 6, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 4261384⟩,
  ⟨3, 20, 6, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨4, 5, 0, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 6, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 7, 1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨4, 8, 1, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨4, 9, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 10, 3, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨4, 11, 2, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨4, 12, 2, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 13, 3, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 14, 5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩
]

private def witnessTable_chunk_5 : List WitnessSpec := [
  ⟨4, 15, 4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 16, 4, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 17, 4, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 18, 7, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨4, 19, 7, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 20, 7, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨5, 4, -1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨5, 11, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨5, 11, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨5, 16, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨5, 16, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨5, 18, 7, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨6, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨6, 8, 0, 128, 1, 1, 5444517870735015415413993718908291387392, 511, 33554431⟩,
  ⟨6, 18, 6, 128, 1, 1, 26959946667150639794667015087019630693919554026192242905050861535232, 511, 33554431⟩,
  ⟨7, 4, -2, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨7, 11, 0, 128, 1, 1, 5444517870735015415413993718908291387392, 511, 33554431⟩,
  ⟨7, 16, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨7, 20, 5, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨7, 20, 6, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨8, 4, -2, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨9, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨9, 20, 7, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨10, 4, -4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩
]

private def witnessTable_chunk_6 : List WitnessSpec := [
  ⟨10, 8, -3, 128, 1, 1, 421249166674228746791672110734681729275585217305474903533942734848, 511, 33554431⟩,
  ⟨10, 11, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨10, 14, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨10, 14, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨10, 16, 1, 128, 1, 1, 22300745198530623141535718272648361522757632, 511, 33554431⟩,
  ⟨10, 18, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨10, 18, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨11, 4, -3, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨11, 6, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨11, 6, -2, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨11, 7, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨11, 9, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨11, 9, -2, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨11, 12, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨11, 13, 1, 128, 1, 1, 22300745198530623141535718272648361522757632, 511, 33554431⟩,
  ⟨11, 17, 1, 128, 1, 1, 22835963083295358096932575511191922182124208128, 511, 33554431⟩,
  ⟨11, 17, 2, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨11, 19, 5, 128, 1, 1, 411376139330301510538742295639337626555168976229740034561933312, 511, 33554431⟩,
  ⟨12, 4, -3, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨12, 20, 5, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨13, 4, -4, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨13, 20, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨14, 4, -6, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨14, 6, -5, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩
]

private def witnessTable_chunk_7 : List WitnessSpec := [
  ⟨14, 7, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨14, 15, -2, 128, 1, 1, 6901746346790563787434755862277025452451188200332900819500117767749632, 511, 33554431⟩,
  ⟨14, 19, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨14, 19, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨15, 4, -5, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨15, 11, -3, 128, 1, 1, 421249166674228746791672110734681729275585217305474903533942734848, 511, 33554431⟩,
  ⟨15, 11, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨15, 16, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨15, 16, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨15, 18, 3, 128, 1, 1, 392318858461667547739736838950479151006401718878629527552, 511, 33554431⟩,
  ⟨16, 4, -5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨16, 7, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨16, 9, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨16, 9, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨16, 12, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨16, 13, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨16, 17, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨16, 19, 3, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨17, 4, -5, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨18, 4, -8, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨18, 5, -8, 128, 1, 1, 1393796574908163946345982392040522594123792, 511, 33554431⟩,
  ⟨18, 6, -7, 128, 1, 1, 5708990770823839524233143877797980545531052032, 511, 33554431⟩,
  ⟨18, 7, -7, 128, 1, 1, 22835963083295358096932575511191922182124208128, 511, 33554431⟩,
  ⟨18, 7, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩
]

private def witnessTable_chunk_8 : List WitnessSpec := [
  ⟨18, 12, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨18, 13, -5, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨18, 13, -4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨18, 15, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨18, 19, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨18, 19, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨19, 4, -8, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨19, 11, -6, 128, 1, 1, 374144419156711147060143317175368453031923025969152, 511, 33554431⟩,
  ⟨19, 16, -4, 128, 1, 1, 100433627766186892221372630771322662733195550837338875625472, 511, 33554431⟩,
  ⟨19, 20, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨19, 20, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨20, 4, -8, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩
]

private def witnessTree : BTree WitnessSpec := (.node 96 (.node 48 (.node 24 (.chunk witnessTable_chunk_0) (.chunk witnessTable_chunk_1)) (.node 24 (.chunk witnessTable_chunk_2) (.chunk witnessTable_chunk_3))) (.node 48 (.node 24 (.chunk witnessTable_chunk_4) (.chunk witnessTable_chunk_5)) (.node 24 (.chunk witnessTable_chunk_6) (.node 24 (.chunk witnessTable_chunk_7) (.chunk witnessTable_chunk_8)))))

def witnessTable : List WitnessSpec := witnessTree.toList

private def geomTable_chunk_0 : List WGeom := [
  ⟨-1, 2, 8640, -1, -2, 8640, 0, 8640, 0, 8640, true, 0, 2, 2⟩,
  ⟨-3, -2, 8640, -1, -2, 0, 0, 8640, 0, 8640, false, -17280, 2, 2⟩,
  ⟨-3, 2, 43200, -1, -2, 8640, 0, 17280, 0, 17280, false, -34560, 2, 2⟩,
  ⟨-3, 2, 17280, -1, -2, 0, 0, 17280, 0, 17280, false, -34560, 2, 2⟩,
  ⟨-2, 0, 17280, -1, -2, -8640, 0, 8640, 0, 17280, false, -34560, 2, 2⟩,
  ⟨-8, -8, -17280, -1, -2, -10800, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨-8, -8, -34560, -1, -2, -15120, 0, 17280, 0, 2160, false, -86400, 2, 8⟩,
  ⟨-8, -8, -51840, -1, -2, -19440, 0, 17280, 0, 2160, false, -103680, 2, 8⟩,
  ⟨-8, 8, 224640, -1, -2, -17280, 0, 51840, 0, 1080, false, -362880, 2, 8⟩,
  ⟨-8, 8, 155520, -1, -2, -25920, 0, 51840, 0, 1080, false, -362880, 2, 8⟩,
  ⟨-8, -8, -86400, -1, -2, -26280, 0, 17280, 0, 1800, false, -123840, 2, 8⟩,
  ⟨-8, -8, -34560, -1, -2, -12960, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨-8, 8, 155520, -1, -2, -12960, 0, 51840, 0, 12960, false, -259200, 2, 8⟩,
  ⟨-8, -8, -51840, -1, -2, -21600, 0, 17280, 0, 1080, false, -120960, 2, 8⟩,
  ⟨-8, -8, -120960, -1, -2, -30240, 0, 17280, 0, 1080, false, -120960, 2, 8⟩,
  ⟨-8, -8, -69120, -1, -2, -24840, 0, 17280, 0, 1080, false, -129600, 2, 8⟩,
  ⟨-8, 8, 120960, -1, -2, -10800, 0, 51840, 0, 6480, false, -207360, 2, 8⟩,
  ⟨-8, -8, -51840, -1, -2, -17280, 0, 17280, 0, 2160, false, -86400, 2, 8⟩,
  ⟨-8, 8, 172800, -1, -2, -17280, 0, 51840, 0, 11880, false, -311040, 2, 8⟩,
  ⟨-8, -8, -100800, -1, -2, -29520, 0, 17280, 0, 360, false, -135360, 2, 8⟩,
  ⟨-8, 8, 138240, -1, -2, -8640, 0, 51840, 0, 12960, false, -207360, 2, 8⟩,
  ⟨-8, -8, -69120, -1, -2, -21600, 0, 17280, 0, 3240, false, -103680, 2, 8⟩,
  ⟨-8, 8, 190080, -1, -2, -24840, 0, 51840, 0, 3240, false, -388800, 2, 8⟩,
  ⟨1, 2, 0, 1, -2, 0, 0, 8640, 0, 8640, true, 0, 2, 2⟩
]

private def geomTable_chunk_1 : List WGeom := [
  ⟨3, 2, -8640, 1, -2, -8640, 0, 17280, 0, 17280, false, -34560, 2, 2⟩,
  ⟨3, 2, 17280, 1, -2, 0, 0, 17280, 0, 17280, false, -34560, 2, 2⟩,
  ⟨3, -2, -17280, 1, -2, -8640, 0, 8640, 0, 8640, false, -17280, 2, 2⟩,
  ⟨2, 0, 0, 1, -2, -17280, 0, 8640, 0, 17280, false, -34560, 2, 2⟩,
  ⟨8, 8, 17280, 1, -2, -23760, 0, 51840, 0, 6480, false, -207360, 2, 8⟩,
  ⟨8, 8, 86400, 1, -2, -15120, 0, 51840, 0, 6480, false, -207360, 2, 8⟩,
  ⟨8, 8, 34560, 1, -2, -28080, 0, 51840, 0, 6480, false, -259200, 2, 8⟩,
  ⟨8, 8, 103680, 1, -2, -19440, 0, 51840, 0, 6480, false, -259200, 2, 8⟩,
  ⟨8, 8, 51840, 1, -2, -32400, 0, 51840, 0, 6480, false, -311040, 2, 8⟩,
  ⟨8, 8, 120960, 1, -2, -23760, 0, 51840, 0, 6480, false, -311040, 2, 8⟩,
  ⟨8, -8, -155520, 1, -2, -34560, 0, 17280, 0, 360, false, -120960, 2, 8⟩,
  ⟨8, 8, 86400, 1, -2, -35640, 0, 51840, 0, 5400, false, -371520, 2, 8⟩,
  ⟨8, 8, 155520, 1, -2, -27000, 0, 51840, 0, 5400, false, -371520, 2, 8⟩,
  ⟨8, 8, 34560, 1, -2, -21600, 0, 51840, 0, 6480, false, -207360, 2, 8⟩,
  ⟨8, 8, 103680, 1, -2, -12960, 0, 51840, 0, 6480, false, -207360, 2, 8⟩,
  ⟨8, -8, -155520, 1, -2, -30240, 0, 17280, 0, 4320, false, -86400, 2, 8⟩,
  ⟨8, -8, -86400, 1, -2, -21600, 0, 17280, 0, 4320, false, -86400, 2, 8⟩,
  ⟨8, 8, 120960, 1, -2, -30240, 0, 51840, 0, 3240, false, -362880, 2, 8⟩,
  ⟨8, 8, 69120, 1, -2, -39960, 0, 51840, 0, 3240, false, -388800, 2, 8⟩,
  ⟨8, 8, 138240, 1, -2, -31320, 0, 51840, 0, 3240, false, -388800, 2, 8⟩,
  ⟨8, -8, -120960, 1, -2, -23760, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨8, -8, -51840, 1, -2, -15120, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨8, 8, 51840, 1, -2, -25920, 0, 51840, 0, 6480, false, -259200, 2, 8⟩,
  ⟨8, 8, 120960, 1, -2, -17280, 0, 51840, 0, 6480, false, -259200, 2, 8⟩
]

private def geomTable_chunk_2 : List WGeom := [
  ⟨8, -8, -172800, 1, -2, -34560, 0, 17280, 0, 3960, false, -103680, 2, 8⟩,
  ⟨8, -8, -103680, 1, -2, -25920, 0, 17280, 0, 3960, false, -103680, 2, 8⟩,
  ⟨8, 8, 100800, 1, -2, -38160, 0, 51840, 0, 1080, false, -406080, 2, 8⟩,
  ⟨8, 8, 169920, 1, -2, -29520, 0, 51840, 0, 1080, false, -406080, 2, 8⟩,
  ⟨8, -8, -138240, 1, -2, -25920, 0, 17280, 0, 4320, false, -69120, 2, 8⟩,
  ⟨8, -8, -69120, 1, -2, -17280, 0, 17280, 0, 4320, false, -69120, 2, 8⟩,
  ⟨8, 8, 69120, 1, -2, -30240, 0, 51840, 0, 9720, false, -311040, 2, 8⟩,
  ⟨8, 8, 138240, 1, -2, -21600, 0, 51840, 0, 9720, false, -311040, 2, 8⟩,
  ⟨8, -8, -190080, 1, -2, -39960, 0, 17280, 0, 1080, false, -129600, 2, 8⟩,
  ⟨8, -8, -120960, 1, -2, -31320, 0, 17280, 0, 1080, false, -129600, 2, 8⟩,
  ⟨-3, 2, 25920, -3, -2, 25920, 0, 25920, 0, 25920, true, 0, 2, 2⟩,
  ⟨-2, 0, 8640, -3, -2, 0, 0, 8640, 0, 17280, false, -17280, 2, 2⟩,
  ⟨8, 8, -34560, 3, 2, -19440, 0, 17280, 0, 2160, false, -34560, 2, 8⟩,
  ⟨8, 8, 34560, 3, 2, 6480, 0, 17280, 0, 2160, false, -34560, 2, 8⟩,
  ⟨8, 8, -17280, 3, 2, -15120, 0, 17280, 0, 2160, false, -51840, 2, 8⟩,
  ⟨8, 8, 51840, 3, 2, 10800, 0, 17280, 0, 2160, false, -51840, 2, 8⟩,
  ⟨8, 8, 0, 3, 2, -10800, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨8, 8, 69120, 3, 2, 15120, 0, 17280, 0, 2160, false, -69120, 2, 8⟩,
  ⟨-8, 8, 172800, -3, -2, 0, 0, 86400, 0, 1800, false, -432000, 2, 8⟩,
  ⟨8, 8, 34560, 3, 2, -360, 0, 17280, 0, 1800, false, -89280, 2, 8⟩,
  ⟨8, 8, 103680, 3, 2, 25560, 0, 17280, 0, 1800, false, -89280, 2, 8⟩,
  ⟨8, 8, -17280, 3, 2, -12960, 0, 17280, 0, 2160, false, -34560, 2, 8⟩,
  ⟨8, 8, 51840, 3, 2, 12960, 0, 17280, 0, 2160, false, -34560, 2, 8⟩,
  ⟨-8, 8, 172800, -3, -2, 21600, 0, 86400, 0, 21600, false, -259200, 2, 8⟩
]

private def geomTable_chunk_3 : List WGeom := [
  ⟨-8, 8, 103680, -3, -2, -4320, 0, 86400, 0, 21600, false, -259200, 2, 8⟩,
  ⟨8, 8, 69120, 3, 2, 12960, 0, 17280, 0, 1080, false, -86400, 2, 8⟩,
  ⟨8, 8, 17280, 3, 2, -7560, 0, 17280, 0, 1080, false, -95040, 2, 8⟩,
  ⟨8, 8, 86400, 3, 2, 18360, 0, 17280, 0, 1080, false, -95040, 2, 8⟩,
  ⟨-8, 8, 138240, -3, -2, 19440, 0, 86400, 0, 10800, false, -172800, 2, 8⟩,
  ⟨-8, 8, 69120, -3, -2, -6480, 0, 86400, 0, 10800, false, -172800, 2, 8⟩,
  ⟨8, 8, 0, 3, 2, -8640, 0, 17280, 0, 2160, false, -51840, 2, 8⟩,
  ⟨8, 8, 69120, 3, 2, 17280, 0, 17280, 0, 2160, false, -51840, 2, 8⟩,
  ⟨-8, 8, 190080, -3, -2, 17280, 0, 86400, 0, 19800, false, -345600, 2, 8⟩,
  ⟨-8, 8, 120960, -3, -2, -8640, 0, 86400, 0, 19800, false, -345600, 2, 8⟩,
  ⟨8, 8, 48960, 3, 2, 3600, 0, 17280, 0, 360, false, -100800, 2, 8⟩,
  ⟨8, 8, 118080, 3, 2, 29520, 0, 17280, 0, 360, false, -100800, 2, 8⟩,
  ⟨-8, 8, 155520, -3, -2, 25920, 0, 86400, 0, 21600, false, -172800, 2, 8⟩,
  ⟨-8, 8, 86400, -3, -2, 0, 0, 86400, 0, 21600, false, -172800, 2, 8⟩,
  ⟨8, 8, 17280, 3, 2, -4320, 0, 17280, 0, 3240, false, -69120, 2, 8⟩,
  ⟨8, 8, 86400, 3, 2, 21600, 0, 17280, 0, 3240, false, -69120, 2, 8⟩,
  ⟨-8, 8, 207360, -3, -2, 7560, 0, 86400, 0, 5400, false, -475200, 2, 8⟩,
  ⟨-8, 8, 138240, -3, -2, -18360, 0, 86400, 0, 5400, false, -475200, 2, 8⟩,
  ⟨3, 2, 0, 3, -2, 0, 0, 25920, 0, 25920, true, 0, 2, 2⟩,
  ⟨2, 0, -8640, 3, -2, -25920, 0, 8640, 0, 17280, false, -17280, 2, 2⟩,
  ⟨8, 8, 34560, 3, -2, -19440, 0, 86400, 0, 10800, false, -172800, 2, 8⟩,
  ⟨8, 8, 51840, 3, -2, -23760, 0, 86400, 0, 10800, false, -259200, 2, 8⟩,
  ⟨8, 8, 69120, 3, -2, -28080, 0, 86400, 0, 10800, false, -345600, 2, 8⟩,
  ⟨-8, 8, 172800, -3, 2, 51840, 0, 17280, 0, 360, false, -86400, 2, 8⟩
]

private def geomTable_chunk_4 : List WGeom := [
  ⟨-8, 8, 103680, -3, 2, 25920, 0, 17280, 0, 360, false, -86400, 2, 8⟩,
  ⟨8, 8, 103680, 3, -2, -27720, 0, 86400, 0, 9000, false, -446400, 2, 8⟩,
  ⟨8, 8, 51840, 3, -2, -12960, 0, 86400, 0, 10800, false, -172800, 2, 8⟩,
  ⟨-8, 8, 103680, -3, 2, 30240, 0, 17280, 0, 4320, false, -51840, 2, 8⟩,
  ⟨8, 8, 69120, 3, -2, -38880, 0, 86400, 0, 5400, false, -432000, 2, 8⟩,
  ⟨8, 8, 138240, 3, -2, -12960, 0, 86400, 0, 5400, false, -432000, 2, 8⟩,
  ⟨8, 8, 86400, 3, -2, -37800, 0, 86400, 0, 5400, false, -475200, 2, 8⟩,
  ⟨-8, 8, 69120, -3, 2, 19440, 0, 17280, 0, 2160, false, -34560, 2, 8⟩,
  ⟨8, 8, 69120, 3, -2, -17280, 0, 86400, 0, 10800, false, -259200, 2, 8⟩,
  ⟨-8, 8, 120960, -3, 2, 34560, 0, 17280, 0, 3960, false, -69120, 2, 8⟩,
  ⟨8, 8, 118080, 3, -2, -29520, 0, 86400, 0, 1800, false, -504000, 2, 8⟩,
  ⟨-8, 8, 86400, -3, 2, 25920, 0, 17280, 0, 4320, false, -34560, 2, 8⟩,
  ⟨8, 8, 86400, 3, -2, -21600, 0, 86400, 0, 16200, false, -345600, 2, 8⟩,
  ⟨-8, 8, 138240, -3, 2, 37800, 0, 17280, 0, 1080, false, -95040, 2, 8⟩,
  ⟨8, 8, -51840, 2, 0, -12960, 0, 69120, 0, 4320, true, 0, 2, 8⟩,
  ⟨8, 8, -34560, 2, 0, -12960, 0, 69120, 0, 4320, true, -34560, 2, 8⟩,
  ⟨8, 8, -17280, 2, 0, -12960, 0, 69120, 0, 4320, true, -69120, 2, 8⟩,
  ⟨-8, 8, 86400, -2, 0, 8640, 0, 69120, 0, 720, true, -103680, 2, 8⟩,
  ⟨8, 8, 17280, 2, 0, -9360, 0, 69120, 0, 3600, true, -109440, 2, 8⟩,
  ⟨8, 8, -34560, 2, 0, -8640, 0, 69120, 0, 4320, true, 0, 2, 8⟩,
  ⟨-8, 8, 86400, -2, 0, 17280, 0, 69120, 0, 8640, true, -34560, 2, 8⟩,
  ⟨8, 8, 51840, 2, 0, 0, 0, 69120, 0, 2160, true, -103680, 2, 8⟩,
  ⟨8, 8, 0, 2, 0, -15120, 0, 69120, 0, 2160, true, -120960, 2, 8⟩,
  ⟨-8, 8, 51840, -2, 0, 12960, 0, 69120, 0, 4320, true, 0, 2, 8⟩
]

private def geomTable_chunk_5 : List WGeom := [
  ⟨8, 8, -17280, 2, 0, -8640, 0, 69120, 0, 4320, true, -34560, 2, 8⟩,
  ⟨-8, 8, 103680, -2, 0, 17280, 0, 69120, 0, 7920, true, -69120, 2, 8⟩,
  ⟨8, 8, 31680, 2, 0, -8640, 0, 69120, 0, 720, true, -132480, 2, 8⟩,
  ⟨-8, 8, 69120, -2, 0, 17280, 0, 69120, 0, 8640, true, 0, 2, 8⟩,
  ⟨8, 8, 0, 2, 0, -8640, 0, 69120, 0, 6480, true, -69120, 2, 8⟩,
  ⟨-8, 8, 120960, -2, 0, 15120, 0, 69120, 0, 2160, true, -120960, 2, 8⟩,
  ⟨-2, 0, 4320, -8, -8, 17280, 0, 4320, 0, 69120, true, 0, 8, 2⟩,
  ⟨-8, 8, 103680, -8, -8, 69120, 0, 34560, 0, 69120, true, -276480, 8, 8⟩,
  ⟨-8, 8, 34560, -8, -8, 0, 0, 34560, 0, 69120, true, -276480, 8, 8⟩,
  ⟨-8, 8, 120960, -8, -8, 51840, 0, 34560, 0, 63360, true, -552960, 8, 8⟩,
  ⟨-8, 8, 51840, -8, -8, -17280, 0, 34560, 0, 63360, true, -552960, 8, 8⟩,
  ⟨-8, 8, 17280, -8, -8, 17280, 0, 34560, 0, 69120, true, 0, 8, 8⟩,
  ⟨-2, 0, 4320, -8, -8, 34560, 0, 4320, 0, 69120, true, 34560, 8, 2⟩,
  ⟨-8, 8, 86400, -8, -8, 17280, 0, 34560, 0, 5760, true, -552960, 8, 8⟩,
  ⟨-8, 8, 69120, -8, -8, 103680, 0, 34560, 0, 69120, true, 276480, 8, 8⟩,
  ⟨-2, 0, 4320, -8, -8, 51840, 0, 4320, 0, 69120, true, 69120, 8, 2⟩,
  ⟨-8, 8, 69120, -8, -8, 103680, 0, 34560, 0, 69120, true, 276480, 8, 8⟩,
  ⟨-8, 8, 86400, -8, -8, 86400, 0, 34560, 0, 63360, true, 0, 8, 8⟩,
  ⟨-8, 8, 103680, -8, -8, 51840, 0, 34560, 0, 17280, true, -414720, 8, 8⟩,
  ⟨-8, 8, 34560, -8, -8, -17280, 0, 34560, 0, 17280, true, -414720, 8, 8⟩,
  ⟨2, 0, -8640, 8, -8, 17280, 0, 720, 0, 69120, true, 103680, 8, 2⟩,
  ⟨-2, 0, 7920, -8, -8, 86400, 0, 3600, 0, 69120, true, 109440, 8, 2⟩,
  ⟨-8, 8, 28800, -8, -8, 17280, 0, 28800, 0, 17280, true, -92160, 8, 8⟩,
  ⟨-2, 0, 8640, -8, -8, 34560, 0, 4320, 0, 69120, true, 0, 8, 2⟩
]

private def geomTable_chunk_6 : List WGeom := [
  ⟨-8, 8, 120960, -8, -8, 17280, 0, 34560, 0, 5760, true, -829440, 8, 8⟩,
  ⟨-8, 8, 51840, -8, -8, 17280, 0, 34560, 0, 69120, true, -276480, 8, 8⟩,
  ⟨-8, 8, 86400, -8, -8, 86400, 0, 34560, 0, 34560, true, 0, 8, 8⟩,
  ⟨-8, 8, 17280, -8, -8, 17280, 0, 34560, 0, 34560, true, 0, 8, 8⟩,
  ⟨-8, 8, 69120, -8, -8, 0, 0, 34560, 0, 63360, true, -552960, 8, 8⟩,
  ⟨-8, 8, 103680, -8, -8, 103680, 0, 34560, 0, 69120, true, 0, 8, 8⟩,
  ⟨-8, 8, 34560, -8, -8, 34560, 0, 34560, 0, 69120, true, 0, 8, 8⟩,
  ⟨2, 0, 0, 8, -8, 17280, 0, 8640, 0, 69120, true, 34560, 8, 2⟩,
  ⟨8, 8, -51840, 8, -8, -51840, 0, 69120, 0, 34560, true, 0, 8, 8⟩,
  ⟨8, 8, 17280, 8, -8, 17280, 0, 69120, 0, 34560, true, 0, 8, 8⟩,
  ⟨8, 8, 34560, 8, -8, 0, 0, 69120, 0, 34560, true, -276480, 8, 8⟩,
  ⟨8, 8, 0, 8, -8, -74880, 0, 69120, 0, 28800, true, -599040, 8, 8⟩,
  ⟨8, 8, 69120, 8, -8, -5760, 0, 69120, 0, 28800, true, -599040, 8, 8⟩,
  ⟨8, 8, 34560, 8, -8, -34560, 0, 69120, 0, 17280, true, -552960, 8, 8⟩,
  ⟨8, 8, 51840, 8, -8, -34560, 0, 69120, 0, 17280, true, -691200, 8, 8⟩,
  ⟨8, 8, 14400, 8, -8, -83520, 0, 69120, 0, 5760, true, -783360, 8, 8⟩,
  ⟨8, 8, 83520, 8, -8, -14400, 0, 69120, 0, 5760, true, -783360, 8, 8⟩,
  ⟨8, 8, 51840, 8, -8, 17280, 0, 69120, 0, 51840, true, -276480, 8, 8⟩,
  ⟨-2, 0, 17280, -8, -8, 120960, 0, 2160, 0, 69120, true, 103680, 8, 2⟩,
  ⟨-8, 8, 69120, -8, -8, 51840, 0, 17280, 0, 17280, true, -138240, 8, 8⟩,
  ⟨-2, 0, 2160, -8, -8, 69120, 0, 2160, 0, 69120, true, 120960, 8, 2⟩,
  ⟨-8, 8, 69120, -8, -8, 69120, 0, 17280, 0, 17280, true, 0, 8, 8⟩,
  ⟨2, 0, -4320, 8, -8, -17280, 0, 4320, 0, 69120, true, 0, 8, 2⟩,
  ⟨8, 8, 17280, 8, -8, -17280, 0, 34560, 0, 34560, true, -276480, 8, 8⟩
]

private def geomTable_chunk_7 : List WGeom := [
  ⟨8, 8, 34560, 8, -8, -34560, 0, 34560, 0, 34560, true, -552960, 8, 8⟩,
  ⟨8, 8, -34560, 8, -8, -69120, 0, 34560, 0, 34560, true, -276480, 8, 8⟩,
  ⟨8, 8, -17280, 8, -8, -86400, 0, 34560, 0, 51840, true, -552960, 8, 8⟩,
  ⟨8, 8, 51840, 8, -8, -17280, 0, 34560, 0, 51840, true, -552960, 8, 8⟩,
  ⟨-2, 0, 8640, -8, -8, 51840, 0, 4320, 0, 69120, true, 34560, 8, 2⟩,
  ⟨-8, 8, 103680, -8, -8, 103680, 0, 34560, 0, 69120, true, 0, 8, 8⟩,
  ⟨-8, 8, 34560, -8, -8, 34560, 0, 34560, 0, 69120, true, 0, 8, 8⟩,
  ⟨-8, 8, 120960, -8, -8, 86400, 0, 34560, 0, 63360, true, -276480, 8, 8⟩,
  ⟨-8, 8, 51840, -8, -8, 17280, 0, 34560, 0, 63360, true, -276480, 8, 8⟩,
  ⟨-8, 8, 17280, -8, -8, 51840, 0, 34560, 0, 69120, true, 276480, 8, 8⟩,
  ⟨2, 0, 0, 8, -8, 34560, 0, 7920, 0, 69120, true, 69120, 8, 2⟩,
  ⟨8, 8, 17280, 8, -8, 17280, 0, 63360, 0, 34560, true, 0, 8, 8⟩,
  ⟨8, 8, -17280, 8, -8, -57600, 0, 63360, 0, 28800, true, -322560, 8, 8⟩,
  ⟨8, 8, 51840, 8, -8, 11520, 0, 63360, 0, 28800, true, -322560, 8, 8⟩,
  ⟨8, 8, 17280, 8, -8, -17280, 0, 63360, 0, 17280, true, -276480, 8, 8⟩,
  ⟨8, 8, 34560, 8, -8, -17280, 0, 63360, 0, 17280, true, -414720, 8, 8⟩,
  ⟨8, 8, -2880, 8, -8, -66240, 0, 63360, 0, 5760, true, -506880, 8, 8⟩,
  ⟨8, 8, 34560, 8, -8, 34560, 0, 63360, 0, 51840, true, 0, 8, 8⟩,
  ⟨-2, 0, 8640, -8, -8, 100800, 0, 720, 0, 69120, true, 132480, 8, 2⟩,
  ⟨2, 0, 0, 8, -8, 0, 0, 8640, 0, 69120, true, 0, 8, 2⟩,
  ⟨8, 8, -51840, 8, -8, -51840, 0, 69120, 0, 34560, true, 0, 8, 8⟩,
  ⟨8, 8, 34560, 8, -8, 0, 0, 69120, 0, 34560, true, -276480, 8, 8⟩,
  ⟨8, 8, -17280, 8, -8, -86400, 0, 69120, 0, 34560, true, -552960, 8, 8⟩,
  ⟨8, 8, 51840, 8, -8, -17280, 0, 69120, 0, 34560, true, -552960, 8, 8⟩
]

private def geomTable_chunk_8 : List WGeom := [
  ⟨8, 8, 51840, 8, -8, -51840, 0, 69120, 0, 17280, true, -829440, 8, 8⟩,
  ⟨8, 8, 0, 8, -8, -120960, 0, 69120, 0, 17280, true, -967680, 8, 8⟩,
  ⟨8, 8, 69120, 8, -8, -51840, 0, 69120, 0, 17280, true, -967680, 8, 8⟩,
  ⟨8, 8, -17280, 8, -8, -51840, 0, 69120, 0, 34560, true, -276480, 8, 8⟩,
  ⟨8, 8, 0, 8, -8, -69120, 0, 69120, 0, 51840, true, -552960, 8, 8⟩,
  ⟨8, 8, 69120, 8, -8, 0, 0, 69120, 0, 51840, true, -552960, 8, 8⟩,
  ⟨-2, 0, 8640, -8, -8, 69120, 0, 6480, 0, 69120, true, 69120, 8, 2⟩,
  ⟨-8, 8, 86400, -8, -8, 120960, 0, 51840, 0, 69120, true, 276480, 8, 8⟩,
  ⟨-8, 8, 103680, -8, -8, 103680, 0, 51840, 0, 63360, true, 0, 8, 8⟩,
  ⟨-8, 8, 120960, -8, -8, 69120, 0, 51840, 0, 17280, true, -414720, 8, 8⟩,
  ⟨-8, 8, 51840, -8, -8, 0, 0, 51840, 0, 17280, true, -414720, 8, 8⟩,
  ⟨2, 0, -2160, 8, -8, 51840, 0, 2160, 0, 69120, true, 120960, 8, 2⟩
]

private def geomTree : BTree WGeom := (.node 96 (.node 48 (.node 24 (.chunk geomTable_chunk_0) (.chunk geomTable_chunk_1)) (.node 24 (.chunk geomTable_chunk_2) (.chunk geomTable_chunk_3))) (.node 48 (.node 24 (.chunk geomTable_chunk_4) (.chunk geomTable_chunk_5)) (.node 24 (.chunk geomTable_chunk_6) (.node 24 (.chunk geomTable_chunk_7) (.chunk geomTable_chunk_8)))))

def geomTable : List WGeom := geomTree.toList

private def profileTable_chunk_0 : List (Nat × List Nat) := [
  (53910, [59, 3, 25, 117, 126, 132, 135, 151, 178, 187, 128, 150, 153, 174, 181, 197, 202, 85]),
  (53400, [1, 3, 117, 126, 132, 135, 151, 178, 187, 128, 131, 150, 153, 154, 161, 174, 177, 179, 181, 185, 189, 197, 202, 90]),
  (56400, [1, 3, 117, 126, 132, 135, 151, 164, 178, 187, 131, 142, 147, 150, 153, 161, 174, 177, 179, 181, 185, 189, 90]),
  (57600, [0, 23, 117, 126, 132, 135, 151, 164, 178, 187]),
  (57600, [0, 23, 126, 132, 135, 151, 178, 187, 198, 203]),
  (54000, [0, 23, 126, 132, 135, 151, 178, 187, 198]),
  (54000, [0, 23, 143, 151, 166, 172, 178, 187, 198]),
  (57600, [0, 23, 141, 143, 151, 166, 172, 178, 187, 198]),
  (54000, [0, 23, 113, 143, 151, 166, 172, 187, 198]),
  (57600, [0, 23, 113, 143, 151, 166, 172, 186, 187, 198]),
  (54360, [0, 23, 116, 119, 120, 122, 123, 124, 140, 98]),
  (56160, [0, 23, 69, 116, 119, 120, 122, 123, 124, 140, 98]),
  (57600, [0, 23, 115, 116, 119, 120, 122, 123, 124, 140]),
  (57600, [0, 23, 114, 115, 116, 119, 120, 121, 123, 124]),
  (56160, [0, 23, 103, 114, 115, 116, 120, 121, 123, 124, 76]),
  (54360, [0, 23, 114, 115, 116, 120, 121, 123, 124, 76]),
  (54360, [0, 23, 111, 112, 116, 121, 123, 124, 125, 92]),
  (56160, [0, 23, 60, 111, 112, 116, 121, 123, 124, 125, 92]),
  (57600, [0, 23, 110, 111, 112, 116, 121, 123, 124, 125]),
  (57600, [0, 23, 110, 111, 112, 116, 118, 121, 123, 162]),
  (56100, [26, 24, 110, 111, 112, 116, 118, 121, 123, 162, 134, 136, 137, 146, 152, 165, 180, 188, 195, 199, 200, 58]),
  (55260, [26, 24, 107, 110, 111, 112, 116, 118, 121, 162, 127, 137, 149, 152, 169, 173, 180, 188, 195, 196, 199, 200, 201, 58, 84]),
  (53910, [91, 2, 24, 110, 111, 112, 116, 118, 121, 162, 127, 149, 152, 173, 180, 196, 201, 84]),
  (56400, [26, 24, 110, 111, 112, 116, 118, 121, 123, 162, 134, 136, 137, 146, 152, 165, 180, 184, 188, 195, 199, 200, 58]),
  (54360, [0, 23, 113, 143, 151, 166, 172, 187, 198, 98]),
  (54000, [0, 23, 141, 143, 151, 166, 172, 187, 198]),
  (56160, [0, 23, 69, 114, 116, 119, 120, 121, 123, 124, 98]),
  (56400, [1, 3, 126, 132, 135, 151, 178, 187, 198, 203, 131, 142, 147, 150, 153, 161, 174, 177, 179, 181, 185, 189, 90]),
  (54360, [0, 23, 114, 116, 119, 120, 121, 123, 124, 98]),
  (56100, [26, 24, 110, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 146, 152, 165, 180, 188, 195, 199, 200, 58]),
  (52200, [1, 3, 126, 132, 135, 151, 178, 187, 198, 142, 150, 161, 167, 174, 176, 182, 183, 189, 191, 90]),
  (53460, [26, 24, 60, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 195, 200, 58, 92])
]

private def profileTable_chunk_1 : List (Nat × List Nat) := [
  (56400, [26, 24, 110, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 146, 152, 165, 180, 184, 188, 195, 199, 200, 58]),
  (51660, [26, 24, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 195, 200, 58, 92]),
  (53760, [26, 24, 60, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 184, 195, 200, 58, 92]),
  (53100, [1, 3, 117, 126, 132, 135, 151, 178, 187, 128, 150, 154, 156, 161, 167, 174, 176, 182, 183, 189, 191, 197, 90]),
  (49500, [1, 3, 126, 132, 135, 151, 178, 187, 128, 150, 154, 156, 161, 167, 174, 176, 182, 183, 189, 191, 197, 90]),
  (52200, [1, 3, 126, 132, 135, 151, 178, 187, 198, 150, 154, 161, 167, 174, 176, 182, 183, 189, 191, 90]),
  (52200, [1, 3, 143, 151, 166, 172, 178, 187, 198, 150, 154, 161, 167, 174, 176, 182, 183, 189, 191, 90]),
  (50400, [0, 23, 143, 151, 166, 172, 187, 198]),
  (54720, [0, 23, 69, 103, 114, 116, 120, 121, 123, 124, 76, 98]),
  (51660, [26, 24, 114, 115, 116, 120, 121, 123, 124, 134, 136, 137, 163, 180, 195, 200, 58, 76]),
  (51960, [26, 24, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 184, 195, 200, 58, 92]),
  (53220, [26, 24, 60, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 184, 195, 196, 200, 58, 84, 92]),
  (51780, [26, 24, 60, 107, 111, 112, 116, 118, 121, 127, 137, 138, 149, 169, 173, 180, 184, 195, 196, 200, 58, 84, 92]),
  (51360, [26, 24, 114, 115, 116, 120, 121, 123, 124, 134, 136, 137, 163, 180, 195, 58, 76]),
  (51480, [26, 24, 60, 107, 111, 112, 116, 118, 121, 127, 137, 138, 149, 169, 173, 180, 195, 196, 200, 58, 84, 92]),
  (53910, [59, 3, 25, 117, 126, 132, 135, 151, 178, 187, 128, 150, 156, 174, 176, 191, 197, 85]),
  (50760, [0, 23, 143, 151, 166, 172, 187, 198, 98]),
  (52920, [0, 23, 103, 114, 116, 120, 121, 123, 124, 76, 98]),
  (53280, [0, 23, 69, 114, 116, 120, 121, 123, 124, 76, 92, 98]),
  (51780, [26, 24, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 184, 195, 196, 200, 58, 76, 84, 92]),
  (48780, [91, 2, 24, 60, 111, 112, 116, 118, 121, 127, 138, 149, 173, 180, 196, 84, 92]),
  (47400, [1, 3, 143, 151, 166, 172, 187, 198, 145, 157, 158, 167, 176, 191, 90]),
  (49080, [26, 24, 69, 114, 116, 120, 121, 123, 124, 137, 195, 58, 76, 92, 98]),
  (49380, [26, 24, 69, 114, 116, 120, 121, 123, 124, 137, 180, 195, 58, 76, 92, 98]),
  (51360, [26, 24, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 195, 58, 92]),
  (52920, [26, 24, 60, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 195, 196, 200, 58, 84, 92]),
  (51480, [26, 24, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 195, 196, 200, 58, 76, 84, 92]),
  (50310, [59, 3, 25, 126, 132, 135, 151, 178, 187, 128, 150, 156, 174, 176, 191, 197, 85]),
  (47760, [1, 3, 143, 151, 166, 172, 187, 198, 145, 157, 158, 167, 176, 191, 90, 98]),
  (48720, [26, 24, 103, 114, 116, 120, 121, 123, 124, 137, 195, 58, 76, 98]),
  (47280, [26, 24, 114, 116, 120, 121, 123, 124, 137, 195, 58, 76, 92, 98]),
  (51660, [26, 24, 111, 112, 116, 121, 123, 124, 125, 134, 136, 137, 163, 180, 184, 195, 58, 92])
]

private def profileTable_chunk_2 : List (Nat × List Nat) := [
  (50580, [91, 2, 24, 111, 112, 116, 121, 124, 125, 127, 138, 149, 173, 180, 196, 76, 84, 92]),
  (47700, [91, 2, 24, 111, 112, 116, 118, 121, 127, 138, 149, 173, 180, 196, 76, 84, 92]),
  (47580, [26, 24, 114, 116, 120, 121, 123, 124, 137, 180, 195, 58, 76, 92, 98]),
  (54360, [59, 3, 25, 117, 126, 132, 135, 151, 178, 187, 128, 150, 153, 160, 174, 181, 197, 202, 85]),
  (51120, [0, 23, 103, 116, 120, 122, 123, 124, 76, 98]),
  (51660, [26, 24, 114, 115, 116, 120, 121, 123, 124, 134, 136, 137, 163, 180, 184, 195, 58, 76]),
  (51480, [26, 24, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 184, 195, 196, 58, 76, 84, 92]),
  (54360, [91, 2, 24, 110, 111, 112, 116, 118, 121, 162, 127, 149, 152, 159, 173, 180, 196, 201, 84]),
  (48420, [26, 24, 103, 114, 116, 120, 121, 123, 124, 195, 58, 76, 98]),
  (51360, [1, 3, 113, 143, 151, 166, 172, 187, 198, 145, 157, 158, 167, 176, 191, 90, 98]),
  (46620, [26, 24, 103, 116, 120, 122, 123, 124, 195, 58, 76, 98]),
  (49680, [26, 24, 69, 114, 116, 120, 121, 123, 124, 137, 180, 184, 195, 58, 76, 92, 98]),
  (51180, [26, 24, 107, 111, 112, 116, 121, 124, 125, 127, 137, 138, 149, 169, 173, 180, 195, 196, 58, 76, 84, 92]),
  (49230, [91, 2, 24, 60, 111, 112, 116, 118, 121, 127, 138, 149, 159, 173, 180, 196, 84, 92]),
  (51390, [59, 3, 25, 61, 117, 126, 132, 151, 178, 187, 128, 139, 150, 174, 176, 191, 197, 72, 85]),
  (50670, [59, 3, 25, 117, 126, 132, 151, 178, 187, 128, 139, 150, 174, 176, 191, 197, 85]),
  (44400, [1, 3, 126, 132, 135, 151, 187, 145, 148, 157, 167, 168, 176, 191, 197, 90]),
  (44400, [1, 3, 143, 151, 166, 172, 187, 145, 148, 157, 167, 168, 176, 191, 197, 90]),
  (46260, [1, 3, 113, 143, 166, 172, 187, 198, 192, 90, 98]),
  (52920, [1, 26, 103, 113, 143, 166, 172, 187, 198, 98, 104]),
  (48240, [1, 26, 103, 116, 122, 123, 124, 98, 104]),
  (46980, [26, 24, 78, 103, 116, 122, 123, 124, 133, 58, 76, 98, 104]),
  (48720, [26, 24, 103, 114, 116, 120, 121, 123, 124, 180, 195, 58, 76, 98]),
  (47280, [26, 24, 114, 116, 120, 121, 123, 124, 180, 195, 58, 76, 92, 98]),
  (51360, [26, 24, 69, 107, 114, 116, 120, 121, 124, 127, 137, 180, 184, 195, 196, 58, 76, 84, 92, 98]),
  (51000, [26, 24, 69, 107, 114, 116, 120, 121, 124, 127, 137, 180, 184, 195, 196, 58, 76, 84, 92]),
  (50640, [26, 24, 69, 107, 112, 116, 121, 124, 125, 127, 137, 180, 184, 195, 196, 58, 76, 84, 93]),
  (50640, [26, 24, 62, 107, 112, 116, 121, 124, 125, 127, 137, 180, 184, 195, 196, 58, 76, 84, 93]),
  (51390, [91, 2, 24, 60, 99, 111, 112, 118, 121, 127, 138, 149, 159, 173, 175, 196, 71, 84, 92]),
  (46710, [91, 2, 24, 60, 111, 112, 118, 121, 127, 138, 149, 173, 175, 190, 196, 71, 84]),
  (50340, [26, 24, 62, 107, 112, 116, 121, 124, 125, 127, 137, 180, 195, 196, 58, 76, 84, 93]),
  (47880, [26, 24, 114, 116, 120, 121, 123, 124, 137, 180, 184, 195, 58, 76, 92, 98])
]

private def profileTable_chunk_3 : List (Nat × List Nat) := [
  (50340, [26, 24, 69, 107, 112, 116, 121, 124, 125, 127, 137, 180, 195, 196, 58, 76, 84, 93]),
  (48150, [91, 2, 24, 111, 112, 116, 118, 121, 127, 138, 149, 159, 173, 180, 196, 76, 84, 92]),
  (42660, [1, 3, 143, 166, 172, 187, 198, 192, 90, 98]),
  (48780, [26, 24, 78, 103, 114, 116, 121, 123, 124, 133, 58, 76, 98, 104]),
  (50700, [26, 24, 69, 107, 114, 116, 120, 121, 124, 127, 137, 180, 195, 196, 58, 76, 84, 92]),
  (50640, [26, 24, 62, 107, 112, 116, 121, 124, 125, 127, 137, 155, 180, 195, 196, 58, 76, 84, 93]),
  (45360, [59, 3, 25, 126, 132, 135, 151, 187, 168, 176, 191, 197, 85]),
  (45120, [1, 3, 143, 151, 166, 172, 187, 145, 148, 157, 167, 168, 176, 191, 197, 90, 98]),
  (47340, [26, 24, 78, 114, 116, 121, 123, 124, 133, 58, 76, 92, 98, 104]),
  (49560, [26, 24, 107, 114, 116, 120, 121, 124, 127, 137, 180, 184, 195, 196, 58, 76, 84, 92, 98]),
  (50640, [26, 24, 69, 107, 112, 116, 121, 124, 125, 127, 137, 155, 180, 195, 196, 58, 76, 84, 93]),
  (50040, [91, 2, 24, 62, 112, 116, 121, 124, 125, 127, 155, 180, 196, 76, 84, 93]),
  (50310, [91, 2, 24, 99, 111, 112, 118, 121, 127, 138, 149, 159, 173, 175, 196, 71, 76, 84, 92]),
  (51120, [1, 26, 103, 143, 166, 172, 187, 198, 98, 104]),
  (45360, [1, 26, 116, 122, 123, 124, 92, 98, 104]),
  (48960, [1, 26, 114, 116, 121, 123, 124, 92, 98, 104]),
  (47580, [26, 24, 114, 116, 120, 121, 123, 124, 180, 184, 195, 58, 76, 92, 98]),
  (49560, [26, 24, 107, 114, 116, 120, 121, 124, 127, 137, 180, 184, 195, 196, 58, 76, 84, 92, 93]),
  (50040, [91, 2, 24, 69, 112, 116, 121, 124, 125, 127, 155, 180, 196, 76, 84, 93]),
  (45990, [91, 2, 24, 111, 112, 118, 121, 127, 138, 149, 173, 175, 190, 196, 71, 76, 84]),
  (49260, [26, 24, 107, 114, 116, 120, 121, 124, 127, 137, 180, 195, 196, 58, 76, 84, 92, 93]),
  (49260, [26, 24, 107, 114, 116, 120, 121, 124, 127, 180, 184, 195, 196, 58, 76, 84, 92, 98]),
  (51000, [26, 24, 69, 107, 114, 116, 120, 121, 124, 127, 137, 155, 180, 195, 196, 58, 76, 84, 92]),
  (51030, [91, 2, 24, 111, 112, 116, 121, 124, 125, 127, 138, 149, 159, 173, 180, 196, 76, 84, 92]),
  (49260, [26, 24, 107, 114, 116, 120, 121, 124, 127, 180, 184, 195, 196, 58, 76, 84, 92, 93]),
  (49560, [26, 24, 107, 114, 116, 120, 121, 124, 127, 137, 155, 180, 195, 196, 58, 76, 84, 92, 93]),
  (47640, [26, 24, 78, 114, 116, 121, 123, 124, 133, 184, 58, 76, 92, 98, 104]),
  (48960, [26, 24, 107, 114, 116, 120, 121, 124, 127, 180, 195, 196, 58, 76, 84, 92, 93]),
  (50490, [91, 2, 24, 62, 112, 116, 121, 124, 125, 127, 155, 159, 180, 196, 76, 84, 93]),
  (52110, [59, 3, 25, 117, 126, 132, 151, 178, 187, 128, 139, 150, 174, 176, 191, 197, 72, 77, 85]),
  (46620, [59, 3, 25, 117, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 85]),
  (43020, [59, 3, 25, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 85])
]

private def profileTable_chunk_4 : List (Nat × List Nat) := [
  (45648, [59, 3, 25, 126, 132, 135, 151, 187, 168, 176, 191, 197, 85, 98]),
  (46368, [59, 3, 25, 143, 151, 166, 172, 187, 168, 176, 191, 197, 85, 98]),
  (40320, [1, 3, 143, 166, 172, 187, 148, 168, 192, 194, 90, 98]),
  (51480, [1, 26, 113, 143, 166, 172, 187, 198, 92, 98, 104]),
  (49320, [26, 24, 78, 107, 114, 116, 121, 124, 127, 133, 184, 196, 58, 76, 84, 92, 98, 104]),
  (48960, [26, 24, 107, 114, 116, 120, 121, 124, 127, 180, 195, 196, 58, 76, 84, 92, 98]),
  (49260, [26, 24, 107, 114, 116, 120, 121, 124, 127, 155, 180, 195, 196, 58, 76, 84, 92, 93]),
  (47160, [91, 2, 24, 114, 116, 120, 121, 124, 127, 155, 180, 196, 76, 84, 92, 93]),
  (47160, [91, 2, 24, 112, 116, 121, 124, 125, 127, 155, 180, 196, 76, 84, 92, 93]),
  (50490, [91, 2, 24, 69, 112, 116, 121, 124, 125, 127, 155, 159, 180, 196, 76, 84, 93]),
  (51300, [91, 2, 24, 62, 99, 112, 121, 124, 125, 127, 129, 155, 159, 175, 196, 71, 76, 84, 93]),
  (50220, [91, 2, 24, 62, 99, 112, 118, 121, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (50310, [91, 2, 24, 99, 111, 112, 118, 121, 127, 138, 149, 173, 175, 190, 196, 71, 76, 84, 92]),
  (49020, [26, 24, 78, 107, 114, 116, 121, 124, 127, 133, 196, 58, 76, 84, 92, 98, 104]),
  (49140, [59, 3, 25, 61, 117, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 85]),
  (48240, [1, 26, 103, 143, 166, 172, 187, 98, 104]),
  (49680, [1, 26, 107, 114, 116, 121, 124, 84, 92, 98, 104]),
  (49020, [26, 24, 78, 107, 114, 116, 121, 124, 127, 133, 196, 58, 76, 84, 92, 93, 104]),
  (51300, [91, 2, 24, 69, 99, 112, 121, 124, 125, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (51300, [91, 2, 24, 62, 99, 112, 121, 124, 125, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (46260, [91, 2, 24, 62, 112, 118, 121, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (49320, [26, 24, 78, 107, 114, 116, 121, 124, 127, 133, 155, 196, 58, 76, 84, 92, 93, 104]),
  (47610, [91, 2, 24, 112, 116, 121, 124, 125, 127, 155, 159, 180, 196, 76, 84, 92, 93]),
  (47340, [59, 3, 25, 61, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 85]),
  (47880, [1, 26, 143, 166, 172, 187, 198, 92, 98, 104]),
  (49680, [1, 26, 107, 114, 116, 121, 124, 84, 92, 93, 104]),
  (48780, [91, 2, 24, 69, 112, 121, 124, 125, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (46260, [91, 2, 24, 69, 112, 118, 121, 127, 129, 155, 175, 190, 196, 71, 76, 84, 93]),
  (48060, [59, 3, 25, 117, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 77, 85]),
  (43596, [59, 3, 25, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 85, 98]),
  (42318, [59, 3, 25, 143, 166, 172, 187, 168, 192, 194, 85, 98]),
  (45360, [1, 26, 143, 166, 172, 187, 92, 98, 104])
]

private def profileTable_chunk_5 : List (Nat × List Nat) := [
  (47070, [91, 2, 24, 78, 114, 116, 121, 124, 127, 155, 196, 76, 84, 92, 93, 104]),
  (48420, [91, 2, 24, 99, 112, 121, 124, 125, 127, 129, 155, 159, 175, 196, 71, 76, 84, 92, 93]),
  (48960, [1, 26, 113, 143, 166, 172, 187, 92, 98, 104]),
  (47880, [1, 26, 107, 116, 122, 124, 84, 92, 98, 104]),
  (47610, [91, 2, 24, 114, 116, 120, 121, 124, 127, 155, 159, 180, 196, 76, 84, 92, 93]),
  (47970, [91, 2, 24, 99, 112, 121, 124, 125, 127, 129, 155, 190, 196, 71, 76, 84, 92, 93]),
  (48420, [91, 2, 24, 99, 112, 121, 124, 125, 127, 129, 155, 175, 190, 196, 71, 76, 84, 92, 93]),
  (47520, [91, 2, 24, 78, 114, 116, 121, 124, 127, 155, 159, 196, 76, 84, 92, 93, 104]),
  (47970, [59, 3, 25, 63, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 81, 85]),
  (45090, [59, 3, 25, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 85]),
  (47916, [59, 3, 25, 61, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 85, 98]),
  (39096, [59, 3, 25, 126, 132, 187, 168, 171, 192, 194, 85, 98]),
  (39888, [59, 3, 25, 143, 166, 187, 168, 171, 192, 194, 85, 98]),
  (48816, [26, 59, 103, 143, 166, 172, 187, 85, 98, 104]),
  (45360, [1, 26, 113, 143, 166, 172, 92, 98, 104]),
  (49680, [1, 26, 107, 113, 143, 166, 172, 92, 98, 104, 108]),
  (45720, [1, 26, 107, 116, 122, 92, 98, 104, 108]),
  (49320, [1, 26, 86, 107, 116, 122, 84, 92, 98, 104, 108]),
  (46080, [1, 91, 114, 116, 121, 124, 84, 92, 93, 104]),
  (50580, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 144, 155, 159, 196, 71, 76, 84, 92, 93, 104]),
  (50580, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 144, 155, 159, 196, 71, 76, 84, 92, 93, 94]),
  (50220, [91, 2, 24, 78, 99, 121, 124, 125, 127, 129, 144, 155, 159, 196, 71, 76, 84, 92, 93, 94]),
  (50220, [91, 2, 24, 64, 99, 121, 124, 125, 127, 129, 144, 155, 159, 196, 71, 76, 84, 92, 93, 94]),
  (44730, [91, 2, 24, 112, 121, 124, 125, 127, 129, 155, 190, 196, 71, 76, 84, 93]),
  (48330, [91, 2, 24, 69, 112, 121, 124, 125, 127, 129, 155, 190, 196, 71, 76, 84, 93]),
  (49050, [91, 2, 24, 62, 105, 112, 118, 129, 170, 175, 190, 196, 71, 76, 80, 84, 93]),
  (44010, [91, 2, 24, 62, 112, 118, 129, 170, 175, 190, 196, 71, 76, 80, 84]),
  (49770, [91, 2, 24, 64, 99, 121, 124, 125, 127, 129, 144, 155, 196, 71, 76, 84, 92, 93, 94]),
  (49770, [91, 2, 24, 78, 99, 121, 124, 125, 127, 129, 144, 155, 196, 71, 76, 84, 92, 93, 94]),
  (41760, [1, 26, 143, 166, 172, 92, 98, 104]),
  (51120, [1, 26, 86, 107, 114, 116, 121, 84, 92, 98, 104, 108]),
  (50130, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 155, 159, 196, 71, 76, 84, 92, 93, 104])
]

private def profileTable_chunk_6 : List (Nat × List Nat) := [
  (50130, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 144, 155, 196, 71, 76, 84, 92, 93, 94]),
  (45810, [91, 2, 24, 69, 112, 118, 121, 127, 129, 155, 190, 196, 71, 76, 84, 93]),
  (45216, [59, 3, 25, 61, 126, 132, 187, 168, 171, 192, 194, 72, 85, 98]),
  (46296, [26, 59, 103, 143, 166, 187, 85, 98, 104]),
  (51480, [1, 26, 86, 107, 114, 116, 121, 84, 92, 93, 104, 108]),
  (48240, [1, 91, 99, 114, 121, 124, 71, 84, 92, 93, 104]),
  (50130, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 155, 159, 196, 71, 76, 84, 92, 93, 94]),
  (46530, [91, 2, 24, 64, 121, 124, 125, 127, 129, 144, 155, 196, 71, 76, 84, 93, 94]),
  (49050, [91, 2, 24, 69, 105, 112, 118, 129, 170, 175, 190, 196, 71, 76, 80, 84, 93]),
  (48492, [59, 3, 25, 117, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 77, 85, 98]),
  (44892, [59, 3, 25, 126, 132, 151, 187, 130, 168, 171, 176, 191, 197, 72, 77, 85, 98]),
  (45864, [26, 59, 143, 166, 172, 187, 85, 92, 98, 104]),
  (47880, [1, 26, 107, 143, 166, 172, 92, 98, 104, 108]),
  (45720, [1, 26, 107, 116, 122, 92, 93, 104, 108]),
  (47520, [1, 26, 107, 114, 116, 121, 92, 93, 104, 108]),
  (48240, [1, 91, 99, 114, 121, 124, 71, 84, 92, 93, 94]),
  (49680, [91, 2, 24, 78, 99, 114, 121, 124, 127, 129, 155, 196, 71, 76, 84, 92, 93, 94]),
  (46530, [91, 2, 24, 78, 121, 124, 125, 127, 129, 144, 155, 196, 71, 76, 84, 93, 94]),
  (42210, [91, 2, 24, 112, 118, 121, 127, 129, 155, 190, 196, 71, 76, 84, 93]),
  (44010, [91, 2, 24, 69, 112, 118, 129, 170, 175, 190, 196, 71, 76, 80, 84]),
  (49320, [91, 2, 24, 78, 99, 121, 124, 125, 127, 129, 155, 196, 71, 76, 84, 92, 93, 94]),
  (48600, [91, 2, 24, 69, 105, 112, 118, 129, 170, 190, 196, 71, 76, 80, 84, 93]),
  (45810, [59, 3, 25, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 85, 98]),
  (40392, [59, 3, 25, 126, 132, 187, 168, 171, 192, 194, 72, 77, 85, 98]),
  (43704, [26, 59, 143, 166, 187, 85, 92, 98, 104]),
  (42264, [26, 59, 143, 166, 172, 85, 92, 98, 104]),
  (47880, [1, 91, 86, 114, 116, 121, 84, 92, 93, 104, 108]),
  (46080, [91, 2, 24, 78, 121, 124, 125, 127, 129, 155, 196, 71, 76, 84, 93, 94]),
  (45000, [91, 2, 24, 105, 112, 118, 129, 170, 190, 196, 71, 76, 80, 84, 93]),
  (43560, [91, 2, 24, 69, 112, 118, 129, 170, 190, 196, 71, 76, 80, 84]),
  (47970, [59, 3, 25, 70, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 81, 85]),
  (48618, [59, 3, 25, 63, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 81, 85, 98])
]

private def profileTable_chunk_7 : List (Nat × List Nat) := [
  (41310, [59, 3, 25, 117, 126, 187, 171, 192, 194, 72, 77, 85, 98]),
  (37710, [59, 3, 25, 126, 187, 171, 192, 194, 72, 77, 85, 98]),
  (51192, [26, 59, 61, 103, 126, 132, 187, 72, 85, 98, 104]),
  (50688, [26, 59, 61, 103, 143, 166, 187, 72, 85, 98, 104]),
  (40104, [26, 59, 143, 166, 85, 92, 98, 104]),
  (48312, [26, 59, 107, 143, 166, 172, 85, 92, 98, 104, 108]),
  (49680, [1, 26, 107, 113, 143, 166, 172, 92, 93, 104, 108]),
  (43920, [1, 91, 114, 116, 121, 92, 93, 104, 108]),
  (50040, [1, 91, 86, 99, 114, 121, 71, 84, 92, 93, 104, 108]),
  (43200, [1, 91, 114, 121, 124, 71, 84, 93, 94]),
  (43200, [1, 91, 121, 124, 125, 71, 84, 93, 94]),
  (47430, [91, 2, 24, 64, 105, 124, 125, 129, 144, 196, 71, 76, 80, 84, 93, 94]),
  (46350, [91, 2, 24, 64, 105, 118, 129, 144, 196, 71, 76, 80, 84, 93, 94]),
  (39960, [91, 2, 24, 112, 118, 129, 170, 190, 196, 71, 76, 80, 84]),
  (45918, [59, 3, 25, 63, 117, 126, 187, 171, 192, 194, 72, 77, 81, 85, 98]),
  (46440, [26, 59, 107, 143, 166, 85, 92, 98, 104, 108]),
  (46080, [1, 91, 99, 114, 121, 71, 92, 93, 104, 108]),
  (50400, [1, 91, 86, 99, 114, 121, 71, 84, 92, 93, 94, 108]),
  (47430, [91, 2, 24, 78, 105, 124, 125, 129, 144, 196, 71, 76, 80, 84, 93, 94]),
  (41670, [91, 2, 24, 64, 118, 129, 144, 196, 71, 76, 80, 84, 94]),
  (47520, [59, 3, 25, 70, 117, 126, 151, 187, 130, 171, 191, 197, 72, 77, 81, 85]),
  (46980, [91, 2, 24, 78, 105, 124, 125, 129, 196, 71, 76, 80, 84, 93, 94]),
  (48618, [59, 3, 25, 70, 117, 126, 151, 187, 130, 171, 176, 191, 197, 72, 77, 81, 85, 98]),
  (44118, [59, 3, 25, 63, 126, 187, 171, 192, 194, 72, 77, 81, 85, 98]),
  (48024, [26, 59, 103, 126, 132, 187, 72, 77, 85, 98, 104]),
  (47952, [26, 59, 61, 143, 166, 187, 72, 85, 92, 98, 104]),
  (48312, [26, 59, 107, 143, 166, 172, 85, 92, 93, 104, 108]),
  (50112, [26, 59, 107, 113, 143, 166, 172, 85, 92, 93, 104, 108]),
  (40320, [1, 91, 116, 122, 92, 93, 104, 108]),
  (46080, [1, 91, 99, 114, 121, 71, 92, 93, 94, 108]),
  (43830, [91, 2, 24, 78, 124, 125, 129, 144, 196, 71, 76, 80, 84, 94]),
  (41670, [91, 2, 24, 78, 118, 129, 144, 196, 71, 76, 80, 84, 94])
]

private def profileTable_chunk_8 : List (Nat × List Nat) := [
  (48168, [59, 3, 25, 70, 117, 126, 151, 187, 130, 171, 191, 197, 72, 77, 81, 85, 98]),
  (45918, [59, 3, 25, 70, 117, 126, 187, 171, 192, 194, 72, 77, 81, 85, 98]),
  (46080, [26, 59, 103, 126, 187, 72, 77, 85, 98, 104]),
  (46152, [26, 59, 61, 143, 166, 72, 85, 92, 98, 104]),
  (46368, [26, 59, 107, 143, 166, 85, 92, 93, 104, 108]),
  (45720, [1, 91, 86, 114, 121, 71, 84, 93, 94, 108]),
  (45360, [1, 91, 105, 124, 125, 71, 80, 84, 93, 94]),
  (43380, [91, 2, 24, 78, 124, 125, 129, 196, 71, 76, 80, 84, 94]),
  (48168, [26, 59, 107, 113, 143, 166, 85, 92, 93, 104, 108]),
  (44640, [1, 91, 99, 122, 71, 92, 93, 104, 108]),
  (41220, [91, 2, 24, 78, 118, 129, 196, 71, 76, 80, 84, 94]),
  (42210, [59, 3, 25, 65, 187, 194, 38, 72, 77, 81, 85, 101]),
  (42210, [59, 3, 25, 73, 187, 194, 38, 72, 77, 81, 85, 101]),
  (49518, [59, 3, 11, 25, 70, 117, 126, 187, 171, 192, 194, 72, 77, 81, 85, 98]),
  (48816, [26, 59, 63, 103, 126, 72, 77, 81, 85, 98, 104]),
  (48672, [26, 59, 45, 103, 126, 29, 72, 77, 85, 98, 104]),
  (38016, [26, 59, 126, 16, 29, 72, 85, 98, 104]),
  (40080, [26, 59, 166, 16, 29, 72, 85, 98, 104]),
  (48528, [26, 59, 5, 61, 143, 16, 72, 85, 92, 98, 104]),
  (50616, [26, 59, 61, 107, 143, 166, 72, 85, 92, 98, 104, 108]),
  (49968, [27, 59, 53, 107, 113, 143, 85, 92, 93, 104, 108]),
  (45720, [27, 59, 96, 143, 20, 66, 92, 93, 104, 108]),
  (45720, [27, 59, 99, 143, 20, 66, 92, 93, 104, 108]),
  (45720, [4, 91, 99, 122, 20, 66, 92, 93, 104, 108]),
  (45720, [4, 91, 99, 122, 20, 71, 92, 93, 104, 108]),
  (40320, [1, 91, 114, 121, 71, 93, 94, 108]),
  (49320, [1, 91, 86, 105, 114, 71, 80, 84, 93, 94, 108]),
  (48960, [1, 91, 86, 105, 125, 71, 80, 84, 93, 94, 108]),
  (40320, [1, 91, 124, 125, 71, 80, 84, 94]),
  (41220, [91, 2, 24, 64, 118, 129, 196, 71, 76, 80, 84, 94]),
  (43110, [91, 2, 24, 64, 118, 129, 144, 196, 37, 71, 76, 80, 84, 94]),
  (42210, [91, 2, 24, 64, 118, 193, 37, 71, 76, 80, 84, 94])
]

private def profileTable_chunk_9 : List (Nat × List Nat) := [
  (42210, [91, 2, 24, 64, 118, 193, 37, 71, 76, 80, 84, 100]),
  (48168, [27, 59, 53, 107, 143, 85, 92, 93, 104, 108]),
  (47160, [4, 91, 99, 114, 121, 20, 71, 92, 93, 104, 108]),
  (42660, [91, 2, 24, 64, 118, 129, 196, 37, 71, 76, 80, 84, 94]),
  (49608, [26, 59, 63, 103, 126, 29, 72, 77, 81, 85, 98, 104]),
  (52992, [26, 59, 5, 107, 143, 16, 72, 85, 92, 98, 104, 108]),
  (47520, [4, 91, 99, 114, 121, 20, 71, 92, 93, 94, 108]),
  (42660, [91, 2, 24, 78, 118, 129, 196, 37, 71, 76, 80, 84, 94]),
  (37800, [27, 59, 143, 20, 92, 93, 104, 108]),
  (45000, [27, 59, 96, 143, 20, 92, 93, 104, 108]),
  (46800, [4, 91, 99, 122, 20, 71, 92, 93, 97, 104, 108]),
  (46800, [4, 91, 99, 121, 20, 71, 92, 93, 97, 104, 108]),
  (49680, [4, 91, 67, 99, 121, 20, 71, 92, 93, 97, 104, 108]),
  (46080, [26, 59, 63, 126, 16, 29, 72, 81, 85, 98, 104]),
  (46440, [26, 59, 107, 166, 16, 29, 72, 85, 98, 104, 108]),
  (49920, [4, 91, 67, 99, 121, 20, 71, 92, 93, 94, 97, 108]),
  (44280, [1, 91, 105, 114, 71, 80, 93, 94, 108]),
  (44280, [1, 91, 86, 125, 71, 80, 84, 94, 108]),
  (42210, [91, 2, 24, 78, 118, 193, 37, 71, 76, 80, 84, 94]),
  (45000, [27, 59, 99, 143, 20, 92, 93, 104, 108]),
  (46800, [4, 91, 99, 122, 20, 66, 92, 93, 97, 104, 108]),
  (47280, [4, 91, 99, 121, 20, 71, 92, 93, 94, 97, 108]),
  (50454, [59, 3, 11, 25, 70, 117, 126, 187, 171, 192, 194, 29, 72, 77, 81, 85, 98]),
  (53208, [26, 59, 11, 103, 126, 29, 72, 77, 81, 85, 98, 104]),
  (52992, [27, 59, 5, 107, 143, 16, 72, 85, 92, 98, 104, 108]),
  (53280, [27, 59, 5, 107, 143, 16, 72, 85, 92, 93, 104, 108]),
  (52776, [27, 59, 5, 107, 143, 16, 85, 92, 93, 104, 108]),
  (47160, [4, 91, 99, 122, 20, 66, 92, 93, 94, 97, 108]),
  (47640, [4, 91, 99, 121, 20, 66, 92, 93, 94, 97, 108]),
  (42120, [4, 91, 114, 121, 20, 71, 93, 94, 108]),
  (41400, [1, 91, 124, 125, 37, 71, 80, 84, 94]),
  (39240, [1, 91, 118, 37, 71, 80, 84, 94])
]

private def profileTable_chunk_10 : List (Nat × List Nat) := [
  (42210, [91, 2, 24, 78, 118, 193, 37, 71, 76, 80, 84, 100]),
  (48690, [59, 3, 25, 45, 73, 194, 29, 38, 72, 77, 81, 85]),
  (49680, [26, 59, 11, 63, 126, 16, 29, 72, 81, 85, 98, 104]),
  (48240, [27, 59, 53, 107, 16, 29, 72, 85, 98, 104, 108]),
  (46080, [27, 59, 5, 143, 16, 20, 92, 93, 104, 108]),
  (46080, [4, 91, 105, 114, 20, 71, 80, 93, 94, 108]),
  (45360, [1, 91, 86, 125, 37, 71, 80, 84, 94, 108]),
  (53280, [27, 59, 5, 96, 143, 16, 20, 92, 93, 104, 108]),
  (48690, [59, 3, 25, 45, 65, 194, 29, 38, 72, 77, 81, 85]),
  (53280, [27, 59, 5, 99, 143, 16, 20, 92, 93, 104, 108]),
  (52416, [26, 59, 45, 73, 103, 29, 38, 72, 77, 81, 85, 104]),
  (49680, [26, 59, 11, 70, 126, 16, 29, 72, 81, 85, 98, 104]),
  (48560, [27, 59, 53, 107, 16, 29, 72, 85, 93, 104, 108]),
  (50040, [27, 59, 5, 61, 143, 16, 20, 72, 92, 93, 104, 108]),
  (44760, [4, 91, 67, 121, 20, 71, 93, 94, 97, 108]),
  (46080, [27, 59, 99, 143, 20, 92, 93, 97, 104, 108]),
  (46080, [4, 91, 99, 122, 20, 92, 93, 97, 104, 108]),
  (53640, [27, 59, 5, 96, 143, 16, 20, 72, 92, 93, 104, 108]),
  (46440, [4, 91, 99, 122, 20, 92, 93, 94, 97, 108]),
  (41640, [4, 91, 121, 20, 71, 93, 94, 97, 108]),
  (54360, [27, 59, 5, 99, 143, 16, 20, 92, 93, 97, 104, 108]),
  (48690, [59, 3, 25, 45, 79, 194, 29, 38, 72, 77, 81, 85]),
  (52416, [26, 59, 45, 65, 103, 29, 38, 72, 77, 81, 85, 104]),
  (45968, [26, 59, 73, 16, 29, 38, 72, 81, 85, 101, 104]),
  (45248, [26, 59, 73, 16, 29, 38, 72, 81, 85, 104]),
  (38048, [26, 59, 16, 29, 38, 72, 81, 85, 104]),
  (49680, [27, 59, 11, 53, 126, 16, 29, 72, 81, 85, 98, 104]),
  (53904, [27, 59, 11, 107, 126, 16, 29, 72, 81, 85, 98, 104, 108]),
  (52704, [27, 59, 11, 107, 16, 29, 72, 81, 85, 98, 104, 108]),
  (51840, [27, 59, 11, 107, 16, 29, 72, 85, 98, 104, 108]),
  (38624, [27, 59, 16, 20, 29, 72, 93, 104, 108]),
  (53640, [27, 59, 5, 99, 143, 16, 20, 72, 92, 93, 104, 108])
]

private def profileTable_chunk_11 : List (Nat × List Nat) := [
  (55080, [27, 59, 5, 99, 143, 16, 20, 92, 93, 94, 97, 108]),
  (55080, [4, 91, 5, 99, 122, 16, 20, 92, 93, 94, 97, 108]),
  (41640, [4, 91, 121, 20, 66, 93, 94, 97, 108]),
  (48720, [4, 91, 67, 105, 20, 71, 80, 93, 94, 97, 108]),
  (46800, [4, 91, 105, 114, 20, 37, 71, 80, 93, 94, 108]),
  (40680, [4, 91, 114, 20, 37, 71, 80, 94, 108]),
  (40920, [4, 91, 125, 20, 37, 71, 80, 94, 108]),
  (46560, [4, 91, 86, 125, 20, 37, 71, 80, 84, 94, 108]),
  (48000, [1, 91, 86, 109, 37, 71, 80, 84, 88, 94, 108]),
  (44160, [1, 91, 86, 37, 71, 80, 84, 88, 94, 102]),
  (43200, [1, 91, 74, 37, 71, 80, 84, 94, 102]),
  (39240, [1, 91, 118, 37, 71, 80, 84, 100]),
  (48690, [91, 2, 24, 44, 78, 193, 28, 37, 71, 76, 80, 84]),
  (45824, [27, 59, 96, 16, 20, 29, 72, 93, 104, 108]),
  (45600, [4, 91, 105, 20, 71, 80, 93, 94, 97, 108]),
  (54240, [4, 91, 5, 99, 16, 20, 92, 93, 94, 97, 108]),
  (45968, [26, 59, 65, 16, 29, 38, 72, 81, 85, 101, 104]),
  (45824, [27, 59, 99, 16, 20, 29, 72, 93, 104, 108]),
  (45600, [4, 91, 105, 20, 66, 80, 93, 94, 97, 108]),
  (43200, [1, 91, 74, 37, 71, 80, 84, 100, 102]),
  (45248, [26, 59, 65, 16, 29, 38, 72, 81, 85, 104]),
  (52160, [27, 59, 11, 107, 16, 29, 72, 85, 93, 104, 108]),
  (48720, [4, 91, 5, 121, 16, 20, 66, 93, 94, 97, 108]),
  (44160, [1, 91, 86, 37, 71, 80, 84, 88, 100, 102]),
  (46200, [1, 91, 44, 118, 28, 37, 71, 80, 84, 100]),
  (45248, [27, 59, 53, 16, 29, 38, 72, 81, 85, 104]),
  (45824, [27, 59, 11, 16, 20, 29, 72, 93, 104, 108]),
  (53760, [4, 91, 5, 105, 16, 20, 93, 94, 97, 108]),
  (49440, [4, 91, 67, 105, 20, 37, 71, 80, 93, 94, 97, 108]),
  (49200, [4, 91, 86, 109, 20, 37, 71, 80, 84, 88, 94, 108]),
  (50880, [1, 91, 44, 74, 28, 37, 71, 80, 84]),
  (52448, [27, 59, 53, 73, 16, 29, 38, 72, 81, 85, 104])
]

private def profileTable_chunk_12 : List (Nat × List Nat) := [
  (45360, [4, 91, 86, 20, 37, 71, 80, 84, 88, 94, 102]),
  (51840, [1, 91, 44, 86, 28, 37, 71, 80, 84, 88]),
  (54648, [27, 59, 5, 99, 143, 16, 20, 72, 92, 93, 97, 104, 108]),
  (48360, [4, 91, 5, 121, 16, 20, 93, 94, 97, 108]),
  (53024, [27, 59, 11, 96, 16, 20, 29, 72, 93, 104, 108]),
  (46320, [4, 91, 105, 20, 37, 71, 80, 93, 94, 97, 108]),
  (52416, [26, 59, 45, 79, 103, 29, 38, 72, 77, 81, 85, 104]),
  (52448, [27, 59, 53, 65, 16, 29, 38, 72, 81, 85, 104]),
  (52976, [27, 59, 11, 107, 16, 29, 72, 81, 85, 93, 104, 108]),
  (53024, [27, 59, 11, 99, 16, 20, 29, 72, 93, 104, 108]),
  (55344, [27, 59, 5, 99, 143, 16, 20, 72, 92, 93, 94, 97, 108]),
  (47520, [4, 91, 5, 122, 16, 20, 93, 94, 97, 108]),
  (51840, [4, 91, 44, 86, 28, 37, 71, 80, 84, 88]),
  (46880, [27, 59, 99, 16, 20, 29, 72, 93, 97, 104, 108]),
  (55680, [4, 91, 5, 67, 105, 16, 20, 93, 94, 97, 108]),
  (45968, [26, 59, 79, 16, 29, 38, 72, 81, 85, 101, 104]),
  (49520, [27, 59, 53, 107, 16, 29, 38, 72, 81, 85, 104, 108]),
  (50048, [27, 59, 11, 63, 16, 20, 29, 72, 81, 93, 104, 108]),
  (47584, [27, 59, 99, 16, 20, 29, 72, 93, 94, 97, 108]),
  (43680, [4, 91, 67, 20, 37, 71, 80, 94, 97, 108]),
  (43920, [4, 91, 109, 20, 37, 71, 80, 88, 94, 108]),
  (56160, [27, 59, 5, 99, 143, 16, 20, 92, 93, 94, 97, 106, 108]),
  (55680, [4, 91, 5, 99, 16, 20, 92, 93, 94, 97, 106, 108]),
  (56640, [4, 91, 5, 82, 99, 16, 20, 92, 93, 94, 97, 106, 108]),
  (54720, [4, 91, 5, 105, 122, 16, 20, 93, 94, 97, 108]),
  (54080, [27, 59, 11, 99, 16, 20, 29, 72, 93, 97, 104, 108]),
  (52448, [27, 59, 53, 79, 16, 29, 38, 72, 81, 85, 104]),
  (53120, [27, 59, 53, 73, 16, 29, 38, 72, 81, 85, 104, 108]),
  (54784, [27, 59, 11, 99, 16, 20, 29, 72, 93, 94, 97, 108]),
  (49920, [4, 91, 5, 67, 16, 20, 37, 71, 80, 94, 97, 108]),
  (49680, [4, 91, 44, 109, 20, 28, 37, 71, 80, 88, 94, 108]),
  (46320, [4, 91, 44, 20, 28, 37, 71, 80, 88, 94, 102])
]

private def profileTable_chunk_13 : List (Nat × List Nat) := [
  (50880, [4, 91, 44, 74, 28, 37, 71, 80, 84]),
  (49200, [4, 91, 5, 82, 16, 20, 93, 94, 97, 106, 108]),
  (56352, [27, 59, 5, 99, 143, 16, 20, 72, 92, 93, 94, 97, 106, 108]),
  (48000, [4, 91, 5, 16, 20, 93, 94, 97, 106, 108]),
  (48640, [27, 59, 99, 16, 20, 29, 72, 93, 94, 97, 106, 108]),
  (56400, [4, 91, 5, 82, 105, 16, 20, 93, 94, 97, 106, 108]),
  (53648, [27, 59, 11, 96, 16, 20, 29, 72, 81, 93, 104, 108]),
  (55840, [27, 59, 11, 99, 16, 20, 29, 72, 93, 94, 97, 106, 108]),
  (49200, [4, 91, 5, 16, 20, 37, 93, 94, 97, 106, 108]),
  (55200, [4, 91, 5, 105, 16, 20, 93, 94, 97, 106, 108]),
  (47280, [4, 91, 5, 16, 20, 37, 71, 80, 94, 97, 108]),
  (38400, [27, 53, 75, 29, 38, 47, 72, 81, 85]),
  (46320, [27, 59, 53, 29, 38, 47, 72, 81, 85, 101]),
  (51552, [27, 59, 17, 53, 79, 29, 38, 72, 81, 85, 104]),
  (53120, [27, 59, 53, 65, 16, 29, 38, 72, 81, 85, 104, 108]),
  (49520, [27, 59, 53, 107, 16, 29, 31, 72, 81, 85, 104, 108]),
  (39104, [27, 59, 16, 20, 29, 31, 72, 81, 104, 108]),
  (50048, [27, 59, 6, 63, 16, 20, 29, 72, 81, 93, 104, 108]),
  (53648, [27, 59, 11, 99, 16, 20, 29, 72, 81, 93, 104, 108]),
  (55440, [27, 59, 11, 99, 16, 20, 72, 93, 94, 97, 106, 108]),
  (50400, [27, 59, 11, 12, 16, 20, 93, 94, 97, 106, 108]),
  (50400, [4, 91, 11, 12, 16, 20, 93, 94, 97, 106, 108]),
  (45600, [4, 91, 12, 16, 20, 37, 93, 94, 97, 106, 108]),
  (55680, [4, 91, 5, 82, 105, 16, 20, 93, 94, 97, 108]),
  (47520, [4, 91, 5, 16, 20, 37, 66, 80, 94, 97, 108]),
  (48720, [4, 91, 5, 44, 20, 37, 71, 80, 94, 97, 108]),
  (48000, [4, 91, 44, 109, 20, 37, 71, 80, 94, 108]),
  (48480, [4, 91, 44, 109, 20, 37, 71, 80, 88, 94, 108]),
  (46320, [4, 91, 44, 20, 28, 37, 71, 80, 88, 100, 102]),
  (48240, [4, 91, 74, 20, 28, 37, 46, 71, 80, 84, 100, 102]),
  (52800, [4, 91, 52, 74, 28, 37, 46, 71, 80, 84]),
  (38400, [4, 52, 74, 28, 37, 46, 71, 80, 84])
]

private def profileTable_chunk_14 : List (Nat × List Nat) := [
  (51600, [4, 91, 105, 12, 16, 20, 37, 93, 94, 97, 106, 108]),
  (57600, [4, 91, 11, 105, 12, 16, 20, 93, 94, 97, 106, 108]),
  (53120, [27, 59, 53, 73, 16, 29, 31, 72, 81, 85, 104, 108]),
  (50160, [4, 91, 105, 12, 16, 20, 37, 93, 94, 97, 108]),
  (49200, [4, 91, 86, 20, 28, 37, 46, 71, 80, 84, 88, 100, 102]),
  (54144, [27, 59, 11, 99, 16, 20, 72, 93, 94, 97, 108]),
  (57600, [27, 59, 11, 105, 12, 16, 20, 93, 94, 97, 106, 108]),
  (50880, [4, 91, 82, 105, 12, 16, 20, 37, 93, 94, 97, 108]),
  (45600, [27, 59, 53, 29, 38, 47, 72, 81, 85]),
  (46304, [27, 59, 73, 16, 20, 29, 31, 72, 81, 104, 108]),
  (56160, [4, 91, 11, 105, 12, 16, 20, 93, 94, 97, 108]),
  (48480, [4, 91, 5, 44, 20, 37, 71, 80, 88, 94, 102]),
  (53760, [4, 91, 52, 86, 28, 37, 46, 71, 80, 84, 88]),
  (53120, [27, 59, 53, 65, 16, 29, 31, 72, 81, 85, 104, 108]),
  (48000, [4, 91, 5, 44, 20, 37, 71, 80, 94, 102]),
  (39360, [4, 52, 86, 28, 37, 46, 71, 80, 84, 88]),
  (46304, [27, 59, 96, 16, 20, 29, 31, 72, 81, 104, 108]),
  (46304, [27, 59, 65, 16, 20, 29, 31, 72, 81, 104, 108]),
  (46304, [27, 59, 99, 16, 20, 29, 31, 72, 81, 104, 108]),
  (48960, [4, 91, 5, 44, 20, 37, 66, 80, 94, 97, 108]),
  (48480, [4, 91, 5, 44, 20, 37, 71, 80, 88, 100, 102]),
  (54560, [27, 59, 11, 99, 16, 20, 29, 72, 81, 93, 97, 104, 108]),
  (50640, [4, 91, 105, 12, 16, 20, 37, 80, 93, 94, 97, 108]),
  (46800, [4, 91, 5, 16, 20, 37, 80, 94, 97, 108]),
  (50048, [27, 59, 63, 99, 16, 20, 29, 72, 81, 93, 104, 108]),
  (50960, [27, 59, 63, 99, 16, 20, 29, 72, 81, 93, 97, 104, 108]),
  (39360, [27, 53, 87, 29, 38, 47, 72, 81, 85, 89]),
  (51552, [27, 59, 17, 53, 79, 29, 31, 72, 81, 85, 104]),
  (52224, [27, 59, 17, 107, 29, 31, 72, 81, 85, 104, 108]),
  (53760, [27, 59, 40, 63, 99, 16, 20, 72, 81, 93, 97, 104, 108]),
  (54528, [27, 59, 40, 63, 99, 16, 20, 72, 81, 93, 94, 97, 108]),
  (50544, [27, 59, 40, 99, 16, 20, 72, 93, 94, 97, 108])
]

private def profileTable_chunk_15 : List (Nat × List Nat) := [
  (56160, [27, 59, 11, 105, 12, 16, 20, 93, 94, 97, 108]),
  (43680, [4, 91, 12, 16, 20, 37, 80, 94, 97, 108]),
  (48240, [4, 91, 44, 109, 20, 37, 66, 80, 94, 108]),
  (48000, [4, 91, 5, 44, 20, 37, 71, 80, 100, 102]),
  (44160, [4, 91, 20, 28, 37, 46, 71, 80, 88, 100, 102]),
  (52608, [27, 59, 40, 63, 99, 16, 20, 72, 81, 93, 104, 108]),
  (42720, [4, 91, 12, 16, 20, 37, 94, 97, 108]),
  (45120, [4, 91, 12, 16, 20, 37, 66, 80, 94, 97, 108]),
  (45600, [27, 59, 53, 29, 31, 47, 72, 81, 85]),
  (48880, [27, 59, 17, 65, 20, 29, 31, 72, 81, 104, 108]),
  (49904, [27, 59, 73, 96, 16, 20, 29, 31, 72, 81, 104, 108]),
  (48624, [27, 59, 40, 99, 16, 20, 31, 72, 81, 104, 108]),
  (48960, [27, 59, 6, 12, 16, 20, 93, 94, 97, 108]),
  (50400, [27, 59, 6, 12, 16, 20, 93, 94, 97, 106, 108]),
  (56880, [4, 91, 11, 82, 105, 12, 16, 20, 93, 94, 97, 108]),
  (45360, [4, 91, 44, 12, 20, 37, 66, 80, 94, 97, 108]),
  (45120, [4, 91, 5, 20, 37, 46, 71, 80, 88, 100, 102]),
  (49632, [27, 59, 40, 99, 16, 20, 31, 72, 81, 97, 104, 108]),
  (43920, [4, 91, 44, 12, 20, 37, 80, 94, 97, 108]),
  (38400, [27, 53, 75, 29, 31, 47, 72, 81, 85]),
  (49904, [27, 59, 73, 99, 16, 20, 29, 31, 72, 81, 104, 108]),
  (44160, [4, 91, 82, 12, 16, 20, 37, 94, 97, 108]),
  (49440, [4, 91, 44, 109, 12, 20, 37, 66, 80, 94, 108]),
  (48240, [4, 91, 5, 44, 20, 37, 66, 80, 94, 102]),
  (49200, [4, 91, 5, 67, 20, 37, 46, 71, 80, 100, 102]),
  (49680, [27, 59, 53, 107, 29, 31, 47, 72, 81, 85, 108]),
  (48880, [27, 59, 17, 79, 20, 29, 31, 72, 81, 104, 108]),
  (50304, [27, 59, 40, 99, 16, 20, 31, 72, 81, 94, 97, 108]),
  (52704, [27, 59, 6, 63, 12, 16, 20, 81, 93, 94, 97, 108]),
  (48960, [4, 91, 11, 82, 12, 16, 20, 94, 97, 108]),
  (47520, [4, 91, 52, 28, 37, 46, 71, 80, 88, 100, 102]),
  (54000, [27, 59, 6, 63, 12, 16, 20, 93, 94, 97, 106, 108])
]

private def profileTable_chunk_16 : List (Nat × List Nat) := [
  (47520, [4, 91, 11, 12, 16, 20, 94, 97, 108]),
  (42960, [4, 91, 44, 12, 20, 37, 94, 97, 108]),
  (39360, [27, 53, 87, 29, 31, 47, 72, 81, 85, 89]),
  (44640, [4, 91, 44, 12, 20, 37, 66, 80, 94, 102]),
  (49904, [27, 59, 65, 96, 16, 20, 29, 31, 72, 81, 104, 108]),
  (48720, [4, 91, 44, 109, 12, 20, 37, 80, 94, 108]),
  (52480, [27, 59, 17, 96, 20, 29, 31, 72, 81, 104, 108]),
  (44640, [4, 91, 5, 20, 37, 46, 71, 80, 100, 102]),
  (38880, [27, 53, 75, 29, 31, 47, 72, 81, 85, 108]),
  (39328, [27, 59, 20, 29, 31, 47, 72, 81, 108]),
  (50880, [27, 59, 17, 96, 20, 31, 72, 81, 104, 108]),
  (50880, [27, 59, 17, 99, 20, 31, 72, 81, 104, 108]),
  (40992, [27, 59, 12, 16, 20, 31, 81, 94, 97, 108]),
  (48960, [4, 91, 6, 12, 16, 20, 93, 94, 97, 108]),
  (47760, [4, 91, 11, 44, 12, 20, 94, 97, 108]),
  (43200, [4, 91, 12, 20, 37, 46, 66, 80, 94, 102]),
  (43200, [4, 91, 12, 20, 37, 46, 66, 80, 100, 102]),
  (43200, [4, 91, 12, 20, 37, 46, 71, 80, 100, 102]),
  (48480, [4, 91, 5, 52, 37, 46, 71, 80, 88, 100, 102]),
  (32400, [4, 52, 28, 37, 46, 71, 80, 88, 100]),
  (39360, [4, 52, 86, 28, 30, 46, 71, 80, 84, 88]),
  (42096, [27, 59, 12, 16, 20, 31, 81, 94, 97, 106, 108]),
  (47280, [27, 59, 17, 40, 20, 31, 72, 81, 104, 108]),
  (48240, [4, 91, 44, 109, 12, 20, 37, 94, 108]),
  (46560, [4, 91, 67, 12, 20, 37, 46, 71, 80, 100, 102]),
  (43200, [4, 91, 44, 12, 20, 37, 80, 94, 102]),
  (32128, [27, 75, 20, 29, 31, 47, 72, 81, 108]),
  (47040, [4, 91, 11, 44, 12, 20, 94, 108]),
  (48000, [4, 91, 5, 67, 37, 46, 71, 80, 100, 102]),
  (33360, [4, 5, 52, 37, 46, 71, 80, 88, 100]),
  (51888, [27, 59, 17, 99, 20, 31, 72, 81, 97, 104, 108]),
  (42240, [4, 91, 12, 20, 37, 46, 80, 94, 102])
]

private def profileTable_chunk_17 : List (Nat × List Nat) := [
  (39744, [27, 53, 87, 29, 31, 47, 72, 81, 85, 89, 108]),
  (52224, [27, 59, 17, 99, 20, 31, 72, 81, 94, 97, 108]),
  (47520, [4, 91, 6, 12, 16, 20, 94, 97, 108]),
  (46560, [4, 91, 109, 12, 20, 37, 46, 80, 94, 108]),
  (32400, [4, 52, 28, 30, 46, 71, 80, 88, 100]),
  (31680, [4, 52, 28, 30, 46, 71, 80, 88]),
  (49296, [27, 59, 105, 12, 16, 20, 31, 81, 94, 97, 106, 108]),
  (46080, [4, 91, 109, 12, 20, 37, 46, 94, 108]),
  (44768, [27, 59, 40, 20, 31, 47, 72, 81, 108]),
  (46352, [27, 59, 17, 12, 20, 31, 81, 94, 97, 108]),
  (47760, [4, 91, 6, 44, 12, 20, 94, 97, 108]),
  (44880, [4, 91, 11, 12, 20, 46, 94, 108]),
  (41280, [4, 91, 12, 20, 37, 46, 94, 102]),
  (45360, [4, 91, 67, 12, 37, 46, 71, 80, 100, 102]),
  (33360, [4, 5, 52, 30, 46, 71, 80, 88, 100]),
  (48240, [4, 91, 11, 82, 12, 20, 46, 94, 108]),
  (32832, [27, 87, 20, 29, 31, 47, 72, 81, 89, 108]),
  (49952, [27, 59, 17, 73, 12, 20, 31, 81, 94, 97, 108]),
  (48192, [27, 59, 105, 12, 16, 20, 31, 81, 94, 97, 108]),
  (44880, [4, 91, 11, 12, 20, 46, 94, 102]),
  (32640, [4, 5, 52, 30, 46, 71, 80, 88]),
  (47456, [27, 59, 17, 12, 20, 31, 81, 94, 97, 106, 108]),
  (42240, [4, 91, 12, 20, 37, 46, 80, 100, 102]),
  (30368, [27, 75, 20, 31, 47, 72, 81, 108]),
  (46320, [4, 91, 6, 12, 20, 46, 94, 97, 108]),
  (50880, [4, 91, 6, 109, 12, 20, 94, 108]),
  (48240, [4, 91, 11, 82, 12, 20, 46, 94, 102]),
  (45360, [4, 91, 52, 12, 37, 46, 71, 80, 100, 102]),
  (45360, [4, 91, 52, 12, 30, 46, 71, 80, 100, 102]),
  (30240, [4, 67, 12, 30, 46, 71, 80, 100]),
  (31200, [4, 52, 12, 30, 46, 71, 80, 88, 100]),
  (48368, [27, 59, 40, 96, 20, 31, 47, 72, 81, 108])
]

private def profileTable_chunk_18 : List (Nat × List Nat) := [
  (54656, [27, 59, 17, 105, 12, 20, 31, 81, 94, 97, 106, 108]),
  (51056, [27, 59, 17, 73, 12, 20, 31, 81, 94, 97, 106, 108]),
  (41280, [4, 91, 12, 20, 37, 46, 100, 102]),
  (48368, [27, 59, 40, 99, 20, 31, 47, 72, 81, 108]),
  (49952, [27, 59, 17, 65, 12, 20, 31, 81, 94, 97, 108]),
  (44880, [4, 91, 11, 12, 20, 46, 100, 102]),
  (45360, [4, 91, 52, 12, 37, 46, 66, 80, 100, 102]),
  (31072, [27, 87, 20, 31, 47, 72, 81, 89, 108]),
  (53552, [27, 59, 17, 105, 12, 20, 31, 81, 94, 97, 108]),
  (44880, [4, 91, 6, 12, 20, 46, 94, 102]),
  (30480, [4, 52, 12, 30, 46, 71, 80, 88]),
  (48240, [4, 91, 6, 82, 12, 20, 46, 94, 102]),
  (45600, [4, 91, 11, 12, 20, 46, 80, 100, 102]),
  (48240, [4, 91, 6, 82, 12, 20, 46, 100, 102]),
  (44880, [4, 91, 6, 12, 20, 46, 100, 102]),
  (45360, [4, 91, 52, 12, 30, 46, 66, 80, 100, 102]),
  (30240, [4, 52, 12, 30, 46, 71, 80, 100]),
  (29520, [4, 52, 12, 30, 46, 71, 80]),
  (51056, [27, 59, 17, 65, 12, 20, 31, 81, 94, 97, 106, 108]),
  (33968, [27, 75, 96, 20, 31, 47, 72, 81, 108]),
  (45600, [4, 91, 6, 12, 20, 46, 80, 100, 102]),
  (49136, [27, 59, 40, 99, 20, 31, 47, 72, 81, 97, 108]),
  (44400, [4, 91, 52, 12, 37, 46, 80, 100, 102]),
  (44400, [4, 91, 52, 12, 30, 46, 80, 100, 102]),
  (31680, [27, 40, 31, 47, 55, 72, 81, 89]),
  (33552, [27, 21, 87, 31, 47, 72, 81, 89, 108]),
  (33968, [27, 75, 99, 20, 31, 47, 72, 81, 108]),
  (49136, [27, 59, 40, 99, 20, 31, 33, 72, 81, 97, 108]),
  (39168, [27, 59, 12, 20, 31, 33, 81, 97, 108]),
  (49952, [27, 59, 7, 65, 12, 20, 31, 81, 94, 97, 108]),
  (52848, [27, 59, 17, 49, 105, 12, 20, 81, 94, 97, 108]),
  (47520, [27, 59, 17, 12, 18, 20, 94, 97, 108])
]

private def profileTable_chunk_19 : List (Nat × List Nat) := [
  (47520, [4, 91, 17, 12, 18, 20, 94, 97, 108]),
  (42720, [4, 91, 12, 18, 20, 46, 94, 97, 108]),
  (47760, [4, 91, 6, 52, 12, 46, 80, 100, 102]),
  (30240, [4, 52, 12, 30, 46, 66, 80, 100]),
  (26880, [4, 12, 30, 46, 54, 71, 80, 88]),
  (31680, [4, 39, 30, 46, 54, 71, 80, 88]),
  (47040, [4, 91, 6, 52, 12, 46, 100, 102]),
  (48368, [27, 59, 40, 99, 20, 31, 33, 72, 81, 108]),
  (34672, [27, 87, 96, 20, 31, 47, 72, 81, 89, 108]),
  (51056, [27, 59, 7, 65, 12, 20, 31, 81, 94, 97, 106, 108]),
  (34672, [27, 87, 99, 20, 31, 47, 72, 81, 89, 108]),
  (33968, [27, 75, 99, 20, 31, 33, 72, 81, 108]),
  (47280, [4, 91, 109, 12, 18, 20, 46, 94, 108]),
  (29520, [4, 52, 12, 30, 46, 66, 80]),
  (31920, [4, 67, 12, 30, 46, 54, 71, 80]),
  (40032, [27, 59, 12, 20, 31, 33, 81, 97, 106, 108]),
  (38304, [27, 59, 12, 20, 31, 33, 81, 108]),
  (48240, [4, 91, 6, 52, 12, 46, 66, 80, 100, 102]),
  (34672, [27, 87, 99, 20, 31, 33, 72, 81, 89, 108]),
  (41280, [4, 91, 12, 18, 20, 46, 94, 102]),
  (31104, [27, 75, 12, 20, 31, 33, 81, 108]),
  (46080, [4, 91, 109, 12, 18, 20, 94, 108]),
  (33120, [4, 6, 52, 12, 46, 66, 80, 100]),
  (37920, [4, 39, 67, 30, 46, 54, 71, 80]),
  (31968, [27, 75, 12, 20, 31, 33, 81, 97, 108]),
  (32640, [4, 6, 52, 12, 46, 80, 100]),
  (25920, [4, 12, 30, 46, 54, 71, 80]),
  (47232, [27, 59, 105, 12, 20, 31, 33, 81, 97, 106, 108]),
  (33552, [27, 21, 87, 31, 33, 72, 81, 89, 108]),
  (49248, [27, 59, 7, 49, 12, 20, 81, 94, 97, 108]),
  (41280, [4, 91, 12, 18, 20, 46, 100, 102]),
  (25440, [4, 12, 30, 46, 54, 66, 80])
]

private def profileTable_chunk_20 : List (Nat × List Nat) := [
  (31920, [4, 6, 52, 12, 46, 100]),
  (31648, [27, 87, 12, 20, 31, 33, 81, 89, 108]),
  (46368, [27, 59, 105, 12, 20, 31, 33, 81, 97, 108]),
  (51120, [27, 59, 17, 73, 12, 18, 20, 94, 97, 108]),
  (46080, [4, 91, 17, 12, 18, 20, 94, 102]),
  (32400, [4, 6, 52, 12, 46, 66, 80]),
  (31680, [27, 40, 31, 33, 55, 72, 81, 89]),
  (33968, [27, 21, 87, 12, 31, 33, 81, 89, 108]),
  (32416, [27, 87, 12, 20, 31, 33, 81, 89, 97, 108]),
  (49072, [27, 59, 49, 105, 12, 20, 33, 81, 97, 108]),
  (51120, [27, 59, 7, 73, 12, 18, 20, 94, 97, 108]),
  (42240, [4, 91, 52, 12, 18, 46, 100, 102]),
  (31920, [4, 6, 52, 12, 46, 80]),
  (27360, [4, 6, 12, 46, 54, 66, 80]),
  (34736, [27, 21, 87, 12, 31, 33, 81, 89, 97, 108]),
  (27120, [4, 6, 12, 46, 54, 80]),
  (35280, [27, 40, 96, 31, 33, 55, 72, 81, 89]),
  (30720, [4, 39, 30, 46, 54, 71, 80]),
  (34128, [27, 21, 75, 12, 31, 33, 81, 97, 108]),
  (50128, [27, 59, 49, 105, 12, 20, 33, 81, 97, 106, 108]),
  (47520, [27, 59, 7, 12, 18, 20, 94, 97, 108]),
  (28560, [4, 6, 12, 46, 54, 80, 100]),
  (27840, [4, 6, 12, 46, 54, 100]),
  (35280, [27, 40, 99, 31, 33, 55, 72, 81, 89]),
  (51120, [27, 59, 7, 65, 12, 18, 20, 94, 97, 108]),
  (46080, [4, 91, 17, 12, 18, 20, 100, 102]),
  (30240, [4, 39, 30, 46, 54, 66, 80]),
  (32832, [27, 75, 12, 20, 31, 33, 81, 97, 106, 108]),
  (26400, [4, 6, 12, 46, 54]),
  (33120, [4, 6, 82, 12, 46, 54, 100]),
  (34992, [27, 21, 75, 12, 31, 33, 81, 97, 106, 108]),
  (46528, [27, 59, 49, 12, 20, 33, 81, 97, 106, 108])
]

private def profileTable_chunk_21 : List (Nat × List Nat) := [
  (37920, [27, 40, 68, 31, 33, 55, 72, 81]),
  (24400, [27, 12, 31, 33, 55, 81, 89]),
  (33968, [27, 21, 75, 12, 33, 81, 97, 106, 108]),
  (48368, [27, 59, 21, 49, 12, 33, 81, 97, 106, 108]),
  (39600, [27, 59, 12, 18, 20, 33, 97, 108]),
  (53280, [27, 59, 7, 109, 12, 18, 20, 94, 108]),
  (53280, [4, 91, 7, 109, 12, 18, 20, 94, 108]),
  (47040, [4, 91, 17, 52, 12, 18, 100, 102]),
  (41280, [4, 91, 12, 18, 46, 54, 100, 102]),
  (25440, [4, 12, 18, 46, 54, 100]),
  (32400, [4, 6, 82, 12, 46, 54]),
  (32160, [4, 6, 39, 46, 54, 66, 80]),
  (37920, [4, 39, 67, 30, 32, 54, 71, 80]),
  (35504, [27, 21, 87, 12, 31, 33, 81, 89, 97, 106, 108]),
  (34736, [27, 21, 87, 12, 33, 81, 89, 97, 106, 108]),
  (48368, [27, 59, 49, 105, 12, 33, 81, 97, 106, 108]),
  (47312, [27, 59, 49, 105, 12, 33, 81, 97, 108]),
  (46080, [4, 91, 7, 12, 18, 20, 94, 102]),
  (24000, [4, 12, 18, 46, 54]),
  (24928, [27, 12, 31, 33, 55, 81, 89, 97]),
  (31920, [4, 6, 39, 46, 54, 80]),
  (33824, [27, 21, 87, 12, 33, 81, 89, 97, 108]),
  (28800, [4, 82, 12, 18, 46, 54]),
  (30720, [4, 39, 30, 32, 54, 71, 80]),
  (32912, [27, 75, 105, 12, 33, 81, 97, 108]),
  (46080, [4, 91, 7, 12, 18, 20, 100, 102]),
  (30240, [4, 39, 30, 32, 54, 66, 80]),
  (31200, [4, 6, 39, 46, 54]),
  (31072, [27, 49, 12, 33, 55, 81, 89, 97]),
  (33824, [27, 21, 49, 12, 33, 81, 89, 97, 108]),
  (44800, [27, 59, 21, 12, 18, 33, 97, 108]),
  (47040, [4, 91, 7, 52, 12, 18, 100, 102])
]

private def profileTable_chunk_22 : List (Nat × List Nat) := [
  (44880, [4, 91, 17, 12, 18, 54, 100, 102]),
  (27600, [4, 39, 18, 46, 54]),
  (32160, [4, 6, 39, 32, 54, 66, 80]),
  (33600, [4, 39, 82, 46, 54]),
  (29040, [4, 39, 18, 46, 54, 80]),
  (31920, [4, 6, 39, 32, 54, 80]),
  (31744, [27, 49, 12, 33, 55, 81, 89, 97, 106]),
  (34736, [27, 21, 49, 12, 33, 81, 89, 97, 106, 108]),
  (33824, [27, 49, 105, 12, 33, 81, 89, 97, 108]),
  (49680, [27, 59, 7, 73, 12, 18, 20, 94, 102]),
  (49680, [4, 91, 7, 73, 12, 18, 20, 94, 102]),
  (44880, [4, 91, 7, 12, 18, 54, 100, 102]),
  (29040, [4, 39, 18, 32, 54, 80]),
  (27600, [4, 39, 18, 32, 54]),
  (30400, [27, 49, 12, 33, 55, 81, 89]),
  (29520, [4, 39, 18, 32, 54, 66, 80]),
  (30800, [27, 68, 12, 31, 33, 55, 81]),
  (34000, [27, 21, 75, 12, 18, 33, 97, 108]),
  (45600, [27, 59, 109, 12, 18, 20, 33, 108]),
  (29040, [4, 17, 12, 18, 54, 100]),
  (33600, [4, 39, 82, 32, 54]),
  (35344, [27, 49, 105, 12, 33, 55, 81, 89, 97, 106]),
  (36400, [27, 49, 68, 12, 33, 55, 81]),
  (50800, [27, 59, 21, 109, 12, 18, 33, 108]),
  (49680, [27, 59, 7, 65, 12, 18, 20, 94, 102]),
  (49680, [4, 91, 7, 73, 12, 18, 20, 100, 102]),
  (29040, [4, 7, 12, 18, 54, 100]),
  (34672, [27, 49, 105, 12, 33, 55, 81, 89, 97]),
  (34672, [27, 21, 87, 12, 18, 33, 89, 97, 108]),
  (38400, [27, 59, 12, 18, 20, 33, 102]),
  (50640, [4, 91, 7, 52, 73, 12, 18, 100, 102]),
  (27600, [4, 17, 12, 18, 54])
]

private def profileTable_chunk_23 : List (Nat × List Nat) := [
  (34320, [27, 40, 96, 31, 33, 55, 72, 81]),
  (34320, [4, 39, 95, 30, 32, 54, 71, 80]),
  (43600, [27, 59, 21, 12, 18, 33, 102]),
  (47280, [4, 91, 7, 73, 12, 18, 100, 102]),
  (27600, [4, 7, 12, 18, 54]),
  (34320, [27, 40, 99, 31, 33, 55, 72, 81]),
  (37216, [27, 49, 68, 12, 33, 55, 81, 97]),
  (33840, [4, 39, 95, 30, 32, 54, 66, 80]),
  (23600, [27, 12, 31, 33, 55, 81]),
  (35760, [4, 6, 39, 95, 32, 54, 66, 80]),
  (29200, [27, 49, 12, 33, 55, 81]),
  (31920, [4, 39, 95, 32, 54, 66, 80]),
  (29200, [27, 49, 9, 33, 55, 81]),
  (24176, [27, 12, 18, 33, 55, 89, 97]),
  (43600, [27, 59, 21, 12, 18, 41, 102]),
  (43600, [4, 91, 21, 12, 18, 41, 102]),
  (47280, [4, 91, 13, 73, 12, 18, 100, 102]),
  (31200, [4, 7, 39, 18, 54]),
  (31920, [4, 34, 95, 32, 54, 66, 80]),
  (29200, [4, 48, 8, 32, 54, 80]),
  (36400, [27, 49, 68, 9, 33, 55, 81]),
  (29520, [4, 34, 18, 32, 54, 66, 80]),
  (37216, [27, 49, 68, 9, 33, 55, 81, 97]),
  (29040, [4, 34, 18, 32, 54, 80]),
  (50800, [27, 59, 21, 109, 12, 18, 41, 108]),
  (44880, [4, 91, 13, 12, 18, 54, 100, 102]),
  (27600, [4, 34, 18, 32, 54]),
  (30800, [27, 49, 9, 33, 36, 55, 81]),
  (38032, [27, 49, 68, 12, 33, 55, 81, 97, 106]),
  (23040, [4, 18, 32, 54, 80]),
  (27840, [4, 48, 32, 54, 80]),
  (38032, [27, 49, 68, 9, 33, 55, 81, 97, 106])
]

private def profileTable_chunk_24 : List (Nat × List Nat) := [
  (21600, [4, 18, 32, 54]),
  (26400, [4, 48, 32, 54]),
  (29760, [27, 49, 33, 36, 55, 81]),
  (31744, [27, 49, 9, 33, 55, 81, 89, 97, 106]),
  (34000, [27, 21, 75, 12, 18, 41, 97, 108]),
  (36400, [27, 21, 75, 109, 12, 18, 41, 108]),
  (29040, [4, 13, 12, 18, 54, 100]),
  (27600, [4, 82, 18, 32, 54]),
  (29760, [4, 48, 32, 35, 54, 80]),
  (35344, [27, 49, 105, 9, 33, 55, 81, 89, 97, 106]),
  (33600, [4, 48, 82, 32, 54]),
  (34672, [27, 49, 105, 9, 33, 55, 81, 89, 97]),
  (34672, [27, 21, 87, 12, 18, 41, 89, 97, 108]),
  (27600, [4, 13, 12, 18, 54]),
  (31424, [27, 49, 9, 33, 36, 55, 81, 106]),
  (24176, [27, 9, 18, 33, 55, 89, 97]),
  (24176, [27, 12, 18, 41, 55, 89, 97]),
  (31200, [4, 13, 39, 18, 54]),
  (31200, [4, 7, 34, 18, 54]),
  (28800, [4, 48, 32, 35, 54]),
  (37216, [27, 21, 87, 109, 12, 18, 41, 89, 108]),
  (32800, [27, 21, 75, 12, 18, 41, 102]),
  (31440, [4, 13, 73, 12, 18, 100]),
  (36000, [4, 48, 82, 32, 35, 54]),
  (31376, [27, 10, 9, 18, 33, 55, 89, 97]),
  (25200, [4, 7, 18, 54]),
  (30384, [27, 49, 33, 36, 55, 81, 106]),
  (34160, [27, 10, 68, 9, 18, 33, 55, 97]),
  (30560, [27, 109, 12, 18, 41, 55, 89]),
  (28000, [4, 21, 12, 18, 41]),
  (35024, [27, 49, 105, 9, 33, 36, 55, 81, 106]),
  (33984, [27, 49, 105, 33, 36, 55, 81, 106])
]

private def profileTable_chunk_25 : List (Nat × List Nat) := [
  (23520, [27, 18, 33, 36, 55, 106]),
  (22800, [27, 18, 33, 36, 55]),
  (32560, [27, 10, 68, 18, 33, 55, 97]),
  (24176, [27, 9, 18, 41, 55, 89, 97]),
  (34160, [27, 57, 109, 12, 18, 41, 43, 89]),
  (24000, [27, 12, 18, 22, 41, 43]),
  (34400, [27, 15, 75, 12, 18, 22, 41, 102]),
  (26400, [4, 21, 12, 18]),
  (30000, [4, 21, 39, 18]),
  (25200, [4, 39, 18, 54]),
  (31200, [4, 13, 34, 18, 54]),
  (26400, [4, 7, 18, 35, 54]),
  (31200, [4, 7, 48, 35, 54]),
  (31376, [27, 10, 9, 18, 41, 55, 89, 97]),
  (25200, [4, 13, 18, 54]),
  (28800, [27, 49, 33, 36, 55]),
  (32560, [27, 10, 68, 18, 41, 55, 97]),
  (30016, [27, 10, 18, 41, 55, 89, 97]),
  (31376, [27, 57, 9, 18, 41, 43, 89, 97]),
  (34160, [27, 57, 109, 9, 18, 41, 43, 89]),
  (45200, [27, 59, 15, 12, 18, 22, 41, 102]),
  (42240, [4, 91, 21, 12, 18, 102]),
  (25200, [4, 34, 18, 54]),
  (26400, [4, 13, 18, 35, 54]),
  (22800, [27, 18, 36, 41, 55]),
  (34976, [27, 10, 57, 9, 18, 41, 43, 89, 97]),
  (24000, [27, 9, 18, 22, 41, 43]),
  (30000, [4, 21, 34, 18]),
  (19200, [4, 18, 54]),
  (31200, [4, 13, 48, 35, 54]),
  (37760, [27, 10, 109, 9, 18, 41, 43, 89]),
  (29520, [27, 49, 33, 36, 55, 106])
]

private def profileTable_chunk_26 : List (Nat × List Nat) := [
  (31200, [27, 10, 9, 18, 22, 41, 43]),
  (24000, [4, 21, 18]),
  (36000, [27, 49, 83, 33, 36, 55]),
  (33616, [27, 10, 57, 18, 41, 43, 89, 97]),
  (44160, [27, 59, 15, 12, 18, 22, 102]),
  (44160, [4, 91, 15, 12, 18, 22, 102]),
  (21600, [4, 18, 35, 54]),
  (36720, [27, 49, 83, 33, 36, 55, 106]),
  (36160, [27, 57, 68, 18, 41, 43, 97]),
  (36400, [27, 10, 109, 18, 41, 43, 89]),
  (33360, [27, 15, 75, 12, 18, 22, 102]),
  (28800, [4, 15, 12, 18, 22]),
  (31200, [27, 49, 33, 36, 51, 55]),
  (22320, [27, 33, 36, 55, 106]),
  (30000, [27, 57, 18, 36, 41, 43]),
  (29600, [27, 10, 18, 22, 41, 43]),
  (22800, [27, 12, 18, 22, 43]),
  (31200, [4, 15, 39, 18, 22]),
  (25200, [4, 21, 18, 35]),
  (26400, [4, 48, 35, 54]),
  (31200, [4, 48, 32, 35, 50, 54]),
  (33120, [27, 19, 83, 33, 36, 55, 106]),
  (29520, [27, 19, 33, 36, 55, 106]),
  (22320, [27, 36, 41, 55, 106]),
  (21600, [27, 36, 41, 55]),
  (22800, [27, 9, 18, 22, 43]),
  (31200, [4, 15, 34, 18, 22]),
  (24000, [27, 33, 36, 51, 55]),
  (32400, [4, 7, 48, 35, 50, 54]),
  (29520, [27, 19, 36, 41, 55, 106]),
  (30000, [27, 10, 9, 18, 22, 43]),
  (26400, [4, 15, 18, 22])
]

private def profileTable_chunk_27 : List (Nat × List Nat) := [
  (32400, [4, 13, 48, 35, 50, 54]),
  (24000, [4, 32, 35, 50, 54]),
  (33120, [27, 19, 83, 36, 41, 55, 106]),
  (28800, [27, 19, 36, 41, 55]),
  (24000, [27, 36, 41, 51, 55]),
  (25200, [4, 7, 35, 50, 54]),
  (25200, [4, 13, 35, 50, 54]),
  (25200, [27, 14, 36, 51, 55]),
  (28800, [27, 57, 36, 41, 43]),
  (20800, [27, 18, 41, 43]),
  (28000, [27, 10, 18, 22, 43]),
  (7200, [9, 18, 22]),
  (9600, [34, 18, 22]),
  (27600, [4, 15, 18, 22, 35]),
  (30000, [4, 21, 48, 35]),
  (32400, [27, 19, 57, 36, 41, 43]),
  (14400, [10, 9, 18, 22]),
  (4800, [18, 22]),
  (28800, [4, 48, 35, 50, 54]),
  (24000, [27, 14, 36, 55]),
  (16800, [10, 34, 18, 22]),
  (12000, [10, 18, 22]),
  (21600, [4, 35, 50, 54]),
  (24000, [4, 13, 35, 54]),
  (19200, [27, 41, 43]),
  (18800, [27, 18, 43]),
  (7200, [18, 22, 35]),
  (31200, [27, 14, 57, 36, 43]),
  (26400, [27, 19, 41, 43]),
  (31200, [4, 15, 48, 22, 35]),
  (19200, [4, 35, 54]),
  (31200, [4, 21, 48, 35, 50])
]

private def profileTable_chunk_28 : List (Nat × List Nat) := [
  (26400, [27, 57, 36, 43]),
  (16800, [27, 43]),
  (2400, [18]),
  (26400, [4, 56, 35, 42]),
  (24000, [4, 21, 35, 50]),
  (24000, [27, 19, 43]),
  (32400, [4, 15, 48, 22, 35, 50]),
  (22800, [27, 14, 43]),
  (10800, [48, 22, 35]),
  (26400, [4, 15, 22, 35, 50]),
  (22800, [4, 21, 35]),
  (7200, [19]),
  (13200, [48, 22, 35, 50]),
  (25200, [4, 15, 22, 35]),
  (7200, [22, 35, 50]),
  (15600, [10, 48, 22]),
  (30000, [4, 15, 56, 35]),
  (16800, [4, 42]),
  (4800, [22, 35]),
  (16800, [10, 48, 22, 50]),
  (10800, [10, 22, 50]),
  (4800, [18, 50]),
  (9600, [48, 50]),
  (9600, [56, 35]),
  (21600, [4, 15]),
  (2400, [50]),
  (9600, [10, 22])
]

private def profileTree : BTree (Nat × List Nat) := (.node 448 (.node 224 (.node 96 (.node 32 (.chunk profileTable_chunk_0) (.node 32 (.chunk profileTable_chunk_1) (.chunk profileTable_chunk_2))) (.node 64 (.node 32 (.chunk profileTable_chunk_3) (.chunk profileTable_chunk_4)) (.node 32 (.chunk profileTable_chunk_5) (.chunk profileTable_chunk_6)))) (.node 96 (.node 32 (.chunk profileTable_chunk_7) (.node 32 (.chunk profileTable_chunk_8) (.chunk profileTable_chunk_9))) (.node 64 (.node 32 (.chunk profileTable_chunk_10) (.chunk profileTable_chunk_11)) (.node 32 (.chunk profileTable_chunk_12) (.chunk profileTable_chunk_13))))) (.node 224 (.node 96 (.node 32 (.chunk profileTable_chunk_14) (.node 32 (.chunk profileTable_chunk_15) (.chunk profileTable_chunk_16))) (.node 64 (.node 32 (.chunk profileTable_chunk_17) (.chunk profileTable_chunk_18)) (.node 32 (.chunk profileTable_chunk_19) (.chunk profileTable_chunk_20)))) (.node 128 (.node 64 (.node 32 (.chunk profileTable_chunk_21) (.chunk profileTable_chunk_22)) (.node 32 (.chunk profileTable_chunk_23) (.chunk profileTable_chunk_24))) (.node 64 (.node 32 (.chunk profileTable_chunk_25) (.chunk profileTable_chunk_26)) (.node 32 (.chunk profileTable_chunk_27) (.chunk profileTable_chunk_28))))))

def profileTable : List (Nat × List Nat) := profileTree.toList

private def trapTable_chunk_0 : List TrapSpec := [
  ⟨0, 1296, 0, 0, 0, 864, 0⟩,
  ⟨0, 1080, 0, 720, 0, 1080, 1⟩,
  ⟨0, 540, 0, 540, 0, 1080, 2⟩,
  ⟨0, 540, 0, 1080, 1080, 1080, 3⟩,
  ⟨0, 540, 1080, 1080, 2160, 1620, 4⟩,
  ⟨0, 720, 2160, 1440, 2160, 2160, 5⟩,
  ⟨0, 1080, 2160, 2160, 2160, 3240, 6⟩,
  ⟨0, 360, 2160, 2520, 3960, 3960, 7⟩,
  ⟨0, 216, 3960, 3960, 3960, 4176, 8⟩,
  ⟨0, 360, 3960, 4320, 4320, 4320, 9⟩,
  ⟨0, 540, 4320, 4320, 4320, 4680, 10⟩,
  ⟨0, 360, 4320, 4560, 4320, 4680, 11⟩,
  ⟨0, 360, 4320, 4680, 4680, 4680, 12⟩,
  ⟨0, 360, 4680, 4680, 6480, 6120, 13⟩,
  ⟨0, 1080, 6480, 5400, 6480, 5760, 14⟩,
  ⟨0, 1080, 6480, 5760, 6480, 6480, 15⟩,
  ⟨0, 810, 6480, 6480, 6480, 7020, 16⟩,
  ⟨0, 720, 6480, 6960, 6480, 7200, 17⟩,
  ⟨0, 540, 6480, 7020, 7560, 7560, 18⟩,
  ⟨0, 540, 7560, 7560, 8640, 7560, 19⟩,
  ⟨0, 120, 8640, 8400, 8640, 8520, 20⟩,
  ⟨0, 1080, 8640, 7560, 8640, 7920, 21⟩,
  ⟨0, 1296, 8640, 7776, 8640, 8640, 22⟩,
  ⟨120, 180, 8400, 8280, 8400, 8460, 23⟩,
  ⟨120, 180, 8400, 8460, 8520, 8460, 20⟩,
  ⟨180, 360, 8280, 7920, 8460, 8280, 23⟩,
  ⟨216, 540, 3960, 3960, 4176, 3960, 8⟩,
  ⟨216, 360, 4176, 4080, 4176, 4320, 24⟩,
  ⟨360, 1080, 2520, 3240, 3960, 3240, 7⟩,
  ⟨360, 1080, 3960, 3240, 3960, 3960, 25⟩,
  ⟨360, 540, 4080, 3960, 4320, 4320, 24⟩,
  ⟨360, 540, 4560, 4680, 4680, 4680, 11⟩,
  ⟨360, 540, 4680, 4680, 4680, 4860, 26⟩,
  ⟨360, 1080, 4680, 5400, 6120, 5400, 13⟩,
  ⟨360, 540, 7920, 7560, 7920, 7740, 20⟩,
  ⟨360, 720, 7920, 7560, 8280, 7920, 23⟩,
  ⟨540, 1080, 540, 1080, 1080, 1080, 2⟩,
  ⟨540, 720, 1080, 1080, 1080, 1440, 27⟩,
  ⟨540, 720, 1080, 1440, 1620, 1440, 4⟩,
  ⟨540, 1980, 3960, 3960, 4320, 4320, 24⟩,
  ⟨540, 1800, 4320, 4320, 4680, 4680, 10⟩,
  ⟨540, 1296, 4680, 4680, 4680, 5184, 28⟩,
  ⟨540, 1080, 4680, 5040, 4860, 5400, 26⟩,
  ⟨540, 720, 7020, 7200, 7560, 7200, 18⟩,
  ⟨540, 720, 7560, 7200, 7560, 7560, 29⟩,
  ⟨540, 720, 7560, 7560, 7740, 7560, 20⟩,
  ⟨720, 1080, 1080, 1080, 1440, 1080, 27⟩,
  ⟨720, 1080, 1440, 1080, 1440, 2160, 30⟩,
  ⟨720, 1080, 1440, 2160, 2160, 2160, 5⟩,
  ⟨720, 810, 6960, 7020, 7200, 7020, 17⟩,
  ⟨720, 810, 7200, 7020, 7200, 7290, 31⟩,
  ⟨720, 900, 7200, 7380, 7560, 7380, 29⟩,
  ⟨720, 900, 7560, 7380, 7560, 7560, 32⟩,
  ⟨720, 1080, 7560, 7560, 7920, 7560, 23⟩,
  ⟨810, 1080, 6480, 6480, 7020, 6480, 16⟩,
  ⟨810, 1080, 7020, 6480, 7020, 7200, 33⟩,
  ⟨810, 900, 7020, 7080, 7290, 7380, 31⟩,
  ⟨900, 1080, 7080, 7200, 7380, 7200, 31⟩,
  ⟨900, 1080, 7380, 7200, 7380, 7560, 34⟩,
  ⟨900, 1080, 7380, 7560, 7560, 7560, 32⟩,
  ⟨1080, 1296, 720, 864, 1080, 864, 1⟩,
  ⟨1080, 1296, 1080, 864, 1080, 1080, 35⟩,
  ⟨1080, 1620, 1080, 1080, 1080, 1620, 36⟩,
  ⟨1080, 2160, 1080, 2160, 2160, 2160, 37⟩,
  ⟨1080, 1440, 2160, 2160, 2160, 2880, 38⟩,
  ⟨1080, 1440, 2160, 2880, 3240, 2880, 6⟩,
  ⟨1080, 1296, 3240, 3024, 3240, 3456, 39⟩,
  ⟨1080, 1800, 3240, 3960, 3960, 3960, 25⟩,
  ⟨1080, 1296, 5040, 5184, 5400, 5184, 26⟩,
  ⟨1080, 1296, 5400, 5184, 5400, 5616, 40⟩,
  ⟨1080, 1296, 5400, 5616, 5760, 5616, 14⟩,
  ⟨1080, 1296, 5760, 5616, 6480, 6048, 15⟩,
  ⟨1080, 1200, 6480, 6240, 6480, 6480, 41⟩,
  ⟨1080, 1440, 6480, 6480, 7200, 6840, 33⟩,
  ⟨1080, 1296, 7200, 6984, 7200, 7344, 42⟩,
  ⟨1080, 1296, 7200, 7344, 7560, 7344, 34⟩,
  ⟨1080, 1296, 7560, 7344, 7560, 7560, 43⟩,
  ⟨1080, 1260, 7560, 7560, 7560, 7740, 44⟩,
  ⟨1080, 1296, 7560, 7776, 7920, 7776, 21⟩,
  ⟨1200, 1440, 6240, 5760, 6240, 6480, 45⟩,
  ⟨1200, 1440, 6240, 6480, 6480, 6480, 41⟩,
  ⟨1260, 1440, 7560, 7560, 7740, 7560, 44⟩,
  ⟨1260, 1296, 7740, 7704, 7740, 7776, 46⟩,
  ⟨1296, 1800, 0, 0, 864, 360, 0⟩,
  ⟨1296, 1620, 864, 540, 864, 1080, 47⟩,
  ⟨1296, 1620, 864, 1080, 1080, 1080, 35⟩,
  ⟨1296, 1440, 3024, 2880, 3456, 3360, 39⟩,
  ⟨1296, 1620, 3456, 3240, 3456, 3780, 48⟩,
  ⟨1296, 1800, 4680, 4680, 5184, 4680, 28⟩,
  ⟨1296, 1620, 5184, 4860, 5184, 5400, 49⟩,
  ⟨1296, 1620, 5184, 5400, 5616, 5400, 40⟩,
  ⟨1296, 1440, 5616, 5520, 5616, 5760, 50⟩,
  ⟨1296, 1440, 5616, 5760, 6048, 5760, 15⟩,
  ⟨1296, 1620, 6984, 6660, 7344, 7020, 42⟩,
  ⟨1296, 1512, 7344, 7128, 7344, 7488, 51⟩,
  ⟨1296, 1440, 7344, 7440, 7560, 7560, 43⟩,
  ⟨1296, 1440, 7704, 7560, 7776, 7680, 46⟩,
  ⟨1296, 1620, 7776, 7560, 7776, 8100, 52⟩,
  ⟨1296, 1800, 7776, 8280, 8640, 8640, 22⟩,
  ⟨1440, 2160, 2160, 2160, 2880, 2160, 38⟩,
  ⟨1440, 1620, 2880, 2700, 2880, 3240, 53⟩,
  ⟨1440, 1620, 2880, 3240, 3360, 3240, 39⟩,
  ⟨1440, 1620, 5520, 5400, 5760, 5400, 50⟩,
  ⟨1440, 1620, 5760, 5400, 5760, 5580, 54⟩,
  ⟨1440, 1728, 5760, 5472, 5760, 6048, 55⟩,
  ⟨1440, 1800, 5760, 6120, 6480, 6480, 45⟩,
  ⟨1440, 1620, 6480, 6480, 6480, 6660, 56⟩,
  ⟨1440, 1620, 6480, 6660, 6840, 6660, 33⟩,
  ⟨1440, 1512, 7440, 7488, 7560, 7488, 43⟩,
  ⟨1440, 1512, 7560, 7488, 7560, 7560, 57⟩,
  ⟨1440, 1620, 7560, 7560, 7680, 7560, 46⟩,
  ⟨1512, 1800, 7128, 6840, 7488, 7200, 51⟩,
  ⟨1512, 1620, 7488, 7380, 7488, 7560, 58⟩,
  ⟨1512, 1620, 7488, 7560, 7560, 7560, 57⟩,
  ⟨1620, 2160, 540, 0, 1080, 1080, 47⟩,
  ⟨1620, 2592, 1080, 1080, 1080, 1728, 59⟩,
  ⟨1620, 2160, 1080, 1440, 1620, 2160, 36⟩,
  ⟨1620, 2160, 2700, 2160, 3240, 2880, 53⟩,
  ⟨1620, 1980, 3240, 3000, 3240, 3960, 60⟩,
  ⟨1620, 1800, 3240, 3600, 3780, 3960, 48⟩
]

private def trapTable_chunk_1 : List TrapSpec := [
  ⟨1620, 1800, 4860, 4680, 5400, 5040, 49⟩,
  ⟨1620, 1920, 5400, 4800, 5400, 5200, 61⟩,
  ⟨1620, 1728, 5400, 5328, 5400, 5472, 62⟩,
  ⟨1620, 1728, 5400, 5472, 5580, 5472, 54⟩,
  ⟨1620, 1800, 6480, 6480, 6660, 6480, 56⟩,
  ⟨1620, 1800, 6660, 6480, 6660, 6840, 63⟩,
  ⟨1620, 1800, 6660, 6840, 7020, 6840, 42⟩,
  ⟨1620, 1980, 7380, 7020, 7560, 7320, 58⟩,
  ⟨1620, 2592, 7560, 6912, 7560, 7560, 64⟩,
  ⟨1620, 2376, 7560, 7560, 7560, 8064, 65⟩,
  ⟨1620, 1980, 7560, 7800, 8100, 8460, 52⟩,
  ⟨1728, 2160, 5328, 5040, 5472, 5040, 62⟩,
  ⟨1728, 2160, 5472, 5040, 5472, 5760, 66⟩,
  ⟨1728, 1980, 5472, 5640, 6048, 6300, 55⟩,
  ⟨1800, 1980, 0, 0, 0, 180, 67⟩,
  ⟨1800, 1980, 0, 180, 360, 180, 0⟩,
  ⟨1800, 1980, 3600, 3960, 3960, 3960, 48⟩,
  ⟨1800, 2160, 4320, 4320, 4680, 4320, 10⟩,
  ⟨1800, 1980, 4680, 4500, 4680, 4680, 68⟩,
  ⟨1800, 1980, 4680, 4680, 5040, 4680, 49⟩,
  ⟨1800, 1980, 6120, 6300, 6480, 6300, 45⟩,
  ⟨1800, 1980, 6480, 6300, 6480, 6480, 69⟩,
  ⟨1800, 2160, 6480, 6480, 6840, 6480, 63⟩,
  ⟨1800, 1980, 6840, 6660, 6840, 7020, 70⟩,
  ⟨1800, 1980, 6840, 7020, 7200, 7020, 51⟩,
  ⟨1800, 1980, 8280, 8460, 8640, 8460, 22⟩,
  ⟨1800, 1980, 8640, 8460, 8640, 8640, 71⟩,
  ⟨1920, 1980, 4800, 4680, 4800, 4860, 72⟩,
  ⟨1920, 2160, 4800, 5040, 5200, 5040, 61⟩,
  ⟨1980, 2160, 0, 0, 180, 0, 67⟩,
  ⟨1980, 2520, 3000, 2640, 3960, 3960, 60⟩,
  ⟨1980, 2160, 3960, 3960, 3960, 4320, 73⟩,
  ⟨1980, 2160, 3960, 4320, 4320, 4320, 24⟩,
  ⟨1980, 2160, 4500, 4320, 4680, 4320, 68⟩,
  ⟨1980, 2160, 4680, 4320, 4680, 4680, 74⟩,
  ⟨1980, 2160, 4680, 4680, 4860, 5040, 72⟩,
  ⟨1980, 2376, 5640, 5904, 6300, 5904, 55⟩,
  ⟨1980, 2160, 6300, 6120, 6300, 6480, 75⟩,
  ⟨1980, 2160, 6300, 6480, 6480, 6480, 69⟩,
  ⟨1980, 2160, 6660, 6480, 7020, 6840, 70⟩,
  ⟨1980, 2160, 7020, 6840, 7020, 7200, 76⟩,
  ⟨1980, 2160, 7020, 7200, 7320, 7200, 58⟩,
  ⟨1980, 2376, 7800, 8064, 8460, 8064, 52⟩,
  ⟨1980, 2160, 8460, 8280, 8460, 8640, 77⟩,
  ⟨1980, 2160, 8460, 8640, 8640, 8640, 71⟩,
  ⟨2160, 3240, 0, 0, 0, 720, 78⟩,
  ⟨2160, 3240, 0, 720, 0, 1080, 79⟩,
  ⟨2160, 3240, 0, 1080, 1080, 1080, 47⟩,
  ⟨2160, 2592, 1440, 1728, 2160, 1728, 36⟩,
  ⟨2160, 2592, 2160, 1728, 2160, 2160, 80⟩,
  ⟨2160, 2592, 2160, 2160, 2160, 2592, 81⟩,
  ⟨2160, 2592, 2160, 2592, 2880, 2592, 53⟩,
  ⟨2160, 2520, 3960, 3960, 4320, 3960, 73⟩,
  ⟨2160, 2520, 4320, 3960, 4320, 4080, 82⟩,
  ⟨2160, 2700, 4320, 3960, 4320, 4320, 83⟩,
  ⟨2160, 2700, 4320, 4320, 4320, 4680, 84⟩,
  ⟨2160, 2520, 4320, 4560, 4320, 4680, 85⟩,
  ⟨2160, 2520, 4320, 4680, 4680, 4680, 74⟩,
  ⟨2160, 2520, 4680, 4680, 5040, 4680, 72⟩,
  ⟨2160, 2520, 5040, 4680, 5040, 4800, 86⟩,
  ⟨2160, 2592, 5040, 4752, 5040, 5472, 87⟩,
  ⟨2160, 2376, 5040, 5256, 5760, 5904, 66⟩,
  ⟨2160, 2376, 6120, 5904, 6480, 6264, 75⟩,
  ⟨2160, 2592, 6480, 6048, 6480, 6192, 88⟩,
  ⟨2160, 2520, 6480, 6240, 6480, 6480, 89⟩,
  ⟨2160, 2376, 6480, 6480, 6480, 6624, 90⟩,
  ⟨2160, 2340, 6480, 6600, 6480, 6660, 91⟩,
  ⟨2160, 2340, 6480, 6660, 6840, 6660, 70⟩,
  ⟨2160, 2340, 6840, 6660, 7200, 7080, 76⟩,
  ⟨2160, 2376, 8280, 8064, 8640, 8424, 77⟩,
  ⟨2160, 2592, 8640, 8208, 8640, 8352, 92⟩,
  ⟨2160, 2700, 8640, 8280, 8640, 8640, 93⟩,
  ⟨2340, 2376, 6600, 6624, 6660, 6624, 91⟩,
  ⟨2340, 2376, 6660, 6624, 6660, 6696, 94⟩,
  ⟨2340, 2592, 6660, 6912, 7080, 6912, 76⟩,
  ⟨2376, 2700, 5256, 5580, 5904, 5580, 66⟩,
  ⟨2376, 2592, 5904, 5688, 5904, 6048, 95⟩,
  ⟨2376, 2592, 5904, 6048, 6264, 6048, 75⟩,
  ⟨2376, 2520, 6480, 6480, 6624, 6480, 90⟩,
  ⟨2376, 2520, 6624, 6480, 6624, 6720, 96⟩,
  ⟨2376, 2520, 6624, 6720, 6696, 6840, 94⟩,
  ⟨2376, 2880, 7560, 7560, 8064, 7560, 65⟩,
  ⟨2376, 2592, 8064, 7848, 8064, 8208, 97⟩,
  ⟨2376, 2592, 8064, 8208, 8424, 8208, 77⟩,
  ⟨2520, 2592, 2640, 2592, 3960, 3888, 60⟩,
  ⟨2520, 2700, 3960, 3780, 3960, 3960, 98⟩,
  ⟨2520, 2700, 3960, 3960, 4080, 3960, 82⟩,
  ⟨2520, 2700, 4560, 4680, 4680, 4680, 85⟩,
  ⟨2520, 2592, 4680, 4680, 4680, 4752, 99⟩,
  ⟨2520, 2592, 4680, 4752, 4800, 4752, 86⟩,
  ⟨2520, 2700, 6240, 6120, 6480, 6300, 89⟩,
  ⟨2520, 2808, 6480, 6192, 6480, 6480, 100⟩,
  ⟨2520, 2592, 6480, 6480, 6720, 6768, 96⟩,
  ⟨2520, 2592, 6720, 6768, 6840, 6768, 94⟩,
  ⟨2520, 2592, 6840, 6768, 6840, 6912, 101⟩,
  ⟨2592, 3240, 1080, 1080, 1728, 1080, 59⟩,
  ⟨2592, 3240, 1728, 1080, 1728, 2160, 102⟩,
  ⟨2592, 3240, 1728, 2160, 2160, 2160, 80⟩,
  ⟨2592, 3240, 2160, 2160, 2592, 2160, 81⟩,
  ⟨2592, 3240, 2592, 2160, 2592, 3240, 103⟩,
  ⟨2592, 3240, 2592, 3240, 3888, 3240, 60⟩,
  ⟨2592, 2700, 4680, 4680, 4752, 4680, 99⟩,
  ⟨2592, 2700, 4752, 4680, 4752, 4860, 104⟩,
  ⟨2592, 2700, 4752, 4860, 5472, 5580, 87⟩,
  ⟨2592, 2700, 5688, 5580, 6048, 5940, 95⟩,
  ⟨2592, 2700, 6048, 5940, 6048, 6120, 105⟩,
  ⟨2592, 2700, 6048, 6120, 6192, 6120, 88⟩,
  ⟨2592, 2880, 6480, 6480, 6768, 6480, 96⟩,
  ⟨2592, 2700, 6768, 6660, 6768, 6840, 106⟩,
  ⟨2592, 2700, 6768, 6840, 6912, 6840, 101⟩,
  ⟨2592, 2700, 6912, 6840, 6912, 7020, 107⟩,
  ⟨2592, 2880, 6912, 7200, 7560, 7560, 64⟩,
  ⟨2592, 2880, 7848, 7560, 8208, 7920, 97⟩,
  ⟨2592, 2700, 8208, 8100, 8208, 8280, 108⟩,
  ⟨2592, 2700, 8208, 8280, 8352, 8280, 92⟩,
  ⟨2700, 3240, 3780, 3240, 3960, 3600, 98⟩,
  ⟨2700, 3456, 3960, 3456, 3960, 3960, 109⟩,
  ⟨2700, 3240, 3960, 3960, 4320, 4320, 83⟩,
  ⟨2700, 3240, 4320, 4320, 4680, 4320, 84⟩,
  ⟨2700, 3240, 4680, 4320, 4680, 4680, 110⟩
]

private def trapTable_chunk_2 : List TrapSpec := [
  ⟨2700, 3456, 4680, 4680, 4680, 5184, 111⟩,
  ⟨2700, 3060, 4680, 4920, 4860, 5220, 104⟩,
  ⟨2700, 3060, 4860, 5220, 5580, 5220, 87⟩,
  ⟨2700, 2880, 5580, 5400, 5580, 5760, 112⟩,
  ⟨2700, 2880, 5580, 5760, 5940, 5760, 95⟩,
  ⟨2700, 2880, 5940, 5760, 6120, 6000, 105⟩,
  ⟨2700, 2808, 6120, 6048, 6120, 6192, 113⟩,
  ⟨2700, 2808, 6120, 6192, 6300, 6192, 89⟩,
  ⟨2700, 2880, 6660, 6480, 6840, 6720, 106⟩,
  ⟨2700, 3240, 6840, 6480, 6840, 7200, 114⟩,
  ⟨2700, 3060, 6840, 7080, 7020, 7380, 107⟩,
  ⟨2700, 3240, 8100, 7560, 8280, 7920, 108⟩,
  ⟨2700, 3240, 8280, 7920, 8280, 8640, 115⟩,
  ⟨2700, 3240, 8280, 8640, 8640, 8640, 93⟩,
  ⟨2808, 3024, 6048, 5904, 6192, 5976, 113⟩,
  ⟨2808, 3024, 6192, 5976, 6192, 6336, 116⟩,
  ⟨2808, 2880, 6192, 6240, 6480, 6480, 100⟩,
  ⟨2880, 3060, 5400, 5220, 5760, 5580, 112⟩,
  ⟨2880, 3024, 5760, 5616, 5760, 5904, 117⟩,
  ⟨2880, 3024, 5760, 5904, 6000, 5904, 105⟩,
  ⟨2880, 3024, 6240, 6336, 6480, 6336, 100⟩,
  ⟨2880, 3024, 6480, 6336, 6480, 6480, 118⟩,
  ⟨2880, 3240, 6480, 6480, 6720, 6480, 106⟩,
  ⟨2880, 3060, 7200, 7380, 7560, 7380, 64⟩,
  ⟨2880, 3060, 7560, 7380, 7560, 7560, 119⟩,
  ⟨2880, 3240, 7560, 7560, 7920, 7560, 97⟩,
  ⟨3024, 3240, 5616, 5400, 5904, 5760, 117⟩,
  ⟨3024, 3060, 5904, 5880, 5904, 5940, 120⟩,
  ⟨3024, 3060, 5904, 5940, 5976, 5940, 113⟩,
  ⟨3024, 3060, 5976, 5940, 6336, 6300, 116⟩,
  ⟨3024, 3240, 6336, 6120, 6336, 6480, 121⟩,
  ⟨3024, 3240, 6336, 6480, 6480, 6480, 118⟩,
  ⟨3060, 3240, 4920, 5040, 5220, 5040, 104⟩,
  ⟨3060, 3240, 5220, 5040, 5220, 5400, 122⟩,
  ⟨3060, 3240, 5220, 5400, 5580, 5400, 112⟩,
  ⟨3060, 3240, 5880, 5760, 5940, 5760, 120⟩,
  ⟨3060, 3240, 5940, 5760, 5940, 6120, 123⟩,
  ⟨3060, 3240, 5940, 6120, 6300, 6120, 116⟩,
  ⟨3060, 3240, 7080, 7200, 7380, 7200, 107⟩,
  ⟨3060, 3240, 7380, 7200, 7380, 7560, 124⟩,
  ⟨3060, 3240, 7380, 7560, 7560, 7560, 119⟩,
  ⟨3240, 3888, 0, 0, 0, 432, 125⟩,
  ⟨3240, 3456, 0, 144, 720, 864, 78⟩,
  ⟨3240, 3456, 720, 864, 1080, 864, 79⟩,
  ⟨3240, 3456, 1080, 864, 1080, 1080, 126⟩,
  ⟨3240, 3780, 1080, 1080, 1080, 1620, 127⟩,
  ⟨3240, 3888, 1080, 1728, 2160, 1728, 102⟩,
  ⟨3240, 3888, 2160, 1728, 2160, 2160, 128⟩,
  ⟨3240, 3888, 2160, 2160, 2160, 2592, 129⟩,
  ⟨3240, 3888, 2160, 2592, 3240, 2592, 103⟩,
  ⟨3240, 3456, 3240, 3024, 3240, 3456, 130⟩,
  ⟨3240, 3456, 3240, 3456, 3600, 3456, 98⟩,
  ⟨3240, 3780, 3960, 3960, 4320, 3960, 83⟩,
  ⟨3240, 3780, 4320, 3960, 4320, 4320, 131⟩,
  ⟨3240, 3960, 4320, 4320, 4680, 4680, 110⟩,
  ⟨3240, 3456, 5040, 5184, 5400, 5184, 122⟩,
  ⟨3240, 3420, 5400, 5220, 5400, 5580, 132⟩,
  ⟨3240, 3420, 5400, 5580, 5760, 5580, 117⟩,
  ⟨3240, 3420, 5760, 5580, 5760, 5640, 133⟩,
  ⟨3240, 3456, 5760, 5616, 6120, 5904, 123⟩,
  ⟨3240, 3456, 6120, 5904, 6120, 6336, 134⟩,
  ⟨3240, 3456, 6120, 6336, 6480, 6336, 121⟩,
  ⟨3240, 3888, 6480, 6048, 6480, 6480, 135⟩,
  ⟨3240, 3672, 6480, 6480, 6480, 6768, 136⟩,
  ⟨3240, 3672, 6480, 6768, 7200, 6768, 114⟩,
  ⟨3240, 3456, 7200, 6984, 7200, 7344, 137⟩,
  ⟨3240, 3456, 7200, 7344, 7560, 7344, 124⟩,
  ⟨3240, 3456, 7560, 7344, 7560, 7560, 138⟩,
  ⟨3240, 3456, 7560, 7560, 7560, 7776, 139⟩,
  ⟨3240, 3456, 7560, 7776, 7920, 7776, 140⟩,
  ⟨3240, 3456, 7920, 7776, 8640, 8640, 115⟩,
  ⟨3420, 3456, 5220, 5184, 5580, 5544, 132⟩,
  ⟨3420, 3456, 5580, 5544, 5580, 5616, 141⟩,
  ⟨3420, 3456, 5580, 5616, 5640, 5616, 133⟩,
  ⟨3456, 3888, 144, 432, 864, 432, 78⟩,
  ⟨3456, 3780, 864, 540, 864, 1080, 142⟩,
  ⟨3456, 3780, 864, 1080, 1080, 1080, 126⟩,
  ⟨3456, 3888, 3024, 2592, 3456, 3168, 130⟩,
  ⟨3456, 3888, 3456, 3168, 3456, 3888, 143⟩,
  ⟨3456, 3780, 3456, 3780, 3960, 3960, 109⟩,
  ⟨3456, 3960, 4680, 4680, 5184, 4680, 111⟩,
  ⟨3456, 3780, 5184, 4860, 5184, 5400, 144⟩,
  ⟨3456, 3672, 5184, 5328, 5544, 5328, 132⟩,
  ⟨3456, 3672, 5544, 5328, 5616, 5472, 141⟩,
  ⟨3456, 3600, 5616, 5520, 5616, 5760, 145⟩,
  ⟨3456, 3600, 5616, 5760, 5904, 5760, 123⟩,
  ⟨3456, 3600, 5904, 5760, 6336, 6240, 134⟩,
  ⟨3456, 3672, 6984, 6768, 7344, 7128, 137⟩,
  ⟨3456, 3780, 7344, 7020, 7344, 7560, 146⟩,
  ⟨3456, 3780, 7344, 7560, 7560, 7560, 147⟩,
  ⟨3456, 3780, 7560, 7560, 7776, 7560, 139⟩,
  ⟨3456, 3780, 7776, 7560, 7776, 8100, 148⟩,
  ⟨3456, 4320, 7776, 8640, 8640, 8640, 115⟩,
  ⟨3600, 3780, 5520, 5400, 5760, 5580, 145⟩,
  ⟨3600, 3888, 5760, 5472, 5760, 6048, 149⟩,
  ⟨3600, 3888, 5760, 6048, 6240, 6048, 134⟩,
  ⟨3672, 3780, 5328, 5400, 5472, 5400, 141⟩,
  ⟨3672, 3960, 6480, 6480, 6768, 6480, 136⟩,
  ⟨3672, 3888, 6768, 6552, 6768, 6912, 150⟩,
  ⟨3672, 3888, 6768, 6912, 7128, 6912, 137⟩,
  ⟨3780, 3888, 540, 432, 1080, 1080, 142⟩,
  ⟨3780, 4320, 1080, 1080, 1080, 1440, 151⟩,
  ⟨3780, 3888, 1080, 1152, 1620, 1728, 127⟩,
  ⟨3780, 3888, 3780, 3888, 3960, 3888, 109⟩,
  ⟨3780, 3888, 3960, 3888, 3960, 3960, 152⟩,
  ⟨3780, 3960, 3960, 3960, 4320, 4320, 131⟩,
  ⟨3780, 3960, 4860, 4680, 5400, 5280, 144⟩,
  ⟨3780, 4320, 5400, 5040, 5400, 5760, 153⟩,
  ⟨3780, 3888, 5400, 5472, 5580, 5472, 145⟩,
  ⟨3780, 3888, 7020, 6912, 7560, 7488, 146⟩,
  ⟨3780, 4320, 7560, 7200, 7560, 7560, 154⟩,
  ⟨3780, 4680, 7560, 7560, 7560, 8160, 155⟩,
  ⟨3780, 4320, 7560, 7920, 8100, 8640, 148⟩,
  ⟨3888, 4320, 0, 0, 432, 0, 125⟩,
  ⟨3888, 4320, 432, 0, 432, 720, 156⟩,
  ⟨3888, 4860, 432, 1080, 1080, 1080, 142⟩,
  ⟨3888, 4320, 1152, 1440, 1728, 1440, 127⟩,
  ⟨3888, 4320, 1728, 1440, 1728, 2160, 157⟩,
  ⟨3888, 4320, 1728, 2160, 2160, 2160, 128⟩,
  ⟨3888, 4320, 2160, 2160, 2592, 2160, 129⟩
]

private def trapTable_chunk_3 : List TrapSpec := [
  ⟨3888, 4320, 2592, 2160, 2592, 2880, 158⟩,
  ⟨3888, 4320, 2592, 2880, 3168, 2880, 130⟩,
  ⟨3888, 4320, 3168, 2880, 3888, 3600, 143⟩,
  ⟨3888, 3960, 3888, 3840, 3888, 3960, 159⟩,
  ⟨3888, 3960, 3888, 3960, 3960, 3960, 152⟩,
  ⟨3888, 4320, 5472, 5760, 6048, 5760, 149⟩,
  ⟨3888, 4140, 6048, 5880, 6048, 6300, 160⟩,
  ⟨3888, 3960, 6048, 6120, 6480, 6480, 135⟩,
  ⟨3888, 3960, 6552, 6480, 6912, 6840, 150⟩,
  ⟨3888, 3960, 6912, 6840, 6912, 6960, 161⟩,
  ⟨3888, 4320, 6912, 7200, 7488, 7200, 146⟩,
  ⟨3960, 4680, 3840, 3360, 3960, 3960, 159⟩,
  ⟨3960, 4320, 3960, 3960, 3960, 4320, 162⟩,
  ⟨3960, 4320, 3960, 4320, 4320, 4320, 131⟩,
  ⟨3960, 4320, 4320, 4320, 4680, 4320, 110⟩,
  ⟨3960, 4320, 4680, 4320, 4680, 4680, 163⟩,
  ⟨3960, 4680, 4680, 4680, 5280, 4800, 144⟩,
  ⟨3960, 4140, 6120, 6300, 6480, 6300, 135⟩,
  ⟨3960, 4140, 6480, 6300, 6480, 6480, 164⟩,
  ⟨3960, 4320, 6480, 6480, 6840, 6480, 150⟩,
  ⟨3960, 4320, 6840, 6480, 6840, 7200, 165⟩,
  ⟨3960, 4320, 6840, 7200, 6960, 7200, 166⟩,
  ⟨4140, 4320, 5880, 5760, 6300, 6120, 160⟩,
  ⟨4140, 4320, 6300, 6120, 6300, 6480, 167⟩,
  ⟨4140, 4320, 6300, 6480, 6480, 6480, 164⟩,
  ⟨4320, 5400, 0, 0, 0, 720, 168⟩,
  ⟨4320, 5184, 0, 576, 0, 864, 169⟩,
  ⟨4320, 4860, 0, 540, 720, 1080, 156⟩,
  ⟨4320, 4860, 1080, 1080, 1440, 1080, 151⟩,
  ⟨4320, 4752, 1440, 1152, 1440, 1728, 170⟩,
  ⟨4320, 4752, 1440, 1728, 2160, 1728, 157⟩,
  ⟨4320, 4752, 2160, 1728, 2160, 2160, 171⟩,
  ⟨4320, 4752, 2160, 2160, 2160, 2592, 172⟩,
  ⟨4320, 4752, 2160, 2592, 2880, 2592, 158⟩,
  ⟨4320, 4752, 2880, 2592, 2880, 3168, 173⟩,
  ⟨4320, 4860, 2880, 3240, 3600, 3240, 143⟩,
  ⟨4320, 4680, 3960, 3960, 4320, 3960, 162⟩,
  ⟨4320, 4680, 4320, 3960, 4320, 4080, 174⟩,
  ⟨4320, 4860, 4320, 3960, 4320, 4320, 175⟩,
  ⟨4320, 4860, 4320, 4320, 4320, 4680, 176⟩,
  ⟨4320, 4680, 4320, 4560, 4320, 4680, 177⟩,
  ⟨4320, 4680, 4320, 4680, 4680, 4680, 163⟩,
  ⟨4320, 4752, 5040, 4752, 5760, 5472, 153⟩,
  ⟨4320, 4752, 5760, 5472, 5760, 6048, 178⟩,
  ⟨4320, 4536, 5760, 5904, 6120, 5904, 160⟩,
  ⟨4320, 4536, 6120, 5904, 6480, 6264, 167⟩,
  ⟨4320, 4680, 6480, 6120, 6480, 6240, 179⟩,
  ⟨4320, 4680, 6480, 6240, 6480, 6480, 180⟩,
  ⟨4320, 4536, 6480, 6480, 6480, 6624, 181⟩,
  ⟨4320, 4500, 6480, 6600, 6480, 6660, 182⟩,
  ⟨4320, 4752, 6480, 6912, 7200, 6912, 165⟩,
  ⟨4320, 4752, 7200, 6912, 7200, 7488, 183⟩,
  ⟨4320, 4680, 7200, 7440, 7200, 7560, 184⟩,
  ⟨4320, 4680, 7200, 7560, 7560, 7560, 154⟩,
  ⟨4320, 4752, 7920, 8208, 8640, 8208, 148⟩,
  ⟨4320, 4752, 8640, 8208, 8640, 8352, 185⟩,
  ⟨4320, 4860, 8640, 8280, 8640, 8640, 186⟩,
  ⟨4500, 4536, 6600, 6624, 6660, 6624, 182⟩,
  ⟨4500, 4536, 6660, 6624, 6660, 6696, 187⟩,
  ⟨4536, 4752, 5904, 6048, 6264, 6048, 167⟩,
  ⟨4536, 4680, 6480, 6480, 6624, 6480, 181⟩,
  ⟨4536, 4680, 6624, 6480, 6624, 6720, 188⟩,
  ⟨4536, 4752, 6624, 6768, 6696, 6912, 187⟩,
  ⟨4680, 4860, 3360, 3240, 3960, 3780, 159⟩,
  ⟨4680, 4860, 3960, 3780, 3960, 3960, 189⟩,
  ⟨4680, 4860, 3960, 3960, 4080, 3960, 174⟩,
  ⟨4680, 4860, 4560, 4680, 4680, 4680, 177⟩,
  ⟨4680, 4752, 4680, 4680, 4680, 4752, 190⟩,
  ⟨4680, 4752, 4680, 4752, 4800, 4752, 144⟩,
  ⟨4680, 4752, 6120, 6048, 6120, 6192, 191⟩,
  ⟨4680, 4752, 6120, 6192, 6240, 6192, 179⟩,
  ⟨4680, 4752, 6240, 6192, 6480, 6408, 180⟩,
  ⟨4680, 4860, 6480, 6300, 6480, 6480, 192⟩,
  ⟨4680, 4860, 6480, 6480, 6720, 6840, 188⟩,
  ⟨4680, 4860, 7440, 7560, 7560, 7560, 184⟩,
  ⟨4680, 4860, 7560, 7560, 7560, 7740, 193⟩,
  ⟨4680, 4752, 7560, 7632, 8160, 8208, 155⟩,
  ⟨4752, 4860, 1152, 1080, 1728, 1620, 170⟩,
  ⟨4752, 5184, 1728, 1296, 1728, 2016, 194⟩,
  ⟨4752, 5400, 1728, 2160, 2160, 2160, 171⟩,
  ⟨4752, 5400, 2160, 2160, 2592, 2160, 172⟩,
  ⟨4752, 5184, 2592, 2304, 2592, 3024, 195⟩,
  ⟨4752, 4860, 2592, 2700, 3168, 3240, 173⟩,
  ⟨4752, 4860, 4680, 4680, 4752, 4680, 190⟩,
  ⟨4752, 4860, 4752, 4680, 4752, 4860, 196⟩,
  ⟨4752, 5184, 4752, 5184, 5472, 5184, 153⟩,
  ⟨4752, 5184, 5472, 5184, 6048, 5616, 178⟩,
  ⟨4752, 4860, 6048, 5940, 6048, 6120, 197⟩,
  ⟨4752, 4860, 6048, 6120, 6192, 6120, 191⟩,
  ⟨4752, 4860, 6192, 6120, 6192, 6300, 198⟩,
  ⟨4752, 4860, 6192, 6300, 6408, 6300, 180⟩,
  ⟨4752, 4860, 6768, 6840, 6912, 6840, 187⟩,
  ⟨4752, 4860, 6912, 6840, 6912, 7020, 199⟩,
  ⟨4752, 4860, 6912, 7020, 7488, 7560, 183⟩,
  ⟨4752, 5040, 7632, 7920, 8208, 7920, 155⟩,
  ⟨4752, 4860, 8208, 8100, 8208, 8280, 200⟩,
  ⟨4752, 4860, 8208, 8280, 8352, 8280, 185⟩,
  ⟨4860, 5184, 540, 864, 1080, 864, 156⟩,
  ⟨4860, 5184, 1080, 864, 1080, 1080, 201⟩,
  ⟨4860, 5184, 1080, 1080, 1080, 1296, 202⟩,
  ⟨4860, 5184, 1080, 1296, 1620, 1296, 170⟩,
  ⟨4860, 5184, 2700, 3024, 3240, 3024, 173⟩,
  ⟨4860, 5184, 3240, 3024, 3240, 3456, 203⟩,
  ⟨4860, 5184, 3240, 3456, 3780, 3456, 159⟩,
  ⟨4860, 5184, 3780, 3456, 3960, 3744, 189⟩,
  ⟨4860, 5400, 3960, 3600, 3960, 3960, 204⟩,
  ⟨4860, 5400, 3960, 3960, 4320, 4320, 175⟩,
  ⟨4860, 5400, 4320, 4320, 4680, 4320, 176⟩,
  ⟨4860, 5400, 4680, 4320, 4680, 4680, 205⟩,
  ⟨4860, 5400, 4680, 4680, 4680, 5040, 206⟩,
  ⟨4860, 5184, 4680, 4896, 4860, 5184, 196⟩,
  ⟨4860, 5400, 5940, 5400, 6120, 5760, 197⟩,
  ⟨4860, 5400, 6120, 5760, 6120, 6480, 207⟩,
  ⟨4860, 4968, 6120, 6192, 6300, 6192, 198⟩,
  ⟨4860, 4968, 6300, 6192, 6300, 6408, 208⟩,
  ⟨4860, 5040, 6300, 6480, 6480, 6480, 192⟩,
  ⟨4860, 5040, 6480, 6480, 6840, 6720, 188⟩,
  ⟨4860, 5184, 6840, 6624, 6840, 7056, 209⟩,
  ⟨4860, 5400, 6840, 7200, 7020, 7560, 199⟩,
  ⟨4860, 5400, 7020, 7560, 7560, 7560, 183⟩
]

private def trapTable_chunk_4 : List TrapSpec := [
  ⟨4860, 5184, 7560, 7560, 7560, 7776, 210⟩,
  ⟨4860, 5040, 7560, 7680, 7740, 7920, 193⟩,
  ⟨4860, 5040, 8100, 7920, 8280, 8160, 200⟩,
  ⟨4860, 5184, 8280, 8064, 8280, 8496, 211⟩,
  ⟨4860, 5400, 8280, 8640, 8640, 8640, 186⟩,
  ⟨4968, 5040, 6192, 6240, 6408, 6480, 208⟩,
  ⟨5040, 5400, 6240, 6480, 6480, 6480, 208⟩,
  ⟨5040, 5184, 6480, 6480, 6480, 6624, 212⟩,
  ⟨5040, 5184, 6480, 6624, 6720, 6624, 188⟩,
  ⟨5040, 5184, 7680, 7776, 7920, 7776, 193⟩,
  ⟨5040, 5184, 7920, 7776, 7920, 8064, 213⟩,
  ⟨5040, 5184, 7920, 8064, 8160, 8064, 200⟩,
  ⟨5184, 5400, 576, 720, 864, 720, 169⟩,
  ⟨5184, 5400, 864, 720, 864, 1080, 214⟩,
  ⟨5184, 5400, 864, 1080, 1080, 1080, 201⟩,
  ⟨5184, 5400, 1080, 1080, 1296, 1080, 202⟩,
  ⟨5184, 5400, 1296, 1080, 1296, 1440, 215⟩,
  ⟨5184, 5400, 1296, 1440, 2016, 2160, 194⟩,
  ⟨5184, 5400, 2304, 2160, 3024, 2880, 195⟩,
  ⟨5184, 5400, 3024, 2880, 3024, 3240, 216⟩,
  ⟨5184, 5400, 3024, 3240, 3456, 3240, 203⟩,
  ⟨5184, 5400, 3456, 3240, 3456, 3600, 217⟩,
  ⟨5184, 5400, 3456, 3600, 3744, 3600, 189⟩,
  ⟨5184, 5400, 4896, 5040, 5184, 5040, 196⟩,
  ⟨5184, 5400, 5184, 5040, 5184, 5400, 218⟩,
  ⟨5184, 5400, 5184, 5400, 5616, 5400, 178⟩,
  ⟨5184, 5400, 6480, 6480, 6624, 6480, 212⟩,
  ⟨5184, 5400, 6624, 6480, 6624, 6840, 219⟩,
  ⟨5184, 5616, 6624, 7056, 7056, 7344, 209⟩,
  ⟨5184, 5400, 7560, 7560, 7776, 7560, 210⟩,
  ⟨5184, 5400, 7776, 7560, 7776, 7920, 220⟩,
  ⟨5184, 5400, 7776, 7920, 8064, 7920, 213⟩,
  ⟨5184, 5400, 8064, 7920, 8064, 8280, 221⟩,
  ⟨5184, 5400, 8064, 8280, 8496, 8640, 211⟩,
  ⟨5400, 5760, 0, 0, 0, 240, 222⟩,
  ⟨5400, 5940, 0, 360, 720, 360, 168⟩,
  ⟨5400, 5616, 720, 576, 720, 864, 223⟩,
  ⟨5400, 5616, 720, 864, 1080, 864, 214⟩,
  ⟨5400, 5616, 1080, 864, 1080, 1080, 224⟩,
  ⟨5400, 5940, 1080, 1080, 1080, 1620, 225⟩,
  ⟨5400, 5940, 1080, 1620, 1440, 1800, 215⟩,
  ⟨5400, 5940, 1440, 1800, 2160, 1800, 194⟩,
  ⟨5400, 5940, 2160, 1800, 2160, 2160, 226⟩,
  ⟨5400, 5940, 2160, 2160, 2160, 2520, 227⟩,
  ⟨5400, 5940, 2160, 2520, 2880, 2520, 195⟩,
  ⟨5400, 5940, 2880, 2520, 3240, 2700, 216⟩,
  ⟨5400, 5616, 3240, 3024, 3240, 3456, 228⟩,
  ⟨5400, 5616, 3240, 3456, 3600, 3456, 217⟩,
  ⟨5400, 5616, 3600, 3456, 3600, 3744, 229⟩,
  ⟨5400, 5940, 3600, 3960, 3960, 3960, 204⟩,
  ⟨5400, 5940, 3960, 3960, 4320, 3960, 175⟩,
  ⟨5400, 5940, 4320, 3960, 4320, 4320, 230⟩,
  ⟨5400, 5940, 4320, 4320, 4680, 4680, 205⟩,
  ⟨5400, 5940, 4680, 4680, 5040, 4680, 206⟩,
  ⟨5400, 5616, 5040, 4896, 5040, 5184, 231⟩,
  ⟨5400, 5616, 5040, 5184, 5400, 5184, 218⟩,
  ⟨5400, 5616, 5400, 5184, 5400, 5616, 232⟩,
  ⟨5400, 5616, 5400, 5616, 5760, 5616, 197⟩,
  ⟨5400, 5616, 5760, 5616, 6480, 6336, 207⟩,
  ⟨5400, 6048, 6480, 6048, 6480, 6480, 233⟩,
  ⟨5400, 6048, 6480, 6480, 6480, 6912, 234⟩,
  ⟨5400, 5760, 6480, 6720, 6840, 7200, 219⟩,
  ⟨5400, 5616, 7200, 7344, 7560, 7344, 199⟩,
  ⟨5400, 5616, 7560, 7344, 7560, 7560, 235⟩,
  ⟨5400, 5616, 7560, 7560, 7560, 7776, 236⟩,
  ⟨5400, 5616, 7560, 7776, 7920, 7776, 220⟩,
  ⟨5400, 5616, 7920, 7776, 7920, 8064, 237⟩,
  ⟨5400, 5760, 7920, 8160, 8280, 8640, 221⟩,
  ⟨5400, 5760, 8280, 8640, 8640, 8640, 211⟩,
  ⟨5616, 5940, 576, 360, 864, 540, 223⟩,
  ⟨5616, 5940, 864, 540, 864, 1080, 238⟩,
  ⟨5616, 5940, 864, 1080, 1080, 1080, 224⟩,
  ⟨5616, 6048, 3024, 2592, 3456, 3168, 228⟩,
  ⟨5616, 6048, 3456, 3168, 3456, 3888, 239⟩,
  ⟨5616, 5940, 3456, 3780, 3744, 3960, 229⟩,
  ⟨5616, 5940, 4896, 4680, 5184, 4860, 231⟩,
  ⟨5616, 5940, 5184, 4860, 5184, 5400, 240⟩,
  ⟨5616, 5940, 5184, 5400, 5616, 5400, 232⟩,
  ⟨5616, 5940, 5616, 5400, 5616, 5940, 241⟩,
  ⟨5616, 6048, 5616, 6048, 6336, 6048, 207⟩,
  ⟨5616, 5760, 7056, 7200, 7344, 7200, 209⟩,
  ⟨5616, 5760, 7344, 7200, 7344, 7440, 242⟩,
  ⟨5616, 5940, 7344, 7560, 7560, 7560, 235⟩,
  ⟨5616, 5940, 7560, 7560, 7776, 7560, 236⟩,
  ⟨5616, 5940, 7776, 7560, 7776, 8100, 243⟩,
  ⟨5616, 6480, 7776, 8640, 8064, 8640, 237⟩,
  ⟨5760, 6048, 0, 0, 0, 288, 244⟩,
  ⟨5760, 5940, 0, 180, 240, 360, 222⟩,
  ⟨5760, 6048, 6720, 6912, 7200, 6912, 219⟩,
  ⟨5760, 6048, 7200, 6912, 7200, 7488, 245⟩,
  ⟨5760, 5940, 7200, 7380, 7440, 7560, 242⟩,
  ⟨5760, 6480, 8160, 8640, 8640, 8640, 221⟩,
  ⟨5940, 6048, 180, 288, 360, 288, 222⟩,
  ⟨5940, 6048, 360, 288, 360, 432, 246⟩,
  ⟨5940, 6048, 360, 432, 540, 432, 223⟩,
  ⟨5940, 6048, 540, 432, 1080, 1080, 238⟩,
  ⟨5940, 6480, 1080, 1080, 1080, 1440, 247⟩,
  ⟨5940, 6048, 1080, 1152, 1620, 1728, 225⟩,
  ⟨5940, 6048, 1620, 1728, 1800, 1728, 215⟩,
  ⟨5940, 6048, 1800, 1728, 1800, 1872, 248⟩,
  ⟨5940, 6480, 1800, 2160, 2160, 2160, 226⟩,
  ⟨5940, 6480, 2160, 2160, 2520, 2160, 227⟩,
  ⟨5940, 6048, 2520, 2448, 2520, 2592, 249⟩,
  ⟨5940, 6048, 2520, 2592, 2700, 2592, 216⟩,
  ⟨5940, 6048, 3780, 3888, 3960, 3888, 229⟩,
  ⟨5940, 6048, 3960, 3888, 3960, 3960, 250⟩,
  ⟨5940, 6120, 3960, 3960, 3960, 4080, 251⟩,
  ⟨5940, 6480, 3960, 4320, 4320, 4320, 230⟩,
  ⟨5940, 6480, 4320, 4320, 4680, 4320, 205⟩,
  ⟨5940, 6120, 4680, 4560, 4680, 4680, 252⟩,
  ⟨5940, 6120, 4680, 4680, 4860, 4680, 231⟩,
  ⟨5940, 6120, 4860, 4680, 5400, 5280, 240⟩,
  ⟨5940, 6480, 5400, 5040, 5400, 5760, 253⟩,
  ⟨5940, 6048, 5400, 5472, 5940, 6048, 241⟩,
  ⟨5940, 6048, 7380, 7488, 7560, 7488, 242⟩,
  ⟨5940, 6048, 7560, 7488, 7560, 7560, 254⟩,
  ⟨5940, 6120, 7560, 7560, 7560, 7680, 255⟩,
  ⟨5940, 6480, 7560, 7920, 8100, 8640, 243⟩,
  ⟨6048, 6480, 0, 0, 288, 0, 244⟩,
  ⟨6048, 6120, 288, 240, 288, 360, 256⟩
]

private def trapTable_chunk_5 : List TrapSpec := [
  ⟨6048, 6120, 288, 360, 432, 360, 246⟩,
  ⟨6048, 6480, 432, 0, 432, 720, 257⟩,
  ⟨6048, 7020, 432, 1080, 1080, 1080, 238⟩,
  ⟨6048, 6480, 1152, 1440, 1728, 1440, 225⟩,
  ⟨6048, 6480, 1728, 1440, 1728, 2160, 258⟩,
  ⟨6048, 6480, 1728, 2160, 1872, 2160, 248⟩,
  ⟨6048, 6480, 2448, 2160, 2592, 2160, 249⟩,
  ⟨6048, 6480, 2592, 2160, 2592, 2880, 259⟩,
  ⟨6048, 6480, 2592, 2880, 3168, 2880, 228⟩,
  ⟨6048, 6480, 3168, 2880, 3888, 3600, 239⟩,
  ⟨6048, 6120, 3888, 3840, 3888, 3960, 260⟩,
  ⟨6048, 6120, 3888, 3960, 3960, 3960, 250⟩,
  ⟨6048, 6480, 5472, 5760, 6048, 5760, 241⟩,
  ⟨6048, 6480, 6048, 5760, 6048, 6480, 261⟩,
  ⟨6048, 6480, 6048, 6480, 6480, 6480, 233⟩,
  ⟨6048, 6480, 6480, 6480, 6912, 6480, 234⟩,
  ⟨6048, 6480, 6912, 6480, 6912, 7200, 262⟩,
  ⟨6048, 6480, 6912, 7200, 7488, 7200, 245⟩,
  ⟨6048, 6120, 7488, 7440, 7488, 7560, 263⟩,
  ⟨6048, 6120, 7488, 7560, 7560, 7560, 254⟩,
  ⟨6120, 6480, 240, 0, 360, 0, 256⟩,
  ⟨6120, 6660, 3840, 3480, 3960, 3960, 260⟩,
  ⟨6120, 6480, 3960, 3960, 3960, 4320, 264⟩,
  ⟨6120, 6480, 3960, 4320, 4080, 4320, 251⟩,
  ⟨6120, 6480, 4560, 4320, 4680, 4320, 252⟩,
  ⟨6120, 6480, 4680, 4320, 4680, 4680, 265⟩,
  ⟨6120, 6660, 4680, 4680, 5280, 4920, 240⟩,
  ⟨6120, 6480, 7440, 7200, 7560, 7560, 263⟩,
  ⟨6120, 6480, 7560, 7560, 7560, 7920, 266⟩,
  ⟨6120, 6480, 7560, 7920, 7680, 7920, 255⟩,
  ⟨6480, 7290, 0, 0, 0, 540, 267⟩,
  ⟨6480, 7200, 0, 480, 0, 720, 268⟩,
  ⟨6480, 7020, 0, 540, 0, 1080, 269⟩,
  ⟨6480, 7020, 0, 1080, 720, 1080, 257⟩,
  ⟨6480, 7020, 1080, 1080, 1440, 1080, 247⟩,
  ⟨6480, 6750, 1440, 1260, 1440, 1620, 270⟩,
  ⟨6480, 6750, 1440, 1620, 2160, 1620, 258⟩,
  ⟨6480, 6750, 2160, 1620, 2160, 1890, 271⟩,
  ⟨6480, 6912, 2160, 1728, 2160, 2160, 272⟩,
  ⟨6480, 6912, 2160, 2160, 2160, 2592, 273⟩,
  ⟨6480, 6750, 2160, 2430, 2160, 2700, 274⟩,
  ⟨6480, 6750, 2160, 2700, 2880, 2700, 259⟩,
  ⟨6480, 6750, 2880, 2700, 2880, 3060, 275⟩,
  ⟨6480, 7020, 2880, 3240, 3600, 3240, 239⟩,
  ⟨6480, 6660, 3960, 3960, 4320, 3960, 264⟩,
  ⟨6480, 6660, 4320, 3960, 4320, 4140, 276⟩,
  ⟨6480, 6840, 4320, 3960, 4320, 4080, 277⟩,
  ⟨6480, 6930, 4320, 4020, 4320, 4320, 278⟩,
  ⟨6480, 6930, 4320, 4320, 4320, 4620, 279⟩,
  ⟨6480, 6660, 4320, 4440, 4320, 4680, 280⟩,
  ⟨6480, 6660, 4320, 4680, 4680, 4680, 265⟩,
  ⟨6480, 6750, 5040, 4860, 5760, 5580, 253⟩,
  ⟨6480, 6912, 5760, 5472, 5760, 6048, 281⟩,
  ⟨6480, 6912, 5760, 6048, 6480, 6048, 261⟩,
  ⟨6480, 6912, 6480, 6048, 6480, 6480, 282⟩,
  ⟨6480, 6912, 6480, 6480, 6480, 6912, 283⟩,
  ⟨6480, 6912, 6480, 6912, 7200, 6912, 262⟩,
  ⟨6480, 6912, 7200, 6912, 7200, 7488, 284⟩,
  ⟨6480, 7020, 7200, 7560, 7560, 7560, 263⟩,
  ⟨6480, 6750, 7560, 7560, 7920, 8100, 266⟩,
  ⟨6480, 6720, 7920, 8080, 7920, 8160, 285⟩,
  ⟨6480, 6720, 7920, 8160, 8640, 8160, 243⟩,
  ⟨6480, 6720, 8640, 8160, 8640, 8400, 286⟩,
  ⟨6480, 6912, 8640, 8208, 8640, 8352, 287⟩,
  ⟨6480, 7020, 8640, 8280, 8640, 8640, 288⟩,
  ⟨6660, 7020, 3480, 3240, 3960, 3240, 260⟩,
  ⟨6660, 6840, 3960, 3600, 3960, 3960, 289⟩,
  ⟨6660, 6840, 3960, 3960, 4140, 3960, 276⟩,
  ⟨6660, 6840, 4440, 4560, 4680, 4680, 280⟩,
  ⟨6660, 6750, 4680, 4680, 4680, 4860, 290⟩,
  ⟨6660, 6750, 4680, 4860, 4920, 4860, 240⟩,
  ⟨6720, 6750, 8080, 8100, 8160, 8100, 285⟩,
  ⟨6720, 6750, 8160, 8100, 8160, 8190, 291⟩,
  ⟨6720, 6840, 8160, 8280, 8400, 8280, 286⟩,
  ⟨6750, 7020, 1260, 1080, 1620, 1080, 270⟩,
  ⟨6750, 6912, 1620, 1296, 1620, 1728, 292⟩,
  ⟨6750, 6912, 1620, 1728, 1890, 1728, 271⟩,
  ⟨6750, 6912, 2430, 2592, 2700, 2592, 274⟩,
  ⟨6750, 6912, 2700, 2592, 2700, 3024, 293⟩,
  ⟨6750, 7020, 2700, 3240, 3060, 3240, 275⟩,
  ⟨6750, 6840, 4680, 4680, 4860, 4800, 290⟩,
  ⟨6750, 6912, 4860, 4752, 4860, 5184, 294⟩,
  ⟨6750, 7020, 4860, 5400, 5580, 5400, 253⟩,
  ⟨6750, 7020, 7560, 7560, 8100, 7560, 266⟩,
  ⟨6750, 6912, 8100, 7776, 8100, 8208, 295⟩,
  ⟨6750, 6840, 8100, 8160, 8190, 8280, 291⟩,
  ⟨6840, 7020, 3600, 3240, 3960, 3780, 289⟩,
  ⟨6840, 7200, 3960, 3600, 3960, 3720, 296⟩,
  ⟨6840, 6930, 3960, 3900, 3960, 4020, 297⟩,
  ⟨6840, 6930, 3960, 4020, 4080, 4020, 277⟩,
  ⟨6840, 6930, 4560, 4620, 4680, 4620, 280⟩,
  ⟨6840, 6930, 4680, 4620, 4680, 4680, 298⟩,
  ⟨6840, 6930, 4680, 4680, 4680, 4740, 299⟩,
  ⟨6840, 6912, 4680, 4728, 4680, 4752, 300⟩,
  ⟨6840, 6912, 4680, 4752, 4800, 4752, 290⟩,
  ⟨6840, 6912, 8160, 8208, 8280, 8208, 291⟩,
  ⟨6912, 7020, 1296, 1080, 1728, 1620, 292⟩,
  ⟨6912, 7200, 1728, 1440, 1728, 1920, 301⟩,
  ⟨6912, 7560, 1728, 2160, 2160, 2160, 272⟩,
  ⟨6912, 7560, 2160, 2160, 2592, 2160, 273⟩,
  ⟨6912, 7200, 2592, 2400, 2592, 2880, 302⟩,
  ⟨6912, 7020, 2592, 2700, 3024, 3240, 293⟩,
  ⟨6912, 6930, 4728, 4740, 4752, 4740, 300⟩,
  ⟨6912, 6930, 4752, 4740, 4752, 4770, 303⟩,
  ⟨6912, 7020, 4752, 4860, 5184, 5400, 294⟩,
  ⟨6912, 7020, 5472, 5400, 6048, 5940, 281⟩,
  ⟨6912, 7200, 6048, 5760, 6048, 6240, 304⟩,
  ⟨6912, 7560, 6048, 6480, 6480, 6480, 282⟩,
  ⟨6912, 7560, 6480, 6480, 6912, 6480, 283⟩,
  ⟨6912, 7200, 6912, 6720, 6912, 7200, 305⟩,
  ⟨6912, 7020, 6912, 7020, 7488, 7560, 284⟩,
  ⟨6912, 7020, 7776, 7560, 8208, 8100, 295⟩,
  ⟨6912, 7020, 8208, 8100, 8208, 8280, 306⟩,
  ⟨6912, 7020, 8208, 8280, 8352, 8280, 287⟩,
  ⟨6930, 7245, 3900, 3690, 4020, 3810, 297⟩,
  ⟨6930, 7290, 4020, 3780, 4020, 4260, 307⟩,
  ⟨6930, 7380, 4020, 4320, 4320, 4320, 278⟩,
  ⟨6930, 7380, 4320, 4320, 4620, 4320, 279⟩,
  ⟨6930, 7020, 4620, 4560, 4620, 4680, 308⟩,
  ⟨6930, 7020, 4620, 4680, 4680, 4680, 298⟩
]

private def trapTable_chunk_6 : List TrapSpec := [
  ⟨6930, 7020, 4680, 4680, 4740, 4680, 299⟩,
  ⟨6930, 7020, 4740, 4680, 4740, 4800, 309⟩,
  ⟨6930, 7344, 4740, 5016, 4770, 5184, 303⟩,
  ⟨7020, 7200, 540, 720, 1080, 720, 269⟩,
  ⟨7020, 7200, 1080, 720, 1080, 960, 310⟩,
  ⟨7020, 7200, 1080, 960, 1080, 1440, 311⟩,
  ⟨7020, 7200, 1080, 1440, 1620, 1440, 292⟩,
  ⟨7020, 7200, 2700, 2880, 3240, 2880, 293⟩,
  ⟨7020, 7200, 3240, 2880, 3240, 3120, 312⟩,
  ⟨7020, 7344, 3240, 3024, 3240, 3456, 313⟩,
  ⟨7020, 7200, 3240, 3360, 3240, 3600, 314⟩,
  ⟨7020, 7200, 3240, 3600, 3780, 3600, 289⟩,
  ⟨7020, 7380, 4560, 4320, 4680, 4440, 308⟩,
  ⟨7020, 7470, 4680, 4380, 4680, 4680, 315⟩,
  ⟨7020, 7560, 4680, 4680, 4680, 5040, 316⟩,
  ⟨7020, 7470, 4680, 4980, 4800, 5100, 309⟩,
  ⟨7020, 7344, 4860, 5184, 5400, 5184, 294⟩,
  ⟨7020, 7200, 5400, 5280, 5400, 5760, 317⟩,
  ⟨7020, 7200, 5400, 5760, 5940, 5760, 281⟩,
  ⟨7020, 7200, 7020, 7200, 7560, 7200, 284⟩,
  ⟨7020, 7200, 7560, 7200, 7560, 7560, 318⟩,
  ⟨7020, 7560, 7560, 7560, 7560, 7920, 319⟩,
  ⟨7020, 7344, 7560, 7776, 8100, 7776, 295⟩,
  ⟨7020, 7344, 8100, 7776, 8280, 8064, 306⟩,
  ⟨7020, 7560, 8280, 7920, 8280, 8640, 320⟩,
  ⟨7020, 7560, 8280, 8640, 8640, 8640, 288⟩,
  ⟨7200, 7290, 480, 540, 720, 540, 268⟩,
  ⟨7200, 7290, 720, 540, 720, 810, 321⟩,
  ⟨7200, 7344, 720, 864, 960, 864, 310⟩,
  ⟨7200, 7344, 960, 864, 1440, 1296, 311⟩,
  ⟨7200, 7344, 1440, 1296, 1440, 1728, 322⟩,
  ⟨7200, 7560, 1440, 2160, 1920, 2160, 301⟩,
  ⟨7200, 7560, 2400, 2160, 2880, 2160, 302⟩,
  ⟨7200, 7344, 2880, 2592, 2880, 3024, 323⟩,
  ⟨7200, 7344, 2880, 3024, 3120, 3024, 312⟩,
  ⟨7200, 7344, 3360, 3456, 3600, 3456, 314⟩,
  ⟨7200, 7245, 3600, 3555, 3600, 3690, 324⟩,
  ⟨7200, 7245, 3600, 3690, 3720, 3690, 296⟩,
  ⟨7200, 7344, 5280, 5184, 5760, 5616, 317⟩,
  ⟨7200, 7560, 5760, 5400, 5760, 6480, 325⟩,
  ⟨7200, 7560, 5760, 6480, 6240, 6480, 304⟩,
  ⟨7200, 7560, 6720, 6480, 7200, 6480, 305⟩,
  ⟨7200, 7560, 7200, 6480, 7200, 7560, 326⟩,
  ⟨7200, 7560, 7200, 7560, 7560, 7560, 318⟩,
  ⟨7245, 7344, 3555, 3456, 3690, 3624, 324⟩,
  ⟨7245, 7290, 3690, 3660, 3690, 3780, 327⟩,
  ⟨7245, 7290, 3690, 3780, 3810, 3780, 297⟩,
  ⟨7290, 7560, 0, 0, 540, 0, 267⟩,
  ⟨7290, 7560, 540, 0, 540, 720, 328⟩,
  ⟨7290, 7344, 540, 576, 810, 864, 321⟩,
  ⟨7290, 7470, 3660, 3540, 3780, 3660, 327⟩,
  ⟨7290, 7515, 3780, 3630, 3780, 4230, 329⟩,
  ⟨7290, 7380, 3780, 3960, 4260, 4320, 307⟩,
  ⟨7344, 7560, 576, 720, 864, 720, 321⟩,
  ⟨7344, 7560, 864, 720, 864, 1080, 330⟩,
  ⟨7344, 7560, 864, 1080, 1296, 1080, 311⟩,
  ⟨7344, 7560, 1296, 1080, 1296, 1440, 331⟩,
  ⟨7344, 7560, 1296, 1440, 1728, 2160, 322⟩,
  ⟨7344, 7560, 2592, 2160, 3024, 2880, 323⟩,
  ⟨7344, 7560, 3024, 2880, 3024, 3240, 332⟩,
  ⟨7344, 7560, 3024, 3240, 3456, 3240, 313⟩,
  ⟨7344, 7470, 3456, 3330, 3456, 3540, 333⟩,
  ⟨7344, 7470, 3456, 3540, 3624, 3540, 324⟩,
  ⟨7344, 7470, 5016, 5100, 5184, 5100, 303⟩,
  ⟨7344, 7470, 5184, 5100, 5184, 5310, 334⟩,
  ⟨7344, 7560, 5184, 5400, 5616, 5400, 317⟩,
  ⟨7344, 7560, 7776, 7920, 8064, 7920, 306⟩,
  ⟨7380, 7515, 3960, 4230, 4320, 4230, 307⟩,
  ⟨7380, 7515, 4320, 4230, 4320, 4320, 335⟩,
  ⟨7380, 7470, 4320, 4320, 4320, 4380, 336⟩,
  ⟨7380, 7470, 4320, 4380, 4440, 4380, 308⟩,
  ⟨7470, 7560, 3330, 3240, 3540, 3480, 333⟩,
  ⟨7470, 7560, 3540, 3480, 3540, 3600, 337⟩,
  ⟨7470, 7560, 3540, 3600, 3660, 3600, 327⟩,
  ⟨7470, 7560, 4320, 4320, 4380, 4320, 336⟩,
  ⟨7470, 7560, 4380, 4320, 4380, 4440, 338⟩,
  ⟨7470, 7650, 4380, 4500, 4680, 4680, 315⟩,
  ⟨7470, 7560, 4980, 5040, 5100, 5040, 309⟩,
  ⟨7470, 7560, 5100, 5040, 5100, 5160, 339⟩,
  ⟨7470, 7560, 5100, 5160, 5310, 5400, 334⟩,
  ⟨7515, 7560, 3630, 3600, 4230, 4200, 329⟩,
  ⟨7515, 7560, 4230, 4200, 4230, 4320, 340⟩,
  ⟨7515, 7560, 4230, 4320, 4320, 4320, 335⟩,
  ⟨7560, 8100, 0, 0, 0, 360, 341⟩,
  ⟨7560, 8100, 0, 360, 720, 360, 328⟩,
  ⟨7560, 7776, 720, 576, 720, 864, 342⟩,
  ⟨7560, 7776, 720, 864, 1080, 864, 330⟩,
  ⟨7560, 7776, 1080, 864, 1080, 936, 343⟩,
  ⟨7560, 7830, 1080, 900, 1080, 1260, 344⟩,
  ⟨7560, 7920, 1080, 1320, 1080, 1440, 345⟩,
  ⟨7560, 7830, 1080, 1350, 1440, 1620, 331⟩,
  ⟨7560, 7830, 1440, 1620, 2160, 1620, 322⟩,
  ⟨7560, 7920, 2160, 1440, 2160, 1920, 346⟩,
  ⟨7560, 8208, 2160, 1728, 2160, 2160, 347⟩,
  ⟨7560, 8100, 2160, 2160, 2160, 2520, 348⟩,
  ⟨7560, 7830, 2160, 2340, 2160, 2700, 349⟩,
  ⟨7560, 7830, 2160, 2700, 2880, 2700, 323⟩,
  ⟨7560, 7830, 2880, 2700, 3240, 2970, 332⟩,
  ⟨7560, 7704, 3240, 3096, 3240, 3384, 350⟩,
  ⟨7560, 7704, 3240, 3384, 3480, 3384, 333⟩,
  ⟨7560, 7704, 3480, 3384, 3600, 3504, 337⟩,
  ⟨7560, 7776, 3600, 3456, 3600, 3744, 351⟩,
  ⟨7560, 8010, 3600, 3900, 4200, 3900, 329⟩,
  ⟨7560, 8010, 4200, 3900, 4320, 4020, 340⟩,
  ⟨7560, 8100, 4320, 3960, 4320, 4320, 352⟩,
  ⟨7560, 7740, 4320, 4320, 4320, 4680, 353⟩,
  ⟨7560, 7650, 4320, 4500, 4440, 4500, 338⟩,
  ⟨7560, 7740, 4680, 4680, 5040, 4920, 316⟩,
  ⟨7560, 7776, 5040, 4896, 5040, 5184, 354⟩,
  ⟨7560, 7704, 5040, 5136, 5160, 5256, 339⟩,
  ⟨7560, 7704, 5160, 5256, 5400, 5256, 334⟩,
  ⟨7560, 7704, 5400, 5256, 5400, 5544, 355⟩,
  ⟨7560, 7920, 5400, 5760, 6480, 5760, 325⟩,
  ⟨7560, 7920, 6480, 5760, 6480, 6240, 356⟩,
  ⟨7560, 8208, 6480, 6048, 6480, 6480, 357⟩,
  ⟨7560, 8208, 6480, 6480, 6480, 6912, 358⟩,
  ⟨7560, 7920, 6480, 6720, 6480, 7200, 359⟩,
  ⟨7560, 7920, 6480, 7200, 7560, 7200, 326⟩,
  ⟨7560, 7920, 7560, 7200, 7560, 7320, 360⟩,
  ⟨7560, 7830, 7560, 7380, 7560, 7740, 361⟩
]

private def trapTable_chunk_7 : List TrapSpec := [
  ⟨7560, 7776, 7560, 7704, 7560, 7776, 362⟩,
  ⟨7560, 7776, 7560, 7776, 7920, 7776, 319⟩,
  ⟨7560, 7776, 7920, 7776, 7920, 8064, 363⟩,
  ⟨7560, 7830, 7920, 8100, 8640, 8100, 320⟩,
  ⟨7560, 7830, 8640, 8100, 8640, 8640, 364⟩,
  ⟨7650, 7740, 4500, 4680, 4680, 4680, 315⟩,
  ⟨7704, 7920, 3096, 2880, 3384, 3240, 350⟩,
  ⟨7704, 7776, 3384, 3336, 3384, 3456, 365⟩,
  ⟨7704, 7776, 3384, 3456, 3504, 3456, 337⟩,
  ⟨7704, 7776, 5136, 5184, 5256, 5184, 339⟩,
  ⟨7704, 7776, 5256, 5184, 5256, 5304, 366⟩,
  ⟨7704, 7920, 5256, 5400, 5544, 5760, 355⟩,
  ⟨7740, 8100, 4320, 4320, 4680, 4680, 353⟩,
  ⟨7740, 7830, 4680, 4680, 4680, 4860, 367⟩,
  ⟨7740, 7830, 4680, 4860, 4920, 4860, 316⟩,
  ⟨7776, 8100, 576, 360, 864, 540, 342⟩,
  ⟨7776, 7830, 864, 810, 864, 900, 368⟩,
  ⟨7776, 7830, 864, 900, 936, 900, 343⟩,
  ⟨7776, 8055, 3336, 3150, 3456, 3270, 365⟩,
  ⟨7776, 8100, 3456, 3240, 3456, 3780, 369⟩,
  ⟨7776, 8010, 3456, 3690, 3744, 3900, 351⟩,
  ⟨7776, 7830, 4896, 4860, 5184, 5130, 354⟩,
  ⟨7776, 7920, 5184, 5040, 5184, 5280, 370⟩,
  ⟨7776, 8055, 5184, 5370, 5304, 5490, 366⟩,
  ⟨7776, 7830, 7704, 7740, 7776, 7740, 362⟩,
  ⟨7776, 7830, 7776, 7740, 7776, 7830, 371⟩,
  ⟨7776, 7830, 7776, 7830, 8064, 8100, 363⟩,
  ⟨7830, 8208, 810, 432, 900, 648, 368⟩,
  ⟨7830, 8100, 900, 720, 900, 1080, 372⟩,
  ⟨7830, 7965, 900, 990, 1260, 1350, 344⟩,
  ⟨7830, 7920, 1350, 1440, 1620, 1440, 331⟩,
  ⟨7830, 8100, 2340, 2520, 2700, 2520, 349⟩,
  ⟨7830, 7920, 2700, 2640, 2700, 2880, 373⟩,
  ⟨7830, 7920, 2700, 2880, 2970, 2880, 332⟩,
  ⟨7830, 8100, 4680, 4680, 4860, 4680, 367⟩,
  ⟨7830, 7920, 4860, 4800, 4860, 5040, 374⟩,
  ⟨7830, 7920, 4860, 5040, 5130, 5040, 354⟩,
  ⟨7830, 7965, 7380, 7290, 7740, 7650, 361⟩,
  ⟨7830, 7965, 7740, 7650, 7740, 7830, 375⟩,
  ⟨7830, 7920, 7740, 7800, 7830, 7920, 371⟩,
  ⟨7830, 7920, 7830, 7920, 8100, 7920, 363⟩,
  ⟨7830, 7920, 8100, 7920, 8100, 8160, 376⟩,
  ⟨7830, 8640, 8100, 8640, 8640, 8640, 364⟩,
  ⟨7920, 7965, 1320, 1350, 1440, 1350, 345⟩,
  ⟨7920, 7965, 1440, 1350, 1440, 1485, 377⟩,
  ⟨7920, 8208, 1440, 1728, 1920, 1728, 346⟩,
  ⟨7920, 8100, 2640, 2520, 2880, 2700, 373⟩,
  ⟨7920, 8055, 2880, 2745, 2880, 3150, 378⟩,
  ⟨7920, 8055, 2880, 3150, 3240, 3150, 350⟩,
  ⟨7920, 8010, 4800, 4740, 5040, 4950, 374⟩,
  ⟨7920, 8190, 5040, 4770, 5040, 5580, 379⟩,
  ⟨7920, 8100, 5040, 5400, 5280, 5400, 370⟩,
  ⟨7920, 8055, 5400, 5490, 5760, 5490, 355⟩,
  ⟨7920, 8055, 5760, 5490, 5760, 5895, 380⟩,
  ⟨7920, 8208, 5760, 6048, 6240, 6048, 356⟩,
  ⟨7920, 8208, 6720, 6912, 7200, 6912, 359⟩,
  ⟨7920, 7965, 7200, 7155, 7200, 7290, 381⟩,
  ⟨7920, 7965, 7200, 7290, 7320, 7290, 360⟩,
  ⟨7920, 7965, 7800, 7830, 7920, 7830, 371⟩,
  ⟨7920, 7965, 7920, 7830, 7920, 7965, 382⟩,
  ⟨7920, 8640, 7920, 8640, 8160, 8640, 376⟩,
  ⟨7965, 8100, 990, 1080, 1350, 1080, 344⟩,
  ⟨7965, 8100, 1350, 1080, 1350, 1440, 383⟩,
  ⟨7965, 8208, 1350, 1512, 1485, 1728, 377⟩,
  ⟨7965, 8208, 7155, 6912, 7290, 7128, 381⟩,
  ⟨7965, 8100, 7290, 7200, 7290, 7560, 384⟩,
  ⟨7965, 8100, 7290, 7560, 7650, 7560, 361⟩,
  ⟨7965, 8100, 7650, 7560, 7830, 7560, 375⟩,
  ⟨7965, 8100, 7830, 7560, 7830, 7920, 385⟩,
  ⟨7965, 8370, 7830, 8100, 7965, 8370, 382⟩,
  ⟨8010, 8136, 3690, 3816, 3900, 3816, 351⟩,
  ⟨8010, 8100, 3900, 3840, 3900, 3960, 386⟩,
  ⟨8010, 8100, 3900, 3960, 4020, 3960, 340⟩,
  ⟨8010, 8100, 4740, 4680, 4740, 4800, 387⟩,
  ⟨8010, 8136, 4740, 4824, 4950, 4824, 374⟩,
  ⟨8055, 8208, 2745, 2592, 3150, 3048, 378⟩,
  ⟨8055, 8100, 3150, 3120, 3150, 3240, 388⟩,
  ⟨8055, 8100, 3150, 3240, 3270, 3240, 365⟩,
  ⟨8055, 8100, 5370, 5400, 5490, 5400, 366⟩,
  ⟨8055, 8100, 5490, 5400, 5490, 5520, 389⟩,
  ⟨8055, 8190, 5490, 5580, 5895, 6030, 380⟩,
  ⟨8100, 8640, 0, 0, 360, 0, 341⟩,
  ⟨8100, 8208, 360, 288, 360, 432, 390⟩,
  ⟨8100, 8208, 360, 432, 540, 432, 342⟩,
  ⟨8100, 8370, 720, 540, 1080, 540, 372⟩,
  ⟨8100, 8370, 1080, 540, 1080, 1260, 391⟩,
  ⟨8100, 8370, 1080, 1260, 1440, 1620, 383⟩,
  ⟨8100, 8640, 2160, 2160, 2520, 2160, 348⟩,
  ⟨8100, 8208, 2520, 2448, 2520, 2592, 392⟩,
  ⟨8100, 8208, 2520, 2592, 2700, 2592, 373⟩,
  ⟨8100, 8550, 3120, 2820, 3240, 2940, 388⟩,
  ⟨8100, 8325, 3240, 3090, 3240, 3690, 393⟩,
  ⟨8100, 8136, 3240, 3312, 3780, 3816, 369⟩,
  ⟨8100, 8136, 3840, 3816, 3960, 3936, 386⟩,
  ⟨8100, 8208, 3960, 3888, 3960, 4032, 394⟩,
  ⟨8100, 8280, 3960, 4080, 4320, 4320, 352⟩,
  ⟨8100, 8280, 4320, 4320, 4680, 4560, 353⟩,
  ⟨8100, 8280, 4680, 4560, 4680, 4680, 395⟩,
  ⟨8100, 8136, 4680, 4680, 4800, 4824, 387⟩,
  ⟨8100, 8190, 5400, 5580, 5520, 5580, 389⟩,
  ⟨8100, 8370, 7200, 7020, 7560, 7020, 384⟩,
  ⟨8100, 8370, 7560, 7020, 7560, 8100, 396⟩,
  ⟨8100, 8370, 7560, 8100, 7920, 8100, 385⟩,
  ⟨8136, 8325, 3312, 3690, 3816, 3690, 369⟩,
  ⟨8136, 8208, 3816, 3768, 3816, 3888, 397⟩,
  ⟨8136, 8208, 3816, 3888, 3936, 3888, 386⟩,
  ⟨8136, 8280, 4680, 4680, 4824, 4680, 387⟩,
  ⟨8190, 8280, 4770, 4680, 5580, 5640, 379⟩,
  ⟨8190, 8370, 5580, 5700, 5580, 5940, 398⟩,
  ⟨8190, 8208, 5580, 5616, 6030, 6048, 380⟩,
  ⟨8208, 8640, 288, 0, 432, 0, 390⟩,
  ⟨8208, 8370, 432, 270, 432, 540, 399⟩,
  ⟨8208, 8370, 432, 540, 648, 540, 368⟩,
  ⟨8208, 8370, 1512, 1620, 1728, 1620, 377⟩,
  ⟨8208, 8370, 1728, 1620, 1728, 1890, 400⟩,
  ⟨8208, 8640, 1728, 2160, 2160, 2160, 347⟩,
  ⟨8208, 8640, 2448, 2160, 2592, 2160, 392⟩,
  ⟨8208, 8550, 2592, 2250, 2592, 2820, 401⟩,
  ⟨8208, 8550, 2592, 2820, 3048, 2820, 378⟩,
  ⟨8208, 8325, 3768, 3690, 3888, 3810, 397⟩
]

private def trapTable_chunk_8 : List TrapSpec := [
  ⟨8208, 8370, 3888, 3780, 3888, 4050, 402⟩,
  ⟨8208, 8460, 3888, 4140, 4032, 4200, 394⟩,
  ⟨8208, 8370, 5616, 5940, 6048, 5940, 380⟩,
  ⟨8208, 8370, 6048, 5940, 6048, 6210, 403⟩,
  ⟨8208, 8640, 6048, 6480, 6480, 6480, 357⟩,
  ⟨8208, 8640, 6480, 6480, 6912, 6480, 358⟩,
  ⟨8208, 8370, 6912, 6750, 6912, 7020, 404⟩,
  ⟨8208, 8370, 6912, 7020, 7128, 7020, 381⟩,
  ⟨8280, 8460, 4080, 4200, 4320, 4200, 352⟩,
  ⟨8280, 8460, 4320, 4200, 4320, 4320, 405⟩,
  ⟨8280, 8460, 4320, 4320, 4320, 4440, 406⟩,
  ⟨8280, 8424, 4320, 4416, 4320, 4464, 407⟩,
  ⟨8280, 8424, 4320, 4464, 4560, 4464, 353⟩,
  ⟨8280, 8424, 4560, 4464, 4680, 4584, 395⟩,
  ⟨8280, 8496, 4680, 4536, 4680, 4680, 408⟩,
  ⟨8280, 8550, 4680, 4680, 5640, 5820, 379⟩,
  ⟨8325, 8640, 3090, 2880, 3690, 3480, 393⟩,
  ⟨8325, 8370, 3690, 3660, 3690, 3780, 409⟩,
  ⟨8325, 8370, 3690, 3780, 3810, 3780, 397⟩,
  ⟨8370, 8640, 270, 0, 540, 0, 399⟩,
  ⟨8370, 8640, 540, 0, 540, 720, 410⟩,
  ⟨8370, 8640, 540, 720, 1260, 1440, 391⟩,
  ⟨8370, 8640, 1260, 1440, 1620, 1440, 383⟩,
  ⟨8370, 8640, 1620, 1440, 1620, 1800, 411⟩,
  ⟨8370, 8640, 1620, 1800, 1890, 2160, 400⟩,
  ⟨8370, 9090, 3660, 3180, 3780, 3300, 409⟩,
  ⟨8370, 8550, 3780, 3660, 3780, 4140, 412⟩,
  ⟨8370, 8496, 3780, 4032, 4050, 4176, 402⟩,
  ⟨8370, 8550, 5700, 5820, 5940, 5820, 398⟩,
  ⟨8370, 8550, 5940, 5820, 5940, 6300, 413⟩,
  ⟨8370, 8640, 5940, 6480, 6210, 6480, 403⟩,
  ⟨8370, 8640, 6750, 6480, 7020, 6480, 404⟩,
  ⟨8370, 8640, 7020, 6480, 7020, 6840, 414⟩,
  ⟨8370, 8640, 7020, 6840, 7020, 7200, 415⟩,
  ⟨8370, 8775, 7020, 7290, 8100, 8370, 396⟩,
  ⟨8370, 8640, 8100, 8280, 8100, 8640, 416⟩,
  ⟨8370, 8640, 8100, 8640, 8370, 8640, 382⟩,
  ⟨8424, 8460, 4416, 4440, 4464, 4440, 407⟩,
  ⟨8424, 8460, 4464, 4440, 4464, 4500, 417⟩,
  ⟨8424, 8496, 4464, 4536, 4584, 4536, 395⟩,
  ⟨8460, 8496, 4140, 4176, 4200, 4176, 394⟩,
  ⟨8460, 8496, 4200, 4176, 4200, 4224, 418⟩,
  ⟨8460, 8640, 4200, 4320, 4320, 4320, 405⟩,
  ⟨8460, 8640, 4320, 4320, 4440, 4320, 406⟩,
  ⟨8460, 8550, 4440, 4380, 4440, 4500, 419⟩,
  ⟨8460, 8496, 4440, 4464, 4500, 4536, 417⟩,
  ⟨8496, 8550, 4032, 4140, 4176, 4140, 402⟩,
  ⟨8496, 8550, 4176, 4140, 4176, 4230, 420⟩,
  ⟨8496, 8640, 4176, 4320, 4224, 4320, 418⟩,
  ⟨8496, 8550, 4464, 4500, 4536, 4500, 417⟩,
  ⟨8496, 8550, 4536, 4500, 4536, 4590, 421⟩,
  ⟨8496, 8640, 4536, 4680, 4680, 4680, 408⟩,
  ⟨8550, 8640, 2250, 2160, 2820, 2760, 401⟩,
  ⟨8550, 8640, 2820, 2760, 2820, 2880, 422⟩,
  ⟨8550, 8640, 2820, 2880, 2940, 2880, 388⟩,
  ⟨8550, 8820, 3660, 3480, 4140, 3960, 412⟩,
  ⟨8550, 8640, 4140, 4080, 4140, 4320, 423⟩,
  ⟨8550, 8640, 4140, 4320, 4230, 4320, 420⟩,
  ⟨8550, 8640, 4380, 4320, 4500, 4320, 419⟩,
  ⟨8550, 8640, 4500, 4320, 4500, 4440, 424⟩,
  ⟨8550, 8685, 4500, 4410, 4500, 4590, 425⟩,
  ⟨8550, 8640, 4500, 4560, 4590, 4680, 421⟩,
  ⟨8550, 8640, 4680, 4680, 5820, 5760, 379⟩,
  ⟨8550, 8640, 5820, 5760, 5820, 5880, 426⟩,
  ⟨8550, 8640, 5820, 5880, 6300, 6480, 413⟩,
  ⟨8640, 9180, 0, 0, 0, 360, 427⟩,
  ⟨8640, 8856, 0, 144, 0, 216, 428⟩,
  ⟨8640, 9180, 0, 540, 0, 1080, 429⟩,
  ⟨8640, 9180, 0, 1080, 720, 1080, 410⟩,
  ⟨8640, 9180, 720, 1080, 1440, 1080, 391⟩,
  ⟨8640, 8910, 1440, 1260, 1440, 1620, 430⟩,
  ⟨8640, 8775, 1440, 1530, 1800, 1890, 411⟩,
  ⟨8640, 8775, 1800, 1890, 2160, 1890, 400⟩,
  ⟨8640, 8775, 2160, 1890, 2160, 2025, 431⟩,
  ⟨8640, 8856, 2160, 1944, 2160, 2376, 432⟩,
  ⟨8640, 9135, 2160, 2655, 2160, 3150, 433⟩,
  ⟨8640, 8865, 2160, 2610, 2760, 2610, 401⟩,
  ⟨8640, 8865, 2760, 2610, 2880, 2730, 422⟩,
  ⟨8640, 8910, 2880, 2700, 2880, 3060, 434⟩,
  ⟨8640, 9090, 2880, 3180, 3480, 3180, 393⟩,
  ⟨8640, 8820, 4080, 3960, 4320, 3960, 423⟩,
  ⟨8640, 8820, 4320, 3960, 4320, 4140, 435⟩,
  ⟨8640, 8820, 4320, 4140, 4320, 4320, 436⟩,
  ⟨8640, 8712, 4320, 4320, 4320, 4392, 437⟩,
  ⟨8640, 8685, 4320, 4365, 4320, 4410, 438⟩,
  ⟨8640, 8685, 4320, 4410, 4440, 4410, 424⟩,
  ⟨8640, 8730, 4560, 4620, 4680, 4620, 421⟩,
  ⟨8640, 8730, 4680, 4620, 4680, 4740, 439⟩,
  ⟨8640, 8910, 4680, 4860, 5760, 5580, 379⟩,
  ⟨8640, 9072, 5760, 5472, 5760, 6048, 440⟩,
  ⟨8640, 9000, 5760, 6000, 5880, 6120, 426⟩,
  ⟨8640, 9000, 5880, 6120, 6480, 6120, 413⟩,
  ⟨8640, 9072, 6480, 6048, 6480, 6192, 441⟩,
  ⟨8640, 8910, 6480, 6300, 6480, 6660, 442⟩,
  ⟨8640, 8856, 6480, 6624, 6480, 6696, 443⟩,
  ⟨8640, 8856, 6480, 6696, 6840, 6696, 414⟩,
  ⟨8640, 8856, 6840, 6696, 7200, 7056, 415⟩,
  ⟨8640, 9072, 7200, 6912, 7200, 7488, 444⟩,
  ⟨8640, 8775, 8280, 8370, 8640, 8370, 416⟩,
  ⟨8640, 8775, 8640, 8370, 8640, 8505, 445⟩,
  ⟨8640, 8856, 8640, 8424, 8640, 8496, 446⟩,
  ⟨8640, 8910, 8640, 8460, 8640, 8640, 447⟩,
  ⟨8685, 8712, 4365, 4392, 4410, 4392, 438⟩,
  ⟨8685, 8712, 4410, 4392, 4410, 4464, 448⟩,
  ⟨8685, 8730, 4410, 4500, 4590, 4620, 425⟩,
  ⟨8712, 8820, 4320, 4320, 4392, 4320, 437⟩,
  ⟨8712, 8820, 4392, 4320, 4392, 4500, 449⟩,
  ⟨8712, 8775, 4392, 4455, 4464, 4590, 448⟩,
  ⟨8730, 8775, 4500, 4590, 4620, 4590, 425⟩,
  ⟨8730, 8775, 4620, 4590, 4620, 4650, 379⟩,
  ⟨8730, 8820, 4620, 4680, 4740, 4800, 439⟩,
  ⟨8775, 8910, 1530, 1620, 1890, 1620, 411⟩,
  ⟨8775, 8856, 1890, 1728, 1890, 1944, 450⟩,
  ⟨8775, 8856, 1890, 1944, 2025, 1944, 431⟩,
  ⟨8775, 8856, 4455, 4536, 4590, 4536, 448⟩,
  ⟨8775, 8820, 4590, 4560, 4590, 4680, 451⟩,
  ⟨8775, 8820, 4590, 4680, 4650, 4680, 379⟩,
  ⟨8775, 9180, 7290, 7560, 8370, 7560, 396⟩,
  ⟨8775, 8856, 8370, 8208, 8370, 8424, 452⟩,
  ⟨8775, 8856, 8370, 8424, 8505, 8424, 445⟩
]

private def trapTable_chunk_9 : List TrapSpec := [
  ⟨8820, 9180, 3480, 3240, 3960, 3240, 412⟩,
  ⟨8820, 9180, 3960, 3240, 3960, 3720, 453⟩,
  ⟨8820, 9360, 3960, 3600, 4140, 3600, 435⟩,
  ⟨8820, 9360, 4140, 3600, 4320, 3960, 436⟩,
  ⟨8820, 9180, 4320, 4080, 4320, 4320, 454⟩,
  ⟨8820, 8856, 4320, 4320, 4500, 4536, 449⟩,
  ⟨8820, 8856, 4560, 4536, 4680, 4704, 451⟩,
  ⟨8820, 8910, 4680, 4740, 4680, 4860, 455⟩,
  ⟨8820, 8910, 4680, 4860, 4800, 4860, 439⟩,
  ⟨8856, 8910, 144, 180, 216, 180, 428⟩,
  ⟨8856, 8910, 216, 180, 216, 270, 456⟩,
  ⟨8856, 8910, 1728, 1620, 1944, 1890, 450⟩,
  ⟨8856, 9072, 1944, 1728, 1944, 2088, 457⟩,
  ⟨8856, 9000, 1944, 2040, 2376, 2520, 432⟩,
  ⟨8856, 9180, 4320, 4320, 4536, 4320, 449⟩,
  ⟨8856, 9180, 4536, 4320, 4536, 4860, 458⟩,
  ⟨8856, 9360, 4536, 5040, 4704, 5040, 451⟩,
  ⟨8856, 8910, 6624, 6660, 6696, 6660, 443⟩,
  ⟨8856, 8910, 6696, 6660, 6696, 6750, 459⟩,
  ⟨8856, 9072, 6696, 6912, 7056, 6912, 415⟩,
  ⟨8856, 9180, 8208, 7560, 8424, 8100, 452⟩,
  ⟨8856, 8910, 8424, 8370, 8424, 8460, 460⟩,
  ⟨8856, 8910, 8424, 8460, 8496, 8460, 446⟩,
  ⟨8865, 8910, 2610, 2700, 2730, 2700, 422⟩,
  ⟨8910, 9360, 180, 480, 270, 720, 456⟩,
  ⟨8910, 9180, 1260, 1080, 1620, 1080, 430⟩,
  ⟨8910, 9072, 1620, 1296, 1620, 1728, 461⟩,
  ⟨8910, 9072, 1620, 1728, 1890, 1728, 450⟩,
  ⟨8910, 9090, 2700, 3060, 3060, 3180, 434⟩,
  ⟨8910, 9360, 4740, 5040, 4860, 5160, 455⟩,
  ⟨8910, 9090, 4860, 4980, 4860, 5220, 451⟩,
  ⟨8910, 9180, 4860, 5400, 5580, 5400, 379⟩,
  ⟨8910, 9180, 6300, 6120, 6660, 6480, 442⟩,
  ⟨8910, 9180, 6660, 6480, 6660, 6840, 462⟩,
  ⟨8910, 9072, 6660, 6768, 6750, 6912, 459⟩,
  ⟨8910, 9504, 8370, 7776, 8460, 8064, 460⟩,
  ⟨8910, 9180, 8460, 8280, 8460, 8640, 463⟩,
  ⟨8910, 9180, 8460, 8640, 8640, 8640, 447⟩,
  ⟨9000, 9360, 2040, 2280, 2520, 2280, 432⟩,
  ⟨9000, 9072, 2520, 2472, 2520, 2592, 464⟩,
  ⟨9000, 9072, 6000, 6048, 6120, 6048, 426⟩,
  ⟨9072, 9180, 1296, 1080, 1728, 1620, 461⟩,
  ⟨9072, 9360, 1728, 1440, 1728, 1920, 465⟩,
  ⟨9072, 9360, 1728, 1920, 2088, 2280, 457⟩,
  ⟨9072, 9360, 2472, 2280, 2592, 2400, 464⟩,
  ⟨9072, 9360, 2592, 2400, 2592, 2880, 466⟩,
  ⟨9072, 9090, 5472, 5460, 6048, 6030, 440⟩,
  ⟨9072, 9180, 6048, 5940, 6048, 6120, 467⟩,
  ⟨9072, 9180, 6048, 6120, 6192, 6120, 441⟩,
  ⟨9072, 9180, 6768, 6840, 6912, 6840, 459⟩,
  ⟨9072, 9180, 6912, 6840, 6912, 7020, 468⟩,
  ⟨9072, 9180, 6912, 7020, 7488, 7560, 444⟩,
  ⟨9090, 9135, 3060, 3150, 3180, 3150, 434⟩,
  ⟨9090, 9135, 3180, 3150, 3180, 3210, 469⟩,
  ⟨9090, 9180, 3180, 3240, 3300, 3240, 409⟩,
  ⟨9090, 9270, 4980, 5100, 5220, 5340, 451⟩,
  ⟨9090, 9180, 5220, 5280, 5220, 5400, 470⟩,
  ⟨9090, 9180, 5460, 5400, 5460, 5520, 471⟩,
  ⟨9090, 9270, 5460, 5580, 6030, 5850, 440⟩,
  ⟨9135, 9270, 2655, 2790, 3150, 3060, 472⟩,
  ⟨9135, 9180, 3150, 3120, 3150, 3240, 473⟩,
  ⟨9135, 9180, 3150, 3240, 3210, 3240, 469⟩,
  ⟨9180, 9585, 0, 0, 0, 270, 474⟩,
  ⟨9180, 9450, 0, 180, 360, 540, 427⟩,
  ⟨9180, 9360, 540, 720, 1080, 720, 429⟩,
  ⟨9180, 9360, 1080, 720, 1080, 960, 475⟩,
  ⟨9180, 9360, 1080, 960, 1080, 1440, 476⟩,
  ⟨9180, 9360, 1080, 1440, 1620, 1440, 461⟩,
  ⟨9180, 9270, 3120, 3060, 3240, 3060, 473⟩,
  ⟨9180, 9270, 3240, 3060, 3240, 3180, 477⟩,
  ⟨9180, 9504, 3240, 3024, 3240, 3456, 478⟩,
  ⟨9180, 9360, 3240, 3360, 3240, 3600, 479⟩,
  ⟨9180, 9360, 3240, 3600, 3720, 3600, 453⟩,
  ⟨9180, 9495, 4080, 3870, 4320, 4110, 454⟩,
  ⟨9180, 9585, 4320, 4050, 4320, 4320, 480⟩,
  ⟨9180, 9360, 4320, 4320, 4860, 5040, 458⟩,
  ⟨9180, 9270, 5280, 5340, 5400, 5340, 470⟩,
  ⟨9180, 9270, 5400, 5340, 5400, 5580, 481⟩,
  ⟨9180, 9270, 5400, 5580, 5520, 5580, 471⟩,
  ⟨9180, 9360, 5940, 5760, 6120, 6000, 467⟩,
  ⟨9180, 9450, 6120, 5940, 6120, 6300, 482⟩,
  ⟨9180, 9450, 6120, 6300, 6480, 6300, 442⟩,
  ⟨9180, 9450, 6480, 6300, 6840, 6660, 462⟩,
  ⟨9180, 9450, 6840, 6660, 6840, 7020, 483⟩,
  ⟨9180, 9360, 6840, 6960, 7020, 7200, 468⟩,
  ⟨9180, 9360, 7020, 7200, 7560, 7200, 444⟩,
  ⟨9180, 9360, 7560, 7200, 7560, 7680, 484⟩,
  ⟨9180, 9504, 7560, 7776, 8100, 7776, 452⟩,
  ⟨9180, 9720, 8280, 7920, 8640, 8640, 463⟩,
  ⟨9270, 9360, 2790, 2880, 3060, 2880, 472⟩,
  ⟨9270, 9360, 3060, 2880, 3060, 3000, 485⟩,
  ⟨9270, 9432, 3060, 2952, 3180, 3072, 477⟩,
  ⟨9270, 9450, 5100, 5220, 5340, 5220, 451⟩,
  ⟨9270, 9450, 5340, 5220, 5340, 5460, 486⟩,
  ⟨9270, 9432, 5340, 5448, 5580, 5688, 481⟩,
  ⟨9270, 9360, 5580, 5640, 5580, 5760, 487⟩,
  ⟨9270, 9360, 5580, 5760, 5850, 5760, 440⟩,
  ⟨9360, 9450, 480, 540, 720, 540, 456⟩,
  ⟨9360, 9450, 720, 540, 720, 810, 488⟩,
  ⟨9360, 9504, 720, 864, 960, 864, 475⟩,
  ⟨9360, 9504, 960, 864, 1440, 1296, 476⟩,
  ⟨9360, 9504, 1440, 1296, 1440, 1728, 489⟩,
  ⟨9360, 9630, 1440, 1980, 1920, 2100, 465⟩,
  ⟨9360, 9630, 1920, 2100, 2280, 2100, 457⟩,
  ⟨9360, 9450, 2280, 2220, 2280, 2340, 490⟩,
  ⟨9360, 9450, 2280, 2340, 2400, 2340, 464⟩,
  ⟨9360, 9450, 2400, 2340, 2880, 2700, 466⟩,
  ⟨9360, 9432, 2880, 2736, 2880, 2952, 491⟩,
  ⟨9360, 9432, 2880, 2952, 3000, 2952, 485⟩,
  ⟨9360, 9504, 3360, 3456, 3600, 3456, 479⟩,
  ⟨9360, 9504, 3600, 3456, 3600, 3504, 492⟩,
  ⟨9360, 9540, 3600, 3480, 3600, 3960, 493⟩,
  ⟨9360, 9495, 3600, 3870, 3960, 3870, 436⟩,
  ⟨9360, 9540, 4320, 4320, 5040, 5160, 458⟩,
  ⟨9360, 9504, 5040, 5136, 5040, 5184, 494⟩,
  ⟨9360, 9450, 5040, 5130, 5160, 5220, 455⟩,
  ⟨9360, 9432, 5640, 5688, 5760, 5688, 487⟩,
  ⟨9360, 9432, 5760, 5688, 5760, 5904, 495⟩,
  ⟨9360, 9450, 5760, 5940, 6000, 5940, 467⟩,
  ⟨9360, 9450, 6960, 7020, 7200, 7020, 468⟩
]

private def trapTable_chunk_10 : List TrapSpec := [
  ⟨9360, 9450, 7200, 7020, 7200, 7290, 496⟩,
  ⟨9360, 9504, 7200, 7344, 7680, 7776, 484⟩,
  ⟨9432, 9720, 2736, 2160, 2952, 2760, 491⟩,
  ⟨9432, 9504, 2952, 2904, 2952, 3024, 497⟩,
  ⟨9432, 9504, 2952, 3024, 3072, 3024, 477⟩,
  ⟨9432, 9576, 5448, 5544, 5688, 5544, 481⟩,
  ⟨9432, 9576, 5688, 5544, 5688, 5784, 498⟩,
  ⟨9432, 9450, 5688, 5700, 5904, 5940, 495⟩,
  ⟨9450, 9585, 180, 270, 540, 270, 427⟩,
  ⟨9450, 9585, 540, 270, 540, 630, 499⟩,
  ⟨9450, 9504, 540, 576, 810, 864, 488⟩,
  ⟨9450, 9630, 2220, 2100, 2340, 2220, 490⟩,
  ⟨9450, 9585, 2340, 2250, 2340, 2430, 500⟩,
  ⟨9450, 9585, 2340, 2430, 2700, 2430, 466⟩,
  ⟨9450, 9504, 5130, 5184, 5220, 5184, 455⟩,
  ⟨9450, 9504, 5220, 5184, 5220, 5256, 501⟩,
  ⟨9450, 9576, 5220, 5304, 5460, 5544, 486⟩,
  ⟨9450, 9630, 5700, 5820, 5940, 5820, 495⟩,
  ⟨9450, 9585, 5940, 5850, 5940, 6210, 502⟩,
  ⟨9450, 9585, 5940, 6210, 6300, 6210, 482⟩,
  ⟨9450, 9585, 6300, 6210, 6300, 6390, 503⟩,
  ⟨9450, 9720, 6300, 6480, 6660, 6480, 462⟩,
  ⟨9450, 9720, 6660, 6480, 7020, 6480, 483⟩,
  ⟨9450, 9675, 7020, 6570, 7020, 7170, 504⟩,
  ⟨9450, 9720, 7020, 7200, 7290, 7560, 496⟩,
  ⟨9495, 9585, 3870, 4050, 4110, 4050, 454⟩,
  ⟨9504, 9720, 576, 720, 864, 720, 488⟩,
  ⟨9504, 9720, 864, 720, 864, 1080, 505⟩,
  ⟨9504, 9720, 864, 1080, 1296, 1080, 476⟩,
  ⟨9504, 9720, 1296, 1080, 1296, 1440, 506⟩,
  ⟨9504, 9675, 1296, 1410, 1728, 2070, 489⟩,
  ⟨9504, 9945, 2904, 2610, 3024, 2730, 497⟩,
  ⟨9504, 9720, 3024, 2880, 3024, 3240, 507⟩,
  ⟨9504, 9720, 3024, 3240, 3456, 3240, 478⟩,
  ⟨9504, 9540, 3456, 3420, 3456, 3480, 508⟩,
  ⟨9504, 9540, 3456, 3480, 3504, 3480, 492⟩,
  ⟨9504, 9540, 5136, 5160, 5184, 5160, 494⟩,
  ⟨9504, 9540, 5184, 5160, 5184, 5220, 509⟩,
  ⟨9504, 9720, 5184, 5400, 5256, 5400, 501⟩,
  ⟨9504, 9720, 7344, 7560, 7776, 7560, 484⟩,
  ⟨9504, 9720, 7776, 7560, 7776, 7920, 510⟩,
  ⟨9504, 9720, 7776, 7920, 8064, 7920, 460⟩,
  ⟨9540, 9720, 3420, 3240, 3480, 3360, 508⟩,
  ⟨9540, 9792, 3480, 3312, 3480, 3648, 511⟩,
  ⟨9540, 9585, 3480, 3510, 3960, 4050, 493⟩,
  ⟨9540, 9720, 4320, 4320, 5160, 5040, 458⟩,
  ⟨9540, 9792, 5160, 4992, 5160, 5328, 512⟩,
  ⟨9540, 9720, 5160, 5280, 5220, 5400, 509⟩,
  ⟨9576, 9720, 5304, 5400, 5544, 5400, 486⟩,
  ⟨9576, 9720, 5544, 5400, 5544, 5640, 513⟩,
  ⟨9576, 9630, 5544, 5580, 5784, 5820, 498⟩,
  ⟨9585, 9720, 0, 0, 270, 0, 474⟩,
  ⟨9585, 9720, 270, 0, 270, 360, 514⟩,
  ⟨9585, 9720, 270, 360, 630, 720, 499⟩,
  ⟨9585, 9720, 2250, 2160, 2430, 2160, 500⟩,
  ⟨9585, 9990, 3510, 3780, 4050, 3780, 493⟩,
  ⟨9585, 9720, 4050, 3960, 4050, 4320, 492⟩,
  ⟨9585, 9720, 4050, 4320, 4320, 4320, 480⟩,
  ⟨9585, 9630, 5850, 5820, 6210, 6180, 502⟩,
  ⟨9585, 9720, 6210, 6120, 6210, 6480, 515⟩,
  ⟨9585, 9720, 6210, 6480, 6390, 6480, 503⟩,
  ⟨9630, 9675, 1980, 2070, 2100, 2070, 465⟩,
  ⟨9630, 9675, 2100, 2070, 2100, 2130, 516⟩,
  ⟨9630, 9720, 2100, 2160, 2220, 2160, 490⟩,
  ⟨9630, 9810, 5580, 5700, 5820, 5700, 498⟩,
  ⟨9630, 9810, 5820, 5700, 5820, 5940, 517⟩,
  ⟨9630, 9900, 5820, 6000, 6180, 6000, 502⟩,
  ⟨9675, 9810, 1410, 1500, 2070, 1980, 489⟩,
  ⟨9675, 9720, 2070, 2040, 2070, 2160, 518⟩,
  ⟨9675, 9720, 2070, 2160, 2130, 2160, 516⟩,
  ⟨9675, 9720, 6570, 6480, 6570, 6600, 519⟩,
  ⟨9675, 9810, 6570, 6660, 7170, 7260, 504⟩,
  ⟨9720, 9990, 0, 0, 360, 540, 514⟩,
  ⟨9720, 9990, 360, 540, 720, 540, 499⟩,
  ⟨9720, 9936, 720, 576, 720, 864, 520⟩,
  ⟨9720, 9936, 720, 864, 1080, 864, 505⟩,
  ⟨9720, 9936, 1080, 864, 1080, 1296, 521⟩,
  ⟨9720, 9990, 1080, 1350, 1440, 1620, 506⟩,
  ⟨9720, 9810, 2040, 1980, 2160, 1980, 518⟩,
  ⟨9720, 9810, 2160, 1980, 2160, 2100, 522⟩,
  ⟨9720, 9945, 2160, 2010, 2160, 2610, 523⟩,
  ⟨9720, 9945, 2160, 2610, 2760, 2610, 491⟩,
  ⟨9720, 9990, 2880, 2700, 3240, 2970, 507⟩,
  ⟨9720, 9792, 3240, 3168, 3240, 3312, 524⟩,
  ⟨9720, 9792, 3240, 3312, 3360, 3312, 508⟩,
  ⟨9720, 9990, 3960, 3780, 4320, 4320, 492⟩,
  ⟨9720, 9990, 4320, 4320, 4320, 4860, 525⟩,
  ⟨9720, 9990, 4320, 4860, 5040, 4860, 458⟩,
  ⟨9720, 9792, 5280, 5328, 5400, 5328, 509⟩,
  ⟨9720, 9936, 5400, 5184, 5400, 5616, 526⟩,
  ⟨9720, 9810, 5400, 5490, 5640, 5700, 513⟩,
  ⟨9720, 9900, 6120, 6000, 6480, 6120, 515⟩,
  ⟨9720, 9945, 6480, 6030, 6480, 6330, 527⟩,
  ⟨9720, 10170, 6480, 6180, 6480, 6780, 528⟩,
  ⟨9720, 9810, 6480, 6540, 6480, 6660, 529⟩,
  ⟨9720, 9810, 6480, 6660, 6600, 6660, 519⟩,
  ⟨9720, 9936, 7200, 7344, 7560, 7344, 496⟩,
  ⟨9720, 9936, 7560, 7344, 7560, 7776, 530⟩,
  ⟨9720, 9936, 7560, 7776, 7920, 7776, 510⟩,
  ⟨9720, 9936, 7920, 7776, 7920, 8064, 531⟩,
  ⟨9720, 9990, 7920, 8100, 8640, 8100, 463⟩,
  ⟨9720, 9990, 8640, 8100, 8640, 8640, 532⟩,
  ⟨9792, 10080, 3168, 2880, 3312, 3120, 524⟩,
  ⟨9792, 10008, 3312, 3168, 3312, 3528, 533⟩,
  ⟨9792, 9990, 3312, 3510, 3648, 3780, 511⟩,
  ⟨9792, 9990, 4992, 4860, 5328, 5130, 512⟩,
  ⟨9810, 9990, 1500, 1620, 1980, 1620, 489⟩,
  ⟨9810, 10080, 1980, 1440, 1980, 1800, 534⟩,
  ⟨9810, 10296, 1980, 1656, 2100, 1776, 522⟩,
  ⟨9810, 9936, 5490, 5616, 5700, 5616, 513⟩,
  ⟨9810, 9936, 5700, 5616, 5700, 5784, 535⟩,
  ⟨9810, 9900, 5700, 5760, 5940, 6000, 517⟩,
  ⟨9810, 10296, 6540, 6864, 6660, 6984, 529⟩,
  ⟨9810, 10080, 6660, 6840, 6660, 7200, 536⟩,
  ⟨9810, 9936, 6660, 6912, 7260, 7344, 504⟩,
  ⟨9900, 9990, 5760, 5820, 6000, 5940, 517⟩,
  ⟨9900, 9945, 6000, 5970, 6000, 6030, 537⟩,
  ⟨9900, 9945, 6000, 6030, 6120, 6030, 515⟩,
  ⟨9936, 9990, 576, 540, 864, 810, 520⟩,
  ⟨9936, 10152, 864, 648, 864, 1008, 538⟩
]

private def trapTable_chunk_11 : List TrapSpec := [
  ⟨9936, 10080, 864, 960, 1296, 1440, 521⟩,
  ⟨9936, 10080, 5184, 5040, 5616, 5520, 526⟩,
  ⟨9936, 10080, 5616, 5520, 5616, 5760, 539⟩,
  ⟨9936, 10035, 5616, 5715, 5784, 5850, 535⟩,
  ⟨9936, 10080, 6912, 7200, 7344, 7200, 504⟩,
  ⟨9936, 10080, 7344, 7200, 7344, 7440, 540⟩,
  ⟨9936, 10260, 7344, 7560, 7776, 7560, 530⟩,
  ⟨9936, 10080, 7776, 7680, 7776, 7920, 541⟩,
  ⟨9936, 9990, 7776, 7830, 8064, 8100, 531⟩,
  ⟨9945, 10368, 2010, 1728, 2610, 2328, 523⟩,
  ⟨9945, 9990, 2610, 2580, 2610, 2700, 542⟩,
  ⟨9945, 9990, 2610, 2700, 2730, 2700, 497⟩,
  ⟨9945, 9990, 5970, 5940, 6030, 5940, 537⟩,
  ⟨9945, 9990, 6030, 5940, 6030, 6060, 543⟩,
  ⟨9945, 10170, 6030, 6180, 6330, 6180, 527⟩,
  ⟨9990, 10800, 0, 0, 540, 0, 514⟩,
  ⟨9990, 10152, 540, 432, 540, 648, 544⟩,
  ⟨9990, 10152, 540, 648, 810, 648, 520⟩,
  ⟨9990, 10080, 1350, 1440, 1620, 1440, 506⟩,
  ⟨9990, 10728, 2580, 2088, 2700, 2208, 542⟩,
  ⟨9990, 10080, 2700, 2640, 2700, 2880, 545⟩,
  ⟨9990, 10080, 2700, 2880, 2970, 2880, 507⟩,
  ⟨9990, 10152, 3510, 3672, 3780, 3672, 511⟩,
  ⟨9990, 10152, 3780, 3672, 3780, 3888, 508⟩,
  ⟨9990, 10800, 3780, 4320, 4320, 4320, 492⟩,
  ⟨9990, 10800, 4320, 4320, 4860, 4320, 525⟩,
  ⟨9990, 10080, 4860, 4800, 4860, 5040, 546⟩,
  ⟨9990, 10080, 4860, 5040, 5130, 5040, 512⟩,
  ⟨9990, 10035, 5820, 5850, 5940, 5850, 517⟩,
  ⟨9990, 10035, 5940, 5850, 5940, 5910, 547⟩,
  ⟨9990, 10080, 5940, 5880, 6060, 6120, 543⟩,
  ⟨9990, 10080, 7830, 7920, 8100, 7920, 531⟩,
  ⟨9990, 10080, 8100, 7920, 8100, 8040, 548⟩,
  ⟨9990, 10152, 8100, 7992, 8100, 8208, 549⟩,
  ⟨9990, 10800, 8100, 8640, 8640, 8640, 532⟩,
  ⟨10008, 10170, 3168, 3060, 3528, 3420, 533⟩,
  ⟨10008, 10152, 3528, 3432, 3528, 3672, 550⟩,
  ⟨10035, 10080, 5715, 5760, 5850, 5760, 535⟩,
  ⟨10035, 10080, 5850, 5760, 5850, 5880, 551⟩,
  ⟨10035, 10080, 5850, 5880, 5910, 5880, 547⟩,
  ⟨10080, 10260, 960, 1080, 1440, 1080, 521⟩,
  ⟨10080, 10260, 1440, 1080, 1440, 1620, 552⟩,
  ⟨10080, 10296, 1440, 1656, 1800, 1656, 534⟩,
  ⟨10080, 10800, 2640, 2160, 2880, 2160, 545⟩,
  ⟨10080, 10152, 2880, 2808, 2880, 3024, 553⟩,
  ⟨10080, 10170, 2880, 3060, 3120, 3060, 524⟩,
  ⟨10080, 10800, 4800, 4320, 5040, 4320, 546⟩,
  ⟨10080, 10260, 5040, 4860, 5040, 5400, 554⟩,
  ⟨10080, 10260, 5040, 5400, 5520, 5400, 526⟩,
  ⟨10080, 10260, 5520, 5400, 5760, 5400, 539⟩,
  ⟨10080, 10125, 5760, 5670, 5760, 5805, 555⟩,
  ⟨10080, 10152, 5760, 5832, 5880, 5832, 551⟩,
  ⟨10080, 10152, 5880, 5832, 5880, 5928, 556⟩,
  ⟨10080, 10170, 5880, 5940, 6120, 6180, 543⟩,
  ⟨10080, 10296, 6840, 6984, 7200, 6984, 536⟩,
  ⟨10080, 10260, 7200, 7020, 7200, 7560, 557⟩,
  ⟨10080, 10260, 7200, 7560, 7440, 7560, 540⟩,
  ⟨10080, 10260, 7680, 7560, 7920, 7560, 541⟩,
  ⟨10080, 10152, 7920, 7776, 7920, 7992, 558⟩,
  ⟨10080, 10152, 7920, 7992, 8040, 7992, 548⟩,
  ⟨10125, 10170, 5670, 5580, 5670, 5700, 559⟩,
  ⟨10125, 10152, 5670, 5688, 5805, 5832, 555⟩,
  ⟨10152, 10800, 432, 0, 648, 0, 544⟩,
  ⟨10152, 10395, 648, 405, 648, 810, 560⟩,
  ⟨10152, 10260, 648, 720, 1008, 1080, 538⟩,
  ⟨10152, 10350, 2808, 2610, 2808, 2940, 561⟩,
  ⟨10152, 10170, 2808, 2820, 3024, 3060, 553⟩,
  ⟨10152, 10305, 3432, 3330, 3672, 3570, 550⟩,
  ⟨10152, 10395, 3672, 3510, 3672, 3915, 562⟩,
  ⟨10152, 10800, 3672, 4320, 3888, 4320, 508⟩,
  ⟨10152, 10260, 5688, 5760, 5832, 5760, 555⟩,
  ⟨10152, 10260, 5832, 5760, 5832, 5940, 563⟩,
  ⟨10152, 10350, 5832, 6030, 5928, 6060, 556⟩,
  ⟨10152, 10260, 7776, 7560, 7992, 7920, 558⟩,
  ⟨10152, 10395, 7992, 7830, 7992, 8235, 564⟩,
  ⟨10152, 10800, 7992, 8640, 8208, 8640, 549⟩,
  ⟨10170, 10350, 2820, 2940, 3060, 2940, 553⟩,
  ⟨10170, 10305, 3060, 2970, 3060, 3330, 565⟩,
  ⟨10170, 10305, 3060, 3330, 3420, 3330, 533⟩,
  ⟨10170, 10260, 5580, 5400, 5580, 5640, 555⟩,
  ⟨10170, 10260, 5580, 5640, 5700, 5760, 559⟩,
  ⟨10170, 10350, 5940, 6060, 6180, 6060, 543⟩,
  ⟨10170, 10350, 6180, 6060, 6180, 6300, 566⟩,
  ⟨10170, 10368, 6180, 6312, 6780, 6912, 528⟩,
  ⟨10260, 10395, 720, 810, 1080, 810, 538⟩,
  ⟨10260, 10395, 1080, 810, 1080, 1170, 567⟩,
  ⟨10260, 10296, 1080, 1104, 1620, 1656, 552⟩,
  ⟨10260, 10800, 4860, 4320, 5400, 4320, 554⟩,
  ⟨10260, 10800, 5400, 4320, 5400, 5040, 568⟩,
  ⟨10260, 10395, 5400, 5310, 5400, 5670, 569⟩,
  ⟨10260, 10350, 5400, 5580, 5640, 5700, 555⟩,
  ⟨10260, 10350, 5640, 5700, 5760, 5700, 559⟩,
  ⟨10260, 10350, 5760, 5700, 5760, 5820, 570⟩,
  ⟨10260, 10368, 5760, 5832, 5940, 6048, 563⟩,
  ⟨10260, 10368, 7020, 6912, 7560, 7344, 571⟩,
  ⟨10260, 10530, 7560, 7020, 7560, 7380, 572⟩,
  ⟨10260, 10530, 7560, 7380, 7560, 7740, 573⟩,
  ⟨10260, 10395, 7560, 7650, 7560, 7830, 574⟩,
  ⟨10260, 10395, 7560, 7830, 7920, 7830, 558⟩,
  ⟨10296, 10710, 1104, 1380, 1656, 1380, 552⟩,
  ⟨10296, 10368, 1656, 1608, 1656, 1728, 575⟩,
  ⟨10296, 10368, 1656, 1728, 1776, 1728, 522⟩,
  ⟨10296, 10368, 6864, 6912, 6984, 6912, 529⟩,
  ⟨10305, 10350, 2970, 2940, 3330, 3300, 565⟩,
  ⟨10305, 10395, 3330, 3270, 3330, 3510, 576⟩,
  ⟨10305, 10395, 3330, 3510, 3570, 3510, 550⟩,
  ⟨10350, 10368, 2610, 2592, 2940, 2928, 561⟩,
  ⟨10350, 10620, 2940, 2760, 2940, 3120, 577⟩,
  ⟨10350, 10620, 2940, 3120, 3300, 3120, 565⟩,
  ⟨10350, 10395, 5580, 5670, 5700, 5670, 555⟩,
  ⟨10350, 10395, 5700, 5670, 5700, 5730, 563⟩,
  ⟨10350, 10440, 5700, 5760, 5820, 5880, 570⟩,
  ⟨10350, 10368, 6030, 6048, 6060, 6048, 556⟩,
  ⟨10350, 10368, 6060, 6048, 6060, 6072, 578⟩,
  ⟨10350, 10440, 6060, 6120, 6300, 6360, 566⟩,
  ⟨10368, 10710, 1608, 1380, 1728, 1500, 575⟩,
  ⟨10368, 10728, 1728, 1488, 1728, 2088, 579⟩,
  ⟨10368, 10728, 1728, 2088, 2328, 2088, 523⟩,
  ⟨10368, 10620, 2592, 2340, 2592, 2760, 580⟩,
  ⟨10368, 10620, 2592, 2760, 2928, 2760, 561⟩
]

private def trapTable_chunk_12 : List TrapSpec := [
  ⟨10368, 10530, 5832, 5940, 6048, 5940, 563⟩,
  ⟨10368, 10440, 6048, 6000, 6048, 6120, 581⟩,
  ⟨10368, 10440, 6048, 6120, 6072, 6120, 578⟩,
  ⟨10368, 10728, 6312, 6552, 6912, 6552, 528⟩,
  ⟨10368, 10530, 6912, 6750, 6912, 7020, 582⟩,
  ⟨10368, 10530, 6912, 7020, 7344, 7020, 571⟩,
  ⟨10395, 10800, 405, 0, 810, 0, 560⟩,
  ⟨10395, 10800, 810, 0, 810, 1080, 583⟩,
  ⟨10395, 10710, 810, 1020, 1170, 1380, 567⟩,
  ⟨10395, 11115, 3270, 2790, 3510, 3030, 576⟩,
  ⟨10395, 10800, 3510, 3240, 3510, 4320, 584⟩,
  ⟨10395, 10800, 3510, 4320, 3915, 4320, 562⟩,
  ⟨10395, 11070, 5310, 4860, 5670, 5220, 569⟩,
  ⟨10395, 10440, 5670, 5640, 5670, 5760, 585⟩,
  ⟨10395, 10440, 5670, 5760, 5730, 5760, 563⟩,
  ⟨10395, 10530, 7650, 7740, 7830, 7740, 574⟩,
  ⟨10395, 10530, 7830, 7740, 7830, 8100, 586⟩,
  ⟨10395, 10800, 7830, 8640, 8235, 8640, 564⟩,
  ⟨10440, 10620, 5640, 5520, 5760, 5880, 585⟩,
  ⟨10440, 10530, 5760, 5820, 5760, 5940, 587⟩,
  ⟨10440, 10530, 5760, 5940, 5880, 5940, 570⟩,
  ⟨10440, 10530, 6000, 5940, 6120, 6180, 581⟩,
  ⟨10440, 10710, 6120, 6300, 6120, 6390, 588⟩,
  ⟨10440, 10728, 6120, 6408, 6360, 6552, 566⟩,
  ⟨10530, 10620, 5820, 5880, 5940, 5880, 587⟩,
  ⟨10530, 10620, 5940, 5880, 5940, 6000, 589⟩,
  ⟨10530, 10710, 5940, 6060, 5940, 6300, 590⟩,
  ⟨10530, 10710, 5940, 6300, 6180, 6300, 581⟩,
  ⟨10530, 10728, 6750, 6552, 7020, 6624, 582⟩,
  ⟨10530, 10755, 7020, 6570, 7020, 7170, 591⟩,
  ⟨10530, 10800, 7020, 7200, 7380, 7200, 572⟩,
  ⟨10530, 10800, 7380, 7200, 7740, 7560, 592⟩,
  ⟨10530, 11070, 7740, 7380, 7740, 8100, 593⟩,
  ⟨10530, 10800, 7740, 7920, 8100, 8640, 586⟩,
  ⟨10620, 10800, 2340, 2160, 2760, 2640, 580⟩,
  ⟨10620, 10890, 2760, 2580, 2760, 2940, 594⟩,
  ⟨10620, 10890, 2760, 2940, 3120, 2940, 577⟩,
  ⟨10620, 11205, 5520, 5130, 5880, 5490, 585⟩,
  ⟨10620, 11088, 5880, 5568, 5880, 6192, 590⟩,
  ⟨10620, 11016, 5880, 6144, 6000, 6264, 589⟩,
  ⟨10710, 10980, 1020, 1200, 1380, 1200, 567⟩,
  ⟨10710, 10800, 1380, 1320, 1380, 1440, 595⟩,
  ⟨10710, 10800, 1380, 1440, 1500, 1440, 575⟩,
  ⟨10710, 10872, 6060, 6168, 6300, 6408, 590⟩,
  ⟨10710, 10800, 6300, 6360, 6300, 6480, 596⟩,
  ⟨10710, 10800, 6300, 6480, 6390, 6480, 588⟩,
  ⟨10728, 10800, 1488, 1440, 2088, 2040, 579⟩,
  ⟨10728, 10800, 2088, 2040, 2088, 2160, 597⟩,
  ⟨10728, 10800, 2088, 2160, 2208, 2160, 542⟩,
  ⟨10728, 10800, 6408, 6480, 6552, 6480, 566⟩,
  ⟨10728, 10755, 6552, 6525, 6552, 6570, 598⟩,
  ⟨10728, 10755, 6552, 6570, 6624, 6570, 582⟩,
  ⟨10755, 10800, 6525, 6480, 6570, 6480, 598⟩,
  ⟨10755, 10800, 6570, 6480, 6570, 6600, 599⟩,
  ⟨10755, 10800, 6570, 6600, 7170, 7200, 591⟩,
  ⟨10800, 11520, 0, 0, 0, 720, 600⟩,
  ⟨10800, 11340, 0, 540, 0, 1080, 601⟩,
  ⟨10800, 10980, 0, 360, 1080, 1200, 583⟩,
  ⟨10800, 10980, 1320, 1200, 1440, 1320, 595⟩,
  ⟨10800, 11070, 1440, 1260, 1440, 1620, 602⟩,
  ⟨10800, 10890, 1440, 1500, 2040, 1980, 579⟩,
  ⟨10800, 10890, 2040, 1980, 2160, 1980, 597⟩,
  ⟨10800, 10890, 2160, 1980, 2160, 2070, 603⟩,
  ⟨10800, 11088, 2160, 1872, 2160, 2448, 604⟩,
  ⟨10800, 10980, 2160, 2340, 2160, 2520, 605⟩,
  ⟨10800, 10980, 2160, 2520, 2640, 2520, 580⟩,
  ⟨10800, 11205, 3240, 2970, 4320, 3510, 584⟩,
  ⟨10800, 11340, 4320, 3240, 4320, 3780, 606⟩,
  ⟨10800, 11448, 4320, 3672, 4320, 4320, 607⟩,
  ⟨10800, 11232, 4320, 4320, 4320, 4752, 608⟩,
  ⟨10800, 11070, 4320, 4590, 4320, 4860, 609⟩,
  ⟨10800, 11070, 4320, 4860, 5040, 4860, 568⟩,
  ⟨10800, 10872, 6360, 6408, 6480, 6408, 596⟩,
  ⟨10800, 10872, 6480, 6408, 6480, 6552, 610⟩,
  ⟨10800, 11160, 6480, 6840, 6600, 6840, 599⟩,
  ⟨10800, 11160, 6600, 6840, 7200, 6960, 591⟩,
  ⟨10800, 11070, 7200, 7020, 7200, 7380, 611⟩,
  ⟨10800, 11070, 7200, 7380, 7560, 7380, 592⟩,
  ⟨10800, 11070, 7920, 8100, 8640, 8100, 586⟩,
  ⟨10800, 11070, 8640, 8100, 8640, 8370, 612⟩,
  ⟨10800, 11232, 8640, 8208, 8640, 8640, 613⟩,
  ⟨10872, 11016, 6168, 6264, 6408, 6264, 590⟩,
  ⟨10872, 11430, 6408, 5850, 6408, 6780, 614⟩,
  ⟨10872, 11160, 6408, 6600, 6552, 6840, 610⟩,
  ⟨10890, 11070, 1500, 1620, 1980, 1620, 579⟩,
  ⟨10890, 11070, 1980, 1620, 1980, 1860, 615⟩,
  ⟨10890, 11160, 1980, 1800, 2070, 1800, 603⟩,
  ⟨10890, 10980, 2580, 2520, 2940, 2880, 594⟩,
  ⟨10980, 11295, 360, 990, 1200, 990, 583⟩,
  ⟨10980, 11070, 1200, 1140, 1200, 1260, 616⟩,
  ⟨10980, 11070, 1200, 1260, 1320, 1260, 595⟩,
  ⟨10980, 11088, 2340, 2448, 2520, 2448, 605⟩,
  ⟨10980, 11088, 2520, 2448, 2520, 2736, 617⟩,
  ⟨10980, 11115, 2520, 2790, 2880, 2790, 594⟩,
  ⟨11016, 11088, 6144, 6192, 6264, 6192, 589⟩,
  ⟨11070, 11295, 1140, 990, 1260, 1110, 616⟩,
  ⟨11070, 11205, 1260, 1170, 1260, 1350, 618⟩,
  ⟨11070, 11205, 1260, 1350, 1620, 1350, 602⟩,
  ⟨11070, 11205, 1620, 1350, 1620, 1710, 619⟩,
  ⟨11070, 11160, 1620, 1680, 1860, 1800, 615⟩,
  ⟨11070, 11232, 4590, 4752, 4860, 4752, 609⟩,
  ⟨11070, 11205, 4860, 4770, 4860, 5130, 620⟩,
  ⟨11070, 11205, 4860, 5130, 5220, 5130, 569⟩,
  ⟨11070, 11232, 7020, 6912, 7380, 7272, 611⟩,
  ⟨11070, 11340, 7380, 7200, 7380, 7560, 621⟩,
  ⟨11070, 11340, 7380, 7560, 8100, 7560, 593⟩,
  ⟨11070, 11232, 8100, 7776, 8100, 8208, 622⟩,
  ⟨11070, 11232, 8100, 8208, 8370, 8208, 612⟩,
  ⟨11088, 11160, 1872, 1800, 2448, 2400, 604⟩,
  ⟨11088, 11304, 2448, 2304, 2448, 2664, 623⟩,
  ⟨11088, 11205, 2448, 2565, 2736, 2970, 617⟩,
  ⟨11088, 11340, 5568, 5400, 6192, 5940, 590⟩,
  ⟨11115, 11205, 2790, 2970, 3030, 2970, 576⟩,
  ⟨11160, 11232, 1680, 1728, 1800, 1728, 615⟩,
  ⟨11160, 11232, 1800, 1728, 1800, 1752, 624⟩,
  ⟨11160, 11250, 1800, 1740, 2400, 2340, 604⟩,
  ⟨11160, 11250, 6600, 6660, 6840, 6900, 610⟩,
  ⟨11160, 11232, 6840, 6888, 6840, 6912, 625⟩,
  ⟨11160, 11232, 6840, 6912, 6960, 6912, 591⟩,
  ⟨11205, 11340, 1170, 1080, 1350, 1080, 618⟩
]

private def trapTable_chunk_13 : List TrapSpec := [
  ⟨11205, 11340, 1350, 1080, 1350, 1440, 626⟩,
  ⟨11205, 11232, 1350, 1368, 1710, 1728, 619⟩,
  ⟨11205, 11448, 2565, 2808, 2970, 2808, 617⟩,
  ⟨11205, 11340, 2970, 2880, 2970, 3240, 605⟩,
  ⟨11205, 11340, 2970, 3240, 3510, 3240, 584⟩,
  ⟨11205, 11232, 4770, 4752, 5130, 5112, 620⟩,
  ⟨11205, 11340, 5130, 5040, 5130, 5400, 627⟩,
  ⟨11205, 11340, 5130, 5400, 5490, 5400, 585⟩,
  ⟨11232, 11448, 1368, 1512, 1728, 1512, 619⟩,
  ⟨11232, 11250, 1728, 1710, 1728, 1740, 628⟩,
  ⟨11232, 11250, 1728, 1740, 1752, 1740, 624⟩,
  ⟨11232, 11880, 4320, 4320, 4752, 4320, 608⟩,
  ⟨11232, 11448, 4752, 4608, 4752, 4968, 629⟩,
  ⟨11232, 11448, 4752, 4968, 5112, 4968, 620⟩,
  ⟨11232, 11250, 6888, 6900, 6912, 6900, 625⟩,
  ⟨11232, 11250, 6912, 6900, 6912, 6930, 630⟩,
  ⟨11232, 11448, 6912, 7128, 7272, 7128, 611⟩,
  ⟨11232, 11295, 7776, 7650, 8208, 8145, 622⟩,
  ⟨11232, 11592, 8208, 7848, 8208, 8448, 631⟩,
  ⟨11232, 11880, 8208, 8640, 8640, 8640, 613⟩,
  ⟨11250, 11448, 1710, 1512, 1740, 1608, 628⟩,
  ⟨11250, 11520, 1740, 1560, 1740, 1920, 632⟩,
  ⟨11250, 11700, 1740, 2040, 2340, 2040, 604⟩,
  ⟨11250, 11430, 6660, 6780, 6900, 6780, 610⟩,
  ⟨11250, 11430, 6900, 6780, 6900, 7020, 633⟩,
  ⟨11250, 11448, 6900, 7032, 6930, 7128, 630⟩,
  ⟨11295, 11340, 990, 1080, 1110, 1080, 616⟩,
  ⟨11295, 11340, 7650, 7560, 7650, 7680, 634⟩,
  ⟨11295, 11592, 7650, 7848, 8145, 7848, 622⟩,
  ⟨11304, 11700, 2304, 2040, 2664, 2400, 623⟩,
  ⟨11304, 11448, 2664, 2568, 2664, 2808, 635⟩,
  ⟨11340, 11520, 540, 720, 1080, 720, 601⟩,
  ⟨11340, 11520, 1080, 720, 1080, 1440, 636⟩,
  ⟨11340, 11448, 1080, 1296, 1440, 1512, 626⟩,
  ⟨11340, 11448, 2880, 2808, 3240, 3024, 605⟩,
  ⟨11340, 11520, 3240, 2880, 3240, 3600, 637⟩,
  ⟨11340, 11520, 3240, 3600, 3780, 3600, 606⟩,
  ⟨11340, 11448, 5040, 4968, 5400, 5328, 627⟩,
  ⟨11340, 11520, 5400, 5280, 5400, 5760, 638⟩,
  ⟨11340, 11520, 5400, 5760, 5940, 5760, 590⟩,
  ⟨11340, 11448, 7200, 7128, 7560, 7344, 621⟩,
  ⟨11340, 11520, 7560, 7200, 7560, 7680, 639⟩,
  ⟨11340, 11592, 7560, 7728, 7680, 7848, 634⟩,
  ⟨11430, 11520, 5850, 5760, 6780, 6720, 614⟩,
  ⟨11430, 11655, 6780, 6630, 6780, 6930, 640⟩,
  ⟨11430, 11520, 6780, 6840, 7020, 7080, 633⟩,
  ⟨11448, 11520, 1296, 1440, 1512, 1440, 626⟩,
  ⟨11448, 11520, 1512, 1440, 1512, 1560, 641⟩,
  ⟨11448, 11520, 1512, 1560, 1608, 1560, 628⟩,
  ⟨11448, 11610, 2568, 2460, 2808, 2700, 635⟩,
  ⟨11448, 11520, 2808, 2760, 2808, 2880, 642⟩,
  ⟨11448, 11520, 2808, 2880, 3024, 2880, 605⟩,
  ⟨11448, 11520, 3672, 3600, 3672, 3720, 643⟩,
  ⟨11448, 11610, 3672, 3780, 4320, 4320, 607⟩,
  ⟨11448, 11880, 4608, 4320, 4968, 4680, 629⟩,
  ⟨11448, 11664, 4968, 4824, 4968, 5184, 644⟩,
  ⟨11448, 11664, 4968, 5184, 5328, 5184, 627⟩,
  ⟨11448, 11520, 7032, 7080, 7128, 7080, 630⟩,
  ⟨11448, 11520, 7128, 7080, 7128, 7200, 645⟩,
  ⟨11448, 11520, 7128, 7200, 7344, 7200, 621⟩,
  ⟨11520, 11880, 0, 0, 720, 0, 600⟩,
  ⟨11520, 11592, 720, 576, 720, 792, 646⟩,
  ⟨11520, 11880, 720, 1080, 1440, 1080, 636⟩,
  ⟨11520, 11565, 1440, 1395, 1440, 1530, 647⟩,
  ⟨11520, 11565, 1440, 1530, 1560, 1530, 641⟩,
  ⟨11520, 11565, 1560, 1530, 1560, 1590, 648⟩,
  ⟨11520, 11610, 1560, 1620, 1920, 1980, 632⟩,
  ⟨11520, 11610, 2760, 2700, 2880, 2700, 642⟩,
  ⟨11520, 11610, 2880, 2700, 2880, 2970, 649⟩,
  ⟨11520, 11880, 2880, 3240, 3600, 3240, 637⟩,
  ⟨11520, 11610, 3600, 3510, 3600, 3780, 650⟩,
  ⟨11520, 11610, 3600, 3780, 3720, 3780, 643⟩,
  ⟨11520, 11664, 5280, 5184, 5760, 5616, 638⟩,
  ⟨11520, 11880, 5760, 5400, 5760, 6480, 651⟩,
  ⟨11520, 11880, 5760, 6480, 6720, 6480, 614⟩,
  ⟨11520, 11610, 6840, 6900, 7080, 7020, 633⟩,
  ⟨11520, 11565, 7080, 7050, 7080, 7110, 652⟩,
  ⟨11520, 11565, 7080, 7110, 7200, 7110, 645⟩,
  ⟨11520, 11565, 7200, 7110, 7200, 7245, 653⟩,
  ⟨11520, 11664, 7200, 7344, 7680, 7776, 639⟩,
  ⟨11565, 11880, 1395, 1080, 1530, 1320, 647⟩,
  ⟨11565, 11610, 1530, 1500, 1530, 1620, 654⟩,
  ⟨11565, 11610, 1530, 1620, 1590, 1620, 648⟩,
  ⟨11565, 11610, 7050, 7020, 7110, 7020, 652⟩,
  ⟨11565, 11610, 7110, 7020, 7110, 7140, 655⟩,
  ⟨11565, 11880, 7110, 7320, 7245, 7560, 653⟩,
  ⟨11592, 11880, 576, 0, 792, 600, 646⟩,
  ⟨11592, 11664, 792, 744, 792, 864, 656⟩,
  ⟨11592, 11664, 7728, 7776, 7848, 7776, 634⟩,
  ⟨11592, 11664, 7848, 7776, 7848, 7896, 657⟩,
  ⟨11592, 11880, 7848, 8040, 8448, 8640, 631⟩,
  ⟨11610, 11970, 1500, 1260, 1620, 1860, 654⟩,
  ⟨11610, 11790, 1620, 1740, 1620, 1980, 658⟩,
  ⟨11610, 11700, 1620, 1800, 1980, 2040, 632⟩,
  ⟨11610, 11790, 2460, 2340, 2700, 2340, 635⟩,
  ⟨11610, 11790, 2700, 2340, 2700, 2580, 659⟩,
  ⟨11610, 11880, 2700, 2520, 2970, 3240, 649⟩,
  ⟨11610, 11664, 3510, 3456, 3780, 3816, 650⟩,
  ⟨11610, 11880, 3780, 3960, 3780, 4320, 660⟩,
  ⟨11610, 11880, 3780, 4320, 4320, 4320, 607⟩,
  ⟨11610, 11655, 6900, 6930, 7020, 6930, 633⟩,
  ⟨11610, 11655, 7020, 6930, 7020, 6990, 661⟩,
  ⟨11610, 11700, 7020, 6960, 7140, 7200, 655⟩,
  ⟨11655, 11880, 6630, 6480, 6930, 6480, 640⟩,
  ⟨11655, 11700, 6930, 6840, 6930, 6960, 662⟩,
  ⟨11655, 11700, 6930, 6960, 6990, 6960, 661⟩,
  ⟨11664, 12330, 744, 300, 864, 420, 656⟩,
  ⟨11664, 11880, 864, 720, 864, 1080, 663⟩,
  ⟨11664, 11880, 3456, 3240, 3456, 3600, 664⟩,
  ⟨11664, 12150, 3456, 3780, 3816, 4140, 650⟩,
  ⟨11664, 12015, 4824, 4590, 5184, 4950, 644⟩,
  ⟨11664, 11880, 5184, 5040, 5184, 5400, 665⟩,
  ⟨11664, 11880, 5184, 5400, 5616, 5400, 638⟩,
  ⟨11664, 11880, 7344, 7560, 7776, 7560, 639⟩,
  ⟨11664, 11880, 7776, 7560, 7776, 7920, 666⟩,
  ⟨11664, 12105, 7776, 8070, 7896, 8190, 657⟩,
  ⟨11700, 11790, 1800, 1980, 2040, 1980, 632⟩,
  ⟨11700, 11790, 2040, 1980, 2040, 2100, 667⟩,
  ⟨11700, 11790, 2040, 2100, 2400, 2340, 623⟩,
  ⟨11700, 11745, 6840, 6750, 6960, 6930, 662⟩
]

private def trapTable_chunk_14 : List TrapSpec := [
  ⟨11700, 11880, 6960, 6840, 6960, 7080, 668⟩,
  ⟨11700, 12024, 6960, 7176, 7200, 7416, 655⟩,
  ⟨11745, 11790, 6750, 6660, 6750, 6780, 669⟩,
  ⟨11745, 11880, 6750, 6840, 6930, 6840, 662⟩,
  ⟨11790, 11970, 1740, 1860, 1980, 1860, 658⟩,
  ⟨11790, 11880, 1980, 1920, 1980, 2160, 670⟩,
  ⟨11790, 11880, 1980, 2160, 2100, 2160, 667⟩,
  ⟨11790, 11880, 2100, 2160, 2340, 2160, 623⟩,
  ⟨11790, 11880, 2340, 2160, 2340, 2280, 671⟩,
  ⟨11790, 11925, 2340, 2250, 2580, 2490, 659⟩,
  ⟨11790, 11880, 6660, 6480, 6660, 6720, 662⟩,
  ⟨11790, 11880, 6660, 6720, 6780, 6840, 669⟩,
  ⟨11880, 12528, 0, 0, 0, 432, 672⟩,
  ⟨11880, 12330, 0, 300, 600, 300, 646⟩,
  ⟨11880, 12420, 720, 360, 1080, 540, 663⟩,
  ⟨11880, 12024, 1080, 936, 1080, 1224, 673⟩,
  ⟨11880, 12024, 1080, 1224, 1320, 1224, 647⟩,
  ⟨11880, 11970, 1920, 1860, 2160, 1980, 670⟩,
  ⟨11880, 12015, 2160, 1890, 2160, 2250, 674⟩,
  ⟨11880, 12015, 2160, 2250, 2160, 2430, 675⟩,
  ⟨11880, 11925, 2160, 2250, 2280, 2250, 671⟩,
  ⟨11880, 12015, 2520, 2430, 3240, 3105, 649⟩,
  ⟨11880, 12240, 3240, 2880, 3240, 3600, 676⟩,
  ⟨11880, 12420, 3240, 3780, 3600, 3960, 664⟩,
  ⟨11880, 12150, 3960, 4140, 4320, 4140, 660⟩,
  ⟨11880, 12420, 4320, 3960, 4320, 4320, 677⟩,
  ⟨11880, 12015, 4320, 4320, 4320, 4590, 678⟩,
  ⟨11880, 12015, 4320, 4590, 4680, 4590, 629⟩,
  ⟨11880, 12150, 5040, 4860, 5400, 5130, 665⟩,
  ⟨11880, 12240, 5400, 5040, 5400, 5760, 679⟩,
  ⟨11880, 12240, 5400, 5760, 6480, 5760, 651⟩,
  ⟨11880, 12240, 6480, 5760, 6480, 6240, 680⟩,
  ⟨11880, 12015, 6480, 6390, 6480, 6750, 681⟩,
  ⟨11880, 11970, 6480, 6660, 6720, 6780, 662⟩,
  ⟨11880, 11970, 6720, 6780, 6840, 6780, 669⟩,
  ⟨11880, 11970, 6840, 6780, 6840, 6900, 682⟩,
  ⟨11880, 12150, 6840, 7020, 7080, 7260, 668⟩,
  ⟨11880, 12024, 7320, 7416, 7560, 7416, 653⟩,
  ⟨11880, 12024, 7560, 7416, 7560, 7704, 683⟩,
  ⟨11880, 12150, 7560, 7830, 7920, 8100, 666⟩,
  ⟨11880, 12105, 8040, 8190, 8640, 8190, 631⟩,
  ⟨11880, 12105, 8640, 8190, 8640, 8640, 684⟩,
  ⟨11925, 12015, 2250, 2430, 2490, 2430, 659⟩,
  ⟨11970, 12024, 1260, 1224, 1860, 1824, 654⟩,
  ⟨11970, 12015, 1860, 1830, 1860, 1890, 685⟩,
  ⟨11970, 12015, 1860, 1890, 1980, 1890, 670⟩,
  ⟨11970, 12015, 6660, 6750, 6780, 6750, 662⟩,
  ⟨11970, 12015, 6780, 6750, 6780, 6810, 668⟩,
  ⟨11970, 12060, 6780, 6840, 6900, 6960, 682⟩,
  ⟨12015, 12060, 1830, 1800, 1890, 1800, 685⟩,
  ⟨12015, 12060, 1890, 1800, 1890, 1920, 686⟩,
  ⟨12015, 12150, 1890, 1980, 2250, 2340, 674⟩,
  ⟨12015, 12150, 2250, 2340, 2430, 2340, 687⟩,
  ⟨12015, 12150, 2430, 2340, 2430, 2700, 688⟩,
  ⟨12015, 12240, 2430, 2880, 3105, 2880, 649⟩,
  ⟨12015, 12420, 4320, 4320, 4590, 4320, 678⟩,
  ⟨12015, 12150, 4590, 4500, 4590, 4860, 689⟩,
  ⟨12015, 12150, 4590, 4860, 4950, 4860, 644⟩,
  ⟨12015, 12528, 6390, 6048, 6750, 6408, 681⟩,
  ⟨12015, 12060, 6750, 6720, 6750, 6840, 690⟩,
  ⟨12015, 12060, 6750, 6840, 6810, 6840, 668⟩,
  ⟨12024, 12510, 936, 450, 1224, 900, 673⟩,
  ⟨12024, 12240, 1224, 1080, 1224, 1440, 691⟩,
  ⟨12024, 12060, 1224, 1260, 1824, 1800, 654⟩,
  ⟨12024, 12168, 7176, 7272, 7416, 7272, 655⟩,
  ⟨12024, 12168, 7416, 7272, 7416, 7512, 692⟩,
  ⟨12024, 12240, 7416, 7560, 7704, 7920, 683⟩,
  ⟨12060, 12240, 1260, 1440, 1800, 1440, 654⟩,
  ⟨12060, 12240, 1800, 1440, 1800, 1680, 693⟩,
  ⟨12060, 12384, 1800, 1584, 1920, 2136, 686⟩,
  ⟨12060, 12384, 6720, 6504, 6840, 7056, 690⟩,
  ⟨12060, 12150, 6840, 6900, 6840, 7020, 694⟩,
  ⟨12060, 12150, 6840, 7020, 6960, 7020, 682⟩,
  ⟨12105, 12150, 8070, 8100, 8190, 8100, 657⟩,
  ⟨12105, 12150, 8190, 8100, 8190, 8220, 695⟩,
  ⟨12105, 12780, 8190, 8640, 8640, 8640, 684⟩,
  ⟨12150, 12420, 1980, 2160, 2340, 2160, 674⟩,
  ⟨12150, 12420, 2340, 2160, 2340, 2520, 696⟩,
  ⟨12150, 12240, 2340, 2400, 2700, 2880, 688⟩,
  ⟨12150, 12420, 3780, 3960, 4140, 3960, 650⟩,
  ⟨12150, 12420, 4500, 4320, 4860, 4680, 689⟩,
  ⟨12150, 12240, 4860, 4800, 4860, 5040, 697⟩,
  ⟨12150, 12240, 4860, 5040, 5130, 5040, 665⟩,
  ⟨12150, 12312, 6900, 7008, 7020, 7128, 694⟩,
  ⟨12150, 12240, 7020, 7080, 7020, 7200, 690⟩,
  ⟨12150, 12168, 7020, 7056, 7260, 7272, 668⟩,
  ⟨12150, 12240, 7830, 7920, 8100, 7920, 666⟩,
  ⟨12150, 12240, 8100, 7920, 8100, 8160, 698⟩,
  ⟨12150, 12780, 8100, 8520, 8220, 8640, 695⟩,
  ⟨12168, 12240, 7056, 7200, 7272, 7200, 668⟩,
  ⟨12168, 12240, 7272, 7200, 7272, 7320, 699⟩,
  ⟨12168, 12330, 7272, 7380, 7512, 7620, 692⟩,
  ⟨12240, 12510, 1080, 900, 1440, 900, 691⟩,
  ⟨12240, 12384, 1440, 1152, 1440, 1584, 700⟩,
  ⟨12240, 12384, 1440, 1584, 1680, 1584, 701⟩,
  ⟨12240, 12528, 2400, 2592, 2880, 2592, 688⟩,
  ⟨12240, 12528, 2880, 2592, 2880, 3456, 702⟩,
  ⟨12240, 12528, 2880, 3456, 3600, 3888, 676⟩,
  ⟨12240, 12690, 4800, 4500, 5040, 4590, 697⟩,
  ⟨12240, 12420, 5040, 4860, 5040, 5400, 703⟩,
  ⟨12240, 12420, 5040, 5400, 5760, 5400, 679⟩,
  ⟨12240, 12420, 5760, 5400, 5760, 5940, 704⟩,
  ⟨12240, 12528, 5760, 6048, 6240, 6048, 680⟩,
  ⟨12240, 12312, 7080, 7128, 7200, 7128, 690⟩,
  ⟨12240, 12312, 7200, 7128, 7200, 7344, 705⟩,
  ⟨12240, 12330, 7200, 7380, 7320, 7380, 699⟩,
  ⟨12240, 12375, 7560, 7650, 7920, 7650, 683⟩,
  ⟨12240, 12375, 7920, 7650, 7920, 8055, 706⟩,
  ⟨12240, 12870, 7920, 8550, 8160, 8580, 698⟩,
  ⟨12312, 12384, 7008, 7056, 7128, 7056, 694⟩,
  ⟨12312, 12384, 7128, 7056, 7128, 7176, 707⟩,
  ⟨12312, 12330, 7128, 7140, 7344, 7380, 705⟩,
  ⟨12330, 12420, 300, 360, 420, 360, 656⟩,
  ⟨12330, 12465, 7140, 7230, 7380, 7470, 705⟩,
  ⟨12330, 12420, 7380, 7440, 7380, 7560, 708⟩,
  ⟨12330, 12375, 7380, 7470, 7620, 7650, 692⟩,
  ⟨12375, 12420, 7470, 7560, 7650, 7560, 692⟩,
  ⟨12375, 12420, 7650, 7560, 7650, 7680, 709⟩,
  ⟨12375, 12510, 7650, 7740, 8055, 8190, 706⟩,
  ⟨12384, 12510, 1152, 900, 1584, 1500, 700⟩
]

private def trapTable_chunk_15 : List TrapSpec := [
  ⟨12384, 12600, 1584, 1440, 1584, 1800, 710⟩,
  ⟨12384, 12420, 1584, 1620, 2136, 2160, 711⟩,
  ⟨12384, 12744, 6504, 6264, 7056, 6696, 690⟩,
  ⟨12384, 12600, 7056, 6840, 7056, 7200, 705⟩,
  ⟨12384, 12555, 7056, 7170, 7176, 7290, 707⟩,
  ⟨12420, 12528, 360, 432, 540, 432, 663⟩,
  ⟨12420, 12744, 1620, 1944, 2160, 1944, 711⟩,
  ⟨12420, 12744, 2160, 1944, 2160, 2376, 712⟩,
  ⟨12420, 12528, 2160, 2232, 2520, 2592, 696⟩,
  ⟨12420, 12528, 3780, 3888, 3960, 3888, 664⟩,
  ⟨12420, 12528, 3960, 3888, 4320, 4248, 677⟩,
  ⟨12420, 12690, 4320, 4140, 4320, 4320, 713⟩,
  ⟨12420, 12690, 4320, 4320, 4320, 4500, 714⟩,
  ⟨12420, 12690, 4320, 4500, 4680, 4500, 689⟩,
  ⟨12420, 12744, 4860, 4536, 5400, 4752, 703⟩,
  ⟨12420, 12690, 5400, 4860, 5400, 5940, 715⟩,
  ⟨12420, 12528, 5400, 5616, 5940, 6048, 704⟩,
  ⟨12420, 12465, 7440, 7470, 7560, 7470, 708⟩,
  ⟨12420, 12465, 7560, 7470, 7560, 7650, 716⟩,
  ⟨12420, 12510, 7560, 7740, 7680, 7740, 709⟩,
  ⟨12465, 12555, 7230, 7290, 7470, 7290, 705⟩,
  ⟨12465, 12555, 7470, 7290, 7470, 7530, 717⟩,
  ⟨12465, 12510, 7470, 7500, 7650, 7740, 716⟩,
  ⟨12510, 12528, 450, 432, 900, 864, 673⟩,
  ⟨12510, 12690, 900, 540, 900, 780, 718⟩,
  ⟨12510, 12870, 900, 660, 1500, 1260, 700⟩,
  ⟨12510, 13185, 7500, 7950, 7740, 8190, 716⟩,
  ⟨12510, 12915, 7740, 8010, 7740, 8550, 719⟩,
  ⟨12510, 12888, 7740, 8496, 8190, 8568, 706⟩,
  ⟨12528, 12780, 0, 0, 432, 180, 672⟩,
  ⟨12528, 12690, 432, 270, 432, 540, 720⟩,
  ⟨12528, 12690, 432, 540, 864, 540, 673⟩,
  ⟨12528, 12744, 2232, 2376, 2592, 2376, 696⟩,
  ⟨12528, 12744, 2592, 2376, 2592, 2736, 721⟩,
  ⟨12528, 12690, 2592, 2700, 3456, 3780, 702⟩,
  ⟨12528, 12690, 3456, 3780, 3888, 3780, 676⟩,
  ⟨12528, 12690, 3888, 3780, 3888, 4050, 722⟩,
  ⟨12528, 12744, 3888, 4104, 4248, 4104, 677⟩,
  ⟨12528, 12690, 5616, 5940, 6048, 5940, 704⟩,
  ⟨12528, 12690, 6048, 5940, 6048, 6210, 723⟩,
  ⟨12528, 12744, 6048, 6264, 6408, 6264, 681⟩,
  ⟨12555, 12600, 7170, 7200, 7290, 7200, 707⟩,
  ⟨12555, 12600, 7290, 7200, 7290, 7320, 724⟩,
  ⟨12555, 13275, 7290, 7770, 7530, 8010, 717⟩,
  ⟨12600, 13320, 1440, 960, 1800, 1320, 710⟩,
  ⟨12600, 12744, 1800, 1704, 1800, 1944, 725⟩,
  ⟨12600, 12960, 6840, 6480, 7200, 6480, 705⟩,
  ⟨12600, 12960, 7200, 6480, 7200, 7440, 717⟩,
  ⟨12600, 13365, 7200, 7710, 7320, 7830, 724⟩,
  ⟨12690, 12888, 270, 72, 540, 144, 720⟩,
  ⟨12690, 12870, 540, 180, 540, 660, 726⟩,
  ⟨12690, 12870, 540, 660, 780, 660, 718⟩,
  ⟨12690, 13500, 2700, 3240, 3780, 3240, 702⟩,
  ⟨12690, 12825, 3780, 3690, 3780, 4050, 727⟩,
  ⟨12690, 12744, 3780, 3888, 4050, 4104, 722⟩,
  ⟨12690, 12744, 4140, 4104, 4140, 4176, 728⟩,
  ⟨12690, 12960, 4140, 4320, 4320, 4320, 713⟩,
  ⟨12690, 12960, 4320, 4320, 4500, 4320, 714⟩,
  ⟨12690, 12744, 4500, 4464, 4500, 4536, 729⟩,
  ⟨12690, 12744, 4500, 4536, 4590, 4536, 697⟩,
  ⟨12690, 12825, 4860, 4590, 5940, 5850, 715⟩,
  ⟨12690, 12825, 5940, 5850, 5940, 6210, 730⟩,
  ⟨12690, 12744, 5940, 6048, 6210, 6264, 723⟩,
  ⟨12744, 13545, 1704, 1170, 1944, 1410, 725⟩,
  ⟨12744, 12960, 1944, 1800, 1944, 2160, 731⟩,
  ⟨12744, 12960, 1944, 2160, 2376, 2160, 701⟩,
  ⟨12744, 12960, 2376, 2160, 2376, 2520, 732⟩,
  ⟨12744, 13500, 2376, 2880, 2736, 3240, 721⟩,
  ⟨12744, 12825, 3888, 4050, 4104, 4050, 722⟩,
  ⟨12744, 12825, 4104, 4050, 4104, 4185, 733⟩,
  ⟨12744, 12960, 4104, 4320, 4176, 4320, 728⟩,
  ⟨12744, 12960, 4464, 4320, 4536, 4320, 729⟩,
  ⟨12744, 12825, 4536, 4455, 4536, 4590, 734⟩,
  ⟨12744, 12825, 4536, 4590, 4752, 4590, 703⟩,
  ⟨12744, 12825, 6048, 6210, 6264, 6210, 723⟩,
  ⟨12744, 12825, 6264, 6210, 6264, 6345, 735⟩,
  ⟨12744, 12960, 6264, 6480, 6696, 6480, 690⟩,
  ⟨12780, 12870, 0, 0, 0, 60, 736⟩,
  ⟨12780, 12888, 0, 72, 180, 72, 672⟩,
  ⟨12780, 12870, 8520, 8580, 8640, 8580, 695⟩,
  ⟨12780, 12870, 8640, 8580, 8640, 8640, 737⟩,
  ⟨12825, 13230, 3690, 3420, 4050, 3780, 727⟩,
  ⟨12825, 12960, 4050, 3960, 4050, 4320, 738⟩,
  ⟨12825, 12960, 4050, 4320, 4185, 4320, 733⟩,
  ⟨12825, 12960, 4455, 4320, 4590, 4320, 734⟩,
  ⟨12825, 12960, 4590, 4320, 4590, 4680, 739⟩,
  ⟨12825, 13230, 4590, 4860, 5850, 5580, 715⟩,
  ⟨12825, 13500, 5850, 5400, 6210, 5760, 730⟩,
  ⟨12825, 12960, 6210, 6120, 6210, 6480, 740⟩,
  ⟨12825, 12960, 6210, 6480, 6345, 6480, 735⟩,
  ⟨12870, 12960, 0, 0, 60, 0, 736⟩,
  ⟨12870, 12888, 60, 48, 60, 72, 741⟩,
  ⟨12870, 12915, 180, 90, 660, 630, 726⟩,
  ⟨12870, 13185, 660, 450, 660, 870, 742⟩,
  ⟨12870, 13320, 660, 960, 1260, 960, 700⟩,
  ⟨12870, 12888, 8550, 8568, 8580, 8568, 698⟩,
  ⟨12870, 12888, 8580, 8568, 8580, 8592, 743⟩,
  ⟨12870, 12960, 8580, 8640, 8640, 8640, 737⟩,
  ⟨12888, 12960, 48, 0, 72, 0, 741⟩,
  ⟨12888, 12915, 72, 45, 72, 90, 744⟩,
  ⟨12888, 12915, 72, 90, 144, 90, 720⟩,
  ⟨12888, 12915, 8496, 8550, 8568, 8550, 706⟩,
  ⟨12888, 12915, 8568, 8550, 8568, 8595, 745⟩,
  ⟨12888, 12960, 8568, 8640, 8592, 8640, 743⟩,
  ⟨12915, 12960, 45, 0, 90, 0, 744⟩,
  ⟨12915, 12960, 90, 0, 90, 120, 746⟩,
  ⟨12915, 13050, 90, 180, 630, 540, 726⟩,
  ⟨12915, 13050, 8010, 8100, 8550, 8460, 719⟩,
  ⟨12915, 12960, 8550, 8520, 8550, 8640, 747⟩,
  ⟨12915, 12960, 8550, 8640, 8595, 8640, 745⟩,
  ⟨12960, 13050, 0, 0, 0, 180, 748⟩,
  ⟨12960, 13050, 0, 180, 120, 180, 746⟩,
  ⟨12960, 13635, 1800, 1350, 2160, 1485, 731⟩,
  ⟨12960, 13680, 2160, 1440, 2160, 2880, 749⟩,
  ⟨12960, 13635, 2160, 2835, 2520, 2970, 732⟩,
  ⟨12960, 13230, 3960, 3780, 4320, 3780, 738⟩,
  ⟨12960, 13230, 4320, 3780, 4320, 4320, 750⟩,
  ⟨12960, 13824, 4320, 4320, 4320, 5184, 751⟩,
  ⟨12960, 13230, 4320, 4590, 4320, 4860, 752⟩,
  ⟨12960, 13230, 4320, 4860, 4680, 4860, 739⟩
]

private def trapTable_chunk_16 : List TrapSpec := [
  ⟨12960, 13635, 6120, 5670, 6480, 5805, 740⟩,
  ⟨12960, 13680, 6480, 5760, 6480, 7200, 753⟩,
  ⟨12960, 13410, 6480, 6930, 7440, 7740, 717⟩,
  ⟨12960, 13050, 8520, 8460, 8640, 8460, 747⟩,
  ⟨12960, 13050, 8640, 8460, 8640, 8550, 754⟩,
  ⟨12960, 13320, 8640, 8280, 8640, 8640, 755⟩,
  ⟨13050, 13320, 0, 0, 180, 360, 748⟩,
  ⟨13050, 13185, 180, 270, 180, 450, 756⟩,
  ⟨13050, 13185, 180, 450, 540, 450, 726⟩,
  ⟨13050, 13185, 8100, 8190, 8460, 8190, 719⟩,
  ⟨13050, 13185, 8460, 8190, 8460, 8370, 757⟩,
  ⟨13050, 13320, 8460, 8280, 8550, 8280, 754⟩,
  ⟨13185, 13320, 270, 360, 450, 360, 756⟩,
  ⟨13185, 13320, 450, 360, 450, 720, 758⟩,
  ⟨13185, 13320, 450, 720, 870, 960, 742⟩,
  ⟨13185, 13275, 7950, 8010, 8190, 8010, 716⟩,
  ⟨13185, 13275, 8190, 8010, 8190, 8250, 759⟩,
  ⟨13185, 13320, 8190, 8280, 8370, 8280, 757⟩,
  ⟨13230, 13500, 3420, 3240, 3780, 3240, 727⟩,
  ⟨13230, 13500, 3780, 3240, 3780, 3600, 760⟩,
  ⟨13230, 13770, 3780, 3420, 4320, 4320, 750⟩,
  ⟨13230, 13770, 4590, 5130, 4860, 5220, 752⟩,
  ⟨13230, 13500, 4860, 5040, 4860, 5400, 761⟩,
  ⟨13230, 13500, 4860, 5400, 5580, 5400, 715⟩,
  ⟨13275, 13365, 7770, 7830, 8010, 7830, 717⟩,
  ⟨13275, 13410, 8010, 7740, 8010, 8100, 762⟩,
  ⟨13275, 13320, 8010, 8040, 8250, 8280, 759⟩,
  ⟨13320, 13500, 0, 0, 360, 0, 748⟩,
  ⟨13320, 13500, 360, 0, 360, 540, 763⟩,
  ⟨13320, 13410, 360, 450, 720, 900, 758⟩,
  ⟨13320, 13410, 720, 900, 960, 900, 742⟩,
  ⟨13320, 13410, 960, 900, 960, 1020, 764⟩,
  ⟨13320, 13500, 960, 1080, 1320, 1200, 710⟩,
  ⟨13320, 13410, 8040, 8100, 8280, 8100, 759⟩,
  ⟨13320, 13410, 8280, 8100, 8280, 8190, 765⟩,
  ⟨13320, 13464, 8280, 8136, 8280, 8568, 766⟩,
  ⟨13320, 13500, 8280, 8640, 8640, 8640, 755⟩,
  ⟨13365, 13410, 7710, 7740, 7830, 7740, 724⟩,
  ⟨13410, 13680, 450, 720, 900, 720, 758⟩,
  ⟨13410, 13500, 900, 840, 900, 1080, 767⟩,
  ⟨13410, 13500, 900, 1080, 1020, 1080, 764⟩,
  ⟨13410, 13680, 6930, 7200, 7740, 7200, 717⟩,
  ⟨13410, 13680, 7740, 7200, 8100, 7560, 762⟩,
  ⟨13410, 13464, 8100, 7992, 8100, 8136, 768⟩,
  ⟨13410, 13464, 8100, 8136, 8190, 8136, 765⟩,
  ⟨13464, 13500, 7992, 7920, 8136, 8100, 768⟩,
  ⟨13464, 13608, 8136, 7992, 8136, 8232, 769⟩,
  ⟨13464, 13500, 8136, 8160, 8568, 8640, 766⟩,
  ⟨13500, 13815, 0, 0, 0, 630, 770⟩,
  ⟨13500, 13680, 0, 360, 540, 720, 763⟩,
  ⟨13500, 13680, 840, 720, 1080, 1200, 767⟩,
  ⟨13500, 13545, 1080, 1110, 1080, 1170, 771⟩,
  ⟨13500, 13545, 1080, 1170, 1200, 1170, 710⟩,
  ⟨13500, 13635, 2880, 2970, 3240, 2970, 721⟩,
  ⟨13500, 13635, 3240, 2970, 3240, 3150, 772⟩,
  ⟨13500, 13770, 3240, 3060, 3240, 3420, 773⟩,
  ⟨13500, 13770, 3240, 3420, 3600, 3420, 760⟩,
  ⟨13500, 13770, 5040, 5220, 5400, 5220, 761⟩,
  ⟨13500, 13635, 5400, 5310, 5400, 5670, 774⟩,
  ⟨13500, 13635, 5400, 5670, 5760, 5670, 730⟩,
  ⟨13500, 13545, 7920, 7830, 7920, 7950, 775⟩,
  ⟨13500, 13608, 7920, 7992, 8100, 7992, 768⟩,
  ⟨13500, 13680, 8160, 8280, 8640, 8280, 766⟩,
  ⟨13500, 13680, 8640, 8280, 8640, 8640, 776⟩,
  ⟨13545, 13590, 1110, 1140, 1170, 1140, 771⟩,
  ⟨13545, 13590, 1170, 1140, 1170, 1260, 777⟩,
  ⟨13545, 13635, 1170, 1350, 1410, 1350, 725⟩,
  ⟨13545, 13680, 7830, 7560, 7830, 7920, 768⟩,
  ⟨13545, 13608, 7830, 7872, 7950, 7992, 775⟩,
  ⟨13590, 13635, 1140, 1170, 1260, 1350, 777⟩,
  ⟨13608, 13680, 7872, 7920, 7992, 7920, 775⟩,
  ⟨13608, 13680, 7992, 7920, 7992, 8040, 778⟩,
  ⟨13608, 13680, 7992, 8040, 8232, 8280, 769⟩,
  ⟨13635, 13770, 1170, 1260, 1350, 1260, 777⟩,
  ⟨13635, 13680, 1350, 1320, 1350, 1440, 779⟩,
  ⟨13635, 13680, 1350, 1440, 1485, 1440, 731⟩,
  ⟨13635, 13680, 2835, 2880, 2970, 2880, 732⟩,
  ⟨13635, 13680, 2970, 2880, 2970, 3000, 780⟩,
  ⟨13635, 13770, 2970, 3060, 3150, 3060, 772⟩,
  ⟨13635, 13770, 5310, 5220, 5670, 5580, 774⟩,
  ⟨13635, 13680, 5670, 5640, 5670, 5760, 781⟩,
  ⟨13635, 13680, 5670, 5760, 5805, 5760, 740⟩,
  ⟨13680, 13815, 360, 630, 720, 630, 763⟩,
  ⟨13680, 13815, 720, 630, 720, 855, 782⟩,
  ⟨13680, 13770, 720, 810, 1200, 1260, 767⟩,
  ⟨13680, 13770, 1320, 1260, 1440, 1350, 779⟩,
  ⟨13680, 13800, 1440, 1320, 1440, 1680, 783⟩,
  ⟨13680, 14040, 1440, 2160, 2880, 2160, 749⟩,
  ⟨13680, 13824, 2880, 2592, 2880, 3024, 784⟩,
  ⟨13680, 13770, 2880, 2970, 3000, 3060, 780⟩,
  ⟨13680, 14040, 5640, 5400, 5760, 5400, 781⟩,
  ⟨13680, 14040, 5760, 5400, 5760, 6480, 785⟩,
  ⟨13680, 14040, 5760, 6480, 7200, 6480, 753⟩,
  ⟨13680, 13800, 7200, 6960, 7200, 7320, 786⟩,
  ⟨13680, 13800, 7200, 7320, 7560, 7320, 762⟩,
  ⟨13680, 13800, 7560, 7320, 7920, 7800, 768⟩,
  ⟨13680, 13815, 7920, 7785, 7920, 8010, 769⟩,
  ⟨13680, 13770, 7920, 7980, 8040, 8100, 778⟩,
  ⟨13680, 13770, 8040, 8100, 8280, 8100, 769⟩,
  ⟨13680, 13770, 8280, 8100, 8280, 8340, 787⟩,
  ⟨13680, 14220, 8280, 8640, 8640, 8640, 776⟩,
  ⟨13770, 14040, 810, 1080, 1260, 1080, 767⟩,
  ⟨13770, 13824, 1260, 1224, 1260, 1296, 758⟩,
  ⟨13770, 13824, 1260, 1296, 1350, 1296, 779⟩,
  ⟨13770, 13824, 2970, 3024, 3060, 3024, 780⟩,
  ⟨13770, 13824, 3060, 3024, 3060, 3096, 788⟩,
  ⟨13770, 14040, 3060, 3240, 3420, 3240, 773⟩,
  ⟨13770, 14040, 3420, 3240, 3420, 3600, 789⟩,
  ⟨13770, 14310, 3420, 3780, 4320, 4320, 750⟩,
  ⟨13770, 13824, 5130, 5184, 5220, 5184, 752⟩,
  ⟨13770, 13824, 5220, 5184, 5220, 5256, 790⟩,
  ⟨13770, 14040, 5220, 5400, 5580, 5400, 774⟩,
  ⟨13770, 13815, 7980, 8010, 8100, 8010, 778⟩,
  ⟨13770, 13815, 8100, 8010, 8100, 8130, 791⟩,
  ⟨13770, 14220, 8100, 8400, 8340, 8640, 787⟩,
  ⟨13800, 13824, 1320, 1296, 1320, 1368, 792⟩,
  ⟨13800, 14040, 1320, 1800, 1680, 2160, 783⟩,
  ⟨13800, 14040, 6960, 6480, 7320, 6840, 786⟩,
  ⟨13800, 14040, 7320, 6840, 7320, 7560, 793⟩,
  ⟨13800, 14040, 7320, 7560, 7800, 7560, 768⟩
]

private def trapTable_chunk_17 : List TrapSpec := [
  ⟨13815, 14220, 0, 0, 630, 360, 770⟩,
  ⟨13815, 13950, 630, 540, 630, 900, 794⟩,
  ⟨13815, 13896, 630, 792, 855, 936, 782⟩,
  ⟨13815, 14040, 7785, 7560, 8010, 7560, 769⟩,
  ⟨13815, 14040, 8010, 7560, 8010, 8160, 787⟩,
  ⟨13815, 14580, 8010, 8520, 8130, 8640, 791⟩,
  ⟨13824, 14040, 1224, 1080, 1296, 1080, 758⟩,
  ⟨13824, 14040, 1296, 1080, 1296, 1440, 795⟩,
  ⟨13824, 14130, 1296, 1500, 1368, 1980, 792⟩,
  ⟨13824, 14040, 2592, 2160, 3024, 2880, 784⟩,
  ⟨13824, 14040, 3024, 2880, 3024, 3240, 796⟩,
  ⟨13824, 14040, 3024, 3240, 3096, 3240, 788⟩,
  ⟨13824, 14310, 4320, 4320, 5184, 4860, 751⟩,
  ⟨13824, 14040, 5184, 5040, 5184, 5400, 797⟩,
  ⟨13824, 14040, 5184, 5400, 5256, 5400, 790⟩,
  ⟨13896, 13950, 792, 900, 936, 900, 782⟩,
  ⟨13896, 13950, 936, 900, 936, 990, 798⟩,
  ⟨13950, 14490, 540, 180, 900, 540, 794⟩,
  ⟨13950, 14040, 900, 840, 900, 1080, 799⟩,
  ⟨13950, 14040, 900, 1080, 990, 1080, 798⟩,
  ⟨14040, 14760, 840, 360, 1080, 360, 799⟩,
  ⟨14040, 14760, 1080, 360, 1080, 600, 800⟩,
  ⟨14040, 14400, 1080, 840, 1080, 1440, 801⟩,
  ⟨14040, 14310, 1080, 1350, 1080, 1620, 802⟩,
  ⟨14040, 14310, 1080, 1620, 1440, 1620, 795⟩,
  ⟨14040, 14130, 1800, 1980, 2160, 1980, 783⟩,
  ⟨14040, 14130, 2160, 1980, 2160, 2340, 803⟩,
  ⟨14040, 14310, 2160, 2700, 2880, 2700, 784⟩,
  ⟨14040, 14310, 2880, 2700, 3240, 2700, 796⟩,
  ⟨14040, 14310, 3240, 2700, 3240, 2970, 804⟩,
  ⟨14040, 14400, 3240, 2880, 3240, 3600, 805⟩,
  ⟨14040, 14310, 3240, 3510, 3240, 3780, 806⟩,
  ⟨14040, 14310, 3240, 3780, 3600, 3780, 789⟩,
  ⟨14040, 14310, 5040, 4860, 5400, 4860, 797⟩,
  ⟨14040, 14310, 5400, 4860, 5400, 5130, 807⟩,
  ⟨14040, 14400, 5400, 5040, 5400, 5760, 808⟩,
  ⟨14040, 14310, 5400, 5670, 5400, 5940, 809⟩,
  ⟨14040, 14310, 5400, 5940, 6480, 5940, 785⟩,
  ⟨14040, 14130, 6480, 6300, 6480, 6660, 810⟩,
  ⟨14040, 14130, 6480, 6660, 6840, 6660, 786⟩,
  ⟨14040, 14130, 6840, 6660, 7560, 7380, 793⟩,
  ⟨14040, 14310, 7560, 7020, 7560, 7290, 811⟩,
  ⟨14040, 14400, 7560, 7200, 7560, 7920, 812⟩,
  ⟨14040, 14760, 7560, 8280, 8160, 8640, 787⟩,
  ⟨14130, 14310, 1500, 1620, 1980, 1620, 792⟩,
  ⟨14130, 14310, 1980, 1620, 1980, 2340, 813⟩,
  ⟨14130, 14310, 1980, 2340, 2340, 2700, 803⟩,
  ⟨14130, 14310, 6300, 5940, 6660, 6300, 810⟩,
  ⟨14130, 14310, 6660, 6300, 6660, 7020, 814⟩,
  ⟨14130, 14310, 6660, 7020, 7380, 7020, 793⟩,
  ⟨14220, 14490, 0, 0, 0, 180, 815⟩,
  ⟨14220, 14490, 0, 180, 360, 180, 770⟩,
  ⟨14220, 14580, 8400, 8640, 8640, 8640, 787⟩,
  ⟨14310, 14400, 1350, 1440, 1620, 1440, 802⟩,
  ⟨14310, 14400, 1620, 1440, 1620, 1680, 816⟩,
  ⟨14310, 14580, 1620, 1800, 1620, 2160, 817⟩,
  ⟨14310, 14400, 1620, 1800, 2340, 2520, 813⟩,
  ⟨14310, 14400, 2340, 2520, 2700, 2520, 803⟩,
  ⟨14310, 14400, 2700, 2520, 2700, 2640, 818⟩,
  ⟨14310, 14400, 2700, 2640, 2700, 2880, 819⟩,
  ⟨14310, 14400, 2700, 2880, 2970, 2880, 804⟩,
  ⟨14310, 14715, 3510, 3915, 3780, 4050, 806⟩,
  ⟨14310, 14580, 3780, 3960, 3780, 4320, 820⟩,
  ⟨14310, 14580, 3780, 4320, 4320, 4320, 750⟩,
  ⟨14310, 14580, 4320, 4320, 4860, 4320, 751⟩,
  ⟨14310, 14580, 4860, 4320, 4860, 4680, 821⟩,
  ⟨14310, 14715, 4860, 4590, 5130, 4725, 807⟩,
  ⟨14310, 14400, 5670, 5760, 5940, 5760, 809⟩,
  ⟨14310, 14400, 5940, 5760, 5940, 6120, 822⟩,
  ⟨14310, 14400, 5940, 6120, 6300, 6120, 810⟩,
  ⟨14310, 14400, 6300, 6120, 7020, 6840, 814⟩,
  ⟨14310, 14400, 7020, 6840, 7020, 7200, 823⟩,
  ⟨14310, 14400, 7020, 7200, 7290, 7200, 811⟩,
  ⟨14400, 14850, 840, 540, 1440, 540, 801⟩,
  ⟨14400, 14760, 1440, 720, 1440, 1800, 824⟩,
  ⟨14400, 14715, 1440, 1755, 1680, 1890, 816⟩,
  ⟨14400, 14580, 1800, 2160, 2520, 2160, 813⟩,
  ⟨14400, 14445, 2520, 2430, 2520, 2610, 825⟩,
  ⟨14400, 14445, 2520, 2610, 2640, 2610, 818⟩,
  ⟨14400, 14445, 2640, 2610, 2880, 2835, 819⟩,
  ⟨14400, 14520, 2880, 2760, 2880, 3120, 826⟩,
  ⟨14400, 14760, 2880, 3600, 3600, 3960, 805⟩,
  ⟨14400, 14760, 5040, 4680, 5760, 5040, 808⟩,
  ⟨14400, 14520, 5760, 5520, 5760, 5880, 827⟩,
  ⟨14400, 14520, 5760, 5880, 6120, 5880, 822⟩,
  ⟨14400, 14520, 6120, 5880, 6120, 6360, 828⟩,
  ⟨14400, 14580, 6120, 6480, 6840, 6480, 814⟩,
  ⟨14400, 14580, 6840, 6480, 7200, 7020, 823⟩,
  ⟨14400, 14760, 7200, 6840, 7200, 7920, 829⟩,
  ⟨14400, 14880, 7200, 8160, 7920, 8400, 812⟩,
  ⟨14445, 14580, 2430, 2160, 2610, 2520, 825⟩,
  ⟨14445, 14520, 2610, 2560, 2610, 2760, 830⟩,
  ⟨14445, 14520, 2610, 2760, 2835, 2760, 819⟩,
  ⟨14490, 14580, 0, 0, 180, 120, 815⟩,
  ⟨14490, 14670, 180, 60, 180, 300, 831⟩,
  ⟨14490, 14760, 180, 360, 540, 360, 794⟩,
  ⟨14520, 14715, 2560, 2430, 2760, 2565, 830⟩,
  ⟨14520, 14760, 2760, 2520, 2760, 3240, 832⟩,
  ⟨14520, 14850, 2760, 3420, 3120, 3780, 826⟩,
  ⟨14520, 14850, 5520, 4860, 5880, 5220, 827⟩,
  ⟨14520, 14760, 5880, 5400, 5880, 6120, 833⟩,
  ⟨14520, 14580, 5880, 5940, 6360, 6480, 828⟩,
  ⟨14580, 14670, 0, 0, 0, 60, 834⟩,
  ⟨14580, 14670, 0, 60, 120, 60, 815⟩,
  ⟨14580, 14715, 1800, 1890, 2160, 1890, 817⟩,
  ⟨14580, 14715, 2160, 1890, 2160, 2430, 835⟩,
  ⟨14580, 14715, 2160, 2430, 2520, 2430, 825⟩,
  ⟨14580, 14715, 3960, 4050, 4320, 4050, 820⟩,
  ⟨14580, 14715, 4320, 4050, 4320, 4320, 836⟩,
  ⟨14580, 14715, 4320, 4320, 4320, 4590, 837⟩,
  ⟨14580, 14715, 4320, 4590, 4680, 4590, 821⟩,
  ⟨14580, 14760, 5940, 6120, 6480, 6120, 828⟩,
  ⟨14580, 14760, 6480, 6120, 6480, 6840, 838⟩,
  ⟨14580, 14760, 6480, 6840, 7020, 6840, 823⟩,
  ⟨14580, 14760, 8520, 8640, 8640, 8640, 791⟩,
  ⟨14670, 14760, 0, 0, 60, 0, 834⟩,
  ⟨14670, 14760, 60, 0, 60, 120, 839⟩,
  ⟨14670, 14760, 60, 120, 300, 360, 831⟩,
  ⟨14715, 14760, 1755, 1800, 1890, 1800, 816⟩,
  ⟨14715, 14760, 1890, 1800, 1890, 1920, 840⟩
]

private def trapTable_chunk_18 : List TrapSpec := [
  ⟨14715, 15120, 1890, 2160, 2430, 2160, 835⟩,
  ⟨14715, 14760, 2430, 2400, 2430, 2520, 841⟩,
  ⟨14715, 14760, 2430, 2520, 2565, 2520, 830⟩,
  ⟨14715, 14760, 3915, 3960, 4050, 3960, 806⟩,
  ⟨14715, 14760, 4050, 3960, 4050, 4080, 842⟩,
  ⟨14715, 15120, 4050, 4320, 4320, 4320, 836⟩,
  ⟨14715, 15120, 4320, 4320, 4590, 4320, 837⟩,
  ⟨14715, 14760, 4590, 4560, 4590, 4680, 843⟩,
  ⟨14715, 14760, 4590, 4680, 4725, 4680, 807⟩,
  ⟨14760, 14880, 0, 0, 0, 120, 844⟩,
  ⟨14760, 14850, 0, 90, 120, 180, 839⟩,
  ⟨14760, 14850, 120, 180, 360, 180, 831⟩,
  ⟨14760, 14850, 360, 180, 360, 540, 845⟩,
  ⟨14760, 14850, 360, 540, 600, 540, 800⟩,
  ⟨14760, 14850, 720, 540, 1800, 1620, 824⟩,
  ⟨14760, 15120, 1800, 1080, 1800, 2160, 846⟩,
  ⟨14760, 15120, 1800, 2160, 1920, 2160, 840⟩,
  ⟨14760, 15120, 2400, 2160, 2520, 2160, 841⟩,
  ⟨14760, 15120, 2520, 2160, 2520, 3240, 847⟩,
  ⟨14760, 14940, 2520, 2880, 3240, 3600, 832⟩,
  ⟨14760, 14850, 3600, 3780, 3960, 3780, 805⟩,
  ⟨14760, 14850, 3960, 3780, 3960, 4050, 848⟩,
  ⟨14760, 15120, 3960, 4320, 4080, 4320, 842⟩,
  ⟨14760, 15120, 4560, 4320, 4680, 4320, 843⟩,
  ⟨14760, 14850, 4680, 4590, 4680, 4860, 849⟩,
  ⟨14760, 14850, 4680, 4860, 5040, 4860, 808⟩,
  ⟨14760, 14940, 5400, 5040, 6120, 5760, 833⟩,
  ⟨14760, 15120, 6120, 5400, 6120, 6480, 850⟩,
  ⟨14760, 15120, 6120, 6480, 6840, 6480, 838⟩,
  ⟨14760, 15120, 6840, 6480, 6840, 7560, 851⟩,
  ⟨14760, 14940, 6840, 7200, 7920, 8280, 829⟩,
  ⟨14760, 14880, 8280, 8400, 8640, 8400, 787⟩,
  ⟨14760, 14880, 8640, 8400, 8640, 8640, 852⟩,
  ⟨14850, 14880, 90, 120, 180, 120, 839⟩,
  ⟨14850, 14880, 180, 120, 180, 200, 853⟩,
  ⟨14850, 14940, 180, 240, 180, 360, 854⟩,
  ⟨14850, 14940, 180, 360, 540, 360, 845⟩,
  ⟨14850, 14940, 540, 360, 540, 480, 855⟩,
  ⟨14850, 14985, 540, 450, 540, 810, 856⟩,
  ⟨14850, 15120, 540, 1080, 1620, 1080, 824⟩,
  ⟨14850, 14940, 3420, 3600, 3780, 3600, 826⟩,
  ⟨14850, 14940, 3780, 3600, 3780, 3960, 857⟩,
  ⟨14850, 15120, 3780, 4320, 4050, 4320, 848⟩,
  ⟨14850, 15120, 4590, 4320, 4860, 4320, 849⟩,
  ⟨14850, 14940, 4860, 4680, 4860, 5040, 858⟩,
  ⟨14850, 14940, 4860, 5040, 5220, 5040, 827⟩,
  ⟨14880, 14940, 0, 0, 120, 0, 844⟩,
  ⟨14880, 14940, 120, 0, 120, 180, 859⟩,
  ⟨14880, 14985, 120, 225, 200, 270, 853⟩,
  ⟨14880, 14940, 8160, 8280, 8400, 8280, 812⟩,
  ⟨14880, 14940, 8400, 8280, 8400, 8460, 860⟩,
  ⟨14880, 14940, 8400, 8460, 8640, 8640, 852⟩,
  ⟨14940, 15000, 0, 0, 180, 240, 859⟩,
  ⟨14940, 14985, 240, 270, 360, 270, 854⟩,
  ⟨14940, 14985, 360, 270, 360, 450, 861⟩,
  ⟨14940, 14985, 360, 450, 480, 450, 855⟩,
  ⟨14940, 15120, 2880, 3240, 3600, 3240, 832⟩,
  ⟨14940, 15120, 3600, 3240, 3600, 3960, 862⟩,
  ⟨14940, 15120, 3600, 3960, 3960, 4320, 857⟩,
  ⟨14940, 15120, 4680, 4320, 5040, 4680, 858⟩,
  ⟨14940, 15120, 5040, 4680, 5040, 5400, 863⟩,
  ⟨14940, 15120, 5040, 5400, 5760, 5400, 833⟩,
  ⟨14940, 15210, 7200, 7740, 8280, 7740, 829⟩,
  ⟨14940, 15030, 8280, 8100, 8280, 8460, 864⟩,
  ⟨14940, 15000, 8280, 8400, 8460, 8520, 860⟩,
  ⟨14940, 15000, 8460, 8520, 8640, 8520, 852⟩,
  ⟨14940, 15000, 8640, 8520, 8640, 8640, 865⟩,
  ⟨14985, 15000, 225, 240, 270, 240, 853⟩,
  ⟨14985, 15000, 270, 240, 270, 280, 866⟩,
  ⟨14985, 15120, 270, 360, 450, 360, 861⟩,
  ⟨14985, 15120, 450, 360, 450, 720, 867⟩,
  ⟨14985, 15120, 450, 720, 810, 1080, 856⟩,
  ⟨15000, 15120, 0, 0, 240, 0, 859⟩,
  ⟨15000, 15120, 240, 0, 240, 360, 868⟩,
  ⟨15000, 15120, 240, 360, 280, 360, 866⟩,
  ⟨15000, 15030, 8400, 8460, 8520, 8460, 860⟩,
  ⟨15000, 15030, 8520, 8460, 8520, 8550, 869⟩,
  ⟨15000, 15120, 8520, 8640, 8640, 8640, 865⟩,
  ⟨15030, 15210, 8100, 7740, 8460, 8100, 864⟩,
  ⟨15030, 15120, 8460, 8280, 8460, 8640, 870⟩,
  ⟨15030, 15120, 8460, 8640, 8550, 8640, 869⟩,
  ⟨15120, 15240, 0, 0, 0, 120, 871⟩,
  ⟨15120, 15240, 0, 120, 360, 120, 868⟩,
  ⟨15120, 15240, 360, 120, 360, 600, 856⟩,
  ⟨15120, 15210, 360, 540, 720, 900, 867⟩,
  ⟨15120, 15210, 720, 900, 1080, 900, 856⟩,
  ⟨15120, 15210, 1080, 900, 1080, 1260, 872⟩,
  ⟨15120, 15390, 1080, 1620, 2160, 1620, 846⟩,
  ⟨15120, 15390, 2160, 1620, 2160, 2700, 873⟩,
  ⟨15120, 15390, 2160, 2700, 3240, 2700, 847⟩,
  ⟨15120, 15390, 3240, 2700, 3240, 3780, 874⟩,
  ⟨15120, 15210, 3240, 3420, 3960, 4140, 862⟩,
  ⟨15120, 15210, 3960, 4140, 4320, 4140, 857⟩,
  ⟨15120, 15210, 4320, 4140, 4320, 4230, 875⟩,
  ⟨15120, 15210, 4320, 4230, 4320, 4500, 876⟩,
  ⟨15120, 15210, 4320, 4500, 4680, 4500, 858⟩,
  ⟨15120, 15210, 4680, 4500, 5400, 5220, 863⟩,
  ⟨15120, 15390, 5400, 4860, 5400, 5940, 877⟩,
  ⟨15120, 15480, 5400, 6120, 6480, 6120, 850⟩,
  ⟨15120, 15480, 6480, 6120, 6480, 6840, 878⟩,
  ⟨15120, 15210, 6480, 6570, 7560, 7740, 851⟩,
  ⟨15120, 15300, 8280, 7920, 8640, 8640, 870⟩,
  ⟨15210, 15300, 540, 720, 900, 720, 867⟩,
  ⟨15210, 15300, 900, 720, 900, 1080, 879⟩,
  ⟨15210, 15390, 900, 1260, 1260, 1620, 872⟩,
  ⟨15210, 15390, 3420, 3780, 4140, 3780, 862⟩,
  ⟨15210, 15240, 4140, 4080, 4140, 4200, 880⟩,
  ⟨15210, 15240, 4140, 4200, 4230, 4200, 875⟩,
  ⟨15210, 15240, 4230, 4200, 4500, 4440, 876⟩,
  ⟨15210, 15300, 4500, 4320, 4500, 4680, 881⟩,
  ⟨15210, 15390, 4500, 4860, 5220, 4860, 863⟩,
  ⟨15210, 15600, 6570, 6960, 7740, 6960, 851⟩,
  ⟨15210, 15300, 7740, 7560, 7740, 7920, 882⟩,
  ⟨15210, 15300, 7740, 7920, 8100, 7920, 864⟩,
  ⟨15240, 15300, 0, 0, 120, 0, 871⟩,
  ⟨15240, 15300, 120, 0, 120, 180, 883⟩,
  ⟨15240, 15300, 120, 180, 600, 720, 856⟩,
  ⟨15240, 15390, 4080, 3780, 4200, 4050, 880⟩,
  ⟨15240, 15300, 4200, 4140, 4200, 4320, 884⟩,
  ⟨15240, 15300, 4200, 4320, 4440, 4320, 876⟩
]

private def trapTable_chunk_19 : List TrapSpec := [
  ⟨15300, 15480, 0, 0, 180, 360, 883⟩,
  ⟨15300, 15480, 180, 360, 720, 360, 856⟩,
  ⟨15300, 15480, 720, 360, 720, 1080, 872⟩,
  ⟨15300, 15480, 720, 1080, 1080, 1440, 879⟩,
  ⟨15300, 15480, 4140, 3960, 4320, 3960, 884⟩,
  ⟨15300, 15480, 4320, 3960, 4320, 4680, 885⟩,
  ⟨15300, 15390, 4320, 4500, 4680, 4860, 881⟩,
  ⟨15300, 15600, 7560, 6960, 7920, 7320, 882⟩,
  ⟨15300, 15480, 7920, 7560, 7920, 8280, 886⟩,
  ⟨15300, 15480, 7920, 8280, 8640, 8280, 870⟩,
  ⟨15300, 15480, 8640, 8280, 8640, 8640, 887⟩,
  ⟨15390, 15480, 1260, 1440, 1620, 1440, 872⟩,
  ⟨15390, 15480, 1620, 1440, 1620, 1800, 888⟩,
  ⟨15390, 15660, 1620, 2160, 2700, 2160, 873⟩,
  ⟨15390, 15660, 2700, 2160, 2700, 3240, 889⟩,
  ⟨15390, 15660, 2700, 3240, 3780, 3240, 874⟩,
  ⟨15390, 15480, 3780, 3600, 3780, 3960, 885⟩,
  ⟨15390, 15480, 3780, 3960, 4050, 3960, 880⟩,
  ⟨15390, 15480, 4500, 4680, 4860, 4680, 881⟩,
  ⟨15390, 15480, 4860, 4680, 4860, 5040, 890⟩,
  ⟨15390, 15480, 4860, 5040, 5940, 6120, 877⟩,
  ⟨15480, 15660, 0, 0, 360, 0, 883⟩,
  ⟨15480, 15660, 360, 0, 360, 540, 891⟩,
  ⟨15480, 15570, 360, 450, 1080, 1260, 872⟩,
  ⟨15480, 15570, 1080, 1260, 1440, 1260, 879⟩,
  ⟨15480, 15570, 1440, 1260, 1440, 1620, 892⟩,
  ⟨15480, 15660, 1440, 1800, 1800, 2160, 888⟩,
  ⟨15480, 15660, 3600, 3240, 4680, 4860, 885⟩,
  ⟨15480, 15840, 4680, 5040, 5040, 5760, 890⟩,
  ⟨15480, 15840, 5040, 5760, 6120, 5760, 877⟩,
  ⟨15480, 15750, 6120, 5850, 6120, 6660, 893⟩,
  ⟨15480, 15600, 6120, 6360, 6840, 6960, 878⟩,
  ⟨15480, 15720, 7560, 7080, 8280, 7800, 886⟩,
  ⟨15480, 15660, 8280, 7920, 8280, 8640, 894⟩,
  ⟨15480, 15660, 8280, 8640, 8640, 8640, 887⟩,
  ⟨15570, 15840, 450, 720, 1260, 720, 872⟩,
  ⟨15570, 15840, 1260, 720, 1260, 1800, 888⟩,
  ⟨15570, 15750, 1260, 1620, 1620, 1980, 892⟩,
  ⟨15600, 15750, 6360, 6660, 6960, 6660, 878⟩,
  ⟨15600, 15720, 6960, 6720, 6960, 7080, 895⟩,
  ⟨15600, 15720, 6960, 7080, 7320, 7080, 882⟩,
  ⟨15660, 15930, 0, 0, 0, 540, 896⟩,
  ⟨15660, 15840, 0, 360, 540, 720, 891⟩,
  ⟨15660, 15750, 1800, 1980, 2160, 1980, 888⟩,
  ⟨15660, 15750, 2160, 1980, 2160, 2340, 897⟩,
  ⟨15660, 15930, 2160, 2700, 3240, 2700, 889⟩,
  ⟨15660, 15930, 3240, 2700, 3240, 3780, 898⟩,
  ⟨15660, 16200, 3240, 4320, 4860, 5400, 885⟩,
  ⟨15660, 15960, 7920, 7320, 8640, 8040, 894⟩,
  ⟨15660, 16200, 8640, 7560, 8640, 8640, 899⟩,
  ⟨15720, 15750, 6720, 6660, 7080, 7020, 895⟩,
  ⟨15720, 15840, 7080, 6840, 7080, 7200, 900⟩,
  ⟨15720, 15960, 7080, 7320, 7800, 7320, 886⟩,
  ⟨15750, 15840, 1620, 1800, 1980, 1800, 892⟩,
  ⟨15750, 15840, 1980, 1800, 1980, 2160, 901⟩,
  ⟨15750, 15930, 1980, 2340, 2340, 2700, 897⟩,
  ⟨15750, 15840, 5850, 5760, 6660, 6480, 893⟩,
  ⟨15750, 15840, 6660, 6480, 6660, 6840, 902⟩,
  ⟨15750, 15840, 6660, 6840, 7020, 6840, 895⟩,
  ⟨15840, 15930, 360, 540, 720, 540, 891⟩,
  ⟨15840, 15930, 720, 540, 720, 810, 903⟩,
  ⟨15840, 16200, 720, 1080, 1800, 1080, 888⟩,
  ⟨15840, 16110, 1800, 1260, 1800, 2340, 897⟩,
  ⟨15840, 16020, 1800, 2160, 2160, 2520, 901⟩,
  ⟨15840, 16200, 5040, 5400, 5760, 5400, 890⟩,
  ⟨15840, 16020, 5760, 5580, 5760, 6120, 904⟩,
  ⟨15840, 16020, 5760, 6120, 6480, 6120, 893⟩,
  ⟨15840, 16020, 6480, 6120, 6840, 6480, 902⟩,
  ⟨15840, 16020, 6840, 6480, 6840, 7200, 905⟩,
  ⟨15840, 15960, 6840, 7080, 7200, 7320, 900⟩,
  ⟨15930, 16200, 0, 0, 540, 0, 896⟩,
  ⟨15930, 16200, 540, 0, 540, 1080, 897⟩,
  ⟨15930, 16200, 540, 1080, 810, 1080, 903⟩,
  ⟨15930, 16020, 2340, 2520, 2700, 2520, 897⟩,
  ⟨15930, 16560, 2700, 3960, 3780, 5040, 898⟩,
  ⟨15960, 16020, 7080, 7200, 7320, 7200, 900⟩,
  ⟨15960, 16020, 7320, 7200, 7320, 7380, 906⟩,
  ⟨15960, 16200, 7320, 7560, 8040, 7560, 894⟩,
  ⟨16020, 16110, 2160, 2340, 2520, 2340, 901⟩,
  ⟨16020, 16110, 2520, 2340, 2520, 2700, 907⟩,
  ⟨16020, 16200, 5580, 5400, 6120, 5760, 904⟩,
  ⟨16020, 16110, 6120, 5940, 6120, 6300, 908⟩,
  ⟨16020, 16110, 6120, 6300, 6480, 6300, 902⟩,
  ⟨16020, 16110, 6480, 6300, 7200, 7020, 905⟩,
  ⟨16020, 16200, 7200, 6840, 7200, 7560, 909⟩,
  ⟨16020, 16200, 7200, 7560, 7380, 7560, 906⟩,
  ⟨16110, 16200, 1260, 1080, 2340, 2160, 897⟩,
  ⟨16110, 16920, 2340, 3960, 2700, 4320, 907⟩,
  ⟨16110, 16320, 5940, 5520, 6300, 5880, 908⟩,
  ⟨16110, 16290, 6300, 5940, 6300, 6660, 910⟩,
  ⟨16110, 16290, 6300, 6660, 7020, 6660, 905⟩,
  ⟨16200, 17280, 0, 0, 2160, 0, 897⟩,
  ⟨16200, 16560, 4320, 5040, 5400, 5040, 885⟩,
  ⟨16200, 16320, 5400, 5280, 5400, 5520, 911⟩,
  ⟨16200, 16320, 5400, 5520, 5760, 5520, 904⟩,
  ⟨16200, 16290, 6840, 6660, 7560, 7470, 909⟩,
  ⟨16200, 16560, 7560, 7200, 7560, 7920, 912⟩,
  ⟨16200, 16560, 7560, 7920, 8640, 7920, 899⟩,
  ⟨16200, 16560, 8640, 7920, 8640, 8640, 913⟩,
  ⟨16290, 16440, 5940, 5640, 6660, 6360, 910⟩,
  ⟨16290, 16560, 6660, 6120, 6660, 7200, 914⟩,
  ⟨16290, 16560, 6660, 7200, 7470, 7200, 909⟩,
  ⟨16320, 16560, 5280, 5040, 5520, 5040, 911⟩,
  ⟨16320, 16440, 5520, 5280, 5520, 5640, 915⟩,
  ⟨16320, 16440, 5520, 5640, 5880, 5640, 908⟩,
  ⟨16440, 16560, 5280, 5040, 5640, 5400, 915⟩,
  ⟨16440, 16650, 5640, 5220, 5640, 5850, 916⟩,
  ⟨16440, 16680, 5640, 5880, 6360, 5880, 910⟩,
  ⟨16560, 16830, 3960, 4500, 5040, 4500, 898⟩,
  ⟨16560, 16830, 5040, 4500, 5040, 4770, 917⟩,
  ⟨16560, 16650, 5040, 4950, 5040, 5220, 918⟩,
  ⟨16560, 16650, 5040, 5220, 5400, 5220, 915⟩,
  ⟨16560, 16680, 6120, 5880, 7200, 7080, 914⟩,
  ⟨16560, 16740, 7200, 7020, 7200, 7560, 919⟩,
  ⟨16560, 16740, 7200, 7560, 7920, 7560, 912⟩,
  ⟨16560, 16740, 7920, 7560, 7920, 8100, 920⟩,
  ⟨16560, 17280, 7920, 8640, 8640, 8640, 913⟩,
  ⟨16650, 16920, 4950, 4680, 5220, 4680, 918⟩,
  ⟨16650, 16830, 5220, 4860, 5220, 5580, 921⟩,
  ⟨16650, 16680, 5220, 5280, 5850, 5880, 916⟩
]

private def trapTable_chunk_20 : List TrapSpec := [
  ⟨16680, 16830, 5280, 5580, 5880, 5580, 916⟩,
  ⟨16680, 16830, 5880, 5580, 5880, 6030, 922⟩,
  ⟨16680, 17280, 5880, 6480, 7080, 6480, 914⟩,
  ⟨16740, 17280, 7020, 6480, 7560, 6480, 919⟩,
  ⟨16740, 17280, 7560, 8640, 8100, 8640, 920⟩,
  ⟨16830, 16920, 4500, 4320, 4500, 4680, 921⟩,
  ⟨16830, 16920, 4500, 4680, 4770, 4680, 917⟩,
  ⟨16830, 16920, 4860, 4680, 5580, 5400, 921⟩,
  ⟨16830, 17280, 5580, 6480, 6030, 6480, 922⟩,
  ⟨16920, 17280, 3960, 4680, 4320, 4680, 907⟩,
  ⟨16920, 17280, 4320, 4680, 5400, 4680, 921⟩
]

def trapTable : List TrapSpec := ((((trapTable_chunk_0 ++ trapTable_chunk_1) ++ (trapTable_chunk_2 ++ (trapTable_chunk_3 ++ trapTable_chunk_4))) ++ ((trapTable_chunk_5 ++ trapTable_chunk_6) ++ (trapTable_chunk_7 ++ (trapTable_chunk_8 ++ trapTable_chunk_9)))) ++ (((trapTable_chunk_10 ++ trapTable_chunk_11) ++ (trapTable_chunk_12 ++ (trapTable_chunk_13 ++ trapTable_chunk_14))) ++ ((trapTable_chunk_15 ++ (trapTable_chunk_16 ++ trapTable_chunk_17)) ++ (trapTable_chunk_18 ++ (trapTable_chunk_19 ++ trapTable_chunk_20)))))


private theorem cert_witness_tree_wf : witnessTree.wf = true := by decide
private theorem cert_profile_tree_wf : profileTree.wf = true := by decide
private theorem witnessTable_length_eq : witnessTable.length = 204 := by
  unfold witnessTable; rw [BTree.toList_length]; decide
private theorem profileTable_length_eq : profileTable.length = 923 := by
  unfold profileTable; rw [BTree.toList_length]; decide

def getWitness (wi : Nat) : WitnessSpec :=
  witnessTree.getD ⟨0, 0, 0, 4, 1, 1, 0, 0, 0⟩ wi

def getGeom (wi : Nat) : WGeom :=
  geomTree.getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩ wi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_geoms_eq :
    (List.range 204).all (fun i => wGeomEq (getGeom i) (wToGeom (getWitness i))) = true := by decide

private theorem getGeom_eq (wi : Nat) (hwi : wi < 204) :
    getGeom wi = wToGeom (getWitness wi) := by
  have hall := List.all_eq_true.mp cert_geoms_eq
  exact wGeomEq_sound _ _ (hall wi (List.mem_range.mpr hwi))

def getProfileTarget (pid : Nat) : Nat :=
  (profileTree.getD (0, []) pid).1

def getProfileWids (pid : Nat) : List Nat :=
  (profileTree.getD (0, []) pid).2

def getProfileWitnesses (pid : Nat) : List WitnessSpec :=
  (getProfileWids pid).map getWitness

def profileOk (p : Nat × List Nat) : Bool :=
  p.2.all (fun wi => decide (wi < 204)) &&
  (crtCountFast (p.2.map getWitness) == p.1)

def trapCornersOk (T : TrapSpec) : Bool :=
  trapValid T &&
  decide (T.profId < 923) &&
  (getProfileWids T.profId).all fun wi =>
    geomCornerOk4 (getGeom wi) T.x0 T.y0l T.y0h T.x1 T.y1l T.y1h

def checkDisjointAfter (T : TrapSpec) : List TrapSpec → Bool
  | [] => true
  | U :: rest =>
    if T.x1 <= U.x0 then true
    else trapsDisjoint T U && checkDisjointAfter T rest

def isSortedX0 : List TrapSpec → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.x0 <= b.x0) && isSortedX0 (b :: rest)

def allTrapsDisjointLoop : List TrapSpec → Bool
  | [] => true
  | T :: rest => checkDisjointAfter T rest && allTrapsDisjointLoop rest

def checkDisjointList : List TrapSpec → Nat → Bool
  | [], _ => true
  | _, 0 => true
  | T :: rest, c + 1 => checkDisjointAfter T rest && checkDisjointList rest c

def allTrapsDisjoint : Bool :=
  isSortedX0 trapTable && allTrapsDisjointLoop trapTable

def weightedAreaSum : List TrapSpec → Nat
  | [] => 0
  | T :: rest =>
    (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) * getProfileTarget T.profId +
    weightedAreaSum rest

private theorem weightedAreaSum_append (a b : List TrapSpec) :
    weightedAreaSum (a ++ b) = weightedAreaSum a + weightedAreaSum b := by
  induction a with
  | nil => simp [weightedAreaSum]
  | cons x xs ih => simp only [List.cons_append, weightedAreaSum, ih, Nat.add_assoc]

private theorem list_all_drop_step {α : Type} (p : α → Bool) (xs : List α) (k c : Nat)
    (h1 : ((xs.drop k).take c).all p = true)
    (h2 : (xs.drop (k + c)).all p = true) :
    (xs.drop k).all p = true := by
  have htake := List.take_append_drop c (xs.drop k)
  rw [List.drop_drop] at htake
  rw [← htake, List.all_append, h1, h2]; rfl

private theorem allTrapsDisjointLoop_drop_step (xs : List TrapSpec) (k c : Nat)
    (h1 : checkDisjointList (xs.drop k) c = true)
    (h2 : allTrapsDisjointLoop (xs.drop (k + c)) = true) :
    allTrapsDisjointLoop (xs.drop k) = true := by
  induction c generalizing k with
  | zero => simpa using h2
  | succ c ih =>
    cases hdrop : xs.drop k with
    | nil => simp [allTrapsDisjointLoop]
    | cons T rest =>
      rw [hdrop] at h1
      unfold checkDisjointList at h1
      simp only [Bool.and_eq_true] at h1
      have hrest : rest = xs.drop (k + 1) := by
        have := congrArg (List.drop 1) hdrop
        rw [List.drop_drop] at this
        simpa using this.symm
      rw [hrest] at h1
      have ih_res := ih (k + 1) h1.2 (by rw [show k + 1 + c = k + (c + 1) by omega]; exact h2)
      unfold allTrapsDisjointLoop
      rw [hrest, h1.1, ih_res]; rfl

-- Chunked pure-kernel `decide` certificates (ZERO `native_decide`, ZERO external axioms!)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_0 : witnessTable_chunk_0.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_1 : witnessTable_chunk_1.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_2 : witnessTable_chunk_2.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_3 : witnessTable_chunk_3.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_4 : witnessTable_chunk_4.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_5 : witnessTable_chunk_5.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_6 : witnessTable_chunk_6.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_7 : witnessTable_chunk_7.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_8 : witnessTable_chunk_8.all witnessWellFormed = true := by decide

theorem cert_witnesses_wf : witnessTable.all witnessWellFormed = true := by
  refine BTree.allCheck_sound witnessWellFormed witnessTree ?_
  simp only [witnessTree, BTree.allCheck, cert_wf_0, cert_wf_1, cert_wf_2, cert_wf_3, cert_wf_4, cert_wf_5, cert_wf_6, cert_wf_7, cert_wf_8]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_0 : profileTable_chunk_0.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_1 : profileTable_chunk_1.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_2 : profileTable_chunk_2.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_3 : profileTable_chunk_3.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_4 : profileTable_chunk_4.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_5 : profileTable_chunk_5.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_6 : profileTable_chunk_6.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_7 : profileTable_chunk_7.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_8 : profileTable_chunk_8.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_9 : profileTable_chunk_9.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_10 : profileTable_chunk_10.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_11 : profileTable_chunk_11.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_12 : profileTable_chunk_12.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_13 : profileTable_chunk_13.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_14 : profileTable_chunk_14.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_15 : profileTable_chunk_15.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_16 : profileTable_chunk_16.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_17 : profileTable_chunk_17.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_18 : profileTable_chunk_18.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_19 : profileTable_chunk_19.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_20 : profileTable_chunk_20.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_21 : profileTable_chunk_21.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_22 : profileTable_chunk_22.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_23 : profileTable_chunk_23.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_24 : profileTable_chunk_24.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_25 : profileTable_chunk_25.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_26 : profileTable_chunk_26.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_27 : profileTable_chunk_27.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_28 : profileTable_chunk_28.all profileOk = true := by decide

theorem cert_profiles_ok : profileTable.all profileOk = true := by
  refine BTree.allCheck_sound profileOk profileTree ?_
  simp only [profileTree, BTree.allCheck, cert_prof_0, cert_prof_1, cert_prof_2, cert_prof_3, cert_prof_4, cert_prof_5, cert_prof_6, cert_prof_7, cert_prof_8, cert_prof_9, cert_prof_10, cert_prof_11, cert_prof_12, cert_prof_13, cert_prof_14, cert_prof_15, cert_prof_16, cert_prof_17, cert_prof_18, cert_prof_19, cert_prof_20, cert_prof_21, cert_prof_22, cert_prof_23, cert_prof_24, cert_prof_25, cert_prof_26, cert_prof_27, cert_prof_28]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_0 : trapTable_chunk_0.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_1 : trapTable_chunk_1.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_2 : trapTable_chunk_2.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_3 : trapTable_chunk_3.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_4 : trapTable_chunk_4.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_5 : trapTable_chunk_5.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_6 : trapTable_chunk_6.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_7 : trapTable_chunk_7.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_8 : trapTable_chunk_8.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_9 : trapTable_chunk_9.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_10 : trapTable_chunk_10.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_11 : trapTable_chunk_11.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_12 : trapTable_chunk_12.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_13 : trapTable_chunk_13.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_14 : trapTable_chunk_14.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_15 : trapTable_chunk_15.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_16 : trapTable_chunk_16.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_17 : trapTable_chunk_17.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_18 : trapTable_chunk_18.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_19 : trapTable_chunk_19.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_20 : trapTable_chunk_20.all trapCornersOk = true := by decide

theorem cert_traps_corners : trapTable.all trapCornersOk = true := by
  simp only [trapTable, List.all_append, cert_cor_0, cert_cor_1, cert_cor_2, cert_cor_3, cert_cor_4, cert_cor_5, cert_cor_6, cert_cor_7, cert_cor_8, cert_cor_9, cert_cor_10, cert_cor_11, cert_cor_12, cert_cor_13, cert_cor_14, cert_cor_15, cert_cor_16, cert_cor_17, cert_cor_18, cert_cor_19, cert_cor_20]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_0 : checkDisjointList (trapTable.drop 0) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_1 : checkDisjointList (trapTable.drop 120) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_2 : checkDisjointList (trapTable.drop 240) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_3 : checkDisjointList (trapTable.drop 360) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_4 : checkDisjointList (trapTable.drop 480) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_5 : checkDisjointList (trapTable.drop 600) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_6 : checkDisjointList (trapTable.drop 720) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_7 : checkDisjointList (trapTable.drop 840) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_8 : checkDisjointList (trapTable.drop 960) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_9 : checkDisjointList (trapTable.drop 1080) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_10 : checkDisjointList (trapTable.drop 1200) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_11 : checkDisjointList (trapTable.drop 1320) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_12 : checkDisjointList (trapTable.drop 1440) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_13 : checkDisjointList (trapTable.drop 1560) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_14 : checkDisjointList (trapTable.drop 1680) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_15 : checkDisjointList (trapTable.drop 1800) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_16 : checkDisjointList (trapTable.drop 1920) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_17 : checkDisjointList (trapTable.drop 2040) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_18 : checkDisjointList (trapTable.drop 2160) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_19 : checkDisjointList (trapTable.drop 2280) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_20 : checkDisjointList (trapTable.drop 2400) 11 = true := by decide

set_option maxRecDepth 8000 in
private theorem trapTable_length_eq : trapTable.length = 2411 := by
  simp only [trapTable, List.length_append]; decide

set_option maxRecDepth 8000 in
theorem cert_traps_disjoint_loop : allTrapsDisjointLoop trapTable = true := by
  have h0 : allTrapsDisjointLoop (trapTable.drop 0) = true := by
    refine allTrapsDisjointLoop_drop_step trapTable 0 120 cert_disj_0 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 120 120 cert_disj_1 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 240 120 cert_disj_2 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 360 120 cert_disj_3 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 480 120 cert_disj_4 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 600 120 cert_disj_5 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 720 120 cert_disj_6 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 840 120 cert_disj_7 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 960 120 cert_disj_8 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1080 120 cert_disj_9 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1200 120 cert_disj_10 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1320 120 cert_disj_11 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1440 120 cert_disj_12 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1560 120 cert_disj_13 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1680 120 cert_disj_14 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1800 120 cert_disj_15 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 1920 120 cert_disj_16 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2040 120 cert_disj_17 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2160 120 cert_disj_18 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2280 120 cert_disj_19 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2400 11 cert_disj_20 ?_
    have hlen : trapTable.length ≤ 2411 := by
      rw [trapTable_length_eq]; exact Nat.le_refl _
    rw [List.drop_eq_nil_of_le hlen]; rfl
  simpa using h0


set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem cert_sorted_x0 : isSortedX0 trapTable = true := by decide

theorem cert_traps_disjoint : allTrapsDisjoint = true := by
  unfold allTrapsDisjoint
  rw [cert_sorted_x0, cert_traps_disjoint_loop]; rfl

set_option maxRecDepth 8000 in
private theorem cert_area_0 : weightedAreaSum trapTable_chunk_0 = 1796641819200 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_1 : weightedAreaSum trapTable_chunk_1 = 941598341280 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_2 : weightedAreaSum trapTable_chunk_2 = 916214237280 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_3 : weightedAreaSum trapTable_chunk_3 = 881809815168 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_4 : weightedAreaSum trapTable_chunk_4 = 742579586496 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_5 : weightedAreaSum trapTable_chunk_5 = 753240009456 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_6 : weightedAreaSum trapTable_chunk_6 = 599347314576 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_7 : weightedAreaSum trapTable_chunk_7 = 409655947392 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_8 : weightedAreaSum trapTable_chunk_8 = 538809874560 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_9 : weightedAreaSum trapTable_chunk_9 = 452220238656 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_10 : weightedAreaSum trapTable_chunk_10 = 407973039552 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_11 : weightedAreaSum trapTable_chunk_11 = 412327882944 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_12 : weightedAreaSum trapTable_chunk_12 = 558137114352 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_13 : weightedAreaSum trapTable_chunk_13 = 405868336848 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_14 : weightedAreaSum trapTable_chunk_14 = 380456094528 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_15 : weightedAreaSum trapTable_chunk_15 = 521515560672 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_16 : weightedAreaSum trapTable_chunk_16 = 376101798912 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_17 : weightedAreaSum trapTable_chunk_17 = 411170486688 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_18 : weightedAreaSum trapTable_chunk_18 = 290024971200 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_19 : weightedAreaSum trapTable_chunk_19 = 387987840000 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_20 : weightedAreaSum trapTable_chunk_20 = 18489600000 := by decide

theorem cert_weighted_area : weightedAreaSum trapTable = 12202169909760 := by
  simp only [trapTable, weightedAreaSum_append, cert_area_0, cert_area_1, cert_area_2, cert_area_3, cert_area_4, cert_area_5, cert_area_6, cert_area_7, cert_area_8, cert_area_9, cert_area_10, cert_area_11, cert_area_12, cert_area_13, cert_area_14, cert_area_15, cert_area_16, cert_area_17, cert_area_18, cert_area_19, cert_area_20]


private theorem sorted_x0_le :
    ∀ {a : TrapSpec} {xs : List TrapSpec},
      isSortedX0 (a :: xs) = true → ∀ b ∈ xs, a.x0 ≤ b.x0
  | _, [], _, _, h => by cases h
  | a, b :: rest, hs, c, hc => by
    unfold isSortedX0 at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact hs.1
    · exact Nat.le_trans hs.1 (sorted_x0_le hs.2 c hrest)

private theorem checkDisjointAfter_sound :
    ∀ {T : TrapSpec} {xs : List TrapSpec},
      isSortedX0 xs = true → checkDisjointAfter T xs = true →
      ∀ U ∈ xs, trapsDisjoint T U = true
  | _, [], _, _, _, h => by cases h
  | T, U :: rest, hsort, hchk, V, hV => by
    unfold checkDisjointAfter at hchk
    by_cases hsep : T.x1 ≤ U.x0
    · rcases List.mem_cons.mp hV with rfl | hrest
      · unfold trapsDisjoint; simp [hsep]
      · have hle := sorted_x0_le hsort V hrest
        have hsepV : T.x1 ≤ V.x0 := Nat.le_trans hsep hle
        unfold trapsDisjoint; simp [hsepV]
    · simp only [hsep, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hV with rfl | hrest
      · exact hchk.1
      · have hsort' : isSortedX0 rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ => unfold isSortedX0 at hsort; exact (Bool.and_eq_true _ _ |>.mp hsort).2
        exact checkDisjointAfter_sound hsort' hchk.2 V hrest

def trapSums (n : Nat) (T : TrapSpec) : List Nat :=
  let t := tParam n
  let res := profileResidues (getProfileWitnesses T.profId)
  (trapTiles T t).flatMap fun tile =>
    res.map fun qr => 192 * t * (240 * tile.1 + qr.1) + (240 * tile.2 + qr.2)

def allTrapSums (n : Nat) (ts : List TrapSpec) : List Nat :=
  ts.flatMap (trapSums n)

private theorem encode_inj (t u1 v1 q1 r1 u2 v2 q2 r2 : Nat)
    (hq1 : q1 < 240) (hr1 : r1 < 240) (hq2 : q2 < 240) (hr2 : r2 < 240)
    (h1r : 240 * v1 + r1 < 192 * t) (h2r : 240 * v2 + r2 < 192 * t)
    (heq : 192 * t * (240 * u1 + q1) + (240 * v1 + r1) =
           192 * t * (240 * u2 + q2) + (240 * v2 + r2)) :
    u1 = u2 ∧ v1 = v2 ∧ q1 = q2 ∧ r1 = r2 := by
  have hQ : 240 * u1 + q1 = 240 * u2 + q2 := by
    have hpos : 0 < 192 * t := by omega
    have hdiv := congrArg (· / (192 * t)) heq
    have hL : (192 * t * (240 * u1 + q1) + (240 * v1 + r1)) / (192 * t) = 240 * u1 + q1 := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1r]; omega
    have hR : (192 * t * (240 * u2 + q2) + (240 * v2 + r2)) / (192 * t) = 240 * u2 + q2 := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h2r]; omega
    omega
  have hR : 240 * v1 + r1 = 240 * v2 + r2 := by rw [hQ] at heq; omega
  omega

private theorem getWitness_wf (wi : Nat) (hwi : wi < witnessTable.length) :
    witnessWellFormed (getWitness wi) = true := by
  have hall := List.all_eq_true.mp cert_witnesses_wf
  unfold getWitness
  have hisz : wi < witnessTree.size := by rwa [← BTree.toList_length]
  have hmem : witnessTree.getD ⟨0, 0, 0, 4, 1, 1, 0, 0, 0⟩ wi ∈ witnessTable :=
    BTree.getD_mem _ witnessTree wi cert_witness_tree_wf hisz
  exact hall _ hmem

private theorem profile_props (pid : Nat) (hpid : pid < profileTable.length) :
    (∀ w ∈ getProfileWitnesses pid, witnessWellFormed w = true) ∧
    crtCount (getProfileWitnesses pid) = getProfileTarget pid := by
  have hall := List.all_eq_true.mp cert_profiles_ok
  have hisz : pid < profileTree.size := by rwa [← BTree.toList_length]
  have hmem : profileTree.getD (0, []) pid ∈ profileTable :=
    BTree.getD_mem _ profileTree pid cert_profile_tree_wf hisz
  have hp := hall _ hmem
  unfold profileOk at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  constructor
  · intro w hw
    unfold getProfileWitnesses getProfileWids at hw
    rcases List.mem_map.mp hw with ⟨wi, hwi, rfl⟩
    have hwilt : wi < witnessTable.length := by
      have := List.all_eq_true.mp hp.1 wi hwi
      simp only [decide_eq_true_eq] at this
      rw [witnessTable_length_eq]; exact this
    exact getWitness_wf wi hwilt
  · rw [← crtCountFast_eq]; exact hp.2

private theorem wMacroI_eq_hoisted (w : WitnessSpec) (x y : Int) :
    let u := famOfId w.uid; let v := famOfId w.vid
    let al := v.D / 192; let be := u.D / 192; let ga := (v.A - u.A) / 192
    let db := v.B - u.B; let ev := v.E; let eu := u.E
    let sgn := if 0 < be * ev - al * eu then (1 : Int) else -1
    (sgn * al) * y - (sgn * ev * x - sgn * (al * ((192 * w.delta - db) * 45) + ev * (ga * 45))) =
    wMacroI w 45 x y := by
  unfold wMacroI wSgn wDet wAl wBe wGa wdB wEV wEU; dsimp only; grind

private theorem wMacroJ_eq_hoisted (w : WitnessSpec) (x y : Int) :
    let u := famOfId w.uid; let v := famOfId w.vid
    let al := v.D / 192; let be := u.D / 192; let ga := (v.A - u.A) / 192
    let db := v.B - u.B; let ev := v.E; let eu := u.E
    let sgn := if 0 < be * ev - al * eu then (1 : Int) else -1
    (sgn * be) * y - (sgn * eu * x - sgn * (be * ((192 * w.delta - db) * 45) + eu * (ga * 45))) =
    wMacroJ w 45 x y := by
  unfold wMacroJ wSgn wDet wAl wBe wGa wdB wEV wEU; dsimp only; grind

private theorem wCornerOk4_sound (w : WitnessSpec) (x0 y0l y0h x1 y1l y1h : Int)
    (h : wCornerOk4 w x0 y0l y0h x1 y1l y1h = true) :
    wCornerOk w x0 y0l = true ∧ wCornerOk w x0 y0h = true ∧
    wCornerOk w x1 y1l = true ∧ wCornerOk w x1 y1h = true := by
  unfold wCornerOk4 at h; dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have h0l := h.1.1.1; have h0h := h.1.1.2; have h1l := h.1.2; have h1h := h.2
  rw [wMacroI_eq_hoisted w x0 y0l, wMacroJ_eq_hoisted w x0 y0l] at h0l
  rw [wMacroI_eq_hoisted w x0 y0h, wMacroJ_eq_hoisted w x0 y0h] at h0h
  rw [wMacroI_eq_hoisted w x1 y1l, wMacroJ_eq_hoisted w x1 y1l] at h1l
  rw [wMacroI_eq_hoisted w x1 y1h, wMacroJ_eq_hoisted w x1 y1h] at h1h
  unfold wCornerOk wAbsDet wSgn wDet wAl wBe wEV wEU
  dsimp only
  by_cases hgrp : ((famOfId w.uid).grp == (famOfId w.vid).grp) = true
  · simp only [hgrp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h0l h0h h1l h1h ⊢
    exact ⟨by simpa only [and_assoc] using h0l, by simpa only [and_assoc] using h0h,
           by simpa only [and_assoc] using h1l, by simpa only [and_assoc] using h1h⟩
  · have hgrpf : ((famOfId w.uid).grp == (famOfId w.vid).grp) = false := by
      cases hh : ((famOfId w.uid).grp == (famOfId w.vid).grp); rfl; exact absurd hh hgrp
    simp only [hgrp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h0l h0h h1l h1h ⊢
    exact ⟨by simpa only [and_assoc, and_true] using h0l, by simpa only [and_assoc, and_true] using h0h,
           by simpa only [and_assoc, and_true] using h1l, by simpa only [and_assoc, and_true] using h1h⟩

theorem trapSums_props (n : Nat) (T : TrapSpec) (hn : 6912 ≤ n) (hT : trapCornersOk T = true) :
    (trapSums n T).Nodup ∧
    (trapSums n T).length = (trapTiles T (tParam n)).length * getProfileTarget T.profId ∧
    (∀ s ∈ trapSums n T, IsConsecSum n (piT4G24 n) s) ∧
    (∀ s ∈ trapSums n T, ∃ u v q0 r0, (u, v) ∈ trapTiles T (tParam n) ∧
      q0 < 240 ∧ r0 < 240 ∧ 240 * v + r0 < 192 * tParam n ∧
      s = 192 * tParam n * (240 * u + q0) + (240 * v + r0)) := by
  unfold trapCornersOk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  rcases hT with ⟨⟨hval, hpid⟩, hcor⟩
  rw [← profileTable_length_eq] at hpid
  have ⟨hwf_ws, hcrt_eq⟩ := profile_props T.profId hpid
  have hres_nd := profileResidues_nodup (getProfileWitnesses T.profId)
  have hres_len : (profileResidues (getProfileWitnesses T.profId)).length = getProfileTarget T.profId := by
    rw [profileResidues_length, hcrt_eq]
  have hval' := hval
  unfold trapValid at hval'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval'
  have hdx : T.x0 < T.x1 := hval'.1.1.1.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold trapSums
    refine nodup_flatMap (trapTiles_nodup T (tParam n)) (fun tile htile => ?_) (fun t1 ht1 t2 ht2 hne s hs1 hs2 => ?_)
    · have hres_b : ∀ qr ∈ profileResidues (getProfileWitnesses T.profId), qr.1 < 240 ∧ qr.2 < 240 := fun qr hqr => by
        have h := profileResidues_sound _ hwf_ws qr.1 qr.2 hqr
        exact ⟨h.1, h.2.1⟩
      clear hres_len hcrt_eq hcor hpid
      generalize profileResidues (getProfileWitnesses T.profId) = R at hres_nd hres_b ⊢
      induction R with
      | nil => simp
      | cons qr rest ih =>
        have ⟨hnot, hrt⟩ := List.nodup_cons.mp hres_nd
        have hqrb := hres_b qr (by simp)
        refine List.nodup_cons.mpr ⟨?_, ih hrt (fun z hz => hres_b z (by simp [hz]))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨qr', hqr', heq⟩
        have hqr'b := hres_b qr' (by simp [hqr'])
        have hi1 := tile_mem_interior T (tParam n) tile.1 tile.2 qr'.1 qr'.2 hval htile hqr'b.1 hqr'b.2
        have hi2 := tile_mem_interior T (tParam n) tile.1 tile.2 qr.1 qr.2 hval htile hqrb.1 hqrb.2
        have hinj := encode_inj (tParam n) tile.1 tile.2 qr'.1 qr'.2 tile.1 tile.2 qr.1 qr.2
          hqr'b.1 hqr'b.2 hqrb.1 hqrb.2 hi1.2.2.2.2.2 hi2.2.2.2.2.2 heq
        have : qr' = qr := Prod.ext hinj.2.2.1 hinj.2.2.2
        exact hnot (this ▸ hqr')
    · rcases List.mem_map.mp hs1 with ⟨qr1, hqr1, rfl⟩
      rcases List.mem_map.mp hs2 with ⟨qr2, hqr2, heq⟩
      have hb1 := profileResidues_sound _ hwf_ws qr1.1 qr1.2 hqr1
      have hb2 := profileResidues_sound _ hwf_ws qr2.1 qr2.2 hqr2
      have hi1 := tile_mem_interior T (tParam n) t1.1 t1.2 qr1.1 qr1.2 hval ht1 hb1.1 hb1.2.1
      have hi2 := tile_mem_interior T (tParam n) t2.1 t2.2 qr2.1 qr2.2 hval ht2 hb2.1 hb2.2.1
      have hinj := encode_inj (tParam n) t2.1 t2.2 qr2.1 qr2.2 t1.1 t1.2 qr1.1 qr1.2
        hb2.1 hb2.2.1 hb1.1 hb1.2.1 hi2.2.2.2.2.2 hi1.2.2.2.2.2 heq
      exact hne (Prod.ext hinj.1.symm hinj.2.1.symm)
  · unfold trapSums
    rw [length_flatMap_const _ (getProfileTarget T.profId) _ (fun _ _ => by simp [hres_len])]
  · intro s hs
    unfold trapSums at hs
    rcases List.mem_flatMap.mp hs with ⟨tile, htile, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨qr, hqr, rfl⟩
    have hsound := profileResidues_sound _ hwf_ws qr.1 qr.2 hqr
    rcases hsound.2.2 with ⟨w, hw_mem, hw2, hw3, hw5⟩
    have hi := tile_mem_interior T (tParam n) tile.1 tile.2 qr.1 qr.2 hval htile hsound.1 hsound.2.1
    dsimp only at hi
    have hcw : wCornerOk4 w T.x0 T.y0l T.y0h T.x1 T.y1l T.y1h = true := by
      unfold getProfileWitnesses at hw_mem
      rcases List.mem_map.mp hw_mem with ⟨wi, hwi_mem, rfl⟩
      have hwi_lt : wi < 204 := by
        have hall := List.all_eq_true.mp cert_profiles_ok
        have hisz : T.profId < profileTree.size := by rw [← BTree.toList_length]; exact hpid
        have hmem := BTree.getD_mem (0, []) profileTree T.profId cert_profile_tree_wf hisz
        have hp := hall _ hmem
        unfold profileOk at hp
        simp only [Bool.and_eq_true] at hp
        have hdec := List.all_eq_true.mp hp.1 wi hwi_mem
        simpa only [decide_eq_true_eq] using hdec
      have hgc := List.all_eq_true.mp hcor wi hwi_mem
      rw [getGeom_eq wi hwi_lt] at hgc
      exact geomCornerOk4_sound (getWitness wi) T.x0 T.y0l T.y0h T.x1 T.y1l T.y1h hgc
    obtain ⟨hc0l, hc0h, hc1l, hc1h⟩ := wCornerOk4_sound w T.x0 T.y0l T.y0h T.x1 T.y1l T.y1h hcw
    have hq16 : (240 * tile.1 + qr.1) % 16 = qr.1 % 16 := by omega
    have hr16 : (240 * tile.2 + qr.2) % 16 = qr.2 % 16 := by omega
    have hq3 : (240 * tile.1 + qr.1) % 3 = qr.1 % 3 := by omega
    have hr3 : (240 * tile.2 + qr.2) % 3 = qr.2 % 3 := by omega
    have hq5 : (240 * tile.1 + qr.1) % 5 = qr.1 % 5 := by omega
    have hr5 : (240 * tile.2 + qr.2) % 5 = qr.2 % 5 := by omega
    exact witness_of_trap_interior w T n (240 * tile.1 + qr.1) (240 * tile.2 + qr.2) hn
      (hwf_ws w hw_mem) hdx hc0l hc0h hc1l hc1h
      (by rw [hq16, hr16]; exact hw2)
      (by rw [hq3, hr3]; exact hw3)
      (by rw [hq5, hr5]; exact hw5)
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  · intro s hs
    unfold trapSums at hs
    rcases List.mem_flatMap.mp hs with ⟨tile, htile, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨qr, hqr, rfl⟩
    have hsound := profileResidues_sound _ hwf_ws qr.1 qr.2 hqr
    have hi := tile_mem_interior T (tParam n) tile.1 tile.2 qr.1 qr.2 hval htile hsound.1 hsound.2.1
    exact ⟨tile.1, tile.2, qr.1, qr.2, htile, hsound.1, hsound.2.1, hi.2.2.2.2.2, rfl⟩

private theorem weighted_area_step (aT pT aR t lenTiles lenT lenR kR : Nat)
    (hmulT : (aT * (t * t)) * pT ≤ (2 * 116640000 * lenTiles + 30000000000000 * t) * pT)
    (hlinT : 30000000000000 * t * pT ≤ 57600 * 30000000000000 * t)
    (hlenT : lenT = lenTiles * pT)
    (hih : aR * (t * t) ≤ 2 * 116640000 * lenR + kR * (57600 * 30000000000000) * t) :
    (aT * pT + aR) * (t * t) ≤ 2 * 116640000 * (lenT + lenR) + (kR + 1) * (57600 * 30000000000000) * t := by
  grind

private theorem pop_le_len (k m : Nat) : popcountAux k m ≤ k := by
  rw [popcountAux_eq_filter]
  have h1 := List.length_filter_le (fun idx => ((m >>> idx) &&& 1) == 1) (List.range k)
  rw [List.length_range] at h1; exact h1

private theorem allTrapSums_props (n : Nat) (hn : 6912 ≤ n) :
    ∀ ts : List TrapSpec,
      isSortedX0 ts = true →
      allTrapsDisjointLoop ts = true →
      ts.all trapCornersOk = true →
      (allTrapSums n ts).Nodup ∧
      (∀ s ∈ allTrapSums n ts, IsConsecSum n (piT4G24 n) s) ∧
      weightedAreaSum ts * (tParam n * tParam n) ≤
        2 * 116640000 * (allTrapSums n ts).length +
        ts.length * (57600 * 30000000000000) * tParam n
  | [], _, _, _ => by simp [allTrapSums, weightedAreaSum]
  | T :: rest, hsort, hdisj, hcor => by
    have hsort' : isSortedX0 rest = true := by
      cases rest with
      | nil => rfl
      | cons _ _ => unfold isSortedX0 at hsort; exact (Bool.and_eq_true _ _ |>.mp hsort).2
    unfold allTrapsDisjointLoop at hdisj
    simp only [Bool.and_eq_true] at hdisj
    simp only [List.all_cons, Bool.and_eq_true] at hcor
    have ih := allTrapSums_props n hn rest hsort' hdisj.2 hcor.2
    have hT := trapSums_props n T hn hcor.1
    have hTval : trapValid T = true := by
      unfold trapCornersOk at hcor; simp only [Bool.and_eq_true] at hcor; exact hcor.1.1.1
    have hTar := trapTiles_area_lower T (tParam n) hTval
    have hpt_le : getProfileTarget T.profId ≤ 57600 := by
      have hpid : T.profId < profileTable.length := by
        unfold trapCornersOk at hcor; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcor
        rw [profileTable_length_eq]; exact hcor.1.1.2
      have ⟨_, hcrt⟩ := profile_props T.profId hpid
      rw [← hcrt]
      have hcell : ∀ bit, crtCellCount (getProfileWitnesses T.profId) bit ≤ 225 := by
        intro bit; unfold crtCellCount; dsimp only
        split
        · exact Nat.le_refl 225
        · have h3 : pop9 ((getProfileWitnesses T.profId |>.filter fun w => (w.m2 >>> bit &&& 1) == 1).foldl
              (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) 0) ≤ 9 := pop_le_len 9 _
          have h5 : pop25 ((getProfileWitnesses T.profId |>.filter fun w => (w.m2 >>> bit &&& 1) == 1).foldl
              (fun acc w => if w.d5 == 5 then acc ||| w.m5 else acc) 0) ≤ 25 := pop_le_len 25 _
          have hmul := Nat.mul_le_mul_left (9 - pop9 ((getProfileWitnesses T.profId |>.filter fun w => (w.m2 >>> bit &&& 1) == 1).foldl
              (fun acc w => if w.d3 == 3 then acc ||| w.m3 else acc) 0)) h5
          omega
      have hsum_le : ∀ xs : List (Nat × Nat),
          sumNatList (fun p => crtCellCount (getProfileWitnesses T.profId) (16 * p.1 + p.2)) xs ≤ xs.length * 225 := by
        intro xs; induction xs with
        | nil => simp [sumNatList]
        | cons x xs ihx => simp only [sumNatList, List.length_cons]; have := hcell (16 * x.1 + x.2); grind
      have htot := hsum_le (gridPairs 16 16)
      rw [gridPairs_length] at htot; exact htot
    refine ⟨?_, ?_, ?_⟩
    · unfold allTrapSums; simp only [List.flatMap_cons]
      refine nodup_append_disj hT.1 ih.1 ?_
      intro s hsT hsRest
      rcases List.mem_flatMap.mp hsRest with ⟨U, hU, hsU⟩
      have hUcor := List.all_eq_true.mp hcor.2 U hU
      have hUval : trapValid U = true := by
        unfold trapCornersOk at hUcor; simp only [Bool.and_eq_true] at hUcor; exact hUcor.1.1
      have hUprops := trapSums_props n U hn hUcor
      rcases hT.2.2.2 s hsT with ⟨u1, v1, q1, r1, ht1, hq1, hr1, hr1lt, heq1⟩
      rcases hUprops.2.2.2 s hsU with ⟨u2, v2, q2, r2, ht2, hq2, hr2, hr2lt, heq2⟩
      have hinj := encode_inj (tParam n) u1 v1 q1 r1 u2 v2 q2 r2 hq1 hr1 hq2 hr2 hr1lt hr2lt (heq1.symm.trans heq2)
      have hTU := checkDisjointAfter_sound hsort' hdisj.1 U hU
      rw [hinj.1, hinj.2.1] at ht1
      exact trapsDisjoint_sound T U (tParam n) u2 v2 hTval hUval hTU ht1 ht2
    · intro s hs
      unfold allTrapSums at hs; simp only [List.flatMap_cons, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact hT.2.2.1 s h1
      · exact ih.2.1 s h2
    · unfold allTrapSums weightedAreaSum
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hmulT := Nat.mul_le_mul_right (getProfileTarget T.profId) hTar
      have hlinT : 30000000000000 * tParam n * getProfileTarget T.profId ≤ 57600 * 30000000000000 * tParam n := by
        have h1 := Nat.mul_le_mul_left (30000000000000 * tParam n) hpt_le
        have h2 : 30000000000000 * tParam n * 57600 = 57600 * 30000000000000 * tParam n := by
          rw [Nat.mul_comm (30000000000000 * tParam n) 57600, ← Nat.mul_assoc]
        omega
      exact weighted_area_step ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)))
        (getProfileTarget T.profId) (weightedAreaSum rest) (tParam n)
        (trapTiles T (tParam n)).length (trapSums n T).length (allTrapSums n rest).length rest.length
        hmulT hlinT hT.2.1 ih.2.2

private theorem sq_sub_le (n : Nat) (hle : 92160 ≤ n) :
    n * n ≤ (n - 92160) * (n - 92160) + 184320 * n := by
  have h3 : n * n = (n - 92160 + 92160) * (n - 92160 + 92160) := by rw [Nat.sub_add_cancel hle]
  rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h4 : (n - 92160) * 92160 + 92160 * 92160 = n * 92160 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h5 : 92160 * (n - 92160) ≤ 92160 * n := Nat.mul_le_mul_left 92160 (Nat.sub_le n 92160)
  have h6 : (n - 92160) * (n - 92160) + (n - 92160) * 92160 + (92160 * (n - 92160) + 92160 * 92160) =
      (n - 92160) * (n - 92160) + 92160 * (n - 92160) + ((n - 92160) * 92160 + 92160 * 92160) := by
    rw [Nat.add_assoc ((n - 92160) * (n - 92160)), Nat.add_left_comm ((n - 92160) * 92160), ← Nat.add_assoc]
  rw [h6, h4, Nat.mul_comm n 92160]
  have h7 := Nat.add_le_add_right (Nat.add_le_add_left h5 ((n - 92160) * (n - 92160))) (92160 * n)
  have h8 : (n - 92160) * (n - 92160) + 92160 * n + 92160 * n = (n - 92160) * (n - 92160) + 184320 * n := by
    rw [Nat.add_assoc, ← Nat.add_mul]
  rw [h8] at h7; exact h7

/-- **MAIN THEOREM (Erdős Problem #34 — Machine-Verified Lower Bound `58845341 / 165888000 ≈ 0.35472934`).**
    For EVERY integer `n : Nat`, the explicit 2-step 4-track 24-cell (`t4_g24`, 16 merged segments)
    permutation `piT4G24 n` on `{1, ..., n}` is a valid bijection (`IsPerm n (piT4G24 n)`)
    whose number of distinct consecutive sums `S(π_n)` satisfies:
      `165888000 * S(π_n) + 10000000000000000000 * n ≥ 58845341 * n^2`,
    establishing unconditionally:
      `lim inf_{n → ∞} f(n) / n^2 ≥ 58845341 / 165888000 = 0.3547293414834105...`. -/
theorem erdos34_lower_bound_58845341_165888000 (n : Nat) :
    ∃ π : Nat → Nat,
      IsPerm n π ∧
      165888000 * distinctSumCount n π + 10000000000000000000 * n ≥ 58845341 * (n * n) := by
  refine ⟨piT4G24 n, piT4G24_isPerm n, ?_⟩
  by_cases hn : n < 92160
  · have : 58845341 * (n * n) ≤ 10000000000000000000 * n := by
      have h1 : 58845341 * n ≤ 10000000000000000000 := by omega
      have h2 := Nat.mul_le_mul_right n h1
      calc 58845341 * (n * n) = (58845341 * n) * n := by rw [← Nat.mul_assoc]
        _ ≤ 10000000000000000000 * n := h2
    omega
  · have hn_ge : 6912 ≤ n := by omega
    have hdisj := cert_traps_disjoint
    unfold allTrapsDisjoint at hdisj
    simp only [Bool.and_eq_true] at hdisj
    have hmain := allTrapSums_props n hn_ge trapTable hdisj.1 hdisj.2 cert_traps_corners
    have hS : (allTrapSums n trapTable).length ≤ distinctSumCount n (piT4G24 n) :=
      length_le_distinctSumCount hmain.1 hmain.2.1
    have hbd := hmain.2.2
    rw [cert_weighted_area, trapTable_length_eq] at hbd
    have h128_le : 384 * tParam n ≤ n := tParam_le n
    have h128_gt : n < 384 * tParam n + 92160 := n_lt_384t_plus n hn_ge
    have hnm : n - 92160 ≤ 384 * tParam n := by omega
    have hsq : (n - 92160) * (n - 92160) ≤ (384 * tParam n) * (384 * tParam n) :=
      Nat.mul_le_mul hnm hnm
    have hmul_147456 : (384 * tParam n) * (384 * tParam n) = 147456 * (tParam n * tParam n) := by grind
    have hbd_n : 12202169909760 * ((384 * tParam n) * (384 * tParam n)) ≤
        147456 * (2 * 116640000 * (allTrapSums n trapTable).length +
          2411 * (57600 * 30000000000000) * tParam n) := by
      rw [hmul_147456, ← Nat.mul_assoc, Nat.mul_comm 12202169909760 147456, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 147456 hbd
    have hW_sub : 12202169909760 * (n * n) ≤ 12202169909760 * ((n - 92160) * (n - 92160)) + 12202169909760 * (184320 * n) := by
      have h1 := Nat.mul_le_mul_left 12202169909760 (sq_sub_le n (by omega))
      rw [Nat.mul_add] at h1; exact h1
    have hW_sq : 12202169909760 * ((n - 92160) * (n - 92160)) ≤ 12202169909760 * ((384 * tParam n) * (384 * tParam n)) :=
      Nat.mul_le_mul_left 12202169909760 hsq
    have ht_le_n : 384 * tParam n ≤ n := h128_le
    have hS_mul : 147456 * (2 * 116640000 * (allTrapSums n trapTable).length) ≤
        147456 * (2 * 116640000) * distinctSumCount n (piT4G24 n) := by
      have := Nat.mul_le_mul_left (147456 * (2 * 116640000)) hS
      grind
    have hlin_bound : 147456 * (2411 * (57600 * 30000000000000) * tParam n) + 12202169909760 * (184320 * n) ≤
        207360 * 10000000000000000000 * n := by
      have h1 : 147456 * (2411 * (57600 * 30000000000000) * tParam n) =
          (384 * (2411 * (57600 * 30000000000000))) * (384 * tParam n) := by grind
      have h2 : (384 * (2411 * (57600 * 30000000000000))) * (384 * tParam n) ≤
          (384 * (2411 * (57600 * 30000000000000))) * n :=
        Nat.mul_le_mul_left _ ht_le_n
      grind
    have hcomb : 12202169909760 * (n * n) ≤
        (147456 * (2 * 116640000)) * distinctSumCount n (piT4G24 n) +
        (207360 * 10000000000000000000) * n := by
      omega
    have hdivW : 12202169909760 = 207360 * 58845341 := by decide
    have hdivS : 147456 * (2 * 116640000) = 207360 * 165888000 := by decide
    rw [hdivW, hdivS] at hcomb
    by_cases hgoal : 58845341 * (n * n) ≤ 165888000 * distinctSumCount n (piT4G24 n) + 10000000000000000000 * n
    · exact hgoal
    · have := Nat.mul_le_mul_left 207360
        (by omega : 165888000 * distinctSumCount n (piT4G24 n) + 10000000000000000000 * n + 1 ≤ 58845341 * (n * n))
      grind

end Erdos34LowerT4G24

-- Axiom verification check (must print only [propext, Classical.choice, Quot.sound])
#print axioms Erdos34LowerT4G24.erdos34_lower_bound_58845341_165888000
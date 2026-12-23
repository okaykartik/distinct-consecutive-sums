/-
  Formal End-to-End Lean 4 Proof of the Lower Bound on Erdős Problem #34:
      c_max = lim_{n -> inf} f(n) / n^2 >= 13074379 / 36864000 = 0.3546652289496528...

  Pure Lean 4 (Init only, zero external dependencies, zero `sorry`, zero `native_decide`).

  Construction (`t4_g8`, 2-step 4-track 8-cell design):
    For any n : Nat, let t = if n < 1152 then 0 else 240 * ((n - 1152) / 30720) + 9,
    m = 16 * t (so 8 * m = 128 * t <= n):
    - Block E_lo (length 2m): pairs (4*(m-1-i)+2, 4*i+4), pair sum 4m + 2.
    - Block E_hi (length 2m): pairs (4m + 4*(m-1-i)+2, 4m + 4*i+4), pair sum 12m + 2.
    - Block O    (length 4m): 2m pairs of sum 8m = 128t arranged across TR = 4 tracks
      and G = 8 cells according to `cellTable` (32 cells from `t4_g8.cells`).
    - Tail T (length n - 8*m): identity padding (8*m + 1, ..., n).
-/

set_option autoImplicit false

namespace Erdos34LowerT4G8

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
-- SECTION 2: T4_G8 PERMUTATION & BIJECTION PROOF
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
  ⟨3, 6, 0, 0⟩,
  ⟨3, 7, 0, 0⟩,
  ⟨2, 6, 0, 0⟩,
  ⟨2, 7, 0, 0⟩,
  ⟨3, 1, 1, 1⟩,
  ⟨3, 0, 1, 1⟩,
  ⟨2, 4, 0, 0⟩,
  ⟨2, 5, 0, 0⟩,
  ⟨3, 3, 1, 1⟩,
  ⟨3, 2, 1, 1⟩,
  ⟨1, 7, 1, 0⟩,
  ⟨1, 6, 1, 0⟩,
  ⟨1, 5, 1, 0⟩,
  ⟨1, 4, 1, 0⟩,
  ⟨0, 0, 0, 0⟩,
  ⟨2, 0, 1, 1⟩,
  ⟨0, 2, 0, 1⟩,
  ⟨0, 3, 0, 1⟩,
  ⟨3, 4, 0, 0⟩,
  ⟨3, 5, 0, 0⟩,
  ⟨0, 7, 1, 0⟩,
  ⟨0, 6, 1, 0⟩,
  ⟨0, 5, 1, 0⟩,
  ⟨0, 4, 1, 0⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨1, 1, 0, 1⟩,
  ⟨1, 2, 0, 1⟩,
  ⟨1, 3, 0, 1⟩,
  ⟨2, 3, 1, 1⟩,
  ⟨2, 2, 1, 1⟩,
  ⟨2, 1, 1, 1⟩,
  ⟨0, 1, 0, 1⟩
]

def invCellTable : List InvCellSpec := [
  ⟨1, 6, 0, 0⟩,
  ⟨3, 7, 0, 1⟩,
  ⟨2, 0, 0, 1⟩,
  ⟨2, 1, 0, 1⟩,
  ⟨2, 7, 1, 0⟩,
  ⟨2, 6, 1, 0⟩,
  ⟨2, 5, 1, 0⟩,
  ⟨2, 4, 1, 0⟩,
  ⟨3, 0, 0, 1⟩,
  ⟨3, 1, 0, 1⟩,
  ⟨3, 2, 0, 1⟩,
  ⟨3, 3, 0, 1⟩,
  ⟨1, 5, 1, 0⟩,
  ⟨1, 4, 1, 0⟩,
  ⟨1, 3, 1, 0⟩,
  ⟨1, 2, 1, 0⟩,
  ⟨1, 7, 1, 1⟩,
  ⟨3, 6, 1, 1⟩,
  ⟨3, 5, 1, 1⟩,
  ⟨3, 4, 1, 1⟩,
  ⟨0, 6, 0, 0⟩,
  ⟨0, 7, 0, 0⟩,
  ⟨0, 2, 0, 0⟩,
  ⟨0, 3, 0, 0⟩,
  ⟨0, 5, 1, 1⟩,
  ⟨0, 4, 1, 1⟩,
  ⟨1, 1, 1, 1⟩,
  ⟨1, 0, 1, 1⟩,
  ⟨2, 2, 0, 0⟩,
  ⟨2, 3, 0, 0⟩,
  ⟨0, 0, 0, 0⟩,
  ⟨0, 1, 0, 0⟩
]

def cellTableBijective : Bool :=
  (cellTable.length == 32) &&
  (invCellTable.length == 32) &&
  ((List.range 32).all fun cid =>
    let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
    let tr := cid / 8
    let g := cid % 8
    (c.fam < 4) && (c.h < 8) && (c.dir < 2) && (c.ori < 2) &&
    (invCellTable.getD (c.fam * 8 + c.h) ⟨0, 0, 0, 0⟩ == ⟨tr, g, c.dir, c.ori⟩)) &&
  ((List.range 32).all fun fid =>
    let ic := invCellTable.getD fid ⟨0, 0, 0, 0⟩
    let fam := fid / 8
    let h := fid % 8
    (ic.tr < 4) && (ic.g < 8) && (ic.dir < 2) && (ic.ori < 2) &&
    (cellTable.getD (ic.tr * 8 + ic.g) ⟨0, 0, 0, 0⟩ == ⟨fam, h, ic.dir, ic.ori⟩))

theorem cert_cellTable_bij : cellTableBijective = true := by decide

def tParam (n : Nat) : Nat :=
  if n < 1152 then 0 else 240 * ((n - 1152) / 30720) + 9

theorem tParam_le (n : Nat) : 128 * tParam n ≤ n := by
  unfold tParam; split <;> omega

theorem tParam_ge_of_ge (n : Nat) (hn : 1152 ≤ n) : 9 ≤ tParam n := by
  unfold tParam
  have h1 : ¬ n < 1152 := by omega
  simp only [h1, ↓reduceIte]; omega

theorem tParam_mod240 (n : Nat) (hn : 1152 ≤ n) : tParam n % 240 = 9 := by
  unfold tParam
  have h1 : ¬ n < 1152 := by omega
  simp only [h1, ↓reduceIte]; omega

theorem n_lt_128t_plus (n : Nat) (hn : 1152 ≤ n) : n < 128 * tParam n + 30720 := by
  unfold tParam
  have h1 : ¬ n < 1152 := by omega
  simp only [h1, ↓reduceIte]; omega

def piT4G8 (n p : Nat) : Nat :=
  let t := tParam n
  let m := 16 * t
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
    let c := cellTable.getD (tr * 8 + g) ⟨0, 0, 0, 0⟩
    let ab := c.fam / 2
    let rho := c.fam % 2
    let u' := if c.dir = 1 then t - 1 - u else u
    let idx := 2 * (c.h * t + u') + rho
    let lo := 4 * idx + (if ab = 1 then 1 else 3)
    if oriBit == c.ori then lo else 8 * m - lo
  else
    p + 1

def invPiT4G8 (n y : Nat) : Nat :=
  let t := tParam n
  let m := 16 * t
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
    let ic := invCellTable.getD (fam * 8 + h) ⟨0, 0, 0, 0⟩
    let u := if ic.dir = 1 then t - 1 - u' else u'
    let pairIdx := 4 * (ic.g * t + u) + ic.tr
    let oriBit := if (y < 4 * m) == (ic.ori = 0) then 0 else 1
    4 * m + 2 * pairIdx + oriBit

private theorem cellTable_fwd (cid : Nat) (hcid : cid < 32) :
    let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
    c.fam < 4 ∧ c.h < 8 ∧ c.dir < 2 ∧ c.ori < 2 ∧
    invCellTable.getD (c.fam * 8 + c.h) ⟨0, 0, 0, 0⟩ = ⟨cid / 8, cid % 8, c.dir, c.ori⟩ := by
  have h := cert_cellTable_bij
  unfold cellTableBijective at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.1.2 cid (List.mem_range.mpr hcid)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩

private theorem cellTable_bwd (fid : Nat) (hfid : fid < 32) :
    let ic := invCellTable.getD fid ⟨0, 0, 0, 0⟩
    ic.tr < 4 ∧ ic.g < 8 ∧ ic.dir < 2 ∧ ic.ori < 2 ∧
    cellTable.getD (ic.tr * 8 + ic.g) ⟨0, 0, 0, 0⟩ = ⟨fid / 8, fid % 8, ic.dir, ic.ori⟩ := by
  have h := cert_cellTable_bij
  unfold cellTableBijective at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hall := List.all_eq_true.mp h.2 fid (List.mem_range.mpr hfid)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1.1, hall.1.1.1.2, hall.1.1.2, hall.1.2, hall.2⟩

theorem piT4G8_bounds (n p : Nat) (hp : p < n) : 1 ≤ piT4G8 n p ∧ piT4G8 n p ≤ n := by
  have h8m : 8 * (16 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold piT4G8; dsimp only
  split
  · split <;> omega
  · split
    · split <;> omega
    · split
      · rename_i h1 h2 h3
        have htpos : 0 < tParam n := by omega
        let cid := ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) % 4 * 8 +
            (p - 4 * (16 * tParam n)) / 2 / (4 * tParam n)
        have hcid : cid < 32 := by
          dsimp only [cid]
          have : (p - 4 * (16 * tParam n)) / 2 < 2 * (16 * tParam n) := by omega
          have : (p - 4 * (16 * tParam n)) / 2 / (4 * tParam n) < 8 := by
            exact Nat.div_lt_of_lt_mul (by omega)
          omega
        have hc := cellTable_fwd cid hcid
        dsimp only at hc
        let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
        have hu : ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) / 4 < tParam n := by
          exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
        let idx := 2 * (c.h * tParam n +
            if c.dir = 1 then tParam n - 1 - ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) / 4
            else ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) / 4) +
            c.fam % 2
        have hidx : idx < 16 * tParam n := by
          dsimp only [idx]
          have := hc.1; have := hc.2.1
          have hch : c.h * tParam n ≤ 7 * tParam n := by
            have hh : c.h ≤ 7 := by dsimp only [c]; omega
            exact Nat.mul_le_mul_right _ hh
          have : (if c.dir = 1 then tParam n - 1 - ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) / 4
            else ((p - 4 * (16 * tParam n)) / 2 % (4 * tParam n)) / 4) < tParam n := by split <;> omega
          omega
        let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
        have hlo : 1 ≤ lo ∧ lo < 4 * (16 * tParam n) := by dsimp only [lo]; split <;> omega
        dsimp only [lo, idx, c, cid] at hlo
        split <;> omega
      · omega

theorem invPiT4G8_bounds (n y : Nat) (hy1 : 1 ≤ y) (hyn : y ≤ n) : invPiT4G8 n y < n := by
  have h8m : 8 * (16 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold invPiT4G8; dsimp only
  split
  · omega
  · split
    · split
      · split <;> omega
      · split <;> omega
    · rename_i hle hodd
      have htpos : 0 < tParam n :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0] at hle; omega
      let lo := if y < 4 * (16 * tParam n) then y else 8 * (16 * tParam n) - y
      have hlo : 1 ≤ lo ∧ lo < 4 * (16 * tParam n) := by
        dsimp only [lo]; split <;> omega
      have hidx : lo / 4 < 16 * tParam n := by omega
      have hh : (lo / 4 / 2) / tParam n < 8 := by
        exact Nat.div_lt_of_lt_mul (by omega)
      have hbit : (if lo % 4 = 1 then 1 else 0) ≤ 1 := by
        split <;> omega
      have hfid' : (2 * (if lo % 4 = 1 then 1 else 0) + (lo / 4) % 2) * 8 +
          (lo / 4 / 2) / tParam n < 32 := by
        omega
      let fid := (2 * (if lo % 4 = 1 then 1 else 0) + (lo / 4) % 2) * 8 + (lo / 4 / 2) / tParam n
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
          ic.tr < 32 * tParam n := by
        have := hic.1; have := hic.2.1
        have hcg : ic.g * tParam n ≤ 7 * tParam n := by
          have hg7 : ic.g ≤ 7 := by dsimp only [ic]; omega
          exact Nat.mul_le_mul_right _ hg7
        dsimp only [ic] at *; omega
      have hob : (if (decide (y < 4 * (16 * tParam n)) == decide (ic.ori = 0)) then 0 else 1) < 2 := by
        split <;> omega
      dsimp only [ic, fid, lo] at hpidx hob
      omega

theorem piT4G8_left_inv (n p : Nat) (_hp : p < n) : invPiT4G8 n (piT4G8 n p) = p := by
  have h8m : 8 * (16 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold piT4G8; dsimp only
  by_cases h1 : p < 2 * (16 * tParam n)
  · simp only [h1, ↓reduceIte]
    unfold invPiT4G8; dsimp only
    by_cases hp0 : p % 2 = 0
    · have hge1 : ¬ 8 * (16 * tParam n) < 4 * (16 * tParam n - 1 - p / 2) + 2 := by omega
      have hev : (4 * (16 * tParam n - 1 - p / 2) + 2) % 2 = 0 := by omega
      have hle4 : 4 * (16 * tParam n - 1 - p / 2) + 2 ≤ 4 * (16 * tParam n) := by omega
      have hmod2 : (4 * (16 * tParam n - 1 - p / 2) + 2) % 4 = 2 := by omega
      simp only [hp0, hge1, hev, hle4, hmod2, ↓reduceIte]; omega
    · have hge1 : ¬ 8 * (16 * tParam n) < 4 * (p / 2) + 4 := by omega
      have hev : (4 * (p / 2) + 4) % 2 = 0 := by omega
      have hle4 : 4 * (p / 2) + 4 ≤ 4 * (16 * tParam n) := by omega
      have hmod0 : ¬ (4 * (p / 2) + 4) % 4 = 2 := by omega
      simp only [hp0, hge1, hev, hle4, hmod0, ↓reduceIte]; omega
  · by_cases h2 : p < 4 * (16 * tParam n)
    · simp only [h1, h2, ↓reduceIte]
      unfold invPiT4G8; dsimp only
      by_cases hp0 : (p - 2 * (16 * tParam n)) % 2 = 0
      · have hge1 : ¬ 8 * (16 * tParam n) < 4 * (16 * tParam n) + 4 * (16 * tParam n - 1 - (p - 2 * (16 * tParam n)) / 2) + 2 := by omega
        have hev : (4 * (16 * tParam n) + 4 * (16 * tParam n - 1 - (p - 2 * (16 * tParam n)) / 2) + 2) % 2 = 0 := by omega
        have hgt4 : ¬ 4 * (16 * tParam n) + 4 * (16 * tParam n - 1 - (p - 2 * (16 * tParam n)) / 2) + 2 ≤ 4 * (16 * tParam n) := by omega
        have hmod2 : (4 * (16 * tParam n) + 4 * (16 * tParam n - 1 - (p - 2 * (16 * tParam n)) / 2) + 2 - 4 * (16 * tParam n)) % 4 = 2 := by omega
        simp only [hp0, hge1, hev, hgt4, hmod2, ↓reduceIte]; omega
      · have hge1 : ¬ 8 * (16 * tParam n) < 4 * (16 * tParam n) + 4 * ((p - 2 * (16 * tParam n)) / 2) + 4 := by omega
        have hev : (4 * (16 * tParam n) + 4 * ((p - 2 * (16 * tParam n)) / 2) + 4) % 2 = 0 := by omega
        have hgt4 : ¬ 4 * (16 * tParam n) + 4 * ((p - 2 * (16 * tParam n)) / 2) + 4 ≤ 4 * (16 * tParam n) := by omega
        have hmod0 : ¬ (4 * (16 * tParam n) + 4 * ((p - 2 * (16 * tParam n)) / 2) + 4 - 4 * (16 * tParam n)) % 4 = 2 := by omega
        simp only [hp0, hge1, hev, hgt4, hmod0, ↓reduceIte]; omega
    · by_cases h3 : p < 8 * (16 * tParam n)
      · simp only [h1, h2, h3, ↓reduceIte]
        have htpos : 0 < tParam n := by omega
        let t := tParam n
        let m := 16 * t
        let q := p - 4 * m
        let pairIdx := q / 2
        let oriBit := q % 2
        let g := pairIdx / (4 * t)
        let rem := pairIdx % (4 * t)
        let u := rem / 4
        let tr := rem % 4
        have hpair : pairIdx < 32 * t := by dsimp only [pairIdx, q, m, t]; omega
        have hg : g < 8 := Nat.div_lt_of_lt_mul (by omega)
        have hrem : rem < 4 * t := Nat.mod_lt _ (by omega)
        have hu : u < t := Nat.div_lt_of_lt_mul (by omega)
        have htr : tr < 4 := Nat.mod_lt _ (by omega)
        have hcid : tr * 8 + g < 32 := by omega
        have hc := cellTable_fwd (tr * 8 + g) hcid
        dsimp only at hc
        let c := cellTable.getD (tr * 8 + g) ⟨0, 0, 0, 0⟩
        let u' := if c.dir = 1 then t - 1 - u else u
        have hu' : u' < t := by dsimp only [u']; split <;> omega
        let idx := 2 * (c.h * t + u') + c.fam % 2
        have hidx : idx < m := by
          dsimp only [idx, m]; have := hc.1; have := hc.2.1
          have hch : c.h * t ≤ 7 * t := by
            have hh : c.h ≤ 7 := by dsimp only [c]; omega
            exact Nat.mul_le_mul_right _ hh
          omega
        let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
        have hlo : 1 ≤ lo ∧ lo < 4 * m ∧ lo % 2 = 1 := by
          dsimp only [lo]; split <;> omega
        have hy_le : (if oriBit == c.ori then lo else 8 * m - lo) ≤ 8 * m := by
          split <;> omega
        have hy_odd : (if oriBit == c.ori then lo else 8 * m - lo) % 2 = 1 := by
          split <;> omega
        have hnotgt : ¬ 8 * (16 * tParam n) < (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo) := by
          dsimp only [m, t] at hy_le; omega
        have hnotev : ¬ (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo) % 2 = 0 := by
          dsimp only [m, t] at hy_odd; omega
        change invPiT4G8 n (if oriBit == c.ori then lo else 8 * m - lo) = p
        unfold invPiT4G8; dsimp only
        have hnotgt' : ¬ 8 * (16 * tParam n) < (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo) := hnotgt
        dsimp only [m, t]
        simp only [hnotgt', hnotev, ↓reduceIte]
        have hlo_rec : (if (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo) < 4 * (16 * tParam n)
            then (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo)
            else 8 * (16 * tParam n) - (if oriBit == c.ori then lo else 8 * (16 * tParam n) - lo)) = lo := by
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
        have hic_eq : invCellTable.getD (c.fam * 8 + c.h) ⟨0, 0, 0, 0⟩ = ⟨tr, g, c.dir, c.ori⟩ := by
          have h1 := hc.2.2.2.2
          have hd8 : (tr * 8 + g) / 8 = tr := by
            rw [Nat.mul_comm tr 8, Nat.mul_add_div (by omega : 0 < 8), Nat.div_eq_of_lt hg]; omega
          have hm8 : (tr * 8 + g) % 8 = g := by
            rw [Nat.mul_comm tr 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
          rw [hd8, hm8] at h1; exact h1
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
      · have hgt : 8 * (16 * tParam n) < p + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        unfold invPiT4G8; dsimp only
        simp only [hgt, ↓reduceIte]; omega

theorem piT4G8_right_inv (n y : Nat) (hy1 : 1 ≤ y) (_hyn : y ≤ n) :
    piT4G8 n (invPiT4G8 n y) = y := by
  have h8m : 8 * (16 * tParam n) ≤ n := by have := tParam_le n; omega
  unfold invPiT4G8; dsimp only
  by_cases hgt : 8 * (16 * tParam n) < y
  · have h1 : ¬ y - 1 < 2 * (16 * tParam n) := by omega
    have h2 : ¬ y - 1 < 4 * (16 * tParam n) := by omega
    have h3 : ¬ y - 1 < 8 * (16 * tParam n) := by omega
    simp only [hgt, ↓reduceIte]
    unfold piT4G8; dsimp only
    simp only [h1, h2, h3, ↓reduceIte]; omega
  · by_cases hev : y % 2 = 0
    · simp only [hgt, hev, ↓reduceIte]
      unfold piT4G8; dsimp only
      by_cases hy4m : y ≤ 4 * (16 * tParam n)
      · simp only [hy4m, ↓reduceIte]
        by_cases hmod2 : y % 4 = 2
        · have : 2 * (16 * tParam n - 1 - (y - 2) / 4) < 2 * (16 * tParam n) := by omega
          have h0 : (2 * (16 * tParam n - 1 - (y - 2) / 4)) % 2 = 0 := by omega
          simp only [hmod2, this, h0, ↓reduceIte]; omega
        · have : 2 * ((y - 4) / 4) + 1 < 2 * (16 * tParam n) := by omega
          have h0 : ¬ (2 * ((y - 4) / 4) + 1) % 2 = 0 := by omega
          simp only [hmod2, this, h0, ↓reduceIte]; omega
      · simp only [hy4m, ↓reduceIte]
        by_cases hmod2 : (y - 4 * (16 * tParam n)) % 4 = 2
        · have hnot : ¬ 2 * (16 * tParam n) + 2 * (16 * tParam n - 1 - (y - 4 * (16 * tParam n) - 2) / 4) < 2 * (16 * tParam n) := by omega
          have hlt : 2 * (16 * tParam n) + 2 * (16 * tParam n - 1 - (y - 4 * (16 * tParam n) - 2) / 4) < 4 * (16 * tParam n) := by omega
          have h0 : (2 * (16 * tParam n) + 2 * (16 * tParam n - 1 - (y - 4 * (16 * tParam n) - 2) / 4) - 2 * (16 * tParam n)) % 2 = 0 := by omega
          simp only [hmod2, hnot, hlt, h0, ↓reduceIte]; omega
        · have hnot : ¬ 2 * (16 * tParam n) + 2 * ((y - 4 * (16 * tParam n) - 4) / 4) + 1 < 2 * (16 * tParam n) := by omega
          have hlt : 2 * (16 * tParam n) + 2 * ((y - 4 * (16 * tParam n) - 4) / 4) + 1 < 4 * (16 * tParam n) := by omega
          have h0 : ¬ (2 * (16 * tParam n) + 2 * ((y - 4 * (16 * tParam n) - 4) / 4) + 1 - 2 * (16 * tParam n)) % 2 = 0 := by omega
          simp only [hmod2, hnot, hlt, h0, ↓reduceIte]; omega
    · simp only [hgt, hev, ↓reduceIte]
      have hle : y ≤ 8 * (16 * tParam n) := by omega
      have hodd : y % 2 ≠ 0 := hev
      have htpos : 0 < tParam n :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0] at hle; omega
      let t := tParam n
      let m := 16 * t
      let lo := if y < 4 * m then y else 8 * m - y
      have hlo : 1 ≤ lo ∧ lo < 4 * m ∧ lo % 2 = 1 := by dsimp only [lo]; split <;> omega
      let ab := if lo % 4 = 1 then 1 else 0
      let idx := lo / 4
      let rho := idx % 2
      let h := (idx / 2) / t
      let u' := (idx / 2) % t
      let fam := 2 * ab + rho
      have hidx : idx < m := by dsimp only [idx]; omega
      have hh : h < 8 := Nat.div_lt_of_lt_mul (by omega)
      have hu' : u' < t := Nat.mod_lt _ htpos
      have hfam : fam < 4 := by dsimp only [fam, ab, rho]; split <;> omega
      have hfid : fam * 8 + h < 32 := by omega
      have hic := cellTable_bwd (fam * 8 + h) hfid
      dsimp only at hic
      let ic := invCellTable.getD (fam * 8 + h) ⟨0, 0, 0, 0⟩
      let u := if ic.dir = 1 then t - 1 - u' else u'
      have hu : u < t := by dsimp only [u]; split <;> omega
      let pairIdx := 4 * (ic.g * t + u) + ic.tr
      have hpair : pairIdx < 2 * m := by
        dsimp only [pairIdx, m]; have := hic.1; have := hic.2.1
        have htr : ic.tr ≤ 3 := by dsimp only [ic]; omega
        have hcg : ic.g * t ≤ 7 * t := by
          have hg7 : ic.g ≤ 7 := by dsimp only [ic]; omega
          exact Nat.mul_le_mul_right _ hg7
        omega
      let oriBit := if (decide (y < 4 * m) == decide (ic.ori = 0)) then 0 else 1
      have hob : oriBit < 2 := by dsimp only [oriBit]; split <;> omega
      let p := 4 * m + 2 * pairIdx + oriBit
      have hp1 : ¬ p < 2 * (16 * tParam n) := by dsimp only [p, m, t]; omega
      have hp2 : ¬ p < 4 * (16 * tParam n) := by dsimp only [p, m, t]; omega
      have hp3 : p < 8 * (16 * tParam n) := by dsimp only [p, m, t]; omega
      change piT4G8 n p = y
      unfold piT4G8; dsimp only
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
        let c := cellTable.getD (tr * 8 + g) ⟨0, 0, 0, 0⟩;
        let ab' := c.fam / 2; let rho' := c.fam % 2;
        let u''' := if c.dir = 1 then t - 1 - u'' else u'';
        let idx' := 2 * (c.h * t + u''') + rho';
        let lo' := 4 * idx' + (if ab' = 1 then 1 else 3);
        if oriBit' == c.ori then lo' else 8 * m - lo') = y
      dsimp only
      rw [hq, ho, hg_rec, hu_rec, htr_rec]
      have hc_eq : cellTable.getD (ic.tr * 8 + ic.g) ⟨0, 0, 0, 0⟩ = ⟨fam, h, ic.dir, ic.ori⟩ := by
        have h1 := hic.2.2.2.2
        have hd8 : (fam * 8 + h) / 8 = fam := by
          rw [Nat.mul_comm fam 8, Nat.mul_add_div (by omega : 0 < 8), Nat.div_eq_of_lt hh]; omega
        have hm8 : (fam * 8 + h) % 8 = h := by
          rw [Nat.mul_comm fam 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
        rw [hd8, hm8] at h1; exact h1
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
        · simp only [h4, ↓reduceIte]; omega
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

theorem piT4G8_isPerm (n : Nat) : IsPerm n (piT4G8 n) := by
  refine ⟨fun i hi => piT4G8_bounds n i hi, ?_, ?_⟩
  · intro i j hi hj heq
    have h1 := piT4G8_left_inv n i hi
    have h2 := piT4G8_left_inv n j hj
    rw [heq] at h1; omega
  · intro y hy1 hyn
    exact ⟨invPiT4G8 n y, invPiT4G8_bounds n y hy1 hyn, piT4G8_right_inv n y hy1 hyn⟩

-- ============================================================================
-- SECTION 3: EXACT PIECEWISE-LINEAR PREFIX SUMS & FAMILY EVALUATION
-- ============================================================================

private theorem piT4G8_L0 (n i : Nat) (hi : i < 16 * tParam n) :
    piT4G8 n (2 * i) = 4 * (16 * tParam n - 1 - i) + 2 := by
  unfold piT4G8; dsimp only
  have h1 : 2 * i < 2 * (16 * tParam n) := by omega
  have h2 : (2 * i) % 2 = 0 := by omega
  have h3 : (2 * i) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3]

private theorem piT4G8_L1 (n i : Nat) (hi : i < 16 * tParam n) :
    piT4G8 n (2 * i + 1) = 4 * i + 4 := by
  unfold piT4G8; dsimp only
  have h1 : 2 * i + 1 < 2 * (16 * tParam n) := by omega
  have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3]

private theorem piT4G8_H0 (n i : Nat) (hi : i < 16 * tParam n) :
    piT4G8 n (2 * (16 * tParam n) + 2 * i) = 4 * (16 * tParam n) + 4 * (16 * tParam n - 1 - i) + 2 := by
  unfold piT4G8; dsimp only
  have h1 : ¬ 2 * (16 * tParam n) + 2 * i < 2 * (16 * tParam n) := by omega
  have h2 : 2 * (16 * tParam n) + 2 * i < 4 * (16 * tParam n) := by omega
  have h3 : (2 * (16 * tParam n) + 2 * i - 2 * (16 * tParam n)) % 2 = 0 := by omega
  have h4 : (2 * (16 * tParam n) + 2 * i - 2 * (16 * tParam n)) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]

private theorem piT4G8_H1 (n i : Nat) (hi : i < 16 * tParam n) :
    piT4G8 n (2 * (16 * tParam n) + 2 * i + 1) = 4 * (16 * tParam n) + 4 * i + 4 := by
  unfold piT4G8; dsimp only
  have h1 : ¬ 2 * (16 * tParam n) + 2 * i + 1 < 2 * (16 * tParam n) := by omega
  have h2 : 2 * (16 * tParam n) + 2 * i + 1 < 4 * (16 * tParam n) := by omega
  have h3 : (2 * (16 * tParam n) + 2 * i + 1 - 2 * (16 * tParam n)) % 2 ≠ 0 := by omega
  have h4 : (2 * (16 * tParam n) + 2 * i + 1 - 2 * (16 * tParam n)) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]

private theorem piT4G8_O_pair_sum (n k : Nat) (hk : k < 32 * tParam n) :
    piT4G8 n (4 * (16 * tParam n) + 2 * k) + piT4G8 n (4 * (16 * tParam n) + 2 * k + 1) =
    8 * (16 * tParam n) := by
  have htpos : 0 < tParam n := by omega
  let t := tParam n
  let m := 16 * t
  have h0_1 : ¬ 4 * (16 * tParam n) + 2 * k < 2 * (16 * tParam n) := by omega
  have h0_2 : ¬ 4 * (16 * tParam n) + 2 * k < 4 * (16 * tParam n) := by omega
  have h0_3 : 4 * (16 * tParam n) + 2 * k < 8 * (16 * tParam n) := by omega
  have h1_1 : ¬ 4 * (16 * tParam n) + 2 * k + 1 < 2 * (16 * tParam n) := by omega
  have h1_2 : ¬ 4 * (16 * tParam n) + 2 * k + 1 < 4 * (16 * tParam n) := by omega
  have h1_3 : 4 * (16 * tParam n) + 2 * k + 1 < 8 * (16 * tParam n) := by omega
  have hq0 : (4 * (16 * tParam n) + 2 * k - 4 * (16 * tParam n)) / 2 = k := by omega
  have hr0 : (4 * (16 * tParam n) + 2 * k - 4 * (16 * tParam n)) % 2 = 0 := by omega
  have hq1 : (4 * (16 * tParam n) + 2 * k + 1 - 4 * (16 * tParam n)) / 2 = k := by omega
  have hr1 : (4 * (16 * tParam n) + 2 * k + 1 - 4 * (16 * tParam n)) % 2 = 1 := by omega
  have hcid : (k % (4 * t)) % 4 * 8 + k / (4 * t) < 32 := by
    have : k / (4 * t) < 8 := Nat.div_lt_of_lt_mul (by dsimp only [t]; omega)
    omega
  have hc := cellTable_fwd _ hcid
  dsimp only at hc
  let c := cellTable.getD ((k % (4 * t)) % 4 * 8 + k / (4 * t)) ⟨0, 0, 0, 0⟩
  let u' := if c.dir = 1 then t - 1 - (k % (4 * t)) / 4 else (k % (4 * t)) / 4
  have hu : (k % (4 * t)) / 4 < t := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))
  have hu' : u' < t := by dsimp only [u']; split <;> omega
  let idx := 2 * (c.h * t + u') + c.fam % 2
  have hidx : idx < m := by
    dsimp only [idx, m]; have := hc.1; have := hc.2.1
    have hch : c.h * t ≤ 7 * t := by
      have hh : c.h ≤ 7 := by dsimp only [c]; omega
      exact Nat.mul_le_mul_right _ hh
    omega
  let lo := 4 * idx + (if c.fam / 2 = 1 then 1 else 3)
  have hlo : lo < 4 * m := by dsimp only [lo]; split <;> omega
  unfold piT4G8; dsimp only
  simp only [h0_1, h0_2, h0_3, h1_1, h1_2, h1_3, ↓reduceIte, hq0, hr0, hq1, hr1]
  change (let c' := cellTable.getD ((k % (4 * t)) % 4 * 8 + k / (4 * t)) ⟨0, 0, 0, 0⟩;
    let lo' := 4 * (2 * (c'.h * t + (if c'.dir = 1 then t - 1 - (k % (4 * t)) / 4 else (k % (4 * t)) / 4)) + c'.fam % 2) +
      (if c'.fam / 2 = 1 then 1 else 3);
    (if 0 == c'.ori then lo' else 8 * m - lo') + (if 1 == c'.ori then lo' else 8 * m - lo')) = 8 * m
  dsimp only
  have hco : c.ori = 0 ∨ c.ori = 1 := by
    have := hc.2.2.2.1; dsimp only [c]; omega
  rcases hco with hco' | hco'
  · have hc0 : (cellTable.getD ((k % (4 * t)) % 4 * 8 + k / (4 * t)) ⟨0, 0, 0, 0⟩).ori = 0 := hco'
    simp only [hc0, beq_self_eq_true, show ((1 : Nat) == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    change lo + (8 * m - lo) = 8 * m; omega
  · have hc1 : (cellTable.getD ((k % (4 * t)) % 4 * 8 + k / (4 * t)) ⟨0, 0, 0, 0⟩).ori = 1 := hco'
    simp only [hc1, show ((0 : Nat) == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    change (8 * m - lo) + lo = 8 * m; omega

theorem pref_L0 (n i : Nat) (hi : i ≤ 16 * tParam n) :
    prefSum (piT4G8 n) (2 * i) = (4 * (16 * tParam n) + 2) * i := by
  induction i with
  | zero => simp [prefSum, rangeSum]
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega), piT4G8_L0 n k (by omega), piT4G8_L1 n k (by omega)]
    have hk : k + 1 ≤ 16 * tParam n := hi
    grind

theorem pref_L1 (n i : Nat) (hi : i < 16 * tParam n) :
    (prefSum (piT4G8 n) (2 * i + 1) : Int) =
      64 * (tParam n : Int) - 2 + (64 * (tParam n : Int) - 2) * (i : Int) := by
  have h0 := pref_L0 n i (by omega)
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piT4G8_L0 n i hi]
  have hm : 1 ≤ 16 * tParam n - i := by omega
  grind

theorem pref_H0 (n i : Nat) (hi : i ≤ 16 * tParam n) :
    let m := 16 * tParam n
    prefSum (piT4G8 n) (2 * m + 2 * i) = (4 * m * m + 2 * m) + (12 * m + 2) * i := by
  dsimp only
  induction i with
  | zero =>
    have h := pref_L0 n (16 * tParam n) (Nat.le_refl _)
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [h]; grind
  | succ k ih =>
    let m := 16 * tParam n
    have hstep : 2 * m + 2 * (k + 1) = (2 * m + 2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega), piT4G8_H0 n k (by omega), piT4G8_H1 n k (by omega)]
    grind

theorem pref_H1 (n i : Nat) (hi : i < 16 * tParam n) :
    let t : Int := tParam n
    (prefSum (piT4G8 n) (2 * (16 * tParam n) + 2 * i + 1) : Int) =
      1024 * t * t + 160 * t - 2 + (192 * t - 2) * (i : Int) := by
  dsimp only
  have h0 := pref_H0 n i (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piT4G8_H0 n i hi]
  have hm : 1 ≤ 16 * tParam n - i := by omega
  grind

theorem pref_Oev (n k : Nat) (hk : k ≤ 32 * tParam n) :
    let t := tParam n
    prefSum (piT4G8 n) (4 * (16 * t) + 2 * k) =
      4096 * t * t + 64 * t + 128 * t * k := by
  dsimp only
  induction k with
  | zero =>
    have h := pref_H0 n (16 * tParam n) (Nat.le_refl _)
    dsimp only at h
    have heq : 4 * (16 * tParam n) + 2 * 0 = 2 * (16 * tParam n) + 2 * (16 * tParam n) := by omega
    rw [heq, h]; grind
  | succ s ih =>
    let t := tParam n
    let m := 16 * t
    have hstep : 4 * m + 2 * (s + 1) = (4 * m + 2 * s + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega)]
    have hsum := piT4G8_O_pair_sum n s (by omega)
    dsimp only [t, m] at hsum ⊢
    grind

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

def cellFamSpec (cid : Nat) : FamSpec :=
  let tr := cid / 8
  let g := cid % 8
  let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
  let _ab : Int := (c.fam / 2 : Nat)
  let rho : Int := (c.fam % 2 : Nat)
  let h : Int := c.h
  let idx_t : Int := if c.dir = 1 then 2 * (h + 1) else 2 * h
  let idx_c : Int := if c.dir = 1 then rho - 2 else rho
  let idx_u : Int := if c.dir = 1 then -2 else 2
  let lo_t : Int := 4 * idx_t
  let lo_c : Int := 4 * idx_c + (if c.fam / 2 = 1 then (1 : Int) else 3)
  let lo_u : Int := 4 * idx_u
  let x_t : Int := if c.ori = 1 then 128 - lo_t else lo_t
  let x_c : Int := if c.ori = 1 then -lo_c else lo_c
  let x_u : Int := if c.ori = 1 then -lo_u else lo_u
  ⟨5 + cid, 2, 4096 + 512 * (g : Int), 64 + 128 * (tr : Int) + x_t, x_c, 512, x_u, 0, 1, 64 + 8 * g, 8, 2 * tr + 1⟩

def famOfId (fid : Nat) : FamSpec :=
  match fid with
  | 0 => ⟨0, 0,    0,   0,  0,  64,  2, 0, 16,  0, 2, 0⟩
  | 1 => ⟨1, 0,    0,  64, -2,  64, -2, 0, 16,  0, 2, 1⟩
  | 2 => ⟨2, 1, 1024,  32,  0, 192,  2, 0, 16, 32, 2, 0⟩
  | 3 => ⟨3, 1, 1024, 160, -2, 192, -2, 0, 16, 32, 2, 1⟩
  | 4 => ⟨4, 2, 4096,  64,  0, 128,  0, 0, 32, 64, 2, 0⟩
  | k + 5 => cellFamSpec k

def famPos (f : FamSpec) (t idx : Nat) : Nat :=
  f.pbase * t + f.pslope * idx + f.poff

def famVal (f : FamSpec) (t idx : Nat) : Int :=
  let tt : Int := t
  f.A * tt * tt + f.B * tt + f.C + (f.D * tt + f.E) * (idx : Int)

theorem fam_eval (fid n idx : Nat) (hfid : fid < 37)
    (hlo : (famOfId fid).loS * tParam n ≤ idx)
    (hhi : idx < (famOfId fid).hiS * tParam n) :
    (prefSum (piT4G8 n) (famPos (famOfId fid) (tParam n) idx) : Int) =
      famVal (famOfId fid) (tParam n) idx ∧
    famPos (famOfId fid) (tParam n) idx ≤ n := by
  have h8m : 8 * (16 * tParam n) ≤ n := by have := tParam_le n; omega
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
      · have hp : 32 * tParam n + 2 * idx + 0 = 2 * (16 * tParam n) + 2 * idx := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_H1 n idx (by omega); dsimp only at h
      constructor
      · have hp : 32 * tParam n + 2 * idx + 1 = 2 * (16 * tParam n) + 2 * idx + 1 := by omega
        rw [hp, h]; grind
      · omega
    · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
      have h := pref_Oev n idx (by omega); dsimp only at h
      constructor
      · have hp : 64 * tParam n + 2 * idx + 0 = 4 * (16 * tParam n) + 2 * idx := by omega
        rw [hp, h]; grind
      · omega
  · obtain ⟨cid, rfl⟩ : ∃ cid, fid = cid + 5 := ⟨fid - 5, by omega⟩
    have hcid : cid < 32 := by omega
    have hfam_eq : famOfId (cid + 5) = cellFamSpec cid := rfl
    rw [hfam_eq] at hlo hhi ⊢
    unfold cellFamSpec at hlo hhi ⊢
    dsimp only at hlo hhi ⊢
    let t := tParam n
    let m := 16 * t
    let tr := cid / 8
    let g := cid % 8
    have htr : tr < 4 := by dsimp only [tr]; omega
    have hg : g < 8 := by dsimp only [g]; omega
    have htpos : 0 < t := by dsimp only [t]; omega
    have hgt : g * t ≤ 7 * t := Nat.mul_le_mul_right t (by omega)
    let k := 4 * (g * t + idx) + tr
    have hk : k < 32 * t := by dsimp only [k, t]; dsimp only [t] at hgt; omega
    have hpos_eq : (64 + 8 * g) * t + 8 * idx + (2 * tr + 1) = 4 * m + 2 * k + 1 := by
      have h64 : (64 + 8 * g) * t = 64 * t + 8 * (g * t) := by grind
      dsimp only [m, k]; omega
    have hpos_le : (64 + 8 * g) * t + 8 * idx + (2 * tr + 1) ≤ n := by
      rw [hpos_eq]; omega
    refine ⟨?_, hpos_le⟩
    unfold famPos famVal; dsimp only
    rw [hpos_eq]
    have hpev := pref_Oev n k (by omega)
    dsimp only at hpev
    unfold prefSum at hpev ⊢
    rw [rangeSum]; simp only [Nat.zero_add]
    rw [hpev]
    have hpi : piT4G8 n (4 * m + 2 * k) =
        let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
        let ab := c.fam / 2; let rho := c.fam % 2
        let u' := if c.dir = 1 then t - 1 - idx else idx
        let ix := 2 * (c.h * t + u') + rho
        let lo := 4 * ix + (if ab = 1 then 1 else 3)
        if 0 == c.ori then lo else 8 * m - lo := by
      unfold piT4G8; dsimp only [t, m]
      have hp1 : ¬ 4 * (16 * tParam n) + 2 * k < 2 * (16 * tParam n) := by omega
      have hp2 : ¬ 4 * (16 * tParam n) + 2 * k < 4 * (16 * tParam n) := by omega
      have hp3 : 4 * (16 * tParam n) + 2 * k < 8 * (16 * tParam n) := by omega
      have hq : (4 * (16 * tParam n) + 2 * k - 4 * (16 * tParam n)) / 2 = k := by omega
      have hr : (4 * (16 * tParam n) + 2 * k - 4 * (16 * tParam n)) % 2 = 0 := by omega
      have hgk : k / (4 * tParam n) = g := by
        have heq : k = 4 * tParam n * g + (4 * idx + tr) := by dsimp only [k, t]; rw [Nat.mul_comm g (tParam n)]; grind
        rw [heq, Nat.mul_add_div (by omega : 0 < 4 * tParam n), Nat.div_eq_of_lt (by omega)]; omega
      have hremk : k % (4 * tParam n) = 4 * idx + tr := by
        have heq : k = 4 * tParam n * g + (4 * idx + tr) := by dsimp only [k, t]; rw [Nat.mul_comm g (tParam n)]; grind
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have huk : (k % (4 * tParam n)) / 4 = idx := by rw [hremk]; omega
      have htrk : (k % (4 * tParam n)) % 4 = tr := by rw [hremk]; omega
      have hcid_eq : tr * 8 + g = cid := by dsimp only [tr, g]; omega
      simp only [hp1, hp2, hp3, ↓reduceIte, hq, hr, hgk, huk, htrk, hcid_eq]
    rw [hpi]
    have hc := cellTable_fwd cid hcid
    dsimp only at hc
    let c := cellTable.getD cid ⟨0, 0, 0, 0⟩
    have hdir : c.dir = 0 ∨ c.dir = 1 := by have := hc.2.2.1; dsimp only [c]; omega
    have hori : c.ori = 0 ∨ c.ori = 1 := by have := hc.2.2.2.1; dsimp only [c]; omega
    have hab : c.fam / 2 = 0 ∨ c.fam / 2 = 1 := by have := hc.1; dsimp only [c]; omega
    have hlo_le : 4 * (2 * (c.h * t + (if c.dir = 1 then t - 1 - idx else idx)) + c.fam % 2) +
        (if c.fam / 2 = 1 then 1 else 3) ≤ 8 * m := by
      have := hc.1; have := hc.2.1
      have hch : c.h * t ≤ 7 * t := by
        have hh : c.h ≤ 7 := by dsimp only [c]; omega
        exact Nat.mul_le_mul_right t hh
      have hmod2 : c.fam % 2 ≤ 1 := by dsimp only [c]; omega
      have hdiv2 : (if c.fam / 2 = 1 then 1 else 3) ≤ 3 := by split <;> omega
      have hu : (if c.dir = 1 then t - 1 - idx else idx) < t := by dsimp only [t]; split <;> omega
      dsimp only [m, t] at *; omega
    have hidx_cast : (idx : Int) < (t : Int) := by dsimp only [t]; omega
    have hsub_cast : ((t - 1 - idx : Nat) : Int) = (t : Int) - 1 - (idx : Int) := by dsimp only [t]; omega
    have hk_cast : ((128 : Nat) : Int) * (tParam n : Int) * (k : Int) =
        512 * (g : Int) * (t : Int) * (t : Int) + 512 * (t : Int) * (idx : Int) + 128 * (t : Int) * (tr : Int) := by
      dsimp only [k, t]; grind
    rcases hdir with hd | hd <;> rcases hori with ho | ho <;> rcases hab with ha | ha
    all_goals {
      dsimp only [c] at hd ho ha
      simp only [hd, ho, ha, ↓reduceIte,
        show ((0 : Nat) == 1) = false by rfl, Bool.false_eq_true,
        show (0 : Nat) = 1 ↔ False by simp] at hlo_le ⊢
      try rw [Int.natCast_sub hlo_le]
      simp only [Int.natCast_add, Int.natCast_mul]
      dsimp only [t, m, tr, g] at *
      rw [hk_cast]
      try rw [hsub_cast]
      have h4096 : ((4096 : Nat) : Int) = 4096 := rfl
      have h128 : ((128 : Nat) : Int) = 128 := rfl
      have h64 : ((64 : Nat) : Int) = 64 := rfl
      have h8 : ((8 : Nat) : Int) = 8 := rfl
      have h16 : ((16 : Nat) : Int) = 16 := rfl
      have h4 : ((4 : Nat) : Int) = 4 := rfl
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have h3 : ((3 : Nat) : Int) = 3 := rfl
      try rw [h4096]
      try rw [h128]
      try rw [h64]
      try rw [h8]
      try rw [h16]
      try rw [h4]
      try rw [h2]
      try rw [h1]
      try rw [h3]
      grind
    }

theorem famPos_lt_of_grp_lt (uid vid t i j : Nat)
    (hu : uid < 37) (hv : vid < 37)
    (hgrp : (famOfId uid).grp < (famOfId vid).grp)
    (hi : i < (famOfId uid).hiS * t) :
    famPos (famOfId uid) t i < famPos (famOfId vid) t j := by
  rcases Nat.lt_or_ge uid 5 with hu5 | hu5 <;> rcases Nat.lt_or_ge vid 5 with hv5 | hv5
  · have hcu : uid = 0 ∨ uid = 1 ∨ uid = 2 ∨ uid = 3 ∨ uid = 4 := by omega
    have hcv : vid = 0 ∨ vid = 1 ∨ vid = 2 ∨ vid = 3 ∨ vid = 4 := by omega
    rcases hcu with rfl | rfl | rfl | rfl | rfl <;> rcases hcv with rfl | rfl | rfl | rfl | rfl <;>
      simp only [famOfId, famPos] at hgrp hi ⊢ <;> omega
  · obtain ⟨cid, rfl⟩ : ∃ cid, vid = cid + 5 := ⟨vid - 5, by omega⟩
    have h64 : 64 * t ≤ (64 + 8 * (cid % 8)) * t := Nat.mul_le_mul_right t (by omega)
    have hcu : uid = 0 ∨ uid = 1 ∨ uid = 2 ∨ uid = 3 ∨ uid = 4 := by omega
    rcases hcu with rfl | rfl | rfl | rfl | rfl <;>
      simp only [famOfId, cellFamSpec, famPos] at hgrp hi ⊢ <;> omega
  · obtain ⟨cid, rfl⟩ : ∃ cid, uid = cid + 5 := ⟨uid - 5, by omega⟩
    have hcv : vid = 0 ∨ vid = 1 ∨ vid = 2 ∨ vid = 3 ∨ vid = 4 := by omega
    rcases hcv with rfl | rfl | rfl | rfl | rfl <;>
      simp only [famOfId, cellFamSpec, famPos] at hgrp hi ⊢ <;> omega
  · obtain ⟨c1, rfl⟩ : ∃ c1, uid = c1 + 5 := ⟨uid - 5, by omega⟩
    obtain ⟨c2, rfl⟩ : ∃ c2, vid = c2 + 5 := ⟨vid - 5, by omega⟩
    simp only [famOfId, cellFamSpec] at hgrp; omega

theorem famPos_lt_of_same_grp (uid vid t i j : Nat)
    (_hu : uid < 37) (_hv : vid < 37)
    (_hgrp : (famOfId uid).grp = (famOfId vid).grp)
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

def wAl (w : WitnessSpec) : Int := (famOfId w.vid).D / 64
def wBe (w : WitnessSpec) : Int := (famOfId w.uid).D / 64
def wGa (w : WitnessSpec) : Int := ((famOfId w.vid).A - (famOfId w.uid).A) / 64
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
  let qp0 := q0 - ga * 9 - delta
  let rp0 := r0 + (64 * delta - db) * 9 - dc
  ((al * rp0 - ev * qp0) % modD == 0) &&
  ((be * rp0 - eu * qp0) % modD == 0)

def wHitsMod (w : WitnessSpec) (q0 r0 : Int) (modD : Int) : Bool :=
  wHitsModCore (wAl w) (wBe w) (wGa w) (wdB w) (wdC w) (wEV w) (wEU w) w.delta q0 r0 modD

def wStructOk (w : WitnessSpec) : Bool :=
  let u := famOfId w.uid; let v := famOfId w.vid
  (w.uid < 37) && (w.vid < 37) && (wDet w != 0) && (0 < wAbsDet w) &&
  (64 * wAl w == v.D) && (64 * wBe w == u.D) && (64 * wGa w == v.A - u.A)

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
  let cI : Int := al * ((64 * dl - db) * 9 - dc) + ev * (ga * 9 + dl)
  let cJ : Int := be * ((64 * dl - db) * 9 - dc) + eu * (ga * 9 + dl)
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
  wSgn w * (wAl w * (r + (64 * w.delta - wdB w) * tt) - wEV w * (q - wGa w * tt))

def wMacroJ (w : WitnessSpec) (t : Nat) (q r : Int) : Int :=
  let tt : Int := t
  wSgn w * (wBe w * (r + (64 * w.delta - wdB w) * tt) - wEU w * (q - wGa w * tt))

def wCornerOkCore (u v : FamSpec) (sgn ad al be ga db ev eu delta X Y : Int) : Bool :=
  let mI := sgn * (al * (Y + (64 * delta - db) * 45) - ev * (X - ga * 45))
  let mJ := sgn * (be * (Y + (64 * delta - db) * 45) - eu * (X - ga * 45))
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
  let al := v.D / 64
  let be := u.D / 64
  let ga := (v.A - u.A) / 64
  let db := v.B - u.B
  let ev := v.E
  let eu := u.E
  let det := be * ev - al * eu
  let sgn := if 0 < det then (1 : Int) else -1
  let ad := sgn * det
  let dl := w.delta
  let aI := sgn * al
  let bI := sgn * ev
  let cI := sgn * (al * ((64 * dl - db) * 45) + ev * (ga * 45))
  let aJ := sgn * be
  let bJ := sgn * eu
  let cJ := sgn * (be * ((64 * dl - db) * 45) + eu * (ga * 45))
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

private theorem witness_div_ok (w : WitnessSpec) (n q r : Nat) (hn : 1152 ≤ n)
    (hmod : wModOk w = true) (hadpos : 0 < wAbsDet w)
    (hc2 : wHitsMod w ((q % 16 : Nat) : Int) ((r % 16 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true) :
    let t : Int := tParam n
    let qp : Int := (q : Int) - wGa w * t - w.delta
    let rp : Int := (r : Int) + (64 * w.delta - wdB w) * t - wdC w
    (wAl w * rp - wEV w * qp) % wAbsDet w = 0 ∧
    (wBe w * rp - wEU w * qp) % wAbsDet w = 0 := by
  dsimp only
  unfold wModOk at hmod
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hmod
  rcases hmod with ⟨⟨⟨⟨⟨hdprod, hd2c⟩, hd3c⟩, hd5c⟩, _⟩, hd128⟩
  let wN := (n - 1152) / 30720
  have ht_eq : (tParam n : Int) = 240 * (wN : Int) + 9 := by
    unfold tParam
    have h1 : ¬ n < 1152 := by omega
    simp only [h1, ↓reduceIte]; dsimp only [wN]; omega
  let t : Int := tParam n
  let qp : Int := (q : Int) - wGa w * t - w.delta
  let rp : Int := (r : Int) + (64 * w.delta - wdB w) * t - wdC w
  have hmod2 : (wAl w * rp - wEV w * qp) % (w.d2 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d2 : Int) = 0 := by
    unfold wHitsMod wHitsModCore at hc2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
    have hq_exp : ∀ d : Int, (d = 4 ∨ d = 8 ∨ d = 16) →
        (qp - (((q % 16 : Nat) : Int) - wGa w * 9 - w.delta)) % d = 0 := by
      intro d hd
      have : qp - (((q % 16 : Nat) : Int) - wGa w * 9 - w.delta) =
          (((q : Int) - wGa w * 9 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
          (((q % 16 : Nat) : Int) - wGa w * 9 - w.delta) := by
        dsimp only [qp, t]; rw [ht_eq]; grind
      rw [this]
      exact diff_mod_of_m240 _ _ (-wGa w) wN d (by rcases hd with rfl | rfl | rfl <;> omega) (by
        rcases hd with rfl | rfl | rfl <;> omega)
    have hr_exp : ∀ d : Int, (d = 4 ∨ d = 8 ∨ d = 16) →
        (rp - (((r % 16 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w)) % d = 0 := by
      intro d hd
      have : rp - (((r % 16 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) =
          (((r : Int) + (64 * w.delta - wdB w) * 9 - wdC w) + (64 * w.delta - wdB w) * (240 * (wN : Int))) -
          (((r % 16 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) := by
        dsimp only [rp, t]; rw [ht_eq]; grind
      rw [this]
      exact diff_mod_of_m240 _ _ (64 * w.delta - wdB w) wN d (by rcases hd with rfl | rfl | rfl <;> omega) (by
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
      have hq3 : (qp - (((q % 3 : Nat) : Int) - wGa w * 9 - w.delta)) % 3 = 0 := by
        have : qp - (((q % 3 : Nat) : Int) - wGa w * 9 - w.delta) =
            (((q : Int) - wGa w * 9 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
            (((q % 3 : Nat) : Int) - wGa w * 9 - w.delta) := by dsimp only [qp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (-wGa w) wN 3 (Or.inl rfl) (by omega)
      have hr3 : (rp - (((r % 3 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w)) % 3 = 0 := by
        have : rp - (((r % 3 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) =
            (((r : Int) + (64 * w.delta - wdB w) * 9 - wdC w) + (64 * w.delta - wdB w) * (240 * (wN : Int))) -
            (((r % 3 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) := by dsimp only [rp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (64 * w.delta - wdB w) wN 3 (Or.inl rfl) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.1, linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.2⟩
  have hmod5 : (wAl w * rp - wEV w * qp) % (w.d5 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d5 : Int) = 0 := by
    unfold wHitsMod wHitsModCore at hc5; simp only [Bool.and_eq_true, beq_iff_eq] at hc5
    rcases hd5c with h5 | h5
    · rw [h5]; simp
    · rw [h5] at hc5 ⊢
      have hq5 : (qp - (((q % 5 : Nat) : Int) - wGa w * 9 - w.delta)) % 5 = 0 := by
        have : qp - (((q % 5 : Nat) : Int) - wGa w * 9 - w.delta) =
            (((q : Int) - wGa w * 9 - w.delta) + (-wGa w) * (240 * (wN : Int))) -
            (((q % 5 : Nat) : Int) - wGa w * 9 - w.delta) := by dsimp only [qp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (-wGa w) wN 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
      have hr5 : (rp - (((r % 5 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w)) % 5 = 0 := by
        have : rp - (((r % 5 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) =
            (((r : Int) + (64 * w.delta - wdB w) * 9 - wdC w) + (64 * w.delta - wdB w) * (240 * (wN : Int))) -
            (((r % 5 : Nat) : Int) + (64 * w.delta - wdB w) * 9 - wdC w) := by dsimp only [rp, t]; rw [ht_eq]; grind
        rw [this]; exact diff_mod_of_m240 _ _ (64 * w.delta - wdB w) wN 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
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
    (hal : 64 * al = DV) (hbe : 64 * be = DU) (hga : 64 * ga = AV - AU)
    (hqp : al * jj - be * ii = qq - ga * tt - dl)
    (hrp : EV * jj - EU * ii = rr + (64 * dl - (BV - BU)) * tt - (CV - CU)) :
    (AV * tt * tt + BV * tt + CV + (DV * tt + EV) * jj) -
    (AU * tt * tt + BU * tt + CU + (DU * tt + EU) * ii) =
    64 * tt * qq + rr := by
  grind

theorem witness_achieves_sum (w : WitnessSpec) (n q r : Nat) (hn : 1152 ≤ n)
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
    IsConsecSum n (piT4G8 n) (64 * tParam n * q + r) := by
  unfold witnessWellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨hstr, hmod⟩, hslk⟩, _⟩
  unfold wStructOk at hstr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstr
  rcases hstr with ⟨⟨⟨⟨⟨⟨huid, hvid⟩, hdet0⟩, hadpos⟩, hal64⟩, hbe64⟩, hga64⟩
  unfold wSlackOk at hslk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hslk
  rcases hslk with ⟨⟨hokI, hokJ⟩, hposOk⟩
  let t := tParam n
  let tt : Int := t
  let qp : Int := (q : Int) - wGa w * tt - w.delta
  let rp : Int := (r : Int) + (64 * w.delta - wdB w) * tt - wdC w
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
  have hdiffInt : (prefSum (piT4G8 n) (famPos (famOfId w.vid) (tParam n) j) : Int) -
                  (prefSum (piT4G8 n) (famPos (famOfId w.uid) (tParam n) i) : Int) =
                  ((64 * tParam n * q + r : Nat) : Int) := by
    rw [hVeval.1, hUeval.1]
    simp only [famVal]
    have h0 := fam_diff_alg (tParam n : Int)
      (q : Int) (r : Int) (i : Int) (j : Int)
      (famOfId w.uid).A (famOfId w.uid).B (famOfId w.uid).C (famOfId w.uid).D (famOfId w.uid).E
      (famOfId w.vid).A (famOfId w.vid).B (famOfId w.vid).C (famOfId w.vid).D (famOfId w.vid).E
      (wAl w) (wBe w) (wGa w) w.delta hal64 hbe64 hga64 heq_qp heq_rp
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
    (_hb : 0 < b) (m : Nat) :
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

def crtCountFast (ws : List WitnessSpec) : Nat :=
  sum256 (fun bit => crtCellFastGo bit ws 0 0)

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
  have hcell : ∀ b, crtCellFastGo b ws 0 0 = crtCellCount ws b := fun b =>
    crtCellFastGo_eq b ws 0 0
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
      sumNatList (fun p => crtCellFastGo (16 * p.1 + p.2) ws 0 0) xs =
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
    let cI := al * ((64 * delta - db) * 9 - dc) + ev * (ga * 9 + delta)
    let cJ := be * ((64 * delta - db) * 9 - dc) + eu * (ga * 9 + delta)
    wHitsModNat (toMod al m) (toMod (-ev) m) (toMod cI m)
                (toMod be m) (toMod (-eu) m) (toMod cJ m) m q0 r0 =
    wHitsModCore al be ga db dc ev eu delta (q0 : Int) (r0 : Int) (m : Int) := by
  dsimp only
  unfold wHitsModNat wHitsModCore
  dsimp only
  have h1 := nat_lin_mod_eq al ev (al * ((64 * delta - db) * 9 - dc) + ev * (ga * 9 + delta)) m hm q0 r0
  have h2 := nat_lin_mod_eq be eu (be * ((64 * delta - db) * 9 - dc) + eu * (ga * 9 + delta)) m hm q0 r0
  have heq1 : (al * ((r0 : Int) + (64 * delta - db) * 9 - dc) - ev * ((q0 : Int) - ga * 9 - delta)) =
      al * (r0 : Int) + (-ev) * (q0 : Int) + (al * ((64 * delta - db) * 9 - dc) + ev * (ga * 9 + delta)) := by grind
  have heq2 : (be * ((r0 : Int) + (64 * delta - db) * 9 - dc) - eu * ((q0 : Int) - ga * 9 - delta)) =
      be * (r0 : Int) + (-eu) * (q0 : Int) + (be * ((64 * delta - db) * 9 - dc) + eu * (ga * 9 + delta)) := by grind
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
  (T.x0 < T.x1) && (T.x1 <= 5760) &&
  (T.y0l <= T.y0h) && (T.y0h <= 2880) &&
  (T.y1l <= T.y1h) && (T.y1h <= 2880)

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

theorem witness_of_trap_interior (w : WitnessSpec) (T : TrapSpec) (n q r : Nat) (hn : 1152 ≤ n)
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
    IsConsecSum n (piT4G8 n) (64 * tParam n * q + r) := by
  let t := tParam n
  let u := famOfId w.uid; let v := famOfId w.vid
  let AI : Int := -wSgn w * wEV w; let BI : Int := wSgn w * wAl w
  let CI0 : Int := wSgn w * (wAl w * (64 * w.delta - wdB w) + wEV w * wGa w)
  let AJ : Int := -wSgn w * wEU w; let BJ : Int := wSgn w * wBe w
  let CJ0 : Int := wSgn w * (wBe w * (64 * w.delta - wdB w) + wEU w * wGa w)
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
    q < 128 * t ∧ r < 64 * t := by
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
  have hhi_cap : trapHiNum T t q45 ≤ (2880 * (t : Int)) * dx := by
    unfold trapHiNum
    have h1 : 0 ≤ q45 - (T.x0 : Int) * (t : Int) := by dsimp only [q45]; omega
    have h2 : 0 ≤ (T.x1 : Int) * (t : Int) - q45 := by dsimp only [q45]; omega
    have hcomb : (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q45 - (T.x0 : Int) * (t : Int)) =
        ((T.x1 : Int) * (t : Int) - q45) * (T.y0h : Int) + (q45 - (T.x0 : Int) * (t : Int)) * (T.y1h : Int) := by
      dsimp only [dx]; grind
    have hle1 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y0h : Int) ≤ 2880) h2
    have hle2 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y1h : Int) ≤ 2880) h1
    have htot : ((T.x1 : Int) * (t : Int) - q45) * 2880 + (q45 - (T.x0 : Int) * (t : Int)) * 2880 = (2880 * (t : Int)) * dx := by
      dsimp only [dx]; grind
    change (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q45 - (T.x0 : Int) * (t : Int)) ≤ (2880 * (t : Int)) * dx
    rw [hcomb]; grind
  have hr_lt : 240 * v + r0 < 64 * t := by
    have hle_dx : (45 * ((240 * v + r0 : Nat) : Int)) * dx + 23040 * dx ≤ (2880 * (t : Int)) * dx := by
      have h1 : 45 * ((240 * v + r0 : Nat) : Int) + 23040 ≤ 10800 * ((v + 1 : Nat) : Int) + 23040 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ dx)
      grind
    by_cases hok : 240 * v + r0 < 64 * t
    · exact hok
    · have := Int.mul_le_mul_of_nonneg_right (by omega : (2880 * (t : Int)) ≤ 45 * ((240 * v + r0 : Nat) : Int)) (by omega : 0 ≤ dx)
      grind
  have hq_lt : 240 * u + q0 < 128 * t := by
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
    dsimp only at hdisj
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
    (y0l * dx * t + (y1l - y0l) * (10800 * (u0 + du) - x0 * t)) - 600000000 =
    ((y0h - y0l) * dx * t + ((y1h - y1l) - (y0h - y0l)) * (10800 * u0 - x0 * t) - 600000000) +
    (10800 * ((y1h - y1l) - (y0h - y0l))) * du := by
  grind

private theorem area_ident_alg (h0 h1 x0 x1 t u0 u1 : Int) :
    2 * (h0 * (x1 - x0) * t + (h1 - h0) * (10800 * u0 - x0 * t) - 600000000) +
    (10800 * (h1 - h0)) * ((u1 - u0) - 1) =
    (h0 + h1) * (x1 - x0) * t + (h1 - h0) * ((10800 * u0 - x0 * t) + (10800 * u1 - x1 * t) - 10800) - 1200000000 := by
  grind

private theorem area_quad_combine (dx hh t K len : Int)
    (hprod : (10800 * K) * (hh * dx * t - 1500000000) ≤ (2 * 116640000 * dx) * len)
    (hb1 : (dx * t - 80000) * (hh * dx * t) ≤ (10800 * K) * (hh * dx * t))
    (hb2 : (10800 * K) * 1500000000 ≤ (dx * t) * 1500000000)
    (hb3 : 80000 * (hh * dx * t) ≤ 80000 * (5760 * dx * t))
    (hb4 : 80000 * (5760 * dx * t) + (dx * t) * 1500000000 ≤ dx * (3000000000000 * t)) :
    dx * ((dx * hh) * (t * t)) ≤ dx * (2 * 116640000 * len + 3000000000000 * t) := by
  grind

theorem trapTiles_area_lower (T : TrapSpec) (t : Nat) (hval : trapValid T = true) :
    ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) ≤
      2 * 116640000 * (trapTiles T t).length + 3000000000000 * t := by
  unfold trapValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨hdx, hx1⟩, hy0⟩, hy0h⟩, hy1⟩, hy1h⟩
  by_cases ht : t < 80000
  · have hA : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) ≤ 5760 * 5760 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) * (t * t) ≤ (5760 * 5760) * (t * t) :=
      Nat.mul_le_mul_right (t * t) hA
    have hsmall : (5760 * 5760) * (t * t) ≤ (5760 * 5760 * 80000) * t := by
      have : t * t ≤ 80000 * t := Nat.mul_le_mul_right t (by omega)
      calc (5760 * 5760) * (t * t) ≤ (5760 * 5760) * (80000 * t) := Nat.mul_le_mul_left _ this
        _ = (5760 * 5760 * 80000) * t := by rw [← Nat.mul_assoc]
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
        (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 600000000) ≤
        (10800 * dx) * (((((List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
          fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Nat) : Int)) := by
      intro du hdu
      have hdu_lt := List.mem_range.mp hdu
      let u := u0 + du
      simp only [List.length_map, List.length_range]
      have hTdx : 0 < 10800 * dx := by omega
      have hlo_step : trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) - trapLoNum T t (10800 * (u : Int)) ≤ 10800 * 2880 := by
        unfold trapLoNum; simp only [Int.natCast_add, Int.natCast_one]
        have := area_step_alg T.y0l T.y1l T.x0 dx t u
        dsimp only [dx] at this; omega
      have hhi_step : trapHiNum T t (10800 * (u : Int)) - trapHiNum T t (10800 * ((u + 1 : Nat) : Int)) ≤ 10800 * 2880 := by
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
      have hvMin_ub : (10800 * dx) * (trapVMin T t u : Int) ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 2880 + 33840 * dx := by
        unfold trapVMin; dsimp only
        let loM := if trapLoNum T t (10800 * (u : Int)) ≤ trapLoNum T t (10800 * ((u + 1 : Nat) : Int))
                   then trapLoNum T t (10800 * ((u + 1 : Nat) : Int)) else trapLoNum T t (10800 * (u : Int))
        change (10800 * dx) * (((loM + 33840 * dx - 1) / (10800 * dx)).toNat : Int) ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 2880 + 33840 * dx
        have hloM_le : loM ≤ trapLoNum T t (10800 * (u : Int)) + 10800 * 2880 := by
          dsimp only [loM]; split <;> omega
        have hloM_nn : 0 ≤ loM := by dsimp only [loM]; split <;> omega
        have hq_nn : 0 ≤ (loM + 33840 * dx - 1) / (10800 * dx) := Int.ediv_nonneg (by omega) (by omega)
        have hdiv := Int.mul_ediv_add_emod (loM + 33840 * dx - 1) (10800 * dx)
        have hrem : 0 ≤ (loM + 33840 * dx - 1) % (10800 * dx) := Int.emod_nonneg _ (by omega)
        have hto : (((loM + 33840 * dx - 1) / (10800 * dx)).toNat : Int) = (loM + 33840 * dx - 1) / (10800 * dx) := by omega
        rw [hto]; omega
      have hvMax_lb : trapHiNum T t (10800 * (u : Int)) - 10800 * 2880 - 33840 * dx ≤ (10800 * dx) * (trapVMax T t u : Int) := by
        unfold trapVMax; dsimp only
        let hiM := if trapHiNum T t (10800 * (u : Int)) ≤ trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
                   then trapHiNum T t (10800 * (u : Int)) else trapHiNum T t (10800 * ((u + 1 : Nat) : Int))
        change trapHiNum T t (10800 * (u : Int)) - 10800 * 2880 - 33840 * dx ≤
          (10800 * dx) * ((if hiM - 23040 * dx ≤ 0 then 0 else ((hiM - 23040 * dx) / (10800 * dx)).toNat : Nat) : Int)
        have hhiM_ge : trapHiNum T t (10800 * (u : Int)) - 10800 * 2880 ≤ hiM := by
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
      have hdx_cap : dx ≤ 5760 := by dsimp only [dx]; omega
      have hC : 2 * (10800 * 2880) + 2 * 33840 * dx ≤ 600000000 := by omega
      change trapHiNum T t (10800 * (u : Int)) - trapLoNum T t (10800 * (u : Int)) - 600000000 ≤
             (10800 * dx) * ((trapVMax T t u - trapVMin T t u : Nat) : Int)
      omega
    have hsum := flatMap_length_ge_sum
      (fun du => (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
        fun dv => (u0 + du, trapVMin T t (u0 + du) + dv))
      (fun du => trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 600000000)
      (10800 * dx) (by omega) (List.range K) hcol
    let h0 : Int := ((T.y0h - T.y0l : Nat) : Int)
    let h1 : Int := ((T.y1h - T.y1l : Nat) : Int)
    have hh0_eq : h0 = (T.y0h : Int) - (T.y0l : Int) := by dsimp only [h0]; omega
    have hh1_eq : h1 = (T.y1h : Int) - (T.y1l : Int) := by dsimp only [h1]; omega
    let aL : Int := h0 * dx * (t : Int) + (h1 - h0) * (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) - 600000000
    let bL : Int := 10800 * (h1 - h0)
    have hfold_eq : (List.range K).foldr
        (fun du acc => (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 600000000) + acc) 0 =
        (List.range K).foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
      have hpt : ∀ du : Nat,
          trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 600000000 =
          aL + bL * (du : Int) := by
        intro du; unfold trapHiNum trapLoNum
        have hp := area_pt_alg T.y0l T.y1l T.y0h T.y1h T.x0 dx t u0 du
        dsimp only [aL, bL]
        rw [hh0_eq, hh1_eq]; simp only [Int.natCast_add]; exact hp
      have hcongr : ∀ xs : List Nat,
          xs.foldr (fun du acc => (trapHiNum T t (10800 * ((u0 + du : Nat) : Int)) - trapLoNum T t (10800 * ((u0 + du : Nat) : Int)) - 600000000) + acc) 0 =
          xs.foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [List.foldr_cons]; rw [hpt x, ih]
      exact hcongr (List.range K)
    rw [hfold_eq] at hsum
    have hser := sum_linear_range aL bL K
    have h2a_b : (h0 + h1) * dx * (t : Int) - 1500000000 ≤ 2 * aL + bL * ((K : Int) - 1) := by
      have hident : 2 * aL + bL * ((K : Int) - 1) =
          (h0 + h1) * dx * (t : Int) + (h1 - h0) * ((10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
            (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800) - 1200000000 := by
        dsimp only [aL, bL]; rw [hdx_eq, hK_eq]; exact area_ident_alg h0 h1 T.x0 T.x1 t u0 u1
      have hdiff_bd : -40000 ≤ (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800 ∧
                      (10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800 ≤ 40000 := by omega
      have hh_bd : -2880 ≤ h1 - h0 ∧ h1 - h0 ≤ 2880 := by dsimp only [h0, h1]; omega
      have hprod_ge : -(2880 * 40000) ≤ (h1 - h0) * ((10800 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                               (10800 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 10800) := by
        by_cases hs : 0 ≤ h1 - h0
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.1 hs; omega
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.2 (by omega : 0 ≤ -(h1 - h0))
          rw [Int.neg_mul] at this; omega
      omega
    have hK_nn : 0 ≤ (K : Int) := by omega
    have hprod_lb : (10800 * (K : Int)) * ((h0 + h1) * dx * (t : Int) - 1500000000) ≤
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
                    dx * (2 * 116640000 * ((trapTiles T t).length : Int) + 3000000000000 * (t : Int)) := by
      have h_ht : 0 ≤ (h0 + h1) * dx * (t : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by dsimp only [h0, h1]; omega) (by omega)) (by omega)
      have h_b1 : (dx * (t : Int) - 80000) * ((h0 + h1) * dx * (t : Int)) ≤
                  (10800 * (K : Int)) * ((h0 + h1) * dx * (t : Int)) :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.1 h_ht
      have h_b2 : (10800 * (K : Int)) * 1500000000 ≤ (dx * (t : Int)) * 1500000000 :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.2 (by omega)
      have h_b3 : 80000 * ((h0 + h1) * dx * (t : Int)) ≤ 80000 * (5760 * dx * (t : Int)) := by
        have h1s := Int.mul_le_mul_of_nonneg_right (by dsimp only [h0, h1]; omega : h0 + h1 ≤ 5760) (by omega : 0 ≤ dx)
        have h2s := Int.mul_le_mul_of_nonneg_right h1s (by omega : (0 : Int) ≤ (t : Int))
        exact Int.mul_le_mul_of_nonneg_left h2s (by omega : (0 : Int) ≤ 80000)
      have h_b4 : 80000 * (5760 * dx * (t : Int)) + (dx * (t : Int)) * 1500000000 ≤ dx * (3000000000000 * (t : Int)) := by
        have hdxt_nn := Int.mul_nonneg (by omega : 0 ≤ dx) (by omega : (0 : Int) ≤ (t : Int))
        have hmul_b := Int.mul_le_mul_of_nonneg_right (by omega : (1960800000 : Int) ≤ 3000000000000) hdxt_nn
        have hl : 80000 * (5760 * dx * (t : Int)) + (dx * (t : Int)) * 1500000000 = 1960800000 * (dx * (t : Int)) := by
          rw [Int.mul_comm (dx * (t : Int)) 1500000000, Int.mul_assoc 5760 dx (t : Int), ← Int.mul_assoc 80000 5760, ← Int.add_mul]; rfl
        have hr : dx * (3000000000000 * (t : Int)) = 3000000000000 * (dx * (t : Int)) := by
          rw [Int.mul_comm 3000000000000 (t : Int), ← Int.mul_assoc, Int.mul_comm (dx * (t : Int)) 3000000000000]
        omega
      exact area_quad_combine dx (h0 + h1) t K (trapTiles T t).length hprod_lb h_b1 h_b2 h_b3 h_b4
    have hfinal_int : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                      2 * 116640000 * ((trapTiles T t).length : Int) + 3000000000000 * (t : Int) := by
      by_cases hok : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                     2 * 116640000 * ((trapTiles T t).length : Int) + 3000000000000 * (t : Int)
      · exact hok
      · have := Int.mul_le_mul_of_nonneg_left
          (by omega : 2 * 116640000 * ((trapTiles T t).length : Int) + 3000000000000 * (t : Int) + 1 ≤
                      (dx * (h0 + h1)) * ((t : Int) * (t : Int))) (by omega : 0 ≤ dx)
        rw [Int.mul_add, Int.mul_one] at this; omega
    dsimp only [dx, h0, h1] at hfinal_int
    have hcast : ((((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) : Nat) : Int) =
        (((T.x1 - T.x0 : Nat) : Int) * (((T.y0h - T.y0l : Nat) : Int) + ((T.y1h - T.y1l : Nat) : Int))) *
        ((t : Int) * (t : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_add]
    omega

-- ============================================================================
-- SECTION 7: EXACT 445-WITNESS, 1183-PROFILE, 2814-TRAPEZOID CERTIFICATE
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
  ⟨0, 6, 1, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 7, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 8, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 9, 2, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 10, 2, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 11, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 12, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 13, 4, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 14, 4, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 15, 3, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 16, 3, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 17, 3, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 18, 3, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 84, 33554431⟩,
  ⟨0, 19, 2, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 19, 3, 8, 1, 1, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 33554431⟩,
  ⟨0, 20, 4, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 21, 6, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 22, 6, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩
]

private def witnessTable_chunk_1 : List WitnessSpec := [
  ⟨0, 23, 5, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 24, 5, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨0, 25, 5, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 26, 5, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 27, 5, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 28, 5, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 161, 33554431⟩,
  ⟨0, 29, 8, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 266, 33554431⟩,
  ⟨0, 30, 8, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 266, 33554431⟩,
  ⟨0, 31, 8, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 266, 33554431⟩,
  ⟨0, 32, 8, 8, 3, 1, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 266, 33554431⟩,
  ⟨0, 33, 8, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 34, 8, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 35, 8, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨0, 36, 8, 8, 3, 1, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 84, 33554431⟩,
  ⟨1, 0, -1, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩,
  ⟨1, 2, -1, 8, 1, 1, 1816429648659190767260879589810116451771351927921547170291967828556343410945, 511, 33554431⟩,
  ⟨1, 2, 0, 8, 1, 1, 7265718567677227778032208864622510125775711988015519692007252133824509838340, 511, 33554431⟩,
  ⟨1, 3, 1, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨1, 4, 0, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨1, 5, 0, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 5, 1, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 6, 0, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 6, 1, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 7, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩
]

private def witnessTable_chunk_2 : List WitnessSpec := [
  ⟨1, 7, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 8, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩,
  ⟨1, 8, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 9, 1, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 9, 2, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 10, 1, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 98, 33554431⟩,
  ⟨1, 10, 2, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩,
  ⟨1, 11, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩,
  ⟨1, 11, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 12, 0, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 273, 33554431⟩,
  ⟨1, 12, 1, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 140, 33554431⟩,
  ⟨1, 13, 3, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 140, 33554431⟩,
  ⟨1, 13, 4, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 98, 33554431⟩,
  ⟨1, 14, 3, 8, 3, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 140, 33554431⟩,
  ⟨1, 14, 4, 8, 3, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 98, 33554431⟩,
  ⟨1, 15, 2, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 15, 3, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 16, 2, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 16, 3, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 17, 2, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 17, 3, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 18, 2, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 18, 3, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 19, 2, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 273, 33554431⟩
]

private def witnessTable_chunk_3 : List WitnessSpec := [
  ⟨1, 20, 3, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 273, 33554431⟩,
  ⟨1, 20, 4, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 140, 33554431⟩,
  ⟨1, 21, 5, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 21, 6, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 22, 5, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 22, 6, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 23, 4, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 273, 33554431⟩,
  ⟨1, 23, 5, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 140, 33554431⟩,
  ⟨1, 24, 4, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 273, 33554431⟩,
  ⟨1, 24, 5, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 140, 33554431⟩,
  ⟨1, 25, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 25, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 26, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 26, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 27, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 27, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 28, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 28, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨1, 29, 7, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 29, 8, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 30, 7, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 30, 8, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 31, 7, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 31, 8, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩
]

private def witnessTable_chunk_4 : List WitnessSpec := [
  ⟨1, 32, 7, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨1, 32, 8, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨1, 33, 7, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 140, 33554431⟩,
  ⟨1, 33, 8, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 98, 33554431⟩,
  ⟨1, 34, 7, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 140, 33554431⟩,
  ⟨1, 34, 8, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 98, 33554431⟩,
  ⟨1, 35, 7, 8, 3, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 140, 33554431⟩,
  ⟨1, 35, 8, 8, 3, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 98, 33554431⟩,
  ⟨1, 36, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨1, 36, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 3, 1, 4, 3, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 56, 33554431⟩,
  ⟨2, 4, 0, 4, 1, 1, 30877537099263270162210675765956626642655253399020752307982369612844029448465, 511, 33554431⟩,
  ⟨2, 5, 0, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 5, 1, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 6, 0, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 6, 1, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 7, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 7, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 8, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 8, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 9, 1, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 9, 2, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 10, 1, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 10, 2, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩
]

private def witnessTable_chunk_5 : List WitnessSpec := [
  ⟨2, 11, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 11, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 12, 0, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 12, 1, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 13, 3, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 13, 4, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 14, 3, 8, 1, 1, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 33554431⟩,
  ⟨2, 14, 4, 8, 1, 1, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 33554431⟩,
  ⟨2, 15, 2, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 4472866⟩,
  ⟨2, 15, 3, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 4472866⟩,
  ⟨2, 16, 2, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 4472866⟩,
  ⟨2, 16, 3, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 4472866⟩,
  ⟨2, 17, 2, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 4472866⟩,
  ⟨2, 17, 3, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 4472866⟩,
  ⟨2, 18, 2, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 4472866⟩,
  ⟨2, 18, 3, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 4472866⟩,
  ⟨2, 19, 2, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 20, 3, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 20, 4, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 21, 5, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 1118480⟩,
  ⟨2, 21, 6, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 1118480⟩,
  ⟨2, 22, 5, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 1118480⟩,
  ⟨2, 22, 6, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 1118480⟩,
  ⟨2, 23, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩
]

private def witnessTable_chunk_6 : List WitnessSpec := [
  ⟨2, 23, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 24, 4, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 24, 5, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 25, 4, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 16812168⟩,
  ⟨2, 25, 5, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 16812168⟩,
  ⟨2, 26, 4, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 16812168⟩,
  ⟨2, 26, 5, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 16812168⟩,
  ⟨2, 27, 4, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 16812168⟩,
  ⟨2, 27, 5, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 16812168⟩,
  ⟨2, 28, 4, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 16812168⟩,
  ⟨2, 28, 5, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 16812168⟩,
  ⟨2, 29, 7, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 4472866⟩,
  ⟨2, 29, 8, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 4472866⟩,
  ⟨2, 30, 7, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 4472866⟩,
  ⟨2, 30, 8, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 4472866⟩,
  ⟨2, 31, 7, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 4472866⟩,
  ⟨2, 31, 8, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 4472866⟩,
  ⟨2, 32, 7, 8, 1, 5, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 4472866⟩,
  ⟨2, 32, 8, 8, 1, 5, 3632859297318381534521759179620232903542703855843094340583935657112686821890, 511, 4472866⟩,
  ⟨2, 33, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 33, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 34, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩,
  ⟨2, 34, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 35, 7, 8, 1, 1, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 33554431⟩
]

private def witnessTable_chunk_7 : List WitnessSpec := [
  ⟨2, 35, 8, 8, 1, 1, 908214824329801068561554077966998365318059003021165359659145845271674519680, 511, 33554431⟩,
  ⟨2, 36, 7, 8, 1, 5, 14531437135354455556064417729245020251551423976031039384014504267649019676680, 511, 8913988⟩,
  ⟨2, 36, 8, 8, 1, 5, 58122214901208158789899592352293020381767802942198410275380803568575372075040, 511, 8913988⟩,
  ⟨3, 2, -2, 4, 3, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 56, 33554431⟩,
  ⟨3, 4, -2, 4, 1, 1, 7719825979842128312312985903606009308434741489526102371836825056460347098180, 511, 33554431⟩,
  ⟨3, 5, -1, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 17043521⟩,
  ⟨3, 6, -1, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 17043521⟩,
  ⟨3, 7, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 2146564⟩,
  ⟨3, 8, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 2146564⟩,
  ⟨3, 9, 0, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 8521776⟩,
  ⟨3, 10, 0, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 8521776⟩,
  ⟨3, 11, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 17043521⟩,
  ⟨3, 12, -1, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 17043521⟩,
  ⟨3, 13, 2, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 1581186⟩,
  ⟨3, 14, 2, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 1581186⟩,
  ⟨3, 15, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 16, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 17, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 18, 1, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 19, 0, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 8521776⟩,
  ⟨3, 19, 1, 8, 1, 5, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 2146564⟩,
  ⟨3, 20, 2, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 2146564⟩,
  ⟨3, 21, 4, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 22, 4, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩
]

private def witnessTable_chunk_8 : List WitnessSpec := [
  ⟨3, 23, 3, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 4261384⟩,
  ⟨3, 24, 3, 8, 1, 5, 58122422762396914124878040671848273326868294754297479696711660379048707097090, 511, 4261384⟩,
  ⟨3, 25, 3, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 26, 3, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 27, 3, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 28, 3, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 29, 6, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 30, 6, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 31, 6, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 32, 6, 8, 1, 1, 14530605690599434216150624451024008471149456727634761698691077025755679588480, 511, 33554431⟩,
  ⟨3, 33, 6, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 4261384⟩,
  ⟨3, 34, 6, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 4261384⟩,
  ⟨3, 35, 6, 8, 1, 5, 3632651436129626199543310860064979958442212043744024919253078846639351799840, 511, 4261384⟩,
  ⟨3, 36, 6, 8, 1, 1, 909046269084822408475347356188010145720026251417443044982573087165014607880, 511, 33554431⟩,
  ⟨4, 5, 0, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 6, 0, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 7, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 8, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 9, 1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨4, 10, 1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨4, 11, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 12, 0, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨4, 13, 3, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨4, 14, 3, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩
]

private def witnessTable_chunk_9 : List WitnessSpec := [
  ⟨4, 15, 2, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨4, 16, 2, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨4, 17, 2, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨4, 18, 2, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨4, 19, 2, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 20, 3, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 21, 5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨4, 22, 5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨4, 23, 4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 24, 4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨4, 25, 4, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 26, 4, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 27, 4, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 28, 4, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨4, 29, 7, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨4, 30, 7, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨4, 31, 7, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨4, 32, 7, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨4, 33, 7, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 34, 7, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 35, 7, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨4, 36, 7, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨5, 4, -1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨5, 15, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩
]

private def witnessTable_chunk_10 : List WitnessSpec := [
  ⟨5, 16, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨5, 16, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨5, 17, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨5, 18, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨5, 25, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨5, 26, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨5, 26, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨5, 27, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨5, 29, 7, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨5, 30, 7, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨6, 4, -1, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨6, 15, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨6, 15, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨6, 16, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨6, 17, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨6, 18, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨6, 26, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨6, 27, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨7, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨7, 31, 6, 128, 1, 1, 26959946667150639794667015087019630693919554026192242905050861535232, 511, 33554431⟩,
  ⟨7, 32, 6, 128, 1, 1, 26959946667150639794667015087019630693919554026192242905050861535232, 511, 33554431⟩,
  ⟨8, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨9, 4, -2, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨9, 17, 0, 128, 1, 1, 5444517870735015415413993718908291387392, 511, 33554431⟩
]

private def witnessTable_chunk_11 : List WitnessSpec := [
  ⟨9, 18, 0, 128, 1, 1, 5444517870735015415413993718908291387392, 511, 33554431⟩,
  ⟨9, 26, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨9, 27, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨9, 28, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨9, 36, 5, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨9, 36, 6, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨10, 4, -2, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨10, 26, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨10, 27, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨10, 28, 2, 128, 1, 1, 1461501637330902918203684832716283020755444170752, 511, 33554431⟩,
  ⟨10, 36, 5, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨11, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨11, 36, 7, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨12, 4, -1, 16, 1, 1, 58122201056482360388532563907875386861018991488781506188595527978624386859008, 511, 33554431⟩,
  ⟨13, 4, -4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩,
  ⟨13, 15, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨13, 16, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨13, 21, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨13, 25, 1, 128, 1, 1, 22300745198530623141535718272648361522757632, 511, 33554431⟩,
  ⟨13, 30, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨13, 31, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨13, 32, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨13, 32, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨14, 4, -4, 16, 1, 1, 221718601442269746355180984145642802661968198733449959520704376139161632, 511, 33554431⟩
]

private def witnessTable_chunk_12 : List WitnessSpec := [
  ⟨14, 15, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨14, 22, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨14, 25, 1, 128, 1, 1, 22300745198530623141535718272648361522757632, 511, 33554431⟩,
  ⟨14, 30, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨14, 31, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨14, 31, 4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨14, 32, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨15, 4, -3, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨15, 7, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨15, 11, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨15, 12, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨16, 4, -3, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨16, 8, -2, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨16, 9, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨16, 10, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨16, 11, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨16, 12, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨16, 19, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨17, 4, -3, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨17, 9, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨17, 11, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨17, 12, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨17, 19, -1, 128, 1, 1, 28269553036454149273332760011886696274507390282568557296406612185167429632, 511, 33554431⟩,
  ⟨17, 34, 5, 128, 1, 1, 411376139330301510538742295639337626555168976229740034561933312, 511, 33554431⟩
]

private def witnessTable_chunk_13 : List WitnessSpec := [
  ⟨17, 35, 5, 128, 1, 1, 411376139330301510538742295639337626555168976229740034561933312, 511, 33554431⟩,
  ⟨18, 4, -3, 16, 1, 1, 908159391507536881070821311060552919703421742012211034196805124666006044672, 511, 33554431⟩,
  ⟨18, 11, -3, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨18, 11, -2, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨18, 12, -2, 128, 1, 1, 107839786668602559178668060348078522775678216104768971620203446140928, 511, 33554431⟩,
  ⟨18, 20, 1, 128, 1, 1, 22300745198530623141535718272648361522757632, 511, 33554431⟩,
  ⟨18, 34, 5, 128, 1, 1, 411376139330301510538742295639337626555168976229740034561933312, 511, 33554431⟩,
  ⟨18, 35, 5, 128, 1, 1, 411376139330301510538742295639337626555168976229740034561933312, 511, 33554431⟩,
  ⟨19, 4, -3, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨19, 36, 5, 128, 1, 1, 1645504557321206042154969182557350506220675904918960138247733248, 511, 33554431⟩,
  ⟨20, 4, -4, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨20, 36, 3, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨21, 4, -6, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨21, 7, -5, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨21, 8, -5, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨21, 9, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨21, 10, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨21, 23, -2, 128, 1, 1, 6901746346790563787434755862277025452451188200332900819500117767749632, 511, 33554431⟩,
  ⟨21, 34, 1, 128, 1, 1, 89202980794122492566142873090593446091030528, 511, 33554431⟩,
  ⟨21, 34, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨21, 35, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨22, 4, -6, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩,
  ⟨22, 7, -5, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨22, 8, -5, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩
]

private def witnessTable_chunk_14 : List WitnessSpec := [
  ⟨22, 9, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨22, 10, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨22, 23, -2, 128, 1, 1, 6901746346790563787434755862277025452451188200332900819500117767749632, 511, 33554431⟩,
  ⟨22, 34, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨22, 35, 2, 128, 1, 1, 5846006549323611672814739330865132083021776683008, 511, 33554431⟩,
  ⟨23, 4, -5, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨23, 16, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨23, 17, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨23, 18, -3, 128, 1, 1, 421249166674228746791672110734681729275585217305474903533942734848, 511, 33554431⟩,
  ⟨23, 18, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨23, 25, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨23, 27, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨23, 28, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨23, 28, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨23, 31, 3, 128, 1, 1, 392318858461667547739736838950479151006401718878629527552, 511, 33554431⟩,
  ⟨23, 32, 3, 128, 1, 1, 392318858461667547739736838950479151006401718878629527552, 511, 33554431⟩,
  ⟨24, 4, -5, 16, 1, 1, 3632637566030147524283285244242211678813686968048844136787220498664024178688, 511, 33554431⟩,
  ⟨24, 16, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨24, 17, -3, 128, 1, 1, 421249166674228746791672110734681729275585217305474903533942734848, 511, 33554431⟩,
  ⟨24, 17, -2, 128, 1, 1, 27606985387162255149739023449108101809804752801331603278000471070998528, 511, 33554431⟩,
  ⟨24, 18, -3, 128, 1, 1, 421249166674228746791672110734681729275585217305474903533942734848, 511, 33554431⟩,
  ⟨24, 25, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨24, 27, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨24, 27, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩
]

private def witnessTable_chunk_15 : List WitnessSpec := [
  ⟨24, 28, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨25, 4, -5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨25, 10, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨25, 11, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨25, 12, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨25, 19, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨26, 4, -5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨26, 10, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨26, 11, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨26, 12, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨26, 19, -3, 128, 1, 1, 105312291668557186697918027683670432318896304326368725883485683712, 511, 33554431⟩,
  ⟨26, 20, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨26, 35, 3, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨27, 4, -5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨27, 11, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨27, 12, -5, 128, 1, 1, 6129982163463555433433388108601236739086642507161796608, 511, 33554431⟩,
  ⟨27, 12, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨27, 20, -1, 128, 1, 1, 7237005577332262213973186563042994240829457118352271809708155488435838124032, 511, 33554431⟩,
  ⟨27, 35, 3, 128, 1, 1, 1532495540865888858358347027150309184771660626790449152, 511, 33554431⟩,
  ⟨28, 4, -5, 16, 1, 1, 14530550264120590097133140976968846715254747872195376547148881994656096714752, 511, 33554431⟩,
  ⟨28, 12, -4, 128, 1, 1, 401734511064747568885490523085290650932782203349355502501888, 511, 33554431⟩,
  ⟨29, 4, -8, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨29, 5, -8, 128, 1, 1, 1393796574908163946345982392040522594123792, 511, 33554431⟩,
  ⟨29, 6, -8, 128, 1, 1, 1393796574908163946345982392040522594123792, 511, 33554431⟩
]

private def witnessTable_chunk_16 : List WitnessSpec := [
  ⟨29, 9, -7, 128, 1, 1, 22835963083295358096932575511191922182124208128, 511, 33554431⟩,
  ⟨29, 10, -7, 128, 1, 1, 22835963083295358096932575511191922182124208128, 511, 33554431⟩,
  ⟨29, 10, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨29, 19, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨29, 20, -5, 128, 1, 1, 1569275433846670190958947355801916604025606875514518110208, 511, 33554431⟩,
  ⟨29, 20, -4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨29, 23, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨29, 24, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨29, 33, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨29, 34, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨29, 35, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨30, 4, -8, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨30, 7, -7, 128, 1, 1, 5708990770823839524233143877797980545531052032, 511, 33554431⟩,
  ⟨30, 8, -7, 128, 1, 1, 5708990770823839524233143877797980545531052032, 511, 33554431⟩,
  ⟨30, 9, -7, 128, 1, 1, 22835963083295358096932575511191922182124208128, 511, 33554431⟩,
  ⟨30, 9, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨30, 10, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨30, 19, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨30, 20, -4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨30, 23, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨30, 24, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨30, 33, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨30, 34, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨30, 35, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩
]

private def witnessTable_chunk_17 : List WitnessSpec := [
  ⟨30, 35, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨31, 4, -8, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨31, 7, -7, 128, 1, 1, 5708990770823839524233143877797980545531052032, 511, 33554431⟩,
  ⟨31, 8, -7, 128, 1, 1, 5708990770823839524233143877797980545531052032, 511, 33554431⟩,
  ⟨31, 9, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨31, 10, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨31, 19, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨31, 20, -4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨31, 23, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨31, 24, -4, 128, 1, 1, 25711008708143844408671393477458601640355543048429864717647872, 511, 33554431⟩,
  ⟨31, 33, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨31, 34, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨31, 34, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨31, 35, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨32, 4, -8, 16, 1, 1, 886874405769078985420723936582571210647872794933799838082817504556646528, 511, 33554431⟩,
  ⟨32, 9, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨32, 10, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨32, 19, -6, 128, 1, 1, 1496577676626844588240573268701473812127692103876608, 511, 33554431⟩,
  ⟨32, 20, -4, 128, 1, 1, 102844034832575377634685573909834406561422172193719458870591488, 511, 33554431⟩,
  ⟨32, 33, -1, 128, 1, 1, 28948022309329048855892746252171976963317828473409087238832621953743352496128, 511, 33554431⟩,
  ⟨32, 33, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨32, 34, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨32, 35, 0, 128, 1, 1, 21778071482940061661655974875633165549568, 511, 33554431⟩,
  ⟨33, 4, -8, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩
]

private def witnessTable_chunk_18 : List WitnessSpec := [
  ⟨33, 18, -6, 128, 1, 1, 374144419156711147060143317175368453031923025969152, 511, 33554431⟩,
  ⟨33, 36, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨34, 4, -8, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨34, 18, -6, 128, 1, 1, 374144419156711147060143317175368453031923025969152, 511, 33554431⟩,
  ⟨34, 27, -4, 128, 1, 1, 100433627766186892221372630771322662733195550837338875625472, 511, 33554431⟩,
  ⟨34, 28, -4, 128, 1, 1, 100433627766186892221372630771322662733195550837338875625472, 511, 33554431⟩,
  ⟨34, 36, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨35, 4, -8, 16, 1, 1, 13857412590141859147198811509102675166373012420840622470044023508697602, 511, 33554431⟩,
  ⟨35, 27, -4, 128, 1, 1, 100433627766186892221372630771322662733195550837338875625472, 511, 33554431⟩,
  ⟨35, 28, -4, 128, 1, 1, 100433627766186892221372630771322662733195550837338875625472, 511, 33554431⟩,
  ⟨35, 36, -1, 128, 1, 1, 113078212145816597093331040047546785098029561130274229185626448740669718528, 511, 33554431⟩,
  ⟨35, 36, 0, 128, 1, 1, 5575186299632655785383929568162090376495168, 511, 33554431⟩,
  ⟨36, 4, -8, 16, 1, 1, 55429650360567436588795246036410700665492049683362489880176094034790408, 511, 33554431⟩
]

private def witnessTree : BTree WitnessSpec := (.node 216 (.node 96 (.node 48 (.node 24 (.chunk witnessTable_chunk_0) (.chunk witnessTable_chunk_1)) (.node 24 (.chunk witnessTable_chunk_2) (.chunk witnessTable_chunk_3))) (.node 48 (.node 24 (.chunk witnessTable_chunk_4) (.chunk witnessTable_chunk_5)) (.node 24 (.chunk witnessTable_chunk_6) (.node 24 (.chunk witnessTable_chunk_7) (.chunk witnessTable_chunk_8))))) (.node 120 (.node 48 (.node 24 (.chunk witnessTable_chunk_9) (.chunk witnessTable_chunk_10)) (.node 24 (.chunk witnessTable_chunk_11) (.node 24 (.chunk witnessTable_chunk_12) (.chunk witnessTable_chunk_13)))) (.node 48 (.node 24 (.chunk witnessTable_chunk_14) (.chunk witnessTable_chunk_15)) (.node 24 (.chunk witnessTable_chunk_16) (.node 24 (.chunk witnessTable_chunk_17) (.chunk witnessTable_chunk_18))))))

def witnessTable : List WitnessSpec := witnessTree.toList

private def profileTable_chunk_0 : List (Nat × List Nat) := [
  (53910, [3, 40, 107, 156, 220, 250, 252, 261, 270, 293, 295, 315, 355, 361, 376, 381, 428, 443]),
  (53400, [1, 3, 171, 220, 249, 250, 252, 261, 270, 293, 295, 301, 311, 315, 351, 355, 361, 362, 372, 376, 381, 396, 428, 443]),
  (56400, [1, 3, 171, 220, 248, 250, 261, 270, 281, 291, 295, 300, 307, 318, 322, 350, 353, 361, 367, 378, 380, 381, 410]),
  (57600, [0, 38, 220, 250, 261, 270, 295, 322, 361, 381]),
  (57600, [0, 38, 238, 258, 262, 299, 366, 395, 439, 444]),
  (54000, [0, 38, 238, 258, 262, 299, 366, 395, 439]),
  (54000, [0, 38, 287, 306, 324, 352, 373, 409, 434]),
  (57600, [0, 38, 277, 287, 306, 324, 352, 373, 409, 434]),
  (57600, [0, 38, 275, 278, 313, 333, 341, 379, 422, 431]),
  (54000, [0, 38, 275, 278, 313, 333, 341, 422, 431]),
  (54360, [0, 38, 181, 212, 219, 223, 224, 229, 233, 234]),
  (56160, [0, 38, 124, 181, 212, 219, 223, 224, 229, 233, 234]),
  (57600, [0, 38, 212, 214, 219, 223, 224, 229, 233, 234]),
  (57600, [0, 38, 213, 215, 218, 222, 225, 228, 232, 235]),
  (56160, [0, 38, 139, 190, 213, 215, 218, 225, 228, 232, 235]),
  (54360, [0, 38, 139, 213, 215, 218, 225, 228, 232, 235]),
  (54360, [0, 38, 173, 208, 210, 217, 227, 231, 236, 237]),
  (56160, [0, 38, 108, 173, 208, 210, 217, 227, 231, 236, 237]),
  (57600, [0, 38, 206, 208, 210, 217, 227, 231, 236, 237]),
  (57600, [0, 38, 207, 209, 211, 216, 221, 226, 230, 320]),
  (56100, [39, 41, 106, 207, 209, 211, 216, 221, 226, 230, 259, 263, 271, 289, 296, 320, 323, 374, 382, 416, 435, 440]),
  (55260, [39, 41, 106, 155, 198, 207, 209, 211, 216, 221, 226, 251, 265, 292, 314, 320, 338, 354, 375, 383, 417, 427, 432, 436, 442]),
  (53910, [2, 39, 155, 172, 207, 209, 211, 216, 221, 226, 251, 292, 314, 320, 354, 375, 427, 442]),
  (56400, [1, 3, 171, 238, 248, 258, 262, 281, 291, 299, 300, 307, 318, 350, 353, 366, 367, 378, 380, 395, 410, 439, 444]),
  (56100, [39, 41, 106, 206, 208, 210, 217, 227, 231, 236, 237, 259, 263, 271, 289, 296, 323, 374, 382, 416, 435, 440]),
  (52200, [1, 3, 171, 238, 258, 262, 276, 283, 299, 319, 334, 342, 357, 366, 370, 377, 395, 411, 423, 439]),
  (53460, [39, 41, 106, 108, 173, 208, 210, 217, 227, 231, 236, 237, 260, 264, 272, 321, 368, 403, 441]),
  (51660, [39, 41, 106, 173, 208, 210, 217, 227, 231, 236, 237, 260, 264, 272, 321, 368, 403, 441]),
  (53100, [1, 3, 171, 220, 239, 250, 261, 270, 284, 295, 302, 312, 316, 325, 343, 361, 365, 371, 381, 397, 412, 429, 438]),
  (49500, [1, 3, 171, 238, 239, 258, 262, 284, 299, 302, 312, 316, 325, 343, 365, 366, 371, 395, 397, 412, 429, 438]),
  (52200, [1, 3, 171, 238, 258, 262, 276, 283, 288, 299, 319, 334, 342, 357, 366, 370, 395, 411, 423, 439]),
  (52200, [1, 3, 171, 276, 283, 287, 306, 319, 324, 334, 342, 352, 357, 370, 373, 377, 409, 411, 423, 434])
]

private def profileTable_chunk_1 : List (Nat × List Nat) := [
  (50400, [0, 38, 287, 306, 324, 352, 409, 434]),
  (50400, [0, 38, 278, 313, 333, 341, 422, 431]),
  (54720, [0, 38, 124, 141, 181, 191, 212, 219, 224, 229, 233, 234]),
  (54720, [0, 38, 124, 141, 182, 190, 212, 219, 224, 229, 233, 234]),
  (54720, [0, 38, 124, 141, 182, 190, 213, 218, 225, 228, 232, 235]),
  (54720, [0, 38, 126, 139, 182, 190, 213, 218, 225, 228, 232, 235]),
  (51660, [39, 41, 106, 139, 213, 215, 218, 225, 228, 232, 235, 260, 264, 272, 321, 368, 403, 441]),
  (52920, [39, 41, 106, 108, 157, 173, 199, 208, 210, 217, 227, 236, 237, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (52920, [39, 41, 106, 108, 157, 174, 198, 208, 210, 217, 227, 236, 237, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (51480, [39, 41, 106, 108, 157, 174, 198, 209, 211, 216, 221, 226, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (51480, [39, 41, 106, 110, 155, 174, 198, 209, 211, 216, 221, 226, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (53910, [3, 40, 107, 156, 220, 239, 250, 261, 270, 284, 295, 316, 343, 361, 381, 412, 429, 438]),
  (50760, [0, 38, 181, 278, 313, 333, 341, 422, 431]),
  (52920, [0, 38, 141, 181, 191, 212, 219, 224, 229, 233, 234]),
  (53280, [0, 38, 126, 139, 173, 182, 213, 218, 225, 228, 232, 235]),
  (51480, [39, 41, 106, 139, 157, 173, 199, 208, 210, 217, 227, 236, 237, 253, 266, 294, 308, 329, 356, 369, 404, 418, 437]),
  (52920, [39, 41, 106, 108, 157, 173, 199, 208, 210, 217, 227, 236, 237, 253, 266, 294, 308, 329, 356, 369, 404, 418, 437]),
  (51480, [39, 41, 106, 110, 155, 174, 198, 209, 211, 216, 221, 226, 253, 266, 294, 308, 329, 356, 369, 404, 418, 437]),
  (48780, [2, 39, 110, 155, 172, 174, 209, 211, 216, 221, 226, 253, 294, 308, 356, 369, 418]),
  (52920, [0, 38, 141, 182, 190, 212, 219, 224, 229, 233, 234]),
  (53280, [0, 38, 124, 141, 173, 182, 213, 218, 225, 228, 232, 235]),
  (51480, [39, 41, 106, 139, 157, 173, 199, 208, 210, 217, 227, 236, 237, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (51480, [39, 41, 106, 139, 157, 174, 198, 208, 210, 217, 227, 236, 237, 253, 266, 274, 294, 329, 356, 369, 404, 418, 437]),
  (48780, [2, 39, 108, 157, 172, 174, 209, 211, 216, 221, 226, 253, 274, 294, 356, 369, 418]),
  (48780, [2, 39, 110, 155, 172, 174, 209, 211, 216, 221, 226, 253, 274, 294, 356, 369, 418]),
  (52200, [1, 3, 171, 276, 283, 287, 288, 306, 319, 324, 334, 342, 352, 357, 370, 373, 409, 411, 423, 434]),
  (47400, [1, 3, 171, 279, 287, 306, 310, 317, 324, 335, 346, 352, 409, 424, 434]),
  (49380, [39, 41, 106, 126, 139, 173, 182, 213, 218, 225, 228, 232, 235, 273, 363, 390]),
  (49380, [39, 41, 106, 124, 141, 173, 182, 213, 218, 225, 228, 232, 235, 273, 363, 390]),
  (50310, [3, 40, 107, 156, 238, 239, 258, 262, 284, 299, 316, 343, 366, 395, 412, 429, 438]),
  (47760, [1, 3, 171, 181, 279, 287, 306, 310, 317, 324, 335, 346, 352, 409, 424, 434]),
  (47760, [1, 3, 171, 181, 278, 279, 310, 313, 317, 333, 335, 341, 346, 422, 424, 431])
]

private def profileTable_chunk_2 : List (Nat × List Nat) := [
  (49020, [39, 41, 106, 141, 182, 190, 212, 219, 224, 229, 233, 234, 273, 363, 390]),
  (47580, [39, 41, 106, 141, 173, 182, 212, 219, 224, 229, 233, 234, 273, 363, 390]),
  (47580, [39, 41, 106, 141, 173, 182, 213, 218, 225, 228, 232, 235, 273, 363, 390]),
  (50580, [2, 39, 139, 157, 172, 174, 208, 210, 217, 227, 236, 237, 253, 274, 294, 356, 369, 418]),
  (47700, [2, 39, 139, 157, 172, 174, 209, 211, 216, 221, 226, 253, 274, 294, 356, 369, 418]),
  (49020, [39, 41, 106, 141, 181, 191, 212, 219, 224, 229, 233, 234, 273, 363, 390]),
  (51390, [3, 40, 107, 111, 129, 156, 220, 241, 250, 261, 269, 286, 295, 345, 359, 361, 381, 399, 420]),
  (50670, [3, 40, 107, 156, 220, 241, 250, 261, 269, 286, 295, 345, 359, 361, 381, 399, 420]),
  (44400, [1, 3, 171, 238, 258, 262, 280, 290, 299, 305, 326, 336, 395, 413, 430, 433]),
  (44400, [1, 3, 171, 280, 287, 290, 305, 306, 324, 326, 336, 352, 409, 413, 430, 433]),
  (42660, [1, 3, 171, 181, 278, 333, 341, 422, 425, 431]),
  (51120, [1, 41, 181, 191, 192, 278, 333, 341, 422, 431]),
  (50040, [1, 41, 181, 191, 192, 212, 219, 229, 233, 234]),
  (48480, [39, 41, 106, 141, 143, 181, 191, 192, 212, 219, 229, 233, 234]),
  (51360, [39, 41, 106, 126, 139, 159, 173, 182, 200, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (51000, [39, 41, 106, 126, 139, 159, 173, 199, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50640, [39, 41, 106, 126, 139, 159, 175, 199, 210, 217, 227, 236, 237, 254, 267, 303, 364, 391, 405]),
  (50640, [39, 41, 106, 112, 139, 157, 175, 199, 210, 217, 227, 236, 237, 254, 267, 303, 364, 391, 405]),
  (51390, [2, 39, 110, 128, 155, 172, 174, 183, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (46710, [2, 39, 110, 128, 155, 172, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (48480, [39, 41, 106, 141, 143, 182, 190, 192, 212, 219, 229, 233, 234]),
  (51360, [39, 41, 106, 124, 141, 159, 173, 182, 200, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50640, [39, 41, 106, 112, 139, 157, 175, 198, 210, 217, 227, 236, 237, 254, 267, 303, 364, 391, 405]),
  (51480, [39, 41, 106, 139, 157, 174, 198, 208, 210, 217, 227, 236, 237, 253, 266, 294, 308, 329, 356, 369, 404, 418, 437]),
  (48780, [2, 39, 108, 157, 172, 174, 209, 211, 216, 221, 226, 253, 294, 308, 356, 369, 418]),
  (51390, [2, 39, 108, 128, 157, 172, 174, 183, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (50040, [1, 41, 182, 190, 192, 212, 219, 229, 233, 234]),
  (51000, [39, 41, 106, 124, 141, 159, 173, 199, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50640, [39, 41, 106, 126, 139, 159, 175, 198, 210, 217, 227, 236, 237, 254, 267, 303, 364, 391, 405]),
  (46710, [2, 39, 108, 128, 157, 172, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (45360, [3, 40, 107, 156, 238, 258, 262, 299, 336, 395, 413, 430, 433]),
  (45120, [1, 3, 171, 181, 280, 287, 290, 305, 306, 324, 326, 336, 352, 409, 413, 430, 433])
]

private def profileTable_chunk_3 : List (Nat × List Nat) := [
  (47040, [39, 41, 106, 141, 143, 173, 182, 192, 212, 219, 229, 233, 234]),
  (49560, [39, 41, 106, 141, 159, 173, 182, 200, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50040, [2, 39, 112, 139, 157, 172, 175, 210, 217, 227, 236, 237, 254, 303, 364, 405]),
  (50580, [2, 39, 139, 157, 172, 174, 208, 210, 217, 227, 236, 237, 253, 294, 308, 356, 369, 418]),
  (47700, [2, 39, 139, 157, 172, 174, 209, 211, 216, 221, 226, 253, 294, 308, 356, 369, 418]),
  (50310, [2, 39, 128, 139, 157, 172, 174, 183, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (51390, [3, 40, 107, 109, 129, 158, 220, 241, 250, 261, 269, 286, 295, 345, 359, 361, 381, 399, 420]),
  (51120, [1, 41, 182, 190, 192, 278, 333, 341, 422, 431]),
  (48960, [1, 41, 173, 182, 192, 212, 219, 229, 233, 234]),
  (49560, [39, 41, 106, 141, 159, 173, 175, 199, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (51000, [39, 41, 106, 124, 141, 159, 174, 198, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50640, [39, 41, 106, 124, 141, 159, 175, 198, 210, 217, 227, 236, 237, 254, 267, 303, 364, 391, 405]),
  (50040, [2, 39, 126, 139, 159, 172, 175, 210, 217, 227, 236, 237, 254, 303, 364, 405]),
  (45990, [2, 39, 128, 139, 157, 172, 209, 211, 221, 226, 240, 268, 285, 344, 358, 398, 419]),
  (49560, [39, 41, 106, 141, 159, 174, 175, 198, 213, 218, 225, 228, 235, 254, 267, 303, 364, 391, 405]),
  (50040, [2, 39, 124, 141, 159, 172, 175, 210, 217, 227, 236, 237, 254, 303, 364, 405]),
  (52110, [3, 40, 107, 129, 140, 158, 220, 241, 250, 261, 269, 286, 295, 345, 359, 361, 381, 399, 420]),
  (46620, [3, 40, 107, 156, 220, 244, 250, 261, 295, 327, 339, 347, 381, 400, 421]),
  (43020, [3, 40, 107, 156, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (45648, [3, 40, 107, 156, 181, 238, 258, 262, 299, 336, 395, 413, 430, 433]),
  (46368, [3, 40, 107, 156, 181, 287, 306, 324, 336, 352, 409, 413, 430, 433]),
  (40320, [1, 3, 171, 181, 282, 287, 324, 337, 352, 409, 414, 426]),
  (40320, [1, 3, 171, 181, 278, 282, 333, 337, 341, 414, 422, 426]),
  (47880, [1, 41, 173, 182, 192, 278, 333, 341, 422, 431]),
  (49020, [39, 41, 106, 141, 143, 161, 173, 182, 192, 201, 212, 219, 229, 234, 255, 297, 392]),
  (49020, [39, 41, 106, 141, 143, 161, 173, 182, 193, 200, 212, 219, 229, 234, 255, 297, 392]),
  (49020, [39, 41, 106, 141, 143, 161, 173, 182, 193, 200, 213, 218, 228, 235, 255, 297, 392]),
  (49020, [39, 41, 106, 141, 145, 159, 173, 182, 193, 200, 213, 218, 228, 235, 255, 297, 392]),
  (47160, [2, 39, 141, 159, 172, 174, 175, 213, 218, 225, 228, 235, 254, 303, 364, 405]),
  (47160, [2, 39, 141, 159, 172, 174, 175, 210, 217, 227, 236, 237, 254, 303, 364, 405]),
  (51300, [2, 39, 112, 130, 139, 157, 172, 175, 184, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (51300, [2, 39, 112, 130, 139, 157, 172, 176, 183, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406])
]

private def profileTable_chunk_4 : List (Nat × List Nat) := [
  (50220, [2, 39, 112, 130, 139, 157, 172, 176, 183, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (50220, [2, 39, 114, 128, 139, 157, 172, 176, 183, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (50310, [2, 39, 128, 139, 157, 172, 174, 183, 209, 211, 221, 226, 240, 285, 309, 344, 358, 398, 419]),
  (45990, [2, 39, 128, 139, 157, 172, 209, 211, 221, 226, 240, 285, 309, 344, 358, 398, 419]),
  (49140, [3, 40, 107, 111, 129, 156, 220, 244, 250, 261, 295, 327, 339, 347, 381, 400, 421]),
  (48240, [1, 41, 181, 191, 192, 278, 333, 341, 422]),
  (49680, [1, 41, 161, 173, 182, 192, 201, 212, 219, 229, 234]),
  (49020, [39, 41, 106, 141, 145, 159, 173, 175, 193, 199, 213, 218, 228, 235, 255, 297, 392]),
  (51300, [2, 39, 126, 130, 139, 159, 172, 175, 184, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (46260, [2, 39, 114, 128, 139, 157, 172, 176, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (49680, [1, 41, 161, 173, 182, 193, 200, 212, 219, 229, 234]),
  (49020, [39, 41, 106, 141, 143, 161, 173, 175, 193, 199, 213, 218, 228, 235, 255, 297, 392]),
  (51300, [2, 39, 126, 130, 139, 159, 172, 176, 183, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (46260, [2, 39, 112, 130, 139, 157, 172, 176, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (49140, [3, 40, 107, 109, 129, 158, 220, 244, 250, 261, 295, 327, 339, 347, 381, 400, 421]),
  (48240, [1, 41, 182, 190, 192, 278, 333, 341, 422]),
  (49020, [39, 41, 106, 141, 145, 159, 174, 175, 193, 198, 213, 218, 228, 235, 255, 297, 392]),
  (51300, [2, 39, 124, 130, 141, 159, 172, 175, 184, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (47340, [3, 40, 107, 111, 129, 156, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (48240, [1, 41, 181, 191, 192, 287, 324, 352, 409]),
  (49680, [1, 41, 161, 173, 175, 193, 199, 212, 219, 229, 234]),
  (49680, [1, 41, 161, 173, 175, 193, 199, 213, 218, 228, 235]),
  (49020, [39, 41, 106, 141, 143, 161, 174, 175, 193, 198, 213, 218, 228, 235, 255, 297, 392]),
  (51300, [2, 39, 124, 130, 141, 159, 172, 176, 183, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (48780, [2, 39, 126, 130, 139, 159, 172, 176, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (46260, [2, 39, 126, 130, 139, 159, 172, 176, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (48060, [3, 40, 107, 129, 140, 158, 220, 244, 250, 261, 295, 327, 339, 347, 381, 400, 421]),
  (43596, [3, 40, 107, 156, 181, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (42318, [3, 40, 107, 156, 181, 287, 324, 337, 352, 409, 414, 426]),
  (45360, [1, 41, 173, 182, 192, 278, 333, 341, 422]),
  (47070, [2, 39, 141, 145, 159, 172, 174, 175, 193, 213, 218, 228, 235, 255, 297, 392]),
  (48420, [2, 39, 130, 141, 159, 172, 174, 175, 184, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406])
]

private def profileTable_chunk_5 : List (Nat × List Nat) := [
  (49680, [1, 41, 161, 174, 175, 193, 198, 213, 218, 228, 235]),
  (47070, [2, 39, 141, 143, 161, 172, 174, 175, 193, 213, 218, 228, 235, 255, 297, 392]),
  (48420, [2, 39, 130, 141, 159, 172, 174, 176, 183, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (48780, [2, 39, 124, 130, 141, 159, 172, 176, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (47970, [3, 40, 107, 115, 129, 140, 148, 158, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (45090, [3, 40, 107, 129, 140, 158, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (47340, [3, 40, 107, 109, 129, 158, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (47916, [3, 40, 107, 111, 129, 156, 181, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (39096, [3, 40, 107, 156, 181, 238, 258, 328, 340, 395, 401, 415]),
  (39888, [3, 40, 107, 156, 181, 287, 324, 328, 340, 401, 409, 415]),
  (48816, [41, 107, 156, 181, 191, 192, 287, 324, 352, 409]),
  (48240, [1, 41, 182, 190, 192, 287, 324, 352, 409]),
  (41760, [1, 41, 173, 182, 192, 278, 333, 341]),
  (47880, [1, 41, 173, 182, 192, 201, 202, 278, 333, 341]),
  (47520, [1, 41, 173, 182, 192, 201, 202, 212, 219, 229]),
  (51120, [1, 41, 161, 163, 173, 182, 192, 201, 202, 212, 219, 229]),
  (49680, [1, 41, 161, 174, 175, 193, 198, 212, 219, 229, 234]),
  (46080, [1, 161, 172, 174, 175, 193, 213, 218, 228, 235]),
  (49680, [2, 39, 132, 141, 145, 159, 172, 174, 175, 185, 193, 213, 228, 235, 243, 257, 298, 393]),
  (49680, [2, 39, 132, 141, 145, 159, 172, 174, 175, 177, 184, 213, 228, 235, 243, 257, 298, 393]),
  (49320, [2, 39, 132, 141, 145, 159, 172, 174, 175, 177, 184, 227, 236, 237, 243, 257, 298, 393]),
  (49320, [2, 39, 116, 130, 141, 159, 172, 174, 175, 177, 184, 227, 236, 237, 243, 257, 298, 393]),
  (45180, [2, 39, 130, 141, 159, 172, 176, 210, 227, 236, 237, 242, 256, 304, 360, 384, 406]),
  (46260, [2, 39, 124, 130, 141, 159, 172, 176, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (49050, [2, 39, 114, 128, 139, 147, 157, 172, 176, 194, 211, 221, 245, 330, 348, 385, 407]),
  (44010, [2, 39, 114, 128, 139, 147, 157, 172, 211, 221, 245, 330, 348, 385, 407]),
  (51120, [1, 41, 161, 163, 173, 182, 193, 200, 202, 212, 219, 229]),
  (49680, [2, 39, 132, 141, 143, 161, 172, 174, 175, 185, 193, 213, 228, 235, 243, 257, 298, 393]),
  (49320, [2, 39, 116, 130, 141, 159, 172, 174, 176, 177, 183, 227, 236, 237, 243, 257, 298, 393]),
  (49050, [2, 39, 112, 130, 139, 147, 157, 172, 176, 194, 211, 221, 245, 330, 348, 385, 407]),
  (47916, [3, 40, 107, 109, 129, 158, 181, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (48816, [41, 107, 156, 182, 190, 192, 287, 324, 352, 409])
]

private def profileTable_chunk_6 : List (Nat × List Nat) := [
  (47520, [1, 41, 173, 182, 193, 200, 202, 212, 219, 229]),
  (49680, [2, 39, 132, 141, 143, 161, 172, 174, 175, 177, 184, 213, 228, 235, 243, 257, 298, 393]),
  (49320, [2, 39, 132, 141, 145, 159, 172, 174, 176, 177, 183, 227, 236, 237, 243, 257, 298, 393]),
  (44010, [2, 39, 112, 130, 139, 147, 157, 172, 211, 221, 245, 330, 348, 385, 407]),
  (45216, [3, 40, 107, 111, 129, 156, 181, 238, 258, 328, 340, 395, 401, 415]),
  (46296, [41, 107, 156, 181, 191, 192, 287, 324, 409]),
  (51480, [1, 41, 161, 163, 173, 175, 193, 199, 202, 212, 219, 229]),
  (48240, [1, 132, 161, 172, 174, 175, 185, 193, 213, 228, 235]),
  (46080, [2, 39, 116, 130, 141, 159, 172, 176, 177, 227, 236, 237, 243, 257, 298, 393]),
  (49050, [2, 39, 126, 130, 139, 147, 159, 172, 176, 194, 211, 221, 245, 330, 348, 385, 407]),
  (47970, [3, 40, 107, 113, 131, 140, 148, 158, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (48492, [3, 40, 107, 129, 140, 158, 181, 220, 244, 250, 261, 295, 327, 339, 347, 381, 400, 421]),
  (44892, [3, 40, 107, 129, 140, 158, 181, 238, 244, 258, 299, 327, 339, 347, 395, 400, 421]),
  (45864, [41, 107, 156, 173, 182, 192, 287, 324, 352, 409]),
  (45864, [41, 107, 156, 173, 182, 192, 278, 333, 341, 422]),
  (47880, [1, 41, 173, 182, 193, 200, 202, 278, 333, 341]),
  (47520, [1, 41, 173, 175, 193, 199, 202, 212, 219, 229]),
  (46080, [1, 161, 172, 174, 175, 193, 212, 219, 229, 234]),
  (48240, [1, 132, 161, 172, 174, 175, 177, 184, 213, 228, 235]),
  (49680, [2, 39, 132, 141, 143, 161, 172, 174, 176, 177, 183, 213, 228, 235, 243, 257, 298, 393]),
  (49320, [2, 39, 132, 141, 143, 161, 172, 174, 176, 177, 183, 227, 236, 237, 243, 257, 298, 393]),
  (46080, [2, 39, 132, 141, 145, 159, 172, 176, 177, 227, 236, 237, 243, 257, 298, 393]),
  (42660, [2, 39, 130, 141, 159, 172, 176, 211, 221, 226, 242, 256, 304, 360, 384, 406]),
  (44010, [2, 39, 126, 130, 139, 147, 159, 172, 211, 221, 245, 330, 348, 385, 407]),
  (45216, [3, 40, 107, 109, 129, 158, 181, 238, 258, 328, 340, 395, 401, 415]),
  (46296, [41, 107, 156, 182, 190, 192, 287, 324, 409]),
  (51480, [1, 41, 161, 163, 174, 175, 193, 198, 202, 212, 219, 229]),
  (49050, [2, 39, 124, 130, 141, 147, 159, 172, 176, 194, 211, 221, 245, 330, 348, 385, 407]),
  (47520, [1, 41, 174, 175, 193, 198, 202, 212, 219, 229]),
  (48240, [1, 132, 161, 172, 174, 176, 177, 183, 213, 228, 235]),
  (46080, [2, 39, 132, 141, 143, 161, 172, 176, 177, 227, 236, 237, 243, 257, 298, 393]),
  (44010, [2, 39, 124, 130, 141, 147, 159, 172, 211, 221, 245, 330, 348, 385, 407])
]

private def profileTable_chunk_7 : List (Nat × List Nat) := [
  (45810, [3, 40, 107, 129, 140, 158, 181, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (40392, [3, 40, 107, 129, 140, 158, 181, 238, 258, 328, 340, 395, 401, 415]),
  (43704, [41, 107, 156, 173, 182, 192, 287, 324, 409]),
  (42264, [41, 107, 156, 173, 182, 192, 278, 333, 341]),
  (47880, [1, 161, 163, 172, 174, 175, 193, 202, 212, 219, 229]),
  (45450, [2, 39, 130, 141, 147, 159, 172, 176, 194, 211, 221, 245, 330, 348, 385, 407]),
  (47970, [3, 40, 107, 127, 131, 140, 148, 160, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (48618, [3, 40, 107, 115, 129, 140, 148, 158, 181, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (41310, [3, 40, 107, 129, 140, 158, 181, 220, 250, 332, 381, 387, 402]),
  (37710, [3, 40, 107, 129, 140, 158, 181, 238, 332, 387, 395, 402]),
  (51192, [41, 107, 111, 129, 156, 181, 191, 192, 238, 258, 395]),
  (50688, [41, 107, 111, 129, 156, 181, 191, 192, 287, 324, 409]),
  (40104, [41, 107, 156, 173, 182, 192, 287, 324]),
  (40104, [41, 107, 156, 173, 182, 192, 278, 333]),
  (48312, [41, 107, 156, 173, 182, 192, 201, 202, 278, 333, 341]),
  (47880, [1, 41, 173, 175, 193, 199, 202, 278, 333, 341]),
  (43920, [1, 172, 174, 175, 193, 202, 212, 219, 229]),
  (50040, [1, 134, 161, 163, 172, 174, 175, 186, 193, 202, 212, 229]),
  (50040, [1, 134, 161, 163, 172, 174, 175, 185, 193, 203, 212, 229]),
  (50040, [1, 134, 161, 163, 172, 174, 175, 185, 193, 203, 213, 228]),
  (50040, [1, 132, 161, 165, 172, 174, 175, 185, 193, 203, 213, 228]),
  (43200, [1, 132, 161, 172, 176, 177, 213, 228, 235]),
  (43200, [1, 132, 161, 172, 176, 177, 227, 236, 237]),
  (46980, [2, 39, 116, 130, 141, 149, 159, 172, 176, 177, 195, 236, 237, 247, 394]),
  (46980, [2, 39, 116, 130, 141, 149, 159, 172, 176, 178, 194, 236, 237, 247, 394]),
  (45900, [2, 39, 116, 130, 141, 149, 159, 172, 176, 178, 194, 221, 247, 394]),
  (45900, [2, 39, 118, 130, 141, 147, 159, 172, 176, 178, 194, 221, 247, 394]),
  (40410, [2, 39, 130, 141, 147, 159, 172, 211, 221, 245, 330, 348, 385, 407]),
  (45918, [3, 40, 107, 115, 129, 140, 148, 158, 181, 220, 250, 332, 381, 387, 402]),
  (46440, [41, 107, 156, 173, 182, 192, 201, 202, 278, 333]),
  (46080, [1, 134, 172, 174, 175, 186, 193, 202, 212, 229]),
  (50400, [1, 132, 161, 165, 172, 174, 175, 177, 184, 203, 213, 228])
]

private def profileTable_chunk_8 : List (Nat × List Nat) := [
  (46980, [2, 39, 132, 141, 145, 149, 159, 172, 176, 177, 195, 236, 237, 247, 394]),
  (41220, [2, 39, 118, 130, 141, 147, 159, 172, 178, 221, 247, 394]),
  (48618, [3, 40, 107, 113, 131, 140, 148, 158, 181, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (51192, [41, 107, 109, 129, 158, 181, 191, 192, 238, 258, 395]),
  (50688, [41, 107, 111, 129, 156, 182, 190, 192, 287, 324, 409]),
  (48312, [41, 107, 156, 173, 182, 193, 200, 202, 278, 333, 341]),
  (46080, [1, 134, 172, 174, 175, 185, 193, 203, 212, 229]),
  (50400, [1, 134, 161, 163, 172, 174, 175, 177, 184, 203, 213, 228]),
  (46980, [2, 39, 132, 141, 145, 149, 159, 172, 176, 178, 194, 236, 237, 247, 394]),
  (41220, [2, 39, 116, 130, 141, 149, 159, 172, 178, 221, 247, 394]),
  (45918, [3, 40, 107, 113, 131, 140, 148, 158, 181, 220, 250, 332, 381, 387, 402]),
  (46440, [41, 107, 156, 173, 182, 193, 200, 202, 278, 333]),
  (50400, [1, 132, 161, 165, 172, 174, 176, 177, 183, 203, 213, 228]),
  (46980, [2, 39, 132, 141, 143, 149, 161, 172, 176, 177, 195, 236, 237, 247, 394]),
  (47970, [3, 40, 107, 125, 131, 142, 148, 160, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (48618, [3, 40, 107, 127, 131, 140, 148, 160, 181, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (44118, [3, 40, 107, 115, 129, 140, 148, 158, 181, 238, 332, 387, 395, 402]),
  (48024, [41, 107, 129, 140, 158, 181, 191, 192, 238, 258, 395]),
  (51192, [41, 107, 109, 129, 158, 182, 190, 192, 238, 258, 395]),
  (50688, [41, 107, 109, 129, 158, 182, 190, 192, 287, 324, 409]),
  (47952, [41, 107, 111, 129, 156, 173, 182, 192, 287, 324, 409]),
  (46440, [41, 107, 156, 173, 182, 192, 201, 202, 287, 324]),
  (48312, [41, 107, 156, 173, 175, 193, 199, 202, 278, 333, 341]),
  (47880, [1, 41, 174, 175, 193, 198, 202, 278, 333, 341]),
  (46080, [1, 134, 172, 174, 175, 177, 184, 203, 212, 229]),
  (46080, [1, 134, 172, 174, 175, 177, 184, 203, 213, 228]),
  (50400, [1, 134, 161, 163, 172, 174, 176, 177, 183, 203, 213, 228]),
  (46980, [2, 39, 132, 141, 143, 149, 161, 172, 176, 178, 194, 236, 237, 247, 394]),
  (43380, [2, 39, 132, 141, 145, 149, 159, 172, 178, 236, 237, 247, 394]),
  (41220, [2, 39, 132, 141, 145, 149, 159, 172, 178, 221, 247, 394]),
  (45918, [3, 40, 107, 127, 131, 140, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (46080, [41, 107, 129, 140, 158, 181, 191, 192, 238, 395])
]

private def profileTable_chunk_9 : List (Nat × List Nat) := [
  (46152, [41, 107, 111, 129, 156, 173, 182, 192, 287, 324]),
  (46368, [41, 107, 156, 173, 175, 193, 199, 202, 278, 333]),
  (45720, [1, 132, 161, 165, 172, 176, 177, 203, 213, 228]),
  (45360, [1, 132, 149, 161, 172, 176, 177, 195, 236, 237]),
  (48618, [3, 40, 107, 125, 131, 142, 148, 160, 181, 220, 246, 250, 295, 331, 349, 381, 386, 408]),
  (48024, [41, 107, 129, 140, 158, 182, 190, 192, 238, 258, 395]),
  (47952, [41, 107, 109, 129, 158, 173, 182, 192, 287, 324, 409]),
  (48312, [41, 107, 156, 174, 175, 193, 198, 202, 278, 333, 341]),
  (46080, [1, 134, 172, 174, 176, 177, 183, 203, 213, 228]),
  (45720, [1, 134, 161, 163, 172, 176, 177, 203, 213, 228]),
  (45360, [1, 132, 149, 161, 172, 176, 178, 194, 236, 237]),
  (43380, [2, 39, 132, 141, 143, 149, 161, 172, 178, 236, 237, 247, 394]),
  (45918, [3, 40, 107, 125, 131, 142, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (46080, [41, 107, 129, 140, 158, 182, 190, 192, 238, 395]),
  (46152, [41, 107, 109, 129, 158, 173, 182, 192, 287, 324]),
  (46368, [41, 107, 156, 174, 175, 193, 198, 202, 278, 333]),
  (42210, [3, 40, 60, 107, 119, 131, 142, 148, 160, 188, 381, 389]),
  (42210, [3, 40, 60, 107, 131, 136, 142, 148, 160, 188, 381, 389]),
  (49518, [3, 13, 40, 107, 125, 131, 142, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (44118, [3, 40, 107, 113, 131, 140, 148, 158, 181, 238, 332, 387, 395, 402]),
  (48816, [41, 107, 115, 129, 140, 148, 158, 181, 191, 192, 238]),
  (48672, [41, 44, 75, 107, 129, 140, 158, 182, 190, 192, 238]),
  (38016, [22, 41, 44, 107, 129, 158, 182, 192, 238]),
  (40080, [22, 41, 44, 107, 129, 158, 182, 192, 324]),
  (48528, [5, 22, 41, 107, 109, 129, 158, 173, 182, 192, 287]),
  (50616, [41, 107, 111, 129, 156, 173, 182, 192, 201, 202, 287, 324]),
  (46440, [41, 107, 156, 173, 182, 193, 200, 202, 287, 324]),
  (48168, [42, 91, 107, 156, 174, 175, 193, 198, 202, 278]),
  (37800, [30, 42, 107, 174, 175, 193, 202, 278]),
  (46080, [30, 42, 107, 174, 175, 179, 186, 193, 202, 278]),
  (46440, [4, 30, 172, 174, 175, 179, 186, 193, 202, 229]),
  (49680, [4, 30, 120, 134, 172, 174, 175, 179, 186, 193, 202, 229])
]

private def profileTable_chunk_10 : List (Nat × List Nat) := [
  (47160, [4, 30, 134, 172, 174, 175, 186, 193, 202, 212, 229]),
  (46080, [1, 134, 172, 174, 176, 177, 183, 203, 212, 229]),
  (40320, [1, 134, 172, 176, 177, 203, 213, 228]),
  (49320, [1, 132, 151, 161, 165, 172, 176, 177, 196, 203, 213]),
  (49320, [1, 132, 151, 161, 165, 172, 176, 177, 195, 204, 213]),
  (48960, [1, 132, 151, 161, 165, 172, 176, 177, 195, 204, 237]),
  (48960, [1, 132, 149, 161, 167, 172, 176, 177, 195, 204, 237]),
  (40320, [1, 132, 149, 161, 172, 178, 236, 237]),
  (41220, [2, 39, 132, 141, 143, 149, 161, 172, 178, 221, 247, 394]),
  (42660, [2, 39, 59, 118, 130, 141, 147, 159, 172, 178, 221, 247, 394]),
  (42210, [2, 39, 59, 118, 130, 141, 147, 159, 172, 178, 221, 388]),
  (42210, [2, 39, 59, 118, 130, 141, 147, 159, 172, 187, 221, 388]),
  (47160, [4, 30, 134, 172, 174, 175, 185, 193, 203, 212, 229]),
  (42660, [2, 39, 59, 116, 130, 141, 149, 159, 172, 178, 221, 247, 394]),
  (49680, [4, 30, 120, 134, 172, 174, 175, 179, 185, 193, 203, 229]),
  (49320, [1, 134, 151, 161, 163, 172, 176, 177, 196, 203, 213]),
  (48960, [1, 132, 149, 161, 167, 172, 176, 178, 194, 204, 237]),
  (42210, [2, 39, 59, 116, 130, 141, 149, 159, 172, 178, 221, 388]),
  (49518, [3, 13, 40, 107, 127, 131, 140, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (48816, [41, 107, 113, 131, 140, 148, 158, 181, 191, 192, 238]),
  (49608, [41, 44, 75, 107, 129, 140, 148, 158, 181, 191, 192, 238]),
  (49608, [41, 44, 75, 107, 129, 140, 148, 158, 182, 190, 192, 238]),
  (52992, [5, 22, 41, 107, 109, 129, 158, 173, 182, 192, 201, 202, 287]),
  (52992, [5, 22, 41, 107, 111, 129, 156, 173, 182, 192, 201, 202, 287]),
  (50616, [41, 107, 111, 129, 156, 173, 182, 193, 200, 202, 287, 324]),
  (48168, [42, 91, 107, 156, 173, 175, 193, 199, 202, 278]),
  (46440, [4, 30, 172, 174, 175, 179, 185, 193, 203, 229]),
  (47520, [4, 30, 134, 172, 174, 175, 177, 184, 203, 212, 229]),
  (49320, [1, 134, 151, 161, 163, 172, 176, 177, 195, 204, 213]),
  (48960, [1, 132, 151, 161, 165, 172, 176, 178, 194, 204, 237]),
  (42660, [2, 39, 59, 132, 141, 145, 149, 159, 172, 178, 221, 247, 394]),
  (42210, [2, 39, 59, 116, 130, 141, 149, 159, 172, 187, 221, 388])
]

private def profileTable_chunk_11 : List (Nat × List Nat) := [
  (49608, [41, 44, 75, 107, 131, 140, 148, 158, 181, 191, 192, 238]),
  (52992, [5, 22, 41, 107, 111, 129, 156, 173, 182, 193, 200, 202, 287]),
  (47520, [4, 30, 134, 172, 174, 176, 177, 183, 203, 212, 229]),
  (42660, [2, 39, 59, 132, 141, 143, 149, 161, 172, 178, 221, 247, 394]),
  (46080, [22, 41, 44, 107, 115, 129, 148, 158, 182, 192, 238]),
  (46440, [22, 41, 44, 107, 129, 158, 182, 192, 201, 202, 324]),
  (49920, [4, 30, 120, 134, 172, 174, 175, 177, 179, 184, 203, 229]),
  (44280, [1, 134, 151, 172, 176, 177, 196, 203, 213]),
  (44280, [1, 132, 149, 161, 167, 172, 178, 204, 237]),
  (42210, [2, 39, 59, 132, 141, 145, 149, 159, 172, 178, 221, 388]),
  (42210, [3, 40, 60, 107, 117, 131, 142, 150, 160, 188, 381, 389]),
  (50454, [3, 13, 40, 44, 75, 107, 131, 140, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (53208, [13, 41, 44, 75, 107, 131, 140, 148, 160, 181, 191, 192, 250]),
  (53208, [13, 41, 44, 75, 107, 131, 140, 148, 160, 181, 191, 192, 238]),
  (53208, [13, 41, 44, 75, 107, 131, 140, 148, 158, 181, 191, 192, 238]),
  (49608, [41, 44, 75, 107, 131, 140, 148, 158, 182, 190, 192, 238]),
  (52992, [5, 22, 41, 107, 109, 129, 158, 173, 182, 193, 200, 202, 287]),
  (52992, [22, 42, 91, 107, 111, 129, 156, 173, 182, 193, 202, 287]),
  (53280, [22, 42, 91, 107, 111, 129, 156, 173, 175, 193, 202, 287]),
  (53280, [22, 42, 91, 107, 111, 129, 156, 173, 175, 193, 202, 278]),
  (52776, [5, 22, 42, 107, 156, 173, 175, 193, 199, 202, 278]),
  (46080, [30, 42, 107, 174, 175, 179, 185, 193, 203, 278]),
  (46920, [4, 30, 172, 174, 175, 177, 179, 184, 203, 229]),
  (42120, [4, 30, 134, 172, 176, 177, 203, 212, 229]),
  (42120, [4, 30, 134, 172, 176, 177, 203, 213, 228]),
  (44280, [1, 134, 151, 172, 176, 177, 195, 204, 213]),
  (49320, [1, 134, 151, 161, 163, 172, 176, 178, 194, 204, 213]),
  (48960, [1, 134, 151, 161, 163, 172, 176, 178, 194, 204, 237]),
  (44280, [1, 132, 151, 161, 165, 172, 178, 204, 237]),
  (41400, [1, 59, 132, 149, 161, 172, 178, 236, 237]),
  (39240, [1, 59, 132, 149, 161, 172, 178, 221]),
  (42210, [2, 39, 59, 132, 141, 145, 149, 159, 172, 187, 221, 388])
]

private def profileTable_chunk_12 : List (Nat × List Nat) := [
  (46080, [22, 41, 44, 107, 113, 131, 148, 158, 182, 192, 238]),
  (46440, [22, 41, 44, 107, 129, 158, 182, 193, 200, 202, 324]),
  (49920, [4, 30, 120, 134, 172, 174, 176, 177, 179, 183, 203, 229]),
  (42210, [2, 39, 59, 132, 141, 143, 149, 161, 172, 178, 221, 388]),
  (50454, [3, 13, 40, 44, 75, 107, 131, 142, 148, 160, 181, 220, 250, 332, 381, 387, 402]),
  (53208, [13, 41, 44, 75, 107, 131, 140, 148, 158, 182, 190, 192, 238]),
  (52992, [22, 42, 91, 107, 109, 129, 158, 173, 182, 193, 202, 287]),
  (52776, [5, 22, 42, 107, 156, 174, 175, 193, 198, 202, 278]),
  (48690, [3, 40, 44, 60, 75, 107, 131, 136, 142, 148, 160, 389]),
  (49680, [13, 22, 41, 44, 107, 113, 131, 148, 158, 182, 192, 238]),
  (48240, [22, 42, 44, 91, 107, 129, 158, 182, 193, 200, 202]),
  (46080, [5, 22, 30, 42, 107, 174, 175, 193, 202, 278]),
  (46080, [4, 30, 134, 151, 172, 176, 177, 196, 203, 213]),
  (45360, [1, 59, 132, 149, 161, 167, 172, 178, 204, 237]),
  (48690, [3, 40, 44, 60, 75, 107, 119, 131, 142, 148, 160, 389]),
  (53208, [13, 41, 44, 75, 107, 131, 142, 148, 160, 181, 191, 192, 250]),
  (53208, [13, 41, 44, 75, 107, 131, 140, 148, 160, 182, 190, 192, 238]),
  (49680, [13, 22, 41, 44, 107, 115, 129, 148, 158, 182, 192, 238]),
  (48240, [22, 42, 44, 91, 107, 129, 158, 182, 192, 201, 202]),
  (53280, [22, 42, 91, 107, 109, 129, 158, 173, 175, 193, 202, 287]),
  (53280, [22, 42, 91, 107, 111, 129, 156, 174, 175, 193, 202, 278]),
  (54360, [5, 22, 30, 42, 107, 174, 175, 179, 186, 193, 202, 278]),
  (46920, [4, 30, 172, 174, 176, 177, 179, 183, 203, 229]),
  (46080, [4, 30, 134, 151, 172, 176, 177, 195, 204, 213]),
  (44280, [1, 134, 151, 172, 176, 178, 194, 204, 213]),
  (44280, [1, 134, 151, 161, 163, 172, 178, 204, 237]),
  (45360, [1, 59, 132, 151, 161, 165, 172, 178, 204, 237]),
  (42210, [2, 39, 59, 132, 141, 143, 149, 161, 172, 187, 221, 388]),
  (52416, [41, 44, 60, 75, 107, 131, 136, 142, 148, 160, 192]),
  (49680, [13, 22, 41, 44, 107, 127, 131, 148, 160, 182, 192, 238]),
  (48560, [22, 42, 44, 91, 107, 129, 158, 175, 193, 199, 202]),
  (50040, [5, 22, 30, 42, 107, 111, 129, 174, 175, 193, 202, 278])
]

private def profileTable_chunk_13 : List (Nat × List Nat) := [
  (44760, [4, 30, 120, 134, 172, 176, 177, 179, 203, 229]),
  (48690, [3, 40, 44, 60, 75, 107, 117, 131, 142, 150, 160, 389]),
  (54360, [5, 22, 30, 42, 107, 174, 175, 179, 185, 193, 203, 278]),
  (46080, [4, 30, 134, 151, 172, 176, 178, 194, 204, 213]),
  (45360, [1, 59, 134, 151, 161, 163, 172, 178, 204, 237]),
  (48690, [3, 40, 44, 60, 75, 107, 133, 142, 146, 150, 160, 389]),
  (52416, [41, 44, 60, 75, 107, 119, 131, 142, 148, 160, 192]),
  (52416, [41, 44, 62, 77, 107, 131, 136, 142, 148, 160, 191, 192]),
  (45968, [23, 41, 44, 62, 107, 131, 136, 148, 160, 188, 192]),
  (45248, [23, 41, 44, 62, 107, 131, 136, 148, 160, 192]),
  (38048, [23, 41, 44, 62, 107, 131, 148, 160, 192]),
  (49680, [14, 23, 41, 44, 107, 127, 131, 148, 160, 182, 192, 238]),
  (49680, [13, 22, 42, 44, 91, 107, 129, 148, 158, 182, 192, 238]),
  (53904, [13, 22, 42, 44, 107, 129, 148, 158, 182, 192, 201, 202, 238]),
  (52704, [13, 22, 42, 44, 107, 129, 148, 158, 182, 192, 201, 202]),
  (51840, [13, 22, 42, 44, 107, 129, 158, 182, 192, 201, 202]),
  (48560, [22, 42, 46, 93, 107, 129, 158, 175, 193, 199, 202]),
  (38624, [22, 31, 42, 46, 107, 129, 175, 193, 202]),
  (50040, [6, 22, 31, 42, 107, 111, 129, 174, 175, 193, 202, 278]),
  (54648, [5, 22, 30, 42, 107, 111, 129, 174, 175, 179, 186, 193, 202, 278]),
  (55080, [5, 22, 30, 42, 107, 174, 175, 177, 179, 184, 203, 278]),
  (54240, [4, 5, 22, 30, 172, 174, 175, 177, 179, 184, 203]),
  (40560, [4, 30, 172, 176, 177, 179, 203, 229]),
  (48720, [4, 30, 120, 134, 153, 172, 176, 177, 179, 197, 203]),
  (48720, [4, 30, 120, 134, 153, 172, 176, 177, 180, 196, 203]),
  (48720, [4, 30, 122, 134, 151, 172, 176, 177, 180, 196, 203]),
  (46800, [4, 30, 59, 134, 151, 172, 176, 178, 194, 204, 213]),
  (40680, [4, 30, 59, 134, 151, 172, 178, 204, 213]),
  (40920, [4, 30, 59, 134, 151, 172, 178, 204, 237]),
  (46560, [4, 30, 59, 134, 151, 161, 163, 172, 178, 204, 237]),
  (48000, [1, 59, 132, 149, 161, 167, 169, 172, 178, 204, 205]),
  (44160, [1, 59, 132, 149, 161, 167, 169, 172, 178, 189])
]

private def profileTable_chunk_14 : List (Nat × List Nat) := [
  (43200, [1, 59, 132, 137, 149, 161, 172, 178, 189]),
  (39240, [1, 59, 132, 149, 161, 172, 187, 221]),
  (48690, [2, 39, 43, 59, 74, 132, 141, 145, 149, 159, 172, 388]),
  (52416, [41, 44, 62, 77, 107, 119, 131, 142, 148, 160, 191, 192]),
  (49680, [13, 22, 42, 44, 91, 107, 131, 148, 158, 182, 192, 238]),
  (51840, [13, 22, 42, 44, 107, 129, 158, 182, 193, 200, 202]),
  (54648, [6, 22, 31, 42, 107, 111, 129, 174, 175, 179, 186, 193, 202, 278]),
  (54240, [4, 5, 22, 30, 172, 174, 176, 177, 179, 183, 203]),
  (48690, [2, 39, 43, 59, 74, 132, 141, 143, 149, 161, 172, 388]),
  (45968, [23, 41, 44, 62, 107, 119, 131, 148, 160, 188, 192]),
  (46880, [22, 31, 42, 46, 107, 129, 175, 179, 186, 193, 202]),
  (44880, [4, 30, 153, 172, 176, 177, 179, 197, 203]),
  (48720, [4, 30, 122, 134, 151, 172, 176, 177, 180, 195, 204]),
  (48000, [1, 59, 132, 151, 161, 165, 169, 172, 178, 204, 205]),
  (43200, [1, 59, 132, 137, 149, 161, 172, 187, 189]),
  (48690, [3, 40, 44, 62, 77, 107, 117, 131, 142, 150, 160, 389]),
  (52416, [41, 44, 62, 77, 107, 117, 131, 142, 150, 160, 191, 192]),
  (45248, [23, 41, 44, 62, 107, 119, 131, 148, 160, 192]),
  (49680, [14, 23, 42, 44, 107, 127, 131, 148, 160, 182, 192, 238]),
  (49680, [14, 23, 42, 44, 91, 107, 131, 148, 158, 182, 192, 238]),
  (53904, [13, 22, 42, 44, 107, 131, 148, 158, 182, 192, 201, 202, 238]),
  (52704, [13, 22, 42, 44, 107, 129, 148, 158, 182, 193, 200, 202]),
  (51840, [13, 22, 42, 46, 107, 129, 158, 182, 193, 200, 202]),
  (52160, [13, 22, 42, 46, 107, 129, 158, 175, 193, 199, 202]),
  (54648, [6, 22, 31, 42, 107, 111, 129, 174, 175, 179, 185, 193, 203, 278]),
  (54360, [6, 22, 31, 42, 107, 174, 175, 179, 185, 193, 203, 278]),
  (48360, [4, 5, 22, 30, 172, 176, 177, 179, 203, 229]),
  (44880, [4, 30, 153, 172, 176, 177, 180, 196, 203]),
  (48720, [4, 30, 120, 134, 153, 172, 176, 177, 180, 195, 204]),
  (46800, [4, 30, 59, 134, 151, 172, 176, 177, 195, 204, 213]),
  (46560, [4, 30, 59, 132, 151, 161, 165, 172, 178, 204, 237]),
  (44160, [1, 59, 132, 151, 161, 165, 169, 172, 178, 189])
]

private def profileTable_chunk_15 : List (Nat × List Nat) := [
  (44160, [1, 59, 132, 149, 161, 167, 169, 172, 187, 189]),
  (46200, [1, 43, 59, 74, 132, 149, 161, 172, 187, 221]),
  (45248, [23, 42, 44, 62, 91, 107, 131, 148, 160, 192]),
  (45824, [13, 22, 31, 42, 46, 107, 129, 175, 193, 202]),
  (53760, [4, 5, 22, 30, 172, 176, 177, 179, 197, 203]),
  (49440, [4, 30, 59, 122, 134, 151, 172, 176, 177, 180, 195, 204]),
  (49200, [4, 30, 59, 132, 151, 161, 165, 169, 172, 178, 204, 205]),
  (50880, [1, 43, 59, 74, 132, 137, 149, 161, 172]),
  (48690, [3, 40, 44, 62, 77, 107, 133, 142, 146, 150, 160, 389]),
  (52448, [23, 42, 44, 62, 91, 107, 131, 136, 148, 160, 192]),
  (53904, [14, 23, 42, 44, 107, 131, 148, 158, 182, 192, 201, 202, 238]),
  (52704, [13, 22, 42, 46, 107, 129, 148, 158, 182, 193, 200, 202]),
  (55080, [6, 22, 31, 42, 107, 174, 175, 177, 179, 184, 203, 278]),
  (53760, [4, 5, 22, 30, 172, 176, 177, 180, 196, 203]),
  (49440, [4, 30, 59, 120, 134, 153, 172, 176, 177, 180, 195, 204]),
  (45360, [4, 30, 59, 132, 151, 161, 165, 169, 172, 178, 189]),
  (51840, [1, 43, 59, 74, 132, 149, 161, 167, 169, 172]),
  (45968, [23, 41, 44, 62, 107, 117, 131, 150, 160, 188, 192]),
  (46880, [22, 31, 42, 46, 107, 129, 175, 179, 185, 193, 203]),
  (49440, [4, 30, 59, 122, 134, 151, 172, 176, 178, 180, 194, 204]),
  (49200, [4, 30, 59, 134, 151, 161, 163, 169, 172, 178, 204, 205]),
  (48690, [3, 40, 44, 62, 77, 107, 133, 142, 144, 150, 162, 389]),
  (52416, [41, 44, 62, 77, 107, 133, 142, 146, 150, 160, 192]),
  (45248, [23, 41, 44, 62, 107, 117, 131, 150, 160, 192]),
  (52448, [23, 42, 44, 62, 91, 107, 119, 131, 148, 160, 192]),
  (53904, [14, 23, 42, 44, 107, 131, 148, 160, 182, 192, 201, 202, 238]),
  (53904, [14, 23, 42, 46, 107, 131, 148, 158, 182, 192, 201, 202, 238]),
  (53904, [14, 23, 42, 46, 107, 131, 148, 158, 182, 193, 200, 202, 238]),
  (52704, [14, 23, 42, 46, 107, 131, 148, 158, 182, 193, 200, 202]),
  (52704, [14, 23, 42, 46, 107, 129, 148, 158, 182, 193, 200, 202]),
  (52976, [13, 22, 42, 46, 107, 129, 148, 158, 175, 193, 199, 202]),
  (54080, [13, 22, 31, 42, 46, 107, 129, 175, 179, 186, 193, 202])
]

private def profileTable_chunk_16 : List (Nat × List Nat) := [
  (55344, [6, 22, 31, 42, 107, 111, 129, 174, 175, 177, 179, 184, 203, 278]),
  (55080, [6, 22, 31, 42, 107, 174, 176, 177, 179, 183, 203, 278]),
  (54240, [4, 6, 22, 31, 172, 174, 176, 177, 179, 183, 203]),
  (53760, [4, 5, 22, 30, 172, 176, 177, 180, 195, 204]),
  (55680, [4, 5, 22, 30, 120, 172, 176, 177, 180, 195, 204]),
  (49440, [4, 30, 59, 120, 134, 153, 172, 176, 178, 180, 194, 204]),
  (45360, [4, 30, 59, 134, 151, 161, 163, 169, 172, 178, 189]),
  (51840, [4, 43, 59, 74, 132, 151, 161, 165, 169, 172]),
  (51840, [4, 43, 59, 74, 132, 149, 161, 167, 169, 172]),
  (48690, [2, 39, 43, 61, 76, 132, 141, 143, 149, 161, 172, 388]),
  (45968, [23, 41, 44, 62, 107, 133, 146, 150, 160, 188, 192]),
  (49520, [23, 42, 44, 62, 91, 107, 131, 148, 160, 192, 201, 202]),
  (50048, [13, 22, 31, 42, 46, 107, 115, 129, 148, 175, 193, 202]),
  (47584, [22, 31, 42, 46, 107, 129, 175, 177, 179, 184, 203]),
  (43680, [4, 30, 59, 122, 134, 151, 172, 178, 180, 204]),
  (43920, [4, 30, 59, 134, 151, 169, 172, 178, 204, 205]),
  (52448, [23, 42, 44, 62, 91, 107, 117, 131, 150, 160, 192]),
  (53904, [14, 23, 42, 46, 107, 131, 148, 160, 182, 192, 201, 202, 238]),
  (52976, [14, 23, 42, 46, 107, 129, 148, 158, 175, 193, 199, 202]),
  (54080, [13, 22, 31, 42, 46, 107, 129, 175, 179, 185, 193, 203]),
  (48360, [4, 6, 22, 31, 172, 176, 177, 179, 203, 229]),
  (55680, [4, 5, 22, 30, 120, 172, 176, 178, 180, 194, 204]),
  (51840, [4, 43, 59, 74, 134, 151, 161, 163, 169, 172]),
  (46200, [1, 43, 61, 76, 132, 149, 161, 172, 187, 221]),
  (49520, [23, 42, 46, 62, 93, 107, 131, 148, 160, 192, 201, 202]),
  (50048, [14, 23, 31, 42, 46, 107, 115, 129, 148, 175, 193, 202]),
  (53760, [4, 6, 22, 31, 172, 176, 177, 179, 197, 203]),
  (50880, [1, 43, 61, 76, 132, 137, 149, 161, 172]),
  (52416, [41, 44, 62, 77, 107, 133, 142, 144, 150, 162, 192]),
  (52448, [23, 42, 44, 62, 91, 107, 133, 146, 150, 160, 192]),
  (52448, [23, 42, 46, 62, 93, 107, 131, 136, 148, 160, 192]),
  (53120, [23, 42, 46, 62, 93, 107, 131, 136, 148, 160, 192, 202])
]

private def profileTable_chunk_17 : List (Nat × List Nat) := [
  (53904, [14, 23, 42, 46, 107, 131, 148, 160, 182, 193, 200, 202, 238]),
  (52976, [14, 23, 42, 46, 107, 131, 148, 158, 175, 193, 199, 202]),
  (45824, [14, 23, 31, 42, 46, 107, 129, 175, 193, 202]),
  (54784, [13, 22, 31, 42, 46, 107, 129, 175, 177, 179, 184, 203]),
  (55344, [6, 22, 31, 42, 107, 111, 129, 174, 176, 177, 179, 183, 203, 278]),
  (53760, [4, 6, 22, 31, 172, 176, 177, 180, 196, 203]),
  (53760, [4, 5, 22, 30, 172, 176, 178, 180, 194, 204]),
  (49920, [4, 5, 22, 30, 59, 120, 134, 153, 172, 178, 180, 204]),
  (49920, [4, 5, 22, 30, 59, 122, 134, 151, 172, 178, 180, 204]),
  (49680, [4, 30, 43, 59, 74, 134, 151, 169, 172, 178, 204, 205]),
  (46320, [4, 30, 43, 59, 74, 134, 151, 169, 172, 178, 189]),
  (51840, [4, 43, 61, 76, 132, 149, 161, 167, 169, 172]),
  (50880, [4, 43, 61, 76, 132, 137, 149, 161, 172]),
  (45968, [23, 41, 44, 62, 107, 133, 144, 150, 162, 188, 192]),
  (49520, [23, 42, 46, 62, 93, 107, 131, 148, 160, 193, 200, 202]),
  (50048, [14, 23, 31, 42, 46, 107, 113, 131, 148, 175, 193, 202]),
  (47584, [22, 31, 42, 46, 107, 129, 176, 177, 179, 183, 203]),
  (52448, [23, 42, 44, 62, 91, 107, 133, 144, 150, 162, 192]),
  (52448, [23, 42, 46, 62, 93, 107, 119, 131, 148, 160, 192]),
  (54080, [14, 23, 31, 42, 46, 107, 129, 175, 179, 186, 193, 202]),
  (54784, [13, 22, 31, 42, 46, 107, 129, 176, 177, 179, 183, 203]),
  (53760, [4, 6, 22, 31, 172, 176, 177, 180, 195, 204]),
  (51840, [4, 43, 61, 76, 132, 151, 161, 165, 169, 172]),
  (38400, [42, 44, 62, 79, 91, 133, 138, 150, 162]),
  (46320, [42, 44, 62, 79, 91, 107, 133, 150, 162, 188]),
  (51552, [24, 42, 44, 62, 91, 107, 133, 144, 150, 162, 192]),
  (52448, [23, 42, 46, 62, 93, 107, 117, 131, 150, 160, 192]),
  (53120, [23, 42, 46, 62, 93, 107, 119, 131, 148, 160, 192, 202]),
  (53120, [23, 42, 46, 62, 93, 107, 131, 136, 148, 160, 193, 202]),
  (49520, [23, 42, 46, 48, 95, 107, 131, 148, 160, 193, 200, 202]),
  (39104, [23, 32, 42, 46, 48, 107, 131, 148, 193, 202]),
  (50048, [7, 23, 32, 42, 46, 107, 113, 131, 148, 175, 193, 202])
]

private def profileTable_chunk_18 : List (Nat × List Nat) := [
  (54560, [14, 23, 31, 42, 46, 107, 129, 148, 175, 179, 186, 193, 202]),
  (54080, [14, 23, 31, 42, 46, 107, 129, 175, 179, 185, 193, 203]),
  (54144, [13, 22, 31, 42, 107, 129, 176, 177, 179, 183, 203]),
  (48960, [13, 15, 22, 31, 42, 107, 176, 177, 179, 203]),
  (56160, [13, 15, 22, 31, 42, 107, 176, 177, 179, 197, 203]),
  (56160, [4, 13, 15, 22, 31, 172, 176, 177, 179, 197, 203]),
  (50640, [4, 15, 22, 31, 59, 153, 172, 176, 177, 179, 197, 203]),
  (53760, [4, 6, 22, 31, 172, 176, 178, 180, 194, 204]),
  (46800, [4, 5, 22, 30, 59, 153, 172, 178, 180, 204]),
  (48720, [4, 5, 30, 59, 74, 134, 151, 172, 178, 180, 204]),
  (48000, [4, 5, 30, 59, 74, 134, 151, 172, 178, 204]),
  (48480, [4, 5, 30, 59, 74, 134, 151, 169, 172, 178, 204]),
  (46320, [4, 30, 43, 59, 74, 134, 151, 169, 172, 187, 189]),
  (51840, [4, 43, 61, 76, 134, 151, 161, 163, 169, 172]),
  (48240, [4, 30, 43, 61, 78, 132, 137, 149, 161, 172, 187, 189]),
  (52800, [4, 43, 61, 78, 90, 132, 137, 149, 161, 172]),
  (38400, [4, 43, 61, 78, 90, 132, 137, 149, 161]),
  (52448, [23, 42, 46, 62, 93, 107, 133, 146, 150, 160, 192]),
  (53120, [23, 42, 46, 48, 95, 107, 131, 136, 148, 160, 193, 200, 202]),
  (54784, [14, 23, 31, 42, 46, 107, 129, 175, 177, 179, 184, 203]),
  (50640, [4, 15, 22, 31, 59, 153, 172, 176, 177, 180, 196, 203]),
  (46800, [4, 6, 22, 31, 59, 153, 172, 178, 180, 204]),
  (46320, [4, 30, 43, 61, 76, 134, 151, 169, 172, 187, 189]),
  (49200, [4, 30, 43, 61, 78, 132, 149, 161, 167, 169, 172, 187, 189]),
  (45600, [42, 44, 62, 79, 91, 107, 133, 150, 162]),
  (46304, [23, 32, 42, 46, 48, 107, 131, 136, 148, 193, 202]),
  (56160, [4, 13, 15, 22, 31, 172, 176, 177, 180, 196, 203]),
  (48720, [4, 5, 30, 59, 120, 134, 153, 172, 178, 180, 204]),
  (48480, [4, 5, 30, 59, 74, 134, 151, 169, 172, 178, 189]),
  (53760, [4, 43, 61, 78, 90, 132, 149, 161, 167, 169, 172]),
  (51552, [24, 42, 46, 62, 93, 107, 133, 144, 150, 162, 192]),
  (51552, [42, 46, 62, 93, 107, 133, 146, 150, 160, 192])
]

private def profileTable_chunk_19 : List (Nat × List Nat) := [
  (53120, [23, 42, 46, 62, 93, 107, 117, 131, 150, 160, 192, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 119, 131, 148, 160, 192, 201, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 119, 131, 148, 160, 193, 200, 202]),
  (50960, [7, 23, 32, 42, 46, 107, 113, 131, 148, 175, 179, 193, 202]),
  (50960, [7, 23, 32, 42, 46, 107, 115, 129, 148, 175, 179, 193, 202]),
  (54560, [14, 23, 31, 42, 46, 107, 129, 148, 175, 179, 185, 193, 203]),
  (54144, [14, 23, 31, 42, 107, 129, 175, 177, 179, 184, 203]),
  (54144, [14, 23, 31, 42, 107, 129, 176, 177, 179, 183, 203]),
  (50640, [4, 15, 22, 31, 59, 153, 172, 176, 177, 180, 195, 204]),
  (49920, [4, 6, 22, 31, 59, 120, 134, 153, 172, 178, 180, 204]),
  (48000, [4, 5, 30, 59, 120, 134, 153, 172, 178, 204]),
  (48000, [4, 5, 30, 59, 74, 134, 151, 172, 178, 189]),
  (46320, [4, 30, 43, 61, 76, 134, 151, 169, 172, 178, 189]),
  (49200, [4, 30, 43, 61, 78, 132, 151, 161, 165, 169, 172, 187, 189]),
  (39360, [4, 43, 61, 78, 90, 132, 149, 161, 167, 169]),
  (45600, [42, 46, 62, 79, 93, 107, 133, 150, 162]),
  (48960, [14, 15, 23, 31, 42, 107, 176, 177, 179, 203]),
  (48720, [4, 6, 31, 59, 120, 134, 153, 172, 178, 180, 204]),
  (48480, [4, 5, 30, 61, 76, 134, 151, 169, 172, 178, 189]),
  (38400, [42, 46, 62, 79, 93, 133, 138, 150, 162]),
  (53120, [23, 42, 46, 62, 93, 107, 117, 131, 150, 160, 192, 201, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 117, 131, 150, 160, 192, 201, 202]),
  (50960, [7, 23, 32, 42, 46, 107, 115, 129, 148, 175, 179, 193, 203]),
  (56160, [14, 15, 23, 31, 42, 107, 176, 177, 179, 197, 203]),
  (50640, [4, 15, 22, 31, 59, 153, 172, 176, 178, 180, 194, 204]),
  (48000, [4, 6, 31, 59, 120, 134, 153, 172, 178, 204]),
  (48000, [4, 5, 30, 61, 122, 134, 151, 172, 178, 189]),
  (49200, [4, 30, 43, 61, 78, 134, 151, 161, 163, 169, 172, 187, 189]),
  (46304, [23, 32, 42, 46, 48, 107, 119, 131, 148, 193, 202]),
  (47072, [23, 32, 42, 46, 48, 107, 131, 148, 179, 186, 193, 202]),
  (56160, [4, 13, 15, 22, 31, 172, 176, 177, 180, 195, 204]),
  (48240, [4, 6, 31, 59, 74, 153, 172, 178, 180, 204])
]

private def profileTable_chunk_20 : List (Nat × List Nat) := [
  (48480, [4, 5, 30, 61, 76, 134, 151, 169, 172, 187, 189]),
  (53760, [4, 43, 61, 78, 90, 132, 151, 161, 165, 169, 172]),
  (39360, [42, 46, 62, 79, 93, 133, 150, 162, 168, 170]),
  (51552, [42, 46, 48, 95, 107, 133, 146, 150, 160, 192]),
  (52224, [42, 46, 48, 95, 107, 133, 146, 150, 160, 192, 202]),
  (52224, [24, 42, 46, 48, 107, 131, 150, 160, 192, 201, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 117, 131, 150, 160, 193, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 119, 131, 148, 160, 193, 202]),
  (50960, [7, 23, 32, 42, 46, 107, 113, 131, 148, 175, 179, 193, 203]),
  (53760, [23, 32, 42, 64, 107, 115, 129, 148, 175, 179, 193, 203]),
  (54528, [23, 32, 42, 64, 107, 115, 129, 148, 175, 177, 179, 184, 203]),
  (50544, [23, 32, 42, 64, 107, 129, 175, 177, 179, 184, 203]),
  (56160, [14, 15, 23, 31, 42, 107, 176, 177, 180, 196, 203]),
  (56160, [4, 14, 15, 23, 31, 172, 176, 177, 180, 196, 203]),
  (43680, [4, 15, 22, 31, 59, 153, 172, 178, 180, 204]),
  (47520, [4, 6, 31, 59, 74, 153, 172, 178, 204]),
  (48000, [4, 6, 31, 61, 120, 134, 153, 172, 178, 204]),
  (48000, [4, 6, 31, 61, 120, 134, 153, 172, 178, 189]),
  (48000, [4, 6, 31, 61, 76, 134, 151, 172, 178, 189]),
  (48000, [4, 5, 30, 61, 76, 134, 151, 172, 178, 189]),
  (48000, [4, 5, 30, 61, 76, 134, 151, 172, 187, 189]),
  (44160, [4, 30, 43, 61, 78, 134, 151, 169, 172, 187, 189]),
  (39360, [4, 43, 61, 78, 90, 132, 151, 161, 165, 169]),
  (39360, [4, 45, 61, 78, 92, 132, 149, 161, 167, 169]),
  (46304, [23, 32, 42, 46, 48, 107, 117, 131, 150, 193, 202]),
  (47072, [23, 32, 42, 46, 48, 107, 131, 148, 179, 185, 193, 203]),
  (56160, [4, 13, 15, 22, 31, 172, 176, 178, 180, 194, 204]),
  (53760, [4, 43, 61, 78, 90, 134, 151, 161, 163, 169, 172]),
  (51552, [24, 42, 46, 48, 95, 107, 133, 144, 150, 162, 192]),
  (52224, [24, 42, 46, 48, 107, 131, 150, 160, 193, 200, 202]),
  (53120, [23, 42, 46, 48, 95, 107, 117, 131, 150, 160, 193, 200, 202]),
  (53760, [23, 32, 42, 64, 107, 113, 131, 148, 175, 179, 193, 203])
]

private def profileTable_chunk_21 : List (Nat × List Nat) := [
  (50544, [7, 23, 32, 42, 64, 107, 129, 176, 177, 179, 203]),
  (56160, [4, 14, 15, 23, 31, 172, 176, 177, 180, 195, 204]),
  (47520, [4, 6, 31, 61, 76, 153, 172, 178, 204]),
  (48000, [4, 6, 31, 61, 76, 134, 151, 172, 187, 189]),
  (39360, [4, 45, 61, 78, 92, 132, 151, 161, 165, 169]),
  (45600, [42, 46, 48, 79, 95, 107, 133, 150, 162]),
  (51552, [42, 46, 48, 95, 107, 133, 144, 150, 162, 192]),
  (52224, [42, 46, 48, 95, 107, 117, 131, 150, 160, 193, 202]),
  (48880, [24, 32, 42, 46, 48, 107, 117, 131, 150, 193, 202]),
  (49632, [23, 32, 42, 48, 64, 107, 131, 148, 179, 185, 193, 203]),
  (48960, [7, 15, 23, 32, 42, 107, 176, 177, 179, 203]),
  (43920, [4, 15, 31, 59, 74, 153, 172, 178, 180, 204]),
  (45120, [4, 5, 30, 61, 78, 134, 151, 169, 172, 187, 189]),
  (38400, [42, 46, 48, 79, 95, 133, 138, 150, 162]),
  (52224, [24, 42, 46, 48, 107, 133, 150, 162, 192, 201, 202]),
  (52224, [42, 46, 48, 95, 107, 133, 146, 150, 160, 193, 202]),
  (48880, [24, 32, 42, 46, 48, 107, 119, 131, 148, 193, 202]),
  (50672, [23, 32, 42, 46, 48, 107, 131, 136, 148, 179, 186, 193, 202]),
  (49632, [23, 32, 42, 48, 64, 107, 131, 148, 179, 186, 193, 202]),
  (54528, [23, 32, 42, 64, 107, 113, 131, 148, 175, 177, 179, 184, 203]),
  (54528, [23, 32, 42, 64, 107, 115, 129, 148, 176, 177, 179, 203]),
  (56160, [4, 14, 15, 23, 31, 172, 176, 178, 180, 194, 204]),
  (43920, [4, 15, 31, 61, 76, 153, 172, 178, 180, 204]),
  (48720, [4, 15, 31, 61, 76, 153, 172, 178, 204, 205]),
  (47520, [4, 6, 31, 61, 76, 153, 172, 178, 189]),
  (48000, [4, 6, 31, 61, 120, 134, 153, 172, 187, 189]),
  (49200, [4, 6, 31, 61, 78, 122, 134, 151, 172, 187, 189]),
  (45120, [4, 6, 31, 61, 78, 134, 151, 169, 172, 187, 189]),
  (53760, [4, 45, 61, 78, 92, 134, 151, 161, 163, 169, 172]),
  (39360, [4, 45, 61, 78, 92, 134, 151, 161, 163, 169]),
  (49680, [42, 46, 48, 79, 95, 107, 133, 150, 162, 201, 202]),
  (48880, [24, 32, 42, 46, 48, 107, 133, 146, 150, 193, 202])
]

private def profileTable_chunk_22 : List (Nat × List Nat) := [
  (50304, [23, 32, 42, 48, 64, 107, 131, 148, 177, 179, 184, 203]),
  (52704, [7, 15, 23, 32, 42, 107, 115, 148, 176, 177, 179, 203]),
  (48240, [4, 13, 15, 22, 31, 153, 172, 178, 180, 204]),
  (47520, [4, 43, 61, 78, 90, 134, 151, 169, 172, 187, 189]),
  (39360, [42, 46, 48, 79, 95, 133, 150, 162, 168, 170]),
  (48960, [15, 23, 32, 42, 107, 176, 177, 180, 196, 203]),
  (48240, [4, 14, 15, 23, 31, 153, 172, 178, 180, 204]),
  (43200, [4, 15, 31, 61, 76, 153, 172, 178, 189]),
  (49200, [4, 6, 31, 61, 78, 120, 134, 153, 172, 187, 189]),
  (47520, [4, 45, 61, 78, 92, 134, 151, 169, 172, 187, 189]),
  (39360, [42, 46, 48, 79, 95, 133, 152, 162, 166, 170]),
  (38880, [42, 46, 48, 79, 95, 133, 138, 150, 162, 201, 202]),
  (49680, [42, 46, 48, 81, 97, 107, 133, 150, 162, 201, 202]),
  (39328, [33, 42, 46, 48, 81, 107, 133, 150, 202]),
  (48880, [25, 33, 42, 46, 48, 107, 133, 146, 150, 193, 202]),
  (47280, [24, 32, 42, 48, 64, 107, 131, 148, 193, 202]),
  (51888, [24, 32, 42, 48, 107, 131, 148, 179, 186, 193, 202]),
  (49632, [23, 32, 42, 48, 107, 131, 136, 148, 179, 186, 193, 202]),
  (50304, [23, 32, 42, 50, 66, 107, 131, 148, 177, 179, 184, 203]),
  (40992, [16, 23, 32, 42, 50, 107, 148, 177, 179, 203]),
  (52704, [8, 16, 23, 32, 42, 107, 115, 148, 176, 177, 179, 203]),
  (48960, [7, 15, 23, 32, 42, 107, 176, 177, 180, 204]),
  (48960, [4, 7, 15, 23, 32, 172, 176, 177, 180, 204]),
  (47520, [4, 14, 15, 23, 31, 172, 178, 180, 204]),
  (48480, [4, 14, 15, 31, 76, 153, 172, 178, 180, 204]),
  (42240, [4, 15, 31, 61, 78, 153, 172, 178, 189]),
  (42240, [4, 15, 31, 61, 78, 153, 172, 187, 189]),
  (46560, [4, 15, 31, 61, 78, 120, 134, 153, 172, 187, 189]),
  (48480, [4, 6, 61, 78, 92, 134, 151, 169, 172, 187, 189]),
  (32400, [4, 45, 61, 78, 92, 134, 151, 169, 187]),
  (39360, [4, 45, 47, 78, 94, 132, 151, 161, 165, 169]),
  (38880, [42, 46, 48, 81, 97, 133, 138, 150, 162, 201, 202])
]

private def profileTable_chunk_23 : List (Nat × List Nat) := [
  (47280, [24, 32, 42, 48, 107, 117, 131, 150, 193, 202]),
  (51888, [24, 32, 42, 48, 107, 131, 148, 179, 185, 193, 203]),
  (48960, [4, 7, 15, 23, 32, 172, 176, 178, 180, 204]),
  (39360, [4, 45, 47, 78, 94, 134, 151, 161, 163, 169]),
  (32128, [33, 42, 46, 48, 81, 133, 138, 150, 202]),
  (48192, [16, 23, 32, 42, 50, 107, 148, 177, 179, 197, 203]),
  (47760, [4, 14, 15, 31, 76, 172, 178, 180, 204]),
  (47760, [4, 14, 15, 31, 76, 153, 172, 178, 204]),
  (48000, [4, 6, 61, 78, 92, 134, 151, 172, 187, 189]),
  (33360, [4, 6, 61, 78, 92, 134, 151, 169, 187]),
  (39360, [42, 46, 48, 81, 97, 133, 150, 162, 168, 170]),
  (39744, [42, 46, 48, 81, 97, 133, 150, 162, 168, 170, 201, 202]),
  (47280, [25, 33, 42, 48, 107, 133, 146, 150, 193, 202]),
  (47280, [25, 33, 42, 48, 107, 117, 131, 150, 193, 202]),
  (51888, [24, 32, 42, 48, 107, 131, 150, 179, 186, 193, 202]),
  (51888, [24, 32, 42, 50, 66, 107, 131, 148, 179, 185, 193, 203]),
  (52224, [24, 32, 42, 50, 107, 131, 148, 177, 179, 184, 203]),
  (52704, [16, 23, 32, 42, 107, 115, 148, 176, 177, 180, 196, 203]),
  (48960, [16, 23, 32, 42, 107, 176, 177, 180, 196, 203]),
  (47520, [4, 7, 15, 23, 32, 172, 178, 180, 204]),
  (46560, [4, 15, 31, 61, 78, 153, 172, 178, 204, 205]),
  (46560, [4, 15, 31, 61, 78, 122, 134, 151, 172, 187, 189]),
  (32400, [4, 45, 47, 78, 94, 134, 151, 169, 187]),
  (31680, [4, 45, 47, 78, 94, 134, 151, 169]),
  (44768, [33, 42, 48, 64, 81, 107, 133, 150, 202]),
  (46352, [16, 24, 32, 42, 50, 107, 148, 177, 179, 203]),
  (47760, [4, 7, 15, 32, 76, 172, 178, 180, 204]),
  (45600, [4, 14, 15, 31, 78, 153, 172, 178, 204]),
  (45360, [4, 15, 61, 78, 92, 134, 151, 172, 187, 189]),
  (33360, [4, 6, 47, 78, 94, 134, 151, 169, 187]),
  (39360, [42, 46, 48, 81, 97, 133, 152, 162, 166, 170]),
  (51888, [25, 33, 42, 48, 107, 131, 150, 179, 186, 193, 202])
]

private def profileTable_chunk_24 : List (Nat × List Nat) := [
  (48960, [8, 16, 23, 32, 42, 107, 176, 177, 180, 204]),
  (32832, [33, 42, 46, 48, 81, 133, 150, 168, 170, 202]),
  (49952, [16, 24, 32, 42, 50, 107, 136, 148, 177, 179, 203]),
  (48192, [16, 23, 32, 42, 50, 107, 148, 177, 180, 196, 203]),
  (45600, [4, 14, 15, 31, 78, 153, 172, 178, 189]),
  (45360, [4, 15, 61, 78, 120, 134, 153, 172, 187, 189]),
  (32640, [4, 6, 47, 78, 94, 134, 151, 169]),
  (39360, [42, 46, 48, 81, 97, 135, 152, 162, 164, 170]),
  (39744, [42, 46, 48, 81, 97, 133, 152, 162, 166, 170, 201, 202]),
  (30368, [33, 42, 48, 81, 133, 138, 150, 202]),
  (51888, [25, 33, 42, 48, 107, 133, 150, 179, 186, 193, 202]),
  (51888, [25, 33, 42, 50, 66, 107, 131, 150, 179, 186, 193, 202]),
  (51888, [25, 33, 42, 50, 66, 107, 131, 150, 179, 185, 193, 203]),
  (51888, [25, 33, 42, 50, 66, 107, 131, 148, 179, 185, 193, 203]),
  (53552, [16, 24, 32, 42, 50, 107, 148, 177, 179, 197, 203]),
  (52704, [8, 16, 23, 32, 42, 107, 115, 148, 176, 177, 180, 204]),
  (48960, [8, 16, 23, 32, 42, 107, 176, 178, 180, 204]),
  (48960, [4, 8, 16, 23, 32, 172, 176, 178, 180, 204]),
  (46320, [4, 7, 15, 32, 78, 172, 178, 180, 204]),
  (50880, [4, 7, 15, 32, 172, 178, 204, 205]),
  (45360, [4, 15, 47, 78, 94, 134, 151, 172, 187, 189]),
  (30240, [4, 15, 47, 78, 94, 134, 151, 187]),
  (31200, [4, 15, 47, 78, 94, 134, 151, 169, 187]),
  (39360, [4, 45, 47, 80, 96, 134, 151, 161, 163, 169]),
  (32832, [33, 42, 46, 48, 81, 133, 152, 166, 170, 202]),
  (49136, [33, 42, 48, 64, 81, 107, 133, 150, 179, 186, 202]),
  (49952, [16, 24, 32, 42, 50, 107, 119, 148, 177, 179, 203]),
  (48192, [16, 23, 32, 42, 50, 107, 148, 177, 180, 195, 204]),
  (45600, [4, 14, 15, 31, 78, 153, 172, 187, 189]),
  (44400, [4, 15, 61, 78, 92, 153, 172, 187, 189]),
  (31072, [33, 42, 48, 81, 133, 150, 168, 170, 202]),
  (51888, [25, 33, 42, 50, 66, 107, 133, 150, 179, 186, 193, 202])
]

private def profileTable_chunk_25 : List (Nat × List Nat) := [
  (52224, [25, 33, 42, 50, 107, 131, 148, 177, 179, 184, 203]),
  (53552, [16, 24, 32, 42, 50, 107, 148, 177, 180, 196, 203]),
  (47520, [4, 8, 16, 23, 32, 172, 178, 180, 204]),
  (45600, [4, 7, 15, 32, 78, 153, 172, 178, 189]),
  (45360, [4, 15, 47, 78, 120, 134, 153, 172, 187, 189]),
  (30480, [4, 15, 47, 78, 94, 134, 151, 169]),
  (31680, [4, 45, 47, 80, 96, 134, 151, 169]),
  (49136, [33, 42, 50, 66, 81, 107, 133, 150, 179, 186, 202]),
  (49952, [16, 25, 33, 42, 50, 107, 119, 148, 177, 179, 203]),
  (47760, [4, 8, 16, 32, 76, 172, 178, 180, 204]),
  (32640, [4, 6, 47, 80, 96, 134, 151, 169]),
  (39744, [42, 46, 48, 81, 97, 135, 152, 162, 164, 170, 201, 202]),
  (31072, [33, 42, 48, 81, 133, 152, 166, 170, 202]),
  (31072, [33, 42, 48, 64, 81, 133, 150, 170, 202]),
  (44768, [33, 42, 50, 66, 81, 107, 133, 150, 202]),
  (51888, [25, 33, 42, 50, 66, 107, 133, 150, 179, 185, 193, 203]),
  (52224, [25, 33, 42, 50, 107, 131, 150, 177, 179, 184, 203]),
  (49952, [16, 25, 33, 42, 50, 107, 136, 148, 177, 179, 203]),
  (53552, [16, 24, 32, 42, 50, 107, 148, 177, 180, 195, 204]),
  (52704, [8, 16, 23, 32, 42, 107, 115, 148, 176, 178, 180, 204]),
  (46320, [4, 8, 16, 32, 78, 172, 178, 180, 204]),
  (44880, [4, 7, 15, 32, 78, 172, 178, 189]),
  (45600, [4, 7, 15, 32, 78, 153, 172, 187, 189]),
  (44400, [4, 15, 47, 78, 94, 153, 172, 187, 189]),
  (30240, [4, 15, 47, 78, 120, 134, 153, 187]),
  (29520, [4, 15, 47, 78, 94, 134, 151]),
  (30480, [4, 15, 47, 80, 96, 134, 151, 169]),
  (32832, [33, 42, 46, 48, 81, 135, 152, 164, 170, 202]),
  (49136, [33, 42, 50, 66, 81, 107, 133, 150, 179, 185, 203]),
  (49952, [16, 25, 33, 42, 50, 107, 117, 150, 177, 179, 203]),
  (48192, [16, 23, 32, 42, 50, 107, 148, 178, 180, 194, 204]),
  (31072, [33, 42, 48, 64, 81, 135, 152, 170, 202])
]

private def profileTable_chunk_26 : List (Nat × List Nat) := [
  (30368, [33, 42, 50, 66, 81, 133, 150, 202]),
  (53552, [16, 25, 33, 42, 50, 107, 136, 148, 177, 179, 197, 203]),
  (53552, [16, 24, 32, 42, 50, 107, 148, 178, 180, 194, 204]),
  (50880, [4, 8, 16, 32, 172, 178, 204, 205]),
  (29520, [4, 15, 47, 80, 96, 134, 151]),
  (31680, [42, 48, 64, 81, 99, 135, 152, 170]),
  (33552, [34, 42, 48, 64, 81, 135, 152, 170, 202]),
  (31072, [33, 42, 50, 66, 81, 133, 150, 170, 202]),
  (34736, [33, 42, 50, 66, 81, 133, 150, 179, 186, 202]),
  (49136, [33, 42, 50, 52, 68, 107, 133, 150, 179, 185, 203]),
  (39168, [17, 33, 42, 50, 52, 107, 150, 179, 203]),
  (49952, [9, 17, 33, 42, 50, 107, 117, 150, 177, 179, 203]),
  (53552, [16, 25, 33, 42, 50, 107, 148, 177, 179, 197, 203]),
  (53552, [16, 25, 33, 42, 50, 107, 148, 177, 180, 196, 203]),
  (52848, [16, 24, 32, 42, 107, 148, 178, 180, 194, 204]),
  (47520, [16, 24, 26, 32, 42, 107, 178, 180, 204]),
  (47520, [4, 16, 24, 26, 32, 172, 178, 180, 204]),
  (42720, [4, 16, 26, 32, 78, 172, 178, 180, 204]),
  (44880, [4, 8, 16, 32, 78, 172, 178, 189]),
  (44880, [4, 7, 15, 32, 78, 172, 187, 189]),
  (47760, [4, 7, 15, 78, 94, 153, 172, 187, 189]),
  (29280, [4, 15, 47, 78, 94, 153, 187]),
  (30240, [4, 15, 47, 80, 120, 134, 153, 187]),
  (29520, [4, 15, 47, 80, 120, 134, 153]),
  (26880, [4, 15, 47, 80, 98, 134, 151, 169]),
  (31680, [4, 47, 63, 80, 98, 134, 151, 169]),
  (31072, [33, 42, 50, 66, 81, 133, 152, 170, 202]),
  (53552, [16, 25, 33, 42, 50, 107, 148, 177, 180, 195, 204]),
  (44880, [4, 8, 16, 32, 78, 172, 187, 189]),
  (29280, [4, 15, 47, 80, 96, 153, 187]),
  (33552, [34, 42, 50, 66, 81, 135, 152, 170, 202]),
  (33552, [34, 42, 50, 66, 81, 133, 152, 170, 202])
]

private def profileTable_chunk_27 : List (Nat × List Nat) := [
  (35344, [33, 42, 50, 66, 81, 133, 150, 170, 179, 186, 202]),
  (34736, [33, 42, 50, 52, 68, 133, 150, 179, 186, 202]),
  (34736, [33, 42, 50, 52, 68, 133, 150, 179, 185, 203]),
  (49952, [9, 17, 33, 42, 50, 107, 119, 148, 177, 179, 203]),
  (52848, [16, 25, 33, 42, 107, 148, 177, 180, 195, 204]),
  (52848, [16, 25, 33, 42, 107, 148, 178, 180, 194, 204]),
  (47280, [4, 16, 26, 32, 78, 172, 178, 204, 205]),
  (45600, [4, 8, 16, 32, 78, 153, 172, 187, 189]),
  (44400, [4, 15, 47, 80, 96, 153, 172, 187, 189]),
  (28560, [4, 15, 47, 80, 96, 153]),
  (31920, [4, 15, 47, 80, 98, 122, 134, 151]),
  (31680, [42, 50, 66, 81, 99, 135, 152, 170]),
  (47520, [16, 25, 26, 33, 42, 107, 178, 180, 204]),
  (47760, [4, 8, 16, 78, 94, 153, 172, 187, 189]),
  (47760, [4, 7, 15, 80, 96, 153, 172, 187, 189]),
  (35344, [33, 42, 50, 52, 68, 133, 150, 170, 179, 186, 202]),
  (49952, [17, 33, 42, 50, 107, 119, 148, 177, 180, 196, 203]),
  (41280, [4, 16, 26, 32, 78, 172, 178, 189]),
  (31920, [4, 15, 47, 80, 98, 120, 134, 153]),
  (31968, [17, 33, 42, 50, 52, 138, 150, 179, 203]),
  (46368, [17, 33, 42, 50, 52, 107, 150, 179, 197, 203]),
  (46080, [4, 16, 24, 26, 32, 172, 178, 204]),
  (47040, [4, 8, 16, 78, 94, 172, 187, 189]),
  (32640, [4, 7, 15, 80, 96, 153, 187]),
  (37920, [4, 47, 63, 80, 98, 122, 134, 151]),
  (33552, [34, 42, 50, 52, 133, 152, 166, 170, 202]),
  (34224, [34, 42, 50, 52, 133, 152, 166, 170, 179, 202]),
  (34224, [34, 42, 50, 52, 68, 133, 150, 170, 179, 202]),
  (35344, [33, 42, 50, 52, 68, 133, 150, 170, 179, 185, 203]),
  (49952, [17, 33, 42, 50, 107, 117, 150, 177, 180, 196, 203]),
  (49248, [17, 33, 42, 83, 107, 148, 177, 180, 196, 203]),
  (49248, [9, 17, 33, 42, 83, 107, 148, 177, 180, 204])
]

private def profileTable_chunk_28 : List (Nat × List Nat) := [
  (52848, [16, 25, 33, 42, 107, 136, 148, 177, 180, 195, 204]),
  (47520, [4, 16, 25, 26, 33, 172, 178, 180, 204]),
  (41280, [4, 16, 26, 32, 78, 172, 187, 189]),
  (47760, [4, 8, 16, 80, 96, 153, 172, 187, 189]),
  (24960, [4, 15, 47, 80, 98, 153]),
  (31680, [4, 49, 65, 80, 98, 134, 151, 169]),
  (32416, [17, 33, 42, 50, 52, 150, 168, 170, 179, 203]),
  (46368, [17, 33, 42, 50, 52, 107, 150, 180, 196, 203]),
  (51120, [16, 25, 26, 33, 42, 107, 136, 178, 180, 204]),
  (46080, [4, 16, 24, 26, 32, 172, 178, 189]),
  (31920, [4, 7, 15, 80, 96, 153]),
  (37920, [4, 47, 63, 80, 98, 120, 134, 153]),
  (33552, [34, 42, 50, 52, 68, 135, 152, 170, 202]),
  (33552, [34, 42, 50, 52, 68, 133, 152, 170, 202]),
  (34224, [34, 42, 50, 52, 68, 133, 150, 170, 179, 203]),
  (49248, [17, 33, 42, 83, 107, 150, 177, 180, 196, 203]),
  (49248, [9, 17, 33, 42, 107, 136, 148, 178, 180, 204]),
  (52848, [16, 25, 33, 42, 107, 136, 148, 178, 180, 194, 204]),
  (46080, [4, 16, 25, 26, 33, 172, 178, 204]),
  (47040, [4, 8, 16, 80, 96, 172, 187, 189]),
  (32640, [4, 8, 16, 80, 96, 153, 187]),
  (37920, [4, 49, 65, 80, 98, 122, 134, 151]),
  (31680, [42, 50, 52, 68, 99, 135, 152, 170]),
  (34736, [17, 34, 42, 50, 52, 150, 168, 170, 179, 203]),
  (49072, [17, 33, 42, 52, 83, 107, 150, 180, 196, 203]),
  (49248, [9, 17, 33, 42, 83, 107, 148, 178, 180, 204]),
  (51120, [9, 17, 26, 33, 42, 107, 136, 178, 180, 204]),
  (42240, [4, 16, 26, 78, 94, 172, 187, 189]),
  (27120, [4, 7, 15, 80, 98, 153]),
  (34224, [34, 42, 50, 52, 68, 135, 152, 170, 179, 202]),
  (34224, [34, 42, 50, 52, 68, 133, 152, 170, 179, 202]),
  (34224, [34, 42, 50, 52, 68, 133, 152, 170, 179, 203])
]

private def profileTable_chunk_29 : List (Nat × List Nat) := [
  (34128, [17, 34, 42, 50, 52, 138, 150, 179, 203]),
  (49072, [17, 33, 42, 52, 83, 107, 150, 179, 197, 203]),
  (49248, [9, 17, 33, 42, 83, 107, 150, 177, 180, 204]),
  (47520, [9, 17, 26, 33, 42, 107, 178, 180, 204]),
  (46080, [4, 16, 25, 26, 33, 172, 178, 189]),
  (42240, [4, 16, 26, 80, 96, 172, 187, 189]),
  (28560, [4, 8, 16, 80, 98, 153, 187]),
  (27120, [4, 8, 16, 80, 98, 153]),
  (37920, [4, 49, 65, 80, 98, 120, 134, 153]),
  (35712, [42, 50, 52, 68, 99, 135, 152, 170, 179, 186]),
  (34736, [17, 34, 42, 50, 52, 152, 166, 170, 179, 203]),
  (49072, [17, 33, 42, 52, 83, 107, 150, 180, 195, 204]),
  (51120, [9, 17, 26, 33, 42, 107, 119, 178, 180, 204]),
  (46080, [4, 16, 24, 26, 32, 172, 187, 189]),
  (29760, [4, 47, 63, 80, 98, 153]),
  (46080, [4, 16, 25, 26, 33, 172, 187, 189]),
  (29760, [4, 49, 65, 80, 98, 153]),
  (37920, [42, 50, 52, 68, 99, 123, 135, 152]),
  (35712, [42, 50, 52, 70, 101, 135, 152, 170, 179, 186]),
  (24928, [18, 42, 50, 52, 101, 152, 170, 179]),
  (34736, [18, 35, 42, 50, 52, 152, 166, 170, 179, 203]),
  (32912, [17, 34, 42, 52, 83, 150, 179, 203]),
  (47312, [17, 34, 42, 52, 83, 107, 150, 179, 203]),
  (49072, [17, 33, 42, 54, 85, 107, 150, 180, 195, 204]),
  (39600, [17, 27, 33, 42, 54, 107, 180, 204]),
  (51120, [10, 17, 27, 33, 42, 107, 119, 178, 180, 204]),
  (53280, [9, 17, 26, 33, 42, 107, 178, 204, 205]),
  (53280, [4, 9, 17, 26, 33, 172, 178, 204, 205]),
  (47040, [4, 16, 25, 26, 96, 172, 187, 189]),
  (41280, [4, 16, 26, 80, 98, 172, 187, 189]),
  (25440, [4, 16, 26, 80, 98, 187]),
  (26880, [4, 16, 26, 80, 98, 153, 187])
]

private def profileTable_chunk_30 : List (Nat × List Nat) := [
  (31920, [4, 8, 65, 80, 98, 153]),
  (37920, [4, 49, 51, 67, 98, 122, 134, 151]),
  (33824, [17, 34, 42, 52, 150, 168, 170, 179, 203]),
  (47312, [17, 42, 52, 83, 107, 150, 180, 196, 203]),
  (46080, [4, 9, 17, 26, 33, 172, 178, 189]),
  (25440, [4, 16, 26, 80, 98, 153]),
  (37920, [4, 49, 51, 67, 98, 120, 134, 153]),
  (31680, [42, 50, 52, 70, 101, 135, 152, 170]),
  (33824, [18, 35, 42, 52, 83, 152, 170, 179, 203]),
  (33824, [18, 35, 42, 52, 150, 168, 170, 179, 203]),
  (32912, [17, 42, 52, 83, 150, 180, 196, 203]),
  (47312, [17, 42, 54, 85, 107, 150, 180, 196, 203]),
  (47312, [17, 34, 42, 54, 85, 107, 150, 180, 204]),
  (51120, [10, 17, 27, 33, 42, 107, 136, 178, 180, 204]),
  (46080, [4, 9, 17, 26, 33, 172, 187, 189]),
  (24000, [4, 16, 26, 80, 98]),
  (29760, [4, 49, 51, 67, 98, 153]),
  (31072, [18, 42, 52, 83, 101, 152, 170, 179]),
  (44800, [17, 27, 34, 42, 54, 107, 180, 204]),
  (47040, [4, 9, 17, 26, 96, 172, 187, 189]),
  (44880, [4, 16, 25, 26, 98, 172, 187, 189]),
  (29040, [4, 26, 65, 80, 98, 153]),
  (31920, [4, 8, 51, 67, 98, 153]),
  (37920, [42, 50, 52, 70, 101, 123, 135, 152]),
  (32912, [17, 42, 54, 138, 150, 180, 196, 203]),
  (53280, [10, 17, 27, 33, 42, 107, 136, 178, 204, 205]),
  (37920, [42, 50, 52, 70, 101, 121, 135, 154]),
  (38448, [42, 50, 52, 70, 101, 123, 135, 152, 179]),
  (33824, [18, 35, 42, 52, 83, 150, 170, 179, 203]),
  (33824, [18, 35, 42, 54, 85, 150, 170, 179, 203]),
  (33824, [18, 42, 54, 150, 168, 170, 180, 196, 203]),
  (32912, [18, 42, 54, 138, 150, 180, 196, 203])
]

private def profileTable_chunk_31 : List (Nat × List Nat) := [
  (32912, [17, 34, 42, 54, 138, 150, 180, 204]),
  (53280, [10, 17, 27, 33, 42, 107, 178, 204, 205]),
  (49680, [10, 17, 27, 33, 42, 107, 136, 178, 189]),
  (49680, [4, 10, 17, 27, 33, 136, 172, 178, 189]),
  (46080, [4, 10, 17, 27, 33, 172, 178, 189]),
  (44880, [4, 9, 17, 26, 98, 172, 187, 189]),
  (29040, [4, 26, 51, 67, 98, 153]),
  (37920, [4, 49, 51, 69, 100, 120, 134, 153]),
  (31424, [18, 42, 50, 52, 101, 123, 152, 179]),
  (34672, [18, 42, 52, 83, 101, 152, 170, 179, 197]),
  (34000, [17, 27, 34, 42, 54, 138, 180, 204]),
  (45600, [17, 27, 33, 42, 54, 107, 204, 205]),
  (29040, [4, 16, 25, 26, 98, 187]),
  (27600, [4, 26, 65, 80, 98]),
  (33824, [18, 35, 42, 54, 152, 166, 170, 179, 203]),
  (33824, [18, 35, 42, 54, 150, 168, 170, 179, 203]),
  (32912, [18, 35, 42, 54, 138, 150, 180, 204]),
  (46080, [4, 10, 17, 27, 33, 172, 187, 189]),
  (29760, [4, 49, 51, 69, 100, 153]),
  (34672, [18, 42, 54, 85, 101, 152, 170, 179, 197]),
  (34000, [18, 27, 35, 42, 54, 138, 180, 204]),
  (47040, [4, 10, 17, 27, 96, 172, 187, 189]),
  (31920, [4, 8, 51, 69, 100, 153]),
  (38448, [42, 50, 52, 70, 101, 121, 135, 154, 179]),
  (37216, [18, 42, 52, 83, 101, 123, 152, 179]),
  (31072, [18, 42, 54, 85, 101, 152, 170, 179]),
  (33824, [18, 42, 54, 152, 166, 170, 180, 196, 203]),
  (33824, [18, 35, 42, 54, 150, 168, 170, 180, 204]),
  (44800, [18, 27, 35, 42, 54, 107, 180, 204]),
  (50800, [17, 27, 34, 42, 54, 107, 204, 205]),
  (49680, [10, 17, 27, 33, 42, 107, 119, 178, 189]),
  (49680, [4, 10, 17, 27, 33, 136, 172, 187, 189])
]

private def profileTable_chunk_32 : List (Nat × List Nat) := [
  (44880, [4, 10, 17, 27, 98, 172, 187, 189]),
  (29040, [4, 9, 17, 26, 98, 187]),
  (27600, [4, 26, 51, 67, 98]),
  (29040, [4, 26, 51, 69, 100, 153]),
  (31424, [18, 42, 50, 52, 101, 121, 154, 179]),
  (34672, [18, 42, 54, 85, 101, 152, 170, 180, 196]),
  (34672, [18, 27, 35, 42, 54, 168, 170, 180, 204]),
  (38400, [17, 27, 33, 42, 54, 107, 189]),
  (50640, [4, 10, 17, 27, 96, 136, 172, 187, 189]),
  (27600, [4, 16, 25, 26, 98]),
  (37216, [18, 42, 52, 83, 101, 121, 154, 179]),
  (43600, [17, 27, 34, 42, 54, 107, 189]),
  (47280, [4, 10, 17, 27, 136, 172, 187, 189]),
  (27600, [4, 9, 17, 26, 98]),
  (29760, [42, 52, 56, 83, 101, 154]),
  (35856, [42, 52, 83, 101, 121, 154, 179]),
  (34672, [18, 42, 54, 87, 103, 152, 170, 180, 196]),
  (24176, [18, 28, 42, 54, 103, 170, 180]),
  (34672, [18, 28, 36, 42, 54, 168, 170, 180, 204]),
  (43600, [17, 27, 34, 42, 71, 107, 189]),
  (43600, [4, 17, 27, 34, 71, 172, 189]),
  (47280, [4, 17, 19, 27, 136, 172, 187, 189]),
  (31200, [4, 9, 26, 67, 98]),
  (24960, [4, 26, 51, 55, 100, 153]),
  (29760, [4, 51, 55, 82, 100, 153]),
  (37216, [18, 42, 54, 85, 101, 123, 152, 179]),
  (50800, [18, 27, 35, 42, 54, 107, 204, 205]),
  (29040, [4, 10, 17, 27, 98, 187]),
  (27600, [4, 26, 51, 69, 100]),
  (35856, [42, 54, 85, 101, 121, 154, 179]),
  (35856, [42, 54, 85, 101, 123, 152, 179]),
  (34672, [18, 42, 54, 87, 103, 152, 170, 179, 197])
]

private def profileTable_chunk_33 : List (Nat × List Nat) := [
  (34000, [18, 28, 36, 42, 54, 138, 180, 204]),
  (50800, [18, 27, 35, 42, 71, 107, 204, 205]),
  (43600, [18, 27, 35, 42, 71, 107, 189]),
  (44880, [4, 17, 19, 27, 98, 172, 187, 189]),
  (27600, [4, 10, 17, 27, 98]),
  (29760, [42, 54, 56, 85, 101, 154]),
  (31200, [4, 10, 27, 67, 98]),
  (31200, [4, 9, 26, 69, 100]),
  (35856, [42, 54, 87, 103, 123, 152, 179]),
  (33552, [11, 42, 54, 87, 103, 152, 170, 179]),
  (34000, [18, 28, 36, 42, 71, 138, 180, 204]),
  (36400, [18, 28, 36, 42, 71, 204, 205]),
  (50800, [18, 28, 36, 42, 71, 107, 204, 205]),
  (43600, [4, 18, 27, 35, 71, 172, 189]),
  (29040, [4, 17, 19, 27, 98, 187]),
  (31200, [4, 10, 27, 69, 100]),
  (24000, [4, 26, 51, 55, 100]),
  (29760, [4, 53, 55, 84, 100, 153]),
  (35856, [42, 54, 87, 103, 121, 154, 179]),
  (33552, [42, 54, 87, 103, 152, 170, 180, 196]),
  (34672, [18, 28, 36, 42, 71, 168, 170, 180, 204]),
  (43600, [18, 28, 36, 42, 71, 107, 189]),
  (27600, [4, 17, 19, 27, 98]),
  (29760, [42, 54, 56, 87, 103, 154]),
  (30016, [11, 28, 42, 54, 103, 170, 180]),
  (24176, [18, 28, 42, 71, 103, 170, 180]),
  (31200, [4, 19, 27, 67, 98]),
  (26400, [4, 9, 26, 55, 100]),
  (35856, [42, 54, 87, 103, 123, 152, 180]),
  (37216, [18, 28, 36, 42, 71, 170, 204, 205]),
  (32800, [18, 28, 36, 42, 71, 138, 189]),
  (31440, [4, 17, 19, 27, 136, 187])
]

private def profileTable_chunk_34 : List (Nat × List Nat) := [
  (31200, [4, 19, 27, 69, 100]),
  (26400, [4, 10, 27, 55, 100]),
  (33360, [42, 54, 56, 87, 103, 154, 197]),
  (32560, [11, 28, 42, 54, 103, 123, 180]),
  (30560, [18, 28, 42, 71, 103, 170, 205]),
  (28000, [4, 17, 27, 34, 71]),
  (28800, [4, 51, 55, 82, 100]),
  (28000, [4, 18, 27, 35, 71]),
  (28800, [4, 53, 55, 84, 100]),
  (33360, [42, 54, 58, 89, 103, 154, 197]),
  (22800, [29, 42, 54, 58, 103]),
  (32560, [12, 29, 42, 54, 103, 123, 180]),
  (30016, [11, 28, 42, 71, 103, 170, 180]),
  (34160, [18, 28, 42, 71, 73, 105, 170, 205]),
  (24000, [18, 28, 37, 42, 71, 73]),
  (34400, [18, 21, 28, 37, 42, 71, 138, 189]),
  (43600, [4, 18, 28, 36, 71, 172, 189]),
  (26400, [4, 18, 27, 35]),
  (30000, [4, 27, 35, 69]),
  (25200, [4, 27, 69, 100]),
  (26400, [4, 19, 27, 55, 100]),
  (31200, [4, 10, 55, 84, 100]),
  (29760, [4, 53, 55, 86, 102, 153]),
  (29760, [42, 54, 58, 89, 103, 154]),
  (32560, [12, 29, 42, 71, 103, 123, 180]),
  (30016, [12, 29, 42, 71, 103, 170, 180]),
  (33616, [11, 28, 42, 71, 73, 105, 170, 180]),
  (36400, [11, 28, 42, 71, 73, 105, 170, 205]),
  (45200, [18, 21, 28, 37, 42, 71, 107, 189]),
  (42240, [4, 18, 28, 36, 172, 189]),
  (26400, [4, 18, 28, 36]),
  (21600, [4, 27, 55, 100])
]

private def profileTable_chunk_35 : List (Nat × List Nat) := [
  (28800, [4, 53, 55, 86, 102]),
  (22800, [29, 42, 58, 71, 103]),
  (29600, [11, 28, 37, 42, 71, 73]),
  (30000, [4, 28, 36, 69]),
  (25200, [4, 27, 35, 55]),
  (31200, [4, 19, 55, 84, 100]),
  (31200, [4, 10, 55, 86, 102]),
  (33616, [12, 29, 42, 71, 73, 105, 170, 180]),
  (44160, [18, 21, 28, 37, 42, 107, 189]),
  (44160, [4, 18, 21, 28, 37, 172, 189]),
  (25200, [4, 28, 36, 55]),
  (31200, [4, 19, 55, 86, 102]),
  (29760, [4, 53, 57, 88, 102, 153]),
  (36160, [29, 42, 71, 73, 105, 123, 180]),
  (36400, [12, 29, 42, 71, 73, 170, 205]),
  (33360, [18, 21, 28, 37, 42, 138, 189]),
  (28800, [4, 18, 21, 28, 37]),
  (28800, [4, 53, 57, 88, 102]),
  (30000, [29, 42, 58, 71, 73, 105]),
  (29600, [12, 29, 37, 42, 71, 73]),
  (22800, [18, 28, 37, 42, 73]),
  (31200, [4, 21, 28, 37, 69]),
  (26400, [4, 55, 84, 100]),
  (31200, [4, 10, 57, 88, 102]),
  (28000, [11, 28, 37, 42, 73]),
  (27600, [4, 21, 28, 37, 55]),
  (26400, [4, 55, 86, 102]),
  (31200, [4, 19, 57, 88, 102]),
  (24000, [20, 42, 58, 103]),
  (21600, [42, 58, 71, 103]),
  (20800, [29, 42, 71, 73]),
  (28000, [12, 29, 37, 42, 73])
]

private def profileTable_chunk_36 : List (Nat × List Nat) := [
  (12000, [11, 28, 37]),
  (7200, [28, 37, 55]),
  (30000, [4, 36, 55, 86]),
  (26400, [4, 57, 88, 102]),
  (24000, [4, 19, 57, 102]),
  (28800, [42, 58, 71, 73, 105]),
  (18800, [29, 42, 73]),
  (12000, [12, 29, 37]),
  (19200, [4, 57, 102]),
  (31200, [20, 42, 58, 73, 105]),
  (31200, [4, 21, 37, 55, 86]),
  (30000, [4, 36, 57, 88]),
  (26400, [42, 58, 73, 105]),
  (19200, [42, 71, 73]),
  (2400, [29]),
  (31200, [4, 21, 37, 57, 88]),
  (26400, [4, 57, 72, 104]),
  (22800, [20, 42, 73]),
  (10800, [37, 55, 86]),
  (22800, [4, 36, 57]),
  (16800, [42, 73]),
  (10800, [37, 57, 88]),
  (25200, [4, 21, 37, 57]),
  (15600, [12, 37, 88]),
  (4800, [37, 57]),
  (30000, [4, 21, 57, 104]),
  (16800, [4, 72]),
  (7200, [88]),
  (9600, [12, 37]),
  (9600, [57, 104]),
  (21600, [4, 21])
]

private def profileTree : BTree (Nat × List Nat) := (.node 576 (.node 288 (.node 128 (.node 64 (.node 32 (.chunk profileTable_chunk_0) (.chunk profileTable_chunk_1)) (.node 32 (.chunk profileTable_chunk_2) (.chunk profileTable_chunk_3))) (.node 64 (.node 32 (.chunk profileTable_chunk_4) (.chunk profileTable_chunk_5)) (.node 32 (.chunk profileTable_chunk_6) (.node 32 (.chunk profileTable_chunk_7) (.chunk profileTable_chunk_8))))) (.node 128 (.node 64 (.node 32 (.chunk profileTable_chunk_9) (.chunk profileTable_chunk_10)) (.node 32 (.chunk profileTable_chunk_11) (.chunk profileTable_chunk_12))) (.node 64 (.node 32 (.chunk profileTable_chunk_13) (.chunk profileTable_chunk_14)) (.node 32 (.chunk profileTable_chunk_15) (.node 32 (.chunk profileTable_chunk_16) (.chunk profileTable_chunk_17)))))) (.node 288 (.node 128 (.node 64 (.node 32 (.chunk profileTable_chunk_18) (.chunk profileTable_chunk_19)) (.node 32 (.chunk profileTable_chunk_20) (.chunk profileTable_chunk_21))) (.node 64 (.node 32 (.chunk profileTable_chunk_22) (.chunk profileTable_chunk_23)) (.node 32 (.chunk profileTable_chunk_24) (.node 32 (.chunk profileTable_chunk_25) (.chunk profileTable_chunk_26))))) (.node 160 (.node 64 (.node 32 (.chunk profileTable_chunk_27) (.chunk profileTable_chunk_28)) (.node 32 (.chunk profileTable_chunk_29) (.node 32 (.chunk profileTable_chunk_30) (.chunk profileTable_chunk_31)))) (.node 64 (.node 32 (.chunk profileTable_chunk_32) (.chunk profileTable_chunk_33)) (.node 32 (.chunk profileTable_chunk_34) (.node 32 (.chunk profileTable_chunk_35) (.chunk profileTable_chunk_36)))))))

def profileTable : List (Nat × List Nat) := profileTree.toList

private def trapTable_chunk_0 : List TrapSpec := [
  ⟨0, 432, 0, 0, 0, 288, 0⟩,
  ⟨0, 360, 0, 240, 0, 360, 1⟩,
  ⟨0, 180, 0, 180, 0, 360, 2⟩,
  ⟨0, 180, 0, 360, 360, 360, 3⟩,
  ⟨0, 180, 360, 360, 720, 540, 4⟩,
  ⟨0, 240, 720, 480, 720, 720, 5⟩,
  ⟨0, 360, 720, 720, 720, 1080, 6⟩,
  ⟨0, 360, 720, 1080, 1080, 1080, 7⟩,
  ⟨0, 360, 1080, 1080, 1440, 1080, 8⟩,
  ⟨0, 360, 1440, 1080, 1440, 1440, 9⟩,
  ⟨0, 432, 1440, 1440, 1440, 1728, 10⟩,
  ⟨0, 360, 1440, 1680, 1440, 1800, 11⟩,
  ⟨0, 360, 1440, 1800, 1800, 1800, 12⟩,
  ⟨0, 360, 1800, 1800, 2160, 1800, 13⟩,
  ⟨0, 360, 2160, 1800, 2160, 1920, 14⟩,
  ⟨0, 360, 2160, 1920, 2160, 2160, 15⟩,
  ⟨0, 270, 2160, 2160, 2160, 2340, 16⟩,
  ⟨0, 240, 2160, 2320, 2160, 2400, 17⟩,
  ⟨0, 180, 2160, 2340, 2520, 2520, 18⟩,
  ⟨0, 180, 2520, 2520, 2880, 2520, 19⟩,
  ⟨0, 180, 2880, 2520, 2880, 2700, 20⟩,
  ⟨0, 360, 2880, 2520, 2880, 2640, 21⟩,
  ⟨0, 432, 2880, 2592, 2880, 2880, 22⟩,
  ⟨180, 360, 180, 360, 360, 360, 2⟩,
  ⟨180, 240, 360, 360, 360, 480, 23⟩,
  ⟨180, 240, 360, 480, 540, 480, 4⟩,
  ⟨180, 240, 2340, 2400, 2520, 2400, 18⟩,
  ⟨180, 240, 2520, 2400, 2520, 2520, 24⟩,
  ⟨180, 360, 2520, 2520, 2700, 2520, 20⟩,
  ⟨240, 360, 360, 360, 480, 360, 23⟩,
  ⟨240, 360, 480, 360, 480, 720, 25⟩,
  ⟨240, 360, 480, 720, 720, 720, 5⟩,
  ⟨240, 270, 2320, 2340, 2400, 2340, 17⟩,
  ⟨240, 270, 2400, 2340, 2400, 2430, 26⟩,
  ⟨240, 360, 2400, 2520, 2520, 2520, 24⟩,
  ⟨270, 360, 2160, 2160, 2340, 2160, 16⟩,
  ⟨270, 360, 2340, 2160, 2340, 2400, 27⟩,
  ⟨270, 360, 2340, 2400, 2430, 2520, 26⟩,
  ⟨360, 432, 240, 288, 360, 288, 1⟩,
  ⟨360, 432, 360, 288, 360, 360, 28⟩,
  ⟨360, 540, 360, 360, 360, 540, 29⟩,
  ⟨360, 720, 360, 720, 720, 720, 30⟩,
  ⟨360, 480, 720, 720, 720, 960, 31⟩,
  ⟨360, 480, 720, 960, 1080, 960, 6⟩,
  ⟨360, 480, 1080, 960, 1080, 1080, 32⟩,
  ⟨360, 432, 1080, 1080, 1080, 1152, 33⟩,
  ⟨360, 720, 1080, 1440, 1440, 1440, 9⟩,
  ⟨360, 432, 1680, 1728, 1800, 1728, 11⟩,
  ⟨360, 432, 1800, 1728, 1800, 1752, 34⟩,
  ⟨360, 450, 1800, 1740, 1800, 1800, 35⟩,
  ⟨360, 450, 1800, 1800, 1800, 1860, 36⟩,
  ⟨360, 432, 1800, 1848, 1800, 1872, 37⟩,
  ⟨360, 432, 1800, 1872, 1920, 1872, 14⟩,
  ⟨360, 432, 1920, 1872, 2160, 2016, 15⟩,
  ⟨360, 480, 2160, 1920, 2160, 2160, 38⟩,
  ⟨360, 432, 2160, 2160, 2400, 2448, 27⟩,
  ⟨360, 432, 2400, 2448, 2520, 2448, 26⟩,
  ⟨360, 432, 2520, 2448, 2520, 2472, 39⟩,
  ⟨360, 450, 2520, 2460, 2520, 2520, 40⟩,
  ⟨360, 450, 2520, 2520, 2520, 2580, 41⟩,
  ⟨360, 432, 2520, 2568, 2520, 2592, 42⟩,
  ⟨360, 432, 2520, 2592, 2640, 2592, 21⟩,
  ⟨432, 720, 0, 0, 288, 0, 0⟩,
  ⟨432, 540, 288, 180, 288, 360, 43⟩,
  ⟨432, 540, 288, 360, 360, 360, 28⟩,
  ⟨432, 540, 1080, 1080, 1152, 1080, 33⟩,
  ⟨432, 540, 1152, 1080, 1152, 1260, 44⟩,
  ⟨432, 720, 1440, 1440, 1728, 1440, 10⟩,
  ⟨432, 450, 1728, 1710, 1728, 1740, 45⟩,
  ⟨432, 450, 1728, 1740, 1752, 1740, 34⟩,
  ⟨432, 450, 1848, 1860, 1872, 1860, 37⟩,
  ⟨432, 450, 1872, 1860, 1872, 1890, 46⟩,
  ⟨432, 480, 1872, 1920, 2016, 1920, 15⟩,
  ⟨432, 720, 2160, 2160, 2448, 2160, 27⟩,
  ⟨432, 450, 2448, 2430, 2448, 2460, 47⟩,
  ⟨432, 450, 2448, 2460, 2472, 2460, 48⟩,
  ⟨432, 450, 2568, 2580, 2592, 2580, 49⟩,
  ⟨432, 450, 2592, 2580, 2592, 2610, 50⟩,
  ⟨432, 720, 2592, 2880, 2880, 2880, 22⟩,
  ⟨450, 630, 1710, 1530, 1740, 1620, 45⟩,
  ⟨450, 540, 1740, 1680, 1740, 1800, 51⟩,
  ⟨450, 540, 1740, 1800, 1800, 1800, 35⟩,
  ⟨450, 540, 1800, 1800, 1860, 1800, 36⟩,
  ⟨450, 495, 1860, 1830, 1860, 1890, 52⟩,
  ⟨450, 480, 1860, 1880, 1890, 1920, 46⟩,
  ⟨450, 720, 2430, 2160, 2460, 2280, 53⟩,
  ⟨450, 540, 2460, 2400, 2460, 2520, 54⟩,
  ⟨450, 540, 2460, 2520, 2520, 2520, 40⟩,
  ⟨450, 540, 2520, 2520, 2580, 2520, 41⟩,
  ⟨450, 540, 2580, 2520, 2580, 2640, 55⟩,
  ⟨450, 720, 2580, 2760, 2610, 2880, 56⟩,
  ⟨480, 720, 720, 720, 960, 720, 57⟩,
  ⟨480, 540, 960, 900, 960, 1080, 58⟩,
  ⟨480, 540, 960, 1080, 1080, 1080, 32⟩,
  ⟨480, 495, 1880, 1890, 1920, 1890, 46⟩,
  ⟨480, 495, 1920, 1890, 1920, 1935, 59⟩,
  ⟨480, 720, 1920, 2160, 2160, 2160, 38⟩,
  ⟨495, 540, 1830, 1800, 1890, 1800, 52⟩,
  ⟨495, 540, 1890, 1800, 1890, 1920, 60⟩,
  ⟨495, 720, 1890, 2040, 1935, 2160, 59⟩,
  ⟨540, 720, 180, 0, 360, 360, 43⟩,
  ⟨540, 864, 360, 360, 360, 576, 61⟩,
  ⟨540, 720, 360, 480, 540, 720, 29⟩,
  ⟨540, 720, 900, 720, 1080, 960, 58⟩,
  ⟨540, 864, 1080, 864, 1080, 1080, 62⟩,
  ⟨540, 720, 1080, 1080, 1080, 1440, 63⟩,
  ⟨540, 720, 1080, 1440, 1260, 1440, 44⟩,
  ⟨540, 630, 1680, 1620, 1800, 1620, 51⟩,
  ⟨540, 630, 1800, 1620, 1800, 1740, 64⟩,
  ⟨540, 864, 1800, 1584, 1800, 1800, 65⟩,
  ⟨540, 864, 1800, 1800, 1800, 2016, 66⟩,
  ⟨540, 792, 1800, 1968, 1920, 2088, 60⟩,
  ⟨540, 792, 2400, 2232, 2520, 2352, 54⟩,
  ⟨540, 864, 2520, 2304, 2520, 2520, 67⟩,
  ⟨540, 864, 2520, 2520, 2520, 2736, 68⟩,
  ⟨540, 792, 2520, 2688, 2640, 2808, 55⟩,
  ⟨630, 720, 1530, 1440, 1620, 1440, 45⟩,
  ⟨630, 720, 1620, 1440, 1620, 1560, 69⟩,
  ⟨630, 792, 1620, 1512, 1740, 1632, 64⟩,
  ⟨720, 900, 0, 0, 0, 120, 70⟩
]

private def trapTable_chunk_1 : List TrapSpec := [
  ⟨720, 1080, 0, 240, 0, 360, 71⟩,
  ⟨720, 1080, 0, 360, 360, 360, 43⟩,
  ⟨720, 864, 480, 576, 720, 576, 29⟩,
  ⟨720, 864, 720, 576, 720, 720, 72⟩,
  ⟨720, 864, 720, 720, 720, 864, 73⟩,
  ⟨720, 864, 720, 864, 960, 864, 58⟩,
  ⟨720, 1080, 1080, 1080, 1440, 1080, 63⟩,
  ⟨720, 1080, 1440, 1080, 1440, 1200, 74⟩,
  ⟨720, 900, 1440, 1320, 1440, 1440, 75⟩,
  ⟨720, 810, 1440, 1440, 1440, 1500, 76⟩,
  ⟨720, 792, 1440, 1488, 1440, 1512, 77⟩,
  ⟨720, 792, 1440, 1512, 1560, 1512, 69⟩,
  ⟨720, 792, 2040, 2088, 2160, 2088, 59⟩,
  ⟨720, 792, 2160, 2088, 2160, 2112, 78⟩,
  ⟨720, 810, 2160, 2100, 2160, 2160, 79⟩,
  ⟨720, 810, 2160, 2160, 2160, 2220, 80⟩,
  ⟨720, 792, 2160, 2208, 2160, 2232, 81⟩,
  ⟨720, 792, 2160, 2232, 2280, 2232, 47⟩,
  ⟨720, 792, 2760, 2808, 2880, 2808, 50⟩,
  ⟨720, 792, 2880, 2808, 2880, 2832, 82⟩,
  ⟨720, 810, 2880, 2820, 2880, 2880, 83⟩,
  ⟨792, 810, 1488, 1500, 1512, 1500, 77⟩,
  ⟨792, 810, 1512, 1500, 1512, 1530, 84⟩,
  ⟨792, 864, 1512, 1584, 1632, 1584, 64⟩,
  ⟨792, 864, 1968, 2016, 2088, 2016, 60⟩,
  ⟨792, 810, 2088, 2070, 2088, 2100, 85⟩,
  ⟨792, 810, 2088, 2100, 2112, 2100, 78⟩,
  ⟨792, 810, 2208, 2220, 2232, 2220, 81⟩,
  ⟨792, 810, 2232, 2220, 2232, 2250, 86⟩,
  ⟨792, 864, 2232, 2304, 2352, 2304, 87⟩,
  ⟨792, 864, 2688, 2736, 2808, 2736, 88⟩,
  ⟨792, 810, 2808, 2790, 2808, 2820, 89⟩,
  ⟨792, 810, 2808, 2820, 2832, 2820, 82⟩,
  ⟨810, 900, 1440, 1440, 1500, 1440, 76⟩,
  ⟨810, 900, 1500, 1440, 1500, 1560, 90⟩,
  ⟨810, 864, 1500, 1536, 1530, 1584, 84⟩,
  ⟨810, 864, 2070, 2016, 2100, 2064, 85⟩,
  ⟨810, 900, 2100, 2040, 2100, 2160, 91⟩,
  ⟨810, 900, 2100, 2160, 2160, 2160, 79⟩,
  ⟨810, 900, 2160, 2160, 2220, 2160, 80⟩,
  ⟨810, 900, 2220, 2160, 2220, 2280, 92⟩,
  ⟨810, 864, 2220, 2256, 2250, 2304, 86⟩,
  ⟨810, 864, 2790, 2736, 2820, 2784, 89⟩,
  ⟨810, 900, 2820, 2760, 2820, 2880, 93⟩,
  ⟨810, 900, 2820, 2880, 2880, 2880, 83⟩,
  ⟨864, 1080, 360, 360, 576, 360, 61⟩,
  ⟨864, 1080, 576, 360, 576, 720, 94⟩,
  ⟨864, 1080, 576, 720, 720, 720, 72⟩,
  ⟨864, 1080, 720, 720, 864, 720, 73⟩,
  ⟨864, 1080, 864, 720, 864, 1080, 95⟩,
  ⟨864, 1080, 864, 1080, 1080, 1080, 62⟩,
  ⟨864, 900, 1536, 1560, 1584, 1560, 84⟩,
  ⟨864, 900, 1584, 1560, 1584, 1620, 96⟩,
  ⟨864, 1080, 1584, 1800, 1800, 1800, 65⟩,
  ⟨864, 1080, 1800, 1800, 2016, 1800, 66⟩,
  ⟨864, 900, 2016, 1980, 2016, 2040, 97⟩,
  ⟨864, 900, 2016, 2040, 2064, 2040, 85⟩,
  ⟨864, 900, 2256, 2280, 2304, 2280, 86⟩,
  ⟨864, 900, 2304, 2280, 2304, 2340, 98⟩,
  ⟨864, 1080, 2304, 2520, 2520, 2520, 99⟩,
  ⟨864, 1080, 2520, 2520, 2736, 2520, 100⟩,
  ⟨864, 900, 2736, 2700, 2736, 2760, 101⟩,
  ⟨864, 900, 2736, 2760, 2784, 2760, 89⟩,
  ⟨900, 1080, 0, 0, 0, 120, 102⟩,
  ⟨900, 1152, 0, 168, 120, 288, 70⟩,
  ⟨900, 1152, 1320, 1152, 1440, 1272, 75⟩,
  ⟨900, 1080, 1440, 1320, 1440, 1440, 103⟩,
  ⟨900, 1080, 1440, 1440, 1560, 1440, 90⟩,
  ⟨900, 1080, 1560, 1440, 1560, 1680, 104⟩,
  ⟨900, 1080, 1560, 1680, 1620, 1800, 96⟩,
  ⟨900, 1080, 1980, 1800, 2040, 1920, 97⟩,
  ⟨900, 990, 2040, 1980, 2040, 2100, 105⟩,
  ⟨900, 990, 2040, 2100, 2160, 2100, 91⟩,
  ⟨900, 990, 2160, 2100, 2160, 2160, 106⟩,
  ⟨900, 990, 2160, 2160, 2160, 2220, 107⟩,
  ⟨900, 990, 2160, 2220, 2280, 2220, 92⟩,
  ⟨900, 990, 2280, 2220, 2280, 2340, 108⟩,
  ⟨900, 1080, 2280, 2400, 2340, 2520, 98⟩,
  ⟨900, 1080, 2700, 2520, 2760, 2640, 101⟩,
  ⟨900, 1080, 2760, 2640, 2760, 2880, 109⟩,
  ⟨900, 1080, 2760, 2880, 2880, 2880, 93⟩,
  ⟨990, 1152, 1980, 1872, 2100, 1992, 105⟩,
  ⟨990, 1080, 2100, 2040, 2100, 2160, 110⟩,
  ⟨990, 1080, 2100, 2160, 2160, 2160, 106⟩,
  ⟨990, 1080, 2160, 2160, 2220, 2160, 107⟩,
  ⟨990, 1080, 2220, 2160, 2220, 2280, 111⟩,
  ⟨990, 1152, 2220, 2328, 2340, 2448, 108⟩,
  ⟨1080, 1296, 0, 0, 0, 144, 112⟩,
  ⟨1080, 1224, 0, 96, 120, 216, 102⟩,
  ⟨1080, 1152, 240, 288, 360, 288, 71⟩,
  ⟨1080, 1152, 360, 288, 360, 360, 113⟩,
  ⟨1080, 1260, 360, 360, 360, 540, 114⟩,
  ⟨1080, 1296, 360, 576, 720, 576, 94⟩,
  ⟨1080, 1296, 720, 576, 720, 720, 115⟩,
  ⟨1080, 1296, 720, 720, 720, 864, 116⟩,
  ⟨1080, 1296, 720, 864, 1080, 864, 95⟩,
  ⟨1080, 1260, 1080, 900, 1080, 1080, 117⟩,
  ⟨1080, 1152, 1080, 1080, 1080, 1152, 118⟩,
  ⟨1080, 1152, 1080, 1152, 1200, 1152, 74⟩,
  ⟨1080, 1224, 1320, 1224, 1440, 1344, 103⟩,
  ⟨1080, 1296, 1440, 1296, 1440, 1440, 119⟩,
  ⟨1080, 1152, 1440, 1440, 1680, 1728, 104⟩,
  ⟨1080, 1152, 1680, 1728, 1800, 1728, 96⟩,
  ⟨1080, 1152, 1800, 1728, 1800, 1752, 120⟩,
  ⟨1080, 1170, 1800, 1740, 1800, 1800, 121⟩,
  ⟨1080, 1170, 1800, 1800, 1800, 1860, 122⟩,
  ⟨1080, 1152, 1800, 1848, 1800, 1872, 123⟩,
  ⟨1080, 1152, 1800, 1872, 1920, 1872, 97⟩,
  ⟨1080, 1224, 2040, 1944, 2160, 2064, 110⟩,
  ⟨1080, 1296, 2160, 2016, 2160, 2160, 124⟩,
  ⟨1080, 1296, 2160, 2160, 2160, 2304, 125⟩,
  ⟨1080, 1224, 2160, 2256, 2280, 2376, 111⟩,
  ⟨1080, 1152, 2400, 2448, 2520, 2448, 98⟩,
  ⟨1080, 1152, 2520, 2448, 2520, 2472, 126⟩,
  ⟨1080, 1170, 2520, 2460, 2520, 2520, 127⟩,
  ⟨1080, 1170, 2520, 2520, 2520, 2580, 128⟩,
  ⟨1080, 1152, 2520, 2568, 2520, 2592, 129⟩,
  ⟨1080, 1152, 2520, 2592, 2640, 2592, 130⟩,
  ⟨1080, 1152, 2640, 2592, 2880, 2880, 131⟩,
  ⟨1152, 1224, 168, 216, 288, 216, 70⟩
]

private def trapTable_chunk_2 : List TrapSpec := [
  ⟨1152, 1224, 288, 216, 288, 336, 132⟩,
  ⟨1152, 1260, 288, 360, 360, 360, 113⟩,
  ⟨1152, 1260, 1080, 1080, 1152, 1080, 118⟩,
  ⟨1152, 1224, 1152, 1104, 1152, 1224, 133⟩,
  ⟨1152, 1224, 1152, 1224, 1272, 1224, 75⟩,
  ⟨1152, 1440, 1440, 1440, 1728, 1440, 104⟩,
  ⟨1152, 1170, 1728, 1710, 1728, 1740, 134⟩,
  ⟨1152, 1170, 1728, 1740, 1752, 1740, 120⟩,
  ⟨1152, 1170, 1848, 1860, 1872, 1860, 123⟩,
  ⟨1152, 1170, 1872, 1860, 1872, 1890, 135⟩,
  ⟨1152, 1224, 1872, 1944, 1992, 1944, 105⟩,
  ⟨1152, 1224, 2328, 2376, 2448, 2376, 108⟩,
  ⟨1152, 1170, 2448, 2430, 2448, 2460, 136⟩,
  ⟨1152, 1170, 2448, 2460, 2472, 2460, 126⟩,
  ⟨1152, 1170, 2568, 2580, 2592, 2580, 129⟩,
  ⟨1152, 1170, 2592, 2580, 2592, 2610, 137⟩,
  ⟨1152, 1440, 2592, 2880, 2880, 2880, 131⟩,
  ⟨1170, 1440, 1710, 1440, 1740, 1560, 134⟩,
  ⟨1170, 1260, 1740, 1680, 1740, 1800, 138⟩,
  ⟨1170, 1260, 1740, 1800, 1800, 1800, 121⟩,
  ⟨1170, 1260, 1800, 1800, 1860, 1800, 122⟩,
  ⟨1170, 1260, 1860, 1800, 1860, 1920, 139⟩,
  ⟨1170, 1224, 1860, 1896, 1890, 1944, 135⟩,
  ⟨1170, 1224, 2430, 2376, 2460, 2424, 136⟩,
  ⟨1170, 1260, 2460, 2400, 2460, 2520, 140⟩,
  ⟨1170, 1260, 2460, 2520, 2520, 2520, 127⟩,
  ⟨1170, 1260, 2520, 2520, 2580, 2520, 128⟩,
  ⟨1170, 1260, 2580, 2520, 2580, 2640, 141⟩,
  ⟨1170, 1440, 2580, 2760, 2610, 2880, 137⟩,
  ⟨1224, 1296, 96, 144, 216, 144, 102⟩,
  ⟨1224, 1296, 216, 144, 216, 264, 142⟩,
  ⟨1224, 1260, 216, 240, 336, 360, 132⟩,
  ⟨1224, 1260, 1104, 1080, 1224, 1200, 133⟩,
  ⟨1224, 1296, 1224, 1176, 1224, 1296, 143⟩,
  ⟨1224, 1296, 1224, 1296, 1344, 1296, 103⟩,
  ⟨1224, 1260, 1896, 1920, 1944, 1920, 135⟩,
  ⟨1224, 1260, 1944, 1920, 1944, 1980, 144⟩,
  ⟨1224, 1296, 1944, 2016, 2064, 2016, 110⟩,
  ⟨1224, 1296, 2256, 2304, 2376, 2304, 111⟩,
  ⟨1224, 1260, 2376, 2340, 2376, 2400, 145⟩,
  ⟨1224, 1260, 2376, 2400, 2424, 2400, 136⟩,
  ⟨1260, 1440, 240, 360, 360, 360, 132⟩,
  ⟨1260, 1440, 360, 360, 360, 480, 146⟩,
  ⟨1260, 1296, 360, 384, 540, 576, 114⟩,
  ⟨1260, 1296, 900, 864, 1080, 1056, 117⟩,
  ⟨1260, 1440, 1080, 960, 1080, 1080, 147⟩,
  ⟨1260, 1440, 1080, 1080, 1200, 1080, 133⟩,
  ⟨1260, 1512, 1680, 1512, 1800, 1632, 138⟩,
  ⟨1260, 1440, 1800, 1680, 1800, 1800, 148⟩,
  ⟨1260, 1350, 1800, 1800, 1800, 1860, 149⟩,
  ⟨1260, 1350, 1800, 1860, 1920, 1860, 139⟩,
  ⟨1260, 1350, 1920, 1860, 1920, 1980, 150⟩,
  ⟨1260, 1296, 1920, 1944, 1980, 2016, 144⟩,
  ⟨1260, 1296, 2340, 2304, 2400, 2376, 145⟩,
  ⟨1260, 1350, 2400, 2340, 2400, 2460, 151⟩,
  ⟨1260, 1350, 2400, 2460, 2520, 2460, 140⟩,
  ⟨1260, 1350, 2520, 2460, 2520, 2520, 152⟩,
  ⟨1260, 1440, 2520, 2520, 2520, 2640, 153⟩,
  ⟨1260, 1512, 2520, 2688, 2640, 2808, 141⟩,
  ⟨1296, 1440, 0, 0, 144, 0, 112⟩,
  ⟨1296, 1440, 144, 0, 144, 240, 154⟩,
  ⟨1296, 1440, 144, 240, 264, 360, 142⟩,
  ⟨1296, 1440, 384, 480, 576, 480, 114⟩,
  ⟨1296, 1440, 576, 480, 576, 720, 155⟩,
  ⟨1296, 1440, 576, 720, 720, 720, 115⟩,
  ⟨1296, 1440, 720, 720, 864, 720, 116⟩,
  ⟨1296, 1440, 864, 720, 864, 960, 156⟩,
  ⟨1296, 1440, 864, 960, 1056, 960, 117⟩,
  ⟨1296, 1440, 1176, 1080, 1296, 1200, 143⟩,
  ⟨1296, 1440, 1296, 1200, 1296, 1440, 157⟩,
  ⟨1296, 1440, 1296, 1440, 1440, 1440, 119⟩,
  ⟨1296, 1350, 1944, 1980, 2016, 1980, 144⟩,
  ⟨1296, 1350, 2016, 1980, 2016, 2070, 158⟩,
  ⟨1296, 1440, 2016, 2160, 2160, 2160, 124⟩,
  ⟨1296, 1440, 2160, 2160, 2304, 2160, 125⟩,
  ⟨1296, 1350, 2304, 2250, 2304, 2340, 159⟩,
  ⟨1296, 1350, 2304, 2340, 2376, 2340, 145⟩,
  ⟨1350, 1440, 1800, 1800, 1860, 1800, 149⟩,
  ⟨1350, 1440, 1860, 1800, 1860, 1920, 160⟩,
  ⟨1350, 1440, 1860, 1920, 1980, 1920, 150⟩,
  ⟨1350, 1440, 1980, 1920, 1980, 2040, 161⟩,
  ⟨1350, 1440, 1980, 2040, 2070, 2160, 158⟩,
  ⟨1350, 1440, 2250, 2160, 2340, 2280, 159⟩,
  ⟨1350, 1440, 2340, 2280, 2340, 2400, 162⟩,
  ⟨1350, 1440, 2340, 2400, 2460, 2400, 151⟩,
  ⟨1350, 1440, 2460, 2400, 2460, 2520, 163⟩,
  ⟨1350, 1440, 2460, 2520, 2520, 2520, 152⟩,
  ⟨1440, 1620, 0, 0, 0, 120, 164⟩,
  ⟨1440, 1728, 0, 192, 0, 288, 165⟩,
  ⟨1440, 1620, 0, 180, 240, 360, 154⟩,
  ⟨1440, 1620, 240, 360, 360, 360, 142⟩,
  ⟨1440, 1530, 360, 360, 360, 420, 166⟩,
  ⟨1440, 1530, 360, 420, 480, 420, 146⟩,
  ⟨1440, 1530, 480, 420, 480, 540, 167⟩,
  ⟨1440, 1584, 480, 576, 720, 576, 155⟩,
  ⟨1440, 1584, 720, 576, 720, 720, 168⟩,
  ⟨1440, 1584, 720, 720, 720, 864, 169⟩,
  ⟨1440, 1584, 720, 864, 960, 864, 156⟩,
  ⟨1440, 1530, 960, 900, 960, 1020, 170⟩,
  ⟨1440, 1530, 960, 1020, 1080, 1020, 147⟩,
  ⟨1440, 1530, 1080, 1020, 1080, 1080, 171⟩,
  ⟨1440, 1620, 1080, 1080, 1200, 1080, 143⟩,
  ⟨1440, 1620, 1200, 1080, 1440, 1260, 157⟩,
  ⟨1440, 1728, 1440, 1152, 1440, 1248, 172⟩,
  ⟨1440, 1620, 1440, 1320, 1440, 1440, 173⟩,
  ⟨1440, 1530, 1440, 1440, 1440, 1500, 174⟩,
  ⟨1440, 1512, 1440, 1488, 1440, 1512, 175⟩,
  ⟨1440, 1512, 1440, 1512, 1560, 1512, 134⟩,
  ⟨1440, 1584, 1680, 1584, 1800, 1704, 148⟩,
  ⟨1440, 1620, 1800, 1680, 1800, 1800, 176⟩,
  ⟨1440, 1620, 1800, 1800, 1920, 1800, 160⟩,
  ⟨1440, 1584, 1920, 1824, 1920, 2016, 177⟩,
  ⟨1440, 1512, 1920, 1968, 2040, 2088, 161⟩,
  ⟨1440, 1512, 2040, 2088, 2160, 2088, 158⟩,
  ⟨1440, 1512, 2160, 2088, 2160, 2112, 178⟩,
  ⟨1440, 1530, 2160, 2100, 2160, 2160, 179⟩,
  ⟨1440, 1530, 2160, 2160, 2160, 2220, 180⟩,
  ⟨1440, 1512, 2160, 2208, 2160, 2232, 181⟩,
  ⟨1440, 1512, 2160, 2232, 2280, 2232, 159⟩,
  ⟨1440, 1512, 2280, 2232, 2400, 2352, 162⟩
]

private def trapTable_chunk_3 : List TrapSpec := [
  ⟨1440, 1584, 2400, 2304, 2400, 2496, 182⟩,
  ⟨1440, 1620, 2400, 2520, 2520, 2520, 163⟩,
  ⟨1440, 1620, 2520, 2520, 2520, 2640, 183⟩,
  ⟨1440, 1584, 2520, 2616, 2640, 2736, 153⟩,
  ⟨1440, 1512, 2760, 2808, 2880, 2808, 137⟩,
  ⟨1440, 1512, 2880, 2808, 2880, 2832, 184⟩,
  ⟨1440, 1530, 2880, 2820, 2880, 2880, 185⟩,
  ⟨1512, 1530, 1488, 1500, 1512, 1500, 175⟩,
  ⟨1512, 1530, 1512, 1500, 1512, 1530, 186⟩,
  ⟨1512, 1584, 1512, 1584, 1632, 1584, 138⟩,
  ⟨1512, 1584, 1968, 2016, 2088, 2016, 161⟩,
  ⟨1512, 1530, 2088, 2070, 2088, 2100, 187⟩,
  ⟨1512, 1530, 2088, 2100, 2112, 2100, 178⟩,
  ⟨1512, 1530, 2208, 2220, 2232, 2220, 181⟩,
  ⟨1512, 1530, 2232, 2220, 2232, 2250, 188⟩,
  ⟨1512, 1584, 2232, 2304, 2352, 2304, 162⟩,
  ⟨1512, 1584, 2688, 2736, 2808, 2736, 141⟩,
  ⟨1512, 1530, 2808, 2790, 2808, 2820, 189⟩,
  ⟨1512, 1530, 2808, 2820, 2832, 2820, 184⟩,
  ⟨1530, 1620, 360, 360, 420, 360, 166⟩,
  ⟨1530, 1620, 420, 360, 420, 480, 190⟩,
  ⟨1530, 1584, 420, 456, 540, 576, 167⟩,
  ⟨1530, 1584, 900, 864, 1020, 984, 170⟩,
  ⟨1530, 1620, 1020, 960, 1020, 1080, 191⟩,
  ⟨1530, 1620, 1020, 1080, 1080, 1080, 171⟩,
  ⟨1530, 1620, 1440, 1440, 1500, 1440, 174⟩,
  ⟨1530, 1620, 1500, 1440, 1500, 1560, 192⟩,
  ⟨1530, 1584, 1500, 1536, 1530, 1584, 186⟩,
  ⟨1530, 1584, 2070, 2016, 2100, 2064, 187⟩,
  ⟨1530, 1620, 2100, 2040, 2100, 2160, 193⟩,
  ⟨1530, 1620, 2100, 2160, 2160, 2160, 179⟩,
  ⟨1530, 1620, 2160, 2160, 2220, 2160, 180⟩,
  ⟨1530, 1620, 2220, 2160, 2220, 2280, 194⟩,
  ⟨1530, 1584, 2220, 2256, 2250, 2304, 188⟩,
  ⟨1530, 1584, 2790, 2736, 2820, 2784, 189⟩,
  ⟨1530, 1620, 2820, 2760, 2820, 2880, 195⟩,
  ⟨1530, 1620, 2820, 2880, 2880, 2880, 185⟩,
  ⟨1584, 1656, 456, 504, 576, 504, 167⟩,
  ⟨1584, 1656, 576, 504, 576, 624, 196⟩,
  ⟨1584, 1800, 576, 720, 720, 720, 168⟩,
  ⟨1584, 1800, 720, 720, 864, 720, 169⟩,
  ⟨1584, 1656, 864, 816, 864, 936, 197⟩,
  ⟨1584, 1656, 864, 936, 984, 936, 170⟩,
  ⟨1584, 1620, 1536, 1560, 1584, 1560, 186⟩,
  ⟨1584, 1620, 1584, 1560, 1584, 1620, 198⟩,
  ⟨1584, 1656, 1584, 1656, 1704, 1656, 148⟩,
  ⟨1584, 1620, 1824, 1800, 2016, 1980, 177⟩,
  ⟨1584, 1620, 2016, 1980, 2016, 2040, 199⟩,
  ⟨1584, 1620, 2016, 2040, 2064, 2040, 187⟩,
  ⟨1584, 1620, 2256, 2280, 2304, 2280, 188⟩,
  ⟨1584, 1620, 2304, 2280, 2304, 2340, 200⟩,
  ⟨1584, 1620, 2304, 2340, 2496, 2520, 182⟩,
  ⟨1584, 1656, 2616, 2664, 2736, 2664, 153⟩,
  ⟨1584, 1620, 2736, 2700, 2736, 2760, 201⟩,
  ⟨1584, 1620, 2736, 2760, 2784, 2760, 189⟩,
  ⟨1620, 1800, 0, 0, 0, 120, 202⟩,
  ⟨1620, 1800, 0, 120, 120, 240, 164⟩,
  ⟨1620, 1728, 180, 288, 360, 288, 154⟩,
  ⟨1620, 1728, 360, 288, 360, 360, 203⟩,
  ⟨1620, 1728, 360, 360, 360, 432, 204⟩,
  ⟨1620, 1656, 360, 384, 480, 504, 190⟩,
  ⟨1620, 1656, 960, 936, 1080, 1056, 191⟩,
  ⟨1620, 1728, 1080, 1008, 1080, 1080, 205⟩,
  ⟨1620, 1728, 1080, 1080, 1080, 1152, 206⟩,
  ⟨1620, 1728, 1080, 1152, 1260, 1152, 157⟩,
  ⟨1620, 1800, 1320, 1200, 1440, 1320, 173⟩,
  ⟨1620, 1800, 1440, 1320, 1440, 1440, 207⟩,
  ⟨1620, 1800, 1440, 1440, 1560, 1440, 192⟩,
  ⟨1620, 1710, 1560, 1500, 1560, 1620, 208⟩,
  ⟨1620, 1656, 1560, 1584, 1620, 1656, 198⟩,
  ⟨1620, 1656, 1680, 1656, 1800, 1776, 176⟩,
  ⟨1620, 1728, 1800, 1728, 1800, 1800, 209⟩,
  ⟨1620, 1800, 1800, 1800, 1980, 1800, 177⟩,
  ⟨1620, 1800, 1980, 1800, 2040, 1920, 199⟩,
  ⟨1620, 1710, 2040, 1980, 2040, 2100, 210⟩,
  ⟨1620, 1710, 2040, 2100, 2160, 2100, 193⟩,
  ⟨1620, 1710, 2160, 2100, 2160, 2160, 211⟩,
  ⟨1620, 1710, 2160, 2160, 2160, 2220, 212⟩,
  ⟨1620, 1710, 2160, 2220, 2280, 2220, 194⟩,
  ⟨1620, 1710, 2280, 2220, 2280, 2340, 213⟩,
  ⟨1620, 1800, 2280, 2400, 2340, 2520, 200⟩,
  ⟨1620, 1800, 2340, 2520, 2520, 2520, 182⟩,
  ⟨1620, 1728, 2520, 2520, 2520, 2592, 214⟩,
  ⟨1620, 1656, 2520, 2544, 2640, 2664, 183⟩,
  ⟨1620, 1656, 2700, 2664, 2760, 2736, 201⟩,
  ⟨1620, 1710, 2760, 2700, 2760, 2820, 215⟩,
  ⟨1620, 1800, 2760, 2880, 2880, 2880, 195⟩,
  ⟨1656, 1728, 384, 432, 504, 432, 190⟩,
  ⟨1656, 1728, 504, 432, 504, 552, 216⟩,
  ⟨1656, 1800, 504, 600, 624, 720, 196⟩,
  ⟨1656, 1800, 816, 720, 936, 840, 197⟩,
  ⟨1656, 1728, 936, 888, 936, 1008, 217⟩,
  ⟨1656, 1728, 936, 1008, 1056, 1008, 191⟩,
  ⟨1656, 1710, 1584, 1620, 1656, 1620, 198⟩,
  ⟨1656, 1710, 1656, 1620, 1656, 1710, 218⟩,
  ⟨1656, 1728, 1656, 1728, 1776, 1728, 176⟩,
  ⟨1656, 1728, 2544, 2592, 2664, 2592, 183⟩,
  ⟨1656, 1710, 2664, 2610, 2664, 2700, 219⟩,
  ⟨1656, 1710, 2664, 2700, 2736, 2700, 201⟩,
  ⟨1710, 1800, 1500, 1440, 1620, 1560, 208⟩,
  ⟨1710, 1800, 1620, 1560, 1620, 1680, 220⟩,
  ⟨1710, 1728, 1620, 1632, 1710, 1728, 218⟩,
  ⟨1710, 1872, 1980, 1872, 2100, 1992, 210⟩,
  ⟨1710, 1800, 2100, 2040, 2100, 2160, 221⟩,
  ⟨1710, 1800, 2100, 2160, 2160, 2160, 211⟩,
  ⟨1710, 1800, 2160, 2160, 2220, 2160, 212⟩,
  ⟨1710, 1800, 2220, 2160, 2220, 2280, 222⟩,
  ⟨1710, 1872, 2220, 2328, 2340, 2448, 213⟩,
  ⟨1710, 1728, 2610, 2592, 2700, 2688, 219⟩,
  ⟨1710, 1800, 2700, 2640, 2700, 2760, 223⟩,
  ⟨1710, 1800, 2700, 2760, 2820, 2880, 215⟩,
  ⟨1728, 1800, 192, 240, 288, 240, 165⟩,
  ⟨1728, 1800, 288, 240, 288, 360, 224⟩,
  ⟨1728, 1800, 288, 360, 360, 360, 203⟩,
  ⟨1728, 1800, 360, 360, 432, 360, 204⟩,
  ⟨1728, 1800, 432, 360, 432, 480, 225⟩,
  ⟨1728, 1890, 432, 540, 552, 660, 216⟩,
  ⟨1728, 1890, 888, 780, 1008, 900, 217⟩,
  ⟨1728, 1800, 1008, 960, 1008, 1080, 226⟩,
  ⟨1728, 1800, 1008, 1080, 1080, 1080, 205⟩
]

private def trapTable_chunk_4 : List TrapSpec := [
  ⟨1728, 1800, 1080, 1080, 1152, 1080, 206⟩,
  ⟨1728, 1800, 1152, 1080, 1152, 1200, 227⟩,
  ⟨1728, 1800, 1152, 1200, 1248, 1200, 172⟩,
  ⟨1728, 1800, 1632, 1680, 1728, 1680, 218⟩,
  ⟨1728, 1800, 1728, 1680, 1728, 1800, 228⟩,
  ⟨1728, 1800, 1728, 1800, 1800, 1800, 209⟩,
  ⟨1728, 1800, 2520, 2520, 2592, 2520, 214⟩,
  ⟨1728, 1800, 2592, 2520, 2592, 2640, 229⟩,
  ⟨1728, 1800, 2592, 2640, 2688, 2640, 219⟩,
  ⟨1800, 1980, 0, 0, 0, 120, 230⟩,
  ⟨1800, 1890, 0, 60, 120, 180, 202⟩,
  ⟨1800, 1890, 120, 180, 240, 180, 164⟩,
  ⟨1800, 1872, 240, 192, 240, 288, 231⟩,
  ⟨1800, 1872, 240, 288, 360, 288, 224⟩,
  ⟨1800, 1872, 360, 288, 360, 360, 232⟩,
  ⟨1800, 1980, 360, 360, 360, 540, 233⟩,
  ⟨1800, 1980, 360, 540, 480, 600, 225⟩,
  ⟨1800, 1890, 600, 660, 720, 660, 196⟩,
  ⟨1800, 1890, 720, 660, 720, 720, 234⟩,
  ⟨1800, 1890, 720, 720, 720, 780, 235⟩,
  ⟨1800, 1890, 720, 780, 840, 780, 197⟩,
  ⟨1800, 1980, 960, 840, 1080, 900, 226⟩,
  ⟨1800, 1980, 1080, 900, 1080, 1080, 236⟩,
  ⟨1800, 1872, 1080, 1080, 1080, 1152, 237⟩,
  ⟨1800, 1872, 1080, 1152, 1200, 1152, 227⟩,
  ⟨1800, 1872, 1200, 1152, 1200, 1248, 238⟩,
  ⟨1800, 1890, 1200, 1260, 1320, 1260, 173⟩,
  ⟨1800, 1890, 1320, 1260, 1440, 1380, 207⟩,
  ⟨1800, 1980, 1440, 1320, 1440, 1440, 239⟩,
  ⟨1800, 1980, 1440, 1440, 1560, 1440, 208⟩,
  ⟨1800, 1980, 1560, 1440, 1680, 1560, 220⟩,
  ⟨1800, 1872, 1680, 1632, 1680, 1728, 240⟩,
  ⟨1800, 1872, 1680, 1728, 1800, 1728, 228⟩,
  ⟨1800, 1872, 1800, 1728, 1800, 1752, 241⟩,
  ⟨1800, 1890, 1800, 1740, 1800, 1800, 242⟩,
  ⟨1800, 1890, 1800, 1800, 1800, 1860, 243⟩,
  ⟨1800, 1872, 1800, 1848, 1800, 1872, 244⟩,
  ⟨1800, 1872, 1800, 1872, 1920, 1872, 199⟩,
  ⟨1800, 1944, 2040, 1944, 2160, 2064, 221⟩,
  ⟨1800, 2016, 2160, 2016, 2160, 2160, 245⟩,
  ⟨1800, 2016, 2160, 2160, 2160, 2304, 246⟩,
  ⟨1800, 1944, 2160, 2256, 2280, 2376, 222⟩,
  ⟨1800, 1872, 2400, 2448, 2520, 2448, 200⟩,
  ⟨1800, 1872, 2520, 2448, 2520, 2472, 247⟩,
  ⟨1800, 1890, 2520, 2460, 2520, 2520, 248⟩,
  ⟨1800, 1890, 2520, 2520, 2520, 2580, 249⟩,
  ⟨1800, 1872, 2520, 2568, 2520, 2592, 250⟩,
  ⟨1800, 1872, 2520, 2592, 2640, 2592, 229⟩,
  ⟨1800, 1872, 2640, 2592, 2640, 2688, 251⟩,
  ⟨1800, 1980, 2640, 2760, 2760, 2880, 223⟩,
  ⟨1800, 1980, 2760, 2880, 2880, 2880, 215⟩,
  ⟨1872, 1890, 192, 180, 288, 270, 231⟩,
  ⟨1872, 1944, 288, 216, 288, 336, 252⟩,
  ⟨1872, 1980, 288, 360, 360, 360, 232⟩,
  ⟨1872, 1980, 1080, 1080, 1152, 1080, 237⟩,
  ⟨1872, 1944, 1152, 1104, 1152, 1224, 253⟩,
  ⟨1872, 1890, 1152, 1170, 1248, 1260, 238⟩,
  ⟨1872, 2160, 1632, 1440, 1728, 1440, 240⟩,
  ⟨1872, 1890, 1728, 1710, 1728, 1740, 254⟩,
  ⟨1872, 1890, 1728, 1740, 1752, 1740, 241⟩,
  ⟨1872, 1890, 1848, 1860, 1872, 1860, 244⟩,
  ⟨1872, 1890, 1872, 1860, 1872, 1890, 255⟩,
  ⟨1872, 1944, 1872, 1944, 1992, 1944, 210⟩,
  ⟨1872, 1944, 2328, 2376, 2448, 2376, 213⟩,
  ⟨1872, 1890, 2448, 2430, 2448, 2460, 256⟩,
  ⟨1872, 1890, 2448, 2460, 2472, 2460, 247⟩,
  ⟨1872, 1890, 2568, 2580, 2592, 2580, 250⟩,
  ⟨1872, 1890, 2592, 2580, 2592, 2610, 257⟩,
  ⟨1872, 2160, 2592, 2880, 2688, 2880, 251⟩,
  ⟨1890, 1980, 60, 120, 180, 120, 202⟩,
  ⟨1890, 1944, 180, 144, 180, 216, 258⟩,
  ⟨1890, 1944, 180, 216, 270, 216, 231⟩,
  ⟨1890, 1980, 540, 600, 660, 600, 216⟩,
  ⟨1890, 1980, 660, 600, 660, 720, 259⟩,
  ⟨1890, 1980, 660, 720, 720, 720, 234⟩,
  ⟨1890, 1980, 720, 720, 780, 720, 235⟩,
  ⟨1890, 1980, 780, 720, 780, 840, 260⟩,
  ⟨1890, 1980, 780, 840, 900, 840, 217⟩,
  ⟨1890, 1944, 1170, 1224, 1260, 1224, 238⟩,
  ⟨1890, 1944, 1260, 1224, 1260, 1296, 261⟩,
  ⟨1890, 1980, 1260, 1320, 1380, 1320, 207⟩,
  ⟨1890, 2160, 1710, 1440, 1740, 1560, 254⟩,
  ⟨1890, 1980, 1740, 1680, 1740, 1800, 262⟩,
  ⟨1890, 1980, 1740, 1800, 1800, 1800, 242⟩,
  ⟨1890, 1980, 1800, 1800, 1860, 1800, 243⟩,
  ⟨1890, 1980, 1860, 1800, 1860, 1920, 263⟩,
  ⟨1890, 1944, 1860, 1896, 1890, 1944, 255⟩,
  ⟨1890, 1944, 2430, 2376, 2460, 2424, 256⟩,
  ⟨1890, 1980, 2460, 2400, 2460, 2520, 264⟩,
  ⟨1890, 1980, 2460, 2520, 2520, 2520, 248⟩,
  ⟨1890, 1980, 2520, 2520, 2580, 2520, 249⟩,
  ⟨1890, 1980, 2580, 2520, 2580, 2640, 265⟩,
  ⟨1890, 2160, 2580, 2760, 2610, 2880, 257⟩,
  ⟨1944, 1980, 144, 120, 216, 180, 258⟩,
  ⟨1944, 2016, 216, 144, 216, 264, 266⟩,
  ⟨1944, 1980, 216, 240, 336, 360, 252⟩,
  ⟨1944, 1980, 1104, 1080, 1224, 1200, 253⟩,
  ⟨1944, 2016, 1224, 1176, 1224, 1296, 267⟩,
  ⟨1944, 1980, 1224, 1260, 1296, 1320, 261⟩,
  ⟨1944, 1980, 1896, 1920, 1944, 1920, 255⟩,
  ⟨1944, 1980, 1944, 1920, 1944, 1980, 268⟩,
  ⟨1944, 2016, 1944, 2016, 2064, 2016, 221⟩,
  ⟨1944, 2016, 2256, 2304, 2376, 2304, 222⟩,
  ⟨1944, 1980, 2376, 2340, 2376, 2400, 269⟩,
  ⟨1944, 1980, 2376, 2400, 2424, 2400, 256⟩,
  ⟨1980, 2070, 0, 0, 0, 60, 270⟩,
  ⟨1980, 2070, 0, 60, 120, 60, 230⟩,
  ⟨1980, 2016, 120, 96, 120, 144, 271⟩,
  ⟨1980, 2016, 120, 144, 180, 144, 258⟩,
  ⟨1980, 2160, 240, 360, 360, 360, 252⟩,
  ⟨1980, 2160, 360, 360, 360, 480, 272⟩,
  ⟨1980, 2016, 360, 384, 540, 576, 233⟩,
  ⟨1980, 2016, 540, 576, 600, 576, 225⟩,
  ⟨1980, 2016, 600, 576, 600, 624, 273⟩,
  ⟨1980, 2070, 600, 660, 720, 660, 259⟩,
  ⟨1980, 2070, 720, 660, 720, 720, 274⟩,
  ⟨1980, 2070, 720, 720, 720, 780, 275⟩,
  ⟨1980, 2070, 720, 780, 840, 780, 260⟩,
  ⟨1980, 2016, 840, 816, 840, 864, 276⟩,
  ⟨1980, 2016, 840, 864, 900, 864, 226⟩
]

private def trapTable_chunk_5 : List TrapSpec := [
  ⟨1980, 2016, 900, 864, 1080, 1056, 236⟩,
  ⟨1980, 2160, 1080, 960, 1080, 1080, 277⟩,
  ⟨1980, 2160, 1080, 1080, 1200, 1080, 253⟩,
  ⟨1980, 2016, 1260, 1296, 1320, 1296, 261⟩,
  ⟨1980, 2016, 1320, 1296, 1320, 1344, 278⟩,
  ⟨1980, 2070, 1320, 1380, 1440, 1380, 239⟩,
  ⟨1980, 2070, 1440, 1380, 1440, 1440, 279⟩,
  ⟨1980, 2160, 1440, 1440, 1560, 1440, 220⟩,
  ⟨1980, 2205, 1680, 1530, 1800, 1650, 262⟩,
  ⟨1980, 2160, 1800, 1680, 1800, 1800, 280⟩,
  ⟨1980, 2070, 1800, 1800, 1800, 1860, 281⟩,
  ⟨1980, 2070, 1800, 1860, 1920, 1860, 263⟩,
  ⟨1980, 2070, 1920, 1860, 1920, 1980, 282⟩,
  ⟨1980, 2016, 1920, 1944, 1980, 2016, 268⟩,
  ⟨1980, 2016, 2340, 2304, 2400, 2376, 269⟩,
  ⟨1980, 2070, 2400, 2340, 2400, 2460, 283⟩,
  ⟨1980, 2070, 2400, 2460, 2520, 2460, 264⟩,
  ⟨1980, 2070, 2520, 2460, 2520, 2520, 284⟩,
  ⟨1980, 2160, 2520, 2520, 2520, 2640, 285⟩,
  ⟨1980, 2205, 2520, 2670, 2640, 2790, 265⟩,
  ⟨1980, 2160, 2760, 2880, 2880, 2880, 223⟩,
  ⟨2016, 2070, 96, 60, 144, 90, 271⟩,
  ⟨2016, 2088, 144, 72, 144, 192, 286⟩,
  ⟨2016, 2160, 144, 240, 264, 360, 266⟩,
  ⟨2016, 2160, 384, 480, 576, 480, 233⟩,
  ⟨2016, 2088, 576, 528, 576, 648, 287⟩,
  ⟨2016, 2070, 576, 630, 624, 660, 273⟩,
  ⟨2016, 2070, 816, 780, 864, 810, 276⟩,
  ⟨2016, 2088, 864, 792, 864, 912, 288⟩,
  ⟨2016, 2160, 864, 960, 1056, 960, 236⟩,
  ⟨2016, 2160, 1176, 1080, 1296, 1200, 267⟩,
  ⟨2016, 2088, 1296, 1248, 1296, 1368, 289⟩,
  ⟨2016, 2070, 1296, 1350, 1344, 1380, 278⟩,
  ⟨2016, 2070, 1944, 1980, 2016, 1980, 268⟩,
  ⟨2016, 2070, 2016, 1980, 2016, 2070, 290⟩,
  ⟨2016, 2160, 2016, 2160, 2160, 2160, 245⟩,
  ⟨2016, 2160, 2160, 2160, 2304, 2160, 246⟩,
  ⟨2016, 2070, 2304, 2250, 2304, 2340, 291⟩,
  ⟨2016, 2070, 2304, 2340, 2376, 2340, 269⟩,
  ⟨2070, 2160, 0, 0, 60, 0, 270⟩,
  ⟨2070, 2088, 60, 48, 60, 72, 292⟩,
  ⟨2070, 2088, 60, 72, 90, 72, 271⟩,
  ⟨2070, 2088, 630, 648, 660, 648, 273⟩,
  ⟨2070, 2088, 660, 648, 660, 672, 293⟩,
  ⟨2070, 2160, 660, 720, 720, 720, 274⟩,
  ⟨2070, 2160, 720, 720, 780, 720, 275⟩,
  ⟨2070, 2088, 780, 768, 780, 792, 294⟩,
  ⟨2070, 2088, 780, 792, 810, 792, 276⟩,
  ⟨2070, 2088, 1350, 1368, 1380, 1368, 278⟩,
  ⟨2070, 2088, 1380, 1368, 1380, 1392, 295⟩,
  ⟨2070, 2160, 1380, 1440, 1440, 1440, 279⟩,
  ⟨2070, 2160, 1800, 1800, 1860, 1800, 281⟩,
  ⟨2070, 2160, 1860, 1800, 1860, 1920, 296⟩,
  ⟨2070, 2160, 1860, 1920, 1980, 1920, 282⟩,
  ⟨2070, 2160, 1980, 1920, 1980, 2040, 297⟩,
  ⟨2070, 2160, 1980, 2040, 2070, 2160, 290⟩,
  ⟨2070, 2160, 2250, 2160, 2340, 2280, 291⟩,
  ⟨2070, 2160, 2340, 2280, 2340, 2400, 298⟩,
  ⟨2070, 2160, 2340, 2400, 2460, 2400, 283⟩,
  ⟨2070, 2160, 2460, 2400, 2460, 2520, 299⟩,
  ⟨2070, 2160, 2460, 2520, 2520, 2520, 284⟩,
  ⟨2088, 2160, 48, 0, 72, 0, 292⟩,
  ⟨2088, 2160, 72, 0, 72, 120, 300⟩,
  ⟨2088, 2250, 72, 180, 192, 300, 286⟩,
  ⟨2088, 2160, 528, 480, 648, 600, 287⟩,
  ⟨2088, 2160, 648, 600, 648, 720, 301⟩,
  ⟨2088, 2160, 648, 720, 672, 720, 293⟩,
  ⟨2088, 2160, 768, 720, 792, 720, 294⟩,
  ⟨2088, 2160, 792, 720, 792, 840, 302⟩,
  ⟨2088, 2160, 792, 840, 912, 960, 288⟩,
  ⟨2088, 2250, 1248, 1140, 1368, 1260, 289⟩,
  ⟨2088, 2160, 1368, 1320, 1368, 1440, 303⟩,
  ⟨2088, 2160, 1368, 1440, 1392, 1440, 295⟩,
  ⟨2160, 2340, 0, 0, 0, 120, 304⟩,
  ⟨2160, 2400, 0, 160, 0, 240, 305⟩,
  ⟨2160, 2250, 0, 90, 0, 180, 306⟩,
  ⟨2160, 2250, 0, 180, 120, 180, 300⟩,
  ⟨2160, 2340, 240, 360, 360, 360, 266⟩,
  ⟨2160, 2250, 360, 360, 360, 420, 307⟩,
  ⟨2160, 2250, 360, 420, 480, 420, 272⟩,
  ⟨2160, 2250, 480, 420, 480, 540, 308⟩,
  ⟨2160, 2250, 480, 540, 600, 540, 287⟩,
  ⟨2160, 2250, 600, 540, 720, 540, 301⟩,
  ⟨2160, 2250, 720, 540, 720, 630, 309⟩,
  ⟨2160, 2304, 720, 576, 720, 720, 310⟩,
  ⟨2160, 2304, 720, 720, 720, 864, 311⟩,
  ⟨2160, 2250, 720, 810, 720, 900, 312⟩,
  ⟨2160, 2250, 720, 900, 840, 900, 302⟩,
  ⟨2160, 2250, 840, 900, 960, 900, 288⟩,
  ⟨2160, 2250, 960, 900, 960, 1020, 313⟩,
  ⟨2160, 2250, 960, 1020, 1080, 1020, 277⟩,
  ⟨2160, 2250, 1080, 1020, 1080, 1080, 314⟩,
  ⟨2160, 2340, 1080, 1080, 1200, 1080, 267⟩,
  ⟨2160, 2250, 1320, 1260, 1440, 1260, 303⟩,
  ⟨2160, 2250, 1440, 1260, 1440, 1350, 315⟩,
  ⟨2160, 2400, 1440, 1200, 1440, 1280, 316⟩,
  ⟨2160, 2340, 1440, 1320, 1440, 1440, 317⟩,
  ⟨2160, 2250, 1440, 1440, 1440, 1500, 318⟩,
  ⟨2160, 2232, 1440, 1488, 1440, 1512, 319⟩,
  ⟨2160, 2205, 1440, 1485, 1440, 1530, 320⟩,
  ⟨2160, 2205, 1440, 1530, 1560, 1530, 254⟩,
  ⟨2160, 2250, 1680, 1620, 1800, 1740, 280⟩,
  ⟨2160, 2295, 1800, 1710, 1800, 1800, 321⟩,
  ⟨2160, 2340, 1800, 1800, 1920, 1800, 296⟩,
  ⟨2160, 2304, 1920, 1824, 1920, 2016, 322⟩,
  ⟨2160, 2232, 1920, 1968, 2040, 2088, 297⟩,
  ⟨2160, 2232, 2040, 2088, 2160, 2088, 290⟩,
  ⟨2160, 2232, 2160, 2088, 2160, 2112, 323⟩,
  ⟨2160, 2250, 2160, 2100, 2160, 2160, 324⟩,
  ⟨2160, 2250, 2160, 2160, 2160, 2220, 325⟩,
  ⟨2160, 2232, 2160, 2208, 2160, 2232, 326⟩,
  ⟨2160, 2232, 2160, 2232, 2280, 2232, 291⟩,
  ⟨2160, 2232, 2280, 2232, 2400, 2352, 298⟩,
  ⟨2160, 2304, 2400, 2304, 2400, 2496, 327⟩,
  ⟨2160, 2340, 2400, 2520, 2520, 2520, 299⟩,
  ⟨2160, 2295, 2520, 2520, 2520, 2610, 328⟩,
  ⟨2160, 2250, 2520, 2580, 2640, 2700, 285⟩,
  ⟨2160, 2205, 2760, 2790, 2880, 2790, 257⟩,
  ⟨2160, 2205, 2880, 2790, 2880, 2835, 329⟩,
  ⟨2160, 2232, 2880, 2808, 2880, 2832, 330⟩
]

private def trapTable_chunk_6 : List TrapSpec := [
  ⟨2160, 2250, 2880, 2820, 2880, 2880, 331⟩,
  ⟨2205, 2232, 1485, 1512, 1530, 1512, 320⟩,
  ⟨2205, 2232, 1530, 1512, 1530, 1584, 332⟩,
  ⟨2205, 2250, 1530, 1620, 1650, 1620, 262⟩,
  ⟨2205, 2250, 2670, 2700, 2790, 2700, 265⟩,
  ⟨2205, 2232, 2790, 2736, 2790, 2808, 333⟩,
  ⟨2205, 2232, 2790, 2808, 2835, 2808, 329⟩,
  ⟨2232, 2250, 1488, 1500, 1512, 1500, 319⟩,
  ⟨2232, 2250, 1512, 1500, 1512, 1530, 334⟩,
  ⟨2232, 2250, 1512, 1530, 1584, 1620, 332⟩,
  ⟨2232, 2304, 1968, 2016, 2088, 2016, 297⟩,
  ⟨2232, 2250, 2088, 2070, 2088, 2100, 335⟩,
  ⟨2232, 2250, 2088, 2100, 2112, 2100, 323⟩,
  ⟨2232, 2250, 2208, 2220, 2232, 2220, 326⟩,
  ⟨2232, 2250, 2232, 2220, 2232, 2250, 336⟩,
  ⟨2232, 2304, 2232, 2304, 2352, 2304, 298⟩,
  ⟨2232, 2250, 2736, 2700, 2808, 2790, 333⟩,
  ⟨2232, 2250, 2808, 2790, 2808, 2820, 337⟩,
  ⟨2232, 2250, 2808, 2820, 2832, 2820, 330⟩,
  ⟨2250, 2385, 90, 225, 180, 270, 306⟩,
  ⟨2250, 2340, 180, 240, 180, 360, 338⟩,
  ⟨2250, 2340, 180, 360, 300, 360, 286⟩,
  ⟨2250, 2340, 360, 360, 420, 360, 307⟩,
  ⟨2250, 2295, 420, 390, 420, 450, 339⟩,
  ⟨2250, 2295, 420, 450, 540, 450, 308⟩,
  ⟨2250, 2295, 540, 450, 540, 510, 340⟩,
  ⟨2250, 2304, 540, 504, 540, 576, 341⟩,
  ⟨2250, 2304, 540, 576, 630, 576, 309⟩,
  ⟨2250, 2304, 810, 864, 900, 864, 312⟩,
  ⟨2250, 2304, 900, 864, 900, 936, 342⟩,
  ⟨2250, 2295, 900, 930, 900, 990, 343⟩,
  ⟨2250, 2295, 900, 990, 1020, 990, 313⟩,
  ⟨2250, 2295, 1020, 990, 1020, 1050, 344⟩,
  ⟨2250, 2340, 1020, 1080, 1080, 1080, 314⟩,
  ⟨2250, 2340, 1140, 1080, 1260, 1080, 289⟩,
  ⟨2250, 2340, 1260, 1080, 1260, 1200, 345⟩,
  ⟨2250, 2385, 1260, 1170, 1350, 1215, 315⟩,
  ⟨2250, 2340, 1440, 1440, 1500, 1440, 318⟩,
  ⟨2250, 2340, 1500, 1440, 1500, 1560, 346⟩,
  ⟨2250, 2304, 1500, 1536, 1530, 1584, 334⟩,
  ⟨2250, 2304, 1530, 1584, 1620, 1584, 332⟩,
  ⟨2250, 2295, 1620, 1590, 1620, 1710, 347⟩,
  ⟨2250, 2295, 1620, 1710, 1740, 1710, 280⟩,
  ⟨2250, 2304, 2070, 2016, 2100, 2064, 335⟩,
  ⟨2250, 2340, 2100, 2040, 2100, 2160, 348⟩,
  ⟨2250, 2340, 2100, 2160, 2160, 2160, 324⟩,
  ⟨2250, 2340, 2160, 2160, 2220, 2160, 325⟩,
  ⟨2250, 2340, 2220, 2160, 2220, 2280, 349⟩,
  ⟨2250, 2304, 2220, 2256, 2250, 2304, 336⟩,
  ⟨2250, 2295, 2580, 2610, 2700, 2610, 285⟩,
  ⟨2250, 2295, 2700, 2610, 2700, 2730, 350⟩,
  ⟨2250, 2304, 2700, 2736, 2790, 2736, 333⟩,
  ⟨2250, 2304, 2790, 2736, 2820, 2784, 337⟩,
  ⟨2250, 2340, 2820, 2760, 2820, 2880, 351⟩,
  ⟨2250, 2340, 2820, 2880, 2880, 2880, 331⟩,
  ⟨2295, 2340, 390, 360, 450, 360, 339⟩,
  ⟨2295, 2340, 450, 360, 450, 480, 352⟩,
  ⟨2295, 2340, 450, 480, 510, 480, 340⟩,
  ⟨2295, 2340, 930, 960, 990, 960, 343⟩,
  ⟨2295, 2340, 990, 960, 990, 1080, 353⟩,
  ⟨2295, 2340, 990, 1080, 1050, 1080, 344⟩,
  ⟨2295, 2304, 1590, 1584, 1710, 1704, 347⟩,
  ⟨2295, 2340, 1710, 1680, 1710, 1800, 354⟩,
  ⟨2295, 2340, 1710, 1800, 1800, 1800, 321⟩,
  ⟨2295, 2340, 2520, 2520, 2610, 2520, 328⟩,
  ⟨2295, 2340, 2610, 2520, 2610, 2640, 355⟩,
  ⟨2295, 2304, 2610, 2616, 2730, 2736, 350⟩,
  ⟨2304, 2340, 504, 480, 576, 540, 341⟩,
  ⟨2304, 2376, 576, 504, 576, 624, 356⟩,
  ⟨2304, 2520, 576, 720, 720, 720, 310⟩,
  ⟨2304, 2520, 720, 720, 864, 720, 311⟩,
  ⟨2304, 2376, 864, 816, 864, 936, 357⟩,
  ⟨2304, 2340, 864, 900, 936, 960, 342⟩,
  ⟨2304, 2340, 1536, 1560, 1584, 1560, 334⟩,
  ⟨2304, 2340, 1584, 1560, 1584, 1620, 358⟩,
  ⟨2304, 2376, 1584, 1656, 1704, 1656, 347⟩,
  ⟨2304, 2340, 1824, 1800, 2016, 1980, 322⟩,
  ⟨2304, 2340, 2016, 1980, 2016, 2040, 359⟩,
  ⟨2304, 2340, 2016, 2040, 2064, 2040, 335⟩,
  ⟨2304, 2340, 2256, 2280, 2304, 2280, 336⟩,
  ⟨2304, 2340, 2304, 2280, 2304, 2340, 360⟩,
  ⟨2304, 2340, 2304, 2340, 2496, 2520, 327⟩,
  ⟨2304, 2376, 2616, 2664, 2736, 2664, 350⟩,
  ⟨2304, 2340, 2736, 2700, 2736, 2760, 361⟩,
  ⟨2304, 2340, 2736, 2760, 2784, 2760, 337⟩,
  ⟨2340, 2475, 0, 0, 0, 90, 362⟩,
  ⟨2340, 2430, 0, 60, 120, 180, 304⟩,
  ⟨2340, 2385, 240, 270, 360, 270, 338⟩,
  ⟨2340, 2385, 360, 270, 360, 330, 363⟩,
  ⟨2340, 2430, 360, 300, 360, 360, 364⟩,
  ⟨2340, 2430, 360, 360, 360, 420, 365⟩,
  ⟨2340, 2385, 360, 390, 360, 450, 366⟩,
  ⟨2340, 2385, 360, 450, 480, 450, 352⟩,
  ⟨2340, 2376, 480, 456, 480, 504, 367⟩,
  ⟨2340, 2376, 480, 504, 540, 504, 341⟩,
  ⟨2340, 2376, 900, 936, 960, 936, 342⟩,
  ⟨2340, 2376, 960, 936, 960, 984, 368⟩,
  ⟨2340, 2385, 960, 990, 1080, 990, 353⟩,
  ⟨2340, 2385, 1080, 990, 1080, 1050, 369⟩,
  ⟨2340, 2430, 1080, 1020, 1080, 1080, 370⟩,
  ⟨2340, 2430, 1080, 1080, 1080, 1140, 371⟩,
  ⟨2340, 2385, 1080, 1110, 1080, 1170, 372⟩,
  ⟨2340, 2385, 1080, 1170, 1200, 1170, 345⟩,
  ⟨2340, 2430, 1320, 1260, 1440, 1380, 317⟩,
  ⟨2340, 2475, 1440, 1350, 1440, 1440, 373⟩,
  ⟨2340, 2520, 1440, 1440, 1560, 1440, 346⟩,
  ⟨2340, 2430, 1560, 1500, 1560, 1620, 374⟩,
  ⟨2340, 2376, 1560, 1584, 1620, 1656, 358⟩,
  ⟨2340, 2376, 1680, 1656, 1800, 1776, 354⟩,
  ⟨2340, 2448, 1800, 1728, 1800, 1800, 375⟩,
  ⟨2340, 2400, 1800, 1800, 1800, 1920, 376⟩,
  ⟨2340, 2400, 1800, 1920, 1980, 1920, 322⟩,
  ⟨2340, 2400, 1980, 1920, 2040, 2000, 359⟩,
  ⟨2340, 2430, 2040, 1980, 2040, 2100, 377⟩,
  ⟨2340, 2430, 2040, 2100, 2160, 2100, 348⟩,
  ⟨2340, 2430, 2160, 2100, 2160, 2160, 378⟩,
  ⟨2340, 2430, 2160, 2160, 2160, 2220, 379⟩,
  ⟨2340, 2430, 2160, 2220, 2280, 2220, 349⟩,
  ⟨2340, 2430, 2280, 2220, 2280, 2340, 380⟩,
  ⟨2340, 2400, 2280, 2320, 2340, 2400, 360⟩
]

private def trapTable_chunk_7 : List TrapSpec := [
  ⟨2340, 2400, 2340, 2400, 2520, 2400, 327⟩,
  ⟨2340, 2400, 2520, 2400, 2520, 2520, 381⟩,
  ⟨2340, 2520, 2520, 2520, 2520, 2640, 382⟩,
  ⟨2340, 2376, 2520, 2544, 2640, 2664, 355⟩,
  ⟨2340, 2376, 2700, 2664, 2760, 2736, 361⟩,
  ⟨2340, 2430, 2760, 2700, 2760, 2820, 383⟩,
  ⟨2340, 2520, 2760, 2880, 2880, 2880, 351⟩,
  ⟨2376, 2385, 456, 450, 504, 495, 367⟩,
  ⟨2376, 2400, 504, 480, 504, 520, 384⟩,
  ⟨2376, 2430, 504, 540, 624, 660, 356⟩,
  ⟨2376, 2430, 816, 780, 936, 900, 357⟩,
  ⟨2376, 2400, 936, 920, 936, 960, 385⟩,
  ⟨2376, 2385, 936, 945, 984, 990, 368⟩,
  ⟨2376, 2430, 1584, 1620, 1656, 1620, 358⟩,
  ⟨2376, 2430, 1656, 1620, 1656, 1710, 386⟩,
  ⟨2376, 2448, 1656, 1728, 1776, 1728, 354⟩,
  ⟨2376, 2448, 2544, 2592, 2664, 2592, 355⟩,
  ⟨2376, 2430, 2664, 2610, 2664, 2700, 387⟩,
  ⟨2376, 2430, 2664, 2700, 2736, 2700, 361⟩,
  ⟨2385, 2400, 225, 240, 270, 240, 306⟩,
  ⟨2385, 2400, 270, 240, 270, 280, 388⟩,
  ⟨2385, 2430, 270, 300, 330, 300, 363⟩,
  ⟨2385, 2430, 390, 420, 450, 420, 366⟩,
  ⟨2385, 2400, 450, 440, 450, 480, 389⟩,
  ⟨2385, 2400, 450, 480, 495, 480, 367⟩,
  ⟨2385, 2400, 945, 960, 990, 960, 368⟩,
  ⟨2385, 2400, 990, 960, 990, 1000, 390⟩,
  ⟨2385, 2430, 990, 1020, 1050, 1020, 369⟩,
  ⟨2385, 2430, 1110, 1140, 1170, 1140, 372⟩,
  ⟨2385, 2400, 1170, 1160, 1170, 1200, 391⟩,
  ⟨2385, 2400, 1170, 1200, 1215, 1200, 315⟩,
  ⟨2400, 2430, 160, 180, 240, 180, 305⟩,
  ⟨2400, 2430, 240, 180, 240, 270, 392⟩,
  ⟨2400, 2430, 240, 270, 280, 300, 388⟩,
  ⟨2400, 2430, 440, 420, 480, 450, 389⟩,
  ⟨2400, 2430, 480, 450, 480, 540, 393⟩,
  ⟨2400, 2430, 480, 540, 520, 540, 384⟩,
  ⟨2400, 2430, 920, 900, 960, 900, 385⟩,
  ⟨2400, 2430, 960, 900, 960, 990, 394⟩,
  ⟨2400, 2430, 960, 990, 1000, 1020, 390⟩,
  ⟨2400, 2430, 1160, 1140, 1200, 1170, 391⟩,
  ⟨2400, 2430, 1200, 1170, 1200, 1260, 395⟩,
  ⟨2400, 2430, 1200, 1260, 1280, 1260, 316⟩,
  ⟨2400, 2520, 1800, 1800, 1920, 1800, 376⟩,
  ⟨2400, 2430, 1920, 1890, 1920, 1980, 396⟩,
  ⟨2400, 2430, 1920, 1980, 2000, 1980, 359⟩,
  ⟨2400, 2430, 2320, 2340, 2400, 2340, 360⟩,
  ⟨2400, 2430, 2400, 2340, 2400, 2430, 397⟩,
  ⟨2400, 2520, 2400, 2520, 2520, 2520, 381⟩,
  ⟨2430, 2475, 60, 90, 180, 90, 304⟩,
  ⟨2430, 2475, 180, 90, 180, 210, 398⟩,
  ⟨2430, 2448, 180, 192, 270, 288, 392⟩,
  ⟨2430, 2448, 270, 288, 300, 288, 388⟩,
  ⟨2430, 2448, 300, 288, 300, 312, 399⟩,
  ⟨2430, 2520, 300, 360, 360, 360, 364⟩,
  ⟨2430, 2520, 360, 360, 420, 360, 365⟩,
  ⟨2430, 2448, 420, 408, 420, 432, 400⟩,
  ⟨2430, 2448, 420, 432, 450, 432, 389⟩,
  ⟨2430, 2448, 450, 432, 540, 552, 393⟩,
  ⟨2430, 2520, 540, 600, 540, 720, 401⟩,
  ⟨2430, 2520, 540, 720, 660, 720, 356⟩,
  ⟨2430, 2520, 780, 720, 900, 720, 357⟩,
  ⟨2430, 2520, 900, 720, 900, 840, 402⟩,
  ⟨2430, 2448, 900, 888, 990, 1008, 394⟩,
  ⟨2430, 2448, 990, 1008, 1020, 1008, 390⟩,
  ⟨2430, 2448, 1020, 1008, 1020, 1032, 403⟩,
  ⟨2430, 2520, 1020, 1080, 1080, 1080, 370⟩,
  ⟨2430, 2520, 1080, 1080, 1140, 1080, 371⟩,
  ⟨2430, 2448, 1140, 1128, 1140, 1152, 404⟩,
  ⟨2430, 2448, 1140, 1152, 1170, 1152, 391⟩,
  ⟨2430, 2448, 1170, 1152, 1260, 1248, 395⟩,
  ⟨2430, 2475, 1260, 1230, 1260, 1350, 405⟩,
  ⟨2430, 2475, 1260, 1350, 1380, 1350, 317⟩,
  ⟨2430, 2520, 1500, 1440, 1620, 1560, 374⟩,
  ⟨2430, 2520, 1620, 1560, 1620, 1680, 406⟩,
  ⟨2430, 2448, 1620, 1632, 1710, 1728, 386⟩,
  ⟨2430, 2520, 1890, 1800, 1980, 1920, 396⟩,
  ⟨2430, 2475, 1980, 1950, 1980, 2070, 407⟩,
  ⟨2430, 2475, 1980, 2070, 2100, 2070, 377⟩,
  ⟨2430, 2475, 2100, 2070, 2100, 2130, 408⟩,
  ⟨2430, 2520, 2100, 2160, 2160, 2160, 378⟩,
  ⟨2430, 2520, 2160, 2160, 2220, 2160, 379⟩,
  ⟨2430, 2475, 2220, 2190, 2220, 2250, 409⟩,
  ⟨2430, 2475, 2220, 2250, 2340, 2250, 380⟩,
  ⟨2430, 2475, 2340, 2250, 2340, 2370, 410⟩,
  ⟨2430, 2520, 2340, 2400, 2430, 2520, 397⟩,
  ⟨2430, 2448, 2610, 2592, 2700, 2688, 387⟩,
  ⟨2430, 2520, 2700, 2640, 2700, 2760, 411⟩,
  ⟨2430, 2520, 2700, 2760, 2820, 2880, 383⟩,
  ⟨2448, 2520, 192, 240, 288, 240, 392⟩,
  ⟨2448, 2520, 288, 240, 288, 360, 412⟩,
  ⟨2448, 2520, 288, 360, 312, 360, 399⟩,
  ⟨2448, 2520, 408, 360, 432, 360, 400⟩,
  ⟨2448, 2520, 432, 360, 432, 480, 413⟩,
  ⟨2448, 2565, 432, 510, 552, 630, 393⟩,
  ⟨2448, 2565, 888, 810, 1008, 930, 394⟩,
  ⟨2448, 2520, 1008, 960, 1008, 1080, 414⟩,
  ⟨2448, 2520, 1008, 1080, 1032, 1080, 403⟩,
  ⟨2448, 2520, 1128, 1080, 1152, 1080, 404⟩,
  ⟨2448, 2520, 1152, 1080, 1152, 1200, 415⟩,
  ⟨2448, 2520, 1152, 1200, 1248, 1200, 395⟩,
  ⟨2448, 2520, 1632, 1680, 1728, 1680, 386⟩,
  ⟨2448, 2520, 1728, 1680, 1728, 1800, 416⟩,
  ⟨2448, 2520, 1728, 1800, 1800, 1800, 375⟩,
  ⟨2448, 2520, 2592, 2640, 2688, 2640, 387⟩,
  ⟨2475, 2520, 0, 0, 90, 0, 362⟩,
  ⟨2475, 2520, 90, 0, 90, 120, 417⟩,
  ⟨2475, 2520, 90, 120, 210, 240, 398⟩,
  ⟨2475, 2520, 1230, 1200, 1350, 1320, 405⟩,
  ⟨2475, 2520, 1350, 1320, 1350, 1440, 418⟩,
  ⟨2475, 2520, 1350, 1440, 1440, 1440, 373⟩,
  ⟨2475, 2592, 1950, 1872, 2070, 1992, 407⟩,
  ⟨2475, 2520, 2070, 2040, 2070, 2160, 419⟩,
  ⟨2475, 2520, 2070, 2160, 2130, 2160, 408⟩,
  ⟨2475, 2520, 2190, 2160, 2250, 2160, 409⟩,
  ⟨2475, 2520, 2250, 2160, 2250, 2280, 420⟩,
  ⟨2475, 2592, 2250, 2328, 2370, 2448, 410⟩,
  ⟨2520, 2655, 0, 0, 0, 90, 421⟩,
  ⟨2520, 2610, 0, 60, 120, 180, 417⟩,
  ⟨2520, 2610, 120, 180, 240, 180, 398⟩
]

private def trapTable_chunk_8 : List TrapSpec := [
  ⟨2520, 2565, 240, 210, 240, 270, 422⟩,
  ⟨2520, 2565, 240, 270, 360, 270, 412⟩,
  ⟨2520, 2565, 360, 270, 360, 315, 423⟩,
  ⟨2520, 2592, 360, 288, 360, 312, 424⟩,
  ⟨2520, 2610, 360, 300, 360, 420, 425⟩,
  ⟨2520, 2640, 360, 440, 360, 480, 426⟩,
  ⟨2520, 2610, 360, 450, 360, 540, 427⟩,
  ⟨2520, 2610, 360, 540, 480, 540, 413⟩,
  ⟨2520, 2565, 600, 630, 720, 630, 401⟩,
  ⟨2520, 2565, 720, 630, 720, 690, 428⟩,
  ⟨2520, 2610, 720, 660, 720, 720, 429⟩,
  ⟨2520, 2610, 720, 720, 720, 780, 430⟩,
  ⟨2520, 2565, 720, 750, 720, 810, 431⟩,
  ⟨2520, 2565, 720, 810, 840, 810, 402⟩,
  ⟨2520, 2610, 960, 900, 1080, 900, 414⟩,
  ⟨2520, 2610, 1080, 900, 1080, 990, 432⟩,
  ⟨2520, 2592, 1080, 1008, 1080, 1152, 433⟩,
  ⟨2520, 2565, 1080, 1125, 1080, 1170, 434⟩,
  ⟨2520, 2565, 1080, 1170, 1200, 1170, 415⟩,
  ⟨2520, 2565, 1200, 1170, 1200, 1230, 435⟩,
  ⟨2520, 2610, 1200, 1260, 1320, 1260, 405⟩,
  ⟨2520, 2610, 1320, 1260, 1440, 1380, 418⟩,
  ⟨2520, 2655, 1440, 1350, 1440, 1440, 436⟩,
  ⟨2520, 2565, 1440, 1440, 1440, 1530, 437⟩,
  ⟨2520, 2565, 1440, 1530, 1560, 1530, 374⟩,
  ⟨2520, 2565, 1560, 1530, 1680, 1650, 406⟩,
  ⟨2520, 2592, 1680, 1632, 1680, 1728, 438⟩,
  ⟨2520, 2592, 1680, 1728, 1800, 1728, 416⟩,
  ⟨2520, 2592, 1800, 1728, 1800, 1752, 439⟩,
  ⟨2520, 2610, 1800, 1740, 1800, 1860, 440⟩,
  ⟨2520, 2592, 1800, 1848, 1800, 1872, 441⟩,
  ⟨2520, 2592, 1800, 1872, 1920, 1872, 396⟩,
  ⟨2520, 2610, 2040, 1980, 2160, 1980, 419⟩,
  ⟨2520, 2610, 2160, 1980, 2160, 2100, 442⟩,
  ⟨2520, 2736, 2160, 2016, 2160, 2160, 443⟩,
  ⟨2520, 2736, 2160, 2160, 2160, 2304, 444⟩,
  ⟨2520, 2610, 2160, 2220, 2160, 2340, 445⟩,
  ⟨2520, 2610, 2160, 2340, 2280, 2340, 420⟩,
  ⟨2520, 2592, 2400, 2448, 2520, 2448, 397⟩,
  ⟨2520, 2592, 2520, 2448, 2520, 2472, 446⟩,
  ⟨2520, 2610, 2520, 2460, 2520, 2580, 447⟩,
  ⟨2520, 2592, 2520, 2568, 2520, 2592, 448⟩,
  ⟨2520, 2592, 2520, 2592, 2640, 2592, 382⟩,
  ⟨2520, 2592, 2640, 2592, 2640, 2688, 449⟩,
  ⟨2520, 2565, 2640, 2670, 2760, 2790, 411⟩,
  ⟨2520, 2565, 2760, 2790, 2880, 2790, 383⟩,
  ⟨2520, 2565, 2880, 2790, 2880, 2880, 450⟩,
  ⟨2565, 2610, 210, 180, 270, 180, 422⟩,
  ⟨2565, 2592, 270, 216, 270, 288, 451⟩,
  ⟨2565, 2592, 270, 288, 315, 288, 423⟩,
  ⟨2565, 2610, 510, 540, 630, 540, 393⟩,
  ⟨2565, 2610, 630, 540, 630, 660, 452⟩,
  ⟨2565, 2610, 630, 660, 690, 660, 428⟩,
  ⟨2565, 2610, 750, 780, 810, 780, 431⟩,
  ⟨2565, 2610, 810, 780, 810, 900, 453⟩,
  ⟨2565, 2610, 810, 900, 930, 900, 394⟩,
  ⟨2565, 2592, 1125, 1152, 1170, 1152, 434⟩,
  ⟨2565, 2592, 1170, 1152, 1170, 1224, 454⟩,
  ⟨2565, 2610, 1170, 1260, 1230, 1260, 435⟩,
  ⟨2565, 2700, 1440, 1440, 1530, 1440, 437⟩,
  ⟨2565, 2610, 1530, 1500, 1530, 1620, 455⟩,
  ⟨2565, 2610, 1530, 1620, 1650, 1620, 406⟩,
  ⟨2565, 2610, 2670, 2700, 2790, 2700, 411⟩,
  ⟨2565, 2610, 2790, 2700, 2790, 2820, 456⟩,
  ⟨2565, 2700, 2790, 2880, 2880, 2880, 450⟩,
  ⟨2592, 2610, 216, 180, 288, 270, 451⟩,
  ⟨2592, 2610, 288, 270, 288, 300, 457⟩,
  ⟨2592, 2610, 288, 300, 312, 300, 424⟩,
  ⟨2592, 2640, 1008, 960, 1152, 1120, 433⟩,
  ⟨2592, 2664, 1152, 1104, 1152, 1224, 458⟩,
  ⟨2592, 2610, 1152, 1170, 1224, 1260, 454⟩,
  ⟨2592, 2610, 1632, 1620, 1728, 1710, 438⟩,
  ⟨2592, 2610, 1728, 1710, 1728, 1740, 459⟩,
  ⟨2592, 2610, 1728, 1740, 1752, 1740, 439⟩,
  ⟨2592, 2610, 1848, 1860, 1872, 1860, 441⟩,
  ⟨2592, 2610, 1872, 1860, 1872, 1890, 460⟩,
  ⟨2592, 2610, 1872, 1890, 1992, 1980, 407⟩,
  ⟨2592, 2610, 2328, 2340, 2448, 2430, 410⟩,
  ⟨2592, 2610, 2448, 2430, 2448, 2460, 461⟩,
  ⟨2592, 2610, 2448, 2460, 2472, 2460, 446⟩,
  ⟨2592, 2610, 2568, 2580, 2592, 2580, 448⟩,
  ⟨2592, 2610, 2592, 2580, 2592, 2610, 462⟩,
  ⟨2592, 2610, 2592, 2610, 2688, 2700, 449⟩,
  ⟨2610, 2655, 60, 90, 180, 90, 417⟩,
  ⟨2610, 2655, 180, 90, 180, 150, 463⟩,
  ⟨2610, 2664, 180, 144, 180, 216, 464⟩,
  ⟨2610, 2664, 180, 216, 270, 216, 451⟩,
  ⟨2610, 2664, 270, 216, 300, 264, 457⟩,
  ⟨2610, 2700, 300, 240, 300, 360, 465⟩,
  ⟨2610, 2655, 300, 330, 420, 450, 425⟩,
  ⟨2610, 2640, 450, 480, 540, 480, 427⟩,
  ⟨2610, 2640, 540, 480, 540, 560, 466⟩,
  ⟨2610, 2655, 540, 570, 540, 630, 467⟩,
  ⟨2610, 2655, 540, 630, 660, 630, 452⟩,
  ⟨2610, 2655, 660, 630, 660, 690, 468⟩,
  ⟨2610, 2700, 660, 720, 720, 720, 429⟩,
  ⟨2610, 2700, 720, 720, 780, 720, 430⟩,
  ⟨2610, 2655, 780, 750, 780, 810, 469⟩,
  ⟨2610, 2655, 780, 810, 900, 810, 453⟩,
  ⟨2610, 2655, 900, 810, 900, 870, 470⟩,
  ⟨2610, 2640, 900, 880, 900, 960, 471⟩,
  ⟨2610, 2640, 900, 960, 990, 960, 432⟩,
  ⟨2610, 2664, 1170, 1224, 1260, 1224, 454⟩,
  ⟨2610, 2664, 1260, 1224, 1260, 1296, 472⟩,
  ⟨2610, 2655, 1260, 1290, 1260, 1350, 473⟩,
  ⟨2610, 2655, 1260, 1350, 1380, 1350, 418⟩,
  ⟨2610, 2700, 1500, 1440, 1620, 1560, 455⟩,
  ⟨2610, 2640, 1620, 1600, 1620, 1680, 474⟩,
  ⟨2610, 2640, 1620, 1680, 1710, 1680, 438⟩,
  ⟨2610, 2640, 1710, 1680, 1740, 1720, 459⟩,
  ⟨2610, 2655, 1740, 1710, 1740, 1770, 475⟩,
  ⟨2610, 2700, 1740, 1800, 1860, 1800, 440⟩,
  ⟨2610, 2655, 1860, 1830, 1860, 1890, 476⟩,
  ⟨2610, 2640, 1860, 1880, 1890, 1920, 460⟩,
  ⟨2610, 2640, 1890, 1920, 1980, 1920, 407⟩,
  ⟨2610, 2640, 1980, 1920, 1980, 1960, 477⟩,
  ⟨2610, 2664, 1980, 1944, 2100, 2064, 442⟩,
  ⟨2610, 2664, 2220, 2256, 2340, 2376, 445⟩,
  ⟨2610, 2640, 2340, 2360, 2340, 2400, 478⟩,
  ⟨2610, 2640, 2340, 2400, 2430, 2400, 410⟩
]

private def trapTable_chunk_9 : List TrapSpec := [
  ⟨2610, 2640, 2430, 2400, 2460, 2440, 461⟩,
  ⟨2610, 2655, 2460, 2430, 2460, 2490, 479⟩,
  ⟨2610, 2700, 2460, 2520, 2580, 2520, 447⟩,
  ⟨2610, 2655, 2580, 2550, 2580, 2610, 480⟩,
  ⟨2610, 2640, 2580, 2600, 2610, 2640, 462⟩,
  ⟨2610, 2640, 2610, 2640, 2700, 2640, 449⟩,
  ⟨2610, 2640, 2700, 2640, 2700, 2720, 481⟩,
  ⟨2610, 2700, 2700, 2760, 2820, 2880, 456⟩,
  ⟨2640, 2655, 440, 450, 480, 450, 426⟩,
  ⟨2640, 2655, 480, 450, 480, 495, 482⟩,
  ⟨2640, 2700, 480, 540, 560, 600, 466⟩,
  ⟨2640, 2700, 880, 840, 960, 900, 471⟩,
  ⟨2640, 2700, 960, 900, 960, 1080, 483⟩,
  ⟨2640, 2700, 960, 1080, 1120, 1080, 433⟩,
  ⟨2640, 2745, 1600, 1530, 1680, 1575, 474⟩,
  ⟨2640, 2655, 1680, 1665, 1680, 1710, 484⟩,
  ⟨2640, 2655, 1680, 1710, 1720, 1710, 459⟩,
  ⟨2640, 2655, 1880, 1890, 1920, 1890, 460⟩,
  ⟨2640, 2655, 1920, 1890, 1920, 1935, 485⟩,
  ⟨2640, 2664, 1920, 1944, 1960, 1944, 477⟩,
  ⟨2640, 2664, 2360, 2376, 2400, 2376, 478⟩,
  ⟨2640, 2655, 2400, 2385, 2400, 2430, 486⟩,
  ⟨2640, 2655, 2400, 2430, 2440, 2430, 461⟩,
  ⟨2640, 2655, 2600, 2610, 2640, 2610, 462⟩,
  ⟨2640, 2655, 2640, 2610, 2640, 2655, 487⟩,
  ⟨2640, 2745, 2640, 2745, 2720, 2790, 481⟩,
  ⟨2655, 2700, 0, 0, 90, 0, 421⟩,
  ⟨2655, 2700, 90, 0, 90, 120, 488⟩,
  ⟨2655, 2700, 90, 120, 150, 120, 463⟩,
  ⟨2655, 2700, 330, 360, 450, 360, 425⟩,
  ⟨2655, 2700, 450, 360, 450, 480, 489⟩,
  ⟨2655, 2736, 450, 504, 495, 576, 482⟩,
  ⟨2655, 2700, 570, 600, 630, 600, 467⟩,
  ⟨2655, 2700, 630, 600, 630, 720, 490⟩,
  ⟨2655, 2700, 630, 720, 690, 720, 468⟩,
  ⟨2655, 2700, 750, 720, 810, 720, 469⟩,
  ⟨2655, 2700, 810, 720, 810, 840, 491⟩,
  ⟨2655, 2700, 810, 840, 870, 840, 470⟩,
  ⟨2655, 2700, 1290, 1320, 1350, 1320, 473⟩,
  ⟨2655, 2700, 1350, 1320, 1350, 1440, 492⟩,
  ⟨2655, 2700, 1350, 1440, 1440, 1440, 436⟩,
  ⟨2655, 2760, 1665, 1560, 1710, 1640, 484⟩,
  ⟨2655, 2700, 1710, 1680, 1710, 1800, 493⟩,
  ⟨2655, 2700, 1710, 1800, 1770, 1800, 475⟩,
  ⟨2655, 2700, 1830, 1800, 1890, 1800, 476⟩,
  ⟨2655, 2700, 1890, 1800, 1890, 1920, 494⟩,
  ⟨2655, 2664, 1890, 1896, 1935, 1944, 485⟩,
  ⟨2655, 2664, 2385, 2376, 2430, 2424, 486⟩,
  ⟨2655, 2700, 2430, 2400, 2430, 2520, 495⟩,
  ⟨2655, 2700, 2430, 2520, 2490, 2520, 479⟩,
  ⟨2655, 2700, 2550, 2520, 2610, 2520, 480⟩,
  ⟨2655, 2700, 2610, 2520, 2610, 2640, 496⟩,
  ⟨2655, 2760, 2610, 2680, 2655, 2760, 487⟩,
  ⟨2664, 2700, 144, 120, 216, 180, 464⟩,
  ⟨2664, 2700, 216, 180, 216, 240, 497⟩,
  ⟨2664, 2700, 216, 240, 264, 240, 457⟩,
  ⟨2664, 2700, 1104, 1080, 1224, 1200, 458⟩,
  ⟨2664, 2736, 1224, 1176, 1224, 1296, 498⟩,
  ⟨2664, 2700, 1224, 1260, 1296, 1320, 472⟩,
  ⟨2664, 2700, 1896, 1920, 1944, 1920, 485⟩,
  ⟨2664, 2700, 1944, 1920, 1944, 1980, 499⟩,
  ⟨2664, 2736, 1944, 2016, 2064, 2016, 442⟩,
  ⟨2664, 2736, 2256, 2304, 2376, 2304, 445⟩,
  ⟨2664, 2700, 2376, 2340, 2376, 2400, 500⟩,
  ⟨2664, 2700, 2376, 2400, 2424, 2400, 486⟩,
  ⟨2700, 2790, 0, 0, 0, 60, 501⟩,
  ⟨2700, 2790, 0, 60, 120, 60, 488⟩,
  ⟨2700, 2736, 120, 96, 120, 144, 502⟩,
  ⟨2700, 2736, 120, 144, 180, 144, 464⟩,
  ⟨2700, 2736, 180, 144, 240, 216, 497⟩,
  ⟨2700, 2745, 240, 210, 240, 270, 503⟩,
  ⟨2700, 2745, 240, 270, 360, 270, 465⟩,
  ⟨2700, 2745, 360, 270, 360, 390, 504⟩,
  ⟨2700, 2790, 360, 420, 480, 540, 489⟩,
  ⟨2700, 2736, 540, 576, 600, 576, 466⟩,
  ⟨2700, 2736, 600, 576, 600, 624, 505⟩,
  ⟨2700, 2745, 600, 630, 720, 630, 490⟩,
  ⟨2700, 2745, 720, 630, 720, 690, 506⟩,
  ⟨2700, 2790, 720, 660, 720, 720, 507⟩,
  ⟨2700, 2790, 720, 720, 720, 780, 508⟩,
  ⟨2700, 2745, 720, 750, 720, 810, 509⟩,
  ⟨2700, 2745, 720, 810, 840, 810, 491⟩,
  ⟨2700, 2736, 840, 816, 840, 864, 510⟩,
  ⟨2700, 2736, 840, 864, 900, 864, 471⟩,
  ⟨2700, 2736, 900, 864, 1080, 1056, 483⟩,
  ⟨2700, 2745, 1080, 1050, 1080, 1170, 511⟩,
  ⟨2700, 2745, 1080, 1170, 1200, 1170, 458⟩,
  ⟨2700, 2736, 1260, 1296, 1320, 1296, 472⟩,
  ⟨2700, 2736, 1320, 1296, 1320, 1344, 512⟩,
  ⟨2700, 2790, 1320, 1380, 1440, 1380, 492⟩,
  ⟨2700, 2790, 1440, 1380, 1440, 1440, 513⟩,
  ⟨2700, 2745, 1440, 1440, 1440, 1530, 514⟩,
  ⟨2700, 2745, 1440, 1530, 1560, 1530, 455⟩,
  ⟨2700, 2790, 1680, 1620, 1800, 1740, 493⟩,
  ⟨2700, 2790, 1800, 1740, 1800, 1860, 515⟩,
  ⟨2700, 2745, 1800, 1830, 1800, 1890, 516⟩,
  ⟨2700, 2745, 1800, 1890, 1920, 1890, 494⟩,
  ⟨2700, 2745, 1920, 1890, 1920, 1950, 517⟩,
  ⟨2700, 2736, 1920, 1944, 1980, 2016, 499⟩,
  ⟨2700, 2736, 2340, 2304, 2400, 2376, 500⟩,
  ⟨2700, 2745, 2400, 2370, 2400, 2430, 518⟩,
  ⟨2700, 2745, 2400, 2430, 2520, 2430, 495⟩,
  ⟨2700, 2745, 2520, 2430, 2520, 2550, 519⟩,
  ⟨2700, 2790, 2520, 2580, 2520, 2700, 520⟩,
  ⟨2700, 2790, 2520, 2700, 2640, 2700, 496⟩,
  ⟨2700, 2745, 2760, 2790, 2880, 2790, 456⟩,
  ⟨2700, 2745, 2880, 2790, 2880, 2880, 521⟩,
  ⟨2736, 2790, 96, 60, 144, 90, 502⟩,
  ⟨2736, 2790, 144, 90, 144, 180, 522⟩,
  ⟨2736, 2790, 144, 180, 216, 180, 497⟩,
  ⟨2736, 2790, 504, 540, 576, 540, 482⟩,
  ⟨2736, 2760, 576, 560, 576, 600, 523⟩,
  ⟨2736, 2745, 576, 585, 624, 630, 505⟩,
  ⟨2736, 2745, 816, 810, 864, 855, 510⟩,
  ⟨2736, 2760, 864, 840, 864, 880, 524⟩,
  ⟨2736, 2790, 864, 900, 1056, 1020, 483⟩,
  ⟨2736, 2745, 1176, 1170, 1296, 1290, 498⟩,
  ⟨2736, 2790, 1296, 1260, 1296, 1350, 525⟩,
  ⟨2736, 2790, 1296, 1350, 1344, 1380, 512⟩,
  ⟨2736, 2790, 1944, 1980, 2016, 1980, 499⟩
]

private def trapTable_chunk_10 : List TrapSpec := [
  ⟨2736, 2790, 2016, 1980, 2016, 2070, 526⟩,
  ⟨2736, 2880, 2016, 2160, 2160, 2160, 443⟩,
  ⟨2736, 2880, 2160, 2160, 2304, 2160, 444⟩,
  ⟨2736, 2790, 2304, 2250, 2304, 2340, 527⟩,
  ⟨2736, 2790, 2304, 2340, 2376, 2340, 500⟩,
  ⟨2745, 2790, 210, 180, 270, 180, 503⟩,
  ⟨2745, 2790, 270, 180, 270, 300, 528⟩,
  ⟨2745, 2835, 270, 330, 390, 450, 504⟩,
  ⟨2745, 2760, 585, 600, 630, 600, 505⟩,
  ⟨2745, 2760, 630, 600, 630, 640, 529⟩,
  ⟨2745, 2790, 630, 660, 690, 660, 506⟩,
  ⟨2745, 2790, 750, 780, 810, 780, 509⟩,
  ⟨2745, 2760, 810, 800, 810, 840, 530⟩,
  ⟨2745, 2760, 810, 840, 855, 840, 510⟩,
  ⟨2745, 2835, 1050, 990, 1170, 1110, 511⟩,
  ⟨2745, 2790, 1170, 1140, 1170, 1260, 531⟩,
  ⟨2745, 2790, 1170, 1260, 1290, 1260, 498⟩,
  ⟨2745, 2880, 1440, 1440, 1530, 1440, 514⟩,
  ⟨2745, 2760, 1530, 1520, 1530, 1560, 532⟩,
  ⟨2745, 2760, 1530, 1560, 1575, 1560, 474⟩,
  ⟨2745, 2790, 1830, 1860, 1890, 1860, 516⟩,
  ⟨2745, 2790, 1890, 1860, 1890, 1980, 533⟩,
  ⟨2745, 2790, 1890, 1980, 1950, 1980, 517⟩,
  ⟨2745, 2790, 2370, 2340, 2430, 2340, 518⟩,
  ⟨2745, 2790, 2430, 2340, 2430, 2460, 534⟩,
  ⟨2745, 2835, 2430, 2490, 2550, 2610, 519⟩,
  ⟨2745, 2760, 2745, 2760, 2790, 2760, 481⟩,
  ⟨2745, 2760, 2790, 2760, 2790, 2800, 535⟩,
  ⟨2745, 2880, 2790, 2880, 2880, 2880, 521⟩,
  ⟨2760, 2790, 560, 540, 600, 540, 523⟩,
  ⟨2760, 2790, 600, 540, 600, 630, 536⟩,
  ⟨2760, 2790, 600, 630, 640, 660, 529⟩,
  ⟨2760, 2790, 800, 780, 840, 810, 530⟩,
  ⟨2760, 2790, 840, 810, 840, 900, 537⟩,
  ⟨2760, 2790, 840, 900, 880, 900, 524⟩,
  ⟨2760, 2880, 1520, 1440, 1560, 1440, 532⟩,
  ⟨2760, 2790, 1560, 1530, 1560, 1620, 538⟩,
  ⟨2760, 2790, 1560, 1620, 1640, 1620, 484⟩,
  ⟨2760, 2790, 2680, 2700, 2760, 2700, 487⟩,
  ⟨2760, 2790, 2760, 2700, 2760, 2790, 539⟩,
  ⟨2760, 2880, 2760, 2880, 2800, 2880, 535⟩,
  ⟨2790, 2880, 0, 0, 60, 0, 501⟩,
  ⟨2790, 2808, 60, 48, 60, 72, 540⟩,
  ⟨2790, 2808, 60, 72, 90, 72, 502⟩,
  ⟨2790, 2808, 90, 72, 180, 144, 522⟩,
  ⟨2790, 2835, 180, 90, 180, 210, 541⟩,
  ⟨2790, 2880, 180, 240, 300, 360, 528⟩,
  ⟨2790, 2835, 420, 450, 540, 450, 489⟩,
  ⟨2790, 2835, 540, 450, 540, 510, 542⟩,
  ⟨2790, 2880, 540, 480, 540, 600, 543⟩,
  ⟨2790, 2808, 540, 552, 630, 648, 536⟩,
  ⟨2790, 2808, 630, 648, 660, 648, 529⟩,
  ⟨2790, 2808, 660, 648, 660, 672, 544⟩,
  ⟨2790, 2880, 660, 720, 720, 720, 507⟩,
  ⟨2790, 2880, 720, 720, 780, 720, 508⟩,
  ⟨2790, 2808, 780, 768, 780, 792, 545⟩,
  ⟨2790, 2808, 780, 792, 810, 792, 530⟩,
  ⟨2790, 2808, 810, 792, 900, 912, 537⟩,
  ⟨2790, 2835, 900, 930, 900, 990, 546⟩,
  ⟨2790, 2835, 900, 990, 1020, 990, 483⟩,
  ⟨2790, 2880, 1140, 1080, 1260, 1200, 531⟩,
  ⟨2790, 2835, 1260, 1230, 1260, 1350, 547⟩,
  ⟨2790, 2808, 1260, 1296, 1350, 1368, 525⟩,
  ⟨2790, 2808, 1350, 1368, 1380, 1368, 512⟩,
  ⟨2790, 2808, 1380, 1368, 1380, 1392, 548⟩,
  ⟨2790, 2880, 1380, 1440, 1440, 1440, 513⟩,
  ⟨2790, 2880, 1530, 1440, 1620, 1560, 538⟩,
  ⟨2790, 2835, 1620, 1590, 1620, 1710, 549⟩,
  ⟨2790, 2835, 1620, 1710, 1740, 1710, 493⟩,
  ⟨2790, 2835, 1740, 1710, 1860, 1830, 515⟩,
  ⟨2790, 2880, 1860, 1800, 1860, 1920, 550⟩,
  ⟨2790, 2880, 1860, 1920, 1980, 1920, 533⟩,
  ⟨2790, 2880, 1980, 1920, 1980, 2040, 551⟩,
  ⟨2790, 2880, 1980, 2040, 1980, 2160, 552⟩,
  ⟨2790, 2880, 1980, 2160, 2070, 2160, 526⟩,
  ⟨2790, 2880, 2250, 2160, 2340, 2160, 527⟩,
  ⟨2790, 2880, 2340, 2160, 2340, 2280, 553⟩,
  ⟨2790, 2880, 2340, 2280, 2340, 2400, 554⟩,
  ⟨2790, 2880, 2340, 2400, 2460, 2520, 534⟩,
  ⟨2790, 2835, 2580, 2610, 2700, 2610, 520⟩,
  ⟨2790, 2835, 2700, 2610, 2700, 2730, 555⟩,
  ⟨2790, 2880, 2700, 2760, 2700, 2880, 556⟩,
  ⟨2790, 2880, 2700, 2880, 2790, 2880, 539⟩,
  ⟨2808, 2880, 48, 0, 72, 0, 540⟩,
  ⟨2808, 2835, 72, 45, 72, 90, 557⟩,
  ⟨2808, 2835, 72, 90, 144, 90, 522⟩,
  ⟨2808, 2880, 552, 600, 648, 600, 536⟩,
  ⟨2808, 2880, 648, 600, 648, 720, 558⟩,
  ⟨2808, 2880, 648, 720, 672, 720, 544⟩,
  ⟨2808, 2880, 768, 720, 792, 720, 545⟩,
  ⟨2808, 2880, 792, 720, 792, 840, 559⟩,
  ⟨2808, 2880, 792, 840, 912, 960, 537⟩,
  ⟨2808, 2835, 1296, 1350, 1368, 1350, 525⟩,
  ⟨2808, 2835, 1368, 1350, 1368, 1395, 560⟩,
  ⟨2808, 2880, 1368, 1440, 1392, 1440, 548⟩,
  ⟨2835, 2880, 45, 0, 90, 0, 557⟩,
  ⟨2835, 2880, 90, 0, 90, 120, 561⟩,
  ⟨2835, 2925, 90, 150, 210, 270, 541⟩,
  ⟨2835, 2880, 330, 360, 450, 360, 504⟩,
  ⟨2835, 2880, 450, 360, 450, 480, 562⟩,
  ⟨2835, 2880, 450, 480, 510, 480, 542⟩,
  ⟨2835, 2880, 930, 960, 990, 960, 546⟩,
  ⟨2835, 2880, 990, 960, 990, 1080, 563⟩,
  ⟨2835, 2880, 990, 1080, 1110, 1080, 511⟩,
  ⟨2835, 2925, 1230, 1170, 1350, 1290, 547⟩,
  ⟨2835, 2880, 1350, 1320, 1350, 1440, 564⟩,
  ⟨2835, 2880, 1350, 1440, 1395, 1440, 560⟩,
  ⟨2835, 2925, 1590, 1530, 1710, 1650, 549⟩,
  ⟨2835, 2880, 1710, 1680, 1710, 1800, 565⟩,
  ⟨2835, 2880, 1710, 1800, 1830, 1800, 515⟩,
  ⟨2835, 2880, 2490, 2520, 2610, 2520, 519⟩,
  ⟨2835, 2880, 2610, 2520, 2610, 2640, 566⟩,
  ⟨2835, 2925, 2610, 2670, 2730, 2790, 555⟩,
  ⟨2880, 3015, 0, 0, 0, 90, 567⟩,
  ⟨2880, 2952, 0, 48, 0, 72, 568⟩,
  ⟨2880, 2970, 0, 90, 0, 180, 569⟩,
  ⟨2880, 2970, 0, 180, 120, 180, 561⟩,
  ⟨2880, 2925, 240, 270, 360, 270, 528⟩,
  ⟨2880, 2925, 360, 270, 360, 390, 570⟩,
  ⟨2880, 2970, 360, 420, 480, 420, 562⟩
]

private def trapTable_chunk_11 : List TrapSpec := [
  ⟨2880, 2970, 480, 420, 480, 540, 571⟩,
  ⟨2880, 2970, 480, 540, 600, 540, 543⟩,
  ⟨2880, 2925, 600, 570, 600, 630, 572⟩,
  ⟨2880, 2925, 600, 630, 720, 630, 558⟩,
  ⟨2880, 2925, 720, 630, 720, 675, 573⟩,
  ⟨2880, 2952, 720, 648, 720, 792, 574⟩,
  ⟨2880, 2970, 720, 810, 720, 900, 575⟩,
  ⟨2880, 2970, 720, 900, 840, 900, 559⟩,
  ⟨2880, 2970, 840, 900, 960, 900, 537⟩,
  ⟨2880, 2970, 960, 900, 960, 1020, 576⟩,
  ⟨2880, 2970, 960, 1020, 1080, 1020, 563⟩,
  ⟨2880, 2925, 1080, 1050, 1080, 1170, 577⟩,
  ⟨2880, 2925, 1080, 1170, 1200, 1170, 531⟩,
  ⟨2880, 2970, 1320, 1260, 1440, 1260, 564⟩,
  ⟨2880, 2970, 1440, 1260, 1440, 1350, 578⟩,
  ⟨2880, 3000, 1440, 1320, 1440, 1360, 579⟩,
  ⟨2880, 3015, 1440, 1350, 1440, 1440, 580⟩,
  ⟨2880, 2952, 1440, 1440, 1440, 1512, 581⟩,
  ⟨2880, 2925, 1440, 1485, 1440, 1530, 582⟩,
  ⟨2880, 2925, 1440, 1530, 1560, 1530, 538⟩,
  ⟨2880, 2970, 1680, 1620, 1800, 1740, 565⟩,
  ⟨2880, 2925, 1800, 1770, 1800, 1890, 583⟩,
  ⟨2880, 2925, 1800, 1890, 1920, 1890, 550⟩,
  ⟨2880, 2925, 1920, 1890, 1920, 1950, 584⟩,
  ⟨2880, 2952, 1920, 1968, 2040, 2088, 551⟩,
  ⟨2880, 2952, 2040, 2088, 2160, 2088, 552⟩,
  ⟨2880, 2952, 2160, 2088, 2160, 2112, 585⟩,
  ⟨2880, 2970, 2160, 2100, 2160, 2220, 586⟩,
  ⟨2880, 2952, 2160, 2208, 2160, 2232, 587⟩,
  ⟨2880, 2952, 2160, 2232, 2280, 2232, 553⟩,
  ⟨2880, 2952, 2280, 2232, 2400, 2352, 554⟩,
  ⟨2880, 2925, 2400, 2370, 2400, 2430, 588⟩,
  ⟨2880, 2925, 2400, 2430, 2520, 2430, 534⟩,
  ⟨2880, 2925, 2520, 2430, 2520, 2550, 589⟩,
  ⟨2880, 2970, 2520, 2580, 2640, 2700, 566⟩,
  ⟨2880, 2925, 2760, 2790, 2880, 2790, 556⟩,
  ⟨2880, 2925, 2880, 2790, 2880, 2835, 590⟩,
  ⟨2880, 2952, 2880, 2808, 2880, 2832, 591⟩,
  ⟨2880, 2970, 2880, 2820, 2880, 2880, 592⟩,
  ⟨2925, 2970, 150, 180, 270, 180, 541⟩,
  ⟨2925, 2970, 270, 180, 270, 300, 593⟩,
  ⟨2925, 2970, 270, 300, 390, 420, 570⟩,
  ⟨2925, 2970, 570, 540, 630, 540, 572⟩,
  ⟨2925, 2952, 630, 576, 630, 648, 594⟩,
  ⟨2925, 2952, 630, 648, 675, 648, 573⟩,
  ⟨2925, 2970, 1050, 1020, 1170, 1140, 577⟩,
  ⟨2925, 2970, 1170, 1140, 1170, 1260, 595⟩,
  ⟨2925, 2970, 1170, 1260, 1290, 1260, 547⟩,
  ⟨2925, 2952, 1485, 1512, 1530, 1512, 582⟩,
  ⟨2925, 2952, 1530, 1512, 1530, 1584, 596⟩,
  ⟨2925, 2970, 1530, 1620, 1650, 1620, 549⟩,
  ⟨2925, 3015, 1770, 1710, 1890, 1830, 583⟩,
  ⟨2925, 2970, 1890, 1860, 1890, 1980, 597⟩,
  ⟨2925, 2970, 1890, 1980, 1950, 1980, 584⟩,
  ⟨2925, 2970, 2370, 2340, 2430, 2340, 588⟩,
  ⟨2925, 2970, 2430, 2340, 2430, 2460, 598⟩,
  ⟨2925, 3015, 2430, 2490, 2550, 2610, 589⟩,
  ⟨2925, 2970, 2670, 2700, 2790, 2700, 555⟩,
  ⟨2925, 2952, 2790, 2736, 2790, 2808, 599⟩,
  ⟨2925, 2952, 2790, 2808, 2835, 2808, 590⟩,
  ⟨2952, 2970, 48, 60, 72, 60, 568⟩,
  ⟨2952, 2970, 72, 60, 72, 90, 600⟩,
  ⟨2952, 2970, 576, 540, 648, 630, 594⟩,
  ⟨2952, 3024, 648, 576, 648, 696, 601⟩,
  ⟨2952, 3024, 648, 696, 792, 864, 574⟩,
  ⟨2952, 3060, 1440, 1440, 1512, 1440, 581⟩,
  ⟨2952, 3024, 1512, 1464, 1512, 1584, 602⟩,
  ⟨2952, 2970, 1512, 1530, 1584, 1620, 596⟩,
  ⟨2952, 2970, 1968, 1980, 2088, 2070, 551⟩,
  ⟨2952, 2970, 2088, 2070, 2088, 2100, 603⟩,
  ⟨2952, 2970, 2088, 2100, 2112, 2100, 585⟩,
  ⟨2952, 2970, 2208, 2220, 2232, 2220, 587⟩,
  ⟨2952, 2970, 2232, 2220, 2232, 2250, 604⟩,
  ⟨2952, 2970, 2232, 2250, 2352, 2340, 554⟩,
  ⟨2952, 2970, 2736, 2700, 2808, 2790, 599⟩,
  ⟨2952, 2970, 2808, 2790, 2808, 2820, 605⟩,
  ⟨2952, 2970, 2808, 2820, 2832, 2820, 591⟩,
  ⟨2970, 3000, 60, 80, 90, 120, 600⟩,
  ⟨2970, 3000, 90, 120, 180, 120, 569⟩,
  ⟨2970, 3000, 180, 120, 180, 200, 606⟩,
  ⟨2970, 3060, 180, 240, 180, 360, 607⟩,
  ⟨2970, 3060, 180, 360, 300, 360, 593⟩,
  ⟨2970, 3060, 300, 360, 420, 360, 570⟩,
  ⟨2970, 3015, 420, 390, 420, 450, 608⟩,
  ⟨2970, 3015, 420, 450, 540, 450, 571⟩,
  ⟨2970, 3015, 540, 450, 540, 510, 609⟩,
  ⟨2970, 3024, 540, 504, 540, 576, 610⟩,
  ⟨2970, 3024, 540, 576, 630, 576, 594⟩,
  ⟨2970, 3024, 810, 864, 900, 864, 575⟩,
  ⟨2970, 3024, 900, 864, 900, 936, 611⟩,
  ⟨2970, 3015, 900, 930, 900, 990, 612⟩,
  ⟨2970, 3015, 900, 990, 1020, 990, 576⟩,
  ⟨2970, 3015, 1020, 990, 1020, 1050, 613⟩,
  ⟨2970, 3060, 1020, 1080, 1140, 1080, 577⟩,
  ⟨2970, 3060, 1140, 1080, 1260, 1080, 595⟩,
  ⟨2970, 3060, 1260, 1080, 1260, 1200, 614⟩,
  ⟨2970, 3000, 1260, 1240, 1260, 1320, 615⟩,
  ⟨2970, 3000, 1260, 1320, 1350, 1320, 578⟩,
  ⟨2970, 3024, 1530, 1584, 1620, 1584, 596⟩,
  ⟨2970, 3015, 1620, 1590, 1620, 1710, 616⟩,
  ⟨2970, 3015, 1620, 1710, 1740, 1710, 565⟩,
  ⟨2970, 3024, 1860, 1824, 1980, 2016, 597⟩,
  ⟨2970, 3000, 1980, 2000, 1980, 2040, 617⟩,
  ⟨2970, 3000, 1980, 2040, 2070, 2040, 551⟩,
  ⟨2970, 3000, 2070, 2040, 2100, 2080, 603⟩,
  ⟨2970, 3015, 2100, 2070, 2100, 2130, 618⟩,
  ⟨2970, 3060, 2100, 2160, 2220, 2160, 586⟩,
  ⟨2970, 3015, 2220, 2190, 2220, 2250, 619⟩,
  ⟨2970, 3000, 2220, 2240, 2250, 2280, 604⟩,
  ⟨2970, 3000, 2250, 2280, 2340, 2280, 554⟩,
  ⟨2970, 3000, 2340, 2280, 2340, 2320, 620⟩,
  ⟨2970, 3024, 2340, 2304, 2460, 2496, 598⟩,
  ⟨2970, 3015, 2580, 2610, 2700, 2610, 566⟩,
  ⟨2970, 3015, 2700, 2610, 2700, 2730, 621⟩,
  ⟨2970, 3024, 2700, 2736, 2790, 2736, 599⟩,
  ⟨2970, 3024, 2790, 2736, 2820, 2784, 605⟩,
  ⟨2970, 3060, 2820, 2760, 2820, 2880, 622⟩,
  ⟨2970, 3060, 2820, 2880, 2880, 2880, 592⟩,
  ⟨3000, 3015, 80, 90, 120, 90, 600⟩,
  ⟨3000, 3015, 120, 90, 120, 135, 623⟩
]

private def trapTable_chunk_12 : List TrapSpec := [
  ⟨3000, 3105, 120, 225, 200, 270, 606⟩,
  ⟨3000, 3105, 1240, 1170, 1320, 1215, 615⟩,
  ⟨3000, 3015, 1320, 1305, 1320, 1350, 624⟩,
  ⟨3000, 3015, 1320, 1350, 1360, 1350, 579⟩,
  ⟨3000, 3024, 2000, 2016, 2040, 2016, 617⟩,
  ⟨3000, 3015, 2040, 2025, 2040, 2070, 625⟩,
  ⟨3000, 3015, 2040, 2070, 2080, 2070, 603⟩,
  ⟨3000, 3015, 2240, 2250, 2280, 2250, 604⟩,
  ⟨3000, 3015, 2280, 2250, 2280, 2295, 626⟩,
  ⟨3000, 3024, 2280, 2304, 2320, 2304, 620⟩,
  ⟨3015, 3060, 0, 0, 90, 0, 567⟩,
  ⟨3015, 3060, 90, 0, 90, 120, 627⟩,
  ⟨3015, 3120, 90, 160, 135, 240, 623⟩,
  ⟨3015, 3060, 390, 360, 450, 360, 628⟩,
  ⟨3015, 3060, 450, 360, 450, 480, 629⟩,
  ⟨3015, 3060, 450, 480, 510, 480, 609⟩,
  ⟨3015, 3060, 930, 960, 990, 960, 612⟩,
  ⟨3015, 3060, 990, 960, 990, 1080, 630⟩,
  ⟨3015, 3060, 990, 1080, 1050, 1080, 613⟩,
  ⟨3015, 3120, 1305, 1200, 1350, 1280, 624⟩,
  ⟨3015, 3060, 1350, 1320, 1350, 1440, 631⟩,
  ⟨3015, 3060, 1350, 1440, 1440, 1440, 580⟩,
  ⟨3015, 3024, 1590, 1584, 1710, 1704, 616⟩,
  ⟨3015, 3060, 1710, 1680, 1710, 1800, 632⟩,
  ⟨3015, 3060, 1710, 1800, 1830, 1800, 583⟩,
  ⟨3015, 3024, 2025, 2016, 2070, 2064, 625⟩,
  ⟨3015, 3060, 2070, 2040, 2070, 2160, 633⟩,
  ⟨3015, 3060, 2070, 2160, 2130, 2160, 618⟩,
  ⟨3015, 3060, 2190, 2160, 2250, 2160, 619⟩,
  ⟨3015, 3060, 2250, 2160, 2250, 2280, 634⟩,
  ⟨3015, 3024, 2250, 2256, 2295, 2304, 626⟩,
  ⟨3015, 3060, 2490, 2520, 2610, 2520, 589⟩,
  ⟨3015, 3060, 2610, 2520, 2610, 2640, 635⟩,
  ⟨3015, 3024, 2610, 2616, 2730, 2736, 621⟩,
  ⟨3024, 3060, 504, 480, 576, 540, 610⟩,
  ⟨3024, 3096, 576, 504, 576, 624, 636⟩,
  ⟨3024, 3150, 576, 660, 696, 780, 601⟩,
  ⟨3024, 3150, 696, 780, 864, 780, 574⟩,
  ⟨3024, 3096, 864, 816, 864, 936, 637⟩,
  ⟨3024, 3060, 864, 900, 936, 960, 611⟩,
  ⟨3024, 3060, 1464, 1440, 1584, 1560, 602⟩,
  ⟨3024, 3096, 1584, 1536, 1584, 1656, 638⟩,
  ⟨3024, 3096, 1584, 1656, 1704, 1656, 616⟩,
  ⟨3024, 3060, 1824, 1800, 2016, 1980, 597⟩,
  ⟨3024, 3060, 2016, 1980, 2016, 2040, 639⟩,
  ⟨3024, 3060, 2016, 2040, 2064, 2040, 625⟩,
  ⟨3024, 3060, 2256, 2280, 2304, 2280, 626⟩,
  ⟨3024, 3060, 2304, 2280, 2304, 2340, 640⟩,
  ⟨3024, 3060, 2304, 2340, 2496, 2520, 598⟩,
  ⟨3024, 3096, 2616, 2664, 2736, 2664, 621⟩,
  ⟨3024, 3060, 2736, 2700, 2736, 2760, 641⟩,
  ⟨3024, 3060, 2736, 2760, 2784, 2760, 605⟩,
  ⟨3060, 3195, 0, 0, 0, 90, 642⟩,
  ⟨3060, 3150, 0, 60, 120, 180, 627⟩,
  ⟨3060, 3105, 240, 270, 360, 270, 607⟩,
  ⟨3060, 3105, 360, 270, 360, 330, 643⟩,
  ⟨3060, 3150, 360, 300, 360, 420, 644⟩,
  ⟨3060, 3105, 360, 390, 360, 450, 645⟩,
  ⟨3060, 3105, 360, 450, 480, 450, 629⟩,
  ⟨3060, 3096, 480, 456, 480, 504, 646⟩,
  ⟨3060, 3096, 480, 504, 540, 504, 647⟩,
  ⟨3060, 3096, 900, 936, 960, 936, 611⟩,
  ⟨3060, 3096, 960, 936, 960, 984, 648⟩,
  ⟨3060, 3105, 960, 990, 1080, 990, 630⟩,
  ⟨3060, 3105, 1080, 990, 1080, 1050, 649⟩,
  ⟨3060, 3150, 1080, 1020, 1080, 1140, 650⟩,
  ⟨3060, 3105, 1080, 1110, 1080, 1170, 651⟩,
  ⟨3060, 3105, 1080, 1170, 1200, 1170, 614⟩,
  ⟨3060, 3150, 1320, 1260, 1440, 1380, 631⟩,
  ⟨3060, 3195, 1440, 1350, 1440, 1440, 652⟩,
  ⟨3060, 3105, 1440, 1440, 1440, 1530, 653⟩,
  ⟨3060, 3105, 1440, 1530, 1560, 1530, 602⟩,
  ⟨3060, 3096, 1680, 1656, 1800, 1776, 632⟩,
  ⟨3060, 3120, 1800, 1760, 1800, 1920, 654⟩,
  ⟨3060, 3120, 1800, 1920, 1980, 1920, 597⟩,
  ⟨3060, 3120, 1980, 1920, 2040, 2000, 639⟩,
  ⟨3060, 3105, 2040, 2010, 2040, 2070, 655⟩,
  ⟨3060, 3105, 2040, 2070, 2160, 2070, 633⟩,
  ⟨3060, 3105, 2160, 2070, 2160, 2130, 656⟩,
  ⟨3060, 3150, 2160, 2100, 2160, 2220, 657⟩,
  ⟨3060, 3105, 2160, 2190, 2160, 2250, 658⟩,
  ⟨3060, 3105, 2160, 2250, 2280, 2250, 659⟩,
  ⟨3060, 3105, 2280, 2250, 2280, 2310, 660⟩,
  ⟨3060, 3120, 2280, 2320, 2340, 2400, 640⟩,
  ⟨3060, 3120, 2340, 2400, 2520, 2400, 598⟩,
  ⟨3060, 3120, 2520, 2400, 2520, 2560, 661⟩,
  ⟨3060, 3096, 2520, 2544, 2640, 2664, 635⟩,
  ⟨3060, 3096, 2700, 2664, 2760, 2736, 641⟩,
  ⟨3060, 3105, 2760, 2730, 2760, 2790, 662⟩,
  ⟨3060, 3105, 2760, 2790, 2880, 2790, 622⟩,
  ⟨3060, 3105, 2880, 2790, 2880, 2880, 663⟩,
  ⟨3096, 3105, 456, 450, 504, 495, 646⟩,
  ⟨3096, 3120, 504, 480, 504, 520, 664⟩,
  ⟨3096, 3150, 504, 540, 624, 660, 636⟩,
  ⟨3096, 3150, 816, 780, 936, 900, 637⟩,
  ⟨3096, 3120, 936, 920, 936, 960, 665⟩,
  ⟨3096, 3105, 936, 945, 984, 990, 648⟩,
  ⟨3096, 3105, 1536, 1530, 1656, 1650, 638⟩,
  ⟨3096, 3150, 1656, 1620, 1656, 1710, 666⟩,
  ⟨3096, 3168, 1656, 1728, 1776, 1728, 632⟩,
  ⟨3096, 3168, 2544, 2592, 2664, 2592, 635⟩,
  ⟨3096, 3150, 2664, 2610, 2664, 2700, 667⟩,
  ⟨3096, 3150, 2664, 2700, 2736, 2700, 641⟩,
  ⟨3105, 3120, 225, 240, 270, 240, 606⟩,
  ⟨3105, 3120, 270, 240, 270, 280, 668⟩,
  ⟨3105, 3150, 270, 300, 330, 300, 643⟩,
  ⟨3105, 3150, 390, 420, 450, 420, 645⟩,
  ⟨3105, 3120, 450, 440, 450, 480, 669⟩,
  ⟨3105, 3120, 450, 480, 495, 480, 670⟩,
  ⟨3105, 3120, 945, 960, 990, 960, 648⟩,
  ⟨3105, 3120, 990, 960, 990, 1000, 671⟩,
  ⟨3105, 3150, 990, 1020, 1050, 1020, 649⟩,
  ⟨3105, 3150, 1110, 1140, 1170, 1140, 651⟩,
  ⟨3105, 3120, 1170, 1160, 1170, 1200, 672⟩,
  ⟨3105, 3120, 1170, 1200, 1215, 1200, 615⟩,
  ⟨3105, 3240, 1440, 1440, 1530, 1440, 653⟩,
  ⟨3105, 3150, 1530, 1500, 1530, 1620, 673⟩,
  ⟨3105, 3150, 1530, 1620, 1650, 1620, 638⟩,
  ⟨3105, 3150, 2010, 1980, 2070, 1980, 655⟩,
  ⟨3105, 3150, 2070, 1980, 2070, 2100, 674⟩
]

private def trapTable_chunk_13 : List TrapSpec := [
  ⟨3105, 3150, 2070, 2100, 2130, 2100, 656⟩,
  ⟨3105, 3150, 2190, 2220, 2250, 2220, 658⟩,
  ⟨3105, 3150, 2250, 2220, 2250, 2340, 675⟩,
  ⟨3105, 3150, 2250, 2340, 2310, 2340, 660⟩,
  ⟨3105, 3150, 2730, 2700, 2790, 2700, 662⟩,
  ⟨3105, 3150, 2790, 2700, 2790, 2820, 676⟩,
  ⟨3105, 3240, 2790, 2880, 2880, 2880, 663⟩,
  ⟨3120, 3150, 160, 180, 240, 180, 623⟩,
  ⟨3120, 3150, 240, 180, 240, 270, 677⟩,
  ⟨3120, 3150, 240, 270, 280, 300, 678⟩,
  ⟨3120, 3150, 440, 420, 480, 450, 679⟩,
  ⟨3120, 3150, 480, 450, 480, 540, 680⟩,
  ⟨3120, 3150, 480, 540, 520, 540, 664⟩,
  ⟨3120, 3150, 920, 900, 960, 900, 665⟩,
  ⟨3120, 3150, 960, 900, 960, 990, 681⟩,
  ⟨3120, 3150, 960, 990, 1000, 1020, 671⟩,
  ⟨3120, 3150, 1160, 1140, 1200, 1170, 672⟩,
  ⟨3120, 3168, 1200, 1152, 1200, 1296, 682⟩,
  ⟨3120, 3150, 1200, 1260, 1280, 1260, 624⟩,
  ⟨3120, 3168, 1760, 1728, 1920, 1872, 654⟩,
  ⟨3120, 3150, 1920, 1890, 1920, 1980, 683⟩,
  ⟨3120, 3150, 1920, 1980, 2000, 1980, 639⟩,
  ⟨3120, 3150, 2320, 2340, 2400, 2340, 640⟩,
  ⟨3120, 3150, 2400, 2340, 2400, 2430, 684⟩,
  ⟨3120, 3168, 2400, 2448, 2560, 2592, 661⟩,
  ⟨3150, 3195, 60, 90, 180, 90, 627⟩,
  ⟨3150, 3195, 180, 90, 180, 210, 685⟩,
  ⟨3150, 3168, 180, 192, 270, 288, 677⟩,
  ⟨3150, 3168, 270, 288, 300, 288, 678⟩,
  ⟨3150, 3168, 300, 288, 300, 312, 686⟩,
  ⟨3150, 3240, 300, 360, 420, 360, 644⟩,
  ⟨3150, 3168, 420, 408, 420, 432, 687⟩,
  ⟨3150, 3168, 420, 432, 450, 432, 679⟩,
  ⟨3150, 3168, 450, 432, 540, 552, 680⟩,
  ⟨3150, 3240, 540, 600, 540, 720, 688⟩,
  ⟨3150, 3240, 540, 720, 660, 720, 636⟩,
  ⟨3150, 3240, 660, 720, 780, 720, 601⟩,
  ⟨3150, 3195, 780, 750, 780, 810, 689⟩,
  ⟨3150, 3195, 780, 810, 900, 810, 637⟩,
  ⟨3150, 3240, 900, 720, 900, 840, 690⟩,
  ⟨3150, 3168, 900, 888, 990, 1008, 681⟩,
  ⟨3150, 3168, 990, 1008, 1020, 1008, 671⟩,
  ⟨3150, 3168, 1020, 1008, 1020, 1032, 691⟩,
  ⟨3150, 3240, 1020, 1080, 1140, 1080, 650⟩,
  ⟨3150, 3168, 1140, 1128, 1140, 1152, 692⟩,
  ⟨3150, 3168, 1140, 1152, 1170, 1152, 672⟩,
  ⟨3150, 3195, 1260, 1350, 1380, 1350, 631⟩,
  ⟨3150, 3240, 1500, 1440, 1620, 1560, 673⟩,
  ⟨3150, 3195, 1620, 1590, 1620, 1710, 693⟩,
  ⟨3150, 3168, 1620, 1656, 1710, 1728, 666⟩,
  ⟨3150, 3240, 1890, 1800, 1980, 1800, 683⟩,
  ⟨3150, 3240, 1980, 1800, 1980, 1920, 694⟩,
  ⟨3150, 3195, 1980, 1950, 1980, 2070, 695⟩,
  ⟨3150, 3195, 1980, 2070, 2100, 2070, 674⟩,
  ⟨3150, 3195, 2100, 2070, 2100, 2130, 696⟩,
  ⟨3150, 3240, 2100, 2160, 2220, 2160, 657⟩,
  ⟨3150, 3195, 2220, 2190, 2220, 2250, 697⟩,
  ⟨3150, 3195, 2220, 2250, 2340, 2250, 675⟩,
  ⟨3150, 3195, 2340, 2250, 2340, 2370, 698⟩,
  ⟨3150, 3240, 2340, 2400, 2340, 2520, 699⟩,
  ⟨3150, 3240, 2340, 2520, 2430, 2520, 684⟩,
  ⟨3150, 3168, 2610, 2592, 2700, 2664, 667⟩,
  ⟨3150, 3195, 2700, 2610, 2700, 2670, 700⟩,
  ⟨3150, 3240, 2700, 2640, 2700, 2760, 701⟩,
  ⟨3150, 3240, 2700, 2760, 2820, 2880, 676⟩,
  ⟨3168, 3240, 192, 240, 288, 240, 677⟩,
  ⟨3168, 3240, 288, 240, 288, 360, 702⟩,
  ⟨3168, 3240, 288, 360, 312, 360, 686⟩,
  ⟨3168, 3240, 408, 360, 432, 360, 687⟩,
  ⟨3168, 3240, 432, 360, 432, 480, 703⟩,
  ⟨3168, 3285, 432, 510, 552, 630, 680⟩,
  ⟨3168, 3285, 888, 810, 1008, 930, 681⟩,
  ⟨3168, 3240, 1008, 960, 1008, 1080, 704⟩,
  ⟨3168, 3240, 1008, 1080, 1032, 1080, 691⟩,
  ⟨3168, 3240, 1128, 1080, 1152, 1080, 692⟩,
  ⟨3168, 3240, 1152, 1080, 1152, 1200, 705⟩,
  ⟨3168, 3195, 1152, 1170, 1296, 1350, 682⟩,
  ⟨3168, 3195, 1656, 1710, 1728, 1710, 666⟩,
  ⟨3168, 3195, 1728, 1710, 1728, 1755, 706⟩,
  ⟨3168, 3240, 1728, 1800, 1872, 1800, 654⟩,
  ⟨3168, 3240, 2448, 2520, 2592, 2520, 661⟩,
  ⟨3168, 3195, 2592, 2565, 2592, 2610, 707⟩,
  ⟨3168, 3195, 2592, 2610, 2664, 2610, 667⟩,
  ⟨3195, 3240, 0, 0, 90, 0, 642⟩,
  ⟨3195, 3240, 90, 0, 90, 120, 708⟩,
  ⟨3195, 3240, 90, 120, 210, 240, 685⟩,
  ⟨3195, 3240, 750, 720, 810, 720, 689⟩,
  ⟨3195, 3330, 1170, 1260, 1350, 1260, 682⟩,
  ⟨3195, 3240, 1350, 1320, 1350, 1440, 709⟩,
  ⟨3195, 3240, 1350, 1440, 1440, 1440, 652⟩,
  ⟨3195, 3285, 1590, 1530, 1710, 1650, 693⟩,
  ⟨3195, 3240, 1710, 1680, 1710, 1800, 710⟩,
  ⟨3195, 3240, 1710, 1800, 1755, 1800, 706⟩,
  ⟨3195, 3312, 1950, 1872, 2070, 1992, 695⟩,
  ⟨3195, 3240, 2070, 2040, 2070, 2160, 711⟩,
  ⟨3195, 3240, 2070, 2160, 2130, 2160, 696⟩,
  ⟨3195, 3240, 2190, 2160, 2250, 2160, 697⟩,
  ⟨3195, 3240, 2250, 2160, 2250, 2280, 712⟩,
  ⟨3195, 3312, 2250, 2328, 2370, 2448, 698⟩,
  ⟨3195, 3240, 2565, 2520, 2610, 2520, 707⟩,
  ⟨3195, 3240, 2610, 2520, 2610, 2640, 713⟩,
  ⟨3195, 3240, 2610, 2640, 2670, 2640, 700⟩,
  ⟨3240, 3375, 0, 0, 0, 90, 714⟩,
  ⟨3240, 3330, 0, 60, 120, 180, 708⟩,
  ⟨3240, 3330, 120, 180, 240, 180, 685⟩,
  ⟨3240, 3285, 240, 210, 240, 270, 715⟩,
  ⟨3240, 3285, 240, 270, 360, 270, 702⟩,
  ⟨3240, 3285, 360, 270, 360, 315, 716⟩,
  ⟨3240, 3312, 360, 288, 360, 432, 717⟩,
  ⟨3240, 3330, 360, 450, 360, 540, 718⟩,
  ⟨3240, 3330, 360, 540, 480, 540, 703⟩,
  ⟨3240, 3285, 600, 630, 720, 630, 688⟩,
  ⟨3240, 3285, 720, 630, 720, 690, 719⟩,
  ⟨3240, 3285, 720, 690, 720, 810, 720⟩,
  ⟨3240, 3285, 720, 810, 840, 810, 721⟩,
  ⟨3240, 3330, 960, 900, 1080, 900, 704⟩,
  ⟨3240, 3330, 1080, 900, 1080, 990, 722⟩,
  ⟨3240, 3312, 1080, 1008, 1080, 1152, 723⟩,
  ⟨3240, 3330, 1080, 1170, 1080, 1260, 724⟩,
  ⟨3240, 3330, 1080, 1260, 1200, 1260, 705⟩
]

private def trapTable_chunk_14 : List TrapSpec := [
  ⟨3240, 3330, 1320, 1260, 1440, 1380, 709⟩,
  ⟨3240, 3375, 1440, 1350, 1440, 1440, 725⟩,
  ⟨3240, 3285, 1440, 1440, 1440, 1530, 726⟩,
  ⟨3240, 3285, 1440, 1530, 1560, 1530, 673⟩,
  ⟨3240, 3312, 1680, 1632, 1680, 1728, 727⟩,
  ⟨3240, 3312, 1680, 1728, 1800, 1728, 710⟩,
  ⟨3240, 3312, 1800, 1728, 1800, 1872, 728⟩,
  ⟨3240, 3312, 1800, 1872, 1920, 1872, 694⟩,
  ⟨3240, 3330, 2040, 1980, 2160, 1980, 711⟩,
  ⟨3240, 3330, 2160, 1980, 2160, 2100, 729⟩,
  ⟨3240, 3456, 2160, 2016, 2160, 2304, 730⟩,
  ⟨3240, 3330, 2160, 2220, 2160, 2340, 731⟩,
  ⟨3240, 3330, 2160, 2340, 2280, 2340, 712⟩,
  ⟨3240, 3312, 2400, 2448, 2520, 2448, 699⟩,
  ⟨3240, 3312, 2520, 2448, 2520, 2592, 732⟩,
  ⟨3240, 3312, 2520, 2592, 2640, 2592, 713⟩,
  ⟨3240, 3312, 2640, 2592, 2640, 2688, 733⟩,
  ⟨3240, 3285, 2640, 2670, 2760, 2790, 701⟩,
  ⟨3240, 3285, 2760, 2790, 2880, 2790, 676⟩,
  ⟨3240, 3285, 2880, 2790, 2880, 2880, 734⟩,
  ⟨3285, 3330, 210, 180, 270, 180, 715⟩,
  ⟨3285, 3312, 270, 216, 270, 288, 735⟩,
  ⟨3285, 3312, 270, 288, 315, 288, 716⟩,
  ⟨3285, 3330, 510, 540, 630, 540, 680⟩,
  ⟨3285, 3330, 630, 540, 630, 660, 736⟩,
  ⟨3285, 3330, 630, 660, 690, 660, 719⟩,
  ⟨3285, 3330, 690, 660, 810, 780, 720⟩,
  ⟨3285, 3330, 810, 780, 810, 900, 737⟩,
  ⟨3285, 3330, 810, 900, 930, 900, 681⟩,
  ⟨3285, 3420, 1440, 1440, 1530, 1440, 726⟩,
  ⟨3285, 3330, 1530, 1500, 1530, 1620, 738⟩,
  ⟨3285, 3330, 1530, 1620, 1650, 1620, 693⟩,
  ⟨3285, 3330, 2670, 2700, 2790, 2700, 701⟩,
  ⟨3285, 3330, 2790, 2700, 2790, 2820, 739⟩,
  ⟨3285, 3420, 2790, 2880, 2880, 2880, 734⟩,
  ⟨3312, 3330, 216, 180, 288, 270, 735⟩,
  ⟨3312, 3384, 288, 216, 288, 336, 740⟩,
  ⟨3312, 3360, 288, 320, 432, 480, 717⟩,
  ⟨3312, 3360, 1008, 960, 1152, 1120, 723⟩,
  ⟨3312, 3384, 1152, 1104, 1152, 1224, 741⟩,
  ⟨3312, 3330, 1632, 1620, 1728, 1710, 727⟩,
  ⟨3312, 3360, 1728, 1680, 1728, 1760, 742⟩,
  ⟨3312, 3420, 1728, 1800, 1872, 1800, 728⟩,
  ⟨3312, 3360, 1872, 1840, 1872, 1920, 743⟩,
  ⟨3312, 3330, 1872, 1890, 1992, 1980, 695⟩,
  ⟨3312, 3330, 2328, 2340, 2448, 2430, 698⟩,
  ⟨3312, 3360, 2448, 2400, 2448, 2480, 744⟩,
  ⟨3312, 3420, 2448, 2520, 2592, 2520, 732⟩,
  ⟨3312, 3360, 2592, 2560, 2592, 2640, 745⟩,
  ⟨3312, 3330, 2592, 2610, 2688, 2700, 733⟩,
  ⟨3330, 3375, 60, 90, 180, 90, 708⟩,
  ⟨3330, 3375, 180, 90, 180, 150, 746⟩,
  ⟨3330, 3384, 180, 144, 180, 216, 747⟩,
  ⟨3330, 3384, 180, 216, 270, 216, 735⟩,
  ⟨3330, 3360, 450, 480, 540, 480, 718⟩,
  ⟨3330, 3360, 540, 480, 540, 560, 748⟩,
  ⟨3330, 3375, 540, 570, 540, 630, 749⟩,
  ⟨3330, 3375, 540, 630, 660, 630, 736⟩,
  ⟨3330, 3375, 660, 630, 660, 690, 750⟩,
  ⟨3330, 3420, 660, 720, 780, 720, 720⟩,
  ⟨3330, 3420, 780, 720, 900, 720, 737⟩,
  ⟨3330, 3420, 900, 720, 900, 840, 751⟩,
  ⟨3330, 3360, 900, 880, 900, 960, 752⟩,
  ⟨3330, 3360, 900, 960, 990, 960, 722⟩,
  ⟨3330, 3384, 1170, 1224, 1260, 1224, 724⟩,
  ⟨3330, 3384, 1260, 1224, 1260, 1296, 753⟩,
  ⟨3330, 3375, 1260, 1290, 1260, 1350, 754⟩,
  ⟨3330, 3375, 1260, 1350, 1380, 1350, 709⟩,
  ⟨3330, 3420, 1500, 1440, 1620, 1560, 738⟩,
  ⟨3330, 3360, 1620, 1600, 1620, 1680, 755⟩,
  ⟨3330, 3360, 1620, 1680, 1710, 1680, 727⟩,
  ⟨3330, 3360, 1890, 1920, 1980, 1920, 695⟩,
  ⟨3330, 3360, 1980, 1920, 1980, 1960, 756⟩,
  ⟨3330, 3384, 1980, 1944, 2100, 2064, 729⟩,
  ⟨3330, 3384, 2220, 2256, 2340, 2376, 731⟩,
  ⟨3330, 3360, 2340, 2360, 2340, 2400, 757⟩,
  ⟨3330, 3360, 2340, 2400, 2430, 2400, 698⟩,
  ⟨3330, 3360, 2610, 2640, 2700, 2640, 733⟩,
  ⟨3330, 3360, 2700, 2640, 2700, 2680, 758⟩,
  ⟨3330, 3384, 2700, 2664, 2700, 2736, 759⟩,
  ⟨3330, 3420, 2700, 2760, 2820, 2880, 739⟩,
  ⟨3360, 3420, 320, 360, 480, 360, 717⟩,
  ⟨3360, 3420, 480, 360, 480, 540, 760⟩,
  ⟨3360, 3420, 480, 540, 560, 600, 748⟩,
  ⟨3360, 3465, 880, 810, 960, 855, 752⟩,
  ⟨3360, 3384, 960, 936, 960, 1008, 761⟩,
  ⟨3360, 3420, 960, 1080, 1120, 1080, 723⟩,
  ⟨3360, 3465, 1600, 1530, 1680, 1575, 755⟩,
  ⟨3360, 3420, 1680, 1620, 1680, 1800, 762⟩,
  ⟨3360, 3420, 1680, 1800, 1760, 1800, 742⟩,
  ⟨3360, 3420, 1840, 1800, 1920, 1800, 743⟩,
  ⟨3360, 3384, 1920, 1872, 1920, 1944, 763⟩,
  ⟨3360, 3384, 1920, 1944, 1960, 1944, 756⟩,
  ⟨3360, 3384, 2360, 2376, 2400, 2376, 757⟩,
  ⟨3360, 3384, 2400, 2376, 2400, 2448, 764⟩,
  ⟨3360, 3420, 2400, 2520, 2480, 2520, 744⟩,
  ⟨3360, 3420, 2560, 2520, 2640, 2520, 745⟩,
  ⟨3360, 3384, 2640, 2592, 2640, 2664, 765⟩,
  ⟨3360, 3384, 2640, 2664, 2680, 2664, 758⟩,
  ⟨3375, 3420, 0, 0, 90, 0, 714⟩,
  ⟨3375, 3420, 90, 0, 90, 120, 766⟩,
  ⟨3375, 3420, 90, 120, 150, 120, 746⟩,
  ⟨3375, 3420, 570, 600, 630, 600, 749⟩,
  ⟨3375, 3420, 630, 600, 630, 720, 767⟩,
  ⟨3375, 3420, 630, 720, 690, 720, 750⟩,
  ⟨3375, 3420, 1290, 1320, 1350, 1320, 754⟩,
  ⟨3375, 3420, 1350, 1320, 1350, 1440, 768⟩,
  ⟨3375, 3420, 1350, 1440, 1440, 1440, 725⟩,
  ⟨3384, 3420, 144, 120, 216, 180, 747⟩,
  ⟨3384, 3456, 216, 144, 216, 264, 769⟩,
  ⟨3384, 3420, 216, 240, 336, 360, 740⟩,
  ⟨3384, 3456, 936, 864, 936, 984, 770⟩,
  ⟨3384, 3420, 936, 960, 1008, 1080, 761⟩,
  ⟨3384, 3420, 1104, 1080, 1224, 1200, 741⟩,
  ⟨3384, 3456, 1224, 1176, 1224, 1296, 771⟩,
  ⟨3384, 3420, 1224, 1260, 1296, 1320, 753⟩,
  ⟨3384, 3420, 1872, 1800, 1944, 1920, 763⟩,
  ⟨3384, 3456, 1944, 1896, 1944, 2016, 772⟩,
  ⟨3384, 3456, 1944, 2016, 2064, 2016, 729⟩,
  ⟨3384, 3456, 2256, 2304, 2376, 2304, 731⟩
]

private def trapTable_chunk_15 : List TrapSpec := [
  ⟨3384, 3456, 2376, 2304, 2376, 2424, 773⟩,
  ⟨3384, 3420, 2376, 2400, 2448, 2520, 764⟩,
  ⟨3384, 3420, 2592, 2520, 2664, 2640, 765⟩,
  ⟨3384, 3465, 2664, 2610, 2664, 2745, 774⟩,
  ⟨3384, 3465, 2664, 2745, 2736, 2790, 759⟩,
  ⟨3420, 3510, 0, 0, 0, 60, 775⟩,
  ⟨3420, 3510, 0, 60, 120, 60, 766⟩,
  ⟨3420, 3456, 120, 96, 120, 144, 776⟩,
  ⟨3420, 3456, 120, 144, 180, 144, 747⟩,
  ⟨3420, 3465, 240, 270, 360, 270, 740⟩,
  ⟨3420, 3465, 360, 270, 360, 390, 777⟩,
  ⟨3420, 3456, 360, 384, 540, 576, 760⟩,
  ⟨3420, 3456, 540, 576, 600, 576, 748⟩,
  ⟨3420, 3456, 600, 576, 600, 624, 778⟩,
  ⟨3420, 3465, 600, 630, 720, 630, 767⟩,
  ⟨3420, 3465, 720, 630, 720, 690, 779⟩,
  ⟨3420, 3510, 720, 660, 720, 780, 780⟩,
  ⟨3420, 3465, 720, 750, 720, 810, 781⟩,
  ⟨3420, 3465, 720, 810, 840, 810, 751⟩,
  ⟨3420, 3510, 960, 1020, 1080, 1020, 761⟩,
  ⟨3420, 3465, 1080, 1050, 1080, 1170, 782⟩,
  ⟨3420, 3465, 1080, 1170, 1200, 1170, 741⟩,
  ⟨3420, 3456, 1260, 1296, 1320, 1296, 753⟩,
  ⟨3420, 3456, 1320, 1296, 1320, 1344, 783⟩,
  ⟨3420, 3510, 1320, 1380, 1440, 1380, 768⟩,
  ⟨3420, 3510, 1440, 1380, 1440, 1440, 784⟩,
  ⟨3420, 3465, 1440, 1440, 1440, 1530, 785⟩,
  ⟨3420, 3465, 1440, 1530, 1560, 1530, 738⟩,
  ⟨3420, 3480, 1620, 1560, 1800, 1680, 762⟩,
  ⟨3420, 3510, 1800, 1620, 1800, 1740, 786⟩,
  ⟨3420, 3465, 1800, 1770, 1800, 1890, 787⟩,
  ⟨3420, 3465, 1800, 1890, 1920, 1890, 763⟩,
  ⟨3420, 3465, 2400, 2430, 2520, 2430, 764⟩,
  ⟨3420, 3465, 2520, 2430, 2520, 2490, 788⟩,
  ⟨3420, 3510, 2520, 2460, 2520, 2580, 789⟩,
  ⟨3420, 3465, 2520, 2550, 2520, 2610, 790⟩,
  ⟨3420, 3465, 2520, 2610, 2640, 2610, 765⟩,
  ⟨3420, 3465, 2760, 2790, 2880, 2790, 739⟩,
  ⟨3420, 3465, 2880, 2790, 2880, 2880, 791⟩,
  ⟨3456, 3510, 96, 60, 144, 90, 776⟩,
  ⟨3456, 3510, 144, 90, 144, 180, 792⟩,
  ⟨3456, 3465, 144, 150, 264, 270, 769⟩,
  ⟨3456, 3510, 384, 420, 576, 540, 760⟩,
  ⟨3456, 3480, 576, 560, 576, 600, 793⟩,
  ⟨3456, 3465, 576, 585, 624, 630, 778⟩,
  ⟨3456, 3480, 864, 840, 864, 880, 794⟩,
  ⟨3456, 3510, 864, 900, 984, 1020, 770⟩,
  ⟨3456, 3465, 1176, 1170, 1296, 1290, 771⟩,
  ⟨3456, 3510, 1296, 1260, 1296, 1350, 795⟩,
  ⟨3456, 3510, 1296, 1350, 1344, 1380, 783⟩,
  ⟨3456, 3465, 1896, 1890, 2016, 2010, 772⟩,
  ⟨3456, 3510, 2016, 1980, 2016, 2070, 796⟩,
  ⟨3456, 3600, 2016, 2160, 2304, 2160, 730⟩,
  ⟨3456, 3510, 2304, 2250, 2304, 2340, 797⟩,
  ⟨3456, 3465, 2304, 2310, 2424, 2430, 773⟩,
  ⟨3465, 3510, 150, 180, 270, 180, 769⟩,
  ⟨3465, 3510, 270, 180, 270, 300, 798⟩,
  ⟨3465, 3555, 270, 330, 390, 450, 777⟩,
  ⟨3465, 3480, 585, 600, 630, 600, 778⟩,
  ⟨3465, 3480, 630, 600, 630, 640, 799⟩,
  ⟨3465, 3510, 630, 660, 690, 660, 779⟩,
  ⟨3465, 3510, 750, 780, 810, 780, 781⟩,
  ⟨3465, 3480, 810, 800, 810, 840, 800⟩,
  ⟨3465, 3480, 810, 840, 855, 840, 752⟩,
  ⟨3465, 3555, 1050, 990, 1170, 1110, 782⟩,
  ⟨3465, 3510, 1170, 1140, 1170, 1260, 801⟩,
  ⟨3465, 3510, 1170, 1260, 1290, 1260, 771⟩,
  ⟨3465, 3600, 1440, 1440, 1530, 1440, 785⟩,
  ⟨3465, 3480, 1530, 1520, 1530, 1560, 802⟩,
  ⟨3465, 3480, 1530, 1560, 1575, 1560, 755⟩,
  ⟨3465, 3555, 1770, 1710, 1890, 1830, 787⟩,
  ⟨3465, 3510, 1890, 1860, 1890, 1980, 803⟩,
  ⟨3465, 3510, 1890, 1980, 2010, 1980, 772⟩,
  ⟨3465, 3510, 2310, 2340, 2430, 2340, 773⟩,
  ⟨3465, 3510, 2430, 2340, 2430, 2460, 804⟩,
  ⟨3465, 3510, 2430, 2460, 2490, 2460, 788⟩,
  ⟨3465, 3510, 2550, 2580, 2610, 2580, 790⟩,
  ⟨3465, 3510, 2610, 2580, 2610, 2700, 805⟩,
  ⟨3465, 3480, 2610, 2640, 2745, 2760, 774⟩,
  ⟨3465, 3480, 2745, 2760, 2790, 2760, 759⟩,
  ⟨3465, 3480, 2790, 2760, 2790, 2800, 806⟩,
  ⟨3465, 3600, 2790, 2880, 2880, 2880, 791⟩,
  ⟨3480, 3510, 560, 540, 600, 540, 793⟩,
  ⟨3480, 3510, 600, 540, 600, 630, 807⟩,
  ⟨3480, 3510, 600, 630, 640, 660, 799⟩,
  ⟨3480, 3510, 800, 780, 840, 810, 800⟩,
  ⟨3480, 3510, 840, 810, 840, 900, 808⟩,
  ⟨3480, 3510, 840, 900, 880, 900, 794⟩,
  ⟨3480, 3600, 1520, 1440, 1560, 1440, 802⟩,
  ⟨3480, 3510, 1560, 1530, 1560, 1620, 809⟩,
  ⟨3480, 3510, 1560, 1620, 1680, 1620, 762⟩,
  ⟨3480, 3510, 2640, 2700, 2760, 2700, 774⟩,
  ⟨3480, 3510, 2760, 2700, 2760, 2790, 810⟩,
  ⟨3480, 3600, 2760, 2880, 2800, 2880, 806⟩,
  ⟨3510, 3600, 0, 0, 60, 0, 775⟩,
  ⟨3510, 3528, 60, 48, 60, 72, 811⟩,
  ⟨3510, 3528, 60, 72, 90, 72, 776⟩,
  ⟨3510, 3528, 90, 72, 180, 144, 792⟩,
  ⟨3510, 3555, 180, 90, 180, 210, 812⟩,
  ⟨3510, 3600, 180, 240, 300, 360, 813⟩,
  ⟨3510, 3555, 420, 450, 540, 450, 760⟩,
  ⟨3510, 3555, 540, 450, 540, 510, 814⟩,
  ⟨3510, 3528, 540, 528, 630, 648, 807⟩,
  ⟨3510, 3528, 630, 648, 660, 648, 799⟩,
  ⟨3510, 3528, 660, 648, 660, 672, 815⟩,
  ⟨3510, 3600, 660, 720, 780, 720, 780⟩,
  ⟨3510, 3528, 780, 768, 780, 792, 816⟩,
  ⟨3510, 3528, 780, 792, 810, 792, 800⟩,
  ⟨3510, 3528, 810, 792, 900, 912, 808⟩,
  ⟨3510, 3555, 900, 930, 900, 990, 817⟩,
  ⟨3510, 3555, 900, 990, 1020, 990, 770⟩,
  ⟨3510, 3600, 1140, 1080, 1260, 1200, 801⟩,
  ⟨3510, 3555, 1260, 1230, 1260, 1350, 818⟩,
  ⟨3510, 3528, 1260, 1296, 1350, 1368, 795⟩,
  ⟨3510, 3528, 1350, 1368, 1380, 1368, 783⟩,
  ⟨3510, 3528, 1380, 1368, 1380, 1392, 819⟩,
  ⟨3510, 3600, 1380, 1440, 1440, 1440, 784⟩,
  ⟨3510, 3600, 1530, 1440, 1620, 1440, 809⟩,
  ⟨3510, 3555, 1620, 1530, 1620, 1710, 820⟩,
  ⟨3510, 3555, 1620, 1710, 1740, 1710, 786⟩
]

private def trapTable_chunk_16 : List TrapSpec := [
  ⟨3510, 3600, 1860, 1800, 1860, 1920, 821⟩,
  ⟨3510, 3600, 1860, 1920, 1980, 1920, 803⟩,
  ⟨3510, 3600, 1980, 1920, 1980, 2160, 822⟩,
  ⟨3510, 3600, 1980, 2160, 2070, 2160, 796⟩,
  ⟨3510, 3600, 2250, 2160, 2340, 2160, 797⟩,
  ⟨3510, 3600, 2340, 2160, 2340, 2400, 823⟩,
  ⟨3510, 3600, 2340, 2400, 2460, 2400, 804⟩,
  ⟨3510, 3600, 2460, 2400, 2460, 2520, 824⟩,
  ⟨3510, 3600, 2460, 2520, 2580, 2520, 789⟩,
  ⟨3510, 3555, 2580, 2550, 2580, 2610, 825⟩,
  ⟨3510, 3555, 2580, 2610, 2700, 2610, 805⟩,
  ⟨3510, 3555, 2700, 2610, 2700, 2790, 826⟩,
  ⟨3510, 3600, 2700, 2880, 2790, 2880, 810⟩,
  ⟨3528, 3600, 48, 0, 72, 0, 811⟩,
  ⟨3528, 3555, 72, 45, 72, 90, 827⟩,
  ⟨3528, 3555, 72, 90, 144, 90, 792⟩,
  ⟨3528, 3600, 528, 480, 648, 600, 807⟩,
  ⟨3528, 3600, 648, 600, 648, 720, 828⟩,
  ⟨3528, 3600, 648, 720, 672, 720, 815⟩,
  ⟨3528, 3600, 768, 720, 792, 720, 816⟩,
  ⟨3528, 3600, 792, 720, 792, 840, 829⟩,
  ⟨3528, 3600, 792, 840, 912, 960, 808⟩,
  ⟨3528, 3555, 1296, 1350, 1368, 1350, 795⟩,
  ⟨3528, 3555, 1368, 1350, 1368, 1395, 830⟩,
  ⟨3528, 3600, 1368, 1440, 1392, 1440, 819⟩,
  ⟨3555, 3600, 45, 0, 90, 0, 827⟩,
  ⟨3555, 3600, 90, 0, 90, 120, 831⟩,
  ⟨3555, 3645, 90, 150, 210, 270, 812⟩,
  ⟨3555, 3600, 330, 360, 450, 360, 777⟩,
  ⟨3555, 3600, 450, 360, 450, 480, 832⟩,
  ⟨3555, 3600, 450, 480, 510, 480, 814⟩,
  ⟨3555, 3600, 930, 960, 990, 960, 817⟩,
  ⟨3555, 3600, 990, 960, 990, 1080, 833⟩,
  ⟨3555, 3600, 990, 1080, 1110, 1080, 782⟩,
  ⟨3555, 3645, 1230, 1170, 1350, 1290, 818⟩,
  ⟨3555, 3600, 1350, 1320, 1350, 1440, 834⟩,
  ⟨3555, 3600, 1350, 1440, 1395, 1440, 830⟩,
  ⟨3555, 3600, 1530, 1440, 1710, 1680, 820⟩,
  ⟨3555, 3600, 1710, 1680, 1710, 1800, 835⟩,
  ⟨3555, 3600, 1710, 1800, 1830, 1800, 787⟩,
  ⟨3555, 3600, 2550, 2520, 2610, 2520, 825⟩,
  ⟨3555, 3600, 2610, 2520, 2610, 2640, 836⟩,
  ⟨3555, 3600, 2610, 2640, 2790, 2880, 826⟩,
  ⟨3600, 3720, 0, 0, 0, 120, 837⟩,
  ⟨3600, 3690, 0, 90, 0, 180, 838⟩,
  ⟨3600, 3690, 0, 180, 120, 180, 831⟩,
  ⟨3600, 3645, 240, 270, 360, 270, 813⟩,
  ⟨3600, 3645, 360, 270, 360, 390, 839⟩,
  ⟨3600, 3690, 360, 420, 480, 420, 832⟩,
  ⟨3600, 3690, 480, 420, 480, 540, 840⟩,
  ⟨3600, 3690, 480, 540, 600, 540, 807⟩,
  ⟨3600, 3690, 600, 540, 720, 540, 828⟩,
  ⟨3600, 3690, 720, 540, 720, 630, 841⟩,
  ⟨3600, 3744, 720, 576, 720, 864, 842⟩,
  ⟨3600, 3690, 720, 810, 720, 900, 843⟩,
  ⟨3600, 3690, 720, 900, 840, 900, 829⟩,
  ⟨3600, 3690, 840, 900, 960, 900, 808⟩,
  ⟨3600, 3690, 960, 900, 1080, 1020, 844⟩,
  ⟨3600, 3645, 1080, 1050, 1080, 1170, 845⟩,
  ⟨3600, 3645, 1080, 1170, 1200, 1170, 801⟩,
  ⟨3600, 3690, 1320, 1260, 1440, 1260, 834⟩,
  ⟨3600, 3690, 1440, 1260, 1440, 1350, 846⟩,
  ⟨3600, 3720, 1440, 1320, 1440, 1440, 847⟩,
  ⟨3600, 3744, 1440, 1440, 1440, 1584, 848⟩,
  ⟨3600, 3690, 1440, 1530, 1440, 1620, 849⟩,
  ⟨3600, 3690, 1440, 1620, 1680, 1620, 820⟩,
  ⟨3600, 3690, 1680, 1620, 1800, 1740, 835⟩,
  ⟨3600, 3645, 1800, 1770, 1800, 1890, 850⟩,
  ⟨3600, 3645, 1800, 1890, 1920, 1890, 821⟩,
  ⟨3600, 3645, 1920, 1890, 1920, 1950, 851⟩,
  ⟨3600, 3690, 1920, 1980, 2160, 2070, 822⟩,
  ⟨3600, 3720, 2160, 2040, 2160, 2280, 852⟩,
  ⟨3600, 3690, 2160, 2250, 2400, 2340, 823⟩,
  ⟨3600, 3645, 2400, 2370, 2400, 2430, 853⟩,
  ⟨3600, 3645, 2400, 2430, 2520, 2430, 824⟩,
  ⟨3600, 3645, 2520, 2430, 2520, 2490, 854⟩,
  ⟨3600, 3690, 2520, 2460, 2520, 2580, 855⟩,
  ⟨3600, 3690, 2520, 2580, 2640, 2700, 836⟩,
  ⟨3600, 3690, 2640, 2700, 2880, 2700, 826⟩,
  ⟨3600, 3690, 2880, 2700, 2880, 2790, 856⟩,
  ⟨3600, 3744, 2880, 2736, 2880, 2880, 857⟩,
  ⟨3645, 3690, 150, 180, 270, 180, 812⟩,
  ⟨3645, 3690, 270, 180, 270, 300, 858⟩,
  ⟨3645, 3690, 270, 300, 390, 420, 839⟩,
  ⟨3645, 3735, 1050, 990, 1170, 1110, 845⟩,
  ⟨3645, 3690, 1170, 1140, 1170, 1260, 859⟩,
  ⟨3645, 3690, 1170, 1260, 1290, 1260, 818⟩,
  ⟨3645, 3735, 1770, 1710, 1890, 1830, 850⟩,
  ⟨3645, 3690, 1890, 1860, 1890, 1980, 860⟩,
  ⟨3645, 3690, 1890, 1980, 1950, 1980, 851⟩,
  ⟨3645, 3690, 2370, 2340, 2430, 2340, 853⟩,
  ⟨3645, 3690, 2430, 2340, 2430, 2460, 861⟩,
  ⟨3645, 3690, 2430, 2460, 2490, 2460, 854⟩,
  ⟨3690, 3720, 90, 120, 180, 120, 838⟩,
  ⟨3690, 3720, 180, 120, 180, 200, 862⟩,
  ⟨3690, 3780, 180, 240, 180, 360, 863⟩,
  ⟨3690, 3780, 180, 360, 300, 360, 858⟩,
  ⟨3690, 3780, 300, 360, 420, 360, 839⟩,
  ⟨3690, 3735, 420, 390, 420, 450, 864⟩,
  ⟨3690, 3735, 420, 450, 540, 450, 840⟩,
  ⟨3690, 3735, 540, 450, 540, 510, 865⟩,
  ⟨3690, 3744, 540, 504, 540, 576, 866⟩,
  ⟨3690, 3744, 540, 576, 630, 576, 841⟩,
  ⟨3690, 3780, 810, 900, 900, 960, 843⟩,
  ⟨3690, 3735, 900, 930, 900, 990, 867⟩,
  ⟨3690, 3735, 900, 990, 1020, 990, 844⟩,
  ⟨3690, 3780, 1140, 1080, 1260, 1080, 859⟩,
  ⟨3690, 3780, 1260, 1080, 1260, 1200, 868⟩,
  ⟨3690, 3720, 1260, 1240, 1260, 1320, 869⟩,
  ⟨3690, 3720, 1260, 1320, 1350, 1320, 846⟩,
  ⟨3690, 3744, 1530, 1584, 1620, 1584, 849⟩,
  ⟨3690, 3735, 1620, 1590, 1620, 1710, 870⟩,
  ⟨3690, 3735, 1620, 1710, 1740, 1710, 835⟩,
  ⟨3690, 3744, 1860, 1824, 1980, 2016, 860⟩,
  ⟨3690, 3720, 1980, 2000, 1980, 2040, 871⟩,
  ⟨3690, 3720, 1980, 2040, 2070, 2040, 822⟩,
  ⟨3690, 3720, 2250, 2280, 2340, 2280, 823⟩,
  ⟨3690, 3720, 2340, 2280, 2340, 2320, 872⟩,
  ⟨3690, 3744, 2340, 2304, 2460, 2424, 861⟩,
  ⟨3690, 3780, 2460, 2400, 2460, 2520, 873⟩
]

private def trapTable_chunk_17 : List TrapSpec := [
  ⟨3690, 3735, 2460, 2490, 2580, 2610, 855⟩,
  ⟨3690, 3735, 2580, 2610, 2700, 2610, 836⟩,
  ⟨3690, 3735, 2700, 2610, 2700, 2730, 874⟩,
  ⟨3690, 3744, 2700, 2736, 2790, 2736, 856⟩,
  ⟨3720, 3780, 0, 0, 120, 0, 837⟩,
  ⟨3720, 3780, 120, 0, 120, 180, 875⟩,
  ⟨3720, 3825, 120, 225, 200, 270, 862⟩,
  ⟨3720, 3825, 1240, 1170, 1320, 1215, 869⟩,
  ⟨3720, 3780, 1320, 1260, 1320, 1440, 876⟩,
  ⟨3720, 3780, 1320, 1440, 1440, 1440, 847⟩,
  ⟨3720, 3744, 2000, 2016, 2040, 2016, 871⟩,
  ⟨3720, 3744, 2040, 2016, 2040, 2088, 877⟩,
  ⟨3720, 3780, 2040, 2160, 2280, 2160, 852⟩,
  ⟨3720, 3744, 2280, 2232, 2280, 2304, 878⟩,
  ⟨3720, 3744, 2280, 2304, 2320, 2304, 872⟩,
  ⟨3735, 3780, 390, 360, 450, 360, 864⟩,
  ⟨3735, 3780, 450, 360, 450, 480, 879⟩,
  ⟨3735, 3780, 450, 480, 510, 480, 865⟩,
  ⟨3735, 3780, 930, 960, 990, 960, 867⟩,
  ⟨3735, 3780, 990, 960, 990, 1080, 880⟩,
  ⟨3735, 3780, 990, 1080, 1110, 1080, 845⟩,
  ⟨3735, 3744, 1590, 1584, 1710, 1704, 870⟩,
  ⟨3735, 3780, 1710, 1680, 1710, 1800, 881⟩,
  ⟨3735, 3780, 1710, 1800, 1830, 1800, 850⟩,
  ⟨3735, 3780, 2490, 2520, 2610, 2520, 855⟩,
  ⟨3735, 3780, 2610, 2520, 2610, 2640, 882⟩,
  ⟨3735, 3744, 2610, 2616, 2730, 2736, 874⟩,
  ⟨3744, 3780, 504, 480, 576, 540, 866⟩,
  ⟨3744, 3816, 576, 504, 576, 624, 883⟩,
  ⟨3744, 3960, 576, 720, 864, 720, 842⟩,
  ⟨3744, 3816, 864, 816, 864, 936, 884⟩,
  ⟨3744, 3780, 1440, 1440, 1584, 1560, 848⟩,
  ⟨3744, 3816, 1584, 1536, 1584, 1656, 885⟩,
  ⟨3744, 3816, 1584, 1656, 1704, 1656, 870⟩,
  ⟨3744, 3780, 1824, 1800, 2016, 1980, 860⟩,
  ⟨3744, 3825, 2016, 1935, 2016, 2070, 886⟩,
  ⟨3744, 3780, 2016, 2040, 2088, 2160, 877⟩,
  ⟨3744, 3780, 2232, 2160, 2304, 2280, 878⟩,
  ⟨3744, 3816, 2304, 2256, 2304, 2376, 887⟩,
  ⟨3744, 3816, 2304, 2376, 2424, 2376, 861⟩,
  ⟨3744, 3816, 2616, 2664, 2736, 2664, 874⟩,
  ⟨3744, 3816, 2736, 2664, 2736, 2784, 888⟩,
  ⟨3744, 3780, 2736, 2760, 2880, 2880, 857⟩,
  ⟨3780, 3840, 0, 0, 180, 240, 875⟩,
  ⟨3780, 3825, 240, 270, 360, 270, 863⟩,
  ⟨3780, 3825, 360, 270, 360, 330, 889⟩,
  ⟨3780, 3870, 360, 300, 360, 420, 890⟩,
  ⟨3780, 3825, 360, 390, 360, 450, 891⟩,
  ⟨3780, 3825, 360, 450, 480, 450, 879⟩,
  ⟨3780, 3816, 480, 456, 480, 504, 892⟩,
  ⟨3780, 3816, 480, 504, 540, 504, 866⟩,
  ⟨3780, 3816, 900, 936, 960, 936, 843⟩,
  ⟨3780, 3816, 960, 936, 960, 984, 893⟩,
  ⟨3780, 3825, 960, 990, 1080, 990, 880⟩,
  ⟨3780, 3825, 1080, 990, 1080, 1050, 894⟩,
  ⟨3780, 3825, 1080, 1050, 1080, 1170, 895⟩,
  ⟨3780, 3825, 1080, 1170, 1200, 1170, 896⟩,
  ⟨3780, 3816, 1260, 1224, 1440, 1440, 876⟩,
  ⟨3780, 3825, 1440, 1440, 1440, 1530, 897⟩,
  ⟨3780, 3825, 1440, 1530, 1560, 1530, 848⟩,
  ⟨3780, 3816, 1680, 1656, 1800, 1776, 881⟩,
  ⟨3780, 3840, 1800, 1760, 1800, 1920, 898⟩,
  ⟨3780, 3840, 1800, 1920, 1980, 1920, 860⟩,
  ⟨3780, 3825, 2040, 2070, 2160, 2070, 877⟩,
  ⟨3780, 3825, 2160, 2070, 2160, 2250, 899⟩,
  ⟨3780, 3825, 2160, 2250, 2280, 2250, 878⟩,
  ⟨3780, 3816, 2400, 2376, 2520, 2448, 873⟩,
  ⟨3780, 3840, 2520, 2400, 2520, 2560, 900⟩,
  ⟨3780, 3816, 2520, 2544, 2640, 2664, 882⟩,
  ⟨3780, 3825, 2760, 2790, 2880, 2790, 857⟩,
  ⟨3780, 3825, 2880, 2790, 2880, 2880, 901⟩,
  ⟨3816, 3825, 456, 450, 504, 495, 892⟩,
  ⟨3816, 3840, 504, 480, 504, 520, 902⟩,
  ⟨3816, 3870, 504, 540, 624, 660, 883⟩,
  ⟨3816, 3870, 816, 780, 936, 900, 884⟩,
  ⟨3816, 3840, 936, 920, 936, 960, 903⟩,
  ⟨3816, 3825, 936, 945, 984, 990, 893⟩,
  ⟨3816, 3840, 1224, 1200, 1224, 1240, 904⟩,
  ⟨3816, 3870, 1224, 1260, 1440, 1440, 876⟩,
  ⟨3816, 3825, 1536, 1530, 1656, 1650, 885⟩,
  ⟨3816, 3870, 1656, 1620, 1656, 1710, 905⟩,
  ⟨3816, 3888, 1656, 1728, 1776, 1728, 881⟩,
  ⟨3816, 3825, 2256, 2250, 2376, 2370, 887⟩,
  ⟨3816, 3840, 2376, 2360, 2376, 2400, 906⟩,
  ⟨3816, 3840, 2376, 2400, 2448, 2400, 873⟩,
  ⟨3816, 3888, 2544, 2592, 2664, 2592, 882⟩,
  ⟨3816, 3870, 2664, 2610, 2664, 2700, 907⟩,
  ⟨3816, 3825, 2664, 2670, 2784, 2790, 888⟩,
  ⟨3825, 3840, 225, 240, 270, 240, 862⟩,
  ⟨3825, 3840, 270, 240, 270, 280, 908⟩,
  ⟨3825, 3870, 270, 300, 330, 300, 909⟩,
  ⟨3825, 3870, 390, 420, 450, 420, 891⟩,
  ⟨3825, 3840, 450, 440, 450, 480, 910⟩,
  ⟨3825, 3840, 450, 480, 495, 480, 892⟩,
  ⟨3825, 3840, 945, 960, 990, 960, 893⟩,
  ⟨3825, 3840, 990, 960, 990, 1000, 911⟩,
  ⟨3825, 3870, 990, 1020, 1050, 1020, 894⟩,
  ⟨3825, 3870, 1050, 1020, 1170, 1140, 895⟩,
  ⟨3825, 3840, 1170, 1160, 1170, 1200, 912⟩,
  ⟨3825, 3840, 1170, 1200, 1215, 1200, 913⟩,
  ⟨3825, 3960, 1440, 1440, 1530, 1440, 897⟩,
  ⟨3825, 3870, 1530, 1500, 1530, 1620, 914⟩,
  ⟨3825, 3870, 1530, 1620, 1650, 1620, 885⟩,
  ⟨3825, 3840, 1935, 1920, 2070, 2040, 886⟩,
  ⟨3825, 3870, 2070, 1980, 2070, 2100, 915⟩,
  ⟨3825, 3960, 2070, 2160, 2250, 2160, 899⟩,
  ⟨3825, 3870, 2250, 2220, 2250, 2340, 916⟩,
  ⟨3825, 3870, 2250, 2340, 2370, 2340, 887⟩,
  ⟨3825, 3870, 2670, 2700, 2790, 2700, 888⟩,
  ⟨3825, 3870, 2790, 2700, 2790, 2820, 917⟩,
  ⟨3825, 3960, 2790, 2880, 2880, 2880, 901⟩,
  ⟨3840, 3960, 0, 0, 240, 0, 875⟩,
  ⟨3840, 3888, 240, 144, 240, 288, 918⟩,
  ⟨3840, 3870, 240, 270, 280, 300, 908⟩,
  ⟨3840, 3870, 440, 420, 480, 450, 910⟩,
  ⟨3840, 3870, 480, 450, 480, 540, 919⟩,
  ⟨3840, 3870, 480, 540, 520, 540, 902⟩,
  ⟨3840, 3870, 920, 900, 960, 900, 903⟩,
  ⟨3840, 3870, 960, 900, 960, 990, 920⟩,
  ⟨3840, 3870, 960, 990, 1000, 1020, 911⟩
]

private def trapTable_chunk_18 : List TrapSpec := [
  ⟨3840, 3960, 1160, 1080, 1200, 1080, 921⟩,
  ⟨3840, 3870, 1200, 1170, 1200, 1260, 922⟩,
  ⟨3840, 3870, 1200, 1260, 1240, 1260, 904⟩,
  ⟨3840, 3888, 1760, 1728, 1920, 1872, 898⟩,
  ⟨3840, 3870, 1920, 1890, 1920, 1980, 923⟩,
  ⟨3840, 3870, 1920, 1980, 2040, 1980, 886⟩,
  ⟨3840, 3870, 2360, 2340, 2400, 2340, 906⟩,
  ⟨3840, 3870, 2400, 2340, 2400, 2430, 924⟩,
  ⟨3840, 3888, 2400, 2448, 2560, 2592, 900⟩,
  ⟨3870, 3888, 270, 288, 300, 288, 908⟩,
  ⟨3870, 3888, 300, 288, 300, 312, 925⟩,
  ⟨3870, 3960, 300, 360, 420, 360, 926⟩,
  ⟨3870, 3888, 420, 408, 420, 432, 927⟩,
  ⟨3870, 3888, 420, 432, 450, 432, 910⟩,
  ⟨3870, 3888, 450, 432, 540, 552, 919⟩,
  ⟨3870, 3960, 540, 600, 540, 720, 928⟩,
  ⟨3870, 3960, 540, 720, 660, 720, 883⟩,
  ⟨3870, 3960, 780, 720, 900, 720, 884⟩,
  ⟨3870, 3960, 900, 720, 900, 840, 929⟩,
  ⟨3870, 3888, 900, 888, 990, 1008, 920⟩,
  ⟨3870, 3888, 990, 1008, 1020, 1008, 911⟩,
  ⟨3870, 3888, 1020, 1008, 1020, 1032, 930⟩,
  ⟨3870, 3960, 1020, 1080, 1140, 1080, 895⟩,
  ⟨3870, 3888, 1170, 1152, 1260, 1272, 922⟩,
  ⟨3870, 3960, 1260, 1320, 1260, 1440, 931⟩,
  ⟨3870, 3960, 1260, 1440, 1440, 1440, 876⟩,
  ⟨3870, 3960, 1500, 1440, 1620, 1560, 914⟩,
  ⟨3870, 3915, 1620, 1590, 1620, 1710, 932⟩,
  ⟨3870, 3888, 1620, 1656, 1710, 1728, 905⟩,
  ⟨3870, 3960, 1890, 1800, 1980, 1800, 923⟩,
  ⟨3870, 3960, 1980, 1800, 1980, 2160, 933⟩,
  ⟨3870, 3960, 1980, 2160, 2100, 2160, 915⟩,
  ⟨3870, 3960, 2220, 2160, 2340, 2160, 916⟩,
  ⟨3870, 3960, 2340, 2160, 2340, 2280, 934⟩,
  ⟨3870, 3960, 2340, 2280, 2340, 2520, 935⟩,
  ⟨3870, 3960, 2340, 2520, 2430, 2520, 924⟩,
  ⟨3870, 3888, 2610, 2592, 2700, 2664, 907⟩,
  ⟨3870, 3915, 2700, 2610, 2700, 2730, 936⟩,
  ⟨3870, 3960, 2700, 2760, 2820, 2880, 917⟩,
  ⟨3888, 3960, 144, 0, 288, 240, 918⟩,
  ⟨3888, 3960, 288, 240, 288, 360, 937⟩,
  ⟨3888, 3960, 288, 360, 312, 360, 925⟩,
  ⟨3888, 3960, 408, 360, 432, 360, 927⟩,
  ⟨3888, 3960, 432, 360, 432, 480, 938⟩,
  ⟨3888, 4005, 432, 510, 552, 630, 919⟩,
  ⟨3888, 4005, 888, 810, 1008, 930, 920⟩,
  ⟨3888, 3960, 1008, 960, 1008, 1080, 939⟩,
  ⟨3888, 3960, 1008, 1080, 1032, 1080, 930⟩,
  ⟨3888, 3960, 1152, 1080, 1152, 1200, 940⟩,
  ⟨3888, 4050, 1152, 1260, 1272, 1380, 922⟩,
  ⟨3888, 3915, 1656, 1710, 1728, 1710, 905⟩,
  ⟨3888, 3915, 1728, 1710, 1728, 1755, 941⟩,
  ⟨3888, 3960, 1728, 1800, 1872, 1800, 898⟩,
  ⟨3888, 3960, 2448, 2520, 2592, 2520, 900⟩,
  ⟨3888, 3915, 2592, 2565, 2592, 2610, 942⟩,
  ⟨3888, 3915, 2592, 2610, 2664, 2610, 907⟩,
  ⟨3915, 4005, 1590, 1530, 1710, 1650, 932⟩,
  ⟨3915, 3960, 1710, 1680, 1710, 1800, 943⟩,
  ⟨3915, 3960, 1710, 1800, 1755, 1800, 941⟩,
  ⟨3915, 3960, 2565, 2520, 2610, 2520, 942⟩,
  ⟨3915, 3960, 2610, 2520, 2610, 2640, 944⟩,
  ⟨3915, 4005, 2610, 2670, 2730, 2790, 936⟩,
  ⟨3960, 4095, 0, 0, 0, 90, 945⟩,
  ⟨3960, 4050, 0, 60, 240, 180, 918⟩,
  ⟨3960, 4050, 240, 180, 360, 180, 937⟩,
  ⟨3960, 4050, 360, 180, 360, 270, 946⟩,
  ⟨3960, 4080, 360, 240, 360, 480, 947⟩,
  ⟨3960, 4050, 360, 450, 360, 540, 948⟩,
  ⟨3960, 4050, 360, 540, 480, 540, 938⟩,
  ⟨3960, 4005, 600, 630, 720, 630, 928⟩,
  ⟨3960, 4005, 720, 630, 720, 750, 949⟩,
  ⟨3960, 4005, 720, 750, 720, 810, 950⟩,
  ⟨3960, 4005, 720, 810, 840, 810, 929⟩,
  ⟨3960, 4050, 960, 900, 1080, 900, 939⟩,
  ⟨3960, 4050, 1080, 900, 1080, 990, 951⟩,
  ⟨3960, 4080, 1080, 960, 1080, 1200, 952⟩,
  ⟨3960, 4050, 1080, 1170, 1080, 1260, 953⟩,
  ⟨3960, 4050, 1080, 1260, 1200, 1260, 940⟩,
  ⟨3960, 4050, 1320, 1380, 1440, 1380, 931⟩,
  ⟨3960, 4095, 1440, 1350, 1440, 1440, 954⟩,
  ⟨3960, 4005, 1440, 1440, 1440, 1530, 955⟩,
  ⟨3960, 4005, 1440, 1530, 1560, 1530, 914⟩,
  ⟨3960, 4050, 1680, 1620, 1800, 1710, 943⟩,
  ⟨3960, 4080, 1800, 1680, 1800, 1920, 956⟩,
  ⟨3960, 4080, 1800, 1920, 2160, 1920, 933⟩,
  ⟨3960, 4080, 2160, 1920, 2160, 2080, 957⟩,
  ⟨3960, 4050, 2160, 2100, 2160, 2220, 958⟩,
  ⟨3960, 4005, 2160, 2190, 2160, 2250, 959⟩,
  ⟨3960, 4005, 2160, 2250, 2280, 2250, 934⟩,
  ⟨3960, 4005, 2280, 2250, 2520, 2475, 935⟩,
  ⟨3960, 4080, 2520, 2400, 2520, 2640, 960⟩,
  ⟨3960, 4050, 2520, 2610, 2640, 2700, 944⟩,
  ⟨3960, 4005, 2760, 2790, 2880, 2790, 917⟩,
  ⟨3960, 4005, 2880, 2790, 2880, 2880, 961⟩,
  ⟨4005, 4050, 510, 540, 630, 540, 919⟩,
  ⟨4005, 4050, 630, 540, 630, 660, 962⟩,
  ⟨4005, 4050, 630, 660, 750, 780, 949⟩,
  ⟨4005, 4050, 750, 780, 810, 780, 950⟩,
  ⟨4005, 4050, 810, 780, 810, 900, 963⟩,
  ⟨4005, 4050, 810, 900, 930, 900, 920⟩,
  ⟨4005, 4140, 1440, 1440, 1530, 1440, 955⟩,
  ⟨4005, 4050, 1530, 1500, 1530, 1620, 964⟩,
  ⟨4005, 4050, 1530, 1620, 1650, 1620, 932⟩,
  ⟨4005, 4050, 2190, 2220, 2250, 2220, 959⟩,
  ⟨4005, 4050, 2250, 2220, 2250, 2340, 965⟩,
  ⟨4005, 4080, 2250, 2400, 2475, 2400, 935⟩,
  ⟨4005, 4050, 2670, 2700, 2790, 2700, 936⟩,
  ⟨4005, 4050, 2790, 2700, 2790, 2820, 966⟩,
  ⟨4005, 4140, 2790, 2880, 2880, 2880, 961⟩,
  ⟨4050, 4095, 60, 90, 180, 90, 918⟩,
  ⟨4050, 4095, 180, 90, 180, 150, 967⟩,
  ⟨4050, 4140, 180, 120, 270, 180, 946⟩,
  ⟨4050, 4080, 450, 480, 540, 480, 948⟩,
  ⟨4050, 4080, 540, 480, 540, 560, 968⟩,
  ⟨4050, 4140, 540, 600, 540, 720, 969⟩,
  ⟨4050, 4140, 540, 720, 660, 720, 962⟩,
  ⟨4050, 4140, 660, 720, 780, 720, 949⟩,
  ⟨4050, 4095, 780, 750, 780, 810, 970⟩,
  ⟨4050, 4095, 780, 810, 900, 810, 963⟩,
  ⟨4050, 4095, 900, 810, 900, 870, 971⟩
]

private def trapTable_chunk_19 : List TrapSpec := [
  ⟨4050, 4080, 900, 880, 900, 960, 972⟩,
  ⟨4050, 4080, 900, 960, 990, 960, 951⟩,
  ⟨4050, 4140, 1170, 1260, 1260, 1320, 953⟩,
  ⟨4050, 4095, 1260, 1290, 1260, 1350, 973⟩,
  ⟨4050, 4095, 1260, 1350, 1380, 1350, 922⟩,
  ⟨4050, 4140, 1500, 1440, 1620, 1560, 964⟩,
  ⟨4050, 4080, 1620, 1600, 1620, 1680, 974⟩,
  ⟨4050, 4080, 1620, 1680, 1710, 1680, 943⟩,
  ⟨4050, 4176, 2100, 2016, 2220, 2136, 958⟩,
  ⟨4050, 4176, 2220, 2136, 2220, 2304, 975⟩,
  ⟨4050, 4080, 2220, 2240, 2340, 2400, 965⟩,
  ⟨4050, 4080, 2610, 2640, 2700, 2640, 944⟩,
  ⟨4050, 4080, 2700, 2640, 2700, 2720, 976⟩,
  ⟨4050, 4140, 2700, 2760, 2820, 2880, 966⟩,
  ⟨4080, 4176, 240, 144, 480, 288, 947⟩,
  ⟨4080, 4176, 480, 288, 480, 576, 977⟩,
  ⟨4080, 4185, 480, 585, 560, 630, 968⟩,
  ⟨4080, 4140, 880, 840, 960, 900, 972⟩,
  ⟨4080, 4176, 960, 864, 960, 1152, 978⟩,
  ⟨4080, 4176, 960, 1152, 1200, 1296, 952⟩,
  ⟨4080, 4185, 1600, 1530, 1680, 1575, 974⟩,
  ⟨4080, 4140, 1680, 1620, 1680, 1800, 979⟩,
  ⟨4080, 4140, 1680, 1800, 1920, 1800, 956⟩,
  ⟨4080, 4140, 1920, 1800, 1920, 1980, 980⟩,
  ⟨4080, 4176, 1920, 2016, 2080, 2016, 957⟩,
  ⟨4080, 4176, 2240, 2304, 2400, 2304, 965⟩,
  ⟨4080, 4140, 2400, 2340, 2400, 2520, 981⟩,
  ⟨4080, 4140, 2400, 2520, 2640, 2520, 960⟩,
  ⟨4080, 4140, 2640, 2520, 2640, 2700, 982⟩,
  ⟨4080, 4185, 2640, 2745, 2720, 2790, 976⟩,
  ⟨4095, 4140, 0, 0, 90, 0, 945⟩,
  ⟨4095, 4140, 90, 0, 90, 120, 983⟩,
  ⟨4095, 4140, 90, 120, 150, 120, 967⟩,
  ⟨4095, 4140, 750, 720, 810, 720, 970⟩,
  ⟨4095, 4140, 810, 720, 810, 840, 984⟩,
  ⟨4095, 4140, 810, 840, 870, 840, 971⟩,
  ⟨4095, 4140, 1290, 1320, 1350, 1320, 973⟩,
  ⟨4095, 4140, 1350, 1320, 1350, 1440, 985⟩,
  ⟨4095, 4140, 1350, 1440, 1440, 1440, 954⟩,
  ⟨4140, 4230, 0, 0, 0, 60, 986⟩,
  ⟨4140, 4230, 0, 60, 120, 60, 983⟩,
  ⟨4140, 4176, 120, 96, 120, 144, 987⟩,
  ⟨4140, 4176, 120, 144, 180, 144, 946⟩,
  ⟨4140, 4185, 600, 630, 720, 630, 988⟩,
  ⟨4140, 4185, 720, 630, 720, 690, 989⟩,
  ⟨4140, 4230, 720, 660, 720, 780, 990⟩,
  ⟨4140, 4185, 720, 750, 720, 810, 991⟩,
  ⟨4140, 4185, 720, 810, 840, 810, 984⟩,
  ⟨4140, 4176, 840, 816, 840, 864, 992⟩,
  ⟨4140, 4176, 840, 864, 900, 864, 972⟩,
  ⟨4140, 4176, 1260, 1296, 1320, 1296, 953⟩,
  ⟨4140, 4176, 1320, 1296, 1440, 1416, 993⟩,
  ⟨4140, 4230, 1440, 1380, 1440, 1440, 994⟩,
  ⟨4140, 4230, 1440, 1440, 1440, 1500, 995⟩,
  ⟨4140, 4185, 1440, 1470, 1440, 1530, 996⟩,
  ⟨4140, 4185, 1440, 1530, 1560, 1530, 964⟩,
  ⟨4140, 4200, 1620, 1560, 1800, 1680, 979⟩,
  ⟨4140, 4230, 1800, 1620, 1800, 1980, 997⟩,
  ⟨4140, 4176, 1800, 1872, 1980, 2016, 980⟩,
  ⟨4140, 4176, 2340, 2304, 2520, 2448, 981⟩,
  ⟨4140, 4230, 2520, 2340, 2520, 2700, 998⟩,
  ⟨4140, 4200, 2520, 2640, 2700, 2760, 982⟩,
  ⟨4140, 4185, 2760, 2790, 2880, 2790, 966⟩,
  ⟨4140, 4185, 2880, 2790, 2880, 2880, 999⟩,
  ⟨4176, 4230, 96, 60, 144, 90, 987⟩,
  ⟨4176, 4230, 144, 90, 144, 180, 1000⟩,
  ⟨4176, 4230, 144, 180, 288, 180, 947⟩,
  ⟨4176, 4230, 288, 180, 576, 540, 977⟩,
  ⟨4176, 4200, 576, 560, 576, 600, 1001⟩,
  ⟨4176, 4185, 816, 810, 864, 855, 992⟩,
  ⟨4176, 4200, 864, 840, 864, 880, 1002⟩,
  ⟨4176, 4230, 864, 900, 1152, 1260, 978⟩,
  ⟨4176, 4230, 1152, 1260, 1296, 1260, 952⟩,
  ⟨4176, 4230, 1296, 1260, 1296, 1350, 1003⟩,
  ⟨4176, 4248, 1296, 1368, 1416, 1368, 993⟩,
  ⟨4176, 4230, 1872, 1980, 2016, 1980, 980⟩,
  ⟨4176, 4230, 2016, 1980, 2016, 2070, 1004⟩,
  ⟨4176, 4248, 2016, 2088, 2136, 2088, 958⟩,
  ⟨4176, 4248, 2136, 2088, 2304, 2232, 975⟩,
  ⟨4176, 4230, 2304, 2250, 2304, 2340, 1005⟩,
  ⟨4176, 4230, 2304, 2340, 2448, 2340, 981⟩,
  ⟨4185, 4200, 585, 600, 630, 600, 968⟩,
  ⟨4185, 4200, 630, 600, 630, 640, 1006⟩,
  ⟨4185, 4230, 630, 660, 690, 660, 1007⟩,
  ⟨4185, 4230, 750, 780, 810, 780, 991⟩,
  ⟨4185, 4200, 810, 800, 810, 840, 1008⟩,
  ⟨4185, 4200, 810, 840, 855, 840, 992⟩,
  ⟨4185, 4230, 1470, 1500, 1530, 1500, 996⟩,
  ⟨4185, 4200, 1530, 1520, 1530, 1560, 1009⟩,
  ⟨4185, 4200, 1530, 1560, 1575, 1560, 974⟩,
  ⟨4185, 4200, 2745, 2760, 2790, 2760, 976⟩,
  ⟨4185, 4200, 2790, 2760, 2790, 2800, 1010⟩,
  ⟨4185, 4320, 2790, 2880, 2880, 2880, 999⟩,
  ⟨4200, 4230, 560, 540, 600, 540, 1001⟩,
  ⟨4200, 4230, 600, 540, 600, 630, 1011⟩,
  ⟨4200, 4230, 600, 630, 640, 660, 1006⟩,
  ⟨4200, 4230, 800, 780, 840, 810, 1008⟩,
  ⟨4200, 4230, 840, 810, 840, 900, 1012⟩,
  ⟨4200, 4230, 840, 900, 880, 900, 1002⟩,
  ⟨4200, 4230, 1520, 1500, 1560, 1530, 1009⟩,
  ⟨4200, 4230, 1560, 1530, 1560, 1620, 1013⟩,
  ⟨4200, 4230, 1560, 1620, 1680, 1620, 979⟩,
  ⟨4200, 4230, 2640, 2700, 2760, 2700, 982⟩,
  ⟨4200, 4230, 2760, 2700, 2760, 2790, 1014⟩,
  ⟨4200, 4320, 2760, 2880, 2800, 2880, 1010⟩,
  ⟨4230, 4320, 0, 0, 60, 0, 986⟩,
  ⟨4230, 4248, 60, 48, 60, 72, 1015⟩,
  ⟨4230, 4248, 60, 72, 90, 72, 987⟩,
  ⟨4230, 4248, 90, 72, 180, 144, 1000⟩,
  ⟨4230, 4275, 180, 90, 180, 210, 1016⟩,
  ⟨4230, 4365, 180, 270, 540, 270, 977⟩,
  ⟨4230, 4365, 540, 270, 540, 450, 1017⟩,
  ⟨4230, 4248, 540, 528, 630, 648, 1011⟩,
  ⟨4230, 4248, 630, 648, 660, 648, 1006⟩,
  ⟨4230, 4248, 660, 648, 660, 672, 1018⟩,
  ⟨4230, 4320, 660, 720, 780, 720, 990⟩,
  ⟨4230, 4248, 780, 768, 780, 792, 1019⟩,
  ⟨4230, 4248, 780, 792, 810, 792, 1008⟩,
  ⟨4230, 4248, 810, 792, 900, 912, 1012⟩,
  ⟨4230, 4365, 900, 990, 900, 1170, 1020⟩
]

private def trapTable_chunk_20 : List TrapSpec := [
  ⟨4230, 4365, 900, 1170, 1260, 1170, 978⟩,
  ⟨4230, 4275, 1260, 1230, 1260, 1350, 1021⟩,
  ⟨4230, 4248, 1260, 1296, 1350, 1368, 1003⟩,
  ⟨4230, 4248, 1380, 1368, 1380, 1392, 1022⟩,
  ⟨4230, 4320, 1380, 1440, 1440, 1440, 994⟩,
  ⟨4230, 4320, 1440, 1440, 1500, 1440, 995⟩,
  ⟨4230, 4248, 1500, 1488, 1500, 1512, 1023⟩,
  ⟨4230, 4248, 1500, 1512, 1530, 1512, 1009⟩,
  ⟨4230, 4248, 1530, 1512, 1620, 1584, 1013⟩,
  ⟨4230, 4275, 1620, 1530, 1620, 1710, 1024⟩,
  ⟨4230, 4365, 1620, 1890, 1980, 1890, 997⟩,
  ⟨4230, 4275, 1980, 1950, 1980, 2070, 1025⟩,
  ⟨4230, 4248, 1980, 2016, 2070, 2088, 1004⟩,
  ⟨4230, 4320, 2250, 2160, 2340, 2160, 1005⟩,
  ⟨4230, 4320, 2340, 2160, 2340, 2400, 1026⟩,
  ⟨4230, 4365, 2340, 2430, 2700, 2430, 998⟩,
  ⟨4230, 4320, 2700, 2520, 2700, 2880, 1027⟩,
  ⟨4230, 4320, 2700, 2880, 2790, 2880, 1014⟩,
  ⟨4248, 4320, 48, 0, 72, 0, 1015⟩,
  ⟨4248, 4275, 72, 45, 72, 90, 1028⟩,
  ⟨4248, 4275, 72, 90, 144, 90, 1000⟩,
  ⟨4248, 4410, 528, 420, 648, 540, 1011⟩,
  ⟨4248, 4320, 648, 600, 648, 720, 1029⟩,
  ⟨4248, 4320, 648, 720, 672, 720, 1018⟩,
  ⟨4248, 4320, 768, 720, 792, 720, 1019⟩,
  ⟨4248, 4320, 792, 720, 792, 840, 1030⟩,
  ⟨4248, 4410, 792, 900, 912, 1020, 1012⟩,
  ⟨4248, 4275, 1296, 1350, 1368, 1350, 1003⟩,
  ⟨4248, 4275, 1368, 1350, 1368, 1395, 1031⟩,
  ⟨4248, 4320, 1368, 1440, 1392, 1440, 1022⟩,
  ⟨4248, 4320, 1488, 1440, 1512, 1440, 1023⟩,
  ⟨4248, 4275, 1512, 1485, 1512, 1530, 1032⟩,
  ⟨4248, 4275, 1512, 1530, 1584, 1530, 1013⟩,
  ⟨4248, 4275, 2016, 2070, 2088, 2070, 1004⟩,
  ⟨4248, 4275, 2088, 2070, 2088, 2115, 1033⟩,
  ⟨4248, 4320, 2088, 2160, 2232, 2160, 975⟩,
  ⟨4275, 4320, 45, 0, 90, 0, 1028⟩,
  ⟨4275, 4320, 90, 0, 90, 120, 1034⟩,
  ⟨4275, 4365, 90, 150, 210, 270, 1016⟩,
  ⟨4275, 4365, 1230, 1170, 1350, 1290, 1021⟩,
  ⟨4275, 4320, 1350, 1320, 1350, 1440, 1035⟩,
  ⟨4275, 4320, 1350, 1440, 1395, 1440, 1031⟩,
  ⟨4275, 4320, 1485, 1440, 1530, 1440, 1032⟩,
  ⟨4275, 4320, 1530, 1440, 1530, 1560, 1036⟩,
  ⟨4275, 4365, 1530, 1590, 1710, 1890, 1024⟩,
  ⟨4275, 4365, 1950, 1890, 2070, 2010, 1025⟩,
  ⟨4275, 4320, 2070, 2040, 2070, 2160, 1037⟩,
  ⟨4275, 4320, 2070, 2160, 2115, 2160, 1033⟩,
  ⟨4320, 4440, 0, 0, 0, 120, 1038⟩,
  ⟨4320, 4410, 0, 90, 0, 180, 1039⟩,
  ⟨4320, 4410, 0, 180, 120, 180, 1034⟩,
  ⟨4320, 4410, 600, 540, 720, 540, 1029⟩,
  ⟨4320, 4410, 720, 540, 720, 630, 1040⟩,
  ⟨4320, 4560, 720, 480, 720, 960, 1041⟩,
  ⟨4320, 4410, 720, 810, 720, 900, 1042⟩,
  ⟨4320, 4410, 720, 900, 840, 900, 1030⟩,
  ⟨4320, 4410, 1320, 1260, 1440, 1260, 1035⟩,
  ⟨4320, 4410, 1440, 1260, 1440, 1440, 1043⟩,
  ⟨4320, 4500, 1440, 1440, 1440, 1620, 1044⟩,
  ⟨4320, 4410, 1440, 1530, 1440, 1620, 1045⟩,
  ⟨4320, 4410, 1440, 1620, 1560, 1620, 1036⟩,
  ⟨4320, 4410, 2040, 1980, 2160, 2070, 1037⟩,
  ⟨4320, 4440, 2160, 2040, 2160, 2280, 1046⟩,
  ⟨4320, 4365, 2160, 2205, 2400, 2430, 1026⟩,
  ⟨4320, 4365, 2520, 2430, 2880, 2790, 1027⟩,
  ⟨4320, 4500, 2880, 2520, 2880, 2700, 1047⟩,
  ⟨4320, 4500, 2880, 2700, 2880, 2880, 1048⟩,
  ⟨4365, 4410, 150, 180, 270, 180, 1016⟩,
  ⟨4365, 4410, 270, 180, 270, 300, 1049⟩,
  ⟨4365, 4500, 270, 360, 450, 360, 1017⟩,
  ⟨4365, 4500, 990, 1080, 1170, 1080, 1020⟩,
  ⟨4365, 4410, 1170, 1140, 1170, 1260, 1050⟩,
  ⟨4365, 4410, 1170, 1260, 1290, 1260, 1021⟩,
  ⟨4365, 4410, 1590, 1620, 1890, 1860, 1024⟩,
  ⟨4365, 4410, 1890, 1860, 1890, 1980, 1051⟩,
  ⟨4365, 4410, 1890, 1980, 2010, 1980, 1025⟩,
  ⟨4365, 4440, 2205, 2280, 2430, 2280, 1026⟩,
  ⟨4365, 4440, 2430, 2280, 2430, 2480, 1052⟩,
  ⟨4365, 4500, 2430, 2520, 2790, 2520, 1027⟩,
  ⟨4410, 4440, 90, 120, 180, 120, 1039⟩,
  ⟨4410, 4440, 180, 120, 180, 200, 1053⟩,
  ⟨4410, 4500, 180, 240, 180, 360, 1054⟩,
  ⟨4410, 4500, 180, 360, 300, 360, 1049⟩,
  ⟨4410, 4500, 420, 360, 540, 360, 1011⟩,
  ⟨4410, 4500, 540, 360, 540, 480, 1055⟩,
  ⟨4410, 4545, 540, 450, 630, 495, 1040⟩,
  ⟨4410, 4545, 810, 945, 900, 990, 1042⟩,
  ⟨4410, 4500, 900, 960, 900, 1080, 1056⟩,
  ⟨4410, 4500, 900, 1080, 1020, 1080, 1012⟩,
  ⟨4410, 4500, 1140, 1080, 1260, 1080, 1050⟩,
  ⟨4410, 4500, 1260, 1080, 1260, 1200, 1057⟩,
  ⟨4410, 4500, 1260, 1200, 1260, 1440, 1058⟩,
  ⟨4410, 4500, 1260, 1440, 1440, 1440, 1043⟩,
  ⟨4410, 4590, 1530, 1710, 1620, 1740, 1045⟩,
  ⟨4410, 4500, 1620, 1680, 1620, 1800, 1059⟩,
  ⟨4410, 4500, 1620, 1800, 1860, 1800, 1024⟩,
  ⟨4410, 4500, 1860, 1800, 1980, 1920, 1051⟩,
  ⟨4410, 4440, 1980, 1960, 1980, 2040, 1060⟩,
  ⟨4410, 4440, 1980, 2040, 2070, 2040, 1037⟩,
  ⟨4440, 4500, 0, 0, 120, 0, 1038⟩,
  ⟨4440, 4500, 120, 0, 120, 180, 1061⟩,
  ⟨4440, 4545, 120, 225, 200, 270, 1053⟩,
  ⟨4440, 4545, 1960, 1890, 2040, 1935, 1060⟩,
  ⟨4440, 4500, 2040, 1980, 2040, 2160, 1062⟩,
  ⟨4440, 4500, 2040, 2160, 2280, 2160, 1046⟩,
  ⟨4440, 4500, 2280, 2160, 2280, 2340, 1063⟩,
  ⟨4440, 4500, 2280, 2340, 2480, 2520, 1052⟩,
  ⟨4500, 4560, 0, 0, 180, 240, 1061⟩,
  ⟨4500, 4545, 240, 270, 360, 270, 1054⟩,
  ⟨4500, 4545, 360, 270, 360, 390, 1064⟩,
  ⟨4500, 4545, 360, 390, 360, 450, 1065⟩,
  ⟨4500, 4545, 360, 450, 480, 450, 1055⟩,
  ⟨4500, 4545, 960, 990, 1080, 990, 1056⟩,
  ⟨4500, 4545, 1080, 990, 1080, 1050, 1066⟩,
  ⟨4500, 4590, 1080, 1020, 1080, 1140, 1067⟩,
  ⟨4500, 4545, 1080, 1110, 1080, 1170, 1068⟩,
  ⟨4500, 4545, 1080, 1170, 1200, 1170, 1057⟩,
  ⟨4500, 4545, 1200, 1170, 1440, 1440, 1058⟩,
  ⟨4500, 4635, 1440, 1440, 1440, 1710, 1069⟩,
  ⟨4500, 4608, 1440, 1656, 1620, 1728, 1044⟩
]

private def trapTable_chunk_21 : List TrapSpec := [
  ⟨4500, 4590, 1680, 1740, 1800, 1740, 1059⟩,
  ⟨4500, 4545, 1800, 1770, 1800, 1890, 1070⟩,
  ⟨4500, 4545, 1800, 1890, 1920, 1890, 1051⟩,
  ⟨4500, 4560, 1980, 1920, 2160, 2040, 1062⟩,
  ⟨4500, 4590, 2160, 1980, 2160, 2340, 1071⟩,
  ⟨4500, 4560, 2160, 2280, 2340, 2400, 1063⟩,
  ⟨4500, 4560, 2340, 2400, 2520, 2400, 1052⟩,
  ⟨4500, 4560, 2520, 2400, 2520, 2560, 1072⟩,
  ⟨4500, 4608, 2520, 2592, 2700, 2592, 1047⟩,
  ⟨4500, 4608, 2700, 2592, 2880, 2664, 1048⟩,
  ⟨4500, 4635, 2880, 2610, 2880, 2880, 1073⟩,
  ⟨4545, 4560, 225, 240, 270, 240, 1053⟩,
  ⟨4545, 4560, 270, 240, 270, 280, 1074⟩,
  ⟨4545, 4590, 270, 300, 390, 420, 1064⟩,
  ⟨4545, 4590, 390, 420, 450, 420, 1065⟩,
  ⟨4545, 4560, 450, 440, 450, 480, 1075⟩,
  ⟨4545, 4560, 450, 480, 495, 480, 1040⟩,
  ⟨4545, 4560, 945, 960, 990, 960, 1042⟩,
  ⟨4545, 4560, 990, 960, 990, 1000, 1076⟩,
  ⟨4545, 4590, 990, 1020, 1050, 1020, 1066⟩,
  ⟨4545, 4590, 1110, 1140, 1170, 1140, 1068⟩,
  ⟨4545, 4590, 1170, 1140, 1170, 1260, 1077⟩,
  ⟨4545, 4680, 1170, 1440, 1440, 1440, 1058⟩,
  ⟨4545, 4590, 1770, 1740, 1890, 1860, 1070⟩,
  ⟨4545, 4560, 1890, 1880, 1890, 1920, 1078⟩,
  ⟨4545, 4560, 1890, 1920, 1935, 1920, 1060⟩,
  ⟨4560, 4680, 0, 0, 240, 0, 1061⟩,
  ⟨4560, 4608, 240, 144, 240, 288, 1079⟩,
  ⟨4560, 4680, 240, 360, 280, 360, 1074⟩,
  ⟨4560, 4590, 440, 420, 480, 450, 1075⟩,
  ⟨4560, 4608, 480, 432, 480, 576, 1080⟩,
  ⟨4560, 4680, 480, 720, 960, 720, 1041⟩,
  ⟨4560, 4608, 960, 864, 960, 1008, 1081⟩,
  ⟨4560, 4590, 960, 990, 1000, 1020, 1076⟩,
  ⟨4560, 4680, 1880, 1800, 1920, 1800, 1078⟩,
  ⟨4560, 4590, 1920, 1890, 1920, 1980, 1082⟩,
  ⟨4560, 4590, 1920, 1980, 2040, 1980, 1062⟩,
  ⟨4560, 4590, 2280, 2340, 2400, 2340, 1063⟩,
  ⟨4560, 4590, 2400, 2340, 2400, 2430, 1083⟩,
  ⟨4560, 4608, 2400, 2448, 2560, 2592, 1072⟩,
  ⟨4590, 4680, 300, 360, 420, 360, 1064⟩,
  ⟨4590, 4608, 420, 408, 420, 432, 1084⟩,
  ⟨4590, 4608, 420, 432, 450, 432, 1075⟩,
  ⟨4590, 4608, 990, 1008, 1020, 1008, 1076⟩,
  ⟨4590, 4608, 1020, 1008, 1020, 1032, 1085⟩,
  ⟨4590, 4680, 1020, 1080, 1140, 1080, 1067⟩,
  ⟨4590, 4680, 1140, 1080, 1140, 1200, 1086⟩,
  ⟨4590, 4680, 1140, 1200, 1260, 1440, 1077⟩,
  ⟨4590, 4608, 1710, 1728, 1740, 1728, 1045⟩,
  ⟨4590, 4608, 1740, 1728, 1740, 1752, 1087⟩,
  ⟨4590, 4680, 1740, 1800, 1860, 1800, 1070⟩,
  ⟨4590, 4680, 1890, 1800, 1980, 1800, 1082⟩,
  ⟨4590, 4680, 1980, 1800, 1980, 2160, 1088⟩,
  ⟨4590, 4680, 1980, 2160, 2340, 2160, 1071⟩,
  ⟨4590, 4680, 2340, 2160, 2340, 2520, 1089⟩,
  ⟨4590, 4680, 2340, 2520, 2430, 2520, 1083⟩,
  ⟨4608, 4680, 144, 0, 288, 240, 1079⟩,
  ⟨4608, 4680, 288, 240, 288, 360, 1090⟩,
  ⟨4608, 4680, 408, 360, 432, 360, 1084⟩,
  ⟨4608, 4680, 432, 360, 432, 480, 1091⟩,
  ⟨4608, 4680, 432, 480, 576, 720, 1080⟩,
  ⟨4608, 4680, 864, 720, 1008, 960, 1081⟩,
  ⟨4608, 4680, 1008, 960, 1008, 1080, 1092⟩,
  ⟨4608, 4680, 1008, 1080, 1032, 1080, 1085⟩,
  ⟨4608, 4635, 1656, 1710, 1728, 1710, 1044⟩,
  ⟨4608, 4635, 1728, 1710, 1728, 1755, 1093⟩,
  ⟨4608, 4680, 1728, 1800, 1752, 1800, 1087⟩,
  ⟨4608, 4680, 2448, 2520, 2592, 2520, 1072⟩,
  ⟨4608, 4635, 2592, 2565, 2592, 2610, 1094⟩,
  ⟨4608, 4635, 2592, 2610, 2664, 2610, 1048⟩,
  ⟨4635, 4680, 1440, 1440, 1710, 1680, 1069⟩,
  ⟨4635, 4680, 1710, 1680, 1710, 1800, 1095⟩,
  ⟨4635, 4680, 1710, 1800, 1755, 1800, 1093⟩,
  ⟨4635, 4680, 2565, 2520, 2610, 2520, 1094⟩,
  ⟨4635, 4680, 2610, 2520, 2610, 2640, 1096⟩,
  ⟨4635, 4680, 2610, 2640, 2880, 2880, 1073⟩,
  ⟨4680, 4770, 0, 0, 240, 180, 1079⟩,
  ⟨4680, 4770, 240, 180, 360, 180, 1090⟩,
  ⟨4680, 4770, 360, 180, 360, 270, 1097⟩,
  ⟨4680, 4800, 360, 240, 360, 480, 1098⟩,
  ⟨4680, 4770, 360, 450, 360, 540, 1099⟩,
  ⟨4680, 4770, 360, 540, 480, 540, 1091⟩,
  ⟨4680, 4770, 480, 540, 720, 540, 1080⟩,
  ⟨4680, 4770, 720, 540, 720, 900, 1100⟩,
  ⟨4680, 4770, 720, 900, 960, 900, 1081⟩,
  ⟨4680, 4770, 960, 900, 1080, 900, 1092⟩,
  ⟨4680, 4770, 1080, 900, 1080, 990, 1101⟩,
  ⟨4680, 4800, 1080, 960, 1080, 1200, 1102⟩,
  ⟨4680, 4770, 1080, 1170, 1080, 1260, 1103⟩,
  ⟨4680, 4770, 1080, 1260, 1200, 1260, 1086⟩,
  ⟨4680, 4770, 1200, 1260, 1440, 1440, 1077⟩,
  ⟨4680, 4770, 1440, 1440, 1440, 1620, 1104⟩,
  ⟨4680, 4770, 1440, 1620, 1680, 1620, 1069⟩,
  ⟨4680, 4770, 1680, 1620, 1800, 1620, 1095⟩,
  ⟨4680, 4770, 1800, 1620, 1800, 1710, 1105⟩,
  ⟨4680, 4800, 1800, 1680, 1800, 1920, 1106⟩,
  ⟨4680, 4770, 1800, 1890, 1800, 1980, 1107⟩,
  ⟨4680, 4770, 1800, 1980, 2160, 1980, 1088⟩,
  ⟨4680, 4770, 2160, 1980, 2160, 2340, 1108⟩,
  ⟨4680, 4800, 2160, 2400, 2520, 2400, 1089⟩,
  ⟨4680, 4800, 2520, 2400, 2520, 2640, 1109⟩,
  ⟨4680, 4770, 2520, 2610, 2640, 2700, 1096⟩,
  ⟨4680, 4770, 2640, 2700, 2880, 2700, 1073⟩,
  ⟨4680, 4770, 2880, 2700, 2880, 2880, 1110⟩,
  ⟨4770, 4860, 0, 0, 180, 0, 1079⟩,
  ⟨4770, 4860, 180, 0, 180, 120, 1111⟩,
  ⟨4770, 5040, 180, 0, 270, 0, 1097⟩,
  ⟨4770, 4800, 450, 480, 540, 480, 1099⟩,
  ⟨4770, 4800, 540, 480, 540, 560, 1112⟩,
  ⟨4770, 4860, 540, 600, 540, 720, 1113⟩,
  ⟨4770, 4860, 540, 720, 900, 720, 1100⟩,
  ⟨4770, 4860, 900, 720, 900, 840, 1114⟩,
  ⟨4770, 4800, 900, 880, 900, 960, 1115⟩,
  ⟨4770, 4800, 900, 960, 990, 960, 1101⟩,
  ⟨4770, 4905, 1170, 1305, 1260, 1350, 1103⟩,
  ⟨4770, 4860, 1260, 1320, 1260, 1440, 1116⟩,
  ⟨4770, 4860, 1260, 1440, 1440, 1440, 1077⟩,
  ⟨4770, 4860, 1440, 1440, 1620, 1440, 1104⟩,
  ⟨4770, 4860, 1620, 1440, 1620, 1560, 1117⟩,
  ⟨4770, 4800, 1620, 1600, 1620, 1680, 1118⟩
]

private def trapTable_chunk_22 : List TrapSpec := [
  ⟨4770, 4800, 1620, 1680, 1710, 1680, 1105⟩,
  ⟨4770, 4800, 1890, 1920, 1980, 1920, 1107⟩,
  ⟨4770, 4800, 1980, 1920, 1980, 2040, 1119⟩,
  ⟨4770, 4800, 1980, 2040, 2340, 2400, 1108⟩,
  ⟨4770, 4800, 2610, 2640, 2700, 2640, 1096⟩,
  ⟨4770, 4800, 2700, 2640, 2700, 2720, 1120⟩,
  ⟨4770, 4860, 2700, 2760, 2880, 2880, 1110⟩,
  ⟨4800, 5040, 240, 0, 480, 0, 1098⟩,
  ⟨4800, 4920, 480, 240, 480, 600, 1121⟩,
  ⟨4800, 4905, 480, 585, 560, 630, 1112⟩,
  ⟨4800, 4905, 880, 810, 960, 855, 1115⟩,
  ⟨4800, 4920, 960, 840, 960, 1200, 1122⟩,
  ⟨4800, 4920, 960, 1200, 1200, 1320, 1102⟩,
  ⟨4800, 4905, 1600, 1530, 1680, 1575, 1118⟩,
  ⟨4800, 4860, 1680, 1620, 1680, 1800, 1123⟩,
  ⟨4800, 4860, 1680, 1800, 1920, 1800, 1106⟩,
  ⟨4800, 4860, 1920, 1800, 1920, 1980, 1124⟩,
  ⟨4800, 4920, 1920, 2040, 2040, 2280, 1119⟩,
  ⟨4800, 4920, 2040, 2280, 2400, 2280, 1108⟩,
  ⟨4800, 4860, 2400, 2340, 2400, 2520, 1125⟩,
  ⟨4800, 4860, 2400, 2520, 2640, 2520, 1109⟩,
  ⟨4800, 4860, 2640, 2520, 2640, 2700, 1126⟩,
  ⟨4800, 4905, 2640, 2745, 2720, 2790, 1120⟩,
  ⟨4860, 5040, 0, 0, 120, 0, 1111⟩,
  ⟨4860, 4905, 600, 630, 720, 630, 1113⟩,
  ⟨4860, 4905, 720, 630, 720, 810, 1127⟩,
  ⟨4860, 4905, 720, 810, 840, 810, 1114⟩,
  ⟨4860, 4905, 1320, 1350, 1440, 1350, 1116⟩,
  ⟨4860, 4905, 1440, 1350, 1440, 1440, 1128⟩,
  ⟨4860, 4905, 1440, 1440, 1440, 1530, 1129⟩,
  ⟨4860, 4905, 1440, 1530, 1560, 1530, 1117⟩,
  ⟨4860, 4920, 1620, 1560, 1800, 1680, 1123⟩,
  ⟨4860, 4950, 1800, 1620, 1800, 1980, 1130⟩,
  ⟨4860, 5040, 1800, 2160, 1980, 2160, 1124⟩,
  ⟨4860, 4920, 2340, 2280, 2520, 2400, 1125⟩,
  ⟨4860, 4950, 2520, 2340, 2520, 2700, 1131⟩,
  ⟨4860, 4920, 2520, 2640, 2700, 2760, 1126⟩,
  ⟨4860, 4905, 2760, 2790, 2880, 2790, 1110⟩,
  ⟨4860, 4905, 2880, 2790, 2880, 2880, 1132⟩,
  ⟨4905, 4920, 585, 600, 630, 600, 1112⟩,
  ⟨4905, 4920, 630, 600, 630, 640, 1133⟩,
  ⟨4905, 5040, 630, 720, 810, 720, 1127⟩,
  ⟨4905, 4920, 810, 800, 810, 840, 1134⟩,
  ⟨4905, 4920, 810, 840, 855, 840, 1115⟩,
  ⟨4905, 4920, 1305, 1320, 1350, 1320, 1103⟩,
  ⟨4905, 4920, 1350, 1320, 1350, 1360, 1135⟩,
  ⟨4905, 5040, 1350, 1440, 1440, 1440, 1128⟩,
  ⟨4905, 5040, 1440, 1440, 1530, 1440, 1129⟩,
  ⟨4905, 4920, 1530, 1520, 1530, 1560, 1136⟩,
  ⟨4905, 4920, 1530, 1560, 1575, 1560, 1118⟩,
  ⟨4905, 4920, 2745, 2760, 2790, 2760, 1120⟩,
  ⟨4905, 4920, 2790, 2760, 2790, 2800, 1137⟩,
  ⟨4905, 5040, 2790, 2880, 2880, 2880, 1132⟩,
  ⟨4920, 5040, 240, 0, 600, 360, 1121⟩,
  ⟨4920, 5040, 600, 360, 600, 720, 1138⟩,
  ⟨4920, 5040, 600, 720, 640, 720, 1133⟩,
  ⟨4920, 5040, 800, 720, 840, 720, 1134⟩,
  ⟨4920, 5040, 840, 720, 840, 1080, 1139⟩,
  ⟨4920, 4950, 840, 900, 1200, 1260, 1122⟩,
  ⟨4920, 4950, 1200, 1260, 1320, 1260, 1102⟩,
  ⟨4920, 4950, 1320, 1260, 1320, 1350, 1140⟩,
  ⟨4920, 5040, 1320, 1440, 1360, 1440, 1135⟩,
  ⟨4920, 5040, 1520, 1440, 1560, 1440, 1136⟩,
  ⟨4920, 4950, 1560, 1530, 1560, 1620, 1141⟩,
  ⟨4920, 4950, 1560, 1620, 1680, 1620, 1123⟩,
  ⟨4920, 5040, 2040, 2160, 2280, 2160, 1119⟩,
  ⟨4920, 4950, 2280, 2250, 2280, 2340, 1142⟩,
  ⟨4920, 4950, 2280, 2340, 2400, 2340, 1125⟩,
  ⟨4920, 4950, 2640, 2700, 2760, 2700, 1126⟩,
  ⟨4920, 4950, 2760, 2700, 2760, 2790, 1143⟩,
  ⟨4920, 5040, 2760, 2880, 2800, 2880, 1137⟩,
  ⟨4950, 5040, 900, 1080, 1260, 1080, 1122⟩,
  ⟨4950, 5040, 1260, 1080, 1260, 1440, 1144⟩,
  ⟨4950, 5040, 1260, 1440, 1350, 1440, 1140⟩,
  ⟨4950, 5040, 1530, 1440, 1620, 1440, 1141⟩,
  ⟨4950, 5040, 1620, 1440, 1620, 1800, 1145⟩,
  ⟨4950, 5040, 1620, 1800, 1980, 2160, 1130⟩,
  ⟨4950, 5040, 2250, 2160, 2340, 2160, 1142⟩,
  ⟨4950, 5040, 2340, 2160, 2340, 2520, 1146⟩,
  ⟨4950, 5040, 2340, 2520, 2700, 2520, 1131⟩,
  ⟨4950, 5040, 2700, 2520, 2700, 2880, 1147⟩,
  ⟨4950, 5040, 2700, 2880, 2790, 2880, 1143⟩,
  ⟨5040, 5160, 0, 0, 0, 120, 1148⟩,
  ⟨5040, 5130, 0, 90, 0, 180, 1149⟩,
  ⟨5040, 5130, 0, 180, 360, 180, 1121⟩,
  ⟨5040, 5130, 360, 180, 720, 540, 1138⟩,
  ⟨5040, 5130, 720, 540, 720, 900, 1150⟩,
  ⟨5040, 5130, 720, 900, 1080, 900, 1139⟩,
  ⟨5040, 5130, 1080, 900, 1080, 1260, 1151⟩,
  ⟨5040, 5130, 1080, 1260, 1440, 1260, 1144⟩,
  ⟨5040, 5130, 1440, 1260, 1440, 1530, 1152⟩,
  ⟨5040, 5280, 1440, 1680, 1440, 1920, 1153⟩,
  ⟨5040, 5160, 1440, 1680, 1800, 2040, 1145⟩,
  ⟨5040, 5160, 1800, 2040, 2160, 2040, 1130⟩,
  ⟨5040, 5160, 2160, 2040, 2160, 2280, 1154⟩,
  ⟨5040, 5160, 2160, 2280, 2520, 2280, 1146⟩,
  ⟨5040, 5130, 2520, 2340, 2520, 2700, 1155⟩,
  ⟨5040, 5130, 2520, 2700, 2880, 2700, 1147⟩,
  ⟨5040, 5130, 2880, 2700, 2880, 2880, 1156⟩,
  ⟨5130, 5160, 90, 120, 180, 120, 1149⟩,
  ⟨5130, 5160, 180, 120, 180, 240, 1157⟩,
  ⟨5130, 5220, 180, 360, 540, 360, 1138⟩,
  ⟨5130, 5220, 540, 360, 900, 720, 1150⟩,
  ⟨5130, 5220, 900, 720, 900, 1080, 1158⟩,
  ⟨5130, 5220, 900, 1080, 1260, 1080, 1151⟩,
  ⟨5130, 5220, 1260, 1080, 1260, 1440, 1159⟩,
  ⟨5130, 5400, 1260, 1800, 1530, 1800, 1152⟩,
  ⟨5130, 5160, 2340, 2280, 2700, 2640, 1155⟩,
  ⟨5130, 5220, 2700, 2520, 2700, 2880, 1160⟩,
  ⟨5130, 5220, 2700, 2880, 2880, 2880, 1156⟩,
  ⟨5160, 5220, 0, 0, 120, 0, 1148⟩,
  ⟨5160, 5220, 120, 0, 120, 180, 1161⟩,
  ⟨5160, 5220, 120, 180, 240, 360, 1157⟩,
  ⟨5160, 5280, 1680, 1920, 2040, 1920, 1145⟩,
  ⟨5160, 5220, 2040, 1980, 2040, 2160, 1162⟩,
  ⟨5160, 5220, 2040, 2160, 2280, 2160, 1154⟩,
  ⟨5160, 5220, 2280, 2160, 2280, 2340, 1163⟩,
  ⟨5160, 5280, 2280, 2400, 2640, 2400, 1155⟩,
  ⟨5220, 5310, 0, 0, 0, 180, 1164⟩,
  ⟨5220, 5280, 0, 120, 180, 240, 1161⟩
]

private def trapTable_chunk_23 : List TrapSpec := [
  ⟨5220, 5280, 180, 240, 360, 240, 1157⟩,
  ⟨5220, 5280, 360, 240, 360, 480, 1165⟩,
  ⟨5220, 5310, 360, 540, 720, 540, 1150⟩,
  ⟨5220, 5310, 720, 540, 1080, 900, 1158⟩,
  ⟨5220, 5400, 1080, 720, 1080, 1440, 1166⟩,
  ⟨5220, 5400, 1080, 1440, 1440, 1800, 1159⟩,
  ⟨5220, 5280, 1980, 1920, 2160, 2040, 1162⟩,
  ⟨5220, 5310, 2160, 1980, 2160, 2340, 1167⟩,
  ⟨5220, 5280, 2160, 2280, 2340, 2400, 1163⟩,
  ⟨5220, 5280, 2520, 2400, 2880, 2760, 1160⟩,
  ⟨5220, 5400, 2880, 2520, 2880, 2880, 1168⟩,
  ⟨5280, 5310, 120, 180, 240, 180, 1161⟩,
  ⟨5280, 5310, 240, 180, 240, 270, 1169⟩,
  ⟨5280, 5310, 240, 270, 480, 540, 1165⟩,
  ⟨5280, 5400, 1680, 1800, 1920, 1800, 1153⟩,
  ⟨5280, 5310, 1920, 1890, 1920, 1980, 1170⟩,
  ⟨5280, 5310, 1920, 1980, 2040, 1980, 1162⟩,
  ⟨5280, 5310, 2280, 2340, 2400, 2340, 1163⟩,
  ⟨5280, 5310, 2400, 2340, 2400, 2430, 1171⟩,
  ⟨5280, 5400, 2400, 2520, 2760, 2520, 1160⟩,
  ⟨5310, 5400, 0, 0, 180, 0, 1164⟩,
  ⟨5310, 5400, 180, 0, 180, 360, 1172⟩,
  ⟨5310, 5400, 180, 360, 270, 360, 1169⟩,
  ⟨5310, 5400, 270, 360, 540, 360, 1165⟩,
  ⟨5310, 5400, 540, 360, 540, 720, 1172⟩,
  ⟨5310, 5400, 540, 720, 900, 720, 1158⟩,
  ⟨5310, 5400, 1890, 1800, 1980, 1800, 1170⟩,
  ⟨5310, 5400, 1980, 1800, 1980, 2160, 1173⟩,
  ⟨5310, 5400, 1980, 2160, 2340, 2160, 1167⟩,
  ⟨5310, 5400, 2340, 2160, 2340, 2520, 1174⟩,
  ⟨5310, 5400, 2340, 2520, 2430, 2520, 1171⟩,
  ⟨5400, 5760, 0, 0, 720, 0, 1172⟩,
  ⟨5400, 5520, 720, 960, 1440, 1680, 1166⟩,
  ⟨5400, 5520, 1440, 1680, 1800, 1680, 1159⟩,
  ⟨5400, 5520, 1800, 1680, 1800, 1920, 1175⟩,
  ⟨5400, 5520, 1800, 1920, 2160, 1920, 1173⟩,
  ⟨5400, 5520, 2160, 1920, 2160, 2400, 1176⟩,
  ⟨5400, 5520, 2160, 2400, 2520, 2400, 1174⟩,
  ⟨5400, 5520, 2520, 2400, 2520, 2640, 1177⟩,
  ⟨5400, 5520, 2520, 2640, 2880, 2640, 1168⟩,
  ⟨5400, 5520, 2880, 2640, 2880, 2880, 1178⟩,
  ⟨5520, 5760, 960, 1440, 1680, 1440, 1166⟩,
  ⟨5520, 5580, 1680, 1620, 1680, 1800, 1179⟩,
  ⟨5520, 5580, 1680, 1800, 1920, 1800, 1175⟩,
  ⟨5520, 5580, 1920, 1800, 1920, 1980, 1180⟩,
  ⟨5520, 5760, 1920, 2160, 2400, 2160, 1176⟩,
  ⟨5520, 5580, 2400, 2340, 2400, 2520, 1181⟩,
  ⟨5520, 5580, 2400, 2520, 2640, 2520, 1177⟩,
  ⟨5520, 5580, 2640, 2520, 2640, 2700, 1182⟩,
  ⟨5520, 5760, 2640, 2880, 2880, 2880, 1178⟩,
  ⟨5580, 5760, 1620, 1440, 1800, 1440, 1179⟩,
  ⟨5580, 5760, 1800, 2160, 1980, 2160, 1180⟩,
  ⟨5580, 5760, 2340, 2160, 2520, 2160, 1181⟩,
  ⟨5580, 5760, 2520, 2880, 2700, 2880, 1182⟩
]

def trapTable : List TrapSpec := ((((trapTable_chunk_0 ++ (trapTable_chunk_1 ++ trapTable_chunk_2)) ++ (trapTable_chunk_3 ++ (trapTable_chunk_4 ++ trapTable_chunk_5))) ++ ((trapTable_chunk_6 ++ (trapTable_chunk_7 ++ trapTable_chunk_8)) ++ (trapTable_chunk_9 ++ (trapTable_chunk_10 ++ trapTable_chunk_11)))) ++ (((trapTable_chunk_12 ++ (trapTable_chunk_13 ++ trapTable_chunk_14)) ++ (trapTable_chunk_15 ++ (trapTable_chunk_16 ++ trapTable_chunk_17))) ++ ((trapTable_chunk_18 ++ (trapTable_chunk_19 ++ trapTable_chunk_20)) ++ (trapTable_chunk_21 ++ (trapTable_chunk_22 ++ trapTable_chunk_23)))))


private theorem cert_witness_tree_wf : witnessTree.wf = true := by decide
private theorem cert_profile_tree_wf : profileTree.wf = true := by decide
private theorem witnessTable_length_eq : witnessTable.length = 445 := by
  unfold witnessTable; rw [BTree.toList_length]; decide
private theorem profileTable_length_eq : profileTable.length = 1183 := by
  unfold profileTable; rw [BTree.toList_length]; decide

def getWitness (wi : Nat) : WitnessSpec :=
  witnessTree.getD ⟨0, 0, 0, 4, 1, 1, 0, 0, 0⟩ wi

def getProfileTarget (pid : Nat) : Nat :=
  (profileTree.getD (0, []) pid).1

def getProfileWids (pid : Nat) : List Nat :=
  (profileTree.getD (0, []) pid).2

def getProfileWitnesses (pid : Nat) : List WitnessSpec :=
  (getProfileWids pid).map getWitness

def profileOk (p : Nat × List Nat) : Bool :=
  p.2.all (fun wi => decide (wi < 445)) &&
  (crtCountFast (p.2.map getWitness) == p.1)

def trapCornersOk (T : TrapSpec) : Bool :=
  trapValid T &&
  decide (T.profId < 1183) &&
  (getProfileWitnesses T.profId).all fun w =>
    wCornerOk4 w T.x0 T.y0l T.y0h T.x1 T.y1l T.y1h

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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_9 : witnessTable_chunk_9.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_10 : witnessTable_chunk_10.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_11 : witnessTable_chunk_11.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_12 : witnessTable_chunk_12.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_13 : witnessTable_chunk_13.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_14 : witnessTable_chunk_14.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_15 : witnessTable_chunk_15.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_16 : witnessTable_chunk_16.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_17 : witnessTable_chunk_17.all witnessWellFormed = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_wf_18 : witnessTable_chunk_18.all witnessWellFormed = true := by decide

theorem cert_witnesses_wf : witnessTable.all witnessWellFormed = true := by
  refine BTree.allCheck_sound witnessWellFormed witnessTree ?_
  simp only [witnessTree, BTree.allCheck, cert_wf_0, cert_wf_1, cert_wf_2, cert_wf_3, cert_wf_4, cert_wf_5, cert_wf_6, cert_wf_7, cert_wf_8, cert_wf_9, cert_wf_10, cert_wf_11, cert_wf_12, cert_wf_13, cert_wf_14, cert_wf_15, cert_wf_16, cert_wf_17, cert_wf_18]; rfl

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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_29 : profileTable_chunk_29.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_30 : profileTable_chunk_30.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_31 : profileTable_chunk_31.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_32 : profileTable_chunk_32.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_33 : profileTable_chunk_33.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_34 : profileTable_chunk_34.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_35 : profileTable_chunk_35.all profileOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_36 : profileTable_chunk_36.all profileOk = true := by decide

theorem cert_profiles_ok : profileTable.all profileOk = true := by
  refine BTree.allCheck_sound profileOk profileTree ?_
  simp only [profileTree, BTree.allCheck, cert_prof_0, cert_prof_1, cert_prof_2, cert_prof_3, cert_prof_4, cert_prof_5, cert_prof_6, cert_prof_7, cert_prof_8, cert_prof_9, cert_prof_10, cert_prof_11, cert_prof_12, cert_prof_13, cert_prof_14, cert_prof_15, cert_prof_16, cert_prof_17, cert_prof_18, cert_prof_19, cert_prof_20, cert_prof_21, cert_prof_22, cert_prof_23, cert_prof_24, cert_prof_25, cert_prof_26, cert_prof_27, cert_prof_28, cert_prof_29, cert_prof_30, cert_prof_31, cert_prof_32, cert_prof_33, cert_prof_34, cert_prof_35, cert_prof_36]; rfl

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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_21 : trapTable_chunk_21.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_22 : trapTable_chunk_22.all trapCornersOk = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_23 : trapTable_chunk_23.all trapCornersOk = true := by decide

theorem cert_traps_corners : trapTable.all trapCornersOk = true := by
  simp only [trapTable, List.all_append, cert_cor_0, cert_cor_1, cert_cor_2, cert_cor_3, cert_cor_4, cert_cor_5, cert_cor_6, cert_cor_7, cert_cor_8, cert_cor_9, cert_cor_10, cert_cor_11, cert_cor_12, cert_cor_13, cert_cor_14, cert_cor_15, cert_cor_16, cert_cor_17, cert_cor_18, cert_cor_19, cert_cor_20, cert_cor_21, cert_cor_22, cert_cor_23]; rfl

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
private theorem cert_disj_20 : checkDisjointList (trapTable.drop 2400) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_21 : checkDisjointList (trapTable.drop 2520) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_22 : checkDisjointList (trapTable.drop 2640) 120 = true := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem cert_disj_23 : checkDisjointList (trapTable.drop 2760) 54 = true := by decide

set_option maxRecDepth 8000 in
private theorem trapTable_length_eq : trapTable.length = 2814 := by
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
    refine allTrapsDisjointLoop_drop_step trapTable 2400 120 cert_disj_20 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2520 120 cert_disj_21 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2640 120 cert_disj_22 ?_
    refine allTrapsDisjointLoop_drop_step trapTable 2760 54 cert_disj_23 ?_
    have hlen : trapTable.length ≤ 2814 := by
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
private theorem cert_area_0 : weightedAreaSum trapTable_chunk_0 = 241568619840 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_1 : weightedAreaSum trapTable_chunk_1 = 120056416704 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_2 : weightedAreaSum trapTable_chunk_2 = 92648901600 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_3 : weightedAreaSum trapTable_chunk_3 = 65743397280 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_4 : weightedAreaSum trapTable_chunk_4 = 57377280528 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_5 : weightedAreaSum trapTable_chunk_5 = 64464965964 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_6 : weightedAreaSum trapTable_chunk_6 = 34836730614 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_7 : weightedAreaSum trapTable_chunk_7 = 36272390490 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_8 : weightedAreaSum trapTable_chunk_8 = 33117305208 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_9 : weightedAreaSum trapTable_chunk_9 = 29715898752 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_10 : weightedAreaSum trapTable_chunk_10 = 39429492060 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_11 : weightedAreaSum trapTable_chunk_11 = 36811276128 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_12 : weightedAreaSum trapTable_chunk_12 = 32727528672 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_13 : weightedAreaSum trapTable_chunk_13 = 38421362640 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_14 : weightedAreaSum trapTable_chunk_14 = 38137649040 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_15 : weightedAreaSum trapTable_chunk_15 = 29788059744 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_16 : weightedAreaSum trapTable_chunk_16 = 46621077120 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_17 : weightedAreaSum trapTable_chunk_17 = 31538272896 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_18 : weightedAreaSum trapTable_chunk_18 = 45994103040 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_19 : weightedAreaSum trapTable_chunk_19 = 37515149376 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_20 : weightedAreaSum trapTable_chunk_20 = 58502634624 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_21 : weightedAreaSum trapTable_chunk_21 = 49299103200 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_22 : weightedAreaSum trapTable_chunk_22 = 64201279200 := by decide

set_option maxRecDepth 8000 in
private theorem cert_area_23 : weightedAreaSum trapTable_chunk_23 = 30762720000 := by decide

theorem cert_weighted_area : weightedAreaSum trapTable = 1355551614720 := by
  simp only [trapTable, weightedAreaSum_append, cert_area_0, cert_area_1, cert_area_2, cert_area_3, cert_area_4, cert_area_5, cert_area_6, cert_area_7, cert_area_8, cert_area_9, cert_area_10, cert_area_11, cert_area_12, cert_area_13, cert_area_14, cert_area_15, cert_area_16, cert_area_17, cert_area_18, cert_area_19, cert_area_20, cert_area_21, cert_area_22, cert_area_23]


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
    res.map fun qr => 64 * t * (240 * tile.1 + qr.1) + (240 * tile.2 + qr.2)

def allTrapSums (n : Nat) (ts : List TrapSpec) : List Nat :=
  ts.flatMap (trapSums n)

private theorem encode_inj (t u1 v1 q1 r1 u2 v2 q2 r2 : Nat)
    (hq1 : q1 < 240) (hr1 : r1 < 240) (hq2 : q2 < 240) (hr2 : r2 < 240)
    (h1r : 240 * v1 + r1 < 64 * t) (h2r : 240 * v2 + r2 < 64 * t)
    (heq : 64 * t * (240 * u1 + q1) + (240 * v1 + r1) =
           64 * t * (240 * u2 + q2) + (240 * v2 + r2)) :
    u1 = u2 ∧ v1 = v2 ∧ q1 = q2 ∧ r1 = r2 := by
  have hQ : 240 * u1 + q1 = 240 * u2 + q2 := by
    have hpos : 0 < 64 * t := by omega
    have hdiv := congrArg (· / (64 * t)) heq
    have hL : (64 * t * (240 * u1 + q1) + (240 * v1 + r1)) / (64 * t) = 240 * u1 + q1 := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1r]; omega
    have hR : (64 * t * (240 * u2 + q2) + (240 * v2 + r2)) / (64 * t) = 240 * u2 + q2 := by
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
    let al := v.D / 64; let be := u.D / 64; let ga := (v.A - u.A) / 64
    let db := v.B - u.B; let ev := v.E; let eu := u.E
    let sgn := if 0 < be * ev - al * eu then (1 : Int) else -1
    (sgn * al) * y - (sgn * ev * x - sgn * (al * ((64 * w.delta - db) * 45) + ev * (ga * 45))) =
    wMacroI w 45 x y := by
  unfold wMacroI wSgn wDet wAl wBe wGa wdB wEV wEU; dsimp only; grind

private theorem wMacroJ_eq_hoisted (w : WitnessSpec) (x y : Int) :
    let u := famOfId w.uid; let v := famOfId w.vid
    let al := v.D / 64; let be := u.D / 64; let ga := (v.A - u.A) / 64
    let db := v.B - u.B; let ev := v.E; let eu := u.E
    let sgn := if 0 < be * ev - al * eu then (1 : Int) else -1
    (sgn * be) * y - (sgn * eu * x - sgn * (be * ((64 * w.delta - db) * 45) + eu * (ga * 45))) =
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

theorem trapSums_props (n : Nat) (T : TrapSpec) (hn : 1152 ≤ n) (hT : trapCornersOk T = true) :
    (trapSums n T).Nodup ∧
    (trapSums n T).length = (trapTiles T (tParam n)).length * getProfileTarget T.profId ∧
    (∀ s ∈ trapSums n T, IsConsecSum n (piT4G8 n) s) ∧
    (∀ s ∈ trapSums n T, ∃ u v q0 r0, (u, v) ∈ trapTiles T (tParam n) ∧
      q0 < 240 ∧ r0 < 240 ∧ 240 * v + r0 < 64 * tParam n ∧
      s = 64 * tParam n * (240 * u + q0) + (240 * v + r0)) := by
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
    have hcw := List.all_eq_true.mp hcor w hw_mem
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
    (hmulT : (aT * (t * t)) * pT ≤ (2 * 116640000 * lenTiles + 3000000000000 * t) * pT)
    (hlinT : 3000000000000 * t * pT ≤ 57600 * 3000000000000 * t)
    (hlenT : lenT = lenTiles * pT)
    (hih : aR * (t * t) ≤ 2 * 116640000 * lenR + kR * (57600 * 3000000000000) * t) :
    (aT * pT + aR) * (t * t) ≤ 2 * 116640000 * (lenT + lenR) + (kR + 1) * (57600 * 3000000000000) * t := by
  grind

private theorem pop_le_len (k m : Nat) : popcountAux k m ≤ k := by
  rw [popcountAux_eq_filter]
  have h1 := List.length_filter_le (fun idx => ((m >>> idx) &&& 1) == 1) (List.range k)
  rw [List.length_range] at h1; exact h1

private theorem allTrapSums_props (n : Nat) (hn : 1152 ≤ n) :
    ∀ ts : List TrapSpec,
      isSortedX0 ts = true →
      allTrapsDisjointLoop ts = true →
      ts.all trapCornersOk = true →
      (allTrapSums n ts).Nodup ∧
      (∀ s ∈ allTrapSums n ts, IsConsecSum n (piT4G8 n) s) ∧
      weightedAreaSum ts * (tParam n * tParam n) ≤
        2 * 116640000 * (allTrapSums n ts).length +
        ts.length * (57600 * 3000000000000) * tParam n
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
      have hlinT : 3000000000000 * tParam n * getProfileTarget T.profId ≤ 57600 * 3000000000000 * tParam n := by
        have h1 := Nat.mul_le_mul_left (3000000000000 * tParam n) hpt_le
        have h2 : 3000000000000 * tParam n * 57600 = 57600 * 3000000000000 * tParam n := by
          rw [Nat.mul_comm (3000000000000 * tParam n) 57600, ← Nat.mul_assoc]
        omega
      exact weighted_area_step ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)))
        (getProfileTarget T.profId) (weightedAreaSum rest) (tParam n)
        (trapTiles T (tParam n)).length (trapSums n T).length (allTrapSums n rest).length rest.length
        hmulT hlinT hT.2.1 ih.2.2

private theorem sq_sub_le (n : Nat) (hle : 30720 ≤ n) :
    n * n ≤ (n - 30720) * (n - 30720) + 61440 * n := by
  have h3 : n * n = (n - 30720 + 30720) * (n - 30720 + 30720) := by rw [Nat.sub_add_cancel hle]
  rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h4 : (n - 30720) * 30720 + 30720 * 30720 = n * 30720 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h5 : 30720 * (n - 30720) ≤ 30720 * n := Nat.mul_le_mul_left 30720 (Nat.sub_le n 30720)
  have h6 : (n - 30720) * (n - 30720) + (n - 30720) * 30720 + (30720 * (n - 30720) + 30720 * 30720) =
      (n - 30720) * (n - 30720) + 30720 * (n - 30720) + ((n - 30720) * 30720 + 30720 * 30720) := by
    rw [Nat.add_assoc ((n - 30720) * (n - 30720)), Nat.add_left_comm ((n - 30720) * 30720), ← Nat.add_assoc]
  rw [h6, h4, Nat.mul_comm n 30720]
  have h7 := Nat.add_le_add_right (Nat.add_le_add_left h5 ((n - 30720) * (n - 30720))) (30720 * n)
  have h8 : (n - 30720) * (n - 30720) + 30720 * n + 30720 * n = (n - 30720) * (n - 30720) + 61440 * n := by
    rw [Nat.add_assoc, ← Nat.add_mul]
  rw [h8] at h7; exact h7

/-- **MAIN THEOREM (Erdős Problem #34 — Machine-Verified Lower Bound `13074379 / 36864000 ≈ 0.35466523`).**
    For EVERY integer `n : Nat`, the explicit 2-step 4-track 8-cell (`t4_g8`)
    permutation `piT4G8 n` on `{1, ..., n}` is a valid bijection (`IsPerm n (piT4G8 n)`)
    whose number of distinct consecutive sums `S(π_n)` satisfies:
      `36864000 * S(π_n) + 1000000000000000000 * n ≥ 13074379 * n^2`,
    establishing unconditionally:
      `lim inf_{n → ∞} f(n) / n^2 ≥ 13074379 / 36864000 = 0.3546652289496528...`. -/
theorem erdos34_lower_bound_13074379_36864000 (n : Nat) :
    ∃ π : Nat → Nat,
      IsPerm n π ∧
      36864000 * distinctSumCount n π + 1000000000000000000 * n ≥ 13074379 * (n * n) := by
  refine ⟨piT4G8 n, piT4G8_isPerm n, ?_⟩
  by_cases hn : n < 30720
  · have : 13074379 * (n * n) ≤ 1000000000000000000 * n := by
      have h1 : 13074379 * n ≤ 1000000000000000000 := by omega
      have h2 := Nat.mul_le_mul_right n h1
      calc 13074379 * (n * n) = (13074379 * n) * n := by rw [← Nat.mul_assoc]
        _ ≤ 1000000000000000000 * n := h2
    omega
  · have hn_ge : 1152 ≤ n := by omega
    have hdisj := cert_traps_disjoint
    unfold allTrapsDisjoint at hdisj
    simp only [Bool.and_eq_true] at hdisj
    have hmain := allTrapSums_props n hn_ge trapTable hdisj.1 hdisj.2 cert_traps_corners
    have hS : (allTrapSums n trapTable).length ≤ distinctSumCount n (piT4G8 n) :=
      length_le_distinctSumCount hmain.1 hmain.2.1
    have hbd := hmain.2.2
    rw [cert_weighted_area, trapTable_length_eq] at hbd
    have h128_le : 128 * tParam n ≤ n := tParam_le n
    have h128_gt : n < 128 * tParam n + 30720 := n_lt_128t_plus n hn_ge
    have hnm : n - 30720 ≤ 128 * tParam n := by omega
    have hsq : (n - 30720) * (n - 30720) ≤ (128 * tParam n) * (128 * tParam n) :=
      Nat.mul_le_mul hnm hnm
    have hmul_16384 : (128 * tParam n) * (128 * tParam n) = 16384 * (tParam n * tParam n) := by grind
    have hbd_n : 1355551614720 * ((128 * tParam n) * (128 * tParam n)) ≤
        16384 * (2 * 116640000 * (allTrapSums n trapTable).length +
          2814 * (57600 * 3000000000000) * tParam n) := by
      rw [hmul_16384, ← Nat.mul_assoc, Nat.mul_comm 1355551614720 16384, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 16384 hbd
    have hW_sub : 1355551614720 * (n * n) ≤ 1355551614720 * ((n - 30720) * (n - 30720)) + 1355551614720 * (61440 * n) := by
      have h1 := Nat.mul_le_mul_left 1355551614720 (sq_sub_le n (by omega))
      rw [Nat.mul_add] at h1; exact h1
    have hW_sq : 1355551614720 * ((n - 30720) * (n - 30720)) ≤ 1355551614720 * ((128 * tParam n) * (128 * tParam n)) :=
      Nat.mul_le_mul_left 1355551614720 hsq
    have ht_le_n : 128 * tParam n ≤ n := h128_le
    have hS_mul : 16384 * (2 * 116640000 * (allTrapSums n trapTable).length) ≤
        16384 * (2 * 116640000) * distinctSumCount n (piT4G8 n) := by
      have := Nat.mul_le_mul_left (16384 * (2 * 116640000)) hS
      grind
    have hlin_bound : 16384 * (2814 * (57600 * 3000000000000) * tParam n) + 1355551614720 * (61440 * n) ≤
        103680 * 1000000000000000000 * n := by
      have h1 : 16384 * (2814 * (57600 * 3000000000000) * tParam n) =
          (128 * (2814 * (57600 * 3000000000000))) * (128 * tParam n) := by grind
      have h2 : (128 * (2814 * (57600 * 3000000000000))) * (128 * tParam n) ≤
          (128 * (2814 * (57600 * 3000000000000))) * n :=
        Nat.mul_le_mul_left _ ht_le_n
      grind
    have hcomb : 1355551614720 * (n * n) ≤
        (16384 * (2 * 116640000)) * distinctSumCount n (piT4G8 n) +
        (103680 * 1000000000000000000) * n := by
      omega
    have hdivW : 1355551614720 = 103680 * 13074379 := by decide
    have hdivS : 16384 * (2 * 116640000) = 103680 * 36864000 := by decide
    rw [hdivW, hdivS] at hcomb
    by_cases hgoal : 13074379 * (n * n) ≤ 36864000 * distinctSumCount n (piT4G8 n) + 1000000000000000000 * n
    · exact hgoal
    · have := Nat.mul_le_mul_left 103680
        (by omega : 36864000 * distinctSumCount n (piT4G8 n) + 1000000000000000000 * n + 1 ≤ 13074379 * (n * n))
      grind

end Erdos34LowerT4G8

-- Axiom verification check (must print only [propext, Classical.choice, Quot.sound])
#print axioms Erdos34LowerT4G8.erdos34_lower_bound_13074379_36864000

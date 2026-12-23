/-
  Formal End-to-End Lean 4 Proof of the Lower Bound on Erdős Problem #34:
      c_max = lim_{n -> inf} f(n) / n^2 >= 492163 / 1393920 = 0.353078368916...

  Pure Lean 4 (Init only, zero external dependencies, zero `sorry`, zero `native_decide`).

  Construction (Tail-Only Pair-2 Reversal 3-phase O_4):
    For any n : Nat, let t = n / 31680, m = 3960 * t, m11 = 360 * t (so n = 8*m + rem,
    c1 = m / 2 = 1980 * t, c2 = 10 * m / 11 = 3600 * t):
    - Block E_lo (length 2m): pairs (4*(m-1-i)+2, 4*i+4), pair sum 4m + 2.
    - Block E_hi (length 2m): pairs (4m + 4*(m-1-i)+2, 4m + 4*i+4), pair sum 12m + 2.
    - Block O_4  (length 4m): 4-tuples from
        v0(j) = 4*(m-1-j)+3, v1(j) = 4m+4j+1, v2(j) = 4j+1, v3(j) = 4m+4*(m-1-j)+3
      (4-tuple sum 16m, half-sum 8m) in 3 phases:
        Phase 1 (0 <= j < m/2 = 1980t):       (v1(j), v0(j), v3(j), v2(j))
        Phase 2 (m/2 <= j < 10m/11 = 3600t):  (v3(j), v2(j), v1(j), v0(j))
        Phase 3 (10m/11 <= j < m = 3960t):    (v0(j), v1(j), v2(kB), v3(kB))
          where kB = 3600*t + m - 1 - j (reversing Pair 2 inside the tail [c2, m)!).
    - Tail T (length rem < 31680): identity padding (31680*t + 1, ..., n).
-/

set_option autoImplicit false

namespace Erdos34LowerTailRev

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

/-- Pigeonhole counting lemma: any duplicate-free list contained in `L` has length ≤ `L.length`. -/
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
-- SECTION 2: TAIL-REVERSED 3-PHASE O_4 PERMUTATION & BIJECTION PROOF
-- ============================================================================

/-- Explicit Tail-Only Pair-2 Reversal 3-phase O_4 permutation on `{0, ..., n-1}`
    with `t = n / 31680`, `m = 3960 * t`, `c1 = 1980 * t`, `c2 = 3600 * t`. -/
def piTailRev (n : Nat) (p : Nat) : Nat :=
  let t := n / 31680
  let m := 3960 * t
  if p < 2 * m then
    let i := p / 2
    if p % 2 = 0 then 4 * (m - 1 - i) + 2 else 4 * i + 4
  else if p < 4 * m then
    let q := p - 2 * m
    let i := q / 2
    if q % 2 = 0 then 4 * m + 4 * (m - 1 - i) + 2 else 4 * m + 4 * i + 4
  else if p < 8 * m then
    let q := p - 4 * m
    let j := q / 4
    let r := q % 4
    let v0 := 4 * (m - 1 - j) + 3
    let v1 := 4 * m + 4 * j + 1
    let v2 := 4 * j + 1
    let v3 := 4 * m + 4 * (m - 1 - j) + 3
    if j < 1980 * t then
      if r = 0 then v1 else if r = 1 then v0 else if r = 2 then v3 else v2
    else if j < 3600 * t then
      if r = 0 then v3 else if r = 1 then v2 else if r = 2 then v1 else v0
    else
      let kB := 3600 * t + m - 1 - j
      if r = 0 then v0 else if r = 1 then v1
      else if r = 2 then 4 * kB + 1 else 4 * m + 4 * (m - 1 - kB) + 3
  else
    p + 1

/-- Helper: slot index `r ∈ {0, 1, 2, 3}` for odd lane `kind ∈ {0, 1, 2, 3}` at block `j`. -/
def oddSlot (t j kind : Nat) : Nat :=
  if j < 1980 * t then
    if kind = 1 then 0 else if kind = 0 then 1 else if kind = 3 then 2 else 3
  else if j < 3600 * t then
    if kind = 3 then 0 else if kind = 2 then 1 else if kind = 1 then 2 else 3
  else
    if kind = 0 then 0 else if kind = 1 then 1 else if kind = 2 then 2 else 3

theorem oddSlot_lt (t j kind : Nat) : oddSlot t j kind < 4 := by
  unfold oddSlot
  repeat (first | omega | split)

/-- Explicit inverse position `piTailRevPos n y` mapping `y ∈ {1, ..., n}` to `p ∈ {0, ..., n-1}`. -/
def piTailRevPos (n : Nat) (y : Nat) : Nat :=
  let t := n / 31680
  let m := 3960 * t
  if y > 8 * m then
    y - 1
  else if y % 2 = 0 then
    if y ≤ 4 * m then
      if y % 4 = 2 then 2 * (m - 1 - (y - 2) / 4) else 2 * ((y - 4) / 4) + 1
    else
      let z := y - 4 * m
      if z % 4 = 2 then 2 * m + 2 * (m - 1 - (z - 2) / 4) else 2 * m + 2 * ((z - 4) / 4) + 1
  else if y ≤ 4 * m then
    if y % 4 = 3 then
      let j := m - 1 - (y - 3) / 4
      4 * m + 4 * j + oddSlot t j 0
    else
      let k := (y - 1) / 4
      let j := if k < 3600 * t then k else 3600 * t + m - 1 - k
      4 * m + 4 * j + oddSlot t j 2
  else
    let z := y - 4 * m
    if z % 4 = 1 then
      let j := (z - 1) / 4
      4 * m + 4 * j + oddSlot t j 1
    else
      let k := m - 1 - (z - 3) / 4
      let j := if k < 3600 * t then k else 3600 * t + m - 1 - k
      4 * m + 4 * j + oddSlot t j 3

theorem piTailRev_range (n p : Nat) (hp : p < n) :
    1 ≤ piTailRev n p ∧ piTailRev n p ≤ n := by
  unfold piTailRev; dsimp only
  repeat (first | omega | split)

theorem piTailRevPos_lt (n y : Nat) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    piTailRevPos n y < n := by
  unfold piTailRevPos; dsimp only
  split
  · omega
  · split
    · repeat (first | omega | split)
    · split
      · split
        · have h := oddSlot_lt (n / 31680) (3960 * (n / 31680) - 1 - (y - 3) / 4) 0; omega
        · split
          · have h := oddSlot_lt (n / 31680) ((y - 1) / 4) 2; omega
          · have h := oddSlot_lt (n / 31680) (3600 * (n / 31680) + 3960 * (n / 31680) - 1 - (y - 1) / 4) 2; omega
      · split
        · have h := oddSlot_lt (n / 31680) ((y - 4 * (3960 * (n / 31680)) - 1) / 4) 1; omega
        · split
          · have h := oddSlot_lt (n / 31680) (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 3) / 4) 3; omega
          · have h := oddSlot_lt (n / 31680)
              (3600 * (n / 31680) + 3960 * (n / 31680) - 1 -
                (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 3) / 4)) 3; omega

private theorem piTailRev_O4_at (n j r : Nat) (hj : j < 3960 * (n / 31680)) (hr : r < 4) :
    let t := n / 31680
    let m := 3960 * t
    piTailRev n (4 * m + 4 * j + r) =
      let v0 := 4 * (m - 1 - j) + 3
      let v1 := 4 * m + 4 * j + 1
      let v2 := 4 * j + 1
      let v3 := 4 * m + 4 * (m - 1 - j) + 3
      if j < 1980 * t then
        if r = 0 then v1 else if r = 1 then v0 else if r = 2 then v3 else v2
      else if j < 3600 * t then
        if r = 0 then v3 else if r = 1 then v2 else if r = 2 then v1 else v0
      else
        let kB := 3600 * t + m - 1 - j
        if r = 0 then v0 else if r = 1 then v1
        else if r = 2 then 4 * kB + 1 else 4 * m + 4 * (m - 1 - kB) + 3 := by
  dsimp only; unfold piTailRev; dsimp only
  have h1 : ¬ 4 * (3960 * (n / 31680)) + 4 * j + r < 2 * (3960 * (n / 31680)) := by omega
  have h2 : ¬ 4 * (3960 * (n / 31680)) + 4 * j + r < 4 * (3960 * (n / 31680)) := by omega
  have h3 : 4 * (3960 * (n / 31680)) + 4 * j + r < 8 * (3960 * (n / 31680)) := by omega
  have hq : (4 * (3960 * (n / 31680)) + 4 * j + r - 4 * (3960 * (n / 31680))) / 4 = j := by omega
  have hrr : (4 * (3960 * (n / 31680)) + 4 * j + r - 4 * (3960 * (n / 31680))) % 4 = r := by omega
  simp only [h1, h2, h3, hq, hrr, ↓reduceIte]

private theorem piTailRev_O4_oddSlot (n j kind : Nat) (hj : j < 3960 * (n / 31680)) (hkind : kind < 4) :
    let t := n / 31680
    let m := 3960 * t
    piTailRev n (4 * m + 4 * j + oddSlot t j kind) =
      if kind = 0 then 4 * (m - 1 - j) + 3
      else if kind = 1 then 4 * m + 4 * j + 1
      else if kind = 2 then
        if j < 3600 * t then 4 * j + 1 else 4 * (3600 * t + m - 1 - j) + 1
      else
        if j < 3600 * t then 4 * m + 4 * (m - 1 - j) + 3
        else 4 * m + 4 * (m - 1 - (3600 * t + m - 1 - j)) + 3 := by
  dsimp only
  rw [piTailRev_O4_at n j (oddSlot (n / 31680) j kind) hj (oddSlot_lt _ _ _)]
  unfold oddSlot; dsimp only
  by_cases hp1 : j < 1980 * (n / 31680)
  · have hp2 : j < 3600 * (n / 31680) := by omega
    simp only [hp1, hp2, ↓reduceIte]
    have hc : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  · by_cases hp2 : j < 3600 * (n / 31680)
    · simp only [hp1, hp2, ↓reduceIte]
      have hc : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp
    · simp only [hp1, hp2, ↓reduceIte]
      have hc : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp

theorem piTailRev_piTailRevPos (n y : Nat) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    piTailRev n (piTailRevPos n y) = y := by
  unfold piTailRevPos; dsimp only
  by_cases hgt : y > 8 * (3960 * (n / 31680))
  · simp only [hgt, ↓reduceIte]
    unfold piTailRev; dsimp only
    have h1 : ¬ (y - 1) < 2 * (3960 * (n / 31680)) := by omega
    have h2 : ¬ (y - 1) < 4 * (3960 * (n / 31680)) := by omega
    have h3 : ¬ (y - 1) < 8 * (3960 * (n / 31680)) := by omega
    simp only [h1, h2, h3, ↓reduceIte]; omega
  · simp only [hgt, ↓reduceIte]
    by_cases hev : y % 2 = 0
    · simp only [hev, ↓reduceIte]
      by_cases hlo : y ≤ 4 * (3960 * (n / 31680))
      · simp only [hlo, ↓reduceIte]
        by_cases hm4 : y % 4 = 2
        · simp only [hm4, ↓reduceIte]; unfold piTailRev; dsimp only
          have ha : 2 * (3960 * (n / 31680) - 1 - (y - 2) / 4) < 2 * (3960 * (n / 31680)) := by omega
          have hb : (2 * (3960 * (n / 31680) - 1 - (y - 2) / 4)) % 2 = 0 := by omega
          simp only [ha, hb, ↓reduceIte]; omega
        · simp only [hm4, ↓reduceIte]; unfold piTailRev; dsimp only
          have ha : 2 * ((y - 4) / 4) + 1 < 2 * (3960 * (n / 31680)) := by omega
          have hb : ¬ (2 * ((y - 4) / 4) + 1) % 2 = 0 := by omega
          simp only [ha, hb, ↓reduceIte]; omega
      · simp only [hlo, ↓reduceIte]
        by_cases hm4 : (y - 4 * (3960 * (n / 31680))) % 4 = 2
        · simp only [hm4, ↓reduceIte]; unfold piTailRev; dsimp only
          have ha : ¬ 2 * (3960 * (n / 31680)) + 2 * (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 2) / 4) < 2 * (3960 * (n / 31680)) := by omega
          have hb : 2 * (3960 * (n / 31680)) + 2 * (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 2) / 4) < 4 * (3960 * (n / 31680)) := by omega
          have hc : (2 * (3960 * (n / 31680)) + 2 * (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 2) / 4) - 2 * (3960 * (n / 31680))) % 2 = 0 := by omega
          simp only [ha, hb, hc, ↓reduceIte]; omega
        · simp only [hm4, ↓reduceIte]; unfold piTailRev; dsimp only
          have ha : ¬ 2 * (3960 * (n / 31680)) + 2 * ((y - 4 * (3960 * (n / 31680)) - 4) / 4) + 1 < 2 * (3960 * (n / 31680)) := by omega
          have hb : 2 * (3960 * (n / 31680)) + 2 * ((y - 4 * (3960 * (n / 31680)) - 4) / 4) + 1 < 4 * (3960 * (n / 31680)) := by omega
          have hc : ¬ (2 * (3960 * (n / 31680)) + 2 * ((y - 4 * (3960 * (n / 31680)) - 4) / 4) + 1 - 2 * (3960 * (n / 31680))) % 2 = 0 := by omega
          simp only [ha, hb, hc, ↓reduceIte]; omega
    · simp only [hev, ↓reduceIte]
      by_cases hlo : y ≤ 4 * (3960 * (n / 31680))
      · simp only [hlo, ↓reduceIte]
        by_cases hm4 : y % 4 = 3
        · simp only [hm4, ↓reduceIte]
          rw [piTailRev_O4_oddSlot n _ 0 (by omega) (by omega)]; simp only [↓reduceIte]; omega
        · simp only [hm4, ↓reduceIte]
          by_cases hk : (y - 1) / 4 < 3600 * (n / 31680)
          · simp only [hk, ↓reduceIte]
            rw [piTailRev_O4_oddSlot n _ 2 (by omega) (by omega)]
            simp only [hk, ↓reduceIte]; simp; omega
          · simp only [hk, ↓reduceIte]
            rw [piTailRev_O4_oddSlot n _ 2 (by omega) (by omega)]
            have hjnot : ¬ (3600 * (n / 31680) + 3960 * (n / 31680) - 1 - (y - 1) / 4) < 3600 * (n / 31680) := by omega
            simp only [hjnot, ↓reduceIte]; simp; omega
      · simp only [hlo, ↓reduceIte]
        by_cases hm4 : (y - 4 * (3960 * (n / 31680))) % 4 = 1
        · simp only [hm4, ↓reduceIte]
          rw [piTailRev_O4_oddSlot n _ 1 (by omega) (by omega)]; simp; omega
        · simp only [hm4, ↓reduceIte]
          by_cases hk : 3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 3) / 4 < 3600 * (n / 31680)
          · simp only [hk, ↓reduceIte]
            rw [piTailRev_O4_oddSlot n _ 3 (by omega) (by omega)]
            simp only [hk, ↓reduceIte]; simp; omega
          · simp only [hk, ↓reduceIte]
            rw [piTailRev_O4_oddSlot n _ 3 (by omega) (by omega)]
            have hjnot : ¬ (3600 * (n / 31680) + 3960 * (n / 31680) - 1 -
                (3960 * (n / 31680) - 1 - (y - 4 * (3960 * (n / 31680)) - 3) / 4)) < 3600 * (n / 31680) := by omega
            simp only [hjnot, ↓reduceIte]; simp; omega

theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj f hinj htail⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnot (hinj y x hfy ▸ hy)

/-- Pigeonhole on `{0, ..., n-1}`: a surjection from `{0, ..., n-1}` onto `{1, ..., n}` is injective! -/
theorem inj_of_surj_fin (n : Nat) (f : Nat → Nat)
    (hsurj : ∀ y, 1 ≤ y → y ≤ n → ∃ i, i < n ∧ f i = y) :
    ∀ i j, i < n → j < n → f i = f j → i = j := by
  intro i j hi hj heq
  by_cases hne : i = j
  · exact hne
  · exfalso
    let dom := (List.range n).erase j
    let vals := dom.map f
    have hmem_all : ∀ y ∈ (List.range n).map (· + 1), y ∈ vals := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
      have hklt : k < n := List.mem_range.mp hk
      rcases hsurj (k + 1) (by omega) (by omega) with ⟨p, hpn, hfp⟩
      by_cases hpj : p = j
      · subst hpj
        have hi_dom : i ∈ dom := List.mem_erase_of_ne hne |>.mpr (List.mem_range.mpr hi)
        exact List.mem_map.mpr ⟨i, hi_dom, by omega⟩
      · have hp_dom : p ∈ dom := List.mem_erase_of_ne hpj |>.mpr (List.mem_range.mpr hpn)
        exact List.mem_map.mpr ⟨p, hp_dom, hfp⟩
    have hnd : ((List.range n).map (· + 1)).Nodup :=
      nodup_map_inj (· + 1) (fun a b hab => by omega) List.nodup_range
    have hle := length_le_of_nodup_subset hnd hmem_all
    have hlen1 : ((List.range n).map (· + 1)).length = n := by simp
    have hlen2 : vals.length = n - 1 := by
      simp only [vals, dom, List.length_map]
      rw [List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range]
    omega

theorem piTailRev_isPerm (n : Nat) : IsPerm n (piTailRev n) := by
  have hrng := piTailRev_range n
  have hsurj : ∀ y, 1 ≤ y → y ≤ n → ∃ i, i < n ∧ piTailRev n i = y :=
    fun y hy1 hyn => ⟨piTailRevPos n y, piTailRevPos_lt n y hy1 hyn, piTailRev_piTailRevPos n y hy1 hyn⟩
  exact ⟨hrng, inj_of_surj_fin n (piTailRev n) hsurj, hsurj⟩

-- ============================================================================
-- SECTION 3: EXACT CLOSED-FORM PREFIX SUMS FOR ALL 11 FAMILIES
-- ============================================================================

private theorem piTailRev_L0 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    piTailRev n (2 * i) = 4 * (3960 * (n / 31680) - 1 - i) + 2 := by
  unfold piTailRev; dsimp only
  have h1 : 2 * i < 2 * (3960 * (n / 31680)) := by omega
  have h2 : (2 * i) % 2 = 0 := by omega
  have h3 : (2 * i) / 2 = i := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem piTailRev_L1 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    piTailRev n (2 * i + 1) = 4 * i + 4 := by
  unfold piTailRev; dsimp only
  have h1 : 2 * i + 1 < 2 * (3960 * (n / 31680)) := by omega
  have h2 : ¬ (2 * i + 1) % 2 = 0 := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem piTailRev_H0 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    piTailRev n (2 * (3960 * (n / 31680)) + 2 * i) =
      4 * (3960 * (n / 31680)) + 4 * (3960 * (n / 31680) - 1 - i) + 2 := by
  unfold piTailRev; dsimp only
  have h1 : ¬ 2 * (3960 * (n / 31680)) + 2 * i < 2 * (3960 * (n / 31680)) := by omega
  have h2 : 2 * (3960 * (n / 31680)) + 2 * i < 4 * (3960 * (n / 31680)) := by omega
  have h3 : (2 * (3960 * (n / 31680)) + 2 * i - 2 * (3960 * (n / 31680))) % 2 = 0 := by omega
  have h4 : (2 * (3960 * (n / 31680)) + 2 * i - 2 * (3960 * (n / 31680))) / 2 = i := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

private theorem piTailRev_H1 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    piTailRev n (2 * (3960 * (n / 31680)) + 2 * i + 1) =
      4 * (3960 * (n / 31680)) + 4 * i + 4 := by
  unfold piTailRev; dsimp only
  have h1 : ¬ 2 * (3960 * (n / 31680)) + 2 * i + 1 < 2 * (3960 * (n / 31680)) := by omega
  have h2 : 2 * (3960 * (n / 31680)) + 2 * i + 1 < 4 * (3960 * (n / 31680)) := by omega
  have h3 : ¬ (2 * (3960 * (n / 31680)) + 2 * i + 1 - 2 * (3960 * (n / 31680))) % 2 = 0 := by omega
  have h4 : (2 * (3960 * (n / 31680)) + 2 * i + 1 - 2 * (3960 * (n / 31680))) / 2 = i := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

theorem pref_L0 (n i : Nat) (hi : i ≤ 3960 * (n / 31680)) :
    prefSum (piTailRev n) (2 * i) = (4 * (3960 * (n / 31680)) + 2) * i := by
  induction i with
  | zero => simp [prefSum, rangeSum]
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]
    simp only [Nat.zero_add]
    rw [ih (by omega), piTailRev_L0 n k (by omega), piTailRev_L1 n k (by omega)]
    grind

theorem pref_L1 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    (prefSum (piTailRev n) (2 * i + 1) : Int) =
      (4 * (3960 * (n / 31680) : Int) - 2) * (i : Int) + 4 * (3960 * (n / 31680) : Int) - 2 := by
  have h0 := pref_L0 n i (by omega)
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piTailRev_L0 n i hi]
  have hm : 1 ≤ 3960 * (n / 31680) - i := by omega
  grind

theorem pref_H0 (n i : Nat) (hi : i ≤ 3960 * (n / 31680)) :
    let m := 3960 * (n / 31680)
    prefSum (piTailRev n) (2 * m + 2 * i) =
      (4 * m * m + 2 * m) + (12 * m + 2) * i := by
  dsimp only
  induction i with
  | zero =>
    have h := pref_L0 n (3960 * (n / 31680)) (Nat.le_refl _)
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [h]; grind
  | succ k ih =>
    let m := 3960 * (n / 31680)
    have hstep : 2 * m + 2 * (k + 1) = (2 * m + 2 * k + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega), piTailRev_H0 n k (by omega), piTailRev_H1 n k (by omega)]
    grind

theorem pref_H1 (n i : Nat) (hi : i < 3960 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (2 * (3960 * (n / 31680)) + 2 * i + 1) : Int) =
      4 * m * m + 10 * m - 2 + (12 * m - 2) * (i : Int) := by
  dsimp only
  have h0 := pref_H0 n i (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  rw [h0, piTailRev_H0 n i hi]
  have hm : 1 ≤ 3960 * (n / 31680) - i := by omega
  grind

theorem pref_Oev (n k : Nat) (hk : k ≤ 2 * (3960 * (n / 31680))) :
    let m := 3960 * (n / 31680)
    prefSum (piTailRev n) (4 * m + 2 * k) =
      16 * m * m + 4 * m + 8 * m * k := by
  dsimp only
  induction k with
  | zero =>
    have h := pref_H0 n (3960 * (n / 31680)) (Nat.le_refl _)
    dsimp only at h
    have heq : 4 * (3960 * (n / 31680)) + 2 * 0 = 2 * (3960 * (n / 31680)) + 2 * (3960 * (n / 31680)) := by omega
    rw [heq, h]; grind
  | succ s ih =>
    let t := n / 31680
    let m := 3960 * t
    have hstep : 4 * m + 2 * (s + 1) = (4 * m + 2 * s + 1) + 1 := by omega
    unfold prefSum at ih ⊢
    rw [hstep, rangeSum, rangeSum]; simp only [Nat.zero_add]
    rw [ih (by omega)]
    let j := s / 2
    have hj : j < m := by omega
    by_cases hev : s % 2 = 0
    · have hb : 4 * m + 2 * s + 1 = 4 * m + 4 * j + 1 := by omega
      have ha : 4 * m + 2 * s = 4 * m + 4 * j + 0 := by omega
      rw [hb, ha, piTailRev_O4_at n j 0 hj (by omega), piTailRev_O4_at n j 1 hj (by omega)]
      dsimp only
      repeat (first | grind | split)
    · have hb : 4 * m + 2 * s + 1 = 4 * m + 4 * j + 3 := by omega
      have ha : 4 * m + 2 * s = 4 * m + 4 * j + 2 := by omega
      rw [hb, ha, piTailRev_O4_at n j 2 hj (by omega), piTailRev_O4_at n j 3 hj (by omega)]
      dsimp only
      repeat (first | grind | split)

theorem pref_O1p1 (n j : Nat) (hj : j < 1980 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 1) : Int) =
      16 * m * m + 8 * m + 1 + (16 * m + 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 2 * (2 * j) := by omega
  have heq0 : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 4 * j + 0 := by omega
  rw [heq, h0, ← heq, heq0, piTailRev_O4_at n j 0 (by omega) (by omega)]
  dsimp only; simp only [hj, ↓reduceIte]; grind

theorem pref_O3p1 (n j : Nat) (hj : j < 1980 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 3) : Int) =
      16 * m * m + 20 * m - 1 + (16 * m - 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j + 1) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  have hstep : 4 * (3960 * (n / 31680)) + 4 * j + 3 = (4 * (3960 * (n / 31680)) + 4 * j + 2) + 1 := by omega
  rw [hstep, rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j + 2 = 4 * (3960 * (n / 31680)) + 2 * (2 * j + 1) := by omega
  rw [heq, h0, ← heq, piTailRev_O4_at n j 2 (by omega) (by omega)]
  dsimp only; simp only [hj, ↓reduceIte]
  have hm : 1 ≤ 3960 * (n / 31680) - j := by omega
  grind

theorem pref_O1p2 (n j : Nat) (hj1 : 1980 * (n / 31680) ≤ j) (hj2 : j < 3600 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 1) : Int) =
      16 * m * m + 12 * m - 1 + (16 * m - 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 2 * (2 * j) := by omega
  have heq0 : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 4 * j + 0 := by omega
  rw [heq, h0, ← heq, heq0, piTailRev_O4_at n j 0 (by omega) (by omega)]
  dsimp only
  have hnot1 : ¬ j < 1980 * (n / 31680) := by omega
  simp only [hnot1, hj2, ↓reduceIte]
  have hm : 1 ≤ 3960 * (n / 31680) - j := by omega
  grind

theorem pref_O3p2 (n j : Nat) (hj1 : 1980 * (n / 31680) ≤ j) (hj2 : j < 3600 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 3) : Int) =
      16 * m * m + 16 * m + 1 + (16 * m + 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j + 1) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  have hstep : 4 * (3960 * (n / 31680)) + 4 * j + 3 = (4 * (3960 * (n / 31680)) + 4 * j + 2) + 1 := by omega
  rw [hstep, rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j + 2 = 4 * (3960 * (n / 31680)) + 2 * (2 * j + 1) := by omega
  rw [heq, h0, ← heq, piTailRev_O4_at n j 2 (by omega) (by omega)]
  dsimp only
  have hnot1 : ¬ j < 1980 * (n / 31680) := by omega
  simp only [hnot1, hj2, ↓reduceIte]; grind

theorem pref_O1p3 (n j : Nat) (hj1 : 3600 * (n / 31680) ≤ j) (hj2 : j < 3960 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 1) : Int) =
      16 * m * m + 8 * m - 1 + (16 * m - 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  rw [rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 2 * (2 * j) := by omega
  have heq0 : 4 * (3960 * (n / 31680)) + 4 * j = 4 * (3960 * (n / 31680)) + 4 * j + 0 := by omega
  rw [heq, h0, ← heq, heq0, piTailRev_O4_at n j 0 (by omega) (by omega)]
  dsimp only
  have hnot1 : ¬ j < 1980 * (n / 31680) := by omega
  have hnot2 : ¬ j < 3600 * (n / 31680) := by omega
  simp only [hnot1, hnot2, ↓reduceIte]
  have hm : 1 ≤ 3960 * (n / 31680) - j := by omega
  grind

theorem pref_O3p3 (n j : Nat) (hj1 : 3600 * (n / 31680) ≤ j) (hj2 : j < 3960 * (n / 31680)) :
    let m : Int := 3960 * (n / 31680)
    let m11 : Int := 360 * (n / 31680)
    (prefSum (piTailRev n) (4 * (3960 * (n / 31680)) + 4 * j + 3) : Int) =
      16 * m * m + 216 * m11 - 3 + (16 * m - 4) * (j : Int) := by
  dsimp only
  have h0 := pref_Oev n (2 * j + 1) (by omega)
  dsimp only at h0
  unfold prefSum at h0 ⊢
  have hstep : 4 * (3960 * (n / 31680)) + 4 * j + 3 = (4 * (3960 * (n / 31680)) + 4 * j + 2) + 1 := by omega
  rw [hstep, rangeSum]; simp only [Nat.zero_add]
  have heq : 4 * (3960 * (n / 31680)) + 4 * j + 2 = 4 * (3960 * (n / 31680)) + 2 * (2 * j + 1) := by omega
  rw [heq, h0, ← heq, piTailRev_O4_at n j 2 (by omega) (by omega)]
  dsimp only
  have hnot1 : ¬ j < 1980 * (n / 31680) := by omega
  have hnot2 : ¬ j < 3600 * (n / 31680) := by omega
  simp only [hnot1, hnot2, ↓reduceIte]
  have hm : 1 + j ≤ 3600 * (n / 31680) + 3960 * (n / 31680) := by omega
  grind

-- ============================================================================
-- SECTION 4: FAMILY EVALUATION & UNIVERSAL AFFINE WITNESS SOUNDNESS
-- ============================================================================

/-- The 11 piecewise-linear prefix-sum families of `piTailRev`.
    `B11` is the coefficient of `m11 = m / 11 = 360 * t`. -/
structure FamSpec where
  id     : Nat
  grp    : Nat   -- 0 = L, 1 = H, 2 = O
  A      : Int   -- coefficient of m^2
  B11    : Int   -- coefficient of m11 = m / 11
  C      : Int   -- constant offset
  D      : Int   -- coefficient of m * idx
  E      : Int   -- coefficient of idx
  loS    : Nat   -- idx >= loS * t
  hiS    : Nat   -- idx <  hiS * t
  pbase  : Nat   -- pos = pbase * m + pslope * idx + poff
  pslope : Nat
  poff   : Nat
  deriving Repr

def famOfId : Nat → FamSpec
  | 0  => ⟨0,  0,  0,   0,  0,  4,  2,    0, 3960, 0, 2, 0⟩
  | 1  => ⟨1,  0,  0,  44, -2,  4, -2,    0, 3960, 0, 2, 1⟩
  | 2  => ⟨2,  1,  4,  22,  0, 12,  2,    0, 3960, 2, 2, 0⟩
  | 3  => ⟨3,  1,  4, 110, -2, 12, -2,    0, 3960, 2, 2, 1⟩
  | 4  => ⟨4,  2, 16,  44,  0,  8,  0,    0, 7920, 4, 2, 0⟩
  | 5  => ⟨5,  2, 16,  88,  1, 16,  4,    0, 1980, 4, 4, 1⟩
  | 6  => ⟨6,  2, 16, 220, -1, 16, -4,    0, 1980, 4, 4, 3⟩
  | 7  => ⟨7,  2, 16, 132, -1, 16, -4, 1980, 3600, 4, 4, 1⟩
  | 8  => ⟨8,  2, 16, 176,  1, 16,  4, 1980, 3600, 4, 4, 3⟩
  | 9  => ⟨9,  2, 16,  88, -1, 16, -4, 3600, 3960, 4, 4, 1⟩
  | _  => ⟨10, 2, 16, 216, -3, 16, -4, 3600, 3960, 4, 4, 3⟩

def famPos (f : FamSpec) (t idx : Nat) : Nat :=
  f.pbase * (3960 * t) + f.pslope * idx + f.poff

def famVal (f : FamSpec) (t idx : Nat) : Int :=
  let m : Int := 3960 * t
  let m11 : Int := 360 * t
  f.A * m * m + f.B11 * m11 + f.C + (f.D * m + f.E) * (idx : Int)

theorem fam_eval (fid n idx : Nat) (hfid : fid < 11)
    (hlo : (famOfId fid).loS * (n / 31680) ≤ idx)
    (hhi : idx < (famOfId fid).hiS * (n / 31680)) :
    (prefSum (piTailRev n) (famPos (famOfId fid) (n / 31680) idx) : Int) =
      famVal (famOfId fid) (n / 31680) idx ∧
    famPos (famOfId fid) (n / 31680) idx ≤ n := by
  have hc : fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 ∨ fid = 4 ∨ fid = 5 ∨
            fid = 6 ∨ fid = 7 ∨ fid = 8 ∨ fid = 9 ∨ fid = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_L0 n idx (by omega)
    constructor
    · have hp : 0 * (3960 * (n / 31680)) + 2 * idx + 0 = 2 * idx := by omega
      rw [hp, h]; grind
    · omega
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_L1 n idx (by omega)
    constructor
    · have hp : 0 * (3960 * (n / 31680)) + 2 * idx + 1 = 2 * idx + 1 := by omega
      rw [hp, h]; grind
    · omega
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_H0 n idx (by omega); dsimp only at h
    constructor
    · have hp : 2 * (3960 * (n / 31680)) + 2 * idx + 0 = 2 * (3960 * (n / 31680)) + 2 * idx := by omega
      rw [hp, h]; grind
    · omega
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_H1 n idx (by omega); dsimp only at h
    constructor
    · rw [h]; grind
    · omega
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_Oev n idx (by omega); dsimp only at h
    constructor
    · have hp : 4 * (3960 * (n / 31680)) + 2 * idx + 0 = 4 * (3960 * (n / 31680)) + 2 * idx := by omega
      rw [hp, h]; grind
    · omega
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O1p1 n idx (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O3p1 n idx (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O1p2 n idx (by omega) (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O3p2 n idx (by omega) (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O1p3 n idx (by omega) (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩
  · simp only [famOfId, famPos, famVal] at hlo hhi ⊢
    have h := pref_O3p3 n idx (by omega) (by omega); dsimp only at h
    exact ⟨by rw [h]; grind, by omega⟩

theorem famPos_lt_of_grp_lt (uid vid t i j : Nat)
    (hu : uid < 11) (hv : vid < 11)
    (hgrp : (famOfId uid).grp < (famOfId vid).grp)
    (hi : i < (famOfId uid).hiS * t) :
    famPos (famOfId uid) t i < famPos (famOfId vid) t j := by
  have hcu : uid = 0 ∨ uid = 1 ∨ uid = 2 ∨ uid = 3 ∨ uid = 4 ∨ uid = 5 ∨
             uid = 6 ∨ uid = 7 ∨ uid = 8 ∨ uid = 9 ∨ uid = 10 := by omega
  have hcv : vid = 0 ∨ vid = 1 ∨ vid = 2 ∨ vid = 3 ∨ vid = 4 ∨ vid = 5 ∨
             vid = 6 ∨ vid = 7 ∨ vid = 8 ∨ vid = 9 ∨ vid = 10 := by omega
  rcases hcu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [famOfId, famPos] at hgrp hi ⊢ <;> omega

theorem famPos_lt_of_same_grp (uid vid t i j : Nat)
    (hu : uid < 11) (hv : vid < 11)
    (hgrp : (famOfId uid).grp = (famOfId vid).grp)
    (hstep : (famOfId uid).pslope * i + (famOfId uid).poff <
             (famOfId vid).pslope * j + (famOfId vid).poff) :
    famPos (famOfId uid) t i < famPos (famOfId vid) t j := by
  have hcu : uid = 0 ∨ uid = 1 ∨ uid = 2 ∨ uid = 3 ∨ uid = 4 ∨ uid = 5 ∨
             uid = 6 ∨ uid = 7 ∨ uid = 8 ∨ uid = 9 ∨ uid = 10 := by omega
  have hcv : vid = 0 ∨ vid = 1 ∨ vid = 2 ∨ vid = 3 ∨ vid = 4 ∨ vid = 5 ∨
             vid = 6 ∨ vid = 7 ∨ vid = 8 ∨ vid = 9 ∨ vid = 10 := by omega
  rcases hcu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [famOfId, famPos] at hgrp hstep ⊢ <;> omega

/-- Specification of one affine pair witness `(U, V, delta)`. -/
structure WitnessSpec where
  uid   : Nat
  vid   : Nat
  delta : Int
  d2    : Nat   -- 2-power part of |det| (4, 8, or 32)
  d3    : Nat   -- 3-part of |det| (1 or 3)
  d5    : Nat   -- 5-part of |det| (1 or 5)
  deriving Repr

def wAl (w : WitnessSpec) : Int := (famOfId w.vid).D / 4
def wBe (w : WitnessSpec) : Int := (famOfId w.uid).D / 4
def wGa (w : WitnessSpec) : Int := ((famOfId w.vid).A - (famOfId w.uid).A) / 4
def wdB11 (w : WitnessSpec) : Int := (famOfId w.vid).B11 - (famOfId w.uid).B11
def wdC (w : WitnessSpec) : Int := (famOfId w.vid).C - (famOfId w.uid).C
def wEV (w : WitnessSpec) : Int := (famOfId w.vid).E
def wEU (w : WitnessSpec) : Int := (famOfId w.uid).E
def wDet (w : WitnessSpec) : Int := wBe w * wEV w - wAl w * wEU w
def wSgn (w : WitnessSpec) : Int := if 0 < wDet w then 1 else -1
def wAbsDet (w : WitnessSpec) : Int := wSgn w * wDet w

def wSlackI (w : WitnessSpec) : Int :=
  let BI := wSgn w * wAl w; let AI := -wSgn w * wEV w
  ((if BI != 0 then BI.natAbs else AI.natAbs) * 256 : Nat)

def wSlackJ (w : WitnessSpec) : Int :=
  let BJ := wSgn w * wBe w; let AJ := -wSgn w * wEU w
  ((if BJ != 0 then BJ.natAbs else AJ.natAbs) * 256 : Nat)

def wSlackP (w : WitnessSpec) : Int :=
  let u := famOfId w.uid; let v := famOfId w.vid
  let AP := (u.pslope : Int) * (-wSgn w * wEV w) - (v.pslope : Int) * (-wSgn w * wEU w)
  let BP := (u.pslope : Int) * (wSgn w * wAl w) - (v.pslope : Int) * (wSgn w * wBe w)
  ((if BP != 0 then BP.natAbs else AP.natAbs) * 256 : Nat)

def wStructOk (w : WitnessSpec) : Bool :=
  let u := famOfId w.uid; let v := famOfId w.vid
  (w.uid < 11) && (w.vid < 11) && (wDet w != 0) && (0 < wAbsDet w) &&
  (4 * wAl w == v.D) && (4 * wBe w == u.D) && (4 * wGa w == v.A - u.A)

def wModOk (w : WitnessSpec) : Bool :=
  (w.d2 * w.d3 * w.d5 == (wAbsDet w).natAbs) &&
  (w.d2 == 4 || w.d2 == 8 || w.d2 == 32) &&
  (w.d3 == 1 || w.d3 == 3) && (w.d5 == 1 || w.d5 == 5) &&
  !(w.d3 == 3 && w.d5 == 5) &&
  (if w.d2 == 32 then (wAl w % 4 == 0 && wBe w % 4 == 0 && wEV w % 4 == 0 && wEU w % 4 == 0) else true)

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
  wStructOk w && wModOk w && wSlackOk w

/-- Congruence check modulo `modD` for residue pair `(q0, r0)`. -/
def wHitsMod (w : WitnessSpec) (q0 r0 : Int) (modD : Int) : Bool :=
  let qp := q0 - w.delta
  let rp := r0 - wdC w
  ((wAl w * rp - wEV w * qp) % modD == 0) &&
  ((wBe w * rp - wEU w * qp) % modD == 0)

/-- Exact signed macro numerator for `I * |det|` at `(q, r)` with scale `t` (`m = 3960 * t`, `m11 = 360 * t`). -/
def wMacroI (w : WitnessSpec) (t : Nat) (q r : Int) : Int :=
  let m : Int := 3960 * t
  let m11 : Int := 360 * t
  wSgn w * (wAl w * (r + (44 * w.delta - wdB11 w) * m11) - wEV w * (q - wGa w * m))

/-- Exact signed macro numerator for `J * |det|` at `(q, r)` with scale `t` (`m = 3960 * t`, `m11 = 360 * t`). -/
def wMacroJ (w : WitnessSpec) (t : Nat) (q r : Int) : Int :=
  let m : Int := 3960 * t
  let m11 : Int := 360 * t
  wSgn w * (wBe w * (r + (44 * w.delta - wdB11 w) * m11) - wEU w * (q - wGa w * m))

/-- Macro bounds check for witness `w` at a single point `(q, r)` at scale `t = 1`. -/
def wCornerOk (w : WitnessSpec) (q r : Int) : Bool :=
  let u := famOfId w.uid
  let v := famOfId w.vid
  let ad := wAbsDet w
  let mI := wMacroI w 1 q r
  let mJ := wMacroJ w 1 q r
  let okI := ((u.loS : Int) * ad <= mI) && (mI <= (u.hiS : Int) * ad)
  let okJ := ((v.loS : Int) * ad <= mJ) && (mJ <= (v.hiS : Int) * ad)
  let okP := if u.grp == v.grp then ((u.pslope : Int) * mI <= (v.pslope : Int) * mJ) else true
  okI && okJ && okP

private theorem int_mul_emod_zero (k d : Int) : (d * k) % d = 0 := by
  rw [Int.mul_comm]; exact Int.mul_emod_left k d

private theorem linear_mod_congr (a b r1 r2 q1 q2 d : Int)
    (hr : (r1 - r2) % d = 0) (hq : (q1 - q2) % d = 0)
    (h2 : (a * r2 - b * q2) % d = 0) :
    (a * r1 - b * q1) % d = 0 := by
  have hrk : d * ((r1 - r2) / d) = r1 - r2 := by
    have := Int.mul_ediv_add_emod (r1 - r2) d; omega
  have hqk : d * ((q1 - q2) / d) = q1 - q2 := by
    have := Int.mul_ediv_add_emod (q1 - q2) d; omega
  have h2k : d * ((a * r2 - b * q2) / d) = a * r2 - b * q2 := by
    have := Int.mul_ediv_add_emod (a * r2 - b * q2) d; omega
  have hexp : a * r1 - b * q1 =
      d * ((a * r2 - b * q2) / d + a * ((r1 - r2) / d) - b * ((q1 - q2) / d)) := by
    grind
  rw [hexp]; exact int_mul_emod_zero _ d

private theorem linear_mod_32 (a b r1 r2 q1 q2 : Int)
    (ha : a % 4 = 0) (hb : b % 4 = 0)
    (hr : (r1 - r2) % 8 = 0) (hq : (q1 - q2) % 8 = 0)
    (h2 : (a * r2 - b * q2) % 32 = 0) :
    (a * r1 - b * q1) % 32 = 0 := by
  have hak : 4 * (a / 4) = a := by have := Int.mul_ediv_add_emod a 4; omega
  have hbk : 4 * (b / 4) = b := by have := Int.mul_ediv_add_emod b 4; omega
  have hrk : 8 * ((r1 - r2) / 8) = r1 - r2 := by have := Int.mul_ediv_add_emod (r1 - r2) 8; omega
  have hqk : 8 * ((q1 - q2) / 8) = q1 - q2 := by have := Int.mul_ediv_add_emod (q1 - q2) 8; omega
  have h2k : 32 * ((a * r2 - b * q2) / 32) = a * r2 - b * q2 := by
    have := Int.mul_ediv_add_emod (a * r2 - b * q2) 32; omega
  have hexp : a * r1 - b * q1 =
      32 * ((a * r2 - b * q2) / 32 + (a / 4) * ((r1 - r2) / 8) - (b / 4) * ((q1 - q2) / 8)) := by
    grind
  rw [hexp]; exact int_mul_emod_zero _ 32

private theorem diff_mod_of_m360 (x c k : Int) (t : Nat) (d : Int)
    (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 8) (hx : (x - c) % d = 0) :
    ((x + k * (360 * (t : Int))) - c) % d = 0 := by
  have hm : (360 * (t : Int)) % d = 0 := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hxk : d * ((x - c) / d) = x - c := by have := Int.mul_ediv_add_emod (x - c) d; omega
  have hmk : d * ((360 * (t : Int)) / d) = 360 * (t : Int) := by
    have := Int.mul_ediv_add_emod (360 * (t : Int)) d; omega
  have hexp : (x + k * (360 * (t : Int))) - c =
      d * ((x - c) / d + k * ((360 * (t : Int)) / d)) := by grind
  rw [hexp]; exact int_mul_emod_zero _ d

private theorem dvd_mul_235 (x : Int) (d2 d3 d5 : Nat)
    (hd2 : d2 = 4 ∨ d2 = 8 ∨ d2 = 32)
    (hd3 : d3 = 1 ∨ d3 = 3) (hd5 : d5 = 1 ∨ d5 = 5)
    (h2 : x % (d2 : Int) = 0) (h3 : x % (d3 : Int) = 0) (h5 : x % (d5 : Int) = 0) :
    x % ((d2 * d3 * d5 : Nat) : Int) = 0 := by
  rcases hd2 with rfl | rfl | rfl <;>
  rcases hd3 with rfl | rfl <;>
  rcases hd5 with rfl | rfl <;> omega

/-- Modular divisibility half of witness soundness. -/
private theorem witness_div_ok (w : WitnessSpec) (t q r : Nat)
    (hmod : wModOk w = true) (hadpos : 0 < wAbsDet w)
    (hc2 : wHitsMod w ((q % 8 : Nat) : Int) ((r % 8 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true) :
    let m : Int := 3960 * t
    let m11 : Int := 360 * t
    let qp : Int := (q : Int) - wGa w * m - w.delta
    let rp : Int := (r : Int) + (44 * w.delta - wdB11 w) * m11 - wdC w
    (wAl w * rp - wEV w * qp) % wAbsDet w = 0 ∧
    (wBe w * rp - wEU w * qp) % wAbsDet w = 0 := by
  dsimp only
  unfold wModOk at hmod
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hmod
  rcases hmod with ⟨⟨⟨⟨⟨hdprod, hd2c⟩, hd3c⟩, hd5c⟩, _⟩, hd32⟩
  let m : Int := 3960 * t
  let m11 : Int := 360 * t
  let qp : Int := (q : Int) - wGa w * m - w.delta
  let rp : Int := (r : Int) + (44 * w.delta - wdB11 w) * m11 - wdC w
  have hmod2 : (wAl w * rp - wEV w * qp) % (w.d2 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d2 : Int) = 0 := by
    unfold wHitsMod at hc2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc2
    rcases hd2c with (h2 | h2) | h2
    · rw [h2] at hc2 ⊢
      have hq4 : (qp - (((q % 8 : Nat) : Int) - w.delta)) % 4 = 0 := by
        have : qp - (((q % 8 : Nat) : Int) - w.delta) = ((q : Int) + (-11 * wGa w) * (360 * (t : Int))) - ((q % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 q ((q % 8 : Nat) : Int) (-11 * wGa w) t 4 (Or.inr (Or.inl rfl)) (by omega)
      have hr4 : (rp - (((r % 8 : Nat) : Int) - wdC w)) % 4 = 0 := by
        have : rp - (((r % 8 : Nat) : Int) - wdC w) = ((r : Int) + (44 * w.delta - wdB11 w) * (360 * (t : Int))) - ((r % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 r ((r % 8 : Nat) : Int) (44 * w.delta - wdB11 w) t 4 (Or.inr (Or.inl rfl)) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 4 hr4 hq4 hc2.1, linear_mod_congr _ _ _ _ _ _ 4 hr4 hq4 hc2.2⟩
    · rw [h2] at hc2 ⊢
      have hq8 : (qp - (((q % 8 : Nat) : Int) - w.delta)) % 8 = 0 := by
        have : qp - (((q % 8 : Nat) : Int) - w.delta) = ((q : Int) + (-11 * wGa w) * (360 * (t : Int))) - ((q % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 q ((q % 8 : Nat) : Int) (-11 * wGa w) t 8 (Or.inr (Or.inr (Or.inr rfl))) (by omega)
      have hr8 : (rp - (((r % 8 : Nat) : Int) - wdC w)) % 8 = 0 := by
        have : rp - (((r % 8 : Nat) : Int) - wdC w) = ((r : Int) + (44 * w.delta - wdB11 w) * (360 * (t : Int))) - ((r % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 r ((r % 8 : Nat) : Int) (44 * w.delta - wdB11 w) t 8 (Or.inr (Or.inr (Or.inr rfl))) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 8 hr8 hq8 hc2.1, linear_mod_congr _ _ _ _ _ _ 8 hr8 hq8 hc2.2⟩
    · rw [h2] at hc2 hd32 ⊢
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hd32
      rcases hd32 with ⟨⟨⟨hal4m, hbe4m⟩, hEV4m⟩, hEU4m⟩
      have hq8 : (qp - (((q % 8 : Nat) : Int) - w.delta)) % 8 = 0 := by
        have : qp - (((q % 8 : Nat) : Int) - w.delta) = ((q : Int) + (-11 * wGa w) * (360 * (t : Int))) - ((q % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 q ((q % 8 : Nat) : Int) (-11 * wGa w) t 8 (Or.inr (Or.inr (Or.inr rfl))) (by omega)
      have hr8 : (rp - (((r % 8 : Nat) : Int) - wdC w)) % 8 = 0 := by
        have : rp - (((r % 8 : Nat) : Int) - wdC w) = ((r : Int) + (44 * w.delta - wdB11 w) * (360 * (t : Int))) - ((r % 8 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 r ((r % 8 : Nat) : Int) (44 * w.delta - wdB11 w) t 8 (Or.inr (Or.inr (Or.inr rfl))) (by omega)
      exact ⟨linear_mod_32 _ _ _ _ _ _ hal4m hEV4m hr8 hq8 hc2.1, linear_mod_32 _ _ _ _ _ _ hbe4m hEU4m hr8 hq8 hc2.2⟩
  have hmod3 : (wAl w * rp - wEV w * qp) % (w.d3 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d3 : Int) = 0 := by
    unfold wHitsMod at hc3
    simp only [Bool.and_eq_true, beq_iff_eq] at hc3
    rcases hd3c with h3 | h3
    · rw [h3]; simp
    · rw [h3] at hc3 ⊢
      have hq3 : (qp - (((q % 3 : Nat) : Int) - w.delta)) % 3 = 0 := by
        have : qp - (((q % 3 : Nat) : Int) - w.delta) = ((q : Int) + (-11 * wGa w) * (360 * (t : Int))) - ((q % 3 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 q ((q % 3 : Nat) : Int) (-11 * wGa w) t 3 (Or.inl rfl) (by omega)
      have hr3 : (rp - (((r % 3 : Nat) : Int) - wdC w)) % 3 = 0 := by
        have : rp - (((r % 3 : Nat) : Int) - wdC w) = ((r : Int) + (44 * w.delta - wdB11 w) * (360 * (t : Int))) - ((r % 3 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 r ((r % 3 : Nat) : Int) (44 * w.delta - wdB11 w) t 3 (Or.inl rfl) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.1, linear_mod_congr _ _ _ _ _ _ 3 hr3 hq3 hc3.2⟩
  have hmod5 : (wAl w * rp - wEV w * qp) % (w.d5 : Int) = 0 ∧
               (wBe w * rp - wEU w * qp) % (w.d5 : Int) = 0 := by
    unfold wHitsMod at hc5
    simp only [Bool.and_eq_true, beq_iff_eq] at hc5
    rcases hd5c with h5 | h5
    · rw [h5]; simp
    · rw [h5] at hc5 ⊢
      have hq5 : (qp - (((q % 5 : Nat) : Int) - w.delta)) % 5 = 0 := by
        have : qp - (((q % 5 : Nat) : Int) - w.delta) = ((q : Int) + (-11 * wGa w) * (360 * (t : Int))) - ((q % 5 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 q ((q % 5 : Nat) : Int) (-11 * wGa w) t 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
      have hr5 : (rp - (((r % 5 : Nat) : Int) - wdC w)) % 5 = 0 := by
        have : rp - (((r % 5 : Nat) : Int) - wdC w) = ((r : Int) + (44 * w.delta - wdB11 w) * (360 * (t : Int))) - ((r % 5 : Nat) : Int) := by grind
        rw [this]; exact diff_mod_of_m360 r ((r % 5 : Nat) : Int) (44 * w.delta - wdB11 w) t 5 (Or.inr (Or.inr (Or.inl rfl))) (by omega)
      exact ⟨linear_mod_congr _ _ _ _ _ _ 5 hr5 hq5 hc5.1, linear_mod_congr _ _ _ _ _ _ 5 hr5 hq5 hc5.2⟩
  have hd2c' : w.d2 = 4 ∨ w.d2 = 8 ∨ w.d2 = 32 := by
    rcases hd2c with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have had_eq : ((w.d2 * w.d3 * w.d5 : Nat) : Int) = wAbsDet w := by omega
  constructor
  · rw [← had_eq]; exact dvd_mul_235 _ w.d2 w.d3 w.d5 hd2c' hd3c hd5c hmod2.1 hmod3.1 hmod5.1
  · rw [← had_eq]; exact dvd_mul_235 _ w.d2 w.d3 w.d5 hd2c' hd3c hd5c hmod2.2 hmod3.2 hmod5.2

private theorem fam_diff_alg
    (mm mm11 qq rr ii jj AU BU11 CU DU EU AV BV11 CV DV EV al be ga dl : Int)
    (hm11 : mm = 11 * mm11)
    (hal : 4 * al = DV) (hbe : 4 * be = DU) (hga : 4 * ga = AV - AU)
    (hqp : al * jj - be * ii = qq - ga * mm - dl)
    (hrp : EV * jj - EU * ii = rr + (44 * dl - (BV11 - BU11)) * mm11 - (CV - CU)) :
    (AV * mm * mm + BV11 * mm11 + CV + (DV * mm + EV) * jj) -
    (AU * mm * mm + BU11 * mm11 + CU + (DU * mm + EU) * ii) =
    4 * mm * qq + rr := by
  grind

/-- Universal Witness Soundness Theorem:
    If `w` is well-formed, `(q, r)` passes `w`'s mod-`(d2, d3, d5)` checks,
    and `(q, r)` satisfies the shrunk interior macro inequalities of `w`,
    then `4 * (3960 * (n / 31680)) * q + r` IS a consecutive sum of `piTailRev n`! -/
theorem witness_achieves_sum (w : WitnessSpec) (n q r : Nat)
    (hwf : witnessWellFormed w = true)
    (hc2 : wHitsMod w ((q % 8 : Nat) : Int) ((r % 8 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true)
    (hIlo : (((famOfId w.uid).loS * (n / 31680) : Nat) : Int) * wAbsDet w + wSlackI w ≤ wMacroI w (n / 31680) q r)
    (hIhi : wMacroI w (n / 31680) q r + wSlackI w ≤ (((famOfId w.uid).hiS * (n / 31680) : Nat) : Int) * wAbsDet w)
    (hJlo : (((famOfId w.vid).loS * (n / 31680) : Nat) : Int) * wAbsDet w + wSlackJ w ≤ wMacroJ w (n / 31680) q r)
    (hJhi : wMacroJ w (n / 31680) q r + wSlackJ w ≤ (((famOfId w.vid).hiS * (n / 31680) : Nat) : Int) * wAbsDet w)
    (hPos : (famOfId w.uid).grp = (famOfId w.vid).grp →
            ((famOfId w.uid).pslope : Int) * wMacroI w (n / 31680) q r + wSlackP w ≤
            ((famOfId w.vid).pslope : Int) * wMacroJ w (n / 31680) q r) :
    IsConsecSum n (piTailRev n) (4 * (3960 * (n / 31680)) * q + r) := by
  unfold witnessWellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨hstr, hmod⟩, hslk⟩
  unfold wStructOk at hstr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hstr
  rcases hstr with ⟨⟨⟨⟨⟨⟨huid, hvid⟩, hdet0⟩, hadpos⟩, hal4⟩, hbe4⟩, hga4⟩
  unfold wSlackOk at hslk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hslk
  rcases hslk with ⟨⟨hokI, hokJ⟩, hposOk⟩
  let t := n / 31680
  let m : Int := 3960 * t
  let m11 : Int := 360 * t
  let qp : Int := (q : Int) - wGa w * m - w.delta
  let rp : Int := (r : Int) + (44 * w.delta - wdB11 w) * m11 - wdC w
  let numI : Int := wAl w * rp - wEV w * qp
  let numJ : Int := wBe w * rp - wEU w * qp
  have hdiv := witness_div_ok w t q r hmod hadpos hc2 hc3 hc5
  dsimp only at hdiv
  have hdiv1 : numI % wAbsDet w = 0 := hdiv.1
  have hdiv2 : numJ % wAbsDet w = 0 := hdiv.2
  let sNumI : Int := wSgn w * numI
  let sNumJ : Int := wSgn w * numJ
  have hI_eq_macro : sNumI = wMacroI w t q r + wSgn w * (-wAl w * wdC w + wEV w * w.delta) := by
    simp only [sNumI, numI, rp, qp, wMacroI, m, m11]; grind
  have hJ_eq_macro : sNumJ = wMacroJ w t q r + wSgn w * (-wBe w * wdC w + wEU w * w.delta) := by
    simp only [sNumJ, numJ, rp, qp, wMacroJ, m, m11]; grind
  have hsgn_abs : wSgn w = 1 ∨ wSgn w = -1 := by
    unfold wSgn
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsI_dvd : sNumI % wAbsDet w = 0 := by
    rcases hsgn_abs with h1 | h1 <;> simp only [sNumI, h1]
    · simpa using hdiv1
    · have hk : wAbsDet w * (numI / wAbsDet w) = numI := by
        have := Int.mul_ediv_add_emod numI (wAbsDet w); omega
      have : (-1 : Int) * numI = wAbsDet w * (-(numI / wAbsDet w)) := by grind
      rw [this]; exact int_mul_emod_zero _ _
  have hsJ_dvd : sNumJ % wAbsDet w = 0 := by
    rcases hsgn_abs with h1 | h1 <;> simp only [sNumJ, h1]
    · simpa using hdiv2
    · have hk : wAbsDet w * (numJ / wAbsDet w) = numJ := by
        have := Int.mul_ediv_add_emod numJ (wAbsDet w); omega
      have : (-1 : Int) * numJ = wAbsDet w * (-(numJ / wAbsDet w)) := by grind
      rw [this]; exact int_mul_emod_zero _ _
  have hI_bounds : (((famOfId w.uid).loS * (n / 31680) : Nat) : Int) * wAbsDet w ≤ sNumI ∧
                   sNumI + wAbsDet w ≤ (((famOfId w.uid).hiS * (n / 31680) : Nat) : Int) * wAbsDet w := by
    dsimp only [t] at hI_eq_macro
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hI_eq_macro <;> omega
  have hJ_bounds : (((famOfId w.vid).loS * (n / 31680) : Nat) : Int) * wAbsDet w ≤ sNumJ ∧
                   sNumJ + wAbsDet w ≤ (((famOfId w.vid).hiS * (n / 31680) : Nat) : Int) * wAbsDet w := by
    dsimp only [t] at hJ_eq_macro
    rcases hsgn_abs with h1 | h1 <;> rw [h1] at hJ_eq_macro <;> omega
  let iInt : Int := sNumI / wAbsDet w
  let jInt : Int := sNumJ / wAbsDet w
  have hi_mul : wAbsDet w * iInt = sNumI := by
    dsimp only [iInt]
    have := Int.mul_ediv_add_emod sNumI (wAbsDet w); omega
  have hj_mul : wAbsDet w * jInt = sNumJ := by
    dsimp only [jInt]
    have := Int.mul_ediv_add_emod sNumJ (wAbsDet w); omega
  have hi_lo : (((famOfId w.uid).loS * (n / 31680) : Nat) : Int) ≤ iInt := by
    by_cases h : (((famOfId w.uid).loS * (n / 31680) : Nat) : Int) ≤ iInt
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : iInt + 1 ≤ (((famOfId w.uid).loS * (n / 31680) : Nat) : Int)) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hi_hi : iInt < (((famOfId w.uid).hiS * (n / 31680) : Nat) : Int) := by
    by_cases h : iInt < (((famOfId w.uid).hiS * (n / 31680) : Nat) : Int)
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : (((famOfId w.uid).hiS * (n / 31680) : Nat) : Int) ≤ iInt) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hj_lo : (((famOfId w.vid).loS * (n / 31680) : Nat) : Int) ≤ jInt := by
    by_cases h : (((famOfId w.vid).loS * (n / 31680) : Nat) : Int) ≤ jInt
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : jInt + 1 ≤ (((famOfId w.vid).loS * (n / 31680) : Nat) : Int)) (by omega : (0 : Int) ≤ wAbsDet w)
      grind
  have hj_hi : jInt < (((famOfId w.vid).hiS * (n / 31680) : Nat) : Int) := by
    by_cases h : jInt < (((famOfId w.vid).hiS * (n / 31680) : Nat) : Int)
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : (((famOfId w.vid).hiS * (n / 31680) : Nat) : Int) ≤ jInt) (by omega : (0 : Int) ≤ wAbsDet w)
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
  have hUeval := fam_eval w.uid n i huid (by omega) (by omega)
  have hVeval := fam_eval w.vid n j hvid (by omega) (by omega)
  have hPosLt : famPos (famOfId w.uid) (n / 31680) i < famPos (famOfId w.vid) (n / 31680) j := by
    by_cases hsg : (famOfId w.uid).grp = (famOfId w.vid).grp
    · refine famPos_lt_of_same_grp w.uid w.vid (n / 31680) i j huid hvid hsg ?_
      simp only [hsg, beq_self_eq_true, ↓reduceIte] at hposOk
      have hPmacro := hPos hsg
      have hPstep : ((famOfId w.uid).pslope : Int) * sNumI +
                    (((famOfId w.uid).poff : Int) + 1) * wAbsDet w ≤
                    ((famOfId w.vid).pslope : Int) * sNumJ +
                    ((famOfId w.vid).poff : Int) * wAbsDet w := by
        have h1 : ((famOfId w.uid).pslope : Int) * sNumI - ((famOfId w.vid).pslope : Int) * sNumJ =
            (((famOfId w.uid).pslope : Int) * wMacroI w (n / 31680) q r -
             ((famOfId w.vid).pslope : Int) * wMacroJ w (n / 31680) q r) +
            (((famOfId w.uid).pslope : Int) * wSgn w * (-wAl w * wdC w + wEV w * w.delta) -
             ((famOfId w.vid).pslope : Int) * wSgn w * (-wBe w * wdC w + wEU w * w.delta)) := by
          rw [hI_eq_macro, hJ_eq_macro]; dsimp only [t]; grind
        have hpo : (((famOfId w.uid).poff : Int) + 1) * wAbsDet w - ((famOfId w.vid).poff : Int) * wAbsDet w ≤
                   wAbsDet w * (((famOfId w.uid).poff + (famOfId w.vid).poff + 1 : Nat) : Int) := by
          have hle := Int.mul_le_mul_of_nonneg_left
            (by omega : ((famOfId w.uid).poff : Int) + 1 - ((famOfId w.vid).poff : Int) ≤
                        (((famOfId w.uid).poff + (famOfId w.vid).poff + 1 : Nat) : Int))
            (by omega : (0 : Int) ≤ wAbsDet w)
          have hl : (((famOfId w.uid).poff : Int) + 1) * wAbsDet w - ((famOfId w.vid).poff : Int) * wAbsDet w =
                    wAbsDet w * (((famOfId w.uid).poff : Int) + 1 - ((famOfId w.vid).poff : Int)) := by grind
          omega
        omega
      have hmulP : wAbsDet w * (((famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int) ≤
                   wAbsDet w * (((famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) := by
        have hl : wAbsDet w * (((famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int) =
                  ((famOfId w.uid).pslope : Int) * (wAbsDet w * iInt) + (((famOfId w.uid).poff : Int) + 1) * wAbsDet w := by
          rw [← hi_cast]; grind
        have hr' : wAbsDet w * (((famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) =
                   ((famOfId w.vid).pslope : Int) * (wAbsDet w * jInt) + ((famOfId w.vid).poff : Int) * wAbsDet w := by
          rw [← hj_cast]; grind
        rw [hl, hr', hi_mul, hj_mul]; exact hPstep
      by_cases hlt : (famOfId w.uid).pslope * i + (famOfId w.uid).poff <
                     (famOfId w.vid).pslope * j + (famOfId w.vid).poff
      · exact hlt
      · have := Int.mul_le_mul_of_nonneg_left
          (by omega : (((famOfId w.vid).pslope * j + (famOfId w.vid).poff : Nat) : Int) + 1 ≤
                      (((famOfId w.uid).pslope * i + (famOfId w.uid).poff + 1 : Nat) : Int))
          (by omega : (0 : Int) ≤ wAbsDet w)
        grind
    · have hbe : ((famOfId w.uid).grp == (famOfId w.vid).grp) = false := beq_false_of_ne hsg
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hposOk
      exact famPos_lt_of_grp_lt w.uid w.vid (n / 31680) i j huid hvid hposOk (by omega)
  refine isConsecSum_of_prefDiff hPosLt hVeval.2 ?_
  have hdiffInt : (prefSum (piTailRev n) (famPos (famOfId w.vid) (n / 31680) j) : Int) -
                  (prefSum (piTailRev n) (famPos (famOfId w.uid) (n / 31680) i) : Int) =
                  ((4 * (3960 * (n / 31680)) * q + r : Nat) : Int) := by
    rw [hVeval.1, hUeval.1]
    simp only [famVal]
    have h0 := fam_diff_alg (3960 * ((n / 31680 : Nat) : Int)) (360 * ((n / 31680 : Nat) : Int))
      (q : Int) (r : Int) (i : Int) (j : Int)
      (famOfId w.uid).A (famOfId w.uid).B11 (famOfId w.uid).C (famOfId w.uid).D (famOfId w.uid).E
      (famOfId w.vid).A (famOfId w.vid).B11 (famOfId w.vid).C (famOfId w.vid).D (famOfId w.vid).E
      (wAl w) (wBe w) (wGa w) w.delta (by omega) hal4 hbe4 hga4 heq_qp heq_rp
    rw [h0]
    simp only [Int.natCast_add, Int.natCast_mul]
    rfl
  omega

-- ============================================================================
-- SECTION 5: EXACT CRT RESIDUE COUNTING ON [0, 120) x [0, 120)
-- ============================================================================

/-- Explicit Chinese Remainder isomorphism `Z/8 x Z/3 x Z/5 -> Z/120`. -/
def crt120 (a8 a3 a5 : Nat) : Nat :=
  (105 * a8 + 40 * a3 + 96 * a5) % 120

theorem crt120_lt (a8 a3 a5 : Nat) : crt120 a8 a3 a5 < 120 := by
  unfold crt120; omega

theorem crt120_mod8 (a8 a3 a5 : Nat) (h8 : a8 < 8) : crt120 a8 a3 a5 % 8 = a8 := by
  unfold crt120; omega

theorem crt120_mod3 (a8 a3 a5 : Nat) (h3 : a3 < 3) : crt120 a8 a3 a5 % 3 = a3 := by
  unfold crt120; omega

theorem crt120_mod5 (a8 a3 a5 : Nat) (h5 : a5 < 5) : crt120 a8 a3 a5 % 5 = a5 := by
  unfold crt120; omega

theorem crt120_inj {a8 a3 a5 b8 b3 b5 : Nat}
    (ha8 : a8 < 8) (ha3 : a3 < 3) (ha5 : a5 < 5)
    (hb8 : b8 < 8) (hb3 : b3 < 3) (hb5 : b5 < 5)
    (heq : crt120 a8 a3 a5 = crt120 b8 b3 b5) :
    a8 = b8 ∧ a3 = b3 ∧ a5 = b5 := by
  have h8 := congrArg (· % 8) heq
  have h3 := congrArg (· % 3) heq
  have h5 := congrArg (· % 5) heq
  rw [crt120_mod8 _ _ _ ha8, crt120_mod8 _ _ _ hb8] at h8
  rw [crt120_mod3 _ _ _ ha3, crt120_mod3 _ _ _ hb3] at h3
  rw [crt120_mod5 _ _ _ ha5, crt120_mod5 _ _ _ hb5] at h5
  exact ⟨h8, h3, h5⟩

/-- Grid pairs `[0..a) x [0..b)`. -/
def gridPairs (a b : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap fun i => (List.range b).map fun j => (i, j)

private theorem nodup_append_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    have ⟨hnot, hxt⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_, ih hxt (fun a ha => hdisj a (by simp [ha]))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnot h1
    · exact hdisj x (by simp) h2

private theorem nodup_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf : ∀ a ∈ xs, (f a).Nodup)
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
    have hne : x ≠ b := fun h => hnot (h ▸ hb)
    exact hdisj x (by simp) b (by simp [hb]) hne y hy hyb

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hnot, hxt⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hp : p x
    · exact nodup_filter p hxt
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p hxt⟩
      intro hm
      exact hnot (List.mem_filter.mp hm).1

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
    rw [h x (by simp), length_flatMap_const f c xs (fun a ha => h a (by simp [ha]))]
    grind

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

theorem gridPairs_nodup (a b : Nat) : (gridPairs a b).Nodup := by
  unfold gridPairs
  refine nodup_flatMap List.nodup_range (fun i _ => ?_) (fun i _ j _ hne y hy1 hy2 => ?_)
  · exact nodup_map_inj (fun k => (i, k)) (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range
  · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

def crtCellCount (ws : List WitnessSpec) (q8 r8 : Nat) : Nat :=
  let pass2 := ws.filter fun w => wHitsMod w (q8 : Int) (r8 : Int) (w.d2 : Int)
  if pass2.any (fun w => w.d3 == 1 && w.d5 == 1) then
    225
  else
    let act3 := pass2.filter (fun w => w.d3 == 3)
    let act5 := pass2.filter (fun w => w.d5 == 5)
    let c3 := if act3.isEmpty then 0 else
      ((gridPairs 3 3).filter fun p => act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3).length
    let c5 := if act5.isEmpty then 0 else
      ((gridPairs 5 5).filter fun p => act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5).length
    c3 * 25 + (9 - c3) * c5

def sumNatList (f : (Nat × Nat) → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => f x + sumNatList f xs

def crtCount (ws : List WitnessSpec) : Nat :=
  sumNatList (fun p => crtCellCount ws p.1 p.2) (gridPairs 8 8)

def crtCellResidues (ws : List WitnessSpec) (q8 r8 : Nat) : List (Nat × Nat) :=
  let pass2 := ws.filter fun w => wHitsMod w (q8 : Int) (r8 : Int) (w.d2 : Int)
  if pass2.any (fun w => w.d3 == 1 && w.d5 == 1) then
    (gridPairs 3 3).flatMap fun p3 =>
      (gridPairs 5 5).map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2)
  else
    let act3 := pass2.filter (fun w => w.d3 == 3)
    let act5 := pass2.filter (fun w => w.d5 == 5)
    let p3hit := fun p : Nat × Nat => if act3.isEmpty then false else
      act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3
    let p5hit := fun p : Nat × Nat => if act5.isEmpty then false else
      act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5
    let L3 := (gridPairs 3 3).filter p3hit
    let nL3 := (gridPairs 3 3).filter (fun p => !p3hit p)
    let L5 := (gridPairs 5 5).filter p5hit
    (L3.flatMap fun p3 => (gridPairs 5 5).map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2)) ++
    (nL3.flatMap fun p3 => L5.map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2))

def profileResidues (ws : List WitnessSpec) : List (Nat × Nat) :=
  (gridPairs 8 8).flatMap fun p8 => crtCellResidues ws p8.1 p8.2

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

theorem crtCellResidues_length (ws : List WitnessSpec) (q8 r8 : Nat) :
    (crtCellResidues ws q8 r8).length = crtCellCount ws q8 r8 := by
  unfold crtCellResidues crtCellCount
  dsimp only
  split
  · rw [length_flatMap_const _ 25 (gridPairs 3 3) (fun _ _ => by simp [gridPairs_length]), gridPairs_length]
  · simp only [List.length_append]
    let pass2 := ws.filter fun w => wHitsMod w (q8 : Int) (r8 : Int) (w.d2 : Int)
    let act3 := pass2.filter (fun w => w.d3 == 3)
    let act5 := pass2.filter (fun w => w.d5 == 5)
    let p3hit := fun p : Nat × Nat => if act3.isEmpty then false else
      act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3
    let p5hit := fun p : Nat × Nat => if act5.isEmpty then false else
      act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5
    have hL3 : ((gridPairs 3 3).filter p3hit).length =
        if act3.isEmpty then 0 else ((gridPairs 3 3).filter fun p => act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3).length := by
      cases he : act3.isEmpty
      · simp [p3hit, he]
      · simp [p3hit, he]
    have hL5 : ((gridPairs 5 5).filter p5hit).length =
        if act5.isEmpty then 0 else ((gridPairs 5 5).filter fun p => act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5).length := by
      cases he : act5.isEmpty
      · simp [p5hit, he]
      · simp [p5hit, he]
    have hcomp := length_filter_add_not p3hit (gridPairs 3 3)
    rw [gridPairs_length] at hcomp
    have hlen1 := length_flatMap_const
      (fun p3 : Nat × Nat => (gridPairs 5 5).map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2))
      25 ((gridPairs 3 3).filter p3hit) (fun _ _ => by simp [gridPairs_length])
    have hlen2 := length_flatMap_const
      (fun p3 : Nat × Nat => ((gridPairs 5 5).filter p5hit).map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2))
      ((gridPairs 5 5).filter p5hit).length ((gridPairs 3 3).filter (fun p => !p3hit p)) (fun _ _ => by simp)
    change (((gridPairs 3 3).filter p3hit).flatMap _).length +
           (((gridPairs 3 3).filter (fun p => !p3hit p)).flatMap _).length = _
    rw [hlen1, hlen2, hL5]
    have hnL3 : ((gridPairs 3 3).filter (fun p => !p3hit p)).length =
                9 - ((gridPairs 3 3).filter p3hit).length := by omega
    rw [hnL3, hL3]

theorem profileResidues_length (ws : List WitnessSpec) :
    (profileResidues ws).length = crtCount ws := by
  unfold profileResidues crtCount
  rw [sumNatList_eq_foldr]
  exact flatMap_length_sum (fun p : Nat × Nat => crtCellResidues ws p.1 p.2)
    (fun p : Nat × Nat => crtCellCount ws p.1 p.2) (gridPairs 8 8)
    (fun p _ => crtCellResidues_length ws p.1 p.2)

private theorem crt_pair_nodup (q8 r8 : Nat) (hq8 : q8 < 8) (hr8 : r8 < 8)
    (L3 L5 : List (Nat × Nat))
    (hnd3 : L3.Nodup) (hnd5 : L5.Nodup)
    (hb3 : ∀ p ∈ L3, p.1 < 3 ∧ p.2 < 3)
    (hb5 : ∀ p ∈ L5, p.1 < 5 ∧ p.2 < 5) :
    (L3.flatMap fun p3 => L5.map fun p5 => (crt120 q8 p3.1 p5.1, crt120 r8 p3.2 p5.2)).Nodup := by
  refine nodup_flatMap hnd3 (fun p3 hp3 => ?_) (fun a ha b hb hne y hy1 hy2 => ?_)
  · have ⟨ha3, hb3'⟩ := hb3 p3 hp3
    -- Map over L5 is injective on elements of L5!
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
      have c1 := crt120_inj hq8 ha3 hzb.1 hq8 ha3 hx.1 h1
      have c2 := crt120_inj hr8 hb3' hzb.2 hr8 hb3' hx.2 h2
      have hzx : z = x := Prod.ext c1.2.2 c2.2.2
      exact hnot (hzx ▸ hz)
  · rcases List.mem_map.mp hy1 with ⟨p5a, hp5a, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨p5b, hp5b, heq⟩
    have ha' := hb3 a ha; have hb' := hb3 b hb
    have hp5a' := hb5 p5a hp5a; have hp5b' := hb5 p5b hp5b
    have ⟨h1, h2⟩ := Prod.mk.inj heq
    have c1 := crt120_inj hq8 hb'.1 hp5b'.1 hq8 ha'.1 hp5a'.1 h1
    have c2 := crt120_inj hr8 hb'.2 hp5b'.2 hr8 ha'.2 hp5a'.2 h2
    exact hne (Prod.ext c1.2.1.symm c2.2.1.symm)

theorem crtCellResidues_mem_bounds (ws : List WitnessSpec) (q8 r8 q0 r0 : Nat)
    (hq8 : q8 < 8) (hr8 : r8 < 8) (hm : (q0, r0) ∈ crtCellResidues ws q8 r8) :
    q0 < 120 ∧ r0 < 120 ∧ q0 % 8 = q8 ∧ r0 % 8 = r8 := by
  unfold crtCellResidues at hm; dsimp only at hm
  split at hm
  · rcases List.mem_flatMap.mp hm with ⟨p3, _, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
    have ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [← h1, ← h2]
    exact ⟨crt120_lt _ _ _, crt120_lt _ _ _, crt120_mod8 _ _ _ hq8, crt120_mod8 _ _ _ hr8⟩
  · rcases List.mem_append.mp hm with hm1 | hm1
    · rcases List.mem_flatMap.mp hm1 with ⟨p3, _, hm2⟩
      rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
      have ⟨h1, h2⟩ := Prod.mk.inj heq
      rw [← h1, ← h2]
      exact ⟨crt120_lt _ _ _, crt120_lt _ _ _, crt120_mod8 _ _ _ hq8, crt120_mod8 _ _ _ hr8⟩
    · rcases List.mem_flatMap.mp hm1 with ⟨p3, _, hm2⟩
      rcases List.mem_map.mp hm2 with ⟨p5, _, heq⟩
      have ⟨h1, h2⟩ := Prod.mk.inj heq
      rw [← h1, ← h2]
      exact ⟨crt120_lt _ _ _, crt120_lt _ _ _, crt120_mod8 _ _ _ hq8, crt120_mod8 _ _ _ hr8⟩

theorem profileResidues_nodup (ws : List WitnessSpec) :
    (profileResidues ws).Nodup := by
  unfold profileResidues
  refine nodup_flatMap (gridPairs_nodup 8 8) (fun p8 hp8 => ?_) (fun a ha b hb hne y hy1 hy2 => ?_)
  · have ⟨hq8, hr8⟩ := (gridPairs_mem 8 8 p8.1 p8.2).mp hp8
    unfold crtCellResidues; dsimp only
    split
    · exact crt_pair_nodup p8.1 p8.2 hq8 hr8 (gridPairs 3 3) (gridPairs 5 5)
        (gridPairs_nodup 3 3) (gridPairs_nodup 5 5)
        (fun p hp => (gridPairs_mem 3 3 p.1 p.2).mp hp)
        (fun p hp => (gridPairs_mem 5 5 p.1 p.2).mp hp)
    · refine nodup_append_disj ?_ ?_ ?_
      · exact crt_pair_nodup p8.1 p8.2 hq8 hr8 _ _ (nodup_filter _ (gridPairs_nodup 3 3)) (gridPairs_nodup 5 5)
          (fun p hp => (gridPairs_mem 3 3 p.1 p.2).mp (List.mem_filter.mp hp).1)
          (fun p hp => (gridPairs_mem 5 5 p.1 p.2).mp hp)
      · exact crt_pair_nodup p8.1 p8.2 hq8 hr8 _ _ (nodup_filter _ (gridPairs_nodup 3 3)) (nodup_filter _ (gridPairs_nodup 5 5))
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
        have c1 := crt120_inj hq8 hb3.1 hb5.1 hq8 ha3.1 ha5.1 h1
        have c2 := crt120_inj hr8 hb3.2 hb5.2 hr8 ha3.2 ha5.2 h2
        have hp3eq : p3b = p3a := Prod.ext c1.2.1 c2.2.1
        have hf1 := (List.mem_filter.mp hp3a).2
        have hf2 := (List.mem_filter.mp hp3b).2
        rw [hp3eq] at hf2
        rw [hf1] at hf2
        exact Bool.noConfusion hf2
  · have ha' := (gridPairs_mem 8 8 a.1 a.2).mp ha
    have hb' := (gridPairs_mem 8 8 b.1 b.2).mp hb
    have h1 := crtCellResidues_mem_bounds ws a.1 a.2 y.1 y.2 ha'.1 ha'.2 hy1
    have h2 := crtCellResidues_mem_bounds ws b.1 b.2 y.1 y.2 hb'.1 hb'.2 hy2
    exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))

private theorem wHitsMod_one (w : WitnessSpec) (q0 r0 : Int) :
    wHitsMod w q0 r0 1 = true := by
  unfold wHitsMod; simp

/-- Every residue `(q0, r0) ∈ profileResidues ws` (for well-formed witnesses `ws`)
    is genuinely hit by some `w ∈ ws` modulo `(d2, d3, d5)`. -/
theorem profileResidues_sound (ws : List WitnessSpec)
    (hwf : ∀ w ∈ ws, witnessWellFormed w = true)
    (q0 r0 : Nat) (hm : (q0, r0) ∈ profileResidues ws) :
    q0 < 120 ∧ r0 < 120 ∧
    ∃ w ∈ ws,
      wHitsMod w ((q0 % 8 : Nat) : Int) ((r0 % 8 : Nat) : Int) (w.d2 : Int) = true ∧
      wHitsMod w ((q0 % 3 : Nat) : Int) ((r0 % 3 : Nat) : Int) (w.d3 : Int) = true ∧
      wHitsMod w ((q0 % 5 : Nat) : Int) ((r0 % 5 : Nat) : Int) (w.d5 : Int) = true := by
  unfold profileResidues at hm
  rcases List.mem_flatMap.mp hm with ⟨p8, hp8, hcell⟩
  have ⟨hq8, hr8⟩ := (gridPairs_mem 8 8 p8.1 p8.2).mp hp8
  have hb := crtCellResidues_mem_bounds ws p8.1 p8.2 q0 r0 hq8 hr8 hcell
  refine ⟨hb.1, hb.2.1, ?_⟩
  unfold crtCellResidues at hcell; dsimp only at hcell
  split at hcell
  · rename_i hany
    rcases List.any_eq_true.mp hany with ⟨w, hw_pass, hw11⟩
    have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_pass
    simp only [Bool.and_eq_true, beq_iff_eq] at hw11
    refine ⟨w, hw_ws, ?_, ?_, ?_⟩
    · rw [hb.2.2.1, hb.2.2.2]; exact hw_d2
    · rw [hw11.1]; exact wHitsMod_one w _ _
    · rw [hw11.2]; exact wHitsMod_one w _ _
  · rcases List.mem_append.mp hcell with hA | hB
    · rcases List.mem_flatMap.mp hA with ⟨p3, hp3, hmap⟩
      rcases List.mem_map.mp hmap with ⟨p5, hp5, heq⟩
      have hp3b := (gridPairs_mem 3 3 p3.1 p3.2).mp (List.mem_filter.mp hp3).1
      have hp3ok := (List.mem_filter.mp hp3).2
      have ⟨hq_eq, hr_eq⟩ := Prod.mk.inj heq
      have hq3 : q0 % 3 = p3.1 := by rw [← hq_eq]; exact crt120_mod3 _ _ _ hp3b.1
      have hr3 : r0 % 3 = p3.2 := by rw [← hr_eq]; exact crt120_mod3 _ _ _ hp3b.2
      cases hemp : ((ws.filter fun w => wHitsMod w (p8.1 : Int) (p8.2 : Int) (w.d2 : Int)).filter (fun w => w.d3 == 3)).isEmpty
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp3ok
        rcases List.any_eq_true.mp hp3ok with ⟨w, hw_act3, hw_hit3⟩
        have ⟨hw_p2, hw_d3⟩ := List.mem_filter.mp hw_act3
        have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_p2
        have hwf_w := hwf w hw_ws
        unfold witnessWellFormed wModOk at hwf_w
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_iff_eq, beq_eq_false_iff_ne] at hwf_w
        have hd3eq : w.d3 = 3 := by simpa using hw_d3
        have hd5eq : w.d5 = 1 := by omega
        refine ⟨w, hw_ws, ?_, ?_, ?_⟩
        · rw [hb.2.2.1, hb.2.2.2]; exact hw_d2
        · rw [hq3, hr3, hd3eq]; exact hw_hit3
        · rw [hd5eq]; exact wHitsMod_one w _ _
      · rw [hemp] at hp3ok; simp only [↓reduceIte] at hp3ok; exact Bool.noConfusion hp3ok
    · rcases List.mem_flatMap.mp hB with ⟨p3, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨p5, hp5, heq⟩
      have hp5b := (gridPairs_mem 5 5 p5.1 p5.2).mp (List.mem_filter.mp hp5).1
      have hp5ok := (List.mem_filter.mp hp5).2
      have ⟨hq_eq, hr_eq⟩ := Prod.mk.inj heq
      have hq5 : q0 % 5 = p5.1 := by rw [← hq_eq]; exact crt120_mod5 _ _ _ hp5b.1
      have hr5 : r0 % 5 = p5.2 := by rw [← hr_eq]; exact crt120_mod5 _ _ _ hp5b.2
      cases hemp : ((ws.filter fun w => wHitsMod w (p8.1 : Int) (p8.2 : Int) (w.d2 : Int)).filter (fun w => w.d5 == 5)).isEmpty
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp5ok
        rcases List.any_eq_true.mp hp5ok with ⟨w, hw_act5, hw_hit5⟩
        have ⟨hw_p2, hw_d5⟩ := List.mem_filter.mp hw_act5
        have ⟨hw_ws, hw_d2⟩ := List.mem_filter.mp hw_p2
        have hwf_w := hwf w hw_ws
        unfold witnessWellFormed wModOk at hwf_w
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_iff_eq, beq_eq_false_iff_ne] at hwf_w
        have hd5eq : w.d5 = 5 := by simpa using hw_d5
        have hd3eq : w.d3 = 1 := by omega
        refine ⟨w, hw_ws, ?_, ?_, ?_⟩
        · rw [hb.2.2.1, hb.2.2.2]; exact hw_d2
        · rw [hd3eq]; exact wHitsMod_one w _ _
        · rw [hq5, hr5, hd5eq]; exact hw_hit5
      · rw [hemp] at hp5ok; simp only [↓reduceIte] at hp5ok; exact Bool.noConfusion hp5ok

-- ============================================================================
-- SECTION 6: TRAPEZOID CONVEXITY, 120x120 TILING, DISJOINTNESS & AREA BOUND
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
  (T.x0 < T.x1) && (T.x1 <= 31680) &&
  (T.y0l <= T.y0h) && (T.y0h <= 15840) &&
  (T.y1l <= T.y1h) && (T.y1h <= 15840)

def trapLoNum (T : TrapSpec) (t : Nat) (q : Int) : Int :=
  (T.y0l : Int) * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) +
  ((T.y1l : Int) - (T.y0l : Int)) * (q - (T.x0 : Int) * (t : Int))

def trapHiNum (T : TrapSpec) (t : Nat) (q : Int) : Int :=
  (T.y0h : Int) * ((T.x1 - T.x0 : Nat) : Int) * (t : Int) +
  ((T.y1h : Int) - (T.y0h : Int)) * (q - (T.x0 : Int) * (t : Int))

/-- Convexity lemma on an unshrunk trapezoid: any affine bound holding at all 4 corners holds everywhere inside. -/
private theorem trap_convex_bound (T : TrapSpec) (t : Nat) (A B C q r : Int)
    (hdx : T.x0 < T.x1)
    (hc0l : A * (T.x0 : Int) + B * (T.y0l : Int) ≤ C)
    (hc0h : A * (T.x0 : Int) + B * (T.y0h : Int) ≤ C)
    (hc1l : A * (T.x1 : Int) + B * (T.y1l : Int) ≤ C)
    (hc1h : A * (T.x1 : Int) + B * (T.y1h : Int) ≤ C)
    (hq0 : (T.x0 : Int) * (t : Int) ≤ q)
    (hq1 : q ≤ (T.x1 : Int) * (t : Int))
    (hr0 : trapLoNum T t q ≤ r * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : r * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t q) :
    A * q + B * r ≤ C * (t : Int) := by
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  have hdxp : 0 < dx := by dsimp only [dx]; omega
  let lam : Int := q - (T.x0 : Int) * (t : Int)
  let mu : Int := (T.x1 : Int) * (t : Int) - q
  have hlam : 0 ≤ lam := by omega
  have hmu : 0 ≤ mu := by omega
  have hlmu : lam + mu = dx * (t : Int) := by
    have hdx_eq : dx = (T.x1 : Int) - (T.x0 : Int) := by dsimp only [dx]; omega
    rw [hdx_eq]; dsimp only [lam, mu]; grind
  have hq_comb : q * dx = mu * (T.x0 : Int) + lam * (T.x1 : Int) := by
    dsimp only [lam, mu, dx]; grind
  have hlo_comb : trapLoNum T t q = mu * (T.y0l : Int) + lam * (T.y1l : Int) := by
    unfold trapLoNum; dsimp only [lam, mu, dx]; grind
  have hhi_comb : trapHiNum T t q = mu * (T.y0h : Int) + lam * (T.y1h : Int) := by
    unfold trapHiNum; dsimp only [lam, mu, dx]; grind
  have hbd_lo : A * (q * dx) + B * trapLoNum T t q ≤ C * (dx * (t : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hc0l hmu
    have h2 := Int.mul_le_mul_of_nonneg_left hc1l hlam
    rw [hq_comb, hlo_comb, ← hlmu]; grind
  have hbd_hi : A * (q * dx) + B * trapHiNum T t q ≤ C * (dx * (t : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hc0h hmu
    have h2 := Int.mul_le_mul_of_nonneg_left hc1h hlam
    rw [hq_comb, hhi_comb, ← hlmu]; grind
  have hmul : (A * q + B * r) * dx ≤ (C * (t : Int)) * dx := by
    by_cases hB : 0 ≤ B
    · have hBr := Int.mul_le_mul_of_nonneg_left hr1 hB
      grind
    · have hBneg : 0 ≤ -B := by omega
      have hBr := Int.mul_le_mul_of_nonneg_left hr0 hBneg
      grind
  by_cases hok : A * q + B * r ≤ C * (t : Int)
  · exact hok
  · have := Int.mul_le_mul_of_nonneg_right (by omega : C * (t : Int) + 1 ≤ A * q + B * r) (by omega : 0 ≤ dx)
    grind

/-- Shrunk-interior slack lemma: margin 256 in BOTH q and r yields exact slack `>= max(|B|,|A|)*256` on EVERY edge! -/
theorem trap_interior_linear_slack (T : TrapSpec) (t : Nat) (A B C q r : Int)
    (hdx : T.x0 < T.x1)
    (hc0l : A * (T.x0 : Int) + B * (T.y0l : Int) ≤ C)
    (hc0h : A * (T.x0 : Int) + B * (T.y0h : Int) ≤ C)
    (hc1l : A * (T.x1 : Int) + B * (T.y1l : Int) ≤ C)
    (hc1h : A * (T.x1 : Int) + B * (T.y1h : Int) ≤ C)
    (hq0 : (T.x0 : Int) * (t : Int) + 256 ≤ q)
    (hq1 : q + 256 ≤ (T.x1 : Int) * (t : Int))
    (hr0 : trapLoNum T t q + 256 * ((T.x1 - T.x0 : Nat) : Int) ≤ r * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : (r + 256) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t q) :
    A * q + B * r + ((if B != 0 then B.natAbs else A.natAbs) * 256 : Nat) ≤ C * (t : Int) := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero] at hc0l hc1l ⊢
    -- Pure vertical bound: A * x0 <= C and A * x1 <= C!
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
    · have h := hlin (q + 256) (by omega) (by omega)
      have : ((A.natAbs * 256 : Nat) : Int) = A * 256 := by omega
      grind
    · have h := hlin (q - 256) (by omega) (by omega)
      have : ((A.natAbs * 256 : Nat) : Int) = (-A) * 256 := by omega
      grind
  · have hBne : (B != 0) = true := bne_iff_ne.mpr hB0
    simp only [hBne, ↓reduceIte]
    by_cases hBp : 0 < B
    · have h := trap_convex_bound T t A B C q (r + 256) hdx hc0l hc0h hc1l hc1h (by omega) (by omega)
        (by grind) hr1
      have : ((B.natAbs * 256 : Nat) : Int) = B * 256 := by omega
      grind
    · have hBn : B < 0 := by omega
      have h := trap_convex_bound T t A B C q (r - 256) hdx hc0l hc0h hc1l hc1h (by omega) (by omega)
        (by grind) (by grind)
      have : ((B.natAbs * 256 : Nat) : Int) = (-B) * 256 := by omega
      grind

/-- Apply `trap_interior_linear_slack` to all 5 macro bounds of a witness `w` verified on all 4 corners of `T`! -/
theorem witness_of_trap_interior (w : WitnessSpec) (T : TrapSpec) (n q r : Nat)
    (hwf : witnessWellFormed w = true)
    (hdx : T.x0 < T.x1)
    (hc0l : wCornerOk w T.x0 T.y0l = true) (hc0h : wCornerOk w T.x0 T.y0h = true)
    (hc1l : wCornerOk w T.x1 T.y1l = true) (hc1h : wCornerOk w T.x1 T.y1h = true)
    (hc2 : wHitsMod w ((q % 8 : Nat) : Int) ((r % 8 : Nat) : Int) (w.d2 : Int) = true)
    (hc3 : wHitsMod w ((q % 3 : Nat) : Int) ((r % 3 : Nat) : Int) (w.d3 : Int) = true)
    (hc5 : wHitsMod w ((q % 5 : Nat) : Int) ((r % 5 : Nat) : Int) (w.d5 : Int) = true)
    (hq0 : (T.x0 : Int) * ((n / 31680 : Nat) : Int) + 256 ≤ (q : Int))
    (hq1 : (q : Int) + 256 ≤ (T.x1 : Int) * ((n / 31680 : Nat) : Int))
    (hr0 : trapLoNum T (n / 31680) q + 256 * ((T.x1 - T.x0 : Nat) : Int) ≤ (r : Int) * ((T.x1 - T.x0 : Nat) : Int))
    (hr1 : ((r : Int) + 256) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T (n / 31680) q) :
    IsConsecSum n (piTailRev n) (4 * (3960 * (n / 31680)) * q + r) := by
  let t := n / 31680
  let u := famOfId w.uid; let v := famOfId w.vid
  let AI : Int := -wSgn w * wEV w; let BI : Int := wSgn w * wAl w
  let CI0 : Int := wSgn w * (wAl w * (44 * w.delta - wdB11 w) * 360 + wEV w * wGa w * 3960)
  let AJ : Int := -wSgn w * wEU w; let BJ : Int := wSgn w * wBe w
  let CJ0 : Int := wSgn w * (wBe w * (44 * w.delta - wdB11 w) * 360 + wEU w * wGa w * 3960)
  have hMI : ∀ (k : Nat) (qq rr : Int), wMacroI w k qq rr = AI * qq + BI * rr + CI0 * (k : Int) := by
    intro k qq rr; unfold wMacroI; dsimp only [AI, BI, CI0]; grind
  have hMJ : ∀ (k : Nat) (qq rr : Int), wMacroJ w k qq rr = AJ * qq + BJ * rr + CJ0 * (k : Int) := by
    intro k qq rr; unfold wMacroJ; dsimp only [AJ, BJ, CJ0]; grind
  -- Extract corner bounds from wCornerOk
  unfold wCornerOk at hc0l hc0h hc1l hc1h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc0l hc0h hc1l hc1h
  have hneg_sl : ∀ (A B : Int),
      ((if (-B != 0) then (-B).natAbs else (-A).natAbs) * 256 : Nat) =
      ((if (B != 0) then B.natAbs else A.natAbs) * 256 : Nat) := by
    intro A B
    have h1 : (-B != 0) = (B != 0) := by
      by_cases h : B = 0
      · subst h; decide
      · have hne : -B ≠ 0 := by omega
        rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
    rw [h1, Int.natAbs_neg, Int.natAbs_neg]
  have hlo_c : ∀ (A B C0 L xx yy : Int),
      L ≤ A * xx + B * yy + C0 * (1 : Nat) → (-A) * xx + (-B) * yy ≤ C0 - L := by
    intro A B C0 L xx yy h
    simp only [Int.natCast_one, Int.mul_one] at h
    simp only [Int.neg_mul]; omega
  have hhi_c : ∀ (A B C0 H xx yy : Int),
      A * xx + B * yy + C0 * (1 : Nat) ≤ H → A * xx + B * yy ≤ H - C0 := by
    intro A B C0 H xx yy h
    simp only [Int.natCast_one, Int.mul_one] at h; omega
  have hlo_end : ∀ (A B C0 sl : Int) (s : Nat) (ad qq rr : Int),
      (-A) * qq + (-B) * rr + sl ≤ (C0 - (s : Int) * ad) * (t : Int) →
      ((s * t : Nat) : Int) * ad + sl ≤ A * qq + B * rr + C0 * (t : Int) := by
    intro A B C0 sl s ad qq rr h
    rw [Int.sub_mul, Int.neg_mul, Int.neg_mul] at h
    have hcast : ((s * t : Nat) : Int) * ad = (s : Int) * ad * (t : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (t : Int) ad, ← Int.mul_assoc]
    omega
  have hhi_end : ∀ (A B C0 sl : Int) (s : Nat) (ad qq rr : Int),
      A * qq + B * rr + sl ≤ ((s : Int) * ad - C0) * (t : Int) →
      A * qq + B * rr + C0 * (t : Int) + sl ≤ ((s * t : Nat) : Int) * ad := by
    intro A B C0 sl s ad qq rr h
    rw [Int.sub_mul] at h
    have hcast : ((s * t : Nat) : Int) * ad = (s : Int) * ad * (t : Int) := by
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (t : Int) ad, ← Int.mul_assoc]
    omega
  refine witness_achieves_sum w n q r hwf hc2 hc3 hc5 ?_ ?_ ?_ ?_ ?_
  · -- I_lo
    have h0 := trap_interior_linear_slack T t (-AI) (-BI) (CI0 - (u.loS : Int) * wAbsDet w) q r hdx
      (hlo_c AI BI CI0 _ _ _ (by have := hc0l.1.1.1; rw [hMI 1] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc0h.1.1.1; rw [hMI 1] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc1l.1.1.1; rw [hMI 1] at this; exact this))
      (hlo_c AI BI CI0 _ _ _ (by have := hc1h.1.1.1; rw [hMI 1] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hneg_sl] at h0
    rw [hMI (n / 31680)]
    exact hlo_end AI BI CI0 (wSlackI w) u.loS (wAbsDet w) q r h0
  · -- I_hi
    have h0 := trap_interior_linear_slack T t AI BI ((u.hiS : Int) * wAbsDet w - CI0) q r hdx
      (hhi_c AI BI CI0 _ _ _ (by have := hc0l.1.1.2; rw [hMI 1] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc0h.1.1.2; rw [hMI 1] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc1l.1.1.2; rw [hMI 1] at this; exact this))
      (hhi_c AI BI CI0 _ _ _ (by have := hc1h.1.1.2; rw [hMI 1] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hMI (n / 31680)]
    exact hhi_end AI BI CI0 (wSlackI w) u.hiS (wAbsDet w) q r h0
  · -- J_lo
    have h0 := trap_interior_linear_slack T t (-AJ) (-BJ) (CJ0 - (v.loS : Int) * wAbsDet w) q r hdx
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc0l.1.2.1; rw [hMJ 1] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc0h.1.2.1; rw [hMJ 1] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc1l.1.2.1; rw [hMJ 1] at this; exact this))
      (hlo_c AJ BJ CJ0 _ _ _ (by have := hc1h.1.2.1; rw [hMJ 1] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hneg_sl] at h0
    rw [hMJ (n / 31680)]
    exact hlo_end AJ BJ CJ0 (wSlackJ w) v.loS (wAbsDet w) q r h0
  · -- J_hi
    have h0 := trap_interior_linear_slack T t AJ BJ ((v.hiS : Int) * wAbsDet w - CJ0) q r hdx
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc0l.1.2.2; rw [hMJ 1] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc0h.1.2.2; rw [hMJ 1] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc1l.1.2.2; rw [hMJ 1] at this; exact this))
      (hhi_c AJ BJ CJ0 _ _ _ (by have := hc1h.1.2.2; rw [hMJ 1] at this; exact this)) hq0 hq1 hr0 hr1
    rw [hMJ (n / 31680)]
    exact hhi_end AJ BJ CJ0 (wSlackJ w) v.hiS (wAbsDet w) q r h0
  · -- Same-group pos
    intro hsg
    have hbe : ((famOfId w.uid).grp == (famOfId w.vid).grp) = true := beq_iff_eq.mpr hsg
    have hp0l := hc0l.2; have hp0h := hc0h.2; have hp1l := hc1l.2; have hp1h := hc1h.2
    simp only [hbe, ↓reduceIte] at hp0l hp0h hp1l hp1h
    let AP : Int := (u.pslope : Int) * AI - (v.pslope : Int) * AJ
    let BP : Int := (u.pslope : Int) * BI - (v.pslope : Int) * BJ
    let CP : Int := (v.pslope : Int) * CJ0 - (u.pslope : Int) * CI0
    have mul_add3 : ∀ (p a x b y c z : Int),
        p * (a * x + b * y + c * z) = p * a * x + p * b * y + p * c * z := by
      intro p a x b y c z; grind
    have hp_c : ∀ (xx yy : Int),
        (u.pslope : Int) * (AI * xx + BI * yy + CI0 * (1 : Nat)) ≤
        (v.pslope : Int) * (AJ * xx + BJ * yy + CJ0 * (1 : Nat)) →
        AP * xx + BP * yy ≤ CP := by
      intro xx yy h
      have hL := mul_add3 (u.pslope : Int) AI xx BI yy CI0 (1 : Nat)
      have hR := mul_add3 (v.pslope : Int) AJ xx BJ yy CJ0 (1 : Nat)
      simp only [Int.natCast_one, Int.mul_one] at h hL hR
      have hA : AP * xx = (u.pslope : Int) * AI * xx - (v.pslope : Int) * AJ * xx := Int.sub_mul _ _ _
      have hB : BP * yy = (u.pslope : Int) * BI * yy - (v.pslope : Int) * BJ * yy := Int.sub_mul _ _ _
      dsimp only [CP]; omega
    have h0 := trap_interior_linear_slack T t AP BP CP q r hdx
      (hp_c _ _ (by rw [hMI 1, hMJ 1] at hp0l; exact hp0l))
      (hp_c _ _ (by rw [hMI 1, hMJ 1] at hp0h; exact hp0h))
      (hp_c _ _ (by rw [hMI 1, hMJ 1] at hp1l; exact hp1l))
      (hp_c _ _ (by rw [hMI 1, hMJ 1] at hp1h; exact hp1h)) hq0 hq1 hr0 hr1
    rw [hMI (n / 31680), hMJ (n / 31680)]
    have hL := mul_add3 (u.pslope : Int) AI q BI r CI0 (t : Int)
    have hR := mul_add3 (v.pslope : Int) AJ q BJ r CJ0 (t : Int)
    have hA : AP * q = (u.pslope : Int) * AI * q - (v.pslope : Int) * AJ * q := Int.sub_mul _ _ _
    have hB : BP * r = (u.pslope : Int) * BI * r - (v.pslope : Int) * BJ * r := Int.sub_mul _ _ _
    have hC : CP * (t : Int) = (v.pslope : Int) * CJ0 * (t : Int) - (u.pslope : Int) * CI0 * (t : Int) := Int.sub_mul _ _ _
    change (u.pslope : Int) * (AI * q + BI * r + CI0 * (t : Int)) + wSlackP w ≤
           (v.pslope : Int) * (AJ * q + BJ * r + CJ0 * (t : Int))
    change AP * q + BP * r + wSlackP w ≤ CP * (t : Int) at h0
    omega

/-- Exact integer list of interior `120 x 120` tiles `(u, v)` of trapezoid `T` at scale `t`. -/
def trapUMin (T : TrapSpec) (t : Nat) : Nat := (T.x0 * t + 375) / 120
def trapUMax (T : TrapSpec) (t : Nat) : Nat := (T.x1 * t - 376) / 120

def trapVMin (T : TrapSpec) (t u : Nat) : Nat :=
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  let loL := trapLoNum T t (120 * (u : Int))
  let loR := trapLoNum T t (120 * ((u + 1 : Nat) : Int))
  let loM := if loL ≤ loR then loR else loL
  ((loM + 376 * dx - 1) / (120 * dx)).toNat

def trapVMax (T : TrapSpec) (t u : Nat) : Nat :=
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  let hiL := trapHiNum T t (120 * (u : Int))
  let hiR := trapHiNum T t (120 * ((u + 1 : Nat) : Int))
  let hiM := if hiL ≤ hiR then hiL else hiR
  let num := hiM - 256 * dx
  if num ≤ 0 then 0 else (num / (120 * dx)).toNat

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
  · exact nodup_map_inj (fun dv => (trapUMin T t + du, trapVMin T t (trapUMin T t + du) + dv))
      (fun _ _ h => by have := (Prod.mk.inj h).2; omega) List.nodup_range
  · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy2 with ⟨_, _, h2⟩
    have := (Prod.mk.inj h2).1; omega

/-- Every `(q, r)` inside any tile `(u, v) ∈ trapTiles T t` satisfies the shrunk interior bounds of `T`! -/
theorem tile_mem_interior (T : TrapSpec) (t u v q0 r0 : Nat)
    (hval : trapValid T = true)
    (htile : (u, v) ∈ trapTiles T t) (hq0 : q0 < 120) (hr0 : r0 < 120) :
    let q : Nat := 120 * u + q0
    let r : Nat := 120 * v + r0
    (T.x0 : Int) * (t : Int) + 256 ≤ (q : Int) ∧
    (q : Int) + 256 ≤ (T.x1 : Int) * (t : Int) ∧
    trapLoNum T t q + 256 * ((T.x1 - T.x0 : Nat) : Int) ≤ (r : Int) * ((T.x1 - T.x0 : Nat) : Int) ∧
    ((r : Int) + 256) * ((T.x1 - T.x0 : Nat) : Int) ≤ trapHiNum T t q ∧
    q < 31680 * t ∧ r < 15840 * t := by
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
  have hu_lo : T.x0 * t + 256 ≤ 120 * u := by
    unfold trapUMin at hu_eq; omega
  have hu_hi : 120 * (u + 1) + 256 ≤ T.x1 * t := by
    unfold trapUMax at hdu_lt; omega
  let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
  have hdxp : 0 < dx := by dsimp only [dx]; omega
  have h120dx : 0 < 120 * dx := by omega
  -- Vertical bounds at 120*u and 120*(u+1)
  have hlo_nn : 0 ≤ trapLoNum T t (120 * (u : Int)) ∧ 0 ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int)) := by
    constructor
    · unfold trapLoNum
      have h1 : 0 ≤ (120 * (u : Int) - (T.x0 : Int) * (t : Int)) := by omega
      have h2 : 0 ≤ ((T.x1 : Int) * (t : Int) - 120 * (u : Int)) := by omega
      have hcomb : (T.y0l : Int) * dx * (t : Int) + ((T.y1l : Int) - (T.y0l : Int)) * (120 * (u : Int) - (T.x0 : Int) * (t : Int)) =
          ((T.x1 : Int) * (t : Int) - 120 * (u : Int)) * (T.y0l : Int) +
          (120 * (u : Int) - (T.x0 : Int) * (t : Int)) * (T.y1l : Int) := by dsimp only [dx]; grind
      have hnn1 := Int.mul_nonneg h2 (by omega : (0 : Int) ≤ (T.y0l : Int))
      have hnn2 := Int.mul_nonneg h1 (by omega : (0 : Int) ≤ (T.y1l : Int))
      dsimp only [dx] at hcomb; omega
    · unfold trapLoNum
      have h1 : 0 ≤ (120 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) := by omega
      have h2 : 0 ≤ ((T.x1 : Int) * (t : Int) - 120 * ((u + 1 : Nat) : Int)) := by omega
      have hcomb : (T.y0l : Int) * dx * (t : Int) + ((T.y1l : Int) - (T.y0l : Int)) * (120 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) =
          ((T.x1 : Int) * (t : Int) - 120 * ((u + 1 : Nat) : Int)) * (T.y0l : Int) +
          (120 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) * (T.y1l : Int) := by dsimp only [dx]; grind
      have hnn1 := Int.mul_nonneg h2 (by omega : (0 : Int) ≤ (T.y0l : Int))
      have hnn2 := Int.mul_nonneg h1 (by omega : (0 : Int) ≤ (T.y1l : Int))
      dsimp only [dx] at hcomb; omega
  have hv_lo : (if trapLoNum T t (120 * (u : Int)) ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int))
                then trapLoNum T t (120 * ((u + 1 : Nat) : Int)) else trapLoNum T t (120 * (u : Int))) +
               256 * dx ≤ (120 * (v : Int)) * dx := by
    have hvge : trapVMin T t u ≤ v := by omega
    unfold trapVMin at hvge; dsimp only at hvge
    let loM := if trapLoNum T t (120 * (u : Int)) ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int))
               then trapLoNum T t (120 * ((u + 1 : Nat) : Int)) else trapLoNum T t (120 * (u : Int))
    have hvge' : ((loM + 376 * dx - 1) / (120 * dx)).toNat ≤ v := hvge
    have hloM_nn : 0 ≤ loM := by dsimp only [loM]; split <;> omega
    have hq_nn : 0 ≤ (loM + 376 * dx - 1) / (120 * dx) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv := Int.mul_ediv_add_emod (loM + 376 * dx - 1) (120 * dx)
    have hrem : (loM + 376 * dx - 1) % (120 * dx) < 120 * dx := Int.emod_lt_of_pos _ h120dx
    have h1 : loM + 256 * dx ≤ (120 * dx) * ((loM + 376 * dx - 1) / (120 * dx)) := by omega
    have h2 : (120 * dx) * ((loM + 376 * dx - 1) / (120 * dx)) ≤ (120 * dx) * (v : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    change loM + 256 * dx ≤ (120 * (v : Int)) * dx
    grind
  have hv_hi : (120 * ((v + 1 : Nat) : Int) + 256) * dx ≤
               (if trapHiNum T t (120 * (u : Int)) ≤ trapHiNum T t (120 * ((u + 1 : Nat) : Int))
                then trapHiNum T t (120 * (u : Int)) else trapHiNum T t (120 * ((u + 1 : Nat) : Int))) := by
    have hvlt : v + 1 ≤ trapVMax T t u := by omega
    unfold trapVMax at hvlt; dsimp only at hvlt
    let hiM := if trapHiNum T t (120 * (u : Int)) ≤ trapHiNum T t (120 * ((u + 1 : Nat) : Int))
               then trapHiNum T t (120 * (u : Int)) else trapHiNum T t (120 * ((u + 1 : Nat) : Int))
    have hvlt' : v + 1 ≤ (if hiM - 256 * dx ≤ 0 then 0 else ((hiM - 256 * dx) / (120 * dx)).toNat) := hvlt
    change (120 * ((v + 1 : Nat) : Int) + 256) * dx ≤ hiM
    by_cases hneg : hiM - 256 * dx ≤ 0
    · simp only [hneg, ↓reduceIte] at hvlt'; omega
    · simp only [hneg, ↓reduceIte] at hvlt'
      have hdiv := Int.mul_ediv_add_emod (hiM - 256 * dx) (120 * dx)
      have hrem : 0 ≤ (hiM - 256 * dx) % (120 * dx) := Int.emod_nonneg _ (by omega)
      have hq_nn : 0 ≤ (hiM - 256 * dx) / (120 * dx) := Int.ediv_nonneg (by omega) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_left (by omega : ((v + 1 : Nat) : Int) ≤ (hiM - 256 * dx) / (120 * dx)) (by omega : 0 ≤ 120 * dx)
      grind
  -- Interpolate trapLoNum and trapHiNum at q = 120*u + q0 between 120*u and 120*(u+1)!
  let q : Int := (120 * u + q0 : Nat)
  have hlo_q : trapLoNum T t q ≤
      (if trapLoNum T t (120 * (u : Int)) ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int))
       then trapLoNum T t (120 * ((u + 1 : Nat) : Int)) else trapLoNum T t (120 * (u : Int))) := by
    let X := trapLoNum T t (120 * (u : Int))
    let Y := trapLoNum T t (120 * ((u + 1 : Nat) : Int))
    have hlin : 120 * trapLoNum T t q = (120 - (q0 : Int)) * X + (q0 : Int) * Y := by
      unfold trapLoNum; dsimp only [X, Y, q, trapLoNum]; grind
    change trapLoNum T t q ≤ (if X ≤ Y then Y else X)
    split
    · rename_i hXY
      have h1 := Int.mul_le_mul_of_nonneg_left hXY (by omega : 0 ≤ 120 - (q0 : Int))
      grind
    · rename_i hYX
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : Y ≤ X) (by omega : 0 ≤ (q0 : Int))
      grind
  have hhi_q :
      (if trapHiNum T t (120 * (u : Int)) ≤ trapHiNum T t (120 * ((u + 1 : Nat) : Int))
       then trapHiNum T t (120 * (u : Int)) else trapHiNum T t (120 * ((u + 1 : Nat) : Int))) ≤
      trapHiNum T t q := by
    let X := trapHiNum T t (120 * (u : Int))
    let Y := trapHiNum T t (120 * ((u + 1 : Nat) : Int))
    have hlin : 120 * trapHiNum T t q = (120 - (q0 : Int)) * X + (q0 : Int) * Y := by
      unfold trapHiNum; dsimp only [X, Y, q, trapHiNum]; grind
    change (if X ≤ Y then X else Y) ≤ trapHiNum T t q
    split
    · rename_i hXY
      have h1 := Int.mul_le_mul_of_nonneg_left hXY (by omega : 0 ≤ (q0 : Int))
      grind
    · rename_i hYX
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : Y ≤ X) (by omega : 0 ≤ 120 - (q0 : Int))
      grind
  have hhi_cap : trapHiNum T t q ≤ (15840 * (t : Int)) * dx := by
    unfold trapHiNum
    have h1 : 0 ≤ q - (T.x0 : Int) * (t : Int) := by dsimp only [q]; omega
    have h2 : 0 ≤ (T.x1 : Int) * (t : Int) - q := by dsimp only [q]; omega
    have hcomb : (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q - (T.x0 : Int) * (t : Int)) =
        ((T.x1 : Int) * (t : Int) - q) * (T.y0h : Int) + (q - (T.x0 : Int) * (t : Int)) * (T.y1h : Int) := by
      dsimp only [dx]; grind
    have hle1 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y0h : Int) ≤ 15840) h2
    have hle2 := Int.mul_le_mul_of_nonneg_left (by omega : (T.y1h : Int) ≤ 15840) h1
    have htot : ((T.x1 : Int) * (t : Int) - q) * 15840 + (q - (T.x0 : Int) * (t : Int)) * 15840 = (15840 * (t : Int)) * dx := by
      dsimp only [dx]; grind
    change (T.y0h : Int) * dx * (t : Int) + ((T.y1h : Int) - (T.y0h : Int)) * (q - (T.x0 : Int) * (t : Int)) ≤ (15840 * (t : Int)) * dx
    rw [hcomb]; grind
  have hr_lt : 120 * v + r0 < 15840 * t := by
    have hle_dx : ((120 * v + r0 : Nat) : Int) * dx + 256 * dx ≤ (15840 * (t : Int)) * dx := by
      have h1 : ((120 * v + r0 : Nat) : Int) + 256 ≤ 120 * ((v + 1 : Nat) : Int) + 256 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ dx)
      grind
    by_cases hok : 120 * v + r0 < 15840 * t
    · exact hok
    · have := Int.mul_le_mul_of_nonneg_right (by omega : (15840 * (t : Int)) ≤ ((120 * v + r0 : Nat) : Int)) (by omega : 0 ≤ dx)
      grind
  have hq_lt : 120 * u + q0 < 31680 * t := by
    have hx1t := Nat.mul_le_mul_right t hx1; omega
  refine ⟨by omega, by omega, ?_, ?_, hq_lt, hr_lt⟩
  · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (120 * (v : Int)) ≤ ((120 * v + r0 : Nat) : Int)) (by omega : 0 ≤ dx)
    dsimp only [dx, q] at hv_lo hlo_q h1 ⊢; omega
  · have h1 := Int.mul_le_mul_of_nonneg_right (by omega : ((120 * v + r0 : Nat) : Int) + 256 ≤ 120 * ((v + 1 : Nat) : Int) + 256) (by omega : 0 ≤ dx)
    dsimp only [dx, q] at hv_hi hhi_q h1 ⊢; omega

/-- Exact integer pairwise disjointness test between two trapezoids `a` and `b`. -/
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

private theorem trap_disj_scaled_alg (y0h y1h x0a dxa y0l y1l x0b dxb t q : Int) :
    ((y0h * dxa * t + (y1h - y0h) * (q - x0a * t)) * dxb) -
    ((y0l * dxb * t + (y1l - y0l) * (q - x0b * t)) * dxa) =
    (((y1h - y0h) * dxb - (y1l - y0l) * dxa) * q +
     ((y0h * dxa - (y1h - y0h) * x0a) * dxb - (y0l * dxb - (y1l - y0l) * x0b) * dxa) * t) := by
  grind

private theorem trap_disj_strict_alg (r dxa dxb hiA loB : Int)
    (h1 : (r + 256) * dxa * dxb ≤ hiA * dxb)
    (h2 : (loB + 256 * dxb) * dxa ≤ r * dxb * dxa)
    (hpos : 0 < 256 * dxa * dxb) :
    loB * dxa < hiA * dxb := by
  grind

/-- Soundness of `trapsDisjoint`: disjoint trapezoids have zero common interior `120 x 120` tiles! -/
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
    let q : Int := (120 * u + 0 : Nat)
    let r : Int := (120 * v + 0 : Nat)
    have hq_ox0 : ox0 * (t : Int) ≤ q := by dsimp only [ox0, q]; split <;> omega
    have hq_ox1 : q ≤ ox1 * (t : Int) := by dsimp only [ox1, q]; split <;> omega
    let dxa : Int := ((a.x1 - a.x0 : Nat) : Int)
    let dxb : Int := ((b.x1 - b.x0 : Nat) : Int)
    -- Linear interpolation on [ox0*t, ox1*t]
    have hinterp : ∀ (A0 B0 : Int),
        A0 * ox0 + B0 ≤ 0 → A0 * ox1 + B0 ≤ 0 → A0 * q + B0 * (t : Int) ≤ 0 := by
      intro A0 B0 h0 h1
      let lam : Int := q - ox0 * (t : Int)
      let mu : Int := ox1 * (t : Int) - q
      have hmul0 := Int.mul_le_mul_of_nonneg_left h0 (by omega : 0 ≤ mu)
      have hmul1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ lam)
      have hcomb : (A0 * q + B0 * (t : Int)) * (ox1 - ox0) ≤ 0 := by
        have : (A0 * q + B0 * (t : Int)) * (ox1 - ox0) = mu * (A0 * ox0 + B0) + lam * (A0 * ox1 + B0) := by
          dsimp only [lam, mu]; grind
        omega
      by_cases hok : A0 * q + B0 * (t : Int) ≤ 0
      · exact hok
      · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ A0 * q + B0 * (t : Int)) (by omega : 0 ≤ ox1 - ox0)
        grind
    rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · -- a_hi <= b_lo on [ox0, ox1] -> trapHiNum a t q * dxb <= trapLoNum b t q * dxa!
      let A0 : Int := ((a.y1h : Int) - (a.y0h : Int)) * dxb - ((b.y1l : Int) - (b.y0l : Int)) * dxa
      let B0 : Int := ((a.y0h : Int) * dxa - ((a.y1h : Int) - (a.y0h : Int)) * (a.x0 : Int)) * dxb -
                      ((b.y0l : Int) * dxb - ((b.y1l : Int) - (b.y0l : Int)) * (b.x0 : Int)) * dxa
      have h0' : A0 * ox0 + B0 ≤ 0 := by
        have := trap_disj_pt_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb ox0
        dsimp only [A0, B0, dxa, dxb, ox0] at h0 this ⊢; omega
      have h1' : A0 * ox1 + B0 ≤ 0 := by
        have := trap_disj_pt_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb ox1
        dsimp only [A0, B0, dxa, dxb, ox1] at h1 this ⊢; omega
      have hle := hinterp A0 B0 h0' h1'
      have heq : trapHiNum a t q * dxb - trapLoNum b t q * dxa = A0 * q + B0 * (t : Int) := by
        unfold trapHiNum trapLoNum
        exact trap_disj_scaled_alg a.y0h a.y1h a.x0 dxa b.y0l b.y1l b.x0 dxb t q
      have hstrict : trapLoNum b t q * dxa < trapHiNum a t q * dxb := by
        have h1s := Int.mul_le_mul_of_nonneg_right hia.2.2.2.1 (by omega : 0 ≤ dxb)
        have h2s := Int.mul_le_mul_of_nonneg_right hib.2.2.1 (by omega : 0 ≤ dxa)
        have hpos : 0 < 256 * dxa * dxb := Int.mul_pos (Int.mul_pos (by omega) hdxa) hdxb
        exact trap_disj_strict_alg r dxa dxb (trapHiNum a t q) (trapLoNum b t q) h1s h2s hpos
      omega
    · -- b_hi <= a_lo on [ox0, ox1]
      let A0 : Int := ((b.y1h : Int) - (b.y0h : Int)) * dxa - ((a.y1l : Int) - (a.y0l : Int)) * dxb
      let B0 : Int := ((b.y0h : Int) * dxb - ((b.y1h : Int) - (b.y0h : Int)) * (b.x0 : Int)) * dxa -
                      ((a.y0l : Int) * dxa - ((a.y1l : Int) - (a.y0l : Int)) * (a.x0 : Int)) * dxb
      have h0' : A0 * ox0 + B0 ≤ 0 := by
        have := trap_disj_pt_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa ox0
        dsimp only [A0, B0, dxa, dxb, ox0] at h0 this ⊢; omega
      have h1' : A0 * ox1 + B0 ≤ 0 := by
        have := trap_disj_pt_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa ox1
        dsimp only [A0, B0, dxa, dxb, ox1] at h1 this ⊢; omega
      have hle := hinterp A0 B0 h0' h1'
      have heq : trapHiNum b t q * dxa - trapLoNum a t q * dxb = A0 * q + B0 * (t : Int) := by
        unfold trapHiNum trapLoNum
        exact trap_disj_scaled_alg b.y0h b.y1h b.x0 dxb a.y0l a.y1l a.x0 dxa t q
      have hstrict : trapLoNum a t q * dxb < trapHiNum b t q * dxa := by
        have h1s := Int.mul_le_mul_of_nonneg_right hib.2.2.2.1 (by omega : 0 ≤ dxa)
        have h2s := Int.mul_le_mul_of_nonneg_right hia.2.2.1 (by omega : 0 ≤ dxb)
        have hpos : 0 < 256 * dxb * dxa := Int.mul_pos (Int.mul_pos (by omega) hdxb) hdxa
        exact trap_disj_strict_alg r dxb dxa (trapHiNum b t q) (trapLoNum a t q) h1s h2s hpos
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
      intro xs c
      induction xs with
      | nil => simp
      | cons x xs ihx => simp only [List.foldr_cons]; rw [ihx]; omega
    rw [hfold]
    grind

private theorem flatMap_length_ge_sum {α β : Type} (f : α → List β) (g : α → Int) (M : Int) (hM : 0 ≤ M) :
    ∀ xs : List α,
      (∀ x ∈ xs, g x ≤ M * ((f x).length : Int)) →
      xs.foldr (fun x acc => g x + acc) 0 ≤ M * (((xs.flatMap f).length : Nat) : Int)
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ih := flatMap_length_ge_sum f g M hM xs (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.foldr_cons, Int.natCast_add]
    grind

private theorem area_step_alg (y0 y1 x0 dx t u : Int) :
    (y0 * dx * t + (y1 - y0) * (120 * (u + 1) - x0 * t)) -
    (y0 * dx * t + (y1 - y0) * (120 * u - x0 * t)) = 120 * (y1 - y0) := by
  grind

private theorem area_nn_alg (y0 y1 x0 x1 t q : Int) :
    y0 * (x1 - x0) * t + (y1 - y0) * (q - x0 * t) =
    (x1 * t - q) * y0 + (q - x0 * t) * y1 := by
  grind

private theorem area_pt_alg (y0l y1l y0h y1h x0 dx t u0 du : Int) :
    (y0h * dx * t + (y1h - y0h) * (120 * (u0 + du) - x0 * t)) -
    (y0l * dx * t + (y1l - y0l) * (120 * (u0 + du) - x0 * t)) - 30000000 =
    ((y0h - y0l) * dx * t + ((y1h - y1l) - (y0h - y0l)) * (120 * u0 - x0 * t) - 30000000) +
    (120 * ((y1h - y1l) - (y0h - y0l))) * du := by
  grind

private theorem area_ident_alg (h0 h1 x0 x1 t u0 u1 : Int) :
    2 * (h0 * (x1 - x0) * t + (h1 - h0) * (120 * u0 - x0 * t) - 30000000) +
    (120 * (h1 - h0)) * ((u1 - u0) - 1) =
    (h0 + h1) * (x1 - x0) * t + (h1 - h0) * ((120 * u0 - x0 * t) + (120 * u1 - x1 * t) - 120) - 60000000 := by
  grind

private theorem area_quad_combine (dx hh t K len : Int)
    (hprod : (120 * K) * (hh * dx * t - 80000000) ≤ (2 * 14400 * dx) * len)
    (hb1 : (dx * t - 870) * (hh * dx * t) ≤ (120 * K) * (hh * dx * t))
    (hb2 : (120 * K) * 80000000 ≤ (dx * t) * 80000000)
    (hb3 : 870 * (hh * dx * t) ≤ 870 * (31680 * dx * t))
    (hb4 : 870 * (31680 * dx * t) + (dx * t) * 80000000 ≤ dx * (2000000000000 * t)) :
    dx * ((dx * hh) * (t * t)) ≤ dx * (2 * 14400 * len + 2000000000000 * t) := by
  grind

/-- Uniform exact integer area lower bound for EVERY valid trapezoid `T` and EVERY `t : Nat`. -/
theorem trapTiles_area_lower (T : TrapSpec) (t : Nat) (hval : trapValid T = true) :
    ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) ≤
      2 * 14400 * (trapTiles T t).length + 2000000000000 * t := by
  unfold trapValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨hdx, hx1⟩, hy0⟩, hy0h⟩, hy1⟩, hy1h⟩
  by_cases ht : t < 1000
  · have hA : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) ≤ 31680 * 31680 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) * (t * t) ≤ (31680 * 31680) * (t * t) :=
      Nat.mul_le_mul_right (t * t) hA
    have hsmall : (31680 * 31680) * (t * t) ≤ (31680 * 31680 * 1000) * t := by
      have : t * t ≤ 1000 * t := Nat.mul_le_mul_right t (by omega)
      calc (31680 * 31680) * (t * t) ≤ (31680 * 31680) * (1000 * t) := Nat.mul_le_mul_left _ this
        _ = (31680 * 31680 * 1000) * t := by rw [← Nat.mul_assoc]
    omega
  · have htge : 1000 ≤ t := by omega
    let dx : Int := ((T.x1 - T.x0 : Nat) : Int)
    have hdx_eq : dx = (T.x1 : Int) - (T.x0 : Int) := by dsimp only [dx]; omega
    have hdxp : 0 < dx := by dsimp only [dx]; omega
    let u0 := trapUMin T t
    let u1 := trapUMax T t
    let K := u1 - u0
    have hx1t : 1000 ≤ T.x1 * t := Nat.mul_le_mul (by omega : 1 ≤ T.x1) htge
    have hu_bounds : (T.x0 : Int) * (t : Int) + 256 ≤ 120 * (u0 : Int) ∧
                     120 * (u0 : Int) ≤ (T.x0 : Int) * (t : Int) + 375 ∧
                     (T.x1 : Int) * (t : Int) - 495 ≤ 120 * (u1 : Int) ∧
                     120 * (u1 : Int) ≤ (T.x1 : Int) * (t : Int) - 376 := by
      dsimp only [u0, u1, trapUMin, trapUMax]; omega
    have hsub_t : (T.x1 : Int) * (t : Int) - (T.x0 : Int) * (t : Int) = dx * (t : Int) := by
      rw [hdx_eq, Int.sub_mul]
    have hK_eq : (K : Int) = (u1 : Int) - (u0 : Int) := by
      have hdxt : 1000 ≤ (T.x1 - T.x0) * t := by
        have := Nat.mul_le_mul (by omega : 1 ≤ T.x1 - T.x0) htge; omega
      have hdxt_i : (1000 : Int) ≤ dx * (t : Int) := by
        have : (((T.x1 - T.x0) * t : Nat) : Int) = dx * (t : Int) := by dsimp only [dx]; rw [Int.natCast_mul]
        omega
      have : u0 ≤ u1 := by omega
      dsimp only [K]; omega
    have hK_bounds : dx * (t : Int) - 870 ≤ 120 * (K : Int) ∧ 120 * (K : Int) ≤ dx * (t : Int) := by
      omega
    have hcol : ∀ du ∈ List.range K,
        (trapHiNum T t (120 * ((u0 + du : Nat) : Int)) - trapLoNum T t (120 * ((u0 + du : Nat) : Int)) - 30000000) ≤
        (120 * dx) * (((((List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
          fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Nat) : Int)) := by
      intro du hdu
      have hdu_lt := List.mem_range.mp hdu
      let u := u0 + du
      simp only [List.length_map, List.length_range]
      have h120dx : 0 < 120 * dx := by omega
      have hlo_step : trapLoNum T t (120 * ((u + 1 : Nat) : Int)) - trapLoNum T t (120 * (u : Int)) ≤ 120 * 15840 := by
        unfold trapLoNum; simp only [Int.natCast_add, Int.natCast_one]
        have := area_step_alg T.y0l T.y1l T.x0 dx t u
        dsimp only [dx] at this; omega
      have hhi_step : trapHiNum T t (120 * (u : Int)) - trapHiNum T t (120 * ((u + 1 : Nat) : Int)) ≤ 120 * 15840 := by
        unfold trapHiNum; simp only [Int.natCast_add, Int.natCast_one]
        have := area_step_alg T.y0h T.y1h T.x0 dx t u
        dsimp only [dx] at this; omega
      have hlo_nn : 0 ≤ trapLoNum T t (120 * (u : Int)) ∧ 0 ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int)) := by
        have hq1 : (T.x0 : Int) * (t : Int) ≤ 120 * (u : Int) := by dsimp only [u]; omega
        have hq2 : 120 * ((u + 1 : Nat) : Int) ≤ (T.x1 : Int) * (t : Int) := by dsimp only [u, K]; omega
        constructor
        · unfold trapLoNum
          have hc := area_nn_alg T.y0l T.y1l T.x0 T.x1 t (120 * (u : Int))
          rw [← hdx_eq] at hc; dsimp only [dx] at hc
          have := Int.mul_nonneg (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - 120 * (u : Int)) (by omega : (0 : Int) ≤ T.y0l)
          have := Int.mul_nonneg (by omega : 0 ≤ 120 * (u : Int) - (T.x0 : Int) * (t : Int)) (by omega : (0 : Int) ≤ T.y1l)
          omega
        · unfold trapLoNum
          have hc := area_nn_alg T.y0l T.y1l T.x0 T.x1 t (120 * ((u + 1 : Nat) : Int))
          rw [← hdx_eq] at hc; dsimp only [dx] at hc
          have := Int.mul_nonneg (by omega : 0 ≤ (T.x1 : Int) * (t : Int) - 120 * ((u + 1 : Nat) : Int)) (by omega : (0 : Int) ≤ T.y0l)
          have := Int.mul_nonneg (by omega : 0 ≤ 120 * ((u + 1 : Nat) : Int) - (T.x0 : Int) * (t : Int)) (by omega : (0 : Int) ≤ T.y1l)
          omega
      have hvMin_ub : (120 * dx) * (trapVMin T t u : Int) ≤ trapLoNum T t (120 * (u : Int)) + 120 * 15840 + 376 * dx := by
        unfold trapVMin; dsimp only
        let loM := if trapLoNum T t (120 * (u : Int)) ≤ trapLoNum T t (120 * ((u + 1 : Nat) : Int))
                   then trapLoNum T t (120 * ((u + 1 : Nat) : Int)) else trapLoNum T t (120 * (u : Int))
        change (120 * dx) * (((loM + 376 * dx - 1) / (120 * dx)).toNat : Int) ≤ trapLoNum T t (120 * (u : Int)) + 120 * 15840 + 376 * dx
        have hloM_le : loM ≤ trapLoNum T t (120 * (u : Int)) + 120 * 15840 := by
          dsimp only [loM]; split <;> omega
        have hloM_nn : 0 ≤ loM := by dsimp only [loM]; split <;> omega
        have hq_nn : 0 ≤ (loM + 376 * dx - 1) / (120 * dx) := Int.ediv_nonneg (by omega) (by omega)
        have hdiv := Int.mul_ediv_add_emod (loM + 376 * dx - 1) (120 * dx)
        have hrem : 0 ≤ (loM + 376 * dx - 1) % (120 * dx) := Int.emod_nonneg _ (by omega)
        have hto : (((loM + 376 * dx - 1) / (120 * dx)).toNat : Int) = (loM + 376 * dx - 1) / (120 * dx) := by omega
        rw [hto]; omega
      have hvMax_lb : trapHiNum T t (120 * (u : Int)) - 120 * 15840 - 376 * dx ≤ (120 * dx) * (trapVMax T t u : Int) := by
        unfold trapVMax; dsimp only
        let hiM := if trapHiNum T t (120 * (u : Int)) ≤ trapHiNum T t (120 * ((u + 1 : Nat) : Int))
                   then trapHiNum T t (120 * (u : Int)) else trapHiNum T t (120 * ((u + 1 : Nat) : Int))
        change trapHiNum T t (120 * (u : Int)) - 120 * 15840 - 376 * dx ≤
          (120 * dx) * ((if hiM - 256 * dx ≤ 0 then 0 else ((hiM - 256 * dx) / (120 * dx)).toNat : Nat) : Int)
        have hhiM_ge : trapHiNum T t (120 * (u : Int)) - 120 * 15840 ≤ hiM := by
          dsimp only [hiM]; split <;> omega
        by_cases hneg : hiM - 256 * dx ≤ 0
        · simp only [hneg, ↓reduceIte]; omega
        · simp only [hneg, ↓reduceIte]
          have hq_nn : 0 ≤ (hiM - 256 * dx) / (120 * dx) := Int.ediv_nonneg (by omega) (by omega)
          have hdiv := Int.mul_ediv_add_emod (hiM - 256 * dx) (120 * dx)
          have hrem : (hiM - 256 * dx) % (120 * dx) < 120 * dx := Int.emod_lt_of_pos _ h120dx
          have hto : (((hiM - 256 * dx) / (120 * dx)).toNat : Int) = (hiM - 256 * dx) / (120 * dx) := by omega
          rw [hto]; omega
      have hdiff_le : (trapVMax T t u : Int) - (trapVMin T t u : Int) ≤ ((trapVMax T t u - trapVMin T t u : Nat) : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hdiff_le (by omega : 0 ≤ 120 * dx)
      rw [Int.mul_sub] at hmul
      have hdx_cap : dx ≤ 31680 := by dsimp only [dx]; omega
      have hC : 2 * (120 * 15840) + 752 * dx ≤ 30000000 := by omega
      change trapHiNum T t (120 * (u : Int)) - trapLoNum T t (120 * (u : Int)) - 30000000 ≤
             (120 * dx) * ((trapVMax T t u - trapVMin T t u : Nat) : Int)
      omega
    have hsum := flatMap_length_ge_sum
      (fun du => (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
        fun dv => (u0 + du, trapVMin T t (u0 + du) + dv))
      (fun du => trapHiNum T t (120 * ((u0 + du : Nat) : Int)) - trapLoNum T t (120 * ((u0 + du : Nat) : Int)) - 30000000)
      (120 * dx) (by omega) (List.range K) hcol
    let h0 : Int := ((T.y0h - T.y0l : Nat) : Int)
    let h1 : Int := ((T.y1h - T.y1l : Nat) : Int)
    have hh0_eq : h0 = (T.y0h : Int) - (T.y0l : Int) := by dsimp only [h0]; omega
    have hh1_eq : h1 = (T.y1h : Int) - (T.y1l : Int) := by dsimp only [h1]; omega
    let aL : Int := h0 * dx * (t : Int) + (h1 - h0) * (120 * (u0 : Int) - (T.x0 : Int) * (t : Int)) - 30000000
    let bL : Int := 120 * (h1 - h0)
    have hfold_eq : (List.range K).foldr
        (fun du acc => (trapHiNum T t (120 * ((u0 + du : Nat) : Int)) - trapLoNum T t (120 * ((u0 + du : Nat) : Int)) - 30000000) + acc) 0 =
        (List.range K).foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
      have hpt : ∀ du : Nat,
          trapHiNum T t (120 * ((u0 + du : Nat) : Int)) - trapLoNum T t (120 * ((u0 + du : Nat) : Int)) - 30000000 =
          aL + bL * (du : Int) := by
        intro du; unfold trapHiNum trapLoNum
        have hp := area_pt_alg T.y0l T.y1l T.y0h T.y1h T.x0 dx t u0 du
        dsimp only [aL, bL]
        rw [hh0_eq, hh1_eq]; simp only [Int.natCast_add]; exact hp
      have hcongr : ∀ xs : List Nat,
          xs.foldr (fun du acc => (trapHiNum T t (120 * ((u0 + du : Nat) : Int)) - trapLoNum T t (120 * ((u0 + du : Nat) : Int)) - 30000000) + acc) 0 =
          xs.foldr (fun (du : Nat) (acc : Int) => (aL + bL * (du : Int)) + acc) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.foldr_cons]; rw [hpt x, ih]
      exact hcongr (List.range K)
    rw [hfold_eq] at hsum
    have hser := sum_linear_range aL bL K
    have h2a_b : (h0 + h1) * dx * (t : Int) - 80000000 ≤ 2 * aL + bL * ((K : Int) - 1) := by
      have hident : 2 * aL + bL * ((K : Int) - 1) =
          (h0 + h1) * dx * (t : Int) + (h1 - h0) * ((120 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
            (120 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 120) - 60000000 := by
        dsimp only [aL, bL]; rw [hdx_eq, hK_eq]; exact area_ident_alg h0 h1 T.x0 T.x1 t u0 u1
      have hdiff_bd : -700 ≤ (120 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                             (120 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 120 ∧
                      (120 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                             (120 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 120 ≤ 700 := by omega
      have hh_bd : -15840 ≤ h1 - h0 ∧ h1 - h0 ≤ 15840 := by dsimp only [h0, h1]; omega
      have hprod_ge : -(15840 * 700) ≤ (h1 - h0) * ((120 * (u0 : Int) - (T.x0 : Int) * (t : Int)) +
                             (120 * (u1 : Int) - (T.x1 : Int) * (t : Int)) - 120) := by
        by_cases hs : 0 ≤ h1 - h0
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.1 hs; omega
        · have := Int.mul_le_mul_of_nonneg_left hdiff_bd.2 (by omega : 0 ≤ -(h1 - h0))
          rw [Int.neg_mul] at this; omega
      omega
    have hK_nn : 0 ≤ (K : Int) := by omega
    have hprod_lb : (120 * (K : Int)) * ((h0 + h1) * dx * (t : Int) - 80000000) ≤
                    (2 * 14400 * dx) * ((trapTiles T t).length : Int) := by
      have h1' := Int.mul_le_mul_of_nonneg_left h2a_b hK_nn
      have h2' : (K : Int) * (2 * aL + bL * ((K : Int) - 1)) ≤ (240 * dx) * ((trapTiles T t).length : Int) := by
        have hlen_eq : (trapTiles T t).length = ((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length := rfl
        rw [hlen_eq, ← hser]
        have hm2 := Int.mul_le_mul_of_nonneg_left hsum (by omega : (0 : Int) ≤ 2)
        have hassoc : 2 * (120 * dx * (((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Int)) =
            (240 * dx) * (((List.range K).flatMap fun du =>
            (List.range (trapVMax T t (u0 + du) - trapVMin T t (u0 + du))).map
              fun dv => (u0 + du, trapVMin T t (u0 + du) + dv)).length : Int) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
        omega
      have h3' := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1' h2') (by omega : (0 : Int) ≤ 120)
      rw [← Int.mul_assoc, ← Int.mul_assoc] at h3'
      have h28800 : 120 * (240 * dx) = 2 * 14400 * dx := by rw [← Int.mul_assoc]; rfl
      rw [h28800] at h3'; exact h3'
    have hquad_dx : dx * ((dx * (h0 + h1)) * ((t : Int) * (t : Int))) ≤
                    dx * (2 * 14400 * ((trapTiles T t).length : Int) + 2000000000000 * (t : Int)) := by
      have h_ht : 0 ≤ (h0 + h1) * dx * (t : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by dsimp only [h0, h1]; omega) (by omega)) (by omega)
      have h_b1 : (dx * (t : Int) - 870) * ((h0 + h1) * dx * (t : Int)) ≤
                  (120 * (K : Int)) * ((h0 + h1) * dx * (t : Int)) :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.1 h_ht
      have h_b2 : (120 * (K : Int)) * 80000000 ≤ (dx * (t : Int)) * 80000000 :=
        Int.mul_le_mul_of_nonneg_right hK_bounds.2 (by omega)
      have h_b3 : 870 * ((h0 + h1) * dx * (t : Int)) ≤ 870 * (31680 * dx * (t : Int)) := by
        have h1s := Int.mul_le_mul_of_nonneg_right (by dsimp only [h0, h1]; omega : h0 + h1 ≤ 31680) (by omega : 0 ≤ dx)
        have h2s := Int.mul_le_mul_of_nonneg_right h1s (by omega : (0 : Int) ≤ (t : Int))
        exact Int.mul_le_mul_of_nonneg_left h2s (by omega : (0 : Int) ≤ 870)
      have h_b4 : 870 * (31680 * dx * (t : Int)) + (dx * (t : Int)) * 80000000 ≤ dx * (2000000000000 * (t : Int)) := by
        have hdxt_nn := Int.mul_nonneg (by omega : 0 ≤ dx) (by omega : (0 : Int) ≤ (t : Int))
        have hmul_b := Int.mul_le_mul_of_nonneg_right (by omega : (107561600 : Int) ≤ 2000000000000) hdxt_nn
        have hl : 870 * (31680 * dx * (t : Int)) + (dx * (t : Int)) * 80000000 = 107561600 * (dx * (t : Int)) := by
          rw [Int.mul_comm (dx * (t : Int)) 80000000, Int.mul_assoc 31680 dx (t : Int), ← Int.mul_assoc 870 31680, ← Int.add_mul]; rfl
        have hr : dx * (2000000000000 * (t : Int)) = 2000000000000 * (dx * (t : Int)) := by
          rw [Int.mul_comm 2000000000000 (t : Int), ← Int.mul_assoc, Int.mul_comm (dx * (t : Int)) 2000000000000]
        omega
      exact area_quad_combine dx (h0 + h1) t K (trapTiles T t).length hprod_lb h_b1 h_b2 h_b3 h_b4
    have hfinal_int : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                      2 * 14400 * ((trapTiles T t).length : Int) + 2000000000000 * (t : Int) := by
      by_cases hok : (dx * (h0 + h1)) * ((t : Int) * (t : Int)) ≤
                     2 * 14400 * ((trapTiles T t).length : Int) + 2000000000000 * (t : Int)
      · exact hok
      · have := Int.mul_le_mul_of_nonneg_left
          (by omega : 2 * 14400 * ((trapTiles T t).length : Int) + 2000000000000 * (t : Int) + 1 ≤
                      (dx * (h0 + h1)) * ((t : Int) * (t : Int))) (by omega : 0 ≤ dx)
        rw [Int.mul_add, Int.mul_one] at this; omega
    dsimp only [dx, h0, h1] at hfinal_int
    have hcast : ((((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l))) * (t * t) : Nat) : Int) =
        (((T.x1 - T.x0 : Nat) : Int) * (((T.y0h - T.y0l : Nat) : Int) + ((T.y1h - T.y1l : Nat) : Int))) *
        ((t : Int) * (t : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_add]
    omega

-- ============================================================================
-- SECTION 7: EXACT 70-WITNESS, 139-PROFILE, 366-TRAPEZOID CERTIFICATE & MAIN THEOREM
-- ============================================================================

def witnessTable : List WitnessSpec := [
  ⟨0, 1, 0, 4, 1, 1⟩,
  ⟨0, 2, 0, 4, 1, 1⟩,
  ⟨0, 3, 1, 8, 1, 1⟩,
  ⟨0, 3, 2, 8, 1, 1⟩,
  ⟨0, 4, 0, 4, 1, 1⟩,
  ⟨0, 5, 1, 4, 1, 1⟩,
  ⟨0, 5, 2, 4, 1, 1⟩,
  ⟨0, 6, 4, 4, 3, 1⟩,
  ⟨0, 7, 1, 4, 3, 1⟩,
  ⟨0, 7, 2, 4, 3, 1⟩,
  ⟨0, 8, 4, 4, 1, 1⟩,
  ⟨0, 9, 0, 4, 3, 1⟩,
  ⟨0, 9, 1, 4, 3, 1⟩,
  ⟨0, 10, 3, 4, 3, 1⟩,
  ⟨1, 0, -1, 4, 1, 1⟩,
  ⟨1, 2, -1, 8, 1, 1⟩,
  ⟨1, 2, 0, 8, 1, 1⟩,
  ⟨1, 3, 1, 4, 1, 1⟩,
  ⟨1, 4, 0, 4, 1, 1⟩,
  ⟨1, 5, 1, 4, 3, 1⟩,
  ⟨1, 6, 3, 4, 1, 1⟩,
  ⟨1, 6, 4, 4, 1, 1⟩,
  ⟨1, 7, 1, 4, 1, 1⟩,
  ⟨1, 8, 3, 4, 3, 1⟩,
  ⟨1, 8, 4, 4, 3, 1⟩,
  ⟨1, 9, 0, 4, 1, 1⟩,
  ⟨1, 10, 2, 4, 1, 1⟩,
  ⟨1, 10, 3, 4, 1, 1⟩,
  ⟨2, 3, 1, 4, 3, 1⟩,
  ⟨2, 4, 0, 4, 1, 1⟩,
  ⟨2, 5, 1, 4, 1, 1⟩,
  ⟨2, 6, 3, 4, 1, 5⟩,
  ⟨2, 6, 4, 4, 1, 5⟩,
  ⟨2, 7, 1, 4, 1, 5⟩,
  ⟨2, 8, 3, 4, 1, 1⟩,
  ⟨2, 9, 0, 4, 1, 5⟩,
  ⟨2, 10, 2, 4, 1, 5⟩,
  ⟨2, 10, 3, 4, 1, 5⟩,
  ⟨3, 2, -2, 4, 3, 1⟩,
  ⟨3, 4, -2, 4, 1, 1⟩,
  ⟨3, 5, -1, 4, 1, 5⟩,
  ⟨3, 5, 0, 4, 1, 5⟩,
  ⟨3, 6, 2, 4, 1, 1⟩,
  ⟨3, 7, 0, 4, 1, 1⟩,
  ⟨3, 8, 2, 4, 1, 5⟩,
  ⟨3, 9, -2, 4, 1, 1⟩,
  ⟨3, 9, -1, 4, 1, 1⟩,
  ⟨3, 10, 1, 4, 1, 1⟩,
  ⟨4, 5, 1, 8, 1, 1⟩,
  ⟨4, 6, 3, 8, 1, 1⟩,
  ⟨4, 7, 1, 8, 1, 1⟩,
  ⟨4, 8, 3, 8, 1, 1⟩,
  ⟨4, 9, 0, 8, 1, 1⟩,
  ⟨4, 10, 2, 8, 1, 1⟩,
  ⟨5, 4, -2, 8, 1, 1⟩,
  ⟨5, 6, 2, 32, 1, 1⟩,
  ⟨5, 7, -1, 32, 1, 1⟩,
  ⟨5, 7, 0, 32, 1, 1⟩,
  ⟨6, 4, -4, 8, 1, 1⟩,
  ⟨6, 5, -3, 32, 1, 1⟩,
  ⟨6, 8, -1, 32, 1, 1⟩,
  ⟨6, 8, 0, 32, 1, 1⟩,
  ⟨7, 4, -2, 8, 1, 1⟩,
  ⟨7, 8, 2, 32, 1, 1⟩,
  ⟨8, 4, -4, 8, 1, 1⟩,
  ⟨8, 7, -3, 32, 1, 1⟩,
  ⟨8, 9, -4, 32, 1, 1⟩,
  ⟨8, 10, -1, 32, 1, 1⟩,
  ⟨9, 4, -1, 8, 1, 1⟩,
  ⟨10, 4, -3, 8, 1, 1⟩
]

def profileTable : List (Nat × List Nat) := [
  (12798, [3, 16, 29, 32, 41, 52, 57, 58, 61, 69]),
  (13500, [1, 3, 30, 38, 57, 58, 61, 69]),
  (13500, [1, 3, 38, 48, 52, 55, 58, 63, 69]),
  (14400, [0, 14, 48, 52, 58, 69]),
  (12600, [0, 14, 48, 52, 58]),
  (14400, [0, 14, 48, 50, 58, 64]),
  (14400, [0, 14, 49, 51, 54, 62]),
  (14400, [0, 14, 49, 53, 54, 68]),
  (13500, [15, 17, 28, 49, 53, 54, 59, 65, 68]),
  (11700, [15, 17, 28, 42, 54, 56, 60]),
  (10998, [2, 15, 31, 39, 40, 53, 54, 56, 60]),
  (11850, [1, 3, 38, 48, 52, 55, 58, 63, 67]),
  (11850, [1, 3, 30, 38, 57, 58, 61, 67]),
  (13650, [1, 3, 38, 48, 50, 55, 58, 63, 64, 67]),
  (13500, [15, 17, 28, 49, 51, 54, 59, 62, 65]),
  (10998, [3, 16, 29, 32, 41, 52, 57, 58, 61]),
  (13800, [1, 3, 38, 48, 50, 55, 58, 63, 64, 66, 67]),
  (13650, [1, 3, 30, 38, 50, 57, 58, 61, 67]),
  (13650, [1, 3, 38, 48, 50, 55, 58, 63, 64, 66]),
  (13500, [15, 17, 28, 42, 51, 54, 56, 60]),
  (11646, [3, 16, 29, 32, 41, 50, 57, 58, 61]),
  (11646, [2, 15, 31, 39, 40, 51, 54, 56, 60]),
  (13500, [1, 3, 38, 48, 50, 55, 58, 63, 64]),
  (14400, [1, 17, 48, 50, 58, 64]),
  (14400, [1, 17, 49, 51, 54, 62]),
  (13500, [1, 3, 30, 38, 50, 57, 58, 61]),
  (14400, [1, 17, 30, 50, 58]),
  (14400, [1, 17, 42, 51, 54]),
  (13350, [1, 3, 30, 38, 50, 57, 58]),
  (13350, [15, 17, 28, 42, 51, 54, 60]),
  (11421, [3, 16, 29, 32, 41, 50, 57, 58]),
  (11421, [2, 15, 31, 39, 40, 51, 54, 60]),
  (12096, [17, 29, 32, 41, 50, 58]),
  (14400, [1, 17, 30, 43]),
  (14400, [1, 17, 30, 42]),
  (14400, [1, 17, 34, 42]),
  (12096, [1, 31, 39, 40, 51, 54]),
  (12096, [17, 29, 32, 41, 43]),
  (12096, [1, 31, 34, 39, 40]),
  (12096, [17, 29, 32, 42, 44]),
  (12096, [1, 30, 33, 39, 40]),
  (10773, [3, 16, 29, 32, 41, 52, 57, 58]),
  (10773, [2, 15, 31, 39, 40, 53, 54, 60]),
  (12096, [18, 21, 29, 32, 44]),
  (10560, [7, 18, 19, 29, 33, 44]),
  (10560, [4, 7, 19, 33, 39, 44]),
  (12096, [4, 5, 33, 39, 40]),
  (10548, [3, 16, 29, 32, 41, 52, 58]),
  (10548, [2, 15, 31, 39, 40, 53, 54]),
  (11448, [17, 29, 32, 41, 52, 58]),
  (11448, [1, 31, 39, 40, 53, 54]),
  (12096, [18, 21, 29, 32, 41]),
  (12096, [4, 5, 31, 39, 40]),
  (10836, [3, 16, 29, 32, 37, 41, 52, 58]),
  (10800, [17, 29, 46]),
  (12672, [17, 29, 32, 35, 41, 43]),
  (13248, [1, 31, 34, 39, 40, 53]),
  (9648, [1, 31, 39, 40, 53]),
  (11700, [2, 15, 39, 47, 54]),
  (9972, [2, 15, 31, 36, 39, 40, 54]),
  (12672, [18, 21, 29, 32, 35, 41]),
  (12600, [1, 39, 47, 54]),
  (11736, [17, 29, 32, 37, 41, 52, 58]),
  (13248, [4, 5, 31, 39, 40, 53]),
  (10800, [1, 39, 47]),
  (10872, [1, 31, 36, 39, 40, 54]),
  (14400, [1, 34, 39, 47]),
  (9072, [1, 31, 36, 39, 40]),
  (14400, [4, 5, 39, 47]),
  (14400, [18, 21, 29, 46]),
  (13248, [18, 21, 29, 32, 35, 37, 41]),
  (12672, [4, 5, 31, 36, 39, 40]),
  (10800, [6, 18, 46]),
  (10800, [4, 5, 45]),
  (12672, [18, 21, 29, 32, 35, 44]),
  (9072, [6, 18, 32, 37, 41]),
  (10800, [4, 20, 45]),
  (9072, [4, 5, 31, 36, 40]),
  (10464, [7, 18, 19, 29, 35, 44]),
  (10080, [4, 7, 19, 33, 39]),
  (13248, [18, 21, 29, 32, 35, 37, 44]),
  (8496, [4, 5, 31, 40]),
  (12000, [4, 7, 39, 47]),
  (10848, [7, 18, 19, 29, 35, 37, 44]),
  (9072, [6, 18, 32, 37, 44]),
  (13248, [6, 18, 29, 32, 35, 37, 44]),
  (13248, [6, 7, 18, 29, 35, 37, 44]),
  (12480, [4, 19, 20, 33, 39]),
  (8496, [6, 18, 32, 41]),
  (8496, [4, 5, 33, 40]),
  (9264, [6, 7, 18, 37, 44]),
  (8880, [4, 19, 20, 33]),
  (12864, [6, 7, 18, 29, 35, 44]),
  (14400, [4, 20, 39, 47]),
  (8496, [6, 18, 32, 44]),
  (8880, [6, 7, 18, 44]),
  (5600, [9, 18, 24]),
  (8880, [9, 10, 18, 44]),
  (8880, [4, 22, 23, 33]),
  (5600, [4, 8, 23]),
  (9264, [9, 10, 18, 37, 44]),
  (10800, [4, 22, 45]),
  (13248, [9, 10, 18, 29, 35, 37, 44]),
  (12480, [4, 22, 23, 33, 39]),
  (12864, [9, 10, 18, 29, 35, 44]),
  (14400, [4, 22, 39, 47]),
  (12480, [6, 7, 18, 29, 44]),
  (5920, [9, 18, 24, 37]),
  (12480, [9, 10, 18, 29, 44]),
  (14400, [10, 18, 22, 29]),
  (14400, [4, 10, 22, 39]),
  (10800, [10, 18, 22]),
  (10800, [4, 10, 22]),
  (7200, [18, 22]),
  (7200, [4, 10]),
  (7920, [4, 10, 35]),
  (8400, [4, 10, 11]),
  (10800, [18, 22, 27]),
  (14400, [18, 22, 27, 29]),
  (12480, [4, 10, 13, 35, 39]),
  (8880, [4, 10, 13, 35]),
  (10800, [18, 22, 29]),
  (8880, [4, 13, 25, 35]),
  (9600, [4, 10, 11, 13]),
  (12480, [13, 18, 25, 29, 35]),
  (12480, [4, 13, 25, 35, 39]),
  (8400, [13, 18, 25]),
  (6000, [4, 11, 13]),
  (4800, [9, 18]),
  (6000, [4, 11, 23]),
  (7200, [18, 25]),
  (1200, [13]),
  (8400, [9, 18, 27]),
  (7200, [4, 11, 13, 23]),
  (4800, [12, 18]),
  (4800, [4, 11]),
  (7200, [18, 27]),
  (7200, [4, 26]),
  (3600, [26])
]

def trapTable : List TrapSpec := [
  ⟨0, 864, 0, 0, 0, 576, 0⟩,
  ⟨0, 720, 0, 480, 0, 720, 1⟩,
  ⟨0, 480, 0, 480, 0, 960, 2⟩,
  ⟨0, 480, 0, 960, 1440, 960, 3⟩,
  ⟨0, 480, 1440, 960, 1440, 1440, 4⟩,
  ⟨0, 720, 1440, 1440, 7920, 7920, 5⟩,
  ⟨0, 720, 7920, 7920, 14400, 14400, 6⟩,
  ⟨0, 720, 14400, 14400, 15840, 14400, 7⟩,
  ⟨0, 720, 15840, 14400, 15840, 15120, 8⟩,
  ⟨0, 1440, 15840, 14400, 15840, 14880, 9⟩,
  ⟨0, 2160, 15840, 14400, 15840, 15840, 10⟩,
  ⟨480, 720, 480, 720, 960, 720, 2⟩,
  ⟨480, 720, 960, 720, 960, 1440, 11⟩,
  ⟨480, 720, 960, 1440, 1440, 1440, 4⟩,
  ⟨720, 864, 480, 576, 720, 576, 1⟩,
  ⟨720, 864, 720, 576, 720, 864, 12⟩,
  ⟨720, 1440, 720, 1440, 1440, 1440, 11⟩,
  ⟨720, 960, 1440, 1440, 1440, 1920, 13⟩,
  ⟨720, 3960, 1440, 7920, 7920, 7920, 5⟩,
  ⟨720, 3960, 7920, 7920, 14400, 7920, 6⟩,
  ⟨720, 1440, 14400, 12960, 14400, 14400, 14⟩,
  ⟨720, 1440, 14400, 14400, 15120, 14400, 8⟩,
  ⟨864, 1440, 0, 0, 576, 0, 0⟩,
  ⟨864, 1440, 576, 0, 576, 960, 15⟩,
  ⟨864, 1440, 576, 960, 864, 1440, 12⟩,
  ⟨960, 1440, 1440, 1440, 1920, 1440, 13⟩,
  ⟨960, 1440, 1920, 1440, 1920, 2880, 16⟩,
  ⟨1440, 2160, 0, 0, 960, 1440, 15⟩,
  ⟨1440, 2160, 960, 1440, 1440, 1440, 12⟩,
  ⟨1440, 2160, 1440, 1440, 1440, 2160, 17⟩,
  ⟨1440, 5472, 1440, 5472, 2880, 6912, 16⟩,
  ⟨1440, 2880, 2880, 4320, 2880, 5760, 18⟩,
  ⟨1440, 3960, 12960, 7920, 14400, 11880, 14⟩,
  ⟨1440, 2160, 14400, 13680, 14400, 14400, 19⟩,
  ⟨1440, 2160, 14400, 14400, 14880, 14400, 9⟩,
  ⟨2160, 11520, 0, 0, 1440, 1440, 15⟩,
  ⟨2160, 7776, 1440, 1440, 1440, 5184, 20⟩,
  ⟨2160, 4320, 1440, 2880, 2160, 4320, 17⟩,
  ⟨2160, 6336, 13680, 9504, 14400, 11616, 19⟩,
  ⟨2160, 7776, 14400, 10656, 14400, 14400, 21⟩,
  ⟨2160, 11520, 14400, 14400, 15840, 15840, 10⟩,
  ⟨2880, 4608, 4320, 6048, 5760, 7488, 18⟩,
  ⟨2880, 3960, 5760, 6840, 5760, 7920, 22⟩,
  ⟨3960, 4608, 6840, 7488, 7920, 7488, 22⟩,
  ⟨3960, 6336, 7920, 6336, 7920, 7920, 23⟩,
  ⟨3960, 6336, 7920, 7920, 7920, 9504, 24⟩,
  ⟨3960, 6336, 7920, 9504, 11880, 9504, 14⟩,
  ⟨4320, 7200, 2880, 4800, 2880, 5760, 25⟩,
  ⟨4320, 6336, 2880, 4896, 4320, 6336, 17⟩,
  ⟨4608, 5472, 6048, 6912, 7488, 6912, 18⟩,
  ⟨5472, 6336, 5472, 6336, 6912, 6336, 16⟩,
  ⟨6336, 7200, 4896, 5760, 6336, 5760, 17⟩,
  ⟨6336, 7920, 6336, 5280, 6336, 7920, 26⟩,
  ⟨6336, 7920, 6336, 7920, 7920, 7920, 23⟩,
  ⟨6336, 7920, 7920, 7920, 9504, 7920, 24⟩,
  ⟨6336, 7920, 9504, 7920, 9504, 10560, 27⟩,
  ⟨6336, 7200, 9504, 10080, 11616, 11040, 19⟩,
  ⟨7200, 7776, 4800, 5184, 5760, 5184, 25⟩,
  ⟨7200, 7776, 5760, 5184, 5760, 5376, 28⟩,
  ⟨7200, 7776, 10080, 10464, 10080, 10656, 29⟩,
  ⟨7200, 7776, 10080, 10656, 11040, 10656, 19⟩,
  ⟨7776, 11520, 1440, 1440, 5184, 1440, 20⟩,
  ⟨7776, 7920, 5184, 5040, 5184, 5280, 30⟩,
  ⟨7776, 7920, 5184, 5280, 5376, 5280, 28⟩,
  ⟨7776, 7920, 10464, 10560, 10656, 10560, 29⟩,
  ⟨7776, 7920, 10656, 10560, 10656, 10800, 31⟩,
  ⟨7776, 11520, 10656, 14400, 14400, 14400, 21⟩,
  ⟨7920, 11520, 5040, 1440, 5280, 2880, 30⟩,
  ⟨7920, 9504, 5280, 4224, 5280, 6336, 32⟩,
  ⟨7920, 9504, 5280, 6336, 7920, 6336, 26⟩,
  ⟨7920, 9504, 7920, 6336, 7920, 6864, 33⟩,
  ⟨7920, 9900, 7920, 6600, 7920, 9240, 34⟩,
  ⟨7920, 9504, 7920, 8976, 7920, 9504, 35⟩,
  ⟨7920, 9504, 7920, 9504, 10560, 9504, 27⟩,
  ⟨7920, 9504, 10560, 9504, 10560, 11616, 36⟩,
  ⟨7920, 11520, 10560, 12960, 10800, 14400, 31⟩,
  ⟨9504, 13680, 4224, 1440, 6336, 2160, 32⟩,
  ⟨9504, 9900, 6336, 5940, 6336, 6600, 37⟩,
  ⟨9504, 9900, 6336, 6600, 6864, 6600, 33⟩,
  ⟨9504, 9900, 8976, 9240, 9504, 9240, 35⟩,
  ⟨9504, 9900, 9504, 9240, 9504, 9900, 38⟩,
  ⟨9504, 13680, 9504, 13680, 11616, 14400, 36⟩,
  ⟨9900, 13860, 5940, 1980, 6600, 3960, 37⟩,
  ⟨9900, 11880, 6600, 5280, 6600, 7920, 39⟩,
  ⟨9900, 11880, 6600, 7920, 9240, 7920, 34⟩,
  ⟨9900, 11880, 9240, 7920, 9240, 10560, 40⟩,
  ⟨9900, 13860, 9240, 11880, 9900, 13860, 38⟩,
  ⟨11520, 12960, 0, 0, 1440, 0, 15⟩,
  ⟨11520, 12960, 1440, 0, 1440, 1440, 41⟩,
  ⟨11520, 13680, 1440, 1440, 2880, 1440, 30⟩,
  ⟨11520, 13680, 12960, 14400, 14400, 14400, 31⟩,
  ⟨11520, 12960, 14400, 14400, 14400, 15840, 42⟩,
  ⟨11520, 12960, 14400, 15840, 15840, 15840, 10⟩,
  ⟨11880, 13860, 5280, 3960, 7920, 3960, 39⟩,
  ⟨11880, 13860, 7920, 3960, 7920, 5940, 43⟩,
  ⟨11880, 16776, 7920, 3024, 7920, 7920, 44⟩,
  ⟨11880, 16776, 7920, 7920, 7920, 12816, 45⟩,
  ⟨11880, 13860, 7920, 9900, 7920, 11880, 46⟩,
  ⟨11880, 13860, 7920, 11880, 10560, 11880, 40⟩,
  ⟨12960, 14112, 0, 0, 0, 1152, 47⟩,
  ⟨12960, 13680, 0, 720, 1440, 1440, 41⟩,
  ⟨12960, 13680, 14400, 14400, 15840, 15120, 42⟩,
  ⟨12960, 14112, 15840, 14688, 15840, 15840, 48⟩,
  ⟨13680, 14112, 720, 1152, 1440, 1152, 41⟩,
  ⟨13680, 14400, 1440, 960, 1440, 1440, 49⟩,
  ⟨13680, 14400, 1440, 1440, 2160, 1440, 32⟩,
  ⟨13680, 14400, 13680, 14400, 14400, 14400, 36⟩,
  ⟨13680, 14400, 14400, 14400, 14400, 14880, 50⟩,
  ⟨13680, 14112, 14400, 14688, 15120, 14688, 42⟩,
  ⟨13860, 14400, 1980, 1440, 3960, 2880, 37⟩,
  ⟨13860, 14940, 3960, 1800, 3960, 3240, 51⟩,
  ⟨13860, 16020, 3960, 2520, 5940, 3780, 43⟩,
  ⟨13860, 16740, 9900, 12780, 11880, 13800, 46⟩,
  ⟨13860, 15120, 11880, 12720, 11880, 14400, 52⟩,
  ⟨13860, 14400, 11880, 12960, 13860, 14400, 38⟩,
  ⟨14112, 14400, 0, 0, 1152, 960, 47⟩,
  ⟨14112, 14400, 14688, 14880, 15840, 15840, 48⟩,
  ⟨14400, 15120, 0, 0, 0, 480, 53⟩,
  ⟨14400, 15120, 0, 480, 960, 480, 47⟩,
  ⟨14400, 15120, 960, 480, 1440, 720, 49⟩,
  ⟨14400, 15480, 1440, 360, 1440, 720, 54⟩,
  ⟨14400, 14940, 1440, 1080, 1440, 1800, 55⟩,
  ⟨14400, 14940, 1440, 1800, 2880, 1800, 37⟩,
  ⟨14400, 15120, 12960, 14400, 14400, 14400, 38⟩,
  ⟨14400, 15120, 14400, 14400, 14400, 14880, 56⟩,
  ⟨14400, 15120, 14400, 14880, 14400, 15120, 57⟩,
  ⟨14400, 14976, 14400, 14976, 14880, 15264, 50⟩,
  ⟨14400, 14976, 14880, 15264, 15840, 15264, 48⟩,
  ⟨14400, 14976, 15840, 15264, 15840, 15456, 58⟩,
  ⟨14400, 15120, 15840, 15360, 15840, 15840, 59⟩,
  ⟨14940, 15480, 1080, 720, 1800, 720, 55⟩,
  ⟨14940, 15480, 1800, 720, 1800, 2160, 60⟩,
  ⟨14940, 16020, 1800, 2520, 3240, 2520, 51⟩,
  ⟨14976, 15120, 14976, 15120, 15264, 15120, 50⟩,
  ⟨14976, 15120, 15264, 15120, 15264, 15360, 61⟩,
  ⟨14976, 15120, 15264, 15360, 15456, 15360, 58⟩,
  ⟨15120, 15840, 0, 0, 480, 0, 53⟩,
  ⟨15120, 15264, 480, 384, 480, 576, 62⟩,
  ⟨15120, 15264, 480, 576, 720, 576, 49⟩,
  ⟨15120, 15840, 12720, 13200, 14400, 14400, 52⟩,
  ⟨15120, 15360, 14400, 14400, 14400, 14880, 63⟩,
  ⟨15120, 15264, 14400, 14688, 14880, 14976, 56⟩,
  ⟨15120, 15264, 14880, 14976, 15120, 14976, 57⟩,
  ⟨15120, 15264, 15120, 14976, 15120, 15264, 64⟩,
  ⟨15120, 15264, 15120, 15264, 15360, 15264, 61⟩,
  ⟨15120, 15264, 15360, 15264, 15360, 15456, 65⟩,
  ⟨15120, 15840, 15360, 15840, 15840, 15840, 59⟩,
  ⟨15264, 15840, 384, 0, 576, 0, 62⟩,
  ⟨15264, 15360, 14688, 14880, 14976, 14880, 56⟩,
  ⟨15264, 15360, 14976, 14880, 14976, 15040, 66⟩,
  ⟨15264, 15480, 14976, 15120, 15264, 15120, 64⟩,
  ⟨15264, 15480, 15264, 15120, 15264, 15480, 67⟩,
  ⟨15264, 15840, 15264, 15840, 15456, 15840, 65⟩,
  ⟨15360, 15840, 14400, 14400, 14880, 14400, 63⟩,
  ⟨15360, 15480, 14880, 14760, 14880, 15120, 68⟩,
  ⟨15360, 15480, 14880, 15120, 15040, 15120, 66⟩,
  ⟨15480, 15840, 360, 0, 720, 0, 54⟩,
  ⟨15480, 15840, 720, 0, 720, 480, 69⟩,
  ⟨15480, 16200, 720, 240, 720, 1200, 70⟩,
  ⟨15480, 16020, 720, 1080, 2160, 2520, 60⟩,
  ⟨15480, 15840, 14760, 14400, 15120, 14880, 68⟩,
  ⟨15480, 15840, 15120, 14880, 15120, 15840, 71⟩,
  ⟨15480, 15840, 15120, 15840, 15480, 15840, 67⟩,
  ⟨15840, 16200, 0, 0, 0, 240, 72⟩,
  ⟨15840, 16200, 0, 240, 480, 240, 69⟩,
  ⟨15840, 16740, 13200, 13800, 14400, 13800, 52⟩,
  ⟨15840, 17352, 14400, 13392, 14880, 13872, 68⟩,
  ⟨15840, 16200, 14880, 14640, 15840, 15600, 71⟩,
  ⟨15840, 16560, 15840, 15360, 15840, 15840, 73⟩,
  ⟨16020, 17100, 1080, 1800, 2520, 1800, 60⟩,
  ⟨16020, 16776, 2520, 2016, 2520, 3024, 74⟩,
  ⟨16020, 16776, 2520, 3024, 3780, 3024, 43⟩,
  ⟨16200, 16560, 0, 0, 240, 0, 72⟩,
  ⟨16200, 16560, 240, 0, 240, 480, 75⟩,
  ⟨16200, 17100, 240, 840, 1200, 1800, 70⟩,
  ⟨16200, 16920, 14640, 14160, 14640, 15120, 52⟩,
  ⟨16200, 16920, 14640, 15120, 15600, 15120, 71⟩,
  ⟨16560, 17820, 0, 0, 480, 1320, 75⟩,
  ⟨16560, 21420, 15360, 12120, 15840, 12600, 76⟩,
  ⟨16560, 17280, 15840, 15360, 15840, 15840, 77⟩,
  ⟨16740, 17352, 12780, 13392, 13800, 13392, 46⟩,
  ⟨16776, 17100, 2016, 1800, 3024, 2700, 74⟩,
  ⟨16776, 17640, 3024, 2160, 3024, 3600, 78⟩,
  ⟨16776, 23040, 3024, 7200, 7920, 7920, 44⟩,
  ⟨16776, 23040, 7920, 7920, 12816, 8640, 45⟩,
  ⟨16776, 17352, 12816, 12432, 12816, 13392, 79⟩,
  ⟨16920, 17100, 14160, 14040, 15120, 15000, 52⟩,
  ⟨17100, 17820, 840, 1320, 1800, 1320, 70⟩,
  ⟨17100, 17640, 1800, 1440, 1800, 2160, 80⟩,
  ⟨17100, 17640, 1800, 2160, 2700, 2160, 74⟩,
  ⟨17100, 17640, 14040, 13680, 14040, 14400, 46⟩,
  ⟨17100, 17820, 14040, 14520, 15000, 14520, 52⟩,
  ⟨17280, 18000, 15360, 14880, 15360, 15840, 81⟩,
  ⟨17280, 18000, 15360, 15840, 15840, 15840, 77⟩,
  ⟨17352, 20160, 12432, 10560, 13392, 11520, 79⟩,
  ⟨17352, 17640, 13392, 13200, 13392, 13680, 82⟩,
  ⟨17352, 17640, 13392, 13680, 13872, 13680, 68⟩,
  ⟨17640, 17820, 1440, 1320, 2160, 1980, 80⟩,
  ⟨17640, 17820, 2160, 1980, 2160, 2280, 83⟩,
  ⟨17640, 18720, 2160, 2880, 3600, 4320, 78⟩,
  ⟨17640, 18720, 13200, 12480, 13680, 12960, 82⟩,
  ⟨17640, 17820, 13680, 13560, 13680, 13860, 79⟩,
  ⟨17640, 17820, 13680, 13860, 14400, 14520, 46⟩,
  ⟨17820, 18000, 0, 0, 1320, 1200, 75⟩,
  ⟨17820, 18216, 1320, 1056, 1320, 1584, 84⟩,
  ⟨17820, 18216, 1320, 1584, 1980, 1584, 85⟩,
  ⟨17820, 18216, 1980, 1584, 1980, 2376, 86⟩,
  ⟨17820, 18720, 1980, 2880, 2280, 2880, 83⟩,
  ⟨17820, 18720, 13560, 12960, 13860, 12960, 79⟩,
  ⟨17820, 18216, 13860, 13464, 13860, 14256, 87⟩,
  ⟨17820, 18216, 13860, 14256, 14520, 14256, 46⟩,
  ⟨18000, 18900, 0, 0, 0, 600, 88⟩,
  ⟨18000, 18900, 0, 600, 1200, 600, 75⟩,
  ⟨18000, 18180, 14880, 14760, 15840, 15840, 81⟩,
  ⟨18180, 18504, 14760, 14544, 14760, 14976, 89⟩,
  ⟨18180, 19800, 14760, 15840, 15840, 15840, 81⟩,
  ⟨18216, 18900, 1056, 600, 1584, 900, 84⟩,
  ⟨18216, 19080, 1584, 720, 1584, 2160, 90⟩,
  ⟨18216, 18720, 1584, 1920, 2376, 2880, 86⟩,
  ⟨18216, 18720, 13464, 12960, 14256, 13920, 87⟩,
  ⟨18504, 19800, 14544, 13680, 14544, 15840, 91⟩,
  ⟨18504, 19800, 14544, 15840, 14976, 15840, 89⟩,
  ⟨18720, 21780, 1920, 3960, 2880, 4920, 86⟩,
  ⟨18720, 22500, 2880, 5400, 2880, 6660, 92⟩,
  ⟨18720, 23040, 2880, 7200, 4320, 7200, 78⟩,
  ⟨18720, 20160, 12480, 11520, 12960, 11520, 82⟩,
  ⟨18720, 20160, 12960, 11520, 12960, 12000, 93⟩,
  ⟨18720, 21780, 12960, 10920, 13920, 11880, 87⟩,
  ⟨18900, 19800, 0, 0, 600, 0, 88⟩,
  ⟨18900, 19080, 600, 480, 600, 720, 94⟩,
  ⟨18900, 19080, 600, 720, 900, 720, 84⟩,
  ⟨19080, 19800, 480, 0, 720, 0, 94⟩,
  ⟨19080, 19800, 720, 0, 720, 1200, 95⟩,
  ⟨19080, 20700, 720, 1800, 2160, 3240, 90⟩,
  ⟨19800, 23400, 0, 0, 0, 3600, 96⟩,
  ⟨19800, 20700, 0, 900, 0, 1800, 97⟩,
  ⟨19800, 20700, 0, 1800, 1200, 1800, 95⟩,
  ⟨19800, 21420, 13680, 12600, 15840, 12600, 91⟩,
  ⟨19800, 21420, 15840, 12600, 15840, 14220, 98⟩,
  ⟨19800, 25740, 15840, 9900, 15840, 15840, 99⟩,
  ⟨20160, 23040, 10560, 8640, 11520, 8640, 79⟩,
  ⟨20160, 22860, 11520, 8820, 11520, 9720, 87⟩,
  ⟨20160, 22500, 11520, 9960, 12000, 10440, 93⟩,
  ⟨20700, 23400, 900, 3600, 1800, 3600, 97⟩,
  ⟨20700, 21780, 1800, 2520, 1800, 3960, 100⟩,
  ⟨20700, 21780, 1800, 3960, 3240, 3960, 90⟩,
  ⟨21420, 21780, 12120, 11880, 12600, 11880, 76⟩,
  ⟨21420, 21780, 12600, 11880, 12600, 12360, 101⟩,
  ⟨21420, 25632, 12600, 9792, 14220, 10008, 98⟩,
  ⟨21780, 23400, 2520, 3600, 3960, 5040, 100⟩,
  ⟨21780, 22500, 3960, 4440, 3960, 5400, 102⟩,
  ⟨21780, 22500, 3960, 5400, 4920, 5400, 86⟩,
  ⟨21780, 22500, 10920, 10440, 11880, 10440, 87⟩,
  ⟨21780, 22500, 11880, 10440, 11880, 11400, 103⟩,
  ⟨21780, 25632, 11880, 9312, 12360, 9792, 101⟩,
  ⟨22500, 24768, 4440, 5952, 5400, 6912, 102⟩,
  ⟨22500, 23580, 5400, 6120, 5400, 7560, 104⟩,
  ⟨22500, 23040, 5400, 6480, 6660, 7200, 92⟩,
  ⟨22500, 22860, 9960, 9720, 10440, 9720, 93⟩,
  ⟨22500, 22860, 10440, 9720, 10440, 10200, 105⟩,
  ⟨22500, 24768, 10440, 8928, 11400, 9888, 103⟩,
  ⟨22860, 23760, 8820, 7920, 9720, 7920, 87⟩,
  ⟨22860, 23760, 9720, 7920, 9720, 9120, 103⟩,
  ⟨22860, 24480, 9720, 8640, 10200, 9120, 105⟩,
  ⟨23040, 23580, 6480, 7560, 7200, 7560, 92⟩,
  ⟨23040, 23580, 7200, 7560, 7200, 7740, 106⟩,
  ⟨23040, 23760, 7200, 7920, 7920, 7920, 44⟩,
  ⟨23040, 23760, 7920, 7920, 8640, 7920, 45⟩,
  ⟨23400, 26208, 0, 0, 3600, 5472, 96⟩,
  ⟨23400, 25740, 3600, 5160, 3600, 5940, 107⟩,
  ⟨23400, 25344, 3600, 5544, 5040, 6336, 100⟩,
  ⟨23580, 23904, 6120, 6336, 7560, 7776, 104⟩,
  ⟨23580, 23760, 7560, 7680, 7560, 7920, 108⟩,
  ⟨23580, 23760, 7560, 7920, 7740, 7920, 106⟩,
  ⟨23760, 23904, 7680, 7776, 7920, 7776, 108⟩,
  ⟨23760, 25344, 7920, 6336, 7920, 7920, 109⟩,
  ⟨23760, 25344, 7920, 7920, 7920, 9504, 110⟩,
  ⟨23760, 24480, 7920, 8640, 9120, 8640, 103⟩,
  ⟨23904, 24768, 6336, 6912, 7776, 6912, 104⟩,
  ⟨24480, 24768, 8640, 8928, 9120, 8928, 105⟩,
  ⟨24768, 25344, 5952, 6336, 6912, 6336, 102⟩,
  ⟨24768, 25344, 8928, 9504, 9888, 9504, 103⟩,
  ⟨25344, 25740, 5544, 5940, 6336, 5940, 100⟩,
  ⟨25344, 25740, 6336, 5940, 6336, 6600, 111⟩,
  ⟨25344, 26640, 6336, 7200, 7920, 7920, 109⟩,
  ⟨25344, 26640, 7920, 7920, 9504, 8640, 110⟩,
  ⟨25632, 25740, 9312, 9240, 9792, 9900, 112⟩,
  ⟨25632, 25740, 9792, 9900, 10008, 9900, 98⟩,
  ⟨25740, 26208, 5160, 5472, 5940, 5472, 107⟩,
  ⟨25740, 26280, 5940, 5400, 5940, 6480, 113⟩,
  ⟨25740, 26280, 5940, 6480, 6600, 6960, 111⟩,
  ⟨25740, 26280, 9240, 8880, 9900, 9360, 112⟩,
  ⟨25740, 26280, 9900, 9360, 9900, 10440, 114⟩,
  ⟨25740, 27360, 9900, 11520, 15840, 15840, 99⟩,
  ⟨26208, 27360, 0, 0, 5472, 4320, 96⟩,
  ⟨26280, 26640, 5400, 5040, 6480, 7200, 113⟩,
  ⟨26280, 26640, 6480, 7200, 6960, 7200, 111⟩,
  ⟨26280, 26640, 8880, 8640, 9360, 8640, 112⟩,
  ⟨26280, 26640, 9360, 8640, 9360, 9000, 115⟩,
  ⟨26280, 26760, 9360, 8880, 9360, 10320, 116⟩,
  ⟨26280, 27360, 9360, 11520, 10440, 11520, 114⟩,
  ⟨26640, 28800, 5040, 2880, 7200, 2880, 113⟩,
  ⟨26640, 26856, 7200, 6768, 7200, 7344, 117⟩,
  ⟨26640, 26856, 7200, 7344, 7560, 7344, 118⟩,
  ⟨26640, 26760, 7560, 7440, 7920, 7920, 109⟩,
  ⟨26640, 27000, 7920, 7920, 8640, 7920, 110⟩,
  ⟨26640, 27000, 8640, 7920, 8640, 8400, 119⟩,
  ⟨26640, 26760, 8640, 8560, 8640, 8880, 120⟩,
  ⟨26640, 26760, 8640, 8880, 9000, 8880, 115⟩,
  ⟨26760, 26856, 7440, 7344, 7440, 7632, 121⟩,
  ⟨26760, 27000, 7440, 7920, 7920, 7920, 109⟩,
  ⟨26760, 27720, 8560, 7920, 8880, 7920, 122⟩,
  ⟨26760, 27240, 8880, 8400, 8880, 9840, 123⟩,
  ⟨26760, 27360, 8880, 10080, 10320, 11520, 116⟩,
  ⟨26856, 27720, 6768, 5040, 7344, 6480, 117⟩,
  ⟨26856, 27180, 7344, 7020, 7344, 7560, 113⟩,
  ⟨26856, 27000, 7344, 7440, 7632, 7920, 121⟩,
  ⟨27000, 27180, 7440, 7560, 7920, 7560, 121⟩,
  ⟨27000, 27180, 7920, 7560, 7920, 7920, 124⟩,
  ⟨27000, 27720, 7920, 7920, 8400, 7920, 125⟩,
  ⟨27180, 27720, 7020, 6480, 7560, 6480, 113⟩,
  ⟨27180, 27720, 7560, 6480, 7560, 7920, 126⟩,
  ⟨27180, 27720, 7560, 7920, 7920, 7920, 124⟩,
  ⟨27240, 27720, 8400, 7920, 8400, 9360, 127⟩,
  ⟨27240, 28800, 8400, 11520, 9840, 12960, 123⟩,
  ⟨27360, 29520, 0, 0, 4320, 0, 96⟩,
  ⟨27360, 28800, 4320, 1440, 4320, 2880, 128⟩,
  ⟨27360, 28800, 10080, 12960, 11520, 12960, 116⟩,
  ⟨27360, 28800, 11520, 12960, 11520, 14400, 129⟩,
  ⟨27360, 29520, 11520, 15840, 15840, 15840, 99⟩,
  ⟨27720, 28800, 5040, 2880, 6480, 4320, 117⟩,
  ⟨27720, 28080, 6480, 5760, 6480, 7200, 130⟩,
  ⟨27720, 28080, 6480, 7200, 7920, 7200, 126⟩,
  ⟨27720, 28080, 7920, 7200, 7920, 8640, 131⟩,
  ⟨27720, 30240, 7920, 12960, 9360, 14400, 127⟩,
  ⟨28080, 30240, 5760, 1440, 7200, 2880, 130⟩,
  ⟨28080, 31200, 7200, 13440, 8640, 14880, 131⟩,
  ⟨28800, 29520, 1440, 0, 2880, 1440, 128⟩,
  ⟨28800, 29880, 2880, 720, 2880, 1800, 132⟩,
  ⟨28800, 30240, 2880, 1440, 4320, 1440, 117⟩,
  ⟨28800, 30240, 11520, 14400, 12960, 14400, 123⟩,
  ⟨28800, 29880, 12960, 14040, 12960, 15120, 133⟩,
  ⟨28800, 29520, 12960, 14400, 14400, 15840, 129⟩,
  ⟨29520, 29880, 0, 0, 0, 720, 134⟩,
  ⟨29520, 29880, 0, 720, 1440, 720, 128⟩,
  ⟨29520, 29880, 14400, 15120, 15840, 15120, 129⟩,
  ⟨29520, 29880, 15840, 15120, 15840, 15840, 135⟩,
  ⟨29880, 30240, 0, 0, 720, 0, 134⟩,
  ⟨29880, 30240, 720, 0, 720, 1440, 136⟩,
  ⟨29880, 30240, 720, 1440, 1800, 1440, 132⟩,
  ⟨29880, 30240, 14040, 14400, 15120, 14400, 133⟩,
  ⟨29880, 30240, 15120, 14400, 15120, 15840, 127⟩,
  ⟨29880, 30240, 15120, 15840, 15840, 15840, 135⟩,
  ⟨30240, 30960, 0, 0, 1440, 0, 136⟩,
  ⟨30240, 30960, 1440, 0, 1440, 720, 134⟩,
  ⟨30240, 31680, 1440, 0, 2880, 0, 130⟩,
  ⟨30240, 31200, 12960, 14880, 15840, 14880, 127⟩,
  ⟨30240, 30960, 15840, 15120, 15840, 15840, 137⟩,
  ⟨30960, 31680, 0, 0, 720, 0, 134⟩,
  ⟨30960, 31200, 15120, 14880, 15840, 15360, 137⟩,
  ⟨30960, 31320, 15840, 15120, 15840, 15840, 135⟩,
  ⟨31200, 31680, 13440, 14400, 14880, 14400, 131⟩,
  ⟨31200, 31320, 14880, 14760, 14880, 15120, 138⟩,
  ⟨31200, 31320, 14880, 15120, 15360, 15120, 137⟩,
  ⟨31320, 31680, 14760, 14400, 15120, 14400, 138⟩,
  ⟨31320, 31680, 15120, 15840, 15840, 15840, 135⟩
]

def getWitness (i : Nat) : WitnessSpec :=
  witnessTable.getD i ⟨0, 0, 0, 4, 1, 1⟩

def getProfileWids (pid : Nat) : List Nat :=
  (profileTable.getD pid (0, [])).2

def getProfileTarget (pid : Nat) : Nat :=
  (profileTable.getD pid (0, [])).1

def getProfileWitnesses (pid : Nat) : List WitnessSpec :=
  (getProfileWids pid).map getWitness

def allWitnessesWF : Bool :=
  witnessTable.all witnessWellFormed

def profileOk (p : Nat × List Nat) : Bool :=
  (p.2.all (fun wi => wi < witnessTable.length)) &&
  (crtCount (p.2.map getWitness) == p.1)

def allProfilesOk : Bool :=
  profileTable.all profileOk

def trapCornersOk (T : TrapSpec) : Bool :=
  trapValid T && (T.profId < profileTable.length) &&
  (getProfileWitnesses T.profId).all fun w =>
    wCornerOk w T.x0 T.y0l && wCornerOk w T.x0 T.y0h &&
    wCornerOk w T.x1 T.y1l && wCornerOk w T.x1 T.y1h

def allTrapsCornersOk : Bool :=
  trapTable.all trapCornersOk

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

def allTrapsDisjoint : Bool :=
  isSortedX0 trapTable && allTrapsDisjointLoop trapTable

def weightedAreaSum : List TrapSpec → Nat
  | [] => 0
  | T :: rest =>
    (T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)) * getProfileTarget T.profId +
    weightedAreaSum rest

private theorem list_all_of_split {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  have h := List.take_append_drop k xs
  rw [← h, List.all_append, h1, h2]
  rfl

-- Pure kernel `decide` certificates (ZERO `native_decide`, ZERO external axioms!)
set_option maxRecDepth 4000 in
theorem cert_witnesses_wf : allWitnessesWF = true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_0 : (profileTable.take 70).all profileOk = true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem cert_prof_1 : (profileTable.drop 70).all profileOk = true := by decide

theorem cert_profiles_ok : allProfilesOk = true :=
  list_all_of_split profileOk profileTable 70 cert_prof_0 cert_prof_1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_0 : (trapTable.take 183).all trapCornersOk = true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem cert_cor_1 : (trapTable.drop 183).all trapCornersOk = true := by decide

theorem cert_traps_corners : allTrapsCornersOk = true :=
  list_all_of_split trapCornersOk trapTable 183 cert_cor_0 cert_cor_1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem cert_traps_disjoint : allTrapsDisjoint = true := by decide

set_option maxRecDepth 4000 in
theorem cert_weighted_area : weightedAreaSum trapTable = 10205491968000 := by decide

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
  let t := n / 31680
  let m := 3960 * t
  let res := profileResidues (getProfileWitnesses T.profId)
  (trapTiles T t).flatMap fun tile =>
    res.map fun qr => 4 * m * (120 * tile.1 + qr.1) + (120 * tile.2 + qr.2)

def allTrapSums (n : Nat) (ts : List TrapSpec) : List Nat :=
  ts.flatMap (trapSums n)

private theorem encode_inj (t u1 v1 q1 r1 u2 v2 q2 r2 : Nat)
    (hq1 : q1 < 120) (hr1 : r1 < 120) (hq2 : q2 < 120) (hr2 : r2 < 120)
    (h1r : 120 * v1 + r1 < 15840 * t) (h2r : 120 * v2 + r2 < 15840 * t)
    (heq : 4 * (3960 * t) * (120 * u1 + q1) + (120 * v1 + r1) =
           4 * (3960 * t) * (120 * u2 + q2) + (120 * v2 + r2)) :
    u1 = u2 ∧ v1 = v2 ∧ q1 = q2 ∧ r1 = r2 := by
  have hQ : 120 * u1 + q1 = 120 * u2 + q2 := by
    have h4m : 4 * (3960 * t) = 15840 * t := by omega
    rw [h4m] at heq
    have hpos : 0 < 15840 * t := by omega
    have hdiv := congrArg (· / (15840 * t)) heq
    have hL : (15840 * t * (120 * u1 + q1) + (120 * v1 + r1)) / (15840 * t) = 120 * u1 + q1 := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1r]; omega
    have hR : (15840 * t * (120 * u2 + q2) + (120 * v2 + r2)) / (15840 * t) = 120 * u2 + q2 := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h2r]; omega
    omega
  have hR : 120 * v1 + r1 = 120 * v2 + r2 := by
    rw [hQ] at heq; omega
  omega

private theorem getWitness_wf (wi : Nat) (hwi : wi < witnessTable.length) :
    witnessWellFormed (getWitness wi) = true := by
  have hall := List.all_eq_true.mp cert_witnesses_wf
  unfold getWitness
  have hmem : witnessTable.getD wi ⟨0, 0, 0, 4, 1, 1⟩ ∈ witnessTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwi]
    exact List.getElem_mem hwi
  exact hall _ hmem

private theorem profile_props (pid : Nat) (hpid : pid < profileTable.length) :
    (∀ w ∈ getProfileWitnesses pid, witnessWellFormed w = true) ∧
    crtCount (getProfileWitnesses pid) = getProfileTarget pid := by
  have hall := List.all_eq_true.mp cert_profiles_ok
  have hmem : profileTable.getD pid (0, []) ∈ profileTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpid]
    exact List.getElem_mem hpid
  have hp := hall _ hmem
  unfold profileOk at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  constructor
  · intro w hw
    unfold getProfileWitnesses getProfileWids at hw
    rcases List.mem_map.mp hw with ⟨wi, hwi, rfl⟩
    have hwilt : wi < witnessTable.length := by
      have := List.all_eq_true.mp hp.1 wi hwi
      simpa using this
    exact getWitness_wf wi hwilt
  · exact hp.2

theorem trapSums_props (n : Nat) (T : TrapSpec) (hT : trapCornersOk T = true) :
    (trapSums n T).Nodup ∧
    (trapSums n T).length = (trapTiles T (n / 31680)).length * getProfileTarget T.profId ∧
    (∀ s ∈ trapSums n T, IsConsecSum n (piTailRev n) s) ∧
    (∀ s ∈ trapSums n T, ∃ u v q0 r0, (u, v) ∈ trapTiles T (n / 31680) ∧
      q0 < 120 ∧ r0 < 120 ∧ 120 * v + r0 < 15840 * (n / 31680) ∧
      s = 4 * (3960 * (n / 31680)) * (120 * u + q0) + (120 * v + r0)) := by
  unfold trapCornersOk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  rcases hT with ⟨⟨hval, hpid⟩, hcor⟩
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
    refine nodup_flatMap (trapTiles_nodup T (n / 31680)) (fun tile htile => ?_) (fun t1 ht1 t2 ht2 hne s hs1 hs2 => ?_)
    · have hres_b : ∀ qr ∈ profileResidues (getProfileWitnesses T.profId), qr.1 < 120 ∧ qr.2 < 120 := fun qr hqr => by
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
        have hi1 := tile_mem_interior T (n / 31680) tile.1 tile.2 qr'.1 qr'.2 hval htile hqr'b.1 hqr'b.2
        have hi2 := tile_mem_interior T (n / 31680) tile.1 tile.2 qr.1 qr.2 hval htile hqrb.1 hqrb.2
        have hinj := encode_inj (n / 31680) tile.1 tile.2 qr'.1 qr'.2 tile.1 tile.2 qr.1 qr.2
          hqr'b.1 hqr'b.2 hqrb.1 hqrb.2 hi1.2.2.2.2.2 hi2.2.2.2.2.2 heq
        have : qr' = qr := Prod.ext hinj.2.2.1 hinj.2.2.2
        exact hnot (this ▸ hqr')
    · rcases List.mem_map.mp hs1 with ⟨qr1, hqr1, rfl⟩
      rcases List.mem_map.mp hs2 with ⟨qr2, hqr2, heq⟩
      have hb1 := profileResidues_sound _ hwf_ws qr1.1 qr1.2 hqr1
      have hb2 := profileResidues_sound _ hwf_ws qr2.1 qr2.2 hqr2
      have hi1 := tile_mem_interior T (n / 31680) t1.1 t1.2 qr1.1 qr1.2 hval ht1 hb1.1 hb1.2.1
      have hi2 := tile_mem_interior T (n / 31680) t2.1 t2.2 qr2.1 qr2.2 hval ht2 hb2.1 hb2.2.1
      have hinj := encode_inj (n / 31680) t2.1 t2.2 qr2.1 qr2.2 t1.1 t1.2 qr1.1 qr1.2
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
    have hi := tile_mem_interior T (n / 31680) tile.1 tile.2 qr.1 qr.2 hval htile hsound.1 hsound.2.1
    dsimp only at hi
    have hcw := List.all_eq_true.mp hcor w hw_mem
    simp only [Bool.and_eq_true] at hcw
    have hq8 : (120 * tile.1 + qr.1) % 8 = qr.1 % 8 := by omega
    have hr8 : (120 * tile.2 + qr.2) % 8 = qr.2 % 8 := by omega
    have hq3 : (120 * tile.1 + qr.1) % 3 = qr.1 % 3 := by omega
    have hr3 : (120 * tile.2 + qr.2) % 3 = qr.2 % 3 := by omega
    have hq5 : (120 * tile.1 + qr.1) % 5 = qr.1 % 5 := by omega
    have hr5 : (120 * tile.2 + qr.2) % 5 = qr.2 % 5 := by omega
    exact witness_of_trap_interior w T n (120 * tile.1 + qr.1) (120 * tile.2 + qr.2)
      (hwf_ws w hw_mem) hdx hcw.1.1.1 hcw.1.1.2 hcw.1.2 hcw.2
      (by rw [hq8, hr8]; exact hw2)
      (by rw [hq3, hr3]; exact hw3)
      (by rw [hq5, hr5]; exact hw5)
      hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  · intro s hs
    unfold trapSums at hs
    rcases List.mem_flatMap.mp hs with ⟨tile, htile, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨qr, hqr, rfl⟩
    have hsound := profileResidues_sound _ hwf_ws qr.1 qr.2 hqr
    have hi := tile_mem_interior T (n / 31680) tile.1 tile.2 qr.1 qr.2 hval htile hsound.1 hsound.2.1
    exact ⟨tile.1, tile.2, qr.1, qr.2, htile, hsound.1, hsound.2.1, hi.2.2.2.2.2, rfl⟩

private theorem weighted_area_step (aT pT aR t lenTiles lenT lenR kR : Nat)
    (hmulT : (aT * (t * t)) * pT ≤ (2 * 14400 * lenTiles + 2000000000000 * t) * pT)
    (hlinT : 2000000000000 * t * pT ≤ 14400 * 2000000000000 * t)
    (hlenT : lenT = lenTiles * pT)
    (hih : aR * (t * t) ≤ 2 * 14400 * lenR + kR * (14400 * 2000000000000) * t) :
    (aT * pT + aR) * (t * t) ≤ 2 * 14400 * (lenT + lenR) + (kR + 1) * (14400 * 2000000000000) * t := by
  grind

private theorem allTrapSums_props (n : Nat) :
    ∀ ts : List TrapSpec,
      isSortedX0 ts = true →
      allTrapsDisjointLoop ts = true →
      ts.all trapCornersOk = true →
      (allTrapSums n ts).Nodup ∧
      (∀ s ∈ allTrapSums n ts, IsConsecSum n (piTailRev n) s) ∧
      weightedAreaSum ts * ((n / 31680) * (n / 31680)) ≤
        2 * 14400 * (allTrapSums n ts).length +
        ts.length * (14400 * 2000000000000) * (n / 31680)
  | [], _, _, _ => by simp [allTrapSums, weightedAreaSum]
  | T :: rest, hsort, hdisj, hcor => by
    have hsort' : isSortedX0 rest = true := by
      cases rest with
      | nil => rfl
      | cons _ _ => unfold isSortedX0 at hsort; exact (Bool.and_eq_true _ _ |>.mp hsort).2
    unfold allTrapsDisjointLoop at hdisj
    simp only [Bool.and_eq_true] at hdisj
    simp only [List.all_cons, Bool.and_eq_true] at hcor
    have ih := allTrapSums_props n rest hsort' hdisj.2 hcor.2
    have hT := trapSums_props n T hcor.1
    have hTval : trapValid T = true := by
      unfold trapCornersOk at hcor; simp only [Bool.and_eq_true] at hcor; exact hcor.1.1.1
    have hTar := trapTiles_area_lower T (n / 31680) hTval
    have hpt_le : getProfileTarget T.profId ≤ 14400 := by
      have hpid : T.profId < profileTable.length := by
        unfold trapCornersOk at hcor; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcor; exact hcor.1.1.2
      have ⟨_, hcrt⟩ := profile_props T.profId hpid
      rw [← hcrt]
      have hcell : ∀ q8 r8, crtCellCount (getProfileWitnesses T.profId) q8 r8 ≤ 225 := by
        intro q8 r8; unfold crtCellCount; dsimp only
        split
        · exact Nat.le_refl 225
        · let pass2 := (getProfileWitnesses T.profId).filter fun w => wHitsMod w (q8 : Int) (r8 : Int) (w.d2 : Int)
          let act3 := pass2.filter (fun w => w.d3 == 3)
          let act5 := pass2.filter (fun w => w.d5 == 5)
          let c3 := if act3.isEmpty then 0 else ((gridPairs 3 3).filter fun p => act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3).length
          let c5 := if act5.isEmpty then 0 else ((gridPairs 5 5).filter fun p => act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5).length
          change c3 * 25 + (9 - c3) * c5 ≤ 225
          have h3 : c3 ≤ 9 := by
            dsimp only [c3]; split
            · omega
            · have := List.length_filter_le (fun p : Nat × Nat => act3.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 3) (gridPairs 3 3)
              rw [gridPairs_length] at this; exact this
          have h5 : c5 ≤ 25 := by
            dsimp only [c5]; split
            · omega
            · have := List.length_filter_le (fun p : Nat × Nat => act5.any fun w => wHitsMod w (p.1 : Int) (p.2 : Int) 5) (gridPairs 5 5)
              rw [gridPairs_length] at this; exact this
          have hle : (9 - c3) * c5 ≤ (9 - c3) * 25 := Nat.mul_le_mul_left (9 - c3) h5
          omega
      have hsum_le : ∀ xs : List (Nat × Nat),
          sumNatList (fun p => crtCellCount (getProfileWitnesses T.profId) p.1 p.2) xs ≤ xs.length * 225 := by
        intro xs; induction xs with
        | nil => simp [sumNatList]
        | cons x xs ihx =>
          simp only [sumNatList, List.length_cons]
          have := hcell x.1 x.2; grind
      have htot := hsum_le (gridPairs 8 8)
      rw [gridPairs_length] at htot; exact htot
    refine ⟨?_, ?_, ?_⟩
    · unfold allTrapSums; simp only [List.flatMap_cons]
      refine nodup_append_disj hT.1 ih.1 ?_
      intro s hsT hsRest
      rcases List.mem_flatMap.mp hsRest with ⟨U, hU, hsU⟩
      have hUcor := List.all_eq_true.mp hcor.2 U hU
      have hUval : trapValid U = true := by
        unfold trapCornersOk at hUcor; simp only [Bool.and_eq_true] at hUcor; exact hUcor.1.1
      have hUprops := trapSums_props n U hUcor
      rcases hT.2.2.2 s hsT with ⟨u1, v1, q1, r1, ht1, hq1, hr1, hr1lt, heq1⟩
      rcases hUprops.2.2.2 s hsU with ⟨u2, v2, q2, r2, ht2, hq2, hr2, hr2lt, heq2⟩
      have hinj := encode_inj (n / 31680) u1 v1 q1 r1 u2 v2 q2 r2 hq1 hr1 hq2 hr2 hr1lt hr2lt (heq1.symm.trans heq2)
      have hTU := checkDisjointAfter_sound hsort' hdisj.1 U hU
      rw [hinj.1, hinj.2.1] at ht1
      exact trapsDisjoint_sound T U (n / 31680) u2 v2 hTval hUval hTU ht1 ht2
    · intro s hs
      unfold allTrapSums at hs; simp only [List.flatMap_cons, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact hT.2.2.1 s h1
      · exact ih.2.1 s h2
    · unfold allTrapSums weightedAreaSum
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hmulT := Nat.mul_le_mul_right (getProfileTarget T.profId) hTar
      have hlinT : 2000000000000 * (n / 31680) * getProfileTarget T.profId ≤ 14400 * 2000000000000 * (n / 31680) := by
        have h1 := Nat.mul_le_mul_left (2000000000000 * (n / 31680)) hpt_le
        have h2 : 2000000000000 * (n / 31680) * 14400 = 14400 * 2000000000000 * (n / 31680) := by
          rw [Nat.mul_comm (2000000000000 * (n / 31680)) 14400, ← Nat.mul_assoc]
        omega
      exact weighted_area_step ((T.x1 - T.x0) * ((T.y0h - T.y0l) + (T.y1h - T.y1l)))
        (getProfileTarget T.profId) (weightedAreaSum rest) (n / 31680)
        (trapTiles T (n / 31680)).length (trapSums n T).length (allTrapSums n rest).length rest.length
        hmulT hlinT hT.2.1 ih.2.2

set_option maxRecDepth 4000 in
private theorem trapTable_length_eq : trapTable.length = 366 := by decide

/-- **MAIN THEOREM (Erdős Problem #34 — Machine-Verified Lower Bound `492163 / 1393920 > 0.353078`).**
    For EVERY integer `n : Nat`, the explicit Tail-Only Pair-2 Reversal 3-phase O_4
    permutation `piTailRev n` on `{1, ..., n}` is a valid bijection (`IsPerm n (piTailRev n)`)
    whose number of distinct consecutive sums `S(π_n)` satisfies:
      `1393920 * S(π_n) + 21000000000000000 * n ≥ 492163 * n^2`,
    establishing unconditionally:
      `lim inf_{n → ∞} f(n) / n^2 ≥ 492163 / 1393920 = 0.353078368916...`. -/
theorem erdos34_lower_bound_492163_1393920 (n : Nat) :
    ∃ π : Nat → Nat,
      IsPerm n π ∧
      1393920 * distinctSumCount n π + 21000000000000000 * n ≥ 492163 * (n * n) := by
  refine ⟨piTailRev n, piTailRev_isPerm n, ?_⟩
  have hdisj := cert_traps_disjoint
  unfold allTrapsDisjoint at hdisj
  simp only [Bool.and_eq_true] at hdisj
  have hmain := allTrapSums_props n trapTable hdisj.1 hdisj.2 cert_traps_corners
  have hS : (allTrapSums n trapTable).length ≤ distinctSumCount n (piTailRev n) :=
    length_le_distinctSumCount hmain.1 hmain.2.1
  have hbd := hmain.2.2
  rw [cert_weighted_area, trapTable_length_eq] at hbd
  let t := n / 31680
  let rem := n % 31680
  have hn_eq : n = 31680 * t + rem := by dsimp only [t, rem]; omega
  have hrem_lt : rem < 31680 := by dsimp only [rem]; omega
  have hn_sq : n * n ≤ (31680 * t) * (31680 * t) + 63360 * n := by
    have : n * n = (31680 * t) * (31680 * t) + 2 * rem * (31680 * t) + rem * rem := by
      rw [hn_eq]; grind
    have h1 : 2 * rem * (31680 * t) ≤ 63360 * (31680 * t) :=
      Nat.mul_le_mul_right (31680 * t) (by omega)
    have h2 : rem * rem ≤ 63360 * rem := Nat.mul_le_mul_right rem (by omega)
    omega
  have hscale : 492163 * ((31680 * t) * (31680 * t)) ≤
                1393920 * distinctSumCount n (piTailRev n) + 20000000000000000 * n := by
    have hid1 : 242 * 10205491968000 = 5 * 492163 * (31680 * 31680) := by decide
    have hid2 : 242 * (2 * 14400) = 5 * 1393920 := by decide
    have hmul := Nat.mul_le_mul_left 242 hbd
    have hlin : 242 * (366 * (14400 * 2000000000000) * t) ≤ 5 * (20000000000000000 * n) := by
      have ht_le : 31680 * t ≤ n := by omega
      have hcoeff : 242 * (366 * (14400 * 2000000000000)) ≤ 5 * 20000000000000000 * 31680 := by decide
      calc 242 * (366 * (14400 * 2000000000000) * t)
          = (242 * (366 * (14400 * 2000000000000))) * t := by grind
        _ ≤ (5 * 20000000000000000 * 31680) * t := Nat.mul_le_mul_right t hcoeff
        _ = (5 * 20000000000000000) * (31680 * t) := by grind
        _ ≤ (5 * 20000000000000000) * n := Nat.mul_le_mul_left _ ht_le
        _ = 5 * (20000000000000000 * n) := by grind
    have hS_mul : 1393920 * (allTrapSums n trapTable).length ≤ 1393920 * distinctSumCount n (piTailRev n) :=
      Nat.mul_le_mul_left 1393920 hS
    have h5 : 5 * (492163 * ((31680 * t) * (31680 * t))) ≤
              5 * (1393920 * distinctSumCount n (piTailRev n) + 20000000000000000 * n) := by
      grind
    omega
  have hrem_term : 492163 * (63360 * n) ≤ 1000000000000000 * n := by
    have : 492163 * 63360 ≤ 1000000000000000 := by decide
    calc 492163 * (63360 * n) = (492163 * 63360) * n := by grind
      _ ≤ 1000000000000000 * n := Nat.mul_le_mul_right n this
  have h1 := Nat.mul_le_mul_left 492163 hn_sq
  grind

end Erdos34LowerTailRev

#print axioms Erdos34LowerTailRev.erdos34_lower_bound_492163_1393920

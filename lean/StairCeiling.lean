/-
# StairCeiling.lean: the inequality behind a shape ceiling, and the exact ceilings of stepped shapes

Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.  Imports `OEUpper` for S(π) and its lemmas.
Checked with 4.36.0 and 4.37.0.  Build as for `Layouts.lean` (with `LEAN_PATH` set to this folder):

    lean -o OEUpper.olean OEUpper.lean
    lean StairCeiling.lean                 -- about a minute

Part 1, for every arrangement of positive values:
  `ceiling_bound`  for any set A of sums, S ≤ (possible sums in A) + (runs whose sum is outside A)
  `general_from_ceiling`  the bound of `OEUpper.lean` is the case A = the even numbers
  `cell_bound`     cut the sums into cells by any rule: S ≤ Σ over the cells of min(possible sums, runs)
  `window_bound`   the cells of a ceiling: windows of W sums, each parity apart

Part 2 defines the ceiling of a stepped shape as exact arithmetic: ∫ min(runs per target, 1) over the sums, where
the number of runs at a distance is a straight line between whole points.

Part 3, the `E_K‖O_flat` family (the odd values in one flat block, the even values in K steps):
  `ceiling_1` … `ceiling_20`   3/8, 25/64, 85/216, 103/256, 649/1600, 10529/25920, 8913/21952, 1817/4480, 527/1296,
                               4071/10000, and 433303/1064448, 36705/90112, 610037/1497600 at K = 12, 16, 20
  `best_1` … `best_4`          for every order of the steps and every place of the odd block the ceiling is at most
                               the value above (`best_5`, `best_6` are in `StairOrders.lean`, which takes
                               about 25 minutes)
  `all_runs_2`, `all_runs_4`   the densities hold every run: 5/16 of n² with an even sum, 3/16 with an odd sum
  `as_if_stair`, `as_if_nested_stair`, `values_close`, `short_of_386`, `denominators`

Part 4, the tents (K even steps up, K odd steps down, parities not told apart): `tent_1` … `tent_10`.

Not in Lean:
  * that the number of runs of a design in a window is the density of its shape times the window, which is what
    turns `window_bound` into the ceiling of Part 2.  Until then Parts 3 and 4 are values of a definition, and
    Part 1 is the only statement here about arrangements;
  * that the orders listed for K ≥ 7 are the best ones (they are the best of a search, not of every order);
  * any limit of the values as K grows.
-/
import OEUpper

set_option autoImplicit false

namespace E34Stair

open E34OE

/-! ## Part 1. The inequality: distinct sums ≤ targets where A holds + runs where it fails -/

/-- the possible sums 1, …, T -/
def targets (T : Nat) : List Nat := (List.range T).map (· + 1)

theorem length_split (A : Nat → Bool) :
    ∀ l : List Nat, l.length = l.countP A + l.countP (fun s => !A s)
  | [] => rfl
  | a :: l => by
    have ih := length_split A l
    simp only [List.length_cons, List.countP_cons]
    cases A a <;> simp <;> omega

/-- For any set A of sums: S(π) is at most the number of possible sums in A plus the number of runs whose sum is
    outside A.  With A = the even numbers this is `general_bound`. -/
theorem ceiling_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (A : Nat → Bool) :
    distinctSumCount n π ≤
      (targets (rangeSum π 0 n)).countP A + (allConsecSums n π).countP (fun s => !A s) := by
  have hnd : (allConsecSums n π).eraseDups.Nodup := nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n π).eraseDups, x ∈ allConsecSums n π :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := length_split A (allConsecSums n π).eraseDups
  have h1 : (allConsecSums n π).eraseDups.countP A ≤ (targets (rangeSum π 0 n)).countP A := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    obtain ⟨b1, b2⟩ := sum_bounds n π hpos x (hmem x hx.1)
    refine ⟨?_, hx.2⟩
    simp only [targets, List.mem_map, List.mem_range]
    exact ⟨x - 1, by omega, by omega⟩
  have h2 : (allConsecSums n π).eraseDups.countP (fun s => !A s) ≤
      (allConsecSums n π).countP (fun s => !A s) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
  unfold distinctSumCount
  omega

theorem targets_even (T : Nat) : (targets T).countP (fun s => s % 2 == 0) = T / 2 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : targets (T + 1) = targets T ++ [T + 1] := by
      simp [targets, List.range_succ]
    rw [e, List.countP_append, ih]
    rcases Nat.mod_two_eq_zero_or_one T with h | h
    · have h1 : (T + 1) % 2 = 1 := by omega
      simp [h1]; omega
    · have h1 : (T + 1) % 2 = 0 := by omega
      simp [h1]; omega

/-- `general_bound` of `OEUpper.lean` is the case A = the even numbers: S ≤ ⌊T/2⌋ + (runs with an odd sum). -/
theorem general_from_ceiling (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    distinctSumCount n π ≤
      rangeSum π 0 n / 2 + (allConsecSums n π).countP (fun s => !(s % 2 == 0)) := by
  have h := ceiling_bound n π hpos (fun s => s % 2 == 0)
  rw [targets_even] at h
  exact h

/-! ### The same inequality cell by cell: S ≤ Σ over cells of min(targets, runs) -/

theorem sumTo_congr (f g : Nat → Nat) : ∀ M, (∀ j, j < M → g j = f j) → sumTo g M = sumTo f M
  | 0, _ => rfl
  | M + 1, h => by
    have ih := sumTo_congr f g M (fun j hj => h j (by omega))
    simp only [sumTo, ih, h M (by omega)]

theorem sumTo_bump (f g : Nat → Nat) (k d : Nat) (hg : ∀ j, g j = f j + if j = k then d else 0) :
    ∀ M, k < M → sumTo g M = sumTo f M + d
  | 0, h => by omega
  | M + 1, h => by
    by_cases hk : k < M
    · have ih := sumTo_bump f g k d hg M hk
      have e := hg M
      have : ¬ M = k := by omega
      simp only [this, ite_false] at e
      simp only [sumTo, ih, e]; omega
    · have hkM : k = M := by omega
      have e1 : sumTo g M = sumTo f M :=
        sumTo_congr f g M (fun j hj => by
          have := hg j
          have hne : ¬ j = k := by omega
          simpa [hne] using this)
      have e := hg M
      simp only [hkM, ite_true] at e
      simp only [sumTo, e1, e]; omega

theorem sumTo_add (f g : Nat → Nat) : ∀ M, sumTo f M + sumTo g M = sumTo (fun j => f j + g j) M
  | 0 => rfl
  | M + 1 => by
    have ih := sumTo_add f g M
    simp only [sumTo]; omega

/-- A count that depends only on the cell of a sum is the sum over the cells. -/
theorem countP_by_key (key : Nat → Nat) (B : Nat → Bool) (M : Nat) :
    ∀ l : List Nat, (∀ s ∈ l, key s < M) →
      l.countP (fun s => B (key s)) =
        sumTo (fun j => if B j = true then l.countP (fun s => key s == j) else 0) M
  | [], _ => by
    have : sumTo (fun j => if B j = true then ([] : List Nat).countP (fun s => key s == j) else 0) M
        = sumTo (fun _ => 0) M := sumTo_congr _ _ M (fun j _ => by simp)
    rw [this]
    have z : ∀ M, sumTo (fun _ => 0) M = 0 := by
      intro M; induction M with
      | zero => rfl
      | succ M ih => simp [sumTo, ih]
    simp [z]
  | a :: l, h => by
    have ih := countP_by_key key B M l (fun s hs => h s (List.mem_cons_of_mem a hs))
    have ha : key a < M := h a List.mem_cons_self
    have hb := sumTo_bump (fun j => if B j = true then l.countP (fun s => key s == j) else 0)
      (fun j => if B j = true then (a :: l).countP (fun s => key s == j) else 0) (key a)
      (if B (key a) = true then 1 else 0) (by
        intro j
        simp only [List.countP_cons]
        by_cases hj : j = key a
        · subst hj; cases B (key a) <;> simp
        · have hne : ¬ key a = j := fun e => hj e.symm
          cases B j <;> simp [hj, hne]) M ha
    rw [hb, ← ih, List.countP_cons]

/-- Cut the sums into cells by any rule `key` (for instance a window of the sum together with its parity).  Then
    S(π) ≤ Σ over the cells of min(possible sums in the cell, runs with sum in the cell). -/
theorem cell_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (key : Nat → Nat) (M : Nat)
    (hkey : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → key s < M) :
    distinctSumCount n π ≤
      sumTo (fun j => min ((targets (rangeSum π 0 n)).countP (fun s => key s == j))
                          ((allConsecSums n π).countP (fun s => key s == j))) M := by
  let t : Nat → Nat := fun j => (targets (rangeSum π 0 n)).countP (fun s => key s == j)
  let r : Nat → Nat := fun j => (allConsecSums n π).countP (fun s => key s == j)
  have hb := ceiling_bound n π hpos (fun s => decide (t (key s) ≤ r (key s)))
  have e1 := countP_by_key key (fun j => decide (t j ≤ r j)) M (targets (rangeSum π 0 n)) (by
    intro s hs
    simp only [targets, List.mem_map, List.mem_range] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact hkey _ (by omega) (by omega))
  have e2 := countP_by_key key (fun j => !decide (t j ≤ r j)) M (allConsecSums n π) (by
    intro s hs
    obtain ⟨b1, b2⟩ := sum_bounds n π hpos s hs
    exact hkey s b1 b2)
  rw [e1, e2, sumTo_add] at hb
  have e3 : sumTo (fun j => (if decide (t j ≤ r j) = true then t j else 0) +
        (if (!decide (t j ≤ r j)) = true then r j else 0)) M = sumTo (fun j => min (t j) (r j)) M :=
    sumTo_congr _ _ M (fun j _ => by
      by_cases h : t j ≤ r j
      · simp [h, Nat.min_eq_left h]
      · simp [h]; omega)
  rw [e3] at hb
  exact hb

/-- The cells used for a ceiling: windows of W consecutive sums, each parity apart. -/
theorem window_bound (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (W : Nat) :
    distinctSumCount n π ≤
      sumTo (fun j => min ((targets (rangeSum π 0 n)).countP (fun s => 2 * (s / W) + s % 2 == j))
                          ((allConsecSums n π).countP (fun s => 2 * (s / W) + s % 2 == j)))
        (2 * (rangeSum π 0 n / W) + 2) := by
  apply cell_bound n π hpos (fun s => 2 * (s / W) + s % 2)
  intro s _ h2
  have := Nat.div_le_div_right (c := W) h2
  have := Nat.mod_lt s (by omega : 0 < 2)
  show 2 * (s / W) + s % 2 < 2 * (rangeSum π 0 n / W) + 2
  omega

/-! ## Part 2. The ceiling of a stepped shape, as exact arithmetic

Coordinates: the prefix sum.  A piece of the arrangement in which the values keep one mean occupies a stretch of that
axis (its `mass`) and holds a fixed number of prefix sums per unit of it: `w0` of colour 0 (even) and `w1` of colour 1
(odd).  A run is a pair of prefix sums; its sum is their distance; it is even when the colours agree. -/

structure Piece where
  mass : Nat
  w0 : Nat
  w1 : Nat

/-- the pieces with the point where each begins -/
def place : Nat → List Piece → List (Nat × Piece)
  | _, [] => []
  | g, p :: ps => (g, p) :: place (g + p.mass) ps

/-- the length of the set of points u of the stretch [g, g + m] with u + x in the stretch [g', g' + m'] -/
def ov (g m g' m' x : Nat) : Nat := min (g + m) (g' + m' - x) - max g (g' - x)

/-- both ends of one colour: the sum is even -/
def same (p q : Piece) : Nat := p.w0 * q.w0 + p.w1 * q.w1
/-- ends of different colours: the sum is odd -/
def cross (p q : Piece) : Nat := p.w0 * q.w1 + p.w1 * q.w0

/-- the runs at distance x per unit distance: over the pairs of pieces, the first not after the second,
    (pairs of prefix sums per unit² of the kind f) × (length where both ends fit); a pair of pieces with no
    such pairs is passed over -/
def dens (f : Piece → Piece → Nat) (x : Nat) : List (Nat × Piece) → Nat
  | [] => 0
  | gp :: rest =>
      (gp :: rest).foldl (fun acc gq =>
        if f gp.2 gq.2 = 0 then acc else acc + f gp.2 gq.2 * ov gp.1 gp.2.mass gq.1 gq.2.mass x) 0
        + dens f x rest

/-- twice ∫₀¹ min(y0 + (y1 − y0)·t, c) dt for a straight line from y0 to y1 and a cap c: a trapezium where the line
    is under the cap, a rectangle where it is over, and both when it crosses, at t = (c − y0)/(y1 − y0). -/
def capArea2 (c y0 y1 : Nat) : Rat :=
  if y0 ≤ c ∧ y1 ≤ c then ((y0 + y1 : Nat) : Rat)
  else if c ≤ y0 ∧ c ≤ y1 then ((2 * c : Nat) : Rat)
  else
    let t : Rat := ((c : Rat) - (y0 : Rat)) / ((y1 : Rat) - (y0 : Rat))
    if y0 < c then ((y0 + c : Nat) : Rat) * t + ((2 * c : Nat) : Rat) * (1 - t)
    else ((2 * c : Nat) : Rat) * t + ((c + y1 : Nat) : Rat) * (1 - t)

/-- the sum of the capped areas (doubled) over consecutive unit cells, from the values at the integer points -/
def cells2 (c : Nat) : List Nat → Rat
  | y0 :: y1 :: rest => capArea2 c y0 y1 + cells2 c (y1 :: rest)
  | _ => 0

def total (ps : List Piece) : Nat := (ps.map (·.mass)).sum

/-- twice ∫ min(runs of the kind f, c) over the whole range of sums.  Every corner of the density is at an integer
    (a difference of two ends of pieces), so it is a straight line on each unit cell. -/
def capped2 (c : Nat) (f : Piece → Piece → Nat) (ps : List Piece) : Rat :=
  cells2 c ((List.range (total ps + 1)).map fun x => dens f x (place 0 ps))

/-- twice the number of runs of the kind f: the same sum without the cap -/
def runs2 (f : Piece → Piece → Nat) (ps : List Piece) : Nat :=
  let ys := (List.range (total ps + 1)).map fun x => dens f x (place 0 ps)
  (ys.zip ys.tail).foldl (fun acc y => acc + y.1 + y.2) 0

/-! ### The `E_K‖O_flat` family: the odd values in one flat block, the even values in K steps

Unit of the prefix-sum axis: n²/(4K²).  Step i of the even values (i = 1 … K) has n/(2K) values of mean
(2i − 1)n/(2K): mass 2i − 1, and 2K/(2i − 1) prefix sums per unit of mass, in units of n/(4K²), all of colour 0.  The
odd block has n/2 values of mean n/2: mass K², and 1 prefix sum of each colour per unit of mass in the same units.
(The even steps after the odd block have colour 0 again when the number of odd values is even.)

To stay in whole numbers every weight is multiplied by L = 1·3·5·…·(2K − 1).  Per unit of mass there are n²/(8K²)
possible sums of one parity and (n²/(16K⁴L²))·dens runs, so the runs fit their targets when dens ≤ 2K²L², and
distinct sums / n² ≤ (capped same + capped cross)/(16K⁴L²). -/

/-- the product of the odd numbers 2j + 1, j < K, leaving out 2i − 1 -/
def oddProdWithout (K i : Nat) : Nat := (List.range K).foldl (fun a j => if j + 1 = i then a else a * (2 * j + 1)) 1

def evenStep (K i : Nat) : Piece := ⟨2 * i - 1, 2 * K * oddProdWithout K i, 0⟩
def oddBlock (K : Nat) : Piece := ⟨K * K, oddProdWithout K 0, oddProdWithout K 0⟩

/-- even steps `before` (in this order), the odd block, even steps `after` -/
def stair (K : Nat) (before after : List Nat) : List Piece :=
  before.map (evenStep K) ++ [oddBlock K] ++ after.map (evenStep K)

/-- `l` holds each of the steps 1, …, K once -/
def isOrder (K : Nat) (l : List Nat) : Bool :=
  l.length == K && l.all (fun x => decide (1 ≤ x ∧ x ≤ K)) && (List.range K).all fun i => l.count (i + 1) == 1

def isLayout (K : Nat) (before after : List Nat) : Bool := isOrder K (before ++ after)

/-- the cap: runs per target = 1 -/
def cap (K : Nat) : Nat := 2 * K * K * (oddProdWithout K 0 * oddProdWithout K 0)
/-- what the doubled sums are divided by to give a fraction of n² -/
def unit2 (K : Nat) : Nat := 32 * (K * K * K * K) * (oddProdWithout K 0 * oddProdWithout K 0)

def ceiling (K : Nat) (before after : List Nat) : Rat :=
  (capped2 (cap K) same (stair K before after) + capped2 (cap K) cross (stair K before after)) / (unit2 K : Rat)

/-! ## Part 3. The values -/

/-- the flat shape: 3/8 -/
theorem ceiling_1 : isLayout 1 [] [1] = true ∧ ceiling 1 [] [1] = 3 / 8 := by decide +kernel
/-- the tail-reversed 3-phase O_4's shape (two steps): 25/64 -/
theorem ceiling_2 : isLayout 2 [1, 2] [] = true ∧ ceiling 2 [1, 2] [] = 25 / 64 := by decide +kernel
theorem ceiling_3 : isLayout 3 [1, 2, 3] [] = true ∧ ceiling 3 [1, 2, 3] [] = 85 / 216 := by decide +kernel
theorem ceiling_4 : isLayout 4 [1, 3, 4] [2] = true ∧ ceiling 4 [1, 3, 4] [2] = 103 / 256 := by decide +kernel
theorem ceiling_5 : isLayout 5 [1, 3, 4, 5] [2] = true ∧ ceiling 5 [1, 3, 4, 5] [2] = 649 / 1600 := by
  decide +kernel
theorem ceiling_6 : isLayout 6 [1, 3, 4, 5, 6] [2] = true ∧ ceiling 6 [1, 3, 4, 5, 6] [2] = 10529 / 25920 := by
  decide +kernel
theorem ceiling_7 : isLayout 7 [2] [7, 6, 5, 4, 3, 1] = true ∧ ceiling 7 [2] [7, 6, 5, 4, 3, 1] = 8913 / 21952 := by
  decide +kernel
theorem ceiling_8 : isLayout 8 [2] [8, 7, 6, 5, 4, 3, 1] = true ∧
    ceiling 8 [2] [8, 7, 6, 5, 4, 3, 1] = 1817 / 4480 := by decide +kernel
theorem ceiling_9 : isLayout 9 [1, 4] [9, 8, 7, 6, 5, 3, 2] = true ∧
    ceiling 9 [1, 4] [9, 8, 7, 6, 5, 3, 2] = 527 / 1296 := by decide +kernel
theorem ceiling_10 : isLayout 10 [1, 4] [10, 9, 8, 7, 6, 5, 3, 2] = true ∧
    ceiling 10 [1, 4] [10, 9, 8, 7, 6, 5, 3, 2] = 4071 / 10000 := by decide +kernel

theorem ceiling_12 : isLayout 12 [2, 4] [12, 11, 10, 9, 8, 7, 6, 5, 3, 1] = true ∧
    ceiling 12 [2, 4] [12, 11, 10, 9, 8, 7, 6, 5, 3, 1] = 433303 / 1064448 := by decide +kernel
theorem ceiling_16 : isLayout 16 [1, 4, 5] [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 3, 2] = true ∧
    ceiling 16 [1, 4, 5] [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 3, 2] = 36705 / 90112 := by decide +kernel
private theorem cells2_append (c : Nat) : ∀ (a : List Nat) (x : Nat) (b : List Nat),
    cells2 c (a ++ x :: b) = cells2 c (a ++ [x]) + cells2 c (x :: b)
  | [], _, _ => by simp [cells2, Rat.zero_add]
  | [_], _, _ => by simp [cells2, Rat.add_zero]
  | _ :: y1 :: rest, x, b => by
      have ih := cells2_append c (y1 :: rest) x b
      simp only [List.cons_append, cells2] at ih ⊢
      rw [ih, Rat.add_assoc]

private def densRange (f : Piece → Piece → Nat) (pl : List (Nat × Piece)) (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => dens f start pl :: densRange f pl (start + 1) len

private theorem densRange_eq_map (f : Piece → Piece → Nat) (pl : List (Nat × Piece)) :
    ∀ (len start : Nat), densRange f pl start len = (List.range len).map (fun i => dens f (start + i) pl)
  | 0, _ => rfl
  | len + 1, start => by
      rw [densRange, densRange_eq_map f pl len (start + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
      have h0 : dens f start pl = dens f (start + 0) pl := by simp
      rw [h0]
      congr 1
      apply List.map_congr_left
      intro a _
      simp only [Function.comp]
      congr 1
      omega

private theorem map_dens_eq_densRange (f : Piece → Piece → Nat) (pl : List (Nat × Piece)) (N : Nat) :
    (List.range N).map (fun x => dens f x pl) = densRange f pl 0 N := by
  rw [densRange_eq_map]
  apply List.map_congr_left
  intro a _
  simp

private theorem densRange_add (f : Piece → Piece → Nat) (pl : List (Nat × Piece)) (start : Nat) :
    ∀ (a b : Nat), densRange f pl start (a + b) = densRange f pl start a ++ densRange f pl (start + a) b
  | 0, _ => by simp [densRange]
  | a + 1, b => by
      rw [Nat.succ_add, densRange, densRange, densRange_add f pl (start + 1) a b, List.cons_append]
      simp [Nat.add_assoc, Nat.add_comm 1 a]

private theorem cells2_densRange_split (c : Nat) (f : Piece → Piece → Nat) (pl : List (Nat × Piece))
    (start a b : Nat) :
    cells2 c (densRange f pl start (a + b + 1)) =
      cells2 c (densRange f pl start (a + 1)) + cells2 c (densRange f pl (start + a) (b + 1)) := by
  have h1 : a + b + 1 = a + (b + 1) := by omega
  rw [h1, densRange_add, densRange]
  have h2 := cells2_append c (densRange f pl start a) (dens f (start + a) pl) (densRange f pl (start + a + 1) b)
  rw [h2]
  congr 1
  rw [densRange_add, densRange, densRange]

private theorem cells2_densRange_split4 (c : Nat) (f : Piece → Piece → Nat) (pl : List (Nat × Piece)) :
    cells2 c (densRange f pl 0 801) =
      cells2 c (densRange f pl 0 201) + cells2 c (densRange f pl 200 201) +
      (cells2 c (densRange f pl 400 201) + cells2 c (densRange f pl 600 201)) := by
  have h0 := cells2_densRange_split c f pl 0 400 400
  have h1 := cells2_densRange_split c f pl 0 200 200
  have h2 := cells2_densRange_split c f pl 400 200 200
  change cells2 c (densRange f pl 0 (400 + 400 + 1)) = _
  rw [h0]
  change cells2 c (densRange f pl 0 (200 + 200 + 1)) + cells2 c (densRange f pl 400 (200 + 200 + 1)) = _
  rw [h1, h2]

private def stair20Pl : List (Nat × Piece) :=
  place 0 (stair 20 [1, 5, 6, 7] [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 4, 3, 2])

private theorem total_stair20 :
    total (stair 20 [1, 5, 6, 7] [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 4, 3, 2]) = 800 := by
  decide +kernel

private theorem stair20_same_0 :
    cells2 (cap 20) (densRange same stair20Pl 0 201) = 32733395232036068989512571050697524152878125000000000 := by decide +kernel
private theorem stair20_same_1 :
    cells2 (cap 20) (densRange same stair20Pl 200 201) = 32733395232036068989512571050697524152878125000000000 := by decide +kernel
private theorem stair20_same_2 :
    cells2 (cap 20) (densRange same stair20Pl 400 201) = 29073212193149645022369162507291080115944517187500000 := by decide +kernel
private theorem stair20_same_3 :
    cells2 (cap 20) (densRange same stair20Pl 600 201) = 23071086411483812877924363176470075859590335937500000 := by decide +kernel

private theorem stair20_cross_0 :
    cells2 (cap 20) (densRange cross stair20Pl 0 201) = 32728378619739971507675097859731900011245500000000000 := by decide +kernel
private theorem stair20_cross_1 :
    cells2 (cap 20) (densRange cross stair20Pl 200 201) = 31805160364458112478770842883694222942434141406250000 := by decide +kernel
private theorem stair20_cross_2 :
    cells2 (cap 20) (densRange cross stair20Pl 400 201) = 22371018165563409287504979377217226894757517187500000 := by decide +kernel
private theorem stair20_cross_3 :
    cells2 (cap 20) (densRange cross stair20Pl 600 201) = 8823907490566964459500500834097513622935335937500000 := by decide +kernel

theorem ceiling_20 : isLayout 20 [1, 5, 6, 7] [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 4, 3, 2] = true ∧
    ceiling 20 [1, 5, 6, 7] [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 4, 3, 2] = 610037 / 1497600 := by
  refine ⟨by decide +kernel, ?_⟩
  unfold ceiling capped2
  rw [total_stair20, map_dens_eq_densRange, map_dens_eq_densRange]
  change (cells2 (cap 20) (densRange same stair20Pl 0 801) +
      cells2 (cap 20) (densRange cross stair20Pl 0 801)) / (unit2 20 : Rat) = 610037 / 1497600
  rw [cells2_densRange_split4, cells2_densRange_split4,
      stair20_same_0, stair20_same_1, stair20_same_2, stair20_same_3,
      stair20_cross_0, stair20_cross_1, stair20_cross_2, stair20_cross_3]
  decide +kernel

/-- every run is counted: 5/16 of n² with an even sum and 3/16 with an odd sum (the 5:3 split) -/
theorem all_runs_2 : 16 * runs2 same (stair 2 [1, 2] []) = 5 * unit2 2 ∧
    16 * runs2 cross (stair 2 [1, 2] []) = 3 * unit2 2 := by decide +kernel
theorem all_runs_4 : 16 * runs2 same (stair 4 [1, 3, 4] [2]) = 5 * unit2 4 ∧
    16 * runs2 cross (stair 4 [1, 3, 4] [2]) = 3 * unit2 4 := by decide +kernel

/-! ### No other order of the steps does better, for K ≤ 5 -/

/-- every list of length m with members among 1, …, K -/
def lists (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (lists K m).flatMap fun l => (List.range K).map fun j => (j + 1) :: l

theorem mem_lists (K : Nat) : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x ∧ x ≤ K) → l ∈ lists K l.length
  | [], _ => by simp [lists]
  | a :: t, h => by
    have ih := mem_lists K t (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a List.mem_cons_self
    simp only [List.length_cons, lists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨t, ih, a - 1, by omega, by congr 1; omega⟩

/-- over every order of the steps and every place of the odd block, no ceiling is above b -/
def bestOver (K : Nat) (b : Rat) : Bool :=
  (lists K K).all fun l => !isOrder K l ||
    (List.range (K + 1)).all fun i => decide (ceiling K (l.take i) (l.drop i) ≤ b)

theorem best_of_check (K : Nat) (b : Rat) (h : bestOver K b = true) (before after : List Nat)
    (hl : isLayout K before after = true) : ceiling K before after ≤ b := by
  unfold isLayout at hl
  have hl' := hl
  unfold isOrder at hl'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hl'
  obtain ⟨⟨hlen, hrange⟩, _⟩ := hl'
  have hm := mem_lists K (before ++ after) hrange
  rw [hlen] at hm
  unfold bestOver at h
  rw [List.all_eq_true] at h
  have h1 := h _ hm
  rw [hl] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  have h2 := h1 before.length (by simp only [List.length_append] at hlen; omega)
  simpa using h2

/-- the same check for the orders that begin with the steps `pre`: small enough for the kernel one at a time -/
def chunk (K : Nat) (b : Rat) (pre : List Nat) : Bool :=
  (lists K (K - pre.length)).all fun l => !isOrder K (pre ++ l) ||
    (List.range (K + 1)).all fun i => decide (ceiling K ((pre ++ l).take i) ((pre ++ l).drop i) ≤ b)

theorem best_of_chunks (K m : Nat) (hm : m ≤ K) (b : Rat)
    (h : ∀ pre : List Nat, pre.length = m → (∀ x ∈ pre, 1 ≤ x ∧ x ≤ K) → chunk K b pre = true)
    (before after : List Nat) (hl : isLayout K before after = true) : ceiling K before after ≤ b := by
  unfold isLayout at hl
  have hl' := hl
  unfold isOrder at hl'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hl'
  obtain ⟨⟨hlen, hrange⟩, _⟩ := hl'
  have htl : ((before ++ after).take m).length = m := by rw [List.length_take]; omega
  have hpre := h ((before ++ after).take m) htl (fun x hx => hrange x (List.mem_of_mem_take hx))
  unfold chunk at hpre
  rw [List.all_eq_true] at hpre
  have ht := mem_lists K ((before ++ after).drop m) (fun x hx => hrange x (List.mem_of_mem_drop hx))
  have hdl : ((before ++ after).drop m).length = K - ((before ++ after).take m).length := by
    rw [htl, List.length_drop]; omega
  rw [hdl] at ht
  have h1 := hpre _ ht
  rw [List.take_append_drop, hl] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
  have h2 := h1 before.length (by simp only [List.length_append] at hlen; omega)
  simpa using h2

theorem best_1 (before after : List Nat) (h : isLayout 1 before after = true) :
    ceiling 1 before after ≤ 3 / 8 := best_of_check 1 _ (by decide +kernel) before after h
theorem best_2 (before after : List Nat) (h : isLayout 2 before after = true) :
    ceiling 2 before after ≤ 25 / 64 := best_of_check 2 _ (by decide +kernel) before after h
theorem best_3 (before after : List Nat) (h : isLayout 3 before after = true) :
    ceiling 3 before after ≤ 85 / 216 := best_of_check 3 _ (by decide +kernel) before after h
theorem best_4 (before after : List Nat) (h : isLayout 4 before after = true) :
    ceiling 4 before after ≤ 103 / 256 := best_of_check 4 _ (by decide +kernel) before after h

/-! ### The count as if every level were reached (METH-75)

With a flat odd block every level below the top is flat, and the odd loss on that count is 1/32: c = ceiling − 1/32
(CAND-30).  The owner's nested count (`synthesis/ruler_decomp.md` §4b) has one shape at every level: a shape that
loses s = 7/16 − ceiling at each level has the odd loss (s + 1/32)/3, and c = 41/96 − (4/3)·s with no tax. -/

theorem as_if_stair :
    (3 / 8 : Rat) - 1 / 32 = 11 / 32 ∧ (25 / 64 : Rat) - 1 / 32 = 23 / 64 ∧
    (85 / 216 : Rat) - 1 / 32 = 313 / 864 ∧ (103 / 256 : Rat) - 1 / 32 = 95 / 256 ∧
    (649 / 1600 : Rat) - 1 / 32 = 599 / 1600 ∧ (10529 / 25920 : Rat) - 1 / 32 = 9719 / 25920 ∧
    (610037 / 1497600 : Rat) - 1 / 32 = 563237 / 1497600 := by decide +kernel

/-- The nested count on the same ceilings: 41/96 − (4/3)·(7/16 − ceiling) is 11/32, 35/96, 955/2592, 73/192,
    923/2400, 14983/38880 for one to six steps, 26145/67584 at sixteen and 434537/1123200 at twenty; the last two
    lie between 0.3868 and 0.3869.  It needs a design whose right side has the top's shape loss at every level,
    which a flat odd block does not have. -/
theorem as_if_nested_stair :
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 3 / 8) = 11 / 32 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 25 / 64) = 35 / 96 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 85 / 216) = 955 / 2592 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 103 / 256) = 73 / 192 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 649 / 1600) = 923 / 2400 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 10529 / 25920) = 14983 / 38880 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 36705 / 90112) = 26145 / 67584 ∧
    (41 / 96 : Rat) - 4 / 3 * (7 / 16 - 610037 / 1497600) = 434537 / 1123200 ∧
    (3868 / 10000 : Rat) < 26145 / 67584 ∧ (26145 / 67584 : Rat) < 434537 / 1123200 ∧
    (434537 / 1123200 : Rat) < 3869 / 10000 := by decide +kernel

/-- From nine steps on the values found lie between 0.4066 and 0.4074; sixteen and twenty steps differ by less
    than 0.00002; all are below the 5:3 cap 7/16. -/
theorem values_close :
    (4066 / 10000 : Rat) < 527 / 1296 ∧ (527 / 1296 : Rat) < 4074 / 10000 ∧
    (4066 / 10000 : Rat) < 4071 / 10000 ∧ (4071 / 10000 : Rat) < 4074 / 10000 ∧
    (4066 / 10000 : Rat) < 433303 / 1064448 ∧ (433303 / 1064448 : Rat) < 4074 / 10000 ∧
    (4066 / 10000 : Rat) < 36705 / 90112 ∧ (36705 / 90112 : Rat) < 4074 / 10000 ∧
    (4066 / 10000 : Rat) < 610037 / 1497600 ∧ (610037 / 1497600 : Rat) < 4074 / 10000 ∧
    (36705 / 90112 : Rat) < 610037 / 1497600 ∧ (610037 / 1497600 : Rat) - 36705 / 90112 < 2 / 100000 ∧
    (610037 / 1497600 : Rat) < 7 / 16 := by decide +kernel

/-- With the levels below the top flat, twenty steps give less than 0.3761, and on that count 0.386 would need a
    ceiling more than 0.0099 above the twenty-step value. -/
theorem short_of_386 :
    (610037 / 1497600 : Rat) - 1 / 32 < 3761 / 10000 ∧
    (610037 / 1497600 : Rat) + 99 / 10000 < 386 / 1000 + 1 / 32 := by decide +kernel

/-- the denominators of the values, in primes: 3 enters at three steps, 5 at five, 7 at seven, 11 at twelve,
    13 at twenty -/
theorem denominators :
    216 = 2 ^ 3 * 3 ^ 3 ∧ 1600 = 2 ^ 6 * 5 ^ 2 ∧ 25920 = 2 ^ 6 * 3 ^ 4 * 5 ∧ 21952 = 2 ^ 6 * 7 ^ 3 ∧
    4480 = 2 ^ 7 * 5 * 7 ∧ 1296 = 2 ^ 4 * 3 ^ 4 ∧ 10000 = 2 ^ 4 * 5 ^ 4 ∧ 1064448 = 2 ^ 9 * 3 ^ 3 * 7 * 11 ∧
    90112 = 2 ^ 13 * 11 ∧ 1497600 = 2 ^ 9 * 3 ^ 2 * 5 ^ 2 * 13 := by decide

/-! ## Part 4. The tents: K even steps up, then K odd steps down, the parities not told apart

Step i of the odd values has n/(2K) values of mean (2i − 1)n/(2K): mass 2i − 1 and K/(2i − 1) prefix sums of each
colour per unit of mass.  With every sum a target the runs fit when the density of all runs is at most 4K²L². -/

def oddStep (K i : Nat) : Piece := ⟨2 * i - 1, K * oddProdWithout K i, K * oddProdWithout K i⟩

def tent (K : Nat) : List Piece :=
  ((List.range K).map fun j => evenStep K (j + 1)) ++ ((List.range K).map fun j => oddStep K (K - j))

/-- all the runs, whatever the colours of their ends -/
def tot (p q : Piece) : Nat := (p.w0 + p.w1) * (q.w0 + q.w1)

def balanced (K : Nat) (ps : List Piece) : Rat := capped2 (2 * cap K) tot ps / (unit2 K : Rat)

theorem tent_1 : balanced 1 (tent 1) = 3 / 8 := by decide +kernel
theorem tent_2 : balanced 2 (tent 2) = 41 / 96 := by decide +kernel
theorem tent_3 : balanced 3 (tent 3) = 31 / 72 := by decide +kernel
theorem tent_4 : balanced 4 (tent 4) = 12721 / 29568 := by decide +kernel
theorem tent_5 : balanced 5 (tent 5) = 103147 / 239400 := by decide +kernel
theorem tent_6 : balanced 6 (tent 6) = 1094593 / 2537568 := by decide +kernel
theorem tent_7 : balanced 7 (tent 7) = 2152625 / 4988984 := by decide +kernel
theorem tent_8 : balanced 8 (tent 8) = 98758393 / 228933120 := by decide +kernel
theorem tent_9 : balanced 9 (tent 9) = 4969089433 / 11516071320 := by decide +kernel
theorem tent_10 : balanced 10 (tent 10) = 196975499 / 456386080 := by decide +kernel

/-- the denominator of the tent shape's ceiling at four steps a side: 2, 3, 7 and 11, and no 5 -/
theorem tent_4_denominator : 29568 = 2 ^ 7 * 3 * 7 * 11 := by decide

/-- every tent value from two steps on is between 0.427 and 0.4317 -/
theorem tents_close :
    (427 / 1000 : Rat) < 41 / 96 ∧ (41 / 96 : Rat) < 31 / 72 ∧ (12721 / 29568 : Rat) < 31 / 72 ∧
    (31 / 72 : Rat) < 103147 / 239400 ∧ (103147 / 239400 : Rat) < 1094593 / 2537568 ∧
    (1094593 / 2537568 : Rat) < 2152625 / 4988984 ∧ (98758393 / 228933120 : Rat) < 2152625 / 4988984 ∧
    (2152625 / 4988984 : Rat) < 4969089433 / 11516071320 ∧
    (4969089433 / 11516071320 : Rat) < 196975499 / 456386080 ∧
    (196975499 / 456386080 : Rat) < 4317 / 10000 := by decide +kernel

#print axioms ceiling_bound
#print axioms cell_bound
#print axioms window_bound
#print axioms ceiling_20
#print axioms best_4
#print axioms tent_10

end E34Stair

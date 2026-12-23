/-
  VarLaneDesign.lean — lane designs with blocks of unequal length (Erdős #34, minimum side, 2026-12-17)

  Scope (SCOPES.md §6): `MIN-ALL`, `MIN-ODD-ALL` for the construction (it exists at every size); the counts of
  distinct sums are measured in `synthesis/all_n_remainder.log`, not proved here.
  Core Lean 4.37.0, Init only; imports `OEUpper` and `DigitAdditiveDefect`; no `sorry`, no `native_decide`.

  The lane design `digitLaneSeq B M V Y` of `DigitAdditiveDefect.lean` has B blocks of M lower pairs each. Here the
  block of position u has `size (V u)` lower pairs, any sizes ≥ 1, and with N = size 0 + … + size (B − 1),
  n = 2N:
    block u = (O + 1 + i, n − O − 1 − i) for i < size (V u) − 1, then (O + size (V u), n − O(W u)),
    O = offs size (V u), the lower values of block u being O + 1 .. O + size (V u).
  So the sizes of the gap between two levels can be filled by extending some blocks by one pair, with no tail.

  * `varLane_perm`, `varLane_isPerm`: for every B, all sizes ≥ 1 and bijections V, W of [0, B), the design is a
    permutation of 1 .. 2N.
  * `varLane_const_eq`: with every size M and W u = 2B − Y u it is `digitLaneSeq B M V Y`, entry by entry, so
    this generalizes the design of CNT-27 / `AllNMinBounds.lean`.
  * `offs_extended`: with sizes M + [v extended], N = B·M + (number of extended v < B).
  * `offs_add_periodic`: sizes periodic with period P give equal totals over every P consecutive blocks (so a
    set of extended blocks fixed by the lowest m digits makes every run of b^m consecutive blocks the same length).
  * `varLane_append_perm`, `varLane_append_isPerm`: one more value 2N + 1 at the end (odd sizes).
  * `digitRev_invol`, `digitRev_count`, `digitRev_design_size`, `digitRev_design_isPerm`: with the digit-reversed
    choice (v extended when its k base-b digits read backwards are below s) exactly s blocks are extended, and the
    design is a permutation of 1 .. 2(M·b^k + s) for every s ≤ b^k: every even size of the gap.
-/
import OEUpper
import DigitAdditiveDefect

open E34OE
open E34DigitAdditiveDefect

namespace E34VarLane

/-! ## 1. The design -/

/-- `offs size v = size 0 + … + size (v − 1)`. -/
def offs (size : Nat → Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => offs size v + size v

/-- The block at position `u` of the design of size `n`. -/
def blockL (n : Nat) (size V W : Nat → Nat) (u : Nat) : List Nat :=
  ((List.range (size (V u) - 1)).flatMap
      (fun i => [offs size (V u) + 1 + i, n - offs size (V u) - 1 - i])) ++
    [offs size (V u) + size (V u), n - offs size (W u)]

/-- The lane design with blocks of unequal length, as a list of length `2 * offs size B`. -/
def varLaneList (B : Nat) (size V W : Nat → Nat) : List Nat :=
  (List.range B).flatMap (blockL (2 * offs size B) size V W)

/-- The same as a sequence, index `0 .. 2 * offs size B - 1`. -/
def varLaneSeq (B : Nat) (size V W : Nat → Nat) (idx : Nat) : Nat :=
  (varLaneList B size V W).getD idx 0

/-! ## 2. List lemmas -/

theorem flatMap_pair_perm {α β : Type} (l : List α) (f g : α → β) :
    (l.flatMap fun i => [f i, g i]).Perm (l.map f ++ l.map g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons (f a) ?_
    exact (List.Perm.cons (g a) ih).trans List.perm_middle.symm

theorem flatMap_append_perm {α β : Type} (l : List α) (A C : α → List β) :
    (l.flatMap fun u => A u ++ C u).Perm (l.flatMap A ++ l.flatMap C) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (A a) ?_
    exact (List.Perm.append_left (C a) ih).trans (List.perm_append_comm_assoc _ _ _)

theorem flatMap_congr_perm {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a, a ∈ l → (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem flatMap_congr_eq {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a, a ∈ l → f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- A bijection of `[0, B)` permutes `range B`. -/
theorem map_perm_range (B : Nat) (V : Nat → Nat) (hlt : ∀ u, u < B → V u < B)
    (hinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v) :
    ((List.range B).map V).Perm (List.range B) := by
  have hnd : ((List.range B).map V).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
      (fun ha hb hab heq => hab (hinj _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) heq))
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro a
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hlt u hu
  · intro ha
    obtain ⟨u, hu, hv⟩ := hsurj a ha
    exact ⟨u, hu, hv⟩

/-- The blocks of value indices tile `c + 1 .. c + offs size B` in order. -/
theorem flatMap_offs (size : Nat → Nat) (c : Nat) (B : Nat) :
    (List.range B).flatMap (fun v => List.range' (c + offs size v) (size v)) =
      List.range' c (offs size B) := by
  induction B with
  | zero => simp [offs]
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, offs]
    have h := @List.range'_append c (offs size B) (size B) 1
    simp only [Nat.one_mul] at h
    exact h

theorem low_part (o t : Nat) :
    (List.range t).map (fun i => o + 1 + i) ++ [o + (t + 1)] = List.range' (o + 1) (t + 1) := by
  rw [List.range'_1_concat, List.range'_eq_map_range]
  have : o + 1 + t = o + (t + 1) := by omega
  rw [this]

theorem up_part (n o t : Nat) :
    ((List.range t).map (fun i => n - o - 1 - i) ++ [n - o]).Perm
      ((List.range' o (t + 1)).map (fun x => n - x)) := by
  rw [List.range'_succ]
  simp only [List.map_cons]
  refine List.perm_append_comm.trans ?_
  simp only [List.singleton_append]
  refine List.Perm.cons _ (List.Perm.of_eq ?_)
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  omega

/-- `n − x` over `0 .. N − 1`, `n = 2N`, is `N + 1 .. 2N` in reverse. -/
theorem upper_range (N : Nat) :
    ((List.range' 0 N).map (fun x => 2 * N - x)).Perm (List.range' (N + 1) N) := by
  have h : (List.range' 0 N).map (fun x => 2 * N - x) = (List.range' (N + 1) N).reverse := by
    rw [List.reverse_range', ← List.range_eq_range']
    apply List.map_congr_left
    intro x _
    omega
  rw [h]
  exact List.reverse_perm _

/-! ## 3. The design is a permutation -/

theorem block_perm (n : Nat) (size V W : Nat → Nat) (u : Nat) (h1 : 1 ≤ size (V u)) :
    (blockL n size V W u).Perm
      (List.range' (offs size (V u) + 1) (size (V u)) ++
        ((List.range (size (V u) - 1)).map (fun i => n - offs size (V u) - 1 - i) ++
          [n - offs size (W u)])) := by
  obtain ⟨t, ht⟩ : ∃ t, size (V u) = t + 1 := ⟨size (V u) - 1, by omega⟩
  unfold blockL
  rw [ht, show t + 1 - 1 = t from by omega]
  refine (List.Perm.append_right _ (flatMap_pair_perm _ _ _)).trans ?_
  rw [← low_part (offs size (V u)) t]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  -- G ++ (x :: [y]) ~ x :: (G ++ [y])
  simp only [List.cons_append, List.nil_append]
  exact List.perm_middle

theorem varLane_perm (B : Nat) (size V W : Nat → Nat)
    (hsize : ∀ v, v < B → 1 ≤ size v)
    (hV : ∀ u, u < B → V u < B) (hVinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hVsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v)
    (hW : ∀ u, u < B → W u < B) (hWinj : ∀ u1 u2, u1 < B → u2 < B → W u1 = W u2 → u1 = u2)
    (hWsurj : ∀ v, v < B → ∃ u, u < B ∧ W u = v) :
    (varLaneList B size V W).Perm (List.range' 1 (2 * offs size B)) := by
  unfold varLaneList
  generalize hn : 2 * offs size B = n
  have hN : n = offs size B + offs size B := by omega
  let lowF : Nat → List Nat := fun v => List.range' (offs size v + 1) (size v)
  let upF : Nat → List Nat := fun v => (List.range (size v - 1)).map (fun i => n - offs size v - 1 - i)
  let topF : Nat → List Nat := fun w => [n - offs size w]
  -- Step A: each block splits into its lower values, its interior upper values and its boundary upper value.
  have hA : ((List.range B).flatMap (blockL n size V W)).Perm
      ((List.range B).flatMap (fun u => lowF (V u) ++ (upF (V u) ++ topF (W u)))) :=
    flatMap_congr_perm _ _ _ (fun u hu => block_perm n size V W u (hsize _ (hV u (List.mem_range.mp hu))))
  -- Step B: split the three kinds.
  have hB : ((List.range B).flatMap (fun u => lowF (V u) ++ (upF (V u) ++ topF (W u)))).Perm
      ((List.range B).flatMap (fun u => lowF (V u)) ++
        ((List.range B).flatMap (fun u => upF (V u)) ++ (List.range B).flatMap (fun u => topF (W u)))) :=
    (flatMap_append_perm _ _ _).trans (List.Perm.append_left _ (flatMap_append_perm _ _ _))
  -- Step C: V and W only reorder the blocks.
  have hVp := map_perm_range B V hV hVinj hVsurj
  have hWp := map_perm_range B W hW hWinj hWsurj
  have hC1 : ((List.range B).flatMap (fun u => lowF (V u))).Perm ((List.range B).flatMap lowF) := by
    rw [← List.flatMap_map V lowF (List.range B)]
    exact List.Perm.flatMap_right _ hVp
  have hC2 : ((List.range B).flatMap (fun u => upF (V u))).Perm ((List.range B).flatMap upF) := by
    rw [← List.flatMap_map V upF (List.range B)]
    exact List.Perm.flatMap_right _ hVp
  have hC3 : ((List.range B).flatMap (fun u => topF (W u))).Perm ((List.range B).flatMap topF) := by
    rw [← List.flatMap_map W topF (List.range B)]
    exact List.Perm.flatMap_right _ hWp
  -- Step D: the lower values are 1 .. N.
  have hD : (List.range B).flatMap lowF = List.range' 1 (offs size B) := by
    have := flatMap_offs size 1 B
    rw [← this]
    apply flatMap_congr_eq
    intro v _
    simp only [lowF, Nat.add_comm (offs size v) 1]
  -- Step E: the upper values are N + 1 .. 2N.
  have hE : ((List.range B).flatMap upF ++ (List.range B).flatMap topF).Perm
      (List.range' (offs size B + 1) (offs size B)) := by
    refine (flatMap_append_perm _ upF topF).symm.trans ?_
    refine (flatMap_congr_perm _ _ (fun v => (List.range' (0 + offs size v) (size v)).map (fun x => n - x))
      (fun v hv => ?_)).trans ?_
    · obtain ⟨t, ht⟩ : ∃ t, size v = t + 1 := ⟨size v - 1, by have := hsize v (List.mem_range.mp hv); omega⟩
      simp only [upF, topF, Nat.zero_add]
      rw [ht, show t + 1 - 1 = t from by omega]
      exact up_part n (offs size v) t
    · rw [← List.map_flatMap, flatMap_offs size 0 B, hN, ← Nat.two_mul]
      exact upper_range (offs size B)
  -- Step F: put them together.
  refine hA.trans (hB.trans ?_)
  refine (List.Perm.append hC1 (List.Perm.append hC2 hC3)).trans ?_
  rw [hD]
  refine (List.Perm.append_left _ hE).trans (List.Perm.of_eq ?_)
  have h := @List.range'_append 1 (offs size B) (offs size B) 1
  simp only [Nat.one_mul] at h
  rw [Nat.add_comm (offs size B) 1, h, hN]

/-- A list that is a permutation of `1 .. n` gives an `IsPerm n` sequence (the same argument as
    `isPerm_of_perm_range'` of `DiscreteMetaBarrier.lean`, restated here with core lemmas only). -/
theorem isPerm_of_perm (n : Nat) (L : List Nat) (h : L.Perm (List.range' 1 n)) :
    IsPerm n (fun i => L.getD i 0) := by
  have hlen : L.length = n := by simpa using h.length_eq
  have hnd : L.Nodup := (List.Perm.nodup_iff h).mpr List.nodup_range'
  have hget : ∀ i (hi : i < L.length), L.getD i 0 = L[i] := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    have hiL : i < L.length := hlen.symm ▸ hi
    rw [hget i hiL]
    have hm := List.mem_range'_1.mp (h.subset (List.getElem_mem hiL))
    exact ⟨hm.1, by omega⟩
  · intro i j hi hj heq
    dsimp only at heq
    have hiL : i < L.length := hlen.symm ▸ hi
    have hjL : j < L.length := hlen.symm ▸ hj
    rw [hget i hiL, hget j hjL] at heq
    exact (hnd.getElem_inj (hi := hiL) (hj := hjL)).mp heq
  · intro y hy1 hyn
    have hyL : y ∈ L := h.symm.subset (List.mem_range'_1.mpr ⟨hy1, by omega⟩)
    obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hyL
    exact ⟨i, hlen ▸ hi, by dsimp only; rw [hget i hi, hgi]⟩

theorem varLane_isPerm (B : Nat) (size V W : Nat → Nat)
    (hsize : ∀ v, v < B → 1 ≤ size v)
    (hV : ∀ u, u < B → V u < B) (hVinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hVsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v)
    (hW : ∀ u, u < B → W u < B) (hWinj : ∀ u1 u2, u1 < B → u2 < B → W u1 = W u2 → u1 = u2)
    (hWsurj : ∀ v, v < B → ∃ u, u < B ∧ W u = v) :
    IsPerm (2 * offs size B) (varLaneSeq B size V W) :=
  isPerm_of_perm _ _ (varLane_perm B size V W hsize hV hVinj hVsurj hW hWinj hWsurj)

/-- Odd sizes: one more value at the end. -/
theorem varLane_append_perm (B : Nat) (size V W : Nat → Nat)
    (hsize : ∀ v, v < B → 1 ≤ size v)
    (hV : ∀ u, u < B → V u < B) (hVinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hVsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v)
    (hW : ∀ u, u < B → W u < B) (hWinj : ∀ u1 u2, u1 < B → u2 < B → W u1 = W u2 → u1 = u2)
    (hWsurj : ∀ v, v < B → ∃ u, u < B ∧ W u = v) :
    (varLaneList B size V W ++ [2 * offs size B + 1]).Perm (List.range' 1 (2 * offs size B + 1)) := by
  rw [List.range'_1_concat, Nat.add_comm 1 (2 * offs size B)]
  exact List.Perm.append_right _ (varLane_perm B size V W hsize hV hVinj hVsurj hW hWinj hWsurj)

theorem varLane_append_isPerm (B : Nat) (size V W : Nat → Nat)
    (hsize : ∀ v, v < B → 1 ≤ size v)
    (hV : ∀ u, u < B → V u < B) (hVinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hVsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v)
    (hW : ∀ u, u < B → W u < B) (hWinj : ∀ u1 u2, u1 < B → u2 < B → W u1 = W u2 → u1 = u2)
    (hWsurj : ∀ v, v < B → ∃ u, u < B ∧ W u = v) :
    IsPerm (2 * offs size B + 1) (fun i => (varLaneList B size V W ++ [2 * offs size B + 1]).getD i 0) :=
  isPerm_of_perm _ _ (varLane_append_perm B size V W hsize hV hVinj hVsurj hW hWinj hWsurj)

/-! ## 4. Sizes -/

theorem offs_const (M v : Nat) : offs (fun _ => M) v = M * v := by
  induction v with
  | zero => rfl
  | succ v ih => simp only [offs, ih, Nat.mul_succ]

/-- Sizes `M + [v extended]`: the total is `B·M` plus the number of extended `v < B`. -/
theorem offs_extended (M B : Nat) (ext : Nat → Bool) :
    offs (fun v => M + (if ext v then 1 else 0)) B = M * B + ((List.range B).filter ext).length := by
  induction B with
  | zero => simp [offs]
  | succ B ih =>
    simp only [offs, ih, List.range_succ, List.filter_append, List.length_append, Nat.mul_succ]
    cases h : ext B <;> simp [h] <;> omega

/-- Sizes periodic with period `P`: every `P` consecutive blocks have the same total. -/
theorem offs_add_periodic (size : Nat → Nat) (P : Nat) (hP : ∀ v, size (v + P) = size v) (x : Nat) :
    offs size (x + P) = offs size x + offs size P := by
  induction x with
  | zero => simp [offs]
  | succ x ih =>
    have e : x + 1 + P = (x + P) + 1 := by omega
    rw [e]
    simp only [offs, ih, hP x]
    omega

/-! ## 5. With equal sizes the design is `digitLaneSeq` -/

theorem range_blocks (B L : Nat) :
    List.range (L * B) = (List.range B).flatMap (fun u => List.range' (L * u) L) := by
  have h := flatMap_offs (fun _ => L) 0 B
  simp only [offs_const, Nat.zero_add] at h
  rw [h, List.range_eq_range']

theorem varLane_const_list (B M : Nat) (hM : 1 ≤ M) (V Y : Nat → Nat)
    (hY : ∀ u, u < B → Y u ≤ 2 * B) :
    varLaneList B (fun _ => M) V (fun u => 2 * B - Y u) =
      (List.range (2 * B * M)).map (digitLaneSeq B M V Y) := by
  have h2 : 2 * B * M = (2 * M) * B := by
    rw [Nat.mul_comm 2 B, Nat.mul_assoc, Nat.mul_comm B (2 * M), Nat.mul_comm 2 M]
  rw [h2, range_blocks B (2 * M), List.map_flatMap]
  unfold varLaneList
  apply flatMap_congr_eq
  intro u hu
  have hub : u < B := List.mem_range.mp hu
  have hMpos : 0 < M := by omega
  -- the block of 2M entries starting at 2Mu, as M pairs
  have hpairs : List.range' (2 * M * u) (2 * M) =
      (List.range M).flatMap (fun i => [2 * M * u + 2 * i, 2 * M * u + 2 * i + 1]) := by
    have h := flatMap_offs (fun _ => 2) (2 * M * u) M
    simp only [offs_const] at h
    rw [Nat.mul_comm 2 M] at h ⊢
    rw [← h]
    apply flatMap_congr_eq
    intro i _
    simp [List.range'_succ]
  rw [hpairs, List.map_flatMap]
  obtain ⟨t, rfl⟩ : ∃ t, M = t + 1 := ⟨M - 1, by omega⟩
  unfold blockL
  simp only [offs_const]
  rw [List.range_succ, List.flatMap_append, show t + 1 - 1 = t from by omega]
  congr 1
  · -- the interior pairs, i < t
    apply flatMap_congr_eq
    intro i hi
    have hit : i < t := List.mem_range.mp hi
    simp only [List.map_cons, List.map_nil]
    have hP : 2 * (t + 1) * u = 2 * ((t + 1) * u) := Nat.mul_assoc 2 (t + 1) u
    rw [hP]
    have hdiv0 : (2 * ((t + 1) * u) + 2 * i) / 2 = (t + 1) * u + i := by omega
    have hdiv1 : (2 * ((t + 1) * u) + 2 * i + 1) / 2 = (t + 1) * u + i := by omega
    have hq : ((t + 1) * u + i) / (t + 1) = u := by
      rw [Nat.mul_add_div (by omega : 0 < t + 1), Nat.div_eq_of_lt (by omega : i < t + 1), Nat.add_zero]
    have hr : ((t + 1) * u + i) % (t + 1) = i := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < t + 1)]
    unfold digitLaneSeq
    simp only [hdiv0, hdiv1, hq, hr]
    have e0 : (2 * ((t + 1) * u) + 2 * i) % 2 = 0 := by omega
    have e1 : (2 * ((t + 1) * u) + 2 * i + 1) % 2 = 1 := by omega
    have hlt : i < t + 1 - 1 := by omega
    simp only [e0, e1, hlt, ↓reduceIte, Nat.one_ne_zero]
    have hBM : 2 * ((t + 1) * B) = 2 * B * (t + 1) := by
      rw [Nat.mul_comm (t + 1) B, Nat.mul_assoc]
    rw [hBM]
    simp only [List.cons.injEq, and_true]
    constructor <;> omega
  · -- the boundary pair, i = t
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    have hP : 2 * (t + 1) * u = 2 * ((t + 1) * u) := Nat.mul_assoc 2 (t + 1) u
    rw [hP]
    have hdiv0 : (2 * ((t + 1) * u) + 2 * t) / 2 = (t + 1) * u + t := by omega
    have hdiv1 : (2 * ((t + 1) * u) + 2 * t + 1) / 2 = (t + 1) * u + t := by omega
    have hq : ((t + 1) * u + t) / (t + 1) = u := by
      rw [Nat.mul_add_div (by omega : 0 < t + 1), Nat.div_eq_of_lt (by omega : t < t + 1), Nat.add_zero]
    have hr : ((t + 1) * u + t) % (t + 1) = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t < t + 1)]
    unfold digitLaneSeq
    simp only [hdiv0, hdiv1, hq, hr]
    have e0 : (2 * ((t + 1) * u) + 2 * t) % 2 = 0 := by omega
    have e1 : (2 * ((t + 1) * u) + 2 * t + 1) % 2 = 1 := by omega
    have hnlt : ¬ (t < t + 1 - 1) := by omega
    simp only [e0, e1, hnlt, ↓reduceIte, Nat.one_ne_zero]
    have hYu := hY u hub
    have hm1 : (V u + 1) * (t + 1) = (t + 1) * V u + (t + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have hm2 : (t + 1) * (2 * B - Y u) = (t + 1) * (2 * B) - (t + 1) * Y u := Nat.mul_sub _ _ _
    have hm3 : (t + 1) * Y u ≤ (t + 1) * (2 * B) := Nat.mul_le_mul_left _ hYu
    have hm4 : 2 * ((t + 1) * B) = (t + 1) * (2 * B) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm B 2]
    have hm5 : Y u * (t + 1) = (t + 1) * Y u := Nat.mul_comm _ _
    rw [hm1, hm2, hm4, hm5]
    simp only [List.cons.injEq, and_true, true_and]
    first | omega | (constructor <;> omega)

/-- Entry by entry: with every size `M` and `W u = 2B − Y u` the design is `digitLaneSeq B M V Y`. -/
theorem varLane_const_eq (B M : Nat) (hM : 1 ≤ M) (V Y : Nat → Nat)
    (hY : ∀ u, u < B → Y u ≤ 2 * B) (idx : Nat) (hidx : idx < 2 * B * M) :
    varLaneSeq B (fun _ => M) V (fun u => 2 * B - Y u) idx = digitLaneSeq B M V Y idx := by
  unfold varLaneSeq
  rw [varLane_const_list B M hM V Y hY]
  simp [List.getD_eq_getElem?_getD, hidx]

/-! ## 6. The digit-reversed choice: exactly `s` extended blocks -/

/-- `x` with its `k` lowest base-`b` digits read backwards. -/
def digitRev (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % b) * b ^ k + digitRev b k (x / b)

theorem digitRev_lt (b : Nat) (hb : 1 ≤ b) : ∀ k x, digitRev b k x < b ^ k
  | 0, _ => by simp [digitRev]
  | k + 1, x => by
    have ih := digitRev_lt b hb k (x / b)
    have hm : x % b + 1 ≤ b := Nat.mod_lt _ (by omega)
    have h2 : (x % b + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ hm
    rw [Nat.add_mul, Nat.one_mul] at h2
    simp only [digitRev, Nat.pow_succ]
    rw [Nat.mul_comm (b ^ k) b]
    omega

/-- The top digit goes to the bottom: reversing `k + 1` digits is reversing the low `k` and putting the top one last. -/
theorem digitRev_top (b : Nat) (hb : 1 ≤ b) : ∀ k y, y < b ^ (k + 1) →
    digitRev b (k + 1) y = digitRev b k (y % b ^ k) * b + y / b ^ k
  | 0, y, hy => by
    have hyb : y < b := by simpa using hy
    simp only [digitRev, Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt hyb
  | k + 1, y, hy => by
    have hb0 : 0 < b := by omega
    have hyb : y / b < b ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      rw [Nat.pow_succ] at hy
      exact hy
    have ih := digitRev_top b hb k (y / b) hyb
    have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have m1 : y % b ^ (k + 1) % b = y % b := Nat.mod_mod_of_dvd y (by rw [hpow]; exact Nat.dvd_mul_right b _)
    have m2 : y % b ^ (k + 1) / b = y / b % b ^ k := by rw [hpow]; exact Nat.mod_mul_right_div_self y b _
    have m3 : y / b ^ (k + 1) = y / b / b ^ k := by rw [hpow, Nat.div_div_eq_div_mul]
    show (y % b) * b ^ (k + 1) + digitRev b (k + 1) (y / b) =
      ((y % b ^ (k + 1)) % b * b ^ k + digitRev b k (y % b ^ (k + 1) / b)) * b + y / b ^ (k + 1)
    rw [ih, m1, m2, m3, Nat.add_mul, Nat.pow_succ, Nat.mul_assoc]
    omega

theorem digitRev_invol (b : Nat) (hb : 1 ≤ b) : ∀ k x, x < b ^ k → digitRev b k (digitRev b k x) = x
  | 0, x, hx => by
    have : x = 0 := by simpa using hx
    simp [digitRev, this]
  | k + 1, x, hx => by
    have hb0 : 0 < b := by omega
    have hr : digitRev b k (x / b) < b ^ k := digitRev_lt b hb k (x / b)
    have hy : digitRev b (k + 1) x < b ^ (k + 1) := digitRev_lt b hb (k + 1) x
    rw [digitRev_top b hb k _ hy]
    have e1 : digitRev b (k + 1) x % b ^ k = digitRev b k (x / b) := by
      show ((x % b) * b ^ k + digitRev b k (x / b)) % b ^ k = _
      exact Nat.mul_add_mod_of_lt hr
    have e2 : digitRev b (k + 1) x / b ^ k = x % b := by
      show ((x % b) * b ^ k + digitRev b k (x / b)) / b ^ k = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hb0), Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [e1, e2]
    have hxb : x / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      rw [Nat.pow_succ] at hx
      exact hx
    rw [digitRev_invol b hb k (x / b) hxb]
    exact Nat.div_add_mod' x b

theorem filter_lt_range_length (B s : Nat) :
    ((List.range B).filter (fun v => decide (v < s))).length = min s B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : B < s <;> simp [h] <;> omega

/-- Exactly `s` of the value indices `v < b^k` have digit reversal below `s`. -/
theorem digitRev_count (b k s : Nat) (hb : 1 ≤ b) (hs : s ≤ b ^ k) :
    ((List.range (b ^ k)).filter (fun v => decide (digitRev b k v < s))).length = s := by
  have hperm : ((List.range (b ^ k)).map (digitRev b k)).Perm (List.range (b ^ k)) :=
    map_perm_range _ _ (fun u _ => digitRev_lt b hb k u)
      (fun u1 u2 h1 h2 heq => by rw [← digitRev_invol b hb k u1 h1, heq, digitRev_invol b hb k u2 h2])
      (fun v hv => ⟨digitRev b k v, digitRev_lt b hb k v, digitRev_invol b hb k v hv⟩)
  have h1 : ((List.range (b ^ k)).filter (fun v => decide (digitRev b k v < s))).length =
      (((List.range (b ^ k)).map (digitRev b k)).filter (fun w => decide (w < s))).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1, (hperm.filter _).length_eq, filter_lt_range_length]
  omega

/-- With the digit-reversed choice the design has exactly `2 (M b^k + s)` entries. -/
theorem digitRev_design_size (b k M s : Nat) (hb : 1 ≤ b) (hs : s ≤ b ^ k) :
    offs (fun v => M + (if decide (digitRev b k v < s) then 1 else 0)) (b ^ k) = M * b ^ k + s := by
  have h := offs_extended M (b ^ k) (fun v => decide (digitRev b k v < s))
  rw [digitRev_count b k s hb hs] at h
  exact h

/-- The digit-reversed design is a permutation of `1 .. 2 (M b^k + s)` for every `s ≤ b^k`, with any upper
    tables `V, Y` of `ValidUpperVY` (for a pattern they are `digitVal`, `yVal`: `validUpperVY_of_pattern` in
    `AllNMinBounds.lean`), and `W u = 2 b^k − Y u`. -/
theorem digitRev_design_isPerm (b k M s : Nat) (hb : 1 ≤ b) (hM : 1 ≤ M) (hs : s ≤ b ^ k)
    (V Y : Nat → Nat) (hVY : ValidUpperVY (b ^ k) V Y) :
    IsPerm (2 * (M * b ^ k + s))
      (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 1 else 0)) V
        (fun u => 2 * b ^ k - Y u)) := by
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have h := varLane_isPerm (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 1 else 0)) V
    (fun u => 2 * b ^ k - Y u)
    (fun _ _ => Nat.le_trans hM (Nat.le_add_right _ _)) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * b ^ k - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [digitRev_design_size b k M s hb hs] at h
  exact h

end E34VarLane

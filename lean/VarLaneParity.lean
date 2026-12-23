/-
  VarLaneParity.lean — the 5:3 colour, every size, and the extended count of the lane designs with unequal blocks
  (Erdős #34, minimum side, 2026-12-17)

  Scope (SCOPES.md §6, §6a): `MIN-5:3` for the parity results, `MIN-ALL` and `MIN-ODD-ALL` for the sizes; no count of
  distinct sums is proved here. Core Lean 4.37.0, Init only; imports `VarLaneDesign`, `FiveThreeTuples`, `DigitAutomatonBounds` (for the pattern of
  `digit_ov12`) and `AllNMinBounds` (for CNT-27's `mixedBasePaddedSeq`);
  no `sorry`, no `native_decide`.

  * `fiveThree_of_list`, `list_of_fiveThree`: `FixedParityZero` of a sequence read from a list is `IsFiveThreeAt 0`
    of the list.
  * `varLaneList_fiveThree`, `varLane_fixedParityZero`: a lane design with unequal blocks whose sizes are all even is
    5:3, whatever the tables.
  * `digitLane_fixedParityZero_of_even`: `digitLaneSeq B M V Y` is 5:3 for every even M ≥ 2 and every valid tables.
  * `offs_extended_step`, `digitRev2_design_size`, `digitRev2_design_isPerm`, `digitRev2_design_fixedParityZero`:
    extending the digit-reversed blocks by two pairs gives a permutation of 1 .. 2(M·b^k + 2s) that is 5:3 when M is
    even.
  * `digitLane_not_fixedParityZero_of_odd`, `pattern_odd_not_fixedParityZero`, `pattern_fiveThree_iff_even`: with M
    odd ≥ 3 the lane design is not 5:3 as soon as some block before the last has V + Y even, which a pattern with
    π(d) + e(d) + b even for one digit d < b − 1 gives at every level; for the patterns of bases 3, 8 and 14 the lane
    design is 5:3 exactly when M is even, at every level k ≥ 1; `ov12_fiveThree_iff_even` the same for
    `digit_ov12`'s pattern (base 12).
  * `size_decomp`, `every_even_size`, `every_odd_size`, `every_size_mod4_fiveThree`: every m ≥ 2 is M·b^k + s with
    2 ≤ M < 2b and s < b^k, so every n ≥ 4 has a digit-reversed design of size n (one value appended when n is odd),
    and every n ≡ 0 (mod 4), n ≥ 8, a two-pair one that is 5:3 (`fiveThree_append_odd`: also n ≡ 1 (mod 4)).
  * `extCount_bounds`: the number of extended blocks before any position x is `extMain` (the digits of s times
    ⌊x/b^j⌋) plus between 0 and k·b — the whole-pair coordinate of METH-114 (a).
  * `padded_not_fixedParityZero`: CNT-27's padded design is not 5:3 once its tail has two values and b^k·M is even.
  * `balance`, `balance_tight`: CNT-27's GF and FF/GG terms, n^(2 − (2 − θ)a) and n^(1 + a) with B = n^a, never both go
    below n^(1 + 1/(3 − θ)), and they meet there.
-/
import VarLaneDesign
import FiveThreeTuples
import DigitAutomatonBounds
import AllNMinBounds

open E34OE
open E34DigitAdditiveDefect
open E34FiveThreeTuples
open E34VarLane
open E34DigitAutomatonBounds

namespace E34VarLaneParity

/-! ## 1. `IsFiveThreeAt` on lists, and the bridge to `FixedParityZero` -/

theorem isFiveThreeAt_mod (p : Nat) (l : List Nat) : IsFiveThreeAt p l ↔ IsFiveThreeAt (p % 2) l := by
  cases l with
  | nil => simp [IsFiveThreeAt]
  | cons x xs =>
    simp only [IsFiveThreeAt, Nat.mod_mod]
    have : (p % 2 + x) % 2 = (p + x) % 2 := by omega
    rw [this]

theorem isFiveThreeAt_append (p : Nat) (l₁ l₂ : List Nat) :
    IsFiveThreeAt p (l₁ ++ l₂) ↔ IsFiveThreeAt p l₁ ∧ IsFiveThreeAt ((p + l₁.sum) % 2) l₂ := by
  induction l₁ generalizing p with
  | nil =>
    simp only [List.nil_append, List.sum_nil, Nat.add_zero, IsFiveThreeAt, true_and]
    exact isFiveThreeAt_mod p l₂
  | cons x xs ih =>
    simp only [List.cons_append, IsFiveThreeAt, List.sum_cons]
    rw [ih]
    have : ((p + x) % 2 + xs.sum) % 2 = (p + (x + xs.sum)) % 2 := by omega
    rw [this]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩

theorem isFiveThreeAt_pair (a c : Nat) (h : a % 2 = c % 2) : IsFiveThreeAt 0 [a, c] := by
  refine ⟨fun _ => rfl, fun hc => ?_, trivial⟩
  omega

theorem isFiveThreeAt_flatMap {α : Type} (l : List α) (f : α → List Nat)
    (h : ∀ a, a ∈ l → IsFiveThreeAt 0 (f a) ∧ (f a).sum % 2 = 0) :
    IsFiveThreeAt 0 (l.flatMap f) ∧ (l.flatMap f).sum % 2 = 0 := by
  induction l with
  | nil => simp [IsFiveThreeAt]
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := h a (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.flatMap_cons, isFiveThreeAt_append, List.sum_append]
    refine ⟨⟨h1, ?_⟩, by omega⟩
    rw [Nat.zero_add, h2]
    exact ih1

theorem rangeSum_cons (x : Nat) (xs : List Nat) (j : Nat) :
    rangeSum (fun t => (x :: xs).getD t 0) 0 (j + 1) = x + rangeSum (fun t => xs.getD t 0) 0 j := by
  induction j with
  | zero => simp [rangeSum]
  | succ j ih =>
    simp only [rangeSum] at ih ⊢
    rw [ih]
    simp only [Nat.zero_add, List.getD_cons_succ]
    omega

theorem fiveThree_getD : ∀ (L : List Nat) (p : Nat), IsFiveThreeAt p L →
    ∀ i, i < L.length → L.getD i 0 % 2 = 0 → (p + rangeSum (fun j => L.getD j 0) 0 i) % 2 = 0
  | [], _, _, i, hi, _ => by simp at hi
  | x :: xs, p, h, i, hi, he => by
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at he
      simp only [rangeSum, Nat.add_zero]
      exact h1 he
    | succ j =>
      simp only [List.getD_cons_succ] at he
      rw [rangeSum_cons]
      have := fiveThree_getD xs ((p + x) % 2) h2 j (by simp at hi; omega) he
      omega

/-- A list with `IsFiveThreeAt 0` read as a sequence is 5:3. -/
theorem fiveThree_of_list (L : List Nat) (h : IsFiveThreeAt 0 L) :
    FixedParityZero L.length (fun i => L.getD i 0) := by
  intro i hi he
  have := fiveThree_getD L 0 h i hi he
  simpa using this

theorem sliceList_getD (L : List Nat) : sliceList (fun i => L.getD i 0) 0 L.length = L := by
  unfold sliceList
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- And conversely: a 5:3 sequence read from a list has `IsFiveThreeAt 0`. -/
theorem list_of_fiveThree (L : List Nat) (h : FixedParityZero L.length (fun i => L.getD i 0)) :
    IsFiveThreeAt 0 L := by
  have := isFiveThreeAt_of_fixedParityZero L.length _ h
  rwa [sliceList_getD] at this

theorem rangeSum_congr (π π' : Nat → Nat) (n : Nat) (h : ∀ i, i < n → π i = π' i) :
    ∀ i, i ≤ n → rangeSum π 0 i = rangeSum π' 0 i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [rangeSum, Nat.zero_add]
    rw [rangeSum_congr π π' n h i (by omega), h i (by omega)]

theorem fixedParityZero_congr (π π' : Nat → Nat) (n : Nat) (h : ∀ i, i < n → π i = π' i)
    (hp : FixedParityZero n π) : FixedParityZero n π' := by
  intro i hi he
  rw [← rangeSum_congr π π' n h i (by omega)]
  exact hp i hi (by rw [h i hi]; exact he)

/-! ## 2. Even sizes give 5:3 -/

theorem offs_mono (size : Nat → Nat) : ∀ a c, a ≤ c → offs size a ≤ offs size c
  | a, 0, h => by rw [show a = 0 by omega]; exact Nat.le_refl _
  | a, c + 1, h => by
    by_cases hac : a = c + 1
    · rw [hac]; exact Nat.le_refl _
    · have := offs_mono size a c (by omega)
      simp only [offs]
      omega

theorem offs_even (size : Nat → Nat) (B : Nat) (h : ∀ v, v < B → size v % 2 = 0) :
    ∀ a, a ≤ B → offs size a % 2 = 0
  | 0, _ => rfl
  | a + 1, ha => by
    have := offs_even size B h a (by omega)
    have := h a (by omega)
    simp only [offs]
    omega

theorem block_fiveThree (n : Nat) (size V W : Nat → Nat) (u : Nat) (hn : n % 2 = 0)
    (hlo : offs size (V u) + size (V u) ≤ n) (hW : offs size (W u) ≤ n)
    (hpar : (offs size (V u) + size (V u)) % 2 = offs size (W u) % 2) :
    IsFiveThreeAt 0 (blockL n size V W u) ∧ (blockL n size V W u).sum % 2 = 0 := by
  unfold blockL
  have hint := isFiveThreeAt_flatMap (List.range (size (V u) - 1))
    (fun i => [offs size (V u) + 1 + i, n - offs size (V u) - 1 - i]) (fun i hi => by
      have hi' := List.mem_range.mp hi
      refine ⟨isFiveThreeAt_pair _ _ (by omega), ?_⟩
      simp only [List.sum_cons, List.sum_nil]
      omega)
  rw [isFiveThreeAt_append, List.sum_append]
  have hb := isFiveThreeAt_pair (offs size (V u) + size (V u)) (n - offs size (W u)) (by omega)
  refine ⟨⟨hint.1, ?_⟩, ?_⟩
  · rw [Nat.zero_add, hint.2]
    exact hb
  · simp only [List.sum_cons, List.sum_nil]
    have := hint.2
    omega

theorem varLaneList_fiveThree (B : Nat) (size V W : Nat → Nat)
    (heven : ∀ v, v < B → size v % 2 = 0)
    (hV : ∀ u, u < B → V u < B) (hW : ∀ u, u < B → W u ≤ B) :
    IsFiveThreeAt 0 (varLaneList B size V W) := by
  unfold varLaneList
  refine (isFiveThreeAt_flatMap _ _ (fun u hu => ?_)).1
  have hub := List.mem_range.mp hu
  have hVu := hV u hub
  have hWu := hW u hub
  have h1 : offs size (V u) + size (V u) ≤ offs size B := by
    have := offs_mono size (V u + 1) B (by omega)
    simp only [offs] at this
    exact this
  have h2 : offs size (W u) ≤ offs size B := offs_mono size (W u) B hWu
  have e1 := offs_even size B heven (V u + 1) (by omega)
  have e2 := offs_even size B heven (W u) hWu
  simp only [offs] at e1
  exact block_fiveThree (2 * offs size B) size V W u (by omega) (by omega) (by omega) (by omega)

/-- A lane design with unequal blocks whose sizes are all even is 5:3, for every tables V, W. -/
theorem varLane_fixedParityZero (B : Nat) (size V W : Nat → Nat)
    (hsize : ∀ v, v < B → 1 ≤ size v) (heven : ∀ v, v < B → size v % 2 = 0)
    (hV : ∀ u, u < B → V u < B) (hVinj : ∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2)
    (hVsurj : ∀ v, v < B → ∃ u, u < B ∧ V u = v)
    (hW : ∀ u, u < B → W u < B) (hWinj : ∀ u1 u2, u1 < B → u2 < B → W u1 = W u2 → u1 = u2)
    (hWsurj : ∀ v, v < B → ∃ u, u < B ∧ W u = v) :
    FixedParityZero (2 * offs size B) (varLaneSeq B size V W) := by
  have hlen : (varLaneList B size V W).length = 2 * offs size B := by
    simpa using (varLane_perm B size V W hsize hV hVinj hVsurj hW hWinj hWsurj).length_eq
  have h := fiveThree_of_list _ (varLaneList_fiveThree B size V W heven hV (fun u hu => Nat.le_of_lt (hW u hu)))
  rw [hlen] at h
  exact h

/-- `digitLaneSeq B M V Y` is 5:3 for every even M ≥ 2 and every valid tables. -/
theorem digitLane_fixedParityZero_of_even (B M : Nat) (hM : 2 ≤ M) (hMe : M % 2 = 0) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) :
    FixedParityZero (2 * B * M) (digitLaneSeq B M V Y) := by
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have h := varLane_fixedParityZero B (fun _ => M) V (fun u => 2 * B - Y u) (fun _ _ => by omega)
    (fun _ _ => hMe) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * B - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [offs_const] at h
  have hn : 2 * (M * B) = 2 * B * M := by rw [Nat.mul_comm M B, Nat.mul_assoc]
  rw [hn] at h
  exact fixedParityZero_congr _ _ _
    (fun i hi => varLane_const_eq B M (by omega) V Y (fun u hu => (hY u hu).2) i hi) h

/-! ## 3. Extending by two pairs keeps 5:3 -/

/-- Sizes `M + [v extended]·c`: the total is `B·M + c·(number of extended v < B)`. -/
theorem offs_extended_step (M c B : Nat) (ext : Nat → Bool) :
    offs (fun v => M + (if ext v then c else 0)) B = M * B + c * ((List.range B).filter ext).length := by
  induction B with
  | zero => simp [offs]
  | succ B ih =>
    simp only [offs, ih, List.range_succ, List.filter_append, List.length_append, Nat.mul_succ, Nat.mul_add]
    cases h : ext B <;> simp [h] <;> omega

theorem digitRev2_design_size (b k M s : Nat) (hb : 1 ≤ b) (hs : s ≤ b ^ k) :
    offs (fun v => M + (if decide (digitRev b k v < s) then 2 else 0)) (b ^ k) = M * b ^ k + 2 * s := by
  have h := offs_extended_step M 2 (b ^ k) (fun v => decide (digitRev b k v < s))
  rw [digitRev_count b k s hb hs] at h
  exact h

/-- The digit-reversed blocks extended by two pairs: a permutation of `1 .. 2 (M b^k + 2s)`. -/
theorem digitRev2_design_isPerm (b k M s : Nat) (hb : 1 ≤ b) (hM : 1 ≤ M) (hs : s ≤ b ^ k)
    (V Y : Nat → Nat) (hVY : ValidUpperVY (b ^ k) V Y) :
    IsPerm (2 * (M * b ^ k + 2 * s))
      (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0)) V
        (fun u => 2 * b ^ k - Y u)) := by
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have h := varLane_isPerm (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0)) V
    (fun u => 2 * b ^ k - Y u)
    (fun _ _ => Nat.le_trans hM (Nat.le_add_right _ _)) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * b ^ k - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [digitRev2_design_size b k M s hb hs] at h
  exact h

/-- And it is 5:3 when M is even. -/
theorem digitRev2_design_fixedParityZero (b k M s : Nat) (hb : 1 ≤ b) (hM : 2 ≤ M) (hMe : M % 2 = 0)
    (hs : s ≤ b ^ k) (V Y : Nat → Nat) (hVY : ValidUpperVY (b ^ k) V Y) :
    FixedParityZero (2 * (M * b ^ k + 2 * s))
      (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0)) V
        (fun u => 2 * b ^ k - Y u)) := by
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have h := varLane_fixedParityZero (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0)) V
    (fun u => 2 * b ^ k - Y u)
    (fun _ _ => Nat.le_trans (by omega) (Nat.le_add_right _ _))
    (fun v _ => by split <;> omega) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * b ^ k - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [digitRev2_design_size b k M s hb hs] at h
  exact h

/-! ## 4. Odd M is not 5:3 -/

/-- The valid tables of a pattern (as `validUpperVY_of_pattern` in `AllNMinBounds.lean`, which is not imported). -/
theorem upperVY_of_pattern (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ValidUpperVY (b ^ k) (digitVal b k pi) (yVal b k pi e) :=
  ⟨fun u hu => digitVal_lt b pi e hpat k u hu,
   fun u1 u2 h1 h2 => digitVal_inj b pi e hpat k u1 u2 h1 h2,
   fun v hv => digitVal_surj b pi e hpat k v hv,
   fun u hu => yVal_bounds b pi e hpat k u hu,
   fun u1 u2 h1 h2 => yVal_inj b pi e hpat k u1 u2 h1 h2,
   fun y hlo hhi => yVal_surj b pi e hpat k y hlo hhi⟩

theorem exists_least (P : Nat → Prop) : ∀ n, P n → ∃ m, m ≤ n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, Nat.le_refl _, h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro h
    by_cases hex : ∃ j, j < n + 1 ∧ P j
    · obtain ⟨j, hj, hPj⟩ := hex
      have key : ∀ k, k ≤ n → P k → ∃ m, m ≤ k ∧ P m ∧ ∀ j, j < m → ¬ P j := by
        intro k hk hPk
        induction k using Nat.strongRecOn with
        | _ k ihk =>
          by_cases hex2 : ∃ j, j < k ∧ P j
          · obtain ⟨j2, hj2, hP2⟩ := hex2
            obtain ⟨m, hm, hPm, hmin⟩ := ihk j2 hj2 (by omega) hP2
            exact ⟨m, by omega, hPm, hmin⟩
          · exact ⟨k, Nat.le_refl _, hPk, fun j hj hPj => hex2 ⟨j, hj, hPj⟩⟩
      obtain ⟨m, hm, hPm, hmin⟩ := key j (by omega) hPj
      exact ⟨m, by omega, hPm, hmin⟩
    · exact ⟨n + 1, Nat.le_refl _, h, fun j hj hPj => hex ⟨j, hj, hPj⟩⟩

theorem pairs_sum (t n : Nat) (f g : Nat → Nat) (h : ∀ i, i < t → f i + g i = n) :
    ((List.range t).flatMap (fun i => [f i, g i])).sum = t * n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_cons, List.sum_nil]
    have := h t (by omega)
    rw [Nat.succ_mul]
    omega

/-- With M odd, a block's sum has the parity of V u + 1 + Y u. -/
theorem block_sum_parity (B M : Nat) (hMo : M % 2 = 1) (V Y : Nat → Nat) (u : Nat)
    (hVu : V u < B) (hYu : B + 1 ≤ Y u ∧ Y u ≤ 2 * B) :
    (blockL (2 * offs (fun _ => M) B) (fun _ => M) V (fun u => 2 * B - Y u) u).sum % 2 =
      (V u + 1 + Y u) % 2 := by
  unfold blockL
  simp only [offs_const]
  have hM1 : 1 ≤ M := by omega
  have hVM : M * V u + M ≤ M * B := by
    have := Nat.mul_le_mul_left M (show V u + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  rw [List.sum_append, pairs_sum (M - 1) (2 * (M * B)) _ _ (fun i hi => by omega)]
  simp only [List.sum_cons, List.sum_nil]
  have hW : M * (2 * B - Y u) ≤ M * B := Nat.mul_le_mul_left M (by omega)
  -- parities: M * x ≡ x, and M * (2B − Y) ≡ Y
  have p1 : (M * V u) % 2 = V u % 2 := by
    rw [Nat.mul_mod, hMo, Nat.one_mul, Nat.mod_mod]
  have p2 : (M * (2 * B - Y u)) % 2 = Y u % 2 := by
    rw [Nat.mul_mod, hMo, Nat.one_mul, Nat.mod_mod]
    omega
  have p3 : ((M - 1) * (2 * (M * B))) % 2 = 0 := by
    rw [Nat.mul_mod, show 2 * (M * B) % 2 = 0 by omega, Nat.mul_zero, Nat.zero_mod]
  have p4 : M % 2 = 1 := hMo
  omega

theorem not_fiveThree_one_quad (a c d e : Nat) (rest : List Nat) (h1 : a % 2 = c % 2) (h2 : d % 2 ≠ a % 2) :
    ¬ IsFiveThreeAt 1 (a :: c :: d :: e :: rest) := by
  intro h
  obtain ⟨ha, hc, hd, _⟩ := h
  by_cases hae : a % 2 = 0
  · exact absurd (ha hae) (by decide)
  · have hd0 : d % 2 = 0 := by omega
    have := hd hd0
    omega

/-- With M ≥ 3, a block reached at an odd prefix sum is not 5:3: its first two lower values have both parities. -/
theorem block_not_fiveThree_one (B M : Nat) (hM : 3 ≤ M) (V W : Nat → Nat) (u : Nat) (hVu : V u < B) :
    ¬ IsFiveThreeAt 1 (blockL (2 * offs (fun _ => M) B) (fun _ => M) V W u) := by
  intro h
  unfold blockL at h
  simp only [offs_const] at h
  obtain ⟨t, rfl⟩ : ∃ t, M = t + 3 := ⟨M - 3, by omega⟩
  rw [show t + 3 - 1 = t + 2 from by omega, List.range_eq_range', List.range'_succ, List.range'_succ] at h
  simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
  have hVM : (t + 3) * V u + (t + 3) ≤ (t + 3) * B := by
    have := Nat.mul_le_mul_left (t + 3) (show V u + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  exact not_fiveThree_one_quad _ _ _ _ _ (by omega) (by omega) h

/-- The blocks of the lane design with every size M and W u = 2B − Y u. -/
def constBlk (B M : Nat) (V Y : Nat → Nat) (u : Nat) : List Nat :=
  blockL (2 * offs (fun _ => M) B) (fun _ => M) V (fun u => 2 * B - Y u) u

theorem constBlk_list (B M : Nat) (V Y : Nat → Nat) :
    varLaneList B (fun _ => M) V (fun u => 2 * B - Y u) = (List.range B).flatMap (constBlk B M V Y) := rfl

/-- If some block before the last has V u + Y u even, the lane design with odd M ≥ 3 is not 5:3. -/
theorem digitLane_not_fixedParityZero_of_odd (B M : Nat) (hM : 3 ≤ M) (hMo : M % 2 = 1) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) (u1 : Nat) (hu1 : u1 + 1 < B) (hpar : (V u1 + Y u1) % 2 = 0) :
    ¬ FixedParityZero (2 * B * M) (digitLaneSeq B M V Y) := by
  intro h53
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have hL : varLaneList B (fun _ => M) V (fun u => 2 * B - Y u) =
      (List.range (2 * B * M)).map (digitLaneSeq B M V Y) :=
    varLane_const_list B M (by omega) V Y (fun u hu => (hY u hu).2)
  have hlen : (varLaneList B (fun _ => M) V (fun u => 2 * B - Y u)).length = 2 * B * M := by rw [hL]; simp
  have hfp : FixedParityZero (varLaneList B (fun _ => M) V (fun u => 2 * B - Y u)).length
      (fun i => (varLaneList B (fun _ => M) V (fun u => 2 * B - Y u)).getD i 0) := by
    rw [hlen]
    refine fixedParityZero_congr _ _ _ (fun i hi => ?_) h53
    rw [hL]
    simp [List.getD_eq_getElem?_getD, hi]
  have h5 := list_of_fiveThree _ hfp
  rw [constBlk_list] at h5
  obtain ⟨u0, hu0, hP0, hmin⟩ := exists_least (fun u => (V u + Y u) % 2 = 0) u1 hpar
  have hsplit : List.range B =
      List.range (u0 + 1) ++ (u0 + 1) :: (List.range (B - (u0 + 2))).map (fun x => u0 + 2 + x) := by
    have e : B = (u0 + 1) + ((B - (u0 + 2)) + 1) := by omega
    conv => lhs; rw [e]
    rw [List.range_add, List.range_succ_eq_map (n := B - (u0 + 2)), List.map_cons, List.map_map]
    apply congrArg (List.range (u0 + 1) ++ ·)
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    omega
  rw [hsplit, List.flatMap_append, List.flatMap_cons, isFiveThreeAt_append, isFiveThreeAt_append] at h5
  have hblk := h5.2.1
  -- the blocks before u0 have even sums
  have hpre : ∀ m, m ≤ u0 → ((List.range m).flatMap (constBlk B M V Y)).sum % 2 = 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.sum_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hb := block_sum_parity B M hMo V Y m (hV m (by omega)) (hY m (by omega))
      have hm' := hmin m (by omega)
      have := ih (by omega)
      simp only [constBlk] at this ⊢
      omega
  have hodd : ((List.range (u0 + 1)).flatMap (constBlk B M V Y)).sum % 2 = 1 := by
    rw [List.range_succ, List.flatMap_append, List.sum_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hb := block_sum_parity B M hMo V Y u0 (hV u0 (by omega)) (hY u0 (by omega))
    have := hpre u0 (Nat.le_refl _)
    simp only [constBlk] at this ⊢
    omega
  rw [Nat.zero_add, hodd] at hblk
  exact block_not_fiveThree_one B M hM V (fun u => 2 * B - Y u) (u0 + 1) (hV (u0 + 1) (by omega)) hblk

/-- For a pattern, the block of a single low digit d < b − 1 has V + Y of the parity of π(d) + e(d) + b, at every
    level k ≥ 1. -/
theorem pattern_low_digit_parity (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (d : Nat)
    (hd : d + 1 < b) (k : Nat) :
    (digitVal b (k + 1) pi d + yVal b (k + 1) pi e d) % 2 = (pi d + e d + b) % 2 := by
  obtain ⟨hb2, hpi, _, _, he, _, _⟩ := hpat
  have hdb : d % b = d := Nat.mod_eq_of_lt (by omega)
  have hdq : d / b = 0 := Nat.div_eq_of_lt (by omega)
  have hne : ¬ (d = b - 1) := by omega
  have hz : digitVal b k pi 0 < b ^ k := digitVal_lt b pi e ⟨hb2, hpi, ‹_›, ‹_›, he, ‹_›, ‹_›⟩ k 0 (Nat.pow_pos (by omega))
  have hzb : b * digitVal b k pi 0 + b ≤ b ^ (k + 1) := by
    have := Nat.mul_le_mul_left b (show digitVal b k pi 0 + 1 ≤ b ^ k by omega)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_succ'] at this
    exact this
  have hed := he d (by omega)
  have hpid := hpi d (by omega)
  simp only [digitVal, yVal, hdb, hdq, hne, ↓reduceIte]
  omega

/-- So a pattern with π(d) + e(d) + b even for some d < b − 1 makes the lane design with odd M ≥ 3 not 5:3 at every
    level k ≥ 1. -/
theorem pattern_odd_not_fixedParityZero (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (d : Nat)
    (hd : d + 1 < b) (hpar : (pi d + e d + b) % 2 = 0) (k M : Nat) (hM : 3 ≤ M) (hMo : M % 2 = 1) :
    ¬ FixedParityZero (2 * b ^ (k + 1) * M)
      (digitLaneSeq (b ^ (k + 1)) M (digitVal b (k + 1) pi) (yVal b (k + 1) pi e)) := by
  have hbk : b ≤ b ^ (k + 1) := by
    have := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ k + 1 by omega)
    simpa using this
  exact digitLane_not_fixedParityZero_of_odd (b ^ (k + 1)) M hM hMo _ _ (upperVY_of_pattern b (k + 1) pi e hpat)
    d (by omega) (by rw [pattern_low_digit_parity b pi e hpat d hd k]; exact hpar)

theorem pat3_valid' : ValidPattern 3 pat3_pi pat3_e := validPattern_of_check 3 pat3_pi pat3_e (by decide)
theorem pat8_valid' : ValidPattern 8 pat8_pi pat8_e := validPattern_of_check 8 pat8_pi pat8_e (by decide)
theorem pat14_valid' : ValidPattern 14 pat14_pi pat14_e := validPattern_of_check 14 pat14_pi pat14_e (by decide)

/-- The patterns of bases 3, 8 and 14 (`PATTERNS[3]`, `PATTERNS[8]`, `PATTERNS[14]`): with every even M ≥ 2 the lane
    design is 5:3, with every odd M ≥ 3 it is not, at every level k ≥ 1. -/
theorem pattern_fiveThree_iff_even (b : Nat) (pi e : Nat → Nat)
    (hcase : (b = 3 ∧ pi = pat3_pi ∧ e = pat3_e) ∨ (b = 8 ∧ pi = pat8_pi ∧ e = pat8_e) ∨
      (b = 14 ∧ pi = pat14_pi ∧ e = pat14_e))
    (k M : Nat) (hM : 2 ≤ M) :
    FixedParityZero (2 * b ^ (k + 1) * M)
      (digitLaneSeq (b ^ (k + 1)) M (digitVal b (k + 1) pi) (yVal b (k + 1) pi e)) ↔ M % 2 = 0 := by
  have hpat : ValidPattern b pi e := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact pat3_valid'
    · exact pat8_valid'
    · exact pat14_valid'
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one M with h0 | hMo
    · exact h0
    exfalso
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact pattern_odd_not_fixedParityZero 3 pat3_pi pat3_e pat3_valid' 1 (by decide) (by decide) k M (by omega) hMo h
    · exact pattern_odd_not_fixedParityZero 8 pat8_pi pat8_e pat8_valid' 2 (by decide) (by decide) k M (by omega) hMo h
    · exact pattern_odd_not_fixedParityZero 14 pat14_pi pat14_e pat14_valid' 1 (by decide) (by decide) k M (by omega) hMo h
  · intro hMe
    exact digitLane_fixedParityZero_of_even (b ^ (k + 1)) M hM hMe _ _ (upperVY_of_pattern b (k + 1) pi e hpat)

/-- The pattern of `digit_ov12` (`base12_overlap_pi`, `base12_overlap_e`, BND-36): the same, with the digit d = 0. -/
theorem ov12_valid : ValidPattern 12 base12_overlap_pi base12_overlap_e :=
  validPattern_of_check 12 base12_overlap_pi base12_overlap_e (by decide)

theorem ov12_fiveThree_iff_even (k M : Nat) (hM : 2 ≤ M) :
    FixedParityZero (2 * 12 ^ (k + 1) * M)
      (digitLaneSeq (12 ^ (k + 1)) M (digitVal 12 (k + 1) base12_overlap_pi)
        (yVal 12 (k + 1) base12_overlap_pi base12_overlap_e)) ↔ M % 2 = 0 := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one M with h0 | hMo
    · exact h0
    exfalso
    exact pattern_odd_not_fixedParityZero 12 base12_overlap_pi base12_overlap_e ov12_valid 0 (by decide)
      (by decide) k M (by omega) hMo h
  · intro hMe
    exact digitLane_fixedParityZero_of_even (12 ^ (k + 1)) M hM hMe _ _
      (upperVY_of_pattern 12 (k + 1) base12_overlap_pi base12_overlap_e ov12_valid)

/-! ## 5. Every size -/

/-- Every m ≥ 2 is M·b^k + s with 2 ≤ M < 2b and s < b^k. -/
theorem size_decomp (b : Nat) (hb : 2 ≤ b) :
    ∀ m, 2 ≤ m → ∃ k M s, 2 ≤ M ∧ M < 2 * b ∧ s < b ^ k ∧ m = M * b ^ k + s := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hsmall : m < 2 * b
    · exact ⟨0, m, 0, hm, hsmall, by simp, by simp⟩
    · have hq : 2 ≤ m / b := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        omega
      have hlt : m / b < m := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨k, M, s', hM2, hMb, hs', heq⟩ := ih (m / b) hlt hq
      have hdm := Nat.div_add_mod m b
      have hr : m % b < b := Nat.mod_lt _ (by omega)
      refine ⟨k + 1, M, b * s' + m % b, hM2, hMb, ?_, ?_⟩
      · have : b * (s' + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hs'
        rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b]
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · rw [heq, Nat.mul_add] at hdm
        rw [Nat.pow_succ]
        have : b * (M * b ^ k) = M * (b ^ k * b) := by
          rw [Nat.mul_comm (b ^ k) b, ← Nat.mul_assoc, Nat.mul_comm b M, Nat.mul_assoc]
        omega

/-- Every even n ≥ 4 has a digit-reversed design of size n, for every pattern. -/
theorem every_even_size (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (n : Nat) (hn : 4 ≤ n)
    (hev : n % 2 = 0) :
    ∃ k M s, 2 ≤ M ∧ M < 2 * b ∧ s < b ^ k ∧ n = 2 * (M * b ^ k + s) ∧
      IsPerm n (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 1 else 0))
        (digitVal b k pi) (fun u => 2 * b ^ k - yVal b k pi e u)) := by
  have hb := hpat.1
  obtain ⟨k, M, s, hM2, hMb, hs, heq⟩ := size_decomp b hb (n / 2) (by omega)
  have hn2 : n = 2 * (M * b ^ k + s) := by omega
  refine ⟨k, M, s, hM2, hMb, hs, hn2, ?_⟩
  rw [hn2]
  exact digitRev_design_isPerm b k M s (by omega) (by omega) (by omega) _ _ (upperVY_of_pattern b k pi e hpat)

/-- And every odd n ≥ 5, with the value n appended. -/
theorem every_odd_size (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (n : Nat) (hn : 5 ≤ n)
    (hodd : n % 2 = 1) :
    ∃ k M s, 2 ≤ M ∧ M < 2 * b ∧ s < b ^ k ∧ n = 2 * (M * b ^ k + s) + 1 ∧
      IsPerm n (fun i => (varLaneList (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 1 else 0))
        (digitVal b k pi) (fun u => 2 * b ^ k - yVal b k pi e u) ++ [n]).getD i 0) := by
  have hb := hpat.1
  obtain ⟨k, M, s, hM2, hMb, hs, heq⟩ := size_decomp b hb (n / 2) (by omega)
  have hn2 : n = 2 * (M * b ^ k + s) + 1 := by omega
  refine ⟨k, M, s, hM2, hMb, hs, hn2, ?_⟩
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := upperVY_of_pattern b k pi e hpat
  have h := varLane_append_isPerm (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 1 else 0))
    (digitVal b k pi) (fun u => 2 * b ^ k - yVal b k pi e u)
    (fun _ _ => Nat.le_trans (by omega) (Nat.le_add_right _ _)) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * b ^ k - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [digitRev_design_size b k M s (by omega) (by omega)] at h
  rw [hn2]
  exact h

/-- Appending an odd value keeps 5:3 (the condition is only on even values). -/
theorem fiveThree_append_odd (L : List Nat) (x : Nat) (hx : x % 2 = 1) (h : IsFiveThreeAt 0 L) :
    IsFiveThreeAt 0 (L ++ [x]) := by
  rw [isFiveThreeAt_append]
  refine ⟨h, fun hx0 => absurd hx0 (by omega), trivial⟩

/-- Inside 5:3: every n ≡ 0 (mod 4), n ≥ 8, has a two-pair digit-reversed design of size n that is 5:3. -/
theorem every_size_mod4_fiveThree (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (n : Nat)
    (hn : 8 ≤ n) (h4 : n % 4 = 0) :
    ∃ k M s, M % 2 = 0 ∧ 2 ≤ M ∧ M < 2 * b ∧ s < b ^ k ∧ n = 2 * (M * b ^ k + 2 * s) ∧
      IsPerm n (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0))
        (digitVal b k pi) (fun u => 2 * b ^ k - yVal b k pi e u)) ∧
      FixedParityZero n (varLaneSeq (b ^ k) (fun v => M + (if decide (digitRev b k v < s) then 2 else 0))
        (digitVal b k pi) (fun u => 2 * b ^ k - yVal b k pi e u)) := by
  have hb := hpat.1
  obtain ⟨k, M', s', hM2, hMb, hs', heq⟩ := size_decomp b hb (n / 2) (by omega)
  have hbk : 1 ≤ b ^ k := Nat.pow_pos (by omega)
  rcases Nat.mod_two_eq_zero_or_one M' with hMe | hMo
  · -- M' even: s' is even
    have hMbk : (M' * b ^ k) % 2 = 0 := by rw [Nat.mul_mod, hMe, Nat.zero_mul, Nat.zero_mod]
    have hs'e : s' % 2 = 0 := by omega
    have hn2 : n = 2 * (M' * b ^ k + 2 * (s' / 2)) := by omega
    refine ⟨k, M', s' / 2, hMe, hM2, hMb, by omega, hn2, ?_, ?_⟩
    · rw [hn2]
      exact digitRev2_design_isPerm b k M' (s' / 2) (by omega) (by omega) (by omega) _ _
        (upperVY_of_pattern b k pi e hpat)
    · rw [hn2]
      exact digitRev2_design_fixedParityZero b k M' (s' / 2) (by omega) hM2 hMe (by omega) _ _
        (upperVY_of_pattern b k pi e hpat)
  · -- M' odd: take M = M' − 1 and 2s = b^k + s'
    have hM3 : 3 ≤ M' := by omega
    have hsplit : M' * b ^ k = (M' - 1) * b ^ k + b ^ k := by
      rw [← Nat.succ_mul, show (M' - 1).succ = M' from by omega]
    have hMbk : ((M' - 1) * b ^ k) % 2 = 0 := by
      rw [Nat.mul_mod, show (M' - 1) % 2 = 0 from by omega, Nat.zero_mul, Nat.zero_mod]
    have hpar : (b ^ k + s') % 2 = 0 := by omega
    have hn2 : n = 2 * ((M' - 1) * b ^ k + 2 * ((b ^ k + s') / 2)) := by omega
    refine ⟨k, M' - 1, (b ^ k + s') / 2, by omega, by omega, by omega, by omega, hn2, ?_, ?_⟩
    · rw [hn2]
      exact digitRev2_design_isPerm b k (M' - 1) ((b ^ k + s') / 2) (by omega) (by omega) (by omega) _ _
        (upperVY_of_pattern b k pi e hpat)
    · rw [hn2]
      exact digitRev2_design_fixedParityZero b k (M' - 1) ((b ^ k + s') / 2) (by omega) (by omega) (by omega)
        (by omega) _ _ (upperVY_of_pattern b k pi e hpat)

/-! ## 6. The extended count is digit-additive up to k·b (the whole-pair coordinate of METH-114 (a)) -/

/-- The number of positions u < x whose block (value index `digitVal b k pi u`) is extended in the digit-reversed
    choice with s extended blocks. -/
def extCount (b k : Nat) (pi : Nat → Nat) (s x : Nat) : Nat :=
  ((List.range x).filter (fun u => decide (digitRev b k (digitVal b k pi u) < s))).length

/-- The digit-additive main term: the top digit of s times ⌊x/b⌋, then the same one level down. -/
def extMain (b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, s, x => (s / b ^ k) * (x / b) + extMain b k (s % b ^ k) (x / b)

theorem digitRev_succ_mul_add (b k y c : Nat) (hc : c < b) :
    digitRev b (k + 1) (b * y + c) = c * b ^ k + digitRev b k y := by
  have hb : 0 < b := by omega
  show ((b * y + c) % b) * b ^ k + digitRev b k ((b * y + c) / b) = _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

theorem lt_split (c r s K : Nat) (hK : 0 < K) (hr : r < K) :
    c * K + r < s ↔ c < s / K ∨ (c = s / K ∧ r < s % K) := by
  have hs := Nat.div_add_mod s K
  rw [Nat.mul_comm] at hs
  constructor
  · intro h
    rcases Nat.lt_or_ge c (s / K) with h1 | h1
    · exact Or.inl h1
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · right; refine ⟨h2.symm, ?_⟩; rw [← h2] at h; omega
      · exfalso
        have : (s / K + 1) * K ≤ c * K := Nat.mul_le_mul_right K h2
        rw [Nat.add_mul, Nat.one_mul] at this
        have := Nat.mod_lt s hK
        omega
  · rintro (h | ⟨h1, h2⟩)
    · have : (c + 1) * K ≤ s / K * K := Nat.mul_le_mul_right K h
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rw [h1]; omega

/-- With π a bijection of [0, b): exactly s₁ + [C] digits d < b have π d < s₁, or π d = s₁ and C. -/
theorem count_digit (b : Nat) (pi : Nat → Nat) (hlt : ∀ d, d < b → pi d < b)
    (hinj : ∀ d1 d2, d1 < b → d2 < b → pi d1 = pi d2 → d1 = d2) (hsurj : ∀ v, v < b → ∃ d, d < b ∧ pi d = v)
    (s1 : Nat) (hs1 : s1 < b) (C : Bool) :
    ((List.range b).filter (fun d => decide (pi d < s1 ∨ (pi d = s1 ∧ C = true)))).length =
      s1 + (if C then 1 else 0) := by
  have hperm := map_perm_range b pi hlt hinj hsurj
  have h1 : ((List.range b).filter (fun d => decide (pi d < s1 ∨ (pi d = s1 ∧ C = true)))).length =
      (((List.range b).map pi).filter (fun w => decide (w < s1 ∨ (w = s1 ∧ C = true)))).length := by
    rw [List.filter_map, List.length_map]
    rfl
  have h3 : (((List.range b).map pi).filter (fun w => decide (w < s1 ∨ (w = s1 ∧ C = true)))).length =
      ((List.range b).filter (fun w => decide (w < s1 ∨ (w = s1 ∧ C = true)))).length :=
    (hperm.filter (fun w => decide (w < s1 ∨ (w = s1 ∧ C = true)))).length_eq
  have h2 : (List.range b).filter (fun w => decide (w < s1 ∨ (w = s1 ∧ C = true))) =
      (List.range b).filter (fun w => decide (w < s1 + (if C then 1 else 0))) := by
    apply List.filter_congr
    intro w _
    apply decide_eq_decide.mpr
    cases C
    · simp
    · simp only [and_true, ↓reduceIte]
      constructor
      · rintro (h | h) <;> omega
      · intro h
        omega
  rw [h1, h3, h2, filter_lt_range_length]
  cases C <;> simp <;> omega

theorem sum_count (Q s1 : Nat) (R : Nat → Nat) (s0 : Nat) :
    ((List.range Q).map (fun q => s1 + (if decide (R q < s0) then 1 else 0))).sum =
      Q * s1 + ((List.range Q).filter (fun q => decide (R q < s0))).length := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.filter_append, List.length_append]
    by_cases h : R Q < s0 <;> simp [h, Nat.succ_mul] <;> omega

/-- The count of extended blocks before position x is the digit-additive main term plus at most k·b. -/
theorem extCount_bounds (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k s x, s < b ^ k → x ≤ b ^ k →
      extMain b k s x ≤ extCount b k pi s x ∧ extCount b k pi s x ≤ extMain b k s x + k * b := by
  obtain ⟨hb2, hpi, hpinj, hpsurj, _, _, _⟩ := hpat
  have hb : 0 < b := by omega
  intro k
  induction k with
  | zero =>
    intro s x hs hx
    have : s = 0 := by simpa using hs
    subst this
    simp [extMain, extCount, digitRev]
  | succ k ih =>
    intro s x hs hx
    have hK : 0 < b ^ k := Nat.pow_pos hb
    have hs1 : s / b ^ k < b := by
      rw [Nat.div_lt_iff_lt_mul hK, Nat.mul_comm, ← Nat.pow_succ]
      exact hs
    have hs0 : s % b ^ k < b ^ k := Nat.mod_lt _ hK
    have hQ : x / b ≤ b ^ k := by
      rw [Nat.div_le_iff_le_mul_add_pred hb]
      rw [Nat.pow_succ] at hx
      have : b ^ k * b ≤ b ^ k * b + (b - 1) := Nat.le_add_right _ _
      rw [Nat.mul_comm b (b ^ k)]
      omega
    obtain ⟨ih1, ih2⟩ := ih (s % b ^ k) (x / b) hs0 hQ
    -- split the positions u < x into b·Q full digit blocks and D more
    have hx' : x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
    have hD : x % b < b := Nat.mod_lt _ hb
    have hcond : ∀ q d, d < b → (decide (digitRev b (k + 1) (digitVal b (k + 1) pi (b * q + d)) < s)) =
        decide (pi d < s / b ^ k ∨ (pi d = s / b ^ k ∧ decide (digitRev b k (digitVal b k pi q) < s % b ^ k) = true)) := by
      intro q d hd
      have hq : (b * q + d) / b = q := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hd, Nat.add_zero]
      have hdd : (b * q + d) % b = d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      show decide (digitRev b (k + 1) (b * digitVal b k pi ((b * q + d) / b) + pi ((b * q + d) % b)) < s) = _
      rw [hq, hdd, digitRev_succ_mul_add b k _ _ (hpi d hd)]
      have := lt_split (pi d) (digitRev b k (digitVal b k pi q)) s (b ^ k) hK (digitRev_lt b (by omega) k _)
      simp only [decide_eq_true_eq]
      exact decide_eq_decide.mpr this
    have hfull : ((List.range (b * (x / b))).filter
        (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))).length =
        (x / b) * (s / b ^ k) + extCount b k pi (s % b ^ k) (x / b) := by
      rw [range_blocks (x / b) b, List.filter_flatMap, List.length_flatMap]
      have hper : ∀ q, ((List.range' (b * q) b).filter
          (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))).length =
          s / b ^ k + (if decide (digitRev b k (digitVal b k pi q) < s % b ^ k) then 1 else 0) := by
        intro q
        rw [List.range'_eq_map_range, List.filter_map, List.length_map]
        have hc2 : (List.range b).filter
            ((fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s)) ∘ (fun d => b * q + d)) =
            (List.range b).filter (fun d => decide (pi d < s / b ^ k ∨
              (pi d = s / b ^ k ∧ decide (digitRev b k (digitVal b k pi q) < s % b ^ k) = true))) := by
          apply List.filter_congr
          intro d hd
          exact hcond q d (List.mem_range.mp hd)
        rw [hc2]
        exact count_digit b pi hpi hpinj hpsurj _ hs1 _
      rw [List.map_congr_left (fun q _ => hper q), sum_count]
      rfl
    have hpart : (List.filter (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))
        ((List.range (x % b)).map (fun d => b * (x / b) + d))).length ≤ b := by
      have := List.length_filter_le (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))
        ((List.range (x % b)).map (fun d => b * (x / b) + d))
      simp only [List.length_map, List.length_range] at this
      omega
    have hsplit : extCount b (k + 1) pi s x = ((List.range (b * (x / b))).filter
        (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))).length +
        (((List.range (x % b)).map (fun d => b * (x / b) + d)).filter
        (fun u => decide (digitRev b (k + 1) (digitVal b (k + 1) pi u) < s))).length := by
      unfold extCount
      conv => lhs; rw [hx']
      rw [List.range_add, List.filter_append, List.length_append]
    have hmain : extMain b (k + 1) s x = (s / b ^ k) * (x / b) + extMain b k (s % b ^ k) (x / b) := rfl
    rw [hsplit, hfull, hmain]
    rw [Nat.mul_comm (x / b) (s / b ^ k)]
    constructor
    · omega
    · rw [Nat.succ_mul]; omega

/-! ## 8. CNT-27's padded design is not 5:3 -/

/-- The lane design's values add up to N(N + 1)/2, N = 2BM, which has the parity of B·M. -/
theorem lane_sum_parity (B M : Nat) (hB : 1 ≤ B) (hM : 1 ≤ M) (V Y : Nat → Nat) (hVY : ValidUpperVY B V Y) :
    rangeSum (digitLaneSeq B M V Y) 0 (2 * B * M) % 2 = (B * M) % 2 := by
  obtain ⟨hV, hVinj, hVsurj, hY, hYinj, hYsurj⟩ := hVY
  have hperm := varLane_perm B (fun _ => M) V (fun u => 2 * B - Y u) (fun _ _ => hM) hV hVinj hVsurj
    (fun u hu => by have := hY u hu; omega)
    (fun u1 u2 h1 h2 heq => hYinj u1 u2 h1 h2 (by have := hY u1 h1; have := hY u2 h2; omega))
    (fun w hw => by
      obtain ⟨u, hu, hyu⟩ := hYsurj (2 * B - w) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩)
  rw [varLane_const_list B M hM V Y (fun u hu => (hY u hu).2), offs_const] at hperm
  have hT : 1 ≤ M * B := Nat.mul_pos (by omega) (by omega)
  have e1 : 2 * B * M = 2 * (M * B) := by rw [Nat.mul_comm M B, Nat.mul_assoc]
  rw [e1] at hperm
  rw [rangeSum_eq_sum, e1, hperm.sum_nat, List.sum_range', Nat.mul_one, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_comm B M]
  have h2 : (2 * (M * B) - 1) % 2 = 1 := by omega
  rw [Nat.add_mod, Nat.mul_mod (M * B), h2]
  omega

/-- So CNT-27's padded design (`mixedBasePaddedSeq`) is not 5:3 once its tail has at least two values and b^k·M is even
    (for example every even M): the second appended value, 2b^kM + 2, sits at an odd prefix sum. -/
theorem padded_not_fixedParityZero (b k M r : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hM : 1 ≤ M)
    (hBM : (b ^ k * M) % 2 = 0) (hr : 2 ≤ r) :
    ¬ FixedParityZero (2 * b ^ k * M + r) (E34AllNMin.mixedBasePaddedSeq b k M pi e) := by
  intro h
  have hb := hpat.1
  have hB : 1 ≤ b ^ k := Nat.pow_pos (by omega)
  have hlane := lane_sum_parity (b ^ k) M hB hM _ _ (upperVY_of_pattern b k pi e hpat)
  have hagree : ∀ i, i < 2 * b ^ k * M →
      E34AllNMin.mixedBasePaddedSeq b k M pi e i = digitLaneSeq (b ^ k) M (digitVal b k pi) (yVal b k pi e) i := by
    intro i hi
    unfold E34AllNMin.mixedBasePaddedSeq
    simp [hi]
  have hN : E34AllNMin.mixedBasePaddedSeq b k M pi e (2 * b ^ k * M) = 2 * b ^ k * M + 1 := by
    unfold E34AllNMin.mixedBasePaddedSeq
    simp
  have hval : E34AllNMin.mixedBasePaddedSeq b k M pi e (2 * b ^ k * M + 1) = 2 * b ^ k * M + 2 := by
    unfold E34AllNMin.mixedBasePaddedSeq
    simp only [show ¬ (2 * b ^ k * M + 1 < 2 * b ^ k * M) from by omega, ↓reduceIte]
  have hpre := rangeSum_congr _ _ _ hagree (2 * b ^ k * M) (Nat.le_refl _)
  have hassoc : 2 * b ^ k * M = 2 * (b ^ k * M) := Nat.mul_assoc 2 (b ^ k) M
  have h1 := h (2 * b ^ k * M + 1) (by omega) (by rw [hval]; omega)
  simp only [rangeSum, Nat.zero_add] at h1
  rw [hpre, hN] at h1
  omega

/-! ## 7. The balance behind 1181/653 (CNT-27's bound shape) -/

/-- With B = n^a (a = x/y in [0, 1]) the GF term of `digitLane_affine_GF_bound` has exponent 2 − (2 − θ)a and the
    FF/GG term 1 + a (θ = p/q < 2 the GF level rate). Whatever a is, the larger of the two is at least
    (4 − θ)/(3 − θ) = 1 + 1/(3 − θ) (only q > 0 and θ < 2 are needed): in whole numbers, q·y·(4q − p) ≤ (3q − p)·(2qy − (2q − p)x) or
    q·y·(4q − p) ≤ (3q − p)·q·(y + x). The tail term (g + a for any g) only adds a third term, so a cheaper tail alone
    cannot lower the bound's exponent. -/
theorem balance (p q x y : Int) (hq : 0 < q) (hp : p < 2 * q) :
    q * y * (4 * q - p) ≤ (3 * q - p) * (2 * q * y - (2 * q - p) * x) ∨
      q * y * (4 * q - p) ≤ (3 * q - p) * (q * (y + x)) := by
  rcases Int.le_total ((3 * q - p) * x) (q * y) with h | h
  · left
    have h1 : 0 ≤ (2 * q - p) * (q * y - (3 * q - p) * x) := Int.mul_nonneg (by omega) (by omega)
    have e : (3 * q - p) * (2 * q * y - (2 * q - p) * x) - q * y * (4 * q - p) =
        (2 * q - p) * (q * y - (3 * q - p) * x) := by grind
    omega
  · right
    have h1 : 0 ≤ q * ((3 * q - p) * x - q * y) := Int.mul_nonneg (by omega) (by omega)
    have e : (3 * q - p) * (q * (y + x)) - q * y * (4 * q - p) = q * ((3 * q - p) * x - q * y) := by grind
    omega

/-- And the bound is reached: at a = 1/(3 − θ) (x = q, y = 3q − p) both terms equal (4 − θ)/(3 − θ). -/
theorem balance_tight (p q : Int) :
    (3 * q - p) * (2 * q * (3 * q - p) - (2 * q - p) * q) = q * (3 * q - p) * (4 * q - p) ∧
      (3 * q - p) * (q * ((3 * q - p) + q)) = q * (3 * q - p) * (4 * q - p) := by
  constructor <;> grind

end E34VarLaneParity

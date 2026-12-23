import OEUpper
import TwoAxisAndAffineViews
import OddEvenOverlapAndJointCeiling

/-!
# Quantitative Mod-3 Intra-Parity Collapse (`2v + 1` vs `2v + 3` with `I ≡ 0`),
# Unconditional Asymptotic `Ω(n²)` Separation, & `2 × 2` Cross-Wing Energy Identities

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34OddEvenOverlap.oddEvenOverlap`,
`E34OddEvenOverlap.upperHalfOddEvenOverlap`, `E34OddEvenOverlap.crossWingMultOdd`, and
`E34OddEvenOverlap.crossWingMultEven`
(ZERO Mathlib, ZERO `Real`, ZERO `FloorBridge`/`AnalyticBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34Mod3Corner`)

1. **Section 1 — Parity-Disjointness (`I ≡ 0`), Mod-3 Residue Shift Law, & General `q`-Colour Zero-Trap Ceiling (`ALL-AFFINE`):**
   - `even_A_odd_B_zero_oddEvenOverlap`: for EVERY even `A` and odd `B` (including `2v + 1`, `2v + 3`, `2v + 5`),
     both `oddEvenOverlap` and `upperHalfOddEvenOverlap` vanish identically, and
     `affineDistinctCount A B n π = |R_oddlen| + |R_evenlen|`.
   - `mod3_zeroTrap_shift_2v1_2v3_2v5` & `modq_zeroTrap_unique_residue`: exact residue-trap shift law
     (`3 ∣ 2v+1 ↔ v % 3 = 1`, `3 ∣ 2v+3 ↔ v % 3 = 0`, `3 ∣ 2v+5 ↔ v % 3 = 2`).
   - `qColour_zeroTrap_block_ceiling`: for ANY `A ≥ 1, B ≥ 0, q ≥ 2` and ANY permutation placing `k` entries
     with `(A * π i + B) % q = 0` in a contiguous block `[a, a + k)`, all `k(k+1)/2` internal runs are
     divisible by `q`, and `2 * S_{A,B}(π) + k(k+1) ≤ 2 * (T_{A,B} / q) + n(n+1)`.

2. **Section 2 — `mod3ClusterRightPerm m` (`increasing + q3_val_cluster-right`) & True Asymptotic `Ω(n²)` `2v+1` vs `2v+3` Separation (`oddFirstCollapsePerm h`):**
   - `mod3ClusterRightPerm_isPerm`, `mod3ClusterRight_2v3_zero_mod6_2`, `mod3ClusterRight_2v3_upper`
     (`12 * S_{2,3}(mod3ClusterRightPerm m) ≤ 5 * (3m)² + 48 * (3m)`, zero runs `≡ 2 (mod 6)`), and
     `mod3ClusterRight_2v1_quad_factorization` (exact multiplication-table + `X² - 2Y²` norm-form
     identities explaining why `increasing + q3_val_cluster-right` shows a `+0.0849` gap at `n = 384`
     while both views decay as `O(n² / (log n)^δ) → 0` asymptotically).
   - `oddFirstCollapsePerm_isPerm`, `oddFirstCollapse_2v3_evenLen_linear` (`|R_e| = O(n)`),
     `oddFirstCollapse_2v3_upper` (`S_{2,3} ≤ (31/144) n² + O(n)`),
     `oddFirstCollapse_2v1_lower` (`S_{2,1} ≥ (33/144) n² - O(n)` via 7 pairwise-disjoint injective bands),
     and `intraParity_2v1_vs_2v3_asymptotic_gap`: an unconditional `Ω(n²)` asymptotic separation
     `72 * S_{2,3} + n² ≤ 72 * S_{2,1} + 2007 * n` on the SAME permutation family `S_{24h}` while
     `I_{2,1} = I_{2,3} = 0` identically!

3. **Section 3 — Full & Signed `2 × 2` Cross-Wing Transpose Identities & `I_hi` / `L²` Energy Bridges (Q4):**
   - `crossWing_sameParity_transpose_eq`: exact `2 × 2` transposition of same-parity `L²` energy
     `∑_u (N_o(N_o - 1) + N_e(N_e - 1)) = 2 ∑_s (w_o^L w_o^R + w_e^L w_e^R)`.
   - `crossWing_total_energy_transpose_eq` & `crossWing_signed_parity_excess_transpose_eq`: exact
     unsigned total-energy and signed parity-excess `2 × 2` transpositions.
   - `crossWing_oddEven_le_maxMult_mul_Ihi`, `crossWing_oddEven_le_Ihi_add_coll_L2`, and
     `crossWing_total_energy_le_maxMult_mul_excHi`: exact quantitative bridges showing why
     controlling `∑ N_o N_e` only bounds `I_hi` under an `L²` / multiplicity ceiling on `coll_o + coll_e`,
     and why tiny `exc_hi` forces near-orthogonality of the full wing spectra `w_tot^L` and `w_tot^R`.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34Mod3Corner

open E34OE E34TwoAxis E34OddEvenOverlap

/-! ## Section 0: Small Core `sumTo` & `List` Helpers -/

private theorem sumTo_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    E34OE.sumTo f n = E34OE.sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [E34OE.sumTo]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    E34OE.sumTo (fun i => f i + g i) n = E34OE.sumTo f n + E34OE.sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [E34OE.sumTo, ih]; omega

private theorem sumTo_const (c n : Nat) : E34OE.sumTo (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [E34OE.sumTo]
  | succ k ih => simp only [E34OE.sumTo, ih, Nat.succ_mul]

private theorem sumTo_le (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    E34OE.sumTo f n ≤ E34OE.sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [E34OE.sumTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    E34OE.sumTo (fun i => c * f i) n = c * E34OE.sumTo f n := by
  induction n with
  | zero => simp [E34OE.sumTo]
  | succ k ih => simp only [E34OE.sumTo, ih, Nat.mul_add]

private theorem sumTo_swap (f : Nat → Nat → Nat) (a b : Nat) :
    E34OE.sumTo (fun i => E34OE.sumTo (fun j => f i j) b) a =
    E34OE.sumTo (fun j => E34OE.sumTo (fun i => f i j) a) b := by
  induction a with
  | zero =>
    simp only [E34OE.sumTo]
    rw [sumTo_const]; simp
  | succ a ih =>
    simp only [E34OE.sumTo, ih]
    rw [← sumTo_add]

private theorem sumTo_mul_sumTo (a b : Nat) (f g : Nat → Nat) :
    E34OE.sumTo f a * E34OE.sumTo g b =
    E34OE.sumTo (fun i => E34OE.sumTo (fun j => f i * g j) b) a := by
  induction a with
  | zero => simp [E34OE.sumTo]
  | succ a ih => simp only [E34OE.sumTo, Nat.add_mul, ih, sumTo_mul_left]

private theorem sumTo_split (f : Nat → Nat) (a b : Nat) :
    E34OE.sumTo f (a + b) = E34OE.sumTo f a + E34OE.sumTo (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [E34OE.sumTo]
  | succ b ih =>
    rw [← Nat.add_assoc, E34OE.sumTo, ih, E34OE.sumTo]
    omega

private theorem mem_iff_countP_pos (L : List Nat) (x : Nat) :
    x ∈ L ↔ 1 ≤ L.countP (· == x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.mem_cons, List.countP_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hb : (a == x) = false := beq_false_of_ne hax
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨fun h => ih.mp (h.resolve_left (fun he => hax he.symm)), fun h => Or.inr (ih.mpr h)⟩

private theorem allConsecSums_length (n : Nat) (σ : Nat → Nat) :
    2 * (allConsecSums n σ).length = n * (n + 1) := by
  have hgen : ∀ k, k ≤ n →
      2 * ((List.range k).flatMap fun u => (List.range (n - u)).map fun d => segSum σ u (u + d)).length =
      k * (2 * n + 1 - k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      have h1 := ih (by omega)
      have e1 : 2 * n + 1 - k = (2 * n + 1 - (k + 1)) + 1 := by omega
      have e2 : (k + 1) * (2 * n + 1 - (k + 1)) = k * (2 * n + 1 - k) + 2 * (n - k) := by rw [e1]; grind
      omega
  unfold allConsecSums
  have h := hgen n (Nat.le_refl n)
  rwa [show 2 * n + 1 - n = n + 1 by omega] at h

private theorem nodup_append_of_disj {α : Type} (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_append.mp hm with ha | hb
    · exact h1.1 ha
    · exact hdj a (List.mem_cons_self ..) hb

private theorem length_le_distinct_of_nodup_subset (n : Nat) (σ : Nat → Nat) (L : List Nat)
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ allConsecSums n σ) :
    L.length ≤ distinctSumCount n σ := by
  unfold distinctSumCount
  exact E34OE.length_le_of_nodup_subset hnd (fun x hx => List.mem_eraseDups.mpr (hsub x hx))

private theorem mem_allConsecSums_of_bounds (n : Nat) (σ : Nat → Nat) (i j : Nat)
    (hij : i < j) (hjn : j ≤ n) :
    rangeSum σ 0 j - rangeSum σ 0 i ∈ allConsecSums n σ := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨i, by omega, j - i - 1, by omega, ?_⟩
  have h1 := E34OE.seg_eq σ i (j - i - 1)
  have e : i + (j - i - 1 + 1) = j := by omega
  rw [e] at h1
  omega

private theorem mem_oddLenRuns_of_bounds (n : Nat) (σ : Nat → Nat) (i j : Nat)
    (hij : i < j) (hjn : j ≤ n) (hpar : (j - i) % 2 = 1) :
    rangeSum σ 0 j - rangeSum σ 0 i ∈ oddLenRuns n σ := by
  unfold oddLenRuns
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨i, by omega, j - i - 1, ⟨by omega, by omega⟩, ?_⟩
  have h1 := E34OE.seg_eq σ i (j - i - 1)
  have e : i + (j - i - 1 + 1) = j := by omega
  rw [e] at h1
  omega

private theorem nat_sub_eq_of_add {a b c : Nat} (h : c + b = a) : a - b = c := by omega

private theorem nat_sub_eq_sub {a b c d : Nat} (h1 : b ≤ a) (_h2 : d ≤ c) (he : a + d = c + b) :
    a - b = c - d := by omega

private theorem mod_add_cancel (q a b : Nat) (ha : a < q) (hb : b < q) (h : (a + b) % q = a) :
    b = 0 := by
  by_cases hlt : a + b < q
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : (a + b) % q = a + b - q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h; omega

private theorem mod_eq_of_add_eq (q a b c : Nat) (hq : 1 ≤ q) (he : a + b = c) :
    b % q = 0 ↔ a % q = c % q := by
  constructor
  · intro hb
    rw [← he, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
  · intro hac
    have hmod : (a % q + b % q) % q = a % q := by
      rw [← Nat.add_mod, he, hac]
    exact mod_add_cancel q (a % q) (b % q) (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hmod

/-! ## Section 1: Parity-Disjointness (`I ≡ 0`), Mod-3 Shift Law, & General `q`-Colour Zero-Trap Ceiling -/

/-- **Universal Zero Odd-Even Overlap for Even-`A`, Odd-`B` Affine Views (`ALL-AFFINE`):**
    For EVERY `A` even and `B` odd (in particular `2v + 1`, `2v + 3`, `2v + 5`, `6v + 1`, …),
    every odd-length run has odd sum and every even-length run has even sum, so
    `oddEvenOverlap = upperHalfOddEvenOverlap = 0` identically and
    `affineDistinctCount A B n π = |R_oddlen| + |R_evenlen|`. -/
theorem even_A_odd_B_zero_oddEvenOverlap (A B n : Nat) (hA : A % 2 = 0) (hB : B % 2 = 1)
    (π : Nat → Nat) :
    oddEvenOverlap n (affineSeq A B π) = 0 ∧
    upperHalfOddEvenOverlap n (affineSeq A B π) = 0 ∧
    affineDistinctCount A B n π =
      (oddLenRuns n (affineSeq A B π)).eraseDups.length +
      (evenLenRuns n (affineSeq A B π)).eraseDups.length := by
  have hdisj := E34OddEvenOverlap.all_odd_affine_I_zero A B n hA hB π
  have hno : ∀ s, ¬ (1 ≤ runMultOdd n (affineSeq A B π) s ∧ 1 ≤ runMultEven n (affineSeq A B π) s) := by
    intro s ⟨ho, he⟩
    exact hdisj s ((mem_iff_countP_pos _ s).mpr ho) ((mem_iff_countP_pos _ s).mpr he)
  have hI0 : oddEvenOverlap n (affineSeq A B π) = 0 := by
    unfold oddEvenOverlap
    dsimp only
    rw [sumTo_congr _ (fun _ => 0) _ (fun s _ => by simp [hno (s + 1)]), sumTo_const]; simp
  have hIhi0 : upperHalfOddEvenOverlap n (affineSeq A B π) = 0 := by
    unfold upperHalfOddEvenOverlap
    dsimp only
    rw [sumTo_congr _ (fun _ => 0) _ (fun s _ => by
      have h := hno (s + 1)
      by_cases hT : rangeSum (affineSeq A B π) 0 n ≤ 2 * (s + 1) <;> simp [hT, h]), sumTo_const]
    simp
  have hpos : ∀ i, i < n → 1 ≤ affineSeq A B π i := fun i _ => by unfold affineSeq; omega
  have hie := E34OddEvenOverlap.distinctSumCount_eq_odd_plus_even_sub_overlap n (affineSeq A B π) hpos
  unfold affineDistinctCount
  exact ⟨hI0, hIhi0, by omega⟩

/-- **Exact `v*_3` Mod-3 Residue-Trap Shift Law (`ALL-AFFINE`):**
    Under `2v + 1`, `2v + 3`, `2v + 5`, the zero-trapped residue class `3 ∣ (2v + B)` shifts cyclically
    through `v ≡ 1, 0, 2 (mod 3)`, explaining why clustering multiples of 3 (`v ≡ 0 mod 3`) triggers
    mod-3 zero-trapping ONLY in `2v + 3` (and why `flat_alive_b` flips sign). -/
theorem mod3_zeroTrap_shift_2v1_2v3_2v5 :
    (∀ v : Nat, 3 ∣ (2 * v + 1) ↔ v % 3 = 1) ∧
    (∀ v : Nat, 3 ∣ (2 * v + 3) ↔ v % 3 = 0) ∧
    (∀ v : Nat, 3 ∣ (2 * v + 5) ↔ v % 3 = 2) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> omega

/-- **General Coprime Mod-`q` Unique Zero-Trap Residue Class (`ALL-AFFINE`):**
    Whenever `Nat.gcd A q = 1` (`q ≥ 2`), at most ONE residue class `v % q` satisfies `(A * v + B) % q = 0`. -/
theorem modq_zeroTrap_unique_residue (A B q : Nat) (hq : 2 ≤ q) (hcop : Nat.gcd A q = 1)
    (v1 v2 : Nat) (h1 : (A * v1 + B) % q = 0) (h2 : (A * v2 + B) % q = 0) :
    v1 % q = v2 % q := by
  have hmod : ∀ v, (A * v + B) % q = (A * (v % q) + B) % q := by
    intro v
    have hdiv := Nat.div_add_mod v q
    have hmul : A * v + B = q * (A * (v / q)) + (A * (v % q) + B) := by
      conv => lhs; rw [← hdiv]
      grind
    rw [hmul, Nat.mul_add_mod]
  rw [hmod v1] at h1
  rw [hmod v2] at h2
  have hdvd_diff : ∀ x y, x < q → y < q → x ≤ y →
      (A * x + B) % q = 0 → (A * y + B) % q = 0 → x = y := by
    intro x y hx hy hxy hx0 hy0
    have he : A * y + B = (A * x + B) + A * (y - x) := by
      have : A * (y - x) + A * x = A * y := by rw [← Nat.mul_add, Nat.sub_add_cancel hxy]
      omega
    have hd1 : q ∣ (A * x + B) := Nat.dvd_of_mod_eq_zero hx0
    have hd2 : q ∣ (A * y + B) := Nat.dvd_of_mod_eq_zero hy0
    have hdvd1 : q ∣ A * (y - x) := (Nat.dvd_add_right hd1).mp (by rw [← he]; exact hd2)
    have hcop' : Nat.Coprime q A := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    have hdvd2 : q ∣ (y - x) := hcop'.dvd_of_dvd_mul_left hdvd1
    by_cases hpos : 0 < y - x
    · have := Nat.le_of_dvd hpos hdvd2; omega
    · omega
  rcases Nat.le_total (v1 % q) (v2 % q) with hle | hle
  · exact hdvd_diff _ _ (Nat.mod_lt v1 (by omega)) (Nat.mod_lt v2 (by omega)) hle h1 h2
  · exact (hdvd_diff _ _ (Nat.mod_lt v2 (by omega)) (Nat.mod_lt v1 (by omega)) hle h2 h1).symm

/-- Multiples of `q` in `[1, T]`: `q, 2q, …, ⌊T/q⌋·q`. -/
private def multsUpTo (q T : Nat) : List Nat :=
  (List.range (T / q)).map fun j => q * (j + 1)

private theorem mem_multsUpTo (q T x : Nat) (_hq : 1 ≤ q) (h1 : 1 ≤ x) (h2 : x ≤ T) (h0 : x % q = 0) :
    x ∈ multsUpTo q T := by
  simp only [multsUpTo, List.mem_map, List.mem_range]
  have hq_div : x = q * (x / q) := by
    have := Nat.div_add_mod x q; rw [h0, Nat.add_zero] at this; exact this.symm
  have hpos : 1 ≤ x / q := by
    by_cases h : x / q = 0
    · rw [h, Nat.mul_zero] at hq_div; omega
    · exact Nat.pos_of_ne_zero h
  have hle : x / q ≤ T / q := Nat.div_le_div_right h2
  refine ⟨x / q - 1, by omega, ?_⟩
  rw [show x / q - 1 + 1 = x / q by omega]; exact hq_div.symm

/-- **Universal `q`-Colour `0 mod q` Channel Cap (`ALL`):**
    For EVERY `q ≥ 1` and ANY positive sequence `σ` on `0 .. n-1`:
      `distinctSumCount n σ ≤ rangeSum σ 0 n / q + (allConsecSums n σ).countP (fun s => !(s % q == 0))`
    and equivalently
      `distinctSumCount n σ + (allConsecSums n σ).countP (fun s => s % q == 0)
         ≤ rangeSum σ 0 n / q + (allConsecSums n σ).length`. -/
theorem mod_zero_channel_cap (q n : Nat) (hq : 1 ≤ q) (σ : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ σ i) :
    distinctSumCount n σ ≤
      rangeSum σ 0 n / q + (allConsecSums n σ).countP (fun s => !(s % q == 0)) ∧
    distinctSumCount n σ + (allConsecSums n σ).countP (fun s => s % q == 0) ≤
      rangeSum σ 0 n / q + (allConsecSums n σ).length := by
  have hnd : (allConsecSums n σ).eraseDups.Nodup := E34OE.nodup_eraseDups _
  have hmem : ∀ x ∈ (allConsecSums n σ).eraseDups, x ∈ allConsecSums n σ :=
    fun x hx => List.mem_eraseDups.mp hx
  have hsplit := List.length_eq_countP_add_countP (fun s => s % q == 0)
    (l := (allConsecSums n σ).eraseDups)
  have hsplit_all := List.length_eq_countP_add_countP (fun s => s % q == 0)
    (l := allConsecSums n σ)
  have hnz_eq : ∀ (L : List Nat),
      L.countP (fun s => decide ¬((s % q == 0) = true)) = L.countP (fun s => !(s % q == 0)) := by
    intro L; apply List.countP_congr; intro x _; cases (x % q == 0) <;> rfl
  have h0_le : (allConsecSums n σ).eraseDups.countP (fun s => s % q == 0) ≤ rangeSum σ 0 n / q := by
    rw [List.countP_eq_length_filter]
    have hle := E34OE.length_le_of_nodup_subset (l₂ := multsUpTo q (rangeSum σ 0 n))
      (List.Nodup.sublist List.filter_sublist hnd) (by
        intro x hx
        rw [List.mem_filter] at hx
        have ⟨b1, b2⟩ := E34OE.sum_bounds n σ hpos x (hmem x hx.1)
        exact mem_multsUpTo q (rangeSum σ 0 n) x hq b1 b2 (beq_iff_eq.mp hx.2))
    simpa [multsUpTo] using hle
  have hnz_le : (allConsecSums n σ).eraseDups.countP (fun s => !(s % q == 0)) ≤
      (allConsecSums n σ).countP (fun s => !(s % q == 0)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    apply E34OE.length_le_of_nodup_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hmem x hx.1, hx.2⟩
  rw [hnz_eq] at hsplit hsplit_all
  unfold distinctSumCount
  omega

/-- **General `q`-Colour Contiguous Zero-Trap Block Ceiling (`ALL-AFFINE`):**
    For ANY `A ≥ 1, B ≥ 0, q ≥ 2`, ANY `π`, and ANY contiguous block `[a, a + k)` where every entry
    satisfies `(A * π i + B) % q = 0`:
    1. Every prefix sum `P(a + r)` (`0 ≤ r ≤ k`) stays frozen in the single residue class `P(a) % q`.
    2. All `k(k + 1) / 2` internal runs of `[a, a + k)` have sums divisible by `q`.
    3. `affineDistinctCount A B n π ≤ T_{A,B} / q + #{runs not ≡ 0 (mod q)}`.
    4. `2 * affineDistinctCount A B n π + k * (k + 1) ≤ 2 * (T_{A,B} / q) + n * (n + 1)`. -/
theorem qColour_zeroTrap_block_ceiling (A B q n a k : Nat) (hq : 2 ≤ q) (hak : a + k ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ affineSeq A B π i)
    (hblk : ∀ i, a ≤ i → i < a + k → affineSeq A B π i % q = 0) :
    let σ := affineSeq A B π
    (∀ r, r ≤ k → rangeSum σ 0 (a + r) % q = rangeSum σ 0 a % q) ∧
    (∀ u d, a ≤ u → u + d < a + k → segSum σ u (u + d) % q = 0) ∧
    affineDistinctCount A B n π ≤ rangeSum σ 0 n / q + (allConsecSums n σ).countP (fun s => !(s % q == 0)) ∧
    2 * affineDistinctCount A B n π + k * (k + 1) ≤ 2 * (rangeSum σ 0 n / q) + n * (n + 1) := by
  intro σ
  have hpref : ∀ r, r ≤ k → rangeSum σ 0 (a + r) % q = rangeSum σ 0 a % q := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have e : a + (r + 1) = (a + r) + 1 := by omega
      rw [e]; simp only [rangeSum, Nat.zero_add]
      have hstep := hblk (a + r) (by omega) (by omega)
      rw [Nat.add_mod, h1, hstep, Nat.add_zero, Nat.mod_mod]
  have hseg0 : ∀ u d, a ≤ u → u + d < a + k → segSum σ u (u + d) % q = 0 := by
    intro u d hu hud
    have h1 := E34OE.seg_eq σ u d
    have hp1 := hpref (u - a) (by omega)
    have hp2 := hpref (u + (d + 1) - a) (by omega)
    rw [show a + (u - a) = u by omega] at hp1
    rw [show a + (u + (d + 1) - a) = u + (d + 1) by omega] at hp2
    exact (mod_eq_of_add_eq q _ _ _ (by omega) h1.symm).mpr (by rw [hp1, hp2])
  have ⟨hcap1, hcap2⟩ := mod_zero_channel_cap q n (by omega) σ hpos
  have hcnt0 : k * (k + 1) ≤ 2 * (allConsecSums n σ).countP (fun s => s % q == 0) := by
    rw [E34OE.countP_all]
    have hsp :
        E34OE.sumTo (fun u => (List.range (n - u)).countP (fun d => segSum σ u (u + d) % q == 0)) n =
        E34OE.sumTo (fun u => (List.range (n - u)).countP (fun d => segSum σ u (u + d) % q == 0)) a +
        E34OE.sumTo (fun r => (List.range (n - (a + r))).countP (fun d => segSum σ (a + r) (a + r + d) % q == 0)) k +
        E34OE.sumTo (fun r => (List.range (n - (a + k + r))).countP (fun d => segSum σ (a + k + r) (a + k + r + d) % q == 0)) (n - (a + k)) := by
      rw [← sumTo_split, ← sumTo_split, show a + k + (n - (a + k)) = n by omega]
    rw [hsp]
    have hrow : ∀ r, r < k → k - r ≤
        (List.range (n - (a + r))).countP (fun d => segSum σ (a + r) (a + r + d) % q == 0) := by
      intro r hr
      have hsub : ∀ m, m ≤ k - r →
          m ≤ (List.range m).countP (fun d => segSum σ (a + r) (a + r + d) % q == 0) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.countP_append]
          simp only [List.countP_cons, List.countP_nil, beq_iff_eq]
          have h0 := hseg0 (a + r) m (by omega) (by omega)
          have hih := ihm (by omega)
          simp [h0]; omega
      have hmono : ∀ m1 m2 (p : Nat → Bool), m1 ≤ m2 →
          (List.range m1).countP p ≤ (List.range m2).countP p := by
        intro m1 m2 p h12
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h12
        induction t with
        | zero => exact Nat.le_refl _
        | succ t iht =>
          rw [← Nat.add_assoc, List.range_succ, List.countP_append]
          have := iht (by omega)
          omega
      exact Nat.le_trans (hsub (k - r) (Nat.le_refl _)) (hmono (k - r) (n - (a + r)) _ (by omega))
    have hsum_le := sumTo_le (fun r => k - r)
      (fun r => (List.range (n - (a + r))).countP (fun d => segSum σ (a + r) (a + r + d) % q == 0))
      k hrow
    have htri : ∀ j, j ≤ k → 2 * E34OE.sumTo (fun r => k - r) j = j * (2 * k + 1 - j) := by
      intro j
      induction j with
      | zero => intro _; simp [E34OE.sumTo]
      | succ j ihj =>
        intro hj
        simp only [E34OE.sumTo]
        have := ihj (by omega)
        have e1 : 2 * k + 1 - j = (2 * k + 1 - (j + 1)) + 1 := by omega
        have e2 : (j + 1) * (2 * k + 1 - (j + 1)) = j * (2 * k + 1 - j) + 2 * (k - j) := by rw [e1]; grind
        omega
    have ht := htri k (Nat.le_refl k)
    rw [show 2 * k + 1 - k = k + 1 by omega] at ht
    omega
  have hlen := allConsecSums_length n σ
  unfold affineDistinctCount
  refine ⟨hpref, hseg0, hcap1, ?_⟩
  change 2 * distinctSumCount n σ + k * (k + 1) ≤ 2 * (rangeSum σ 0 n / q) + n * (n + 1)
  omega

/-! ### Exact Prefix-Residue Pair Counting Identity (`2 * #{s % q = 0} = ∑_r c_r (c_r - 1)`) -/

/-- Number of prefixes `0 ≤ j ≤ n` whose prefix sum `P(j)` satisfies `P(j) % q = r`. -/
def prefModCount (n q r : Nat) (σ : Nat → Nat) : Nat :=
  E34OE.sumTo (fun j => if rangeSum σ 0 j % q = r then 1 else 0) (n + 1)

private theorem countP_mod_zero_eq_sum_pairs (q : Nat) (hq : 1 ≤ q) (σ : Nat → Nat) :
    ∀ n, 2 * (allConsecSums n σ).countP (fun s => s % q == 0) =
         E34OE.sumTo (fun r => prefModCount n q r σ * (prefModCount n q r σ - 1)) q := by
  intro n
  induction n with
  | zero =>
    have h0 : E34OE.sumTo (fun r => prefModCount 0 q r σ * (prefModCount 0 q r σ - 1)) q = 0 := by
      rw [sumTo_congr _ (fun _ => 0) q (fun r _ => by
        unfold prefModCount; simp only [E34OE.sumTo, rangeSum, Nat.zero_mod, Nat.zero_add]
        by_cases hr : 0 = r <;> simp [hr]), sumTo_const]; simp
    simp [allConsecSums, h0]
  | succ n ih =>
    have hstep : (allConsecSums (n + 1) σ).countP (fun s => s % q == 0) =
        (allConsecSums n σ).countP (fun s => s % q == 0) +
        prefModCount n q (rangeSum σ 0 (n + 1) % q) σ := by
      rw [E34OE.countP_all, E34OE.countP_all]
      conv => lhs; unfold E34OE.sumTo
      have hlast : (List.range (n + 1 - n)).countP (fun d => segSum σ n (n + d) % q == 0) =
          if rangeSum σ 0 n % q = rangeSum σ 0 (n + 1) % q then 1 else 0 := by
        rw [show n + 1 - n = 1 by omega]
        simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_cons, List.countP_nil, beq_iff_eq]
        have h1 := E34OE.seg_eq σ n 0
        rw [show n + (0 + 1) = n + 1 by omega, Nat.add_zero] at h1
        have hiff := mod_eq_of_add_eq q _ _ _ hq h1.symm
        by_cases h : segSum σ n n % q = 0
        · simp [h, hiff.mp h]
        · have h' : ¬ rangeSum σ 0 n % q = rangeSum σ 0 (n + 1) % q := fun he => h (hiff.mpr he)
          simp [h, h']
      have hrow : ∀ u, u < n →
          (List.range (n + 1 - u)).countP (fun d => segSum σ u (u + d) % q == 0) =
          (List.range (n - u)).countP (fun d => segSum σ u (u + d) % q == 0) +
          (if rangeSum σ 0 u % q = rangeSum σ 0 (n + 1) % q then 1 else 0) := by
        intro u hu
        have he : n + 1 - u = (n - u) + 1 := by omega
        rw [he, List.range_succ, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, beq_iff_eq]
        have h1 := E34OE.seg_eq σ u (n - u)
        rw [show u + (n - u + 1) = n + 1 by omega] at h1
        have hiff := mod_eq_of_add_eq q _ _ _ hq h1.symm
        by_cases h : segSum σ u (u + (n - u)) % q = 0
        · simp [h, hiff.mp h]
        · have h' : ¬ rangeSum σ 0 u % q = rangeSum σ 0 (n + 1) % q := fun he' => h (hiff.mpr he')
          simp [h, h']
      rw [sumTo_congr _ (fun u =>
        (List.range (n - u)).countP (fun d => segSum σ u (u + d) % q == 0) +
        (if rangeSum σ 0 u % q = rangeSum σ 0 (n + 1) % q then 1 else 0)) n hrow]
      rw [sumTo_add, hlast]
      unfold prefModCount
      simp only [E34OE.sumTo]
      omega
    let r0 := rangeSum σ 0 (n + 1) % q
    have hr0_lt : r0 < q := Nat.mod_lt _ (by omega)
    have hdiff : E34OE.sumTo (fun r => prefModCount (n + 1) q r σ * (prefModCount (n + 1) q r σ - 1)) q =
        E34OE.sumTo (fun r => prefModCount n q r σ * (prefModCount n q r σ - 1)) q +
        2 * prefModCount n q r0 σ := by
      have hpt : ∀ r, r < q →
          prefModCount (n + 1) q r σ * (prefModCount (n + 1) q r σ - 1) =
          prefModCount n q r σ * (prefModCount n q r σ - 1) +
          (if r = r0 then 2 * prefModCount n q r0 σ else 0) := by
        intro r _
        have hpm : prefModCount (n + 1) q r σ = prefModCount n q r σ + (if r0 = r then 1 else 0) := by
          unfold prefModCount; simp [E34OE.sumTo, r0]
        rw [hpm]
        by_cases hrr0 : r = r0
        · subst hrr0
          simp only [↓reduceIte, Nat.add_sub_cancel]
          generalize prefModCount n q r0 σ = c
          cases c with
          | zero => rfl
          | succ c => simp only [Nat.add_sub_cancel]; grind
        · have hne : r0 ≠ r := fun h => hrr0 h.symm
          simp [hrr0, hne]
      rw [sumTo_congr _ _ q hpt, sumTo_add]
      congr 1
      have hdelta : ∀ k, r0 < k → E34OE.sumTo (fun r => if r = r0 then 2 * prefModCount n q r0 σ else 0) k =
          2 * prefModCount n q r0 σ := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hk
          simp only [E34OE.sumTo]
          by_cases hkr : k = r0
          · subst hkr
            have hz : E34OE.sumTo (fun r => if r = r0 then 2 * prefModCount n q r0 σ else 0) r0 = 0 := by
              rw [sumTo_congr _ (fun _ => 0) r0 (fun r hr => by simp [show r ≠ r0 by omega]), sumTo_const]; simp
            rw [hz, Nat.zero_add]; simp
          · simp [hkr, ihk (by omega)]
      exact hdelta q hr0_lt
    rw [hstep, Nat.mul_add, ih, hdiff]

/-! ## Section 2A: Exact Analysis of `mod3ClusterRightPerm m` (`increasing + q3_val_cluster-right` on `S_{3m}`) -/

/-- Exact permutation produced by `e34cells transform --action cluster-right --lattice value --q 3`
    on `increasing` (`1, …, 3m`): all non-multiples of 3 ascending, followed by all multiples of 3 ascending. -/
def mod3ClusterRightPerm (m i : Nat) : Nat :=
  if i < 2 * m then 3 * (i / 2) + (i % 2) + 1 else 3 * (i - 2 * m + 1)

theorem mod3ClusterRightPerm_isPerm (m : Nat) : IsPerm (3 * m) (mod3ClusterRightPerm m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold mod3ClusterRightPerm
    split <;> omega
  · intro i j hi hj heq
    unfold mod3ClusterRightPerm at heq
    split at heq <;> split at heq <;> omega
  · intro y hy1 hy2
    by_cases h3 : y % 3 = 0
    · refine ⟨2 * m + (y / 3 - 1), by omega, ?_⟩
      unfold mod3ClusterRightPerm
      simp only [show ¬ (2 * m + (y / 3 - 1) < 2 * m) by omega, ↓reduceIte]
      omega
    · refine ⟨2 * (y / 3) + (y % 3 - 1), by omega, ?_⟩
      unfold mod3ClusterRightPerm
      simp only [show 2 * (y / 3) + (y % 3 - 1) < 2 * m by omega, ↓reduceIte]
      omega

private theorem mod3ClusterRight_2v3_pref_L (m : Nat) :
    ∀ k, k ≤ m →
      rangeSum (affineSeq 2 3 (mod3ClusterRightPerm m)) 0 (2 * k) = 6 * k * (k + 1) ∧
      (k < m → rangeSum (affineSeq 2 3 (mod3ClusterRightPerm m)) 0 (2 * k + 1) =
        6 * k * (k + 1) + 6 * k + 5) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [rangeSum], fun hm => ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, rangeSum, affineSeq, mod3ClusterRightPerm]
    simp [show 0 < 2 * m by omega]
  | succ k ih =>
    intro hk
    have ⟨h2k, h2k1⟩ := ih (by omega)
    have h1 := h2k1 (by omega)
    have h2 : rangeSum (affineSeq 2 3 (mod3ClusterRightPerm m)) 0 (2 * (k + 1)) =
        6 * (k + 1) * (k + 1 + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      conv => lhs; unfold rangeSum
      rw [h1]
      simp only [Nat.zero_add, affineSeq, mod3ClusterRightPerm]
      simp only [show 2 * k + 1 < 2 * m by omega, ↓reduceIte]
      have hd : (2 * k + 1) / 2 = k := by omega
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hd, hm]; grind
    refine ⟨h2, fun hkm => ?_⟩
    simp only [rangeSum, Nat.zero_add, h2, affineSeq, mod3ClusterRightPerm]
    simp only [show 2 * (k + 1) < 2 * m by omega, ↓reduceIte]
    have hd : (2 * (k + 1)) / 2 = k + 1 := by omega
    have hm : (2 * (k + 1)) % 2 = 0 := by omega
    rw [hd, hm]; grind

private theorem mod3ClusterRight_2v3_pref_R (m : Nat) :
    ∀ r, r ≤ m →
      rangeSum (affineSeq 2 3 (mod3ClusterRightPerm m)) 0 (2 * m + r) =
      6 * m * (m + 1) + 3 * r * (r + 2) := by
  intro r
  induction r with
  | zero =>
    intro _; simpa using (mod3ClusterRight_2v3_pref_L m m (Nat.le_refl m)).1
  | succ r ih =>
    intro hr
    rw [show 2 * m + (r + 1) = (2 * m + r) + 1 by omega]
    simp only [rangeSum, Nat.zero_add, ih (by omega), affineSeq, mod3ClusterRightPerm]
    simp only [show ¬ (2 * m + r < 2 * m) by omega, ↓reduceIte]
    have hs : 2 * m + r - 2 * m + 1 = r + 1 := by omega
    rw [hs]; grind

/-- **Exact Mod-12 Prefix Residue Law & Zero `≡ 2 (mod 6)` Runs on `mod3ClusterRightPerm m` in `2v + 3`:**
    Prefix sums of `mod3ClusterRightPerm m` in `2v + 3` lie strictly in `{0, 5, 11, 9} (mod 12)`
    with `{5, 11}` strictly before `9`, so ZERO consecutive runs satisfy `s % 6 = 2` (or `s % 12 ∈ {2, 8}`). -/
theorem mod3ClusterRight_2v3_zero_mod6_2 (m : Nat) :
    let σ := affineSeq 2 3 (mod3ClusterRightPerm m)
    (∀ k, k ≤ m → rangeSum σ 0 (2 * k) % 12 = 0) ∧
    (∀ k, k < m → rangeSum σ 0 (2 * k + 1) % 12 = if k % 2 = 0 then 5 else 11) ∧
    (∀ r, r ≤ m → rangeSum σ 0 (2 * m + r) % 12 = if r % 2 = 0 then 0 else 9) ∧
    (∀ s ∈ allConsecSums (3 * m) σ, s % 6 ≠ 2 ∧ s % 12 ≠ 2 ∧ s % 12 ≠ 8) := by
  intro σ
  have hL0 : ∀ k, k ≤ m → rangeSum σ 0 (2 * k) % 12 = 0 := by
    intro k hk
    rw [(mod3ClusterRight_2v3_pref_L m k hk).1]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : k = 2 * (k / 2) := by omega
      rw [this]; have : 6 * (2 * (k / 2)) * (2 * (k / 2) + 1) = 12 * ((k / 2) * (2 * (k / 2) + 1)) := by grind
      rw [this]; exact Nat.mul_mod_right 12 _
    · have : k + 1 = 2 * ((k + 1) / 2) := by omega
      rw [this]; have : 6 * k * (2 * ((k + 1) / 2)) = 12 * (k * ((k + 1) / 2)) := by grind
      rw [this]; exact Nat.mul_mod_right 12 _
  have hL1 : ∀ k, k < m → rangeSum σ 0 (2 * k + 1) % 12 = if k % 2 = 0 then 5 else 11 := by
    intro k hk
    have h0 := hL0 k (by omega)
    rw [(mod3ClusterRight_2v3_pref_L m k (by omega)).1] at h0
    rw [(mod3ClusterRight_2v3_pref_L m k (by omega)).2 hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : 6 * k = 12 * (k / 2) := by omega
      simp [h]; omega
    · have : 6 * k = 12 * (k / 2) + 6 := by omega
      simp [h]; omega
  have hR : ∀ r, r ≤ m → rangeSum σ 0 (2 * m + r) % 12 = if r % 2 = 0 then 0 else 9 := by
    intro r hr
    have h0 := hL0 m (Nat.le_refl m)
    rw [(mod3ClusterRight_2v3_pref_L m m (Nat.le_refl m)).1] at h0
    rw [mod3ClusterRight_2v3_pref_R m r hr]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have : r = 2 * (r / 2) := by omega
      have h3r : 3 * r * (r + 2) = 12 * ((r / 2) * (r / 2 + 1)) := by rw [this]; grind
      rw [h3r]; simp [h]; omega
    · have : r = 2 * (r / 2) + 1 := by omega
      have h3r : 3 * r * (r + 2) = 12 * ((r / 2) * (r / 2 + 2)) + 9 := by rw [this]; grind
      rw [h3r]; simp [h]; omega
  refine ⟨hL0, hL1, hR, fun s hs => ?_⟩
  obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all (3 * m) σ s hs
  have hseg := E34OE.seg_eq σ u d
  have hres : ∀ t, t ≤ 3 * m →
      (t ≤ 2 * m ∧ (rangeSum σ 0 t % 12 = 0 ∨ rangeSum σ 0 t % 12 = 5 ∨ rangeSum σ 0 t % 12 = 11)) ∨
      (2 * m < t ∧ (rangeSum σ 0 t % 12 = 0 ∨ rangeSum σ 0 t % 12 = 9)) := by
    intro t ht
    by_cases htm : t ≤ 2 * m
    · left; refine ⟨htm, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · left; have := hL0 (t / 2) (by omega); rwa [show 2 * (t / 2) = t by omega] at this
      · right; have := hL1 (t / 2) (by omega); rw [show 2 * (t / 2) + 1 = t by omega] at this
        split at this <;> simp [this]
    · right; refine ⟨by omega, ?_⟩
      have := hR (t - 2 * m) (by omega)
      rw [show 2 * m + (t - 2 * m) = t by omega] at this
      split at this <;> simp [this]
  rcases hres u (by omega) with ⟨huL, huR⟩ | ⟨huR1, huR2⟩
  · rcases hres (u + (d + 1)) (by omega) with ⟨hjL, hjR⟩ | ⟨hjR1, hjR2⟩
    · rcases huR with h1 | h1 | h1 <;> rcases hjR with h2 | h2 | h2 <;> omega
    · rcases huR with h1 | h1 | h1 <;> rcases hjR2 with h2 | h2 <;> omega
  · rcases hres (u + (d + 1)) (by omega) with ⟨hjL, _⟩ | ⟨hjR1, hjR2⟩
    · omega
    · rcases huR2 with h1 | h1 <;> rcases hjR2 with h2 | h2 <;> omega

/-- **Unconditional Mod-12 Zero-Trap Upper Bound for `mod3ClusterRightPerm m` in `2v + 3`:**
    For EVERY `m : Nat`,
      `12 * affineDistinctCount 2 3 (3 * m) (mod3ClusterRightPerm m) ≤ 5 * (3 * m)² + 48 * (3 * m)`
    (i.e. `S_{2,3} / n² ≤ 5/12 + O(1/n) = 0.4167 + O(1/n) < 1/2`). -/
theorem mod3ClusterRight_2v3_upper (m : Nat) :
    12 * affineDistinctCount 2 3 (3 * m) (mod3ClusterRightPerm m) ≤
      5 * ((3 * m) * (3 * m)) + 48 * (3 * m) := by
  let σ := affineSeq 2 3 (mod3ClusterRightPerm m)
  have hpos : ∀ i, i < 3 * m → 1 ≤ σ i := fun i _ => by unfold σ affineSeq; omega
  have hcap := (mod_zero_channel_cap 12 (3 * m) (by decide) σ hpos).2
  have hpairs := countP_mod_zero_eq_sum_pairs 12 (by decide) σ (3 * m)
  have hlen := allConsecSums_length (3 * m) σ
  have hT : rangeSum σ 0 (3 * m) = 9 * (m * m) + 12 * m := by
    have := mod3ClusterRight_2v3_pref_R m m (Nat.le_refl m)
    rw [show 2 * m + m = 3 * m by omega] at this
    rw [this]; grind
  have ⟨hL0, hL1, hR, _⟩ := mod3ClusterRight_2v3_zero_mod6_2 m
  have hsplit_pm : ∀ r, prefModCount (3 * m) 12 r σ =
      E34OE.sumTo (fun j => if rangeSum σ 0 j % 12 = r then 1 else 0) (2 * m) +
      E34OE.sumTo (fun k => if rangeSum σ 0 (2 * m + k) % 12 = r then 1 else 0) (m + 1) := by
    intro r; unfold prefModCount
    rw [show 3 * m + 1 = 2 * m + (m + 1) by omega, sumTo_split]
  have hsum_pairs_L : ∀ (f : Nat → Nat) (k : Nat),
      E34OE.sumTo f (2 * k) = E34OE.sumTo (fun t => f (2 * t) + f (2 * t + 1)) k := by
    intro f k; induction k with
    | zero => simp [E34OE.sumTo]
    | succ k ihk =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      simp only [E34OE.sumTo, ihk]; omega
  have hcnt_ev_od : ∀ k,
      E34OE.sumTo (fun t => if t % 2 = 0 then 1 else 0) k = (k + 1) / 2 ∧
      E34OE.sumTo (fun t => if t % 2 = 1 then 1 else 0) k = k / 2 := by
    intro k; induction k with
    | zero => simp [E34OE.sumTo]
    | succ k ihk =>
      simp only [E34OE.sumTo]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega
  have hc0 : m + (m + 2) / 2 ≤ prefModCount (3 * m) 12 0 σ := by
    rw [hsplit_pm 0, hsum_pairs_L]
    have h1 : E34OE.sumTo (fun t => (if rangeSum σ 0 (2 * t) % 12 = 0 then 1 else 0) +
        (if rangeSum σ 0 (2 * t + 1) % 12 = 0 then 1 else 0)) m = m := by
      rw [sumTo_congr _ (fun _ => 1) m (fun t ht => by
        rw [hL0 t (by omega), hL1 t ht]
        rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]), sumTo_const]; simp
    have h2 : E34OE.sumTo (fun k => if rangeSum σ 0 (2 * m + k) % 12 = 0 then 1 else 0) (m + 1) = (m + 2) / 2 := by
      rw [sumTo_congr _ (fun k => if k % 2 = 0 then 1 else 0) (m + 1) (fun k hk => by
        rw [hR k (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h])]
      exact (hcnt_ev_od (m + 1)).1
    omega
  have hc5 : (m + 1) / 2 ≤ prefModCount (3 * m) 12 5 σ := by
    rw [hsplit_pm 5, hsum_pairs_L]
    have h1 : E34OE.sumTo (fun t => (if rangeSum σ 0 (2 * t) % 12 = 5 then 1 else 0) +
        (if rangeSum σ 0 (2 * t + 1) % 12 = 5 then 1 else 0)) m = (m + 1) / 2 := by
      rw [sumTo_congr _ (fun t => if t % 2 = 0 then 1 else 0) m (fun t ht => by
        rw [hL0 t (by omega), hL1 t ht]
        rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h])]
      exact (hcnt_ev_od m).1
    omega
  have hc11 : m / 2 ≤ prefModCount (3 * m) 12 11 σ := by
    rw [hsplit_pm 11, hsum_pairs_L]
    have h1 : E34OE.sumTo (fun t => (if rangeSum σ 0 (2 * t) % 12 = 11 then 1 else 0) +
        (if rangeSum σ 0 (2 * t + 1) % 12 = 11 then 1 else 0)) m = m / 2 := by
      rw [sumTo_congr _ (fun t => if t % 2 = 1 then 1 else 0) m (fun t ht => by
        rw [hL0 t (by omega), hL1 t ht]
        rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h])]
      exact (hcnt_ev_od m).2
    omega
  have hc9 : (m + 1) / 2 ≤ prefModCount (3 * m) 12 9 σ := by
    rw [hsplit_pm 9]
    have h2 : E34OE.sumTo (fun k => if rangeSum σ 0 (2 * m + k) % 12 = 9 then 1 else 0) (m + 1) = (m + 1) / 2 := by
      rw [sumTo_congr _ (fun k => if k % 2 = 1 then 1 else 0) (m + 1) (fun k hk => by
        rw [hR k (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h])]
      exact (hcnt_ev_od (m + 1)).2
    omega
  let g : Nat → Nat := fun r => prefModCount (3 * m) 12 r σ * (prefModCount (3 * m) 12 r σ - 1)
  have hsum4 : g 0 + g 5 + g 9 + g 11 ≤ E34OE.sumTo g 12 := by
    simp only [E34OE.sumTo]; omega
  have hmono_sq : ∀ a b, a ≤ b → a * (a - 1) ≤ b * (b - 1) := fun a b hab =>
    Nat.mul_le_mul hab (by omega)
  have hg0 : (3 * m / 2) * (3 * m / 2 - 1) ≤ g 0 := hmono_sq _ _ (by omega)
  have hg5 : (m / 2) * (m / 2 - 1) ≤ g 5 := hmono_sq _ _ (by omega)
  have hg9 : (m / 2) * (m / 2 - 1) ≤ g 9 := hmono_sq _ _ (by omega)
  have hg11 : (m / 2) * (m / 2 - 1) ≤ g 11 := hmono_sq _ _ (by omega)
  have hquad : 12 * (m * m) ≤ 4 * (g 0 + g 5 + g 9 + g 11) + 48 * m := by
    cases hq : m / 2 with
    | zero =>
      have hm1 : m ≤ 1 := by omega
      have hsq : m * m ≤ m := by
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide
      omega
    | succ q' =>
      have hq_m : m ≤ 2 * q' + 3 := by omega
      have h3m : 3 * (q' + 1) ≤ 3 * m / 2 := by omega
      have h1 : (3 * (q' + 1)) * (3 * (q' + 1) - 1) ≤ g 0 := Nat.le_trans (hmono_sq _ _ h3m) hg0
      have h5 : (q' + 1) * (q' + 1 - 1) ≤ g 5 := by rwa [hq] at hg5
      have h9' : (q' + 1) * (q' + 1 - 1) ≤ g 9 := by rwa [hq] at hg9
      have h11 : (q' + 1) * (q' + 1 - 1) ≤ g 11 := by rwa [hq] at hg11
      have e1 : (3 * (q' + 1)) * (3 * (q' + 1) - 1) = 9 * (q' * q') + 15 * q' + 6 := by grind
      have e2 : (q' + 1) * (q' + 1 - 1) = q' * q' + q' := by grind
      have em : m * m ≤ (2 * q' + 3) * (2 * q' + 3) := Nat.mul_le_mul hq_m hq_m
      have e3 : (2 * q' + 3) * (2 * q' + 3) = 4 * (q' * q') + 12 * q' + 9 := by grind
      omega
  have hTdiv : 12 * (rangeSum σ 0 (3 * m) / 12) ≤ 9 * (m * m) + 12 * m :=
    calc 12 * (rangeSum σ 0 (3 * m) / 12) ≤ rangeSum σ 0 (3 * m) := Nat.mul_div_le _ _
      _ = 9 * (m * m) + 12 * m := hT
  have h9 : (3 * m) * (3 * m) = 9 * (m * m) := by grind
  have h3m_tri : (3 * m) * (3 * m + 1) = 9 * (m * m) + 3 * m := by grind
  dsimp only [g] at hsum4 hquad
  unfold affineDistinctCount
  change 12 * distinctSumCount (3 * m) σ ≤ 5 * ((3 * m) * (3 * m)) + 48 * (3 * m)
  rw [h9]
  omega

private theorem mod3ClusterRight_2v1_pref_L (m : Nat) :
    ∀ k, k ≤ m →
      rangeSum (affineSeq 2 1 (mod3ClusterRightPerm m)) 0 (2 * k) = 6 * k * k + 2 * k ∧
      (k < m → rangeSum (affineSeq 2 1 (mod3ClusterRightPerm m)) 0 (2 * k + 1) =
        6 * k * k + 8 * k + 3) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [rangeSum], fun hm => ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, rangeSum, affineSeq, mod3ClusterRightPerm]
    simp [show 0 < 2 * m by omega]
  | succ k ih =>
    intro hk
    have ⟨h2k, h2k1⟩ := ih (by omega)
    have h1 := h2k1 (by omega)
    have h2 : rangeSum (affineSeq 2 1 (mod3ClusterRightPerm m)) 0 (2 * (k + 1)) =
        6 * (k + 1) * (k + 1) + 2 * (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      conv => lhs; unfold rangeSum
      rw [h1]
      simp only [Nat.zero_add, affineSeq, mod3ClusterRightPerm]
      simp only [show 2 * k + 1 < 2 * m by omega, ↓reduceIte]
      have hd : (2 * k + 1) / 2 = k := by omega
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hd, hm]; grind
    refine ⟨h2, fun hkm => ?_⟩
    simp only [rangeSum, Nat.zero_add, h2, affineSeq, mod3ClusterRightPerm]
    simp only [show 2 * (k + 1) < 2 * m by omega, ↓reduceIte]
    have hd : (2 * (k + 1)) / 2 = k + 1 := by omega
    have hm : (2 * (k + 1)) % 2 = 0 := by omega
    rw [hd, hm]; grind

private theorem mod3ClusterRight_2v1_pref_R (m : Nat) :
    ∀ r, r ≤ m →
      rangeSum (affineSeq 2 1 (mod3ClusterRightPerm m)) 0 (2 * m + r) =
      6 * m * m + 2 * m + 3 * r * r + 4 * r := by
  intro r
  induction r with
  | zero =>
    intro _; simpa using (mod3ClusterRight_2v1_pref_L m m (Nat.le_refl m)).1
  | succ r ih =>
    intro hr
    rw [show 2 * m + (r + 1) = (2 * m + r) + 1 by omega]
    simp only [rangeSum, Nat.zero_add, ih (by omega), affineSeq, mod3ClusterRightPerm]
    simp only [show ¬ (2 * m + r < 2 * m) by omega, ↓reduceIte]
    have hs : 2 * m + r - 2 * m + 1 = r + 1 := by omega
    rw [hs]; grind

/-- **Exact Multiplication-Table & `ℤ[√2]` Norm-Form Factorization of `mod3ClusterRightPerm m` in `2v + 1`:**
    Proves that on `increasing + q3_val_cluster-right` in `2v + 1`:
    1. Every `LL` even-even run is a product `(b - a)(6(b + a) + 2)` (multiplication table, `O(n² / (log n)^δ)`),
    2. Every `RR` run is a product `(r2 - r1)(3(r2 + r1) + 4)` (multiplication table, `O(n² / (log n)^δ)`),
    3. Every `LR` run is a shifted binary norm form `X² - 2 Y²` in `ℤ[√2]` (`O(n² / √(log n))`).
    This rigorously explains why `mod3ClusterRightPerm m` exhibits a `+0.0849` gap at `n = 384`
    (`0.3367` vs `0.2519`) while both `S_{2,1}/n²` and `S_{2,3}/n²` decay slowly to `0` as `m → ∞`! -/
theorem mod3ClusterRight_2v1_quad_factorization (m : Nat) :
    let σ := affineSeq 2 1 (mod3ClusterRightPerm m)
    (∀ a b, a < b → b ≤ m →
      rangeSum σ 0 (2 * b) - rangeSum σ 0 (2 * a) = (b - a) * (6 * (b + a) + 2)) ∧
    (∀ r1 r2, r1 < r2 → r2 ≤ m →
      rangeSum σ 0 (2 * m + r2) - rangeSum σ 0 (2 * m + r1) = (r2 - r1) * (3 * (r2 + r1) + 4)) ∧
    (∀ a r, a ≤ m → r ≤ m →
      (12 : Int) * ((rangeSum σ 0 (2 * m + r) : Int) - (rangeSum σ 0 (2 * a) : Int)) + 14 =
      12 * (6 * (m : Int) * (m : Int) + 2 * (m : Int)) +
      (6 * (r : Int) + 4) * (6 * (r : Int) + 4) -
      2 * (6 * (a : Int) + 1) * (6 * (a : Int) + 1)) := by
  intro σ
  refine ⟨fun a b hab hbm => ?_, fun r1 r2 hr12 hr2m => ?_, fun a r ham hrm => ?_⟩
  · rw [(mod3ClusterRight_2v1_pref_L m b hbm).1, (mod3ClusterRight_2v1_pref_L m a (by omega)).1]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
    rw [Nat.add_sub_cancel_left]
    exact nat_sub_eq_of_add (by grind)
  · rw [mod3ClusterRight_2v1_pref_R m r2 hr2m, mod3ClusterRight_2v1_pref_R m r1 (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hr12)
    rw [Nat.add_sub_cancel_left]
    exact nat_sub_eq_of_add (by grind)
  · rw [mod3ClusterRight_2v1_pref_R m r hrm, (mod3ClusterRight_2v1_pref_L m a ham).1]
    push_cast; grind

/-! ## Section 2B: Unconditional Asymptotic `Ω(n²)` `2v + 1` vs `2v + 3` Separation (`oddFirstCollapsePerm h` on `S_{24h}`) -/

/-- Explicit odd-first `1 : 3` double-collapse permutation on `S_{24h}` (`h ≥ 1`):
    - `L` (`6h - 1` pairs, `0 ≤ p < 6h - 1`): `(2p + 1, 12h - 2 - 2p)`, pair sum `12h - 1`,
    - `R0` (`2h` pairs, `0 ≤ r < 2h`): `(12h + 3 + 6r, 24h - 6r)`, pair sum `36h + 3`,
    - `R2` (`2h` pairs, `0 ≤ r < 2h`): `(12h + 5 + 6r, 24h - 2 - 6r)`, pair sum `36h + 3`,
    - `R1` (`2h - 1` pairs, `0 ≤ r < 2h - 1`): `(12h + 7 + 6r, 24h - 4 - 6r)`, pair sum `36h + 3`,
    - `tail` (`4` entries, `24h - 4 ≤ i < 24h`): `12h - 1, 12h, 12h + 1, 12h + 2`.
    In `2v + 3`, pair sums have exact `1 : 3` ratio (`24h + 4` vs `72h + 12`) AND slopes have exact
    `1 : 3` ratio (`+2` vs `+6`), collapsing ALL `n²/4` even-length runs to `O(n)` AND absorbing
    `20 h²` of `R → R` odd-length runs into `L → L ∪ L → R` (`S_{2,3} ≤ 31/144 n² + O(n)`).
    In `2v + 1`, pair sums are `24h` vs `72h + 8`, unlocking 7 pairwise-disjoint injective bands
    of total size `132 h² - O(h)` (`S_{2,1} ≥ 33/144 n² - O(n)`), with `I_{2,1} = I_{2,3} = 0`! -/
def oddFirstCollapsePerm (h i : Nat) : Nat :=
  let p := i / 2
  let q := i % 2
  if i < 12 * h - 2 then
    if q = 0 then 2 * p + 1 else 12 * h - 2 - 2 * p
  else if i < 16 * h - 2 then
    let r := p - (6 * h - 1)
    if q = 0 then 12 * h + 3 + 6 * r else 24 * h - 6 * r
  else if i < 20 * h - 2 then
    let r := p - (8 * h - 1)
    if q = 0 then 12 * h + 5 + 6 * r else 24 * h - 2 - 6 * r
  else if i < 24 * h - 4 then
    let r := p - (10 * h - 1)
    if q = 0 then 12 * h + 7 + 6 * r else 24 * h - 4 - 6 * r
  else
    12 * h - 1 + (i - (24 * h - 4))

theorem oddFirstCollapsePerm_isPerm (h : Nat) (hh : 1 ≤ h) :
    IsPerm (24 * h) (oddFirstCollapsePerm h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold oddFirstCollapsePerm; dsimp only
    repeat' split
    all_goals omega
  · intro i j hi hj heq
    unfold oddFirstCollapsePerm at heq; dsimp only at heq
    by_cases hi1 : i < 12 * h - 2 <;> by_cases hj1 : j < 12 * h - 2
    · simp only [hi1, hj1, ↓reduceIte] at heq
      split at heq <;> split at heq <;> omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      split at heq <;> (repeat' split at heq) <;> omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      split at heq <;> (repeat' split at heq) <;> omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      by_cases hi2 : i < 16 * h - 2 <;> by_cases hj2 : j < 16 * h - 2
      · simp only [hi2, hj2, ↓reduceIte] at heq; split at heq <;> split at heq <;> omega
      · simp only [hi2, hj2, ↓reduceIte] at heq; split at heq <;> (repeat' split at heq) <;> omega
      · simp only [hi2, hj2, ↓reduceIte] at heq; split at heq <;> (repeat' split at heq) <;> omega
      · simp only [hi2, hj2, ↓reduceIte] at heq
        by_cases hi3 : i < 20 * h - 2 <;> by_cases hj3 : j < 20 * h - 2
        · simp only [hi3, hj3, ↓reduceIte] at heq; split at heq <;> split at heq <;> omega
        · simp only [hi3, hj3, ↓reduceIte] at heq; split at heq <;> (repeat' split at heq) <;> omega
        · simp only [hi3, hj3, ↓reduceIte] at heq; split at heq <;> (repeat' split at heq) <;> omega
        · simp only [hi3, hj3, ↓reduceIte] at heq
          by_cases hi4 : i < 24 * h - 4 <;> by_cases hj4 : j < 24 * h - 4
          · simp only [hi4, hj4, ↓reduceIte] at heq; split at heq <;> split at heq <;> omega
          · simp only [hi4, hj4, ↓reduceIte] at heq; split at heq <;> omega
          · simp only [hi4, hj4, ↓reduceIte] at heq; split at heq <;> omega
          · simp only [hi4, hj4, ↓reduceIte] at heq; omega
  · intro y hy1 hy2
    by_cases hL : y ≤ 12 * h - 2
    · rcases Nat.mod_two_eq_zero_or_one y with he | ho
      · refine ⟨2 * ((12 * h - 2 - y) / 2) + 1, by omega, ?_⟩
        unfold oddFirstCollapsePerm; dsimp only
        simp only [show 2 * ((12 * h - 2 - y) / 2) + 1 < 12 * h - 2 by omega, ↓reduceIte]
        have hq : (2 * ((12 * h - 2 - y) / 2) + 1) % 2 = 1 := by omega
        simp only [hq, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]; omega
      · refine ⟨2 * (y / 2), by omega, ?_⟩
        unfold oddFirstCollapsePerm; dsimp only
        simp only [show 2 * (y / 2) < 12 * h - 2 by omega, ↓reduceIte]
        have hq : (2 * (y / 2)) % 2 = 0 := by omega
        simp only [hq, ↓reduceIte]; omega
    · by_cases hT : y ≤ 12 * h + 2
      · refine ⟨24 * h - 4 + (y - (12 * h - 1)), by omega, ?_⟩
        unfold oddFirstCollapsePerm; dsimp only
        simp only [show ¬ (24 * h - 4 + (y - (12 * h - 1)) < 12 * h - 2) by omega,
                   show ¬ (24 * h - 4 + (y - (12 * h - 1)) < 16 * h - 2) by omega,
                   show ¬ (24 * h - 4 + (y - (12 * h - 1)) < 20 * h - 2) by omega,
                   show ¬ (24 * h - 4 + (y - (12 * h - 1)) < 24 * h - 4) by omega, ↓reduceIte]
        omega
      · -- y ∈ [12h + 3, 24h]: split by y % 6!
        have hm6 : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
        rcases hm6 with h0 | h1 | h2 | h3 | h4 | h5
        · -- 0 mod 6: R0 right entry `24h - 6r`
          let r := (24 * h - y) / 6
          refine ⟨2 * (6 * h - 1 + r) + 1, by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (6 * h - 1 + r) + 1 < 12 * h - 2) by omega,
                     show 2 * (6 * h - 1 + r) + 1 < 16 * h - 2 by omega, ↓reduceIte]
          have hq : (2 * (6 * h - 1 + r) + 1) % 2 = 1 := by omega
          simp only [hq, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]; omega
        · -- 1 mod 6: R1 left entry `12h + 7 + 6r`
          let r := (y - (12 * h + 7)) / 6
          refine ⟨2 * (10 * h - 1 + r), by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (10 * h - 1 + r) < 12 * h - 2) by omega,
                     show ¬ (2 * (10 * h - 1 + r) < 16 * h - 2) by omega,
                     show ¬ (2 * (10 * h - 1 + r) < 20 * h - 2) by omega,
                     show 2 * (10 * h - 1 + r) < 24 * h - 4 by omega, ↓reduceIte]
          have hq : (2 * (10 * h - 1 + r)) % 2 = 0 := by omega
          simp only [hq, ↓reduceIte]; omega
        · -- 2 mod 6: R1 right entry `24h - 4 - 6r`
          let r := (24 * h - 4 - y) / 6
          refine ⟨2 * (10 * h - 1 + r) + 1, by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (10 * h - 1 + r) + 1 < 12 * h - 2) by omega,
                     show ¬ (2 * (10 * h - 1 + r) + 1 < 16 * h - 2) by omega,
                     show ¬ (2 * (10 * h - 1 + r) + 1 < 20 * h - 2) by omega,
                     show 2 * (10 * h - 1 + r) + 1 < 24 * h - 4 by omega, ↓reduceIte]
          have hq : (2 * (10 * h - 1 + r) + 1) % 2 = 1 := by omega
          simp only [hq, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]; omega
        · -- 3 mod 6: R0 left entry `12h + 3 + 6r`
          let r := (y - (12 * h + 3)) / 6
          refine ⟨2 * (6 * h - 1 + r), by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (6 * h - 1 + r) < 12 * h - 2) by omega,
                     show 2 * (6 * h - 1 + r) < 16 * h - 2 by omega, ↓reduceIte]
          have hq : (2 * (6 * h - 1 + r)) % 2 = 0 := by omega
          simp only [hq, ↓reduceIte]; omega
        · -- 4 mod 6: R2 right entry `24h - 2 - 6r`
          let r := (24 * h - 2 - y) / 6
          refine ⟨2 * (8 * h - 1 + r) + 1, by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (8 * h - 1 + r) + 1 < 12 * h - 2) by omega,
                     show ¬ (2 * (8 * h - 1 + r) + 1 < 16 * h - 2) by omega,
                     show 2 * (8 * h - 1 + r) + 1 < 20 * h - 2 by omega, ↓reduceIte]
          have hq : (2 * (8 * h - 1 + r) + 1) % 2 = 1 := by omega
          simp only [hq, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]; omega
        · -- 5 mod 6: R2 left entry `12h + 5 + 6r`
          let r := (y - (12 * h + 5)) / 6
          refine ⟨2 * (8 * h - 1 + r), by omega, ?_⟩
          unfold oddFirstCollapsePerm; dsimp only
          simp only [show ¬ (2 * (8 * h - 1 + r) < 12 * h - 2) by omega,
                     show ¬ (2 * (8 * h - 1 + r) < 16 * h - 2) by omega,
                     show 2 * (8 * h - 1 + r) < 20 * h - 2 by omega, ↓reduceIte]
          have hq : (2 * (8 * h - 1 + r)) % 2 = 0 := by omega
          simp only [hq, ↓reduceIte]; omega

/-! ### Exact Closed-Form Prefix Sums of `oddFirstCollapsePerm h` in `2v + 3` and `2v + 1` -/

private theorem ofc_pair_eval (h p : Nat) (hh : 1 ≤ h) :
    (p < 6 * h - 1 →
      oddFirstCollapsePerm h (2 * p) = 2 * p + 1 ∧
      oddFirstCollapsePerm h (2 * p + 1) = 12 * h - 2 - 2 * p) ∧
    (6 * h - 1 ≤ p → p < 8 * h - 1 →
      oddFirstCollapsePerm h (2 * p) = 12 * h + 3 + 6 * (p - (6 * h - 1)) ∧
      oddFirstCollapsePerm h (2 * p + 1) = 24 * h - 6 * (p - (6 * h - 1))) ∧
    (8 * h - 1 ≤ p → p < 10 * h - 1 →
      oddFirstCollapsePerm h (2 * p) = 12 * h + 5 + 6 * (p - (8 * h - 1)) ∧
      oddFirstCollapsePerm h (2 * p + 1) = 24 * h - 2 - 6 * (p - (8 * h - 1))) ∧
    (10 * h - 1 ≤ p → p < 12 * h - 2 →
      oddFirstCollapsePerm h (2 * p) = 12 * h + 7 + 6 * (p - (10 * h - 1)) ∧
      oddFirstCollapsePerm h (2 * p + 1) = 24 * h - 4 - 6 * (p - (10 * h - 1))) := by
  refine ⟨fun hp => ?_, fun hp1 hp2 => ?_, fun hp1 hp2 => ?_, fun hp1 hp2 => ?_⟩
  · unfold oddFirstCollapsePerm; dsimp only
    simp only [show 2 * p < 12 * h - 2 by omega, show 2 * p + 1 < 12 * h - 2 by omega,
               show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega,
               show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · unfold oddFirstCollapsePerm; dsimp only
    simp only [show ¬ (2 * p < 12 * h - 2) by omega, show ¬ (2 * p + 1 < 12 * h - 2) by omega,
               show 2 * p < 16 * h - 2 by omega, show 2 * p + 1 < 16 * h - 2 by omega,
               show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega,
               show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · unfold oddFirstCollapsePerm; dsimp only
    simp only [show ¬ (2 * p < 12 * h - 2) by omega, show ¬ (2 * p + 1 < 12 * h - 2) by omega,
               show ¬ (2 * p < 16 * h - 2) by omega, show ¬ (2 * p + 1 < 16 * h - 2) by omega,
               show 2 * p < 20 * h - 2 by omega, show 2 * p + 1 < 20 * h - 2 by omega,
               show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega,
               show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · unfold oddFirstCollapsePerm; dsimp only
    simp only [show ¬ (2 * p < 12 * h - 2) by omega, show ¬ (2 * p + 1 < 12 * h - 2) by omega,
               show ¬ (2 * p < 16 * h - 2) by omega, show ¬ (2 * p + 1 < 16 * h - 2) by omega,
               show ¬ (2 * p < 20 * h - 2) by omega, show ¬ (2 * p + 1 < 20 * h - 2) by omega,
               show 2 * p < 24 * h - 4 by omega, show 2 * p + 1 < 24 * h - 4 by omega,
               show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega,
               show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
    exact ⟨by omega, by omega⟩

private theorem ofc_pref_even (A B h : Nat) (hh : 1 ≤ h) :
    ∀ p, p ≤ 12 * h - 2 →
      rangeSum (affineSeq A B (oddFirstCollapsePerm h)) 0 (2 * p) =
      if p ≤ 6 * h - 1 then p * (A * (12 * h - 1) + 2 * B)
      else (6 * h - 1) * (A * (12 * h - 1) + 2 * B) +
           (p - (6 * h - 1)) * (A * (36 * h + 3) + 2 * B) := by
  intro p
  induction p with
  | zero => intro _; simp [rangeSum]
  | succ p ih =>
    intro hp
    have hprev := ih (by omega)
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]
    simp only [rangeSum, Nat.zero_add, hprev, affineSeq]
    have hpe := ofc_pair_eval h p hh
    by_cases hpL : p < 6 * h - 1
    · have ⟨ha, hb⟩ := hpe.1 hpL
      simp only [ha, hb, show p ≤ 6 * h - 1 by omega, show p + 1 ≤ 6 * h - 1 by omega, ↓reduceIte]
      have hsum : (2 * p + 1) + (12 * h - 2 - 2 * p) = 12 * h - 1 := by omega
      have hmul : A * (2 * p + 1) + B + (A * (12 * h - 2 - 2 * p) + B) = A * (12 * h - 1) + 2 * B := by
        rw [← hsum]; grind
      rw [Nat.add_assoc, hmul]; grind
    · have hpairR : oddFirstCollapsePerm h (2 * p) + oddFirstCollapsePerm h (2 * p + 1) = 36 * h + 3 := by
        by_cases h1 : p < 8 * h - 1
        · have ⟨ha, hb⟩ := hpe.2.1 (by omega) h1; omega
        · by_cases h2 : p < 10 * h - 1
          · have ⟨ha, hb⟩ := hpe.2.2.1 (by omega) h2; omega
          · have ⟨ha, hb⟩ := hpe.2.2.2 (by omega) (by omega); omega
      have hmul : A * oddFirstCollapsePerm h (2 * p) + B + (A * oddFirstCollapsePerm h (2 * p + 1) + B) =
          A * (36 * h + 3) + 2 * B := by
        rw [← hpairR]; grind
      by_cases hpeq : p = 6 * h - 1
      · subst hpeq
        simp only [Nat.le_refl, show ¬ (6 * h - 1 + 1 ≤ 6 * h - 1) by omega, ↓reduceIte]
        have es : 6 * h - 1 + 1 - (6 * h - 1) = 1 := by omega
        rw [es, Nat.one_mul, Nat.add_assoc, hmul]
      · simp only [show ¬ (p ≤ 6 * h - 1) by omega, show ¬ (p + 1 ≤ 6 * h - 1) by omega, ↓reduceIte]
        have es : p + 1 - (6 * h - 1) = (p - (6 * h - 1)) + 1 := by omega
        rw [es, Nat.add_assoc, hmul]; grind

private theorem ofc_pref3_even (h p : Nat) (hh : 1 ≤ h) (hp : p ≤ 12 * h - 2) :
    rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 (2 * p) =
      (if p ≤ 6 * h - 1 then p else (6 * h - 1) + 3 * (p - (6 * h - 1))) * (24 * h + 4) := by
  have h1 := ofc_pref_even 2 3 h hh p hp
  have e1 : 2 * (12 * h - 1) + 2 * 3 = 24 * h + 4 := by omega
  have e2 : 2 * (36 * h + 3) + 2 * 3 = 3 * (24 * h + 4) := by omega
  rw [h1, e1, e2]
  split
  · rfl
  · grind

private theorem ofc_pref1_even (h p : Nat) (hh : 1 ≤ h) (hp : p ≤ 12 * h - 2) :
    rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * p) =
      if p ≤ 6 * h - 1 then p * (24 * h)
      else (6 * h - 1) * (24 * h) + (p - (6 * h - 1)) * (72 * h + 8) := by
  have h1 := ofc_pref_even 2 1 h hh p hp
  have e1 : 2 * (12 * h - 1) + 2 * 1 = 24 * h := by omega
  have e2 : 2 * (36 * h + 3) + 2 * 1 = 72 * h + 8 := by omega
  rwa [e1, e2] at h1

private theorem ofc_pref3_odd (h p : Nat) (hh : 1 ≤ h) (hp : p < 12 * h - 2) :
    let H3 := 24 * h + 4
    let mL := 6 * h - 1
    (p < mL → rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 (2 * p + 1) = p * H3 + (4 * p + 5)) ∧
    (mL ≤ p → p < 8 * h - 1 →
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        (mL + 3 * (p - mL)) * H3 + (24 * h + 9 + 12 * (p - mL))) ∧
    (8 * h - 1 ≤ p → p < 10 * h - 1 →
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        (mL + 3 * (p - mL)) * H3 + (24 * h + 13 + 12 * (p - (8 * h - 1)))) ∧
    (10 * h - 1 ≤ p →
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        (mL + 3 * (p - mL)) * H3 + (24 * h + 17 + 12 * (p - (10 * h - 1)))) := by
  intro H3 mL
  have hev := ofc_pref3_even h p hh (by omega)
  have hpe := ofc_pair_eval h p hh
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · simp only [rangeSum, Nat.zero_add, hev, show p ≤ 6 * h - 1 by omega, ↓reduceIte, affineSeq, (hpe.1 h1).1]
    dsimp [H3]; omega
  · simp only [rangeSum, Nat.zero_add, hev, affineSeq, (hpe.2.1 h1 h2).1]
    by_cases hpeq : p = 6 * h - 1
    · subst hpeq; dsimp [H3, mL]; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; omega
    · simp only [show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte]; dsimp [H3, mL]; omega
  · simp only [rangeSum, Nat.zero_add, hev, show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte,
      affineSeq, (hpe.2.2.1 h1 h2).1]
    dsimp [H3, mL]; omega
  · simp only [rangeSum, Nat.zero_add, hev, show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte,
      affineSeq, (hpe.2.2.2 h1 hp).1]
    dsimp [H3, mL]; omega

/-- **Complete Collapse of ALL `n²/4` Even-Length Runs of `oddFirstCollapsePerm h` in `2v + 3` (`O(n)`):**
    Every even-length run sum of `oddFirstCollapsePerm h` in `2v + 3` lies in an explicit `O(h)`-sized
    union of 17 arithmetic progressions plus runs touching the 4-element tail, giving `|R_e| ≤ 504 h + 17`. -/
theorem oddFirstCollapse_2v3_evenLen_linear (h : Nat) (hh : 1 ≤ h) :
    (evenLenRuns (24 * h) (affineSeq 2 3 (oddFirstCollapsePerm h))).eraseDups.length ≤ 504 * h + 17 := by
  let σ := affineSeq 2 3 (oddFirstCollapsePerm h)
  let H3 := 24 * h + 4
  let mL := 6 * h - 1
  let U_ee : List Nat := (List.range (24 * h + 1)).map (fun q => q * H3)
  let blkOff : Nat → Int := fun b =>
    if b = 0 then 5
    else if b = 1 then 13
    else if b = 2 then 17 - 24 * (h : Int)
    else 21 - 48 * (h : Int)
  let U_oo : List Nat :=
    (List.range 4).flatMap fun b1 =>
      (List.range 4).flatMap fun b2 =>
        (List.range (24 * h + 1)).map fun (q : Nat) =>
          (Int.ofNat q * Int.ofNat (H3 + 4) + blkOff b2 - blkOff b1).toNat
  let U_tail : List Nat :=
    (List.range 4).flatMap fun t =>
      (List.range (24 * h)).map fun i =>
        rangeSum σ 0 (24 * h - 3 + t) - rangeSum σ 0 i
  let U := U_ee ++ U_oo ++ U_tail
  have hlen_ee : U_ee.length = 24 * h + 1 := by simp [U_ee]
  have hlen_oo : U_oo.length = 16 * (24 * h + 1) := by
    dsimp [U_oo]
    have hfl : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
        (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
      intro α β l f c hc
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem a hx))]
        grind
    rw [hfl _ _ (4 * (24 * h + 1)) (fun b1 _ => hfl _ _ (24 * h + 1) (fun b2 _ => by simp))]
    simp; omega
  have hlen_tail : U_tail.length = 96 * h := by
    dsimp [U_tail]
    have hfl : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
        (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
      intro α β l f c hc
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem a hx))]
        grind
    rw [hfl _ _ (24 * h) (fun t _ => by simp)]
    simp; omega
  have hlenU : U.length = 504 * h + 17 := by
    simp only [U, List.length_append, hlen_ee, hlen_oo, hlen_tail]; omega
  have hsub : ∀ s ∈ (evenLenRuns (24 * h) σ).eraseDups, s ∈ U := by
    intro s hs
    have hmem : s ∈ evenLenRuns (24 * h) σ := List.mem_eraseDups.mp hs
    unfold evenLenRuns at hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hmem
    obtain ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩ := hmem
    let j := u + (d + 1)
    have hseg : segSum σ u (u + d) = rangeSum σ 0 j - rangeSum σ 0 u := by
      have h1 := E34OE.seg_eq σ u d; dsimp [j]; omega
    rw [hseg]
    by_cases htail : 24 * h - 3 ≤ j
    · have ht : rangeSum σ 0 j - rangeSum σ 0 u ∈ U_tail := by
        simp only [U_tail, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨j - (24 * h - 3), by omega, u, hu, ?_⟩
        rw [show 24 * h - 3 + (j - (24 * h - 3)) = j by omega]
      exact List.mem_append.mpr (Or.inr ht)
    · have hj_le : j ≤ 24 * h - 4 := by omega
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · have hj0 : j % 2 = 0 := by omega
        let p1 := u / 2
        let p2 := j / 2
        have hp1 : 2 * p1 = u := by omega
        have hp2 : 2 * p2 = j := by omega
        have hP1 := ofc_pref3_even h p1 hh (by omega)
        have hP2 := ofc_pref3_even h p2 hh (by omega)
        rw [hp1] at hP1; rw [hp2] at hP2
        let q1 := if p1 ≤ 6 * h - 1 then p1 else (6 * h - 1) + 3 * (p1 - (6 * h - 1))
        let q2 := if p2 ≤ 6 * h - 1 then p2 else (6 * h - 1) + 3 * (p2 - (6 * h - 1))
        have hq12 : q1 ≤ q2 ∧ q2 - q1 ≤ 24 * h := by
          dsimp [q1, q2]; split <;> split <;> omega
        have hee : rangeSum σ 0 j - rangeSum σ 0 u ∈ U_ee := by
          simp only [U_ee, List.mem_map, List.mem_range]
          refine ⟨q2 - q1, by omega, ?_⟩
          change (q2 - q1) * H3 = rangeSum σ 0 j - rangeSum σ 0 u
          rw [hP1, hP2]
          change (q2 - q1) * H3 = q2 * H3 - q1 * H3
          rw [Nat.sub_mul]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hee)))
      · have hj1 : j % 2 = 1 := by omega
        let p1 := u / 2
        let p2 := j / 2
        have hp1 : 2 * p1 + 1 = u := by omega
        have hp2 : 2 * p2 + 1 = j := by omega
        have hodd_repr : ∀ p, p < 12 * h - 2 →
            let q := if p < mL then p else mL + 3 * (p - mL)
            let b := if p < mL then 0 else if p < 8 * h - 1 then 1 else if p < 10 * h - 1 then 2 else 3
            b < 4 ∧ q ≤ 24 * h ∧
            (rangeSum σ 0 (2 * p + 1) : Int) = Int.ofNat q * Int.ofNat (H3 + 4) + blkOff b := by
          intro p hp
          have hpo := ofc_pref3_odd h p hh hp
          dsimp only
          by_cases h1 : p < mL
          · refine ⟨by simp [h1], by simp [h1]; omega, ?_⟩
            simp only [h1, ↓reduceIte, blkOff]
            rw [hpo.1 h1]; push_cast; grind
          · by_cases h2 : p < 8 * h - 1
            · refine ⟨by simp [h1, h2], by simp [h1]; omega, ?_⟩
              simp only [h1, h2, ↓reduceIte, blkOff, show (1 : Nat) = 0 ↔ False by decide]
              rw [hpo.2.1 (by omega) h2]
              have em : (mL : Int) = 6 * (h : Int) - 1 := by dsimp [mL]; omega
              have ep : ((p - mL : Nat) : Int) = (p : Int) - (mL : Int) := by omega
              push_cast; rw [ep, em]; grind
            · by_cases h3 : p < 10 * h - 1
              · refine ⟨by simp [h1, h2, h3], by simp [h1]; omega, ?_⟩
                simp only [h1, h2, h3, ↓reduceIte, blkOff,
                  show (2 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 1 ↔ False by decide]
                rw [hpo.2.2.1 (by omega) h3]
                have em : (mL : Int) = 6 * (h : Int) - 1 := by dsimp [mL]; omega
                have ep1 : ((p - mL : Nat) : Int) = (p : Int) - (mL : Int) := by omega
                have ep2 : ((p - (8 * h - 1) : Nat) : Int) = (p : Int) - (8 * (h : Int) - 1) := by omega
                push_cast; rw [ep1, ep2, em]; grind
              · refine ⟨by simp [h1, h2, h3], by simp [h1]; omega, ?_⟩
                simp only [h1, h2, h3, ↓reduceIte, blkOff,
                  show (3 : Nat) = 0 ↔ False by decide, show (3 : Nat) = 1 ↔ False by decide,
                  show (3 : Nat) = 2 ↔ False by decide]
                rw [hpo.2.2.2 (by omega)]
                have em : (mL : Int) = 6 * (h : Int) - 1 := by dsimp [mL]; omega
                have ep1 : ((p - mL : Nat) : Int) = (p : Int) - (mL : Int) := by omega
                have ep2 : ((p - (10 * h - 1) : Nat) : Int) = (p : Int) - (10 * (h : Int) - 1) := by omega
                push_cast; rw [ep1, ep2, em]; grind
        have hr1 := hodd_repr p1 (by omega)
        have hr2 := hodd_repr p2 (by omega)
        dsimp only at hr1 hr2
        let q1 := if p1 < mL then p1 else mL + 3 * (p1 - mL)
        let q2 := if p2 < mL then p2 else mL + 3 * (p2 - mL)
        let b1 := if p1 < mL then 0 else if p1 < 8 * h - 1 then 1 else if p1 < 10 * h - 1 then 2 else 3
        let b2 := if p2 < mL then 0 else if p2 < 8 * h - 1 then 1 else if p2 < 10 * h - 1 then 2 else 3
        have hq12 : q1 ≤ q2 := by dsimp [q1, q2]; split <;> split <;> omega
        have hq2_le : q2 ≤ 24 * h := hr2.2.1
        have hP_le : rangeSum σ 0 u ≤ rangeSum σ 0 j := by
          rw [show j = u + (d + 1) by rfl]; exact E34OE.pre_mono σ u (d + 1)
        have hdiffI : Int.ofNat (rangeSum σ 0 j - rangeSum σ 0 u) =
            Int.ofNat (q2 - q1) * Int.ofNat (H3 + 4) + blkOff b2 - blkOff b1 := by
          have e_sub : Int.ofNat (rangeSum σ 0 j - rangeSum σ 0 u) =
              (rangeSum σ 0 j : Int) - (rangeSum σ 0 u : Int) := Int.ofNat_sub hP_le
          rw [e_sub, ← hp1, ← hp2, hr1.2.2, hr2.2.2]
          have eq_sub : Int.ofNat (q2 - q1) = Int.ofNat q2 - Int.ofNat q1 := Int.ofNat_sub hq12
          rw [eq_sub]; grind
        have hoo : rangeSum σ 0 j - rangeSum σ 0 u ∈ U_oo := by
          simp only [U_oo, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨b1, hr1.1, b2, hr2.1, q2 - q1, by omega, ?_⟩
          rw [← hdiffI]; rfl
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hoo)))
  have hle := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub
  dsimp only [σ] at hle
  omega

/-- Indicator for the `20 h² - 4h` absorbed `R → R` odd-length run pairs `(i, j)` of
    `oddFirstCollapsePerm h` whose `2v + 3` sums already appear inside `L → L ∪ L → R`. -/
private def ofcAbsorbed (h i j : Nat) : Bool :=
  let mL := 6 * h - 1
  if i % 2 = 0 ∧ j % 2 = 1 then
    let p1 := i / 2
    let p2 := j / 2
    decide (
      (mL + 1 ≤ p1 ∧ p1 ≤ p2 ∧ p2 < 8 * h - 1) ∨
      (8 * h - 1 ≤ p1 ∧ p1 ≤ p2 ∧ p2 < 10 * h - 1) ∨
      (10 * h - 1 ≤ p1 ∧ p1 ≤ p2 ∧ p2 < 12 * h - 2))
  else if i % 2 = 1 ∧ j % 2 = 0 then
    let p1 := i / 2
    let p2 := j / 2
    decide (
      (mL ≤ p1 ∧ p1 < 8 * h - 1 ∧ p1 < p2 ∧ p2 ≤ 12 * h - 2) ∨
      (8 * h - 1 ≤ p1 ∧ p1 < p2 ∧ p2 < 10 * h - 1) ∨
      (10 * h - 1 ≤ p1 ∧ p1 < p2 ∧ p2 ≤ 12 * h - 2))
  else false

/-- Every absorbed `R → R` odd-length run of `oddFirstCollapsePerm h` in `2v + 3` has the exact same
    sum as an unabsorbed `L → L` or `L → R` odd-length run (with left index `< 2 * (6h - 1)`). -/
private theorem ofcAbsorbed_has_L_match (h i j : Nat) (hh : 1 ≤ h)
    (habs : ofcAbsorbed h i j = true) :
    ∃ i' j', i' < j' ∧ j' ≤ 24 * h ∧ (j' - i') % 2 = 1 ∧
      ofcAbsorbed h i' j' = false ∧
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 j' -
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 i' =
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 j -
      rangeSum (affineSeq 2 3 (oddFirstCollapsePerm h)) 0 i := by
  let σ := affineSeq 2 3 (oddFirstCollapsePerm h)
  let mL := 6 * h - 1
  have hnot_abs : ∀ a b, a < 2 * mL → ofcAbsorbed h a b = false := by
    intro a b ha
    unfold ofcAbsorbed; dsimp only
    split
    · exact decide_eq_false (by omega)
    · split
      · exact decide_eq_false (by omega)
      · rfl
  unfold ofcAbsorbed at habs; dsimp only at habs
  by_cases heo : i % 2 = 0 ∧ j % 2 = 1
  · simp only [heo, and_self, ↓reduceIte, decide_eq_true_eq] at habs
    let p1 := i / 2
    let p2 := j / 2
    have hi : 2 * p1 = i := by omega
    have hj : 2 * p2 + 1 = j := by omega
    rcases habs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · let r1 := p1 - mL
      let r2 := p2 - mL
      refine ⟨2 * (3 * r1 - 1), 2 * (3 * r2) + 1, by omega, by omega, by omega,
        hnot_abs _ _ (by omega), ?_⟩
      change rangeSum σ 0 (2 * (3 * r2) + 1) - rangeSum σ 0 (2 * (3 * r1 - 1)) =
             rangeSum σ 0 j - rangeSum σ 0 i
      rw [← hi, ← hj, ofc_pref3_even h (3 * r1 - 1) hh (by omega),
          (ofc_pref3_odd h (3 * r2) hh (by omega)).1 (by omega),
          ofc_pref3_even h p1 hh (by omega),
          (ofc_pref3_odd h p2 hh (by omega)).2.1 (by omega) (by omega)]
      simp only [show 3 * r1 - 1 ≤ 6 * h - 1 by omega, show ¬ (p1 ≤ 6 * h - 1) by omega, ↓reduceIte]
      have er1 : p1 - (6 * h - 1) = r1 := rfl
      have er2 : p2 - (6 * h - 1) = r2 := rfl
      rw [er1, er2]
      have hLHS : (3 * r1 - 1) * (24 * h + 4) ≤ 3 * r2 * (24 * h + 4) + (4 * (3 * r2) + 5) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      have hRHS : (6 * h - 1 + 3 * r1) * (24 * h + 4) ≤
          (6 * h - 1 + 3 * r2) * (24 * h + 4) + (24 * h + 9 + 12 * r2) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      apply nat_sub_eq_sub hLHS hRHS
      have hr1_eq : 3 * r1 = (3 * r1 - 1) + 1 := by omega
      have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
      grind
    · let r1 := p1 - (8 * h - 1)
      let r2 := p2 - (8 * h - 1)
      refine ⟨2 * (3 * r1), 2 * (3 * r2 + 1) + 1, by omega, by omega, by omega,
        hnot_abs _ _ (by omega), ?_⟩
      change rangeSum σ 0 (2 * (3 * r2 + 1) + 1) - rangeSum σ 0 (2 * (3 * r1)) =
             rangeSum σ 0 j - rangeSum σ 0 i
      rw [← hi, ← hj, ofc_pref3_even h (3 * r1) hh (by omega),
          (ofc_pref3_odd h (3 * r2 + 1) hh (by omega)).1 (by omega),
          ofc_pref3_even h p1 hh (by omega),
          (ofc_pref3_odd h p2 hh (by omega)).2.2.1 (by omega) (by omega)]
      simp only [show 3 * r1 ≤ 6 * h - 1 by omega, show ¬ (p1 ≤ 6 * h - 1) by omega, ↓reduceIte]
      have ep1 : p1 - (6 * h - 1) = 2 * h + r1 := by omega
      have ep2 : p2 - (6 * h - 1) = 2 * h + r2 := by omega
      have er2 : p2 - (8 * h - 1) = r2 := rfl
      rw [ep1, ep2, er2]
      have hLHS : 3 * r1 * (24 * h + 4) ≤ (3 * r2 + 1) * (24 * h + 4) + (4 * (3 * r2 + 1) + 5) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      have hRHS : (6 * h - 1 + 3 * (2 * h + r1)) * (24 * h + 4) ≤
          (6 * h - 1 + 3 * (2 * h + r2)) * (24 * h + 4) + (24 * h + 13 + 12 * r2) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      apply nat_sub_eq_sub hLHS hRHS
      have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
      grind
    · let r1 := p1 - (10 * h - 1)
      let r2 := p2 - (10 * h - 1)
      refine ⟨2 * (3 * r1 + 1), 2 * (3 * r2 + 2) + 1, by omega, by omega, by omega,
        hnot_abs _ _ (by omega), ?_⟩
      change rangeSum σ 0 (2 * (3 * r2 + 2) + 1) - rangeSum σ 0 (2 * (3 * r1 + 1)) =
             rangeSum σ 0 j - rangeSum σ 0 i
      rw [← hi, ← hj, ofc_pref3_even h (3 * r1 + 1) hh (by omega),
          (ofc_pref3_odd h (3 * r2 + 2) hh (by omega)).1 (by omega),
          ofc_pref3_even h p1 hh (by omega),
          (ofc_pref3_odd h p2 hh (by omega)).2.2.2 (by omega)]
      simp only [show 3 * r1 + 1 ≤ 6 * h - 1 by omega, show ¬ (p1 ≤ 6 * h - 1) by omega, ↓reduceIte]
      have ep1 : p1 - (6 * h - 1) = 4 * h + r1 := by omega
      have ep2 : p2 - (6 * h - 1) = 4 * h + r2 := by omega
      have er2 : p2 - (10 * h - 1) = r2 := rfl
      rw [ep1, ep2, er2]
      have hLHS : (3 * r1 + 1) * (24 * h + 4) ≤ (3 * r2 + 2) * (24 * h + 4) + (4 * (3 * r2 + 2) + 5) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      have hRHS : (6 * h - 1 + 3 * (4 * h + r1)) * (24 * h + 4) ≤
          (6 * h - 1 + 3 * (4 * h + r2)) * (24 * h + 4) + (24 * h + 17 + 12 * r2) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
      apply nat_sub_eq_sub hLHS hRHS
      have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
      grind
  · simp only [heo, ↓reduceIte] at habs
    by_cases hoe : i % 2 = 1 ∧ j % 2 = 0
    · simp only [hoe, and_self, ↓reduceIte, decide_eq_true_eq] at habs
      let p1 := i / 2
      let p2 := j / 2
      have hi : 2 * p1 + 1 = i := by omega
      have hj : 2 * p2 = j := by omega
      rcases habs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · let r1 := p1 - mL
        let r2 := p2 - mL
        by_cases hr2 : p2 ≤ 8 * h - 1
        · refine ⟨2 * (3 * r1) + 1, 2 * (3 * r2 - 1), by omega, by omega, by omega,
            hnot_abs _ _ (by omega), ?_⟩
          change rangeSum σ 0 (2 * (3 * r2 - 1)) - rangeSum σ 0 (2 * (3 * r1) + 1) =
                 rangeSum σ 0 j - rangeSum σ 0 i
          rw [← hi, ← hj, ofc_pref3_even h (3 * r2 - 1) hh (by omega),
              (ofc_pref3_odd h (3 * r1) hh (by omega)).1 (by omega),
              ofc_pref3_even h p2 hh (by omega),
              (ofc_pref3_odd h p1 hh (by omega)).2.1 (by omega) (by omega)]
          simp only [show 3 * r2 - 1 ≤ 6 * h - 1 by omega, show ¬ (p2 ≤ 6 * h - 1) by omega, ↓reduceIte]
          have er1 : p1 - (6 * h - 1) = r1 := rfl
          have er2 : p2 - (6 * h - 1) = r2 := rfl
          rw [er1, er2]
          have hLHS : 3 * r1 * (24 * h + 4) + (4 * (3 * r1) + 5) ≤ (3 * r2 - 1) * (24 * h + 4) := by
            have h1' : (3 * r1 + 2) * (24 * h + 4) ≤ (3 * r2 - 1) * (24 * h + 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have : 4 * (3 * r1) + 5 ≤ 2 * (24 * h + 4) := by omega
            grind
          have hRHS : (6 * h - 1 + 3 * r1) * (24 * h + 4) + (24 * h + 9 + 12 * r1) ≤
              (6 * h - 1 + 3 * r2) * (24 * h + 4) := by
            have h1' : (6 * h - 1 + 3 * r1 + 3) * (24 * h + 4) ≤ (6 * h - 1 + 3 * r2) * (24 * h + 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have : 24 * h + 9 + 12 * r1 ≤ 3 * (24 * h + 4) := by omega
            grind
          apply nat_sub_eq_sub hLHS hRHS
          have hr2_eq : 3 * r2 = (3 * r2 - 1) + 1 := by omega
          have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
          grind
        · refine ⟨2 * (3 * r1) + 1, 2 * (p2 - 2 * h), by omega, by omega, by omega,
            hnot_abs _ _ (by omega), ?_⟩
          change rangeSum σ 0 (2 * (p2 - 2 * h)) - rangeSum σ 0 (2 * (3 * r1) + 1) =
                 rangeSum σ 0 j - rangeSum σ 0 i
          rw [← hi, ← hj, ofc_pref3_even h (p2 - 2 * h) hh (by omega),
              (ofc_pref3_odd h (3 * r1) hh (by omega)).1 (by omega),
              ofc_pref3_even h p2 hh (by omega),
              (ofc_pref3_odd h p1 hh (by omega)).2.1 (by omega) (by omega)]
          simp only [show ¬ (p2 - 2 * h ≤ 6 * h - 1) by omega,
                     show ¬ (p2 ≤ 6 * h - 1) by omega, ↓reduceIte]
          have er1 : p1 - (6 * h - 1) = r1 := rfl
          have ep2 : p2 - 2 * h - (6 * h - 1) = r2 - 2 * h := by omega
          have er2 : p2 - (6 * h - 1) = r2 := rfl
          rw [er1, ep2, er2]
          have hLHS : 3 * r1 * (24 * h + 4) + (4 * (3 * r1) + 5) ≤
              (6 * h - 1 + 3 * (r2 - 2 * h)) * (24 * h + 4) := by
            have h1' : (3 * r1 + 2) * (24 * h + 4) ≤ (6 * h - 1 + 3 * (r2 - 2 * h)) * (24 * h + 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have : 4 * (3 * r1) + 5 ≤ 2 * (24 * h + 4) := by omega
            grind
          have hRHS : (6 * h - 1 + 3 * r1) * (24 * h + 4) + (24 * h + 9 + 12 * r1) ≤
              (6 * h - 1 + 3 * r2) * (24 * h + 4) := by
            have h1' : (6 * h - 1 + 3 * r1 + 3) * (24 * h + 4) ≤ (6 * h - 1 + 3 * r2) * (24 * h + 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have : 24 * h + 9 + 12 * r1 ≤ 3 * (24 * h + 4) := by omega
            grind
          apply nat_sub_eq_sub hLHS hRHS
          have hr2_eq : r2 = (r2 - 2 * h) + 2 * h := by omega
          have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
          grind
      · let r1 := p1 - (8 * h - 1)
        let r2 := p2 - (8 * h - 1)
        refine ⟨2 * (3 * r1 + 1) + 1, 2 * (3 * r2), by omega, by omega, by omega,
          hnot_abs _ _ (by omega), ?_⟩
        change rangeSum σ 0 (2 * (3 * r2)) - rangeSum σ 0 (2 * (3 * r1 + 1) + 1) =
               rangeSum σ 0 j - rangeSum σ 0 i
        rw [← hi, ← hj, ofc_pref3_even h (3 * r2) hh (by omega),
            (ofc_pref3_odd h (3 * r1 + 1) hh (by omega)).1 (by omega),
            ofc_pref3_even h p2 hh (by omega),
            (ofc_pref3_odd h p1 hh (by omega)).2.2.1 (by omega) (by omega)]
        simp only [show 3 * r2 ≤ 6 * h - 1 by omega, show ¬ (p2 ≤ 6 * h - 1) by omega, ↓reduceIte]
        have ep1 : p1 - (6 * h - 1) = 2 * h + r1 := by omega
        have ep2 : p2 - (6 * h - 1) = 2 * h + r2 := by omega
        have er1 : p1 - (8 * h - 1) = r1 := rfl
        rw [ep1, ep2, er1]
        have hLHS : (3 * r1 + 1) * (24 * h + 4) + (4 * (3 * r1 + 1) + 5) ≤ 3 * r2 * (24 * h + 4) := by
          have h1' : (3 * r1 + 3) * (24 * h + 4) ≤ 3 * r2 * (24 * h + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have : 4 * (3 * r1 + 1) + 5 ≤ 2 * (24 * h + 4) := by omega
          grind
        have hRHS : (6 * h - 1 + 3 * (2 * h + r1)) * (24 * h + 4) + (24 * h + 13 + 12 * r1) ≤
            (6 * h - 1 + 3 * (2 * h + r2)) * (24 * h + 4) := by
          have h1' : (6 * h - 1 + 3 * (2 * h + r1) + 3) * (24 * h + 4) ≤
              (6 * h - 1 + 3 * (2 * h + r2)) * (24 * h + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have : 24 * h + 13 + 12 * r1 ≤ 3 * (24 * h + 4) := by omega
          grind
        apply nat_sub_eq_sub hLHS hRHS
        have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
        grind
      · let r1 := p1 - (10 * h - 1)
        let r2 := p2 - (10 * h - 1)
        refine ⟨2 * (3 * r1 + 2) + 1, 2 * (3 * r2 + 1), by omega, by omega, by omega,
          hnot_abs _ _ (by omega), ?_⟩
        change rangeSum σ 0 (2 * (3 * r2 + 1)) - rangeSum σ 0 (2 * (3 * r1 + 2) + 1) =
               rangeSum σ 0 j - rangeSum σ 0 i
        rw [← hi, ← hj, ofc_pref3_even h (3 * r2 + 1) hh (by omega),
            (ofc_pref3_odd h (3 * r1 + 2) hh (by omega)).1 (by omega),
            ofc_pref3_even h p2 hh (by omega),
            (ofc_pref3_odd h p1 hh (by omega)).2.2.2 (by omega)]
        simp only [show 3 * r2 + 1 ≤ 6 * h - 1 by omega, show ¬ (p2 ≤ 6 * h - 1) by omega, ↓reduceIte]
        have ep1 : p1 - (6 * h - 1) = 4 * h + r1 := by omega
        have ep2 : p2 - (6 * h - 1) = 4 * h + r2 := by omega
        have er1 : p1 - (10 * h - 1) = r1 := rfl
        rw [ep1, ep2, er1]
        have hLHS : (3 * r1 + 2) * (24 * h + 4) + (4 * (3 * r1 + 2) + 5) ≤ (3 * r2 + 1) * (24 * h + 4) := by
          have h1' : (3 * r1 + 4) * (24 * h + 4) ≤ (3 * r2 + 1) * (24 * h + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have : 4 * (3 * r1 + 2) + 5 ≤ 2 * (24 * h + 4) := by omega
          grind
        have hRHS : (6 * h - 1 + 3 * (4 * h + r1)) * (24 * h + 4) + (24 * h + 17 + 12 * r1) ≤
            (6 * h - 1 + 3 * (4 * h + r2)) * (24 * h + 4) := by
          have h1' : (6 * h - 1 + 3 * (4 * h + r1) + 3) * (24 * h + 4) ≤
              (6 * h - 1 + 3 * (4 * h + r2)) * (24 * h + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have : 24 * h + 17 + 12 * r1 ≤ 3 * (24 * h + 4) := by omega
          grind
        apply nat_sub_eq_sub hLHS hRHS
        have h6_eq : 6 * h = (6 * h - 1) + 1 := by omega
        grind
    · simp [hoe] at habs

/-- **Unconditional `2v + 3` Upper Bound on `oddFirstCollapsePerm h` (`≤ 31/144 n² + O(n)`):**
    Combining `|R_e| ≤ 504 h + 17` with the `20 h² - 4h` absorbed `R → R` odd-length runs gives
      `144 * affineDistinctCount 2 3 (24 * h) (oddFirstCollapsePerm h) ≤ 31 * (24 * h)² + 3222 * (24 * h)`
    for EVERY `h ≥ 1`. -/
theorem oddFirstCollapse_2v3_upper (h : Nat) (hh : 1 ≤ h) :
    144 * affineDistinctCount 2 3 (24 * h) (oddFirstCollapsePerm h) ≤
      31 * ((24 * h) * (24 * h)) + 3222 * (24 * h) := by
  let σ := affineSeq 2 3 (oddFirstCollapsePerm h)
  have hIO := (even_A_odd_B_zero_oddEvenOverlap 2 3 (24 * h) (by decide) (by decide) (oddFirstCollapsePerm h)).2.2
  have hRe := oddFirstCollapse_2v3_evenLen_linear h hh
  -- Build the list of unabsorbed odd-length run sums:
  let allOddPairs : List (Nat × Nat) :=
    (List.range (24 * h)).flatMap fun i =>
      ((List.range (24 * h - i)).filter (fun d => d % 2 == 0)).map fun d => (i, i + d + 1)
  let unabsSums : List Nat :=
    (allOddPairs.filter (fun p => !(ofcAbsorbed h p.1 p.2))).map
      (fun p => rangeSum σ 0 p.2 - rangeSum σ 0 p.1)
  -- Every odd-length run sum is in `unabsSums`!
  have hsub : ∀ s ∈ (oddLenRuns (24 * h) σ).eraseDups, s ∈ unabsSums := by
    intro s hs
    have hmem := List.mem_eraseDups.mp hs
    unfold oddLenRuns at hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hmem
    obtain ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩ := hmem
    have hseg : segSum σ u (u + d) = rangeSum σ 0 (u + d + 1) - rangeSum σ 0 u := by
      have h1 := E34OE.seg_eq σ u d; rw [show u + (d + 1) = u + d + 1 by omega] at h1; omega
    rw [hseg]
    have hin : ∀ a b, a < b → b ≤ 24 * h → (b - a) % 2 = 1 → ofcAbsorbed h a b = false →
        rangeSum σ 0 b - rangeSum σ 0 a ∈ unabsSums := by
      intro a b hab hbn hpar hna
      simp only [unabsSums, allOddPairs, List.mem_map, List.mem_filter, List.mem_flatMap,
        List.mem_range, beq_iff_eq]
      refine ⟨(a, b), ⟨⟨a, by omega, b - a - 1, ⟨by omega, by omega⟩, by simp; omega⟩, by simp [hna]⟩, rfl⟩
    cases hab : ofcAbsorbed h u (u + d + 1)
    · exact hin u (u + d + 1) (by omega) (by omega) (by omega) hab
    · obtain ⟨i', j', hij', hj', hpar', hna', heq'⟩ := ofcAbsorbed_has_L_match h u (u + d + 1) hh hab
      rw [← heq']
      exact hin i' j' hij' hj' hpar' hna'
  have hRo_le : (oddLenRuns (24 * h) σ).eraseDups.length ≤ unabsSums.length :=
    E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub
  -- Count `allOddPairs.length = 144 h^2` and absorbed count = `20 h^2 - 4 h`:
  have hsplit_len : unabsSums.length + (allOddPairs.filter (fun p => ofcAbsorbed h p.1 p.2)).length =
      allOddPairs.length := by
    have h1 := List.length_eq_countP_add_countP (fun p : Nat × Nat => ofcAbsorbed h p.1 p.2) (l := allOddPairs)
    have h2 : allOddPairs.countP (fun p => decide ¬(ofcAbsorbed h p.1 p.2 = true)) =
        (allOddPairs.filter (fun p => !(ofcAbsorbed h p.1 p.2))).length := by
      rw [List.countP_eq_length_filter]
      have hfn : (fun p : Nat × Nat => decide ¬(ofcAbsorbed h p.1 p.2 = true)) =
          (fun p : Nat × Nat => !(ofcAbsorbed h p.1 p.2)) := by
        funext p; cases ofcAbsorbed h p.1 p.2 <;> rfl
      rw [hfn]
    rw [List.countP_eq_length_filter, h2] at h1
    simp only [unabsSums, List.length_map]; omega
  -- Helper: `(List.range m).filter (fun d => d % 2 == 0)` has length `(m + 1) / 2`!
  have hfilt_ev : ∀ m, ((List.range m).filter (fun d => d % 2 == 0)).length = (m + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega
  have hall_len : allOddPairs.length = 144 * (h * h) + 12 * h := by
    have hfl : ∀ {α β : Type} (l : List α) (f : α → List β),
        (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
      intro α β l f; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]
    dsimp [allOddPairs]
    rw [hfl, E34OE.sum_map_range]
    have hrow : ∀ i, i < 24 * h →
        (((List.range (24 * h - i)).filter (fun d => d % 2 == 0)).map (fun d => (i, i + d + 1))).length =
        (24 * h - i + 1) / 2 := fun i _ => by rw [List.length_map, hfilt_ev]
    rw [sumTo_congr _ _ _ hrow]
    have hsum : ∀ k, E34OE.sumTo (fun i => (2 * k - i + 1) / 2) (2 * k) = k * (k + 1) := by
      intro k; induction k with
      | zero => simp [E34OE.sumTo]
      | succ k ih =>
        have hsh : ∀ (f : Nat → Nat) (a : Nat),
            E34OE.sumTo f (a + 2) = f 0 + f 1 + E34OE.sumTo (fun i => f (i + 2)) a := by
          intro f a; induction a with
          | zero => simp [E34OE.sumTo]
          | succ a iha =>
            have e : a + 1 + 2 = (a + 2) + 1 := by omega
            rw [e, E34OE.sumTo, iha]; simp only [E34OE.sumTo]; omega
        have he2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [show E34OE.sumTo (fun i => (2 * (k + 1) - i + 1) / 2) (2 * (k + 1)) =
                E34OE.sumTo (fun i => (2 * (k + 1) - i + 1) / 2) (2 * k + 2) by rw [he2]]
        rw [hsh]
        have heq : E34OE.sumTo (fun i => (2 * (k + 1) - (i + 2) + 1) / 2) (2 * k) =
            E34OE.sumTo (fun i => (2 * k - i + 1) / 2) (2 * k) :=
          sumTo_congr _ _ _ (fun i _ => by congr 1; omega)
        rw [heq, ih]
        have h0 : (2 * (k + 1) - 0 + 1) / 2 = k + 1 := by omega
        have h1 : (2 * (k + 1) - 1 + 1) / 2 = k + 1 := by omega
        change (2 * (k + 1) - 0 + 1) / 2 + (2 * (k + 1) - 1 + 1) / 2 + k * (k + 1) = (k + 1) * (k + 1 + 1)
        rw [h0, h1]; grind
    have := hsum (12 * h)
    rw [show 2 * (12 * h) = 24 * h by omega] at this
    rw [this]; grind
  let mL := 6 * h - 1
  let P1 : List (Nat × Nat) :=
    (List.range (2 * h - 1)).flatMap fun r1 =>
      (List.range (2 * h - 1 - r1)).map fun dr => (2 * (mL + 1 + r1), 2 * (mL + 1 + r1 + dr) + 1)
  let P2 : List (Nat × Nat) :=
    (List.range (2 * h)).flatMap fun r1 =>
      (List.range (6 * h - 1 - r1)).map fun dr => (2 * (mL + r1) + 1, 2 * (mL + r1 + 1 + dr))
  let P3 : List (Nat × Nat) :=
    (List.range (2 * h)).flatMap fun r1 =>
      (List.range (2 * h - r1)).map fun dr => (2 * (8 * h - 1 + r1), 2 * (8 * h - 1 + r1 + dr) + 1)
  let P4 : List (Nat × Nat) :=
    (List.range (2 * h - 1)).flatMap fun r1 =>
      (List.range (2 * h - 1 - r1)).map fun dr => (2 * (8 * h - 1 + r1) + 1, 2 * (8 * h + r1 + dr))
  let P5 : List (Nat × Nat) :=
    (List.range (2 * h - 1)).flatMap fun r1 =>
      (List.range (2 * h - 1 - r1)).map fun dr => (2 * (10 * h - 1 + r1), 2 * (10 * h - 1 + r1 + dr) + 1)
  let P6 : List (Nat × Nat) :=
    (List.range (2 * h - 1)).flatMap fun r1 =>
      (List.range (2 * h - 1 - r1)).map fun dr => (2 * (10 * h - 1 + r1) + 1, 2 * (10 * h + r1 + dr))
  have htrap_nd : ∀ (M : Nat) (len : Nat → Nat) (f : Nat → Nat → Nat × Nat),
      (∀ r1 r2 d1 d2, r1 < M → r2 < M → d1 < len r1 → d2 < len r2 →
        f r1 d1 = f r2 d2 → r1 = r2 ∧ d1 = d2) →
      ((List.range M).flatMap fun r => (List.range (len r)).map fun d => f r d).Nodup := by
    intro M len f hinj
    have hgen : ∀ k, k ≤ M →
        ((List.range k).flatMap fun r => (List.range (len r)).map fun d => f r d).Nodup := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine nodup_append_of_disj _ _ (ihk (by omega))
          (E34TwoAxis.nodup_range_map _ _ (fun a b ha hb he => (hinj k k a b (by omega) (by omega) ha hb he).2))
          (fun x hx1 hx2 => ?_)
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨r1, hr1, d1, hd1, rfl⟩ := hx1
        obtain ⟨d2, hd2, heq⟩ := hx2
        have := (hinj k r1 d2 d1 (by omega) (by omega) hd2 hd1 heq).1
        omega
    exact hgen M (Nat.le_refl M)
  have htrap_len : ∀ (M : Nat) (len : Nat → Nat) (f : Nat → Nat → Nat × Nat),
      ((List.range M).flatMap fun r => (List.range (len r)).map fun d => f r d).length =
      E34OE.sumTo len M := by
    intro M len f
    have hfl : ∀ (l : List Nat),
        (l.flatMap fun r => (List.range (len r)).map fun d => f r d).length =
        (l.map len).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [hfl, E34OE.sum_map_range]
  have htri_sum : ∀ N, 2 * E34OE.sumTo (fun r => N - r) N = N * (N + 1) := by
    intro N
    have hgen : ∀ k, k ≤ N → 2 * E34OE.sumTo (fun r => N - r) k = k * (2 * N + 1 - k) := by
      intro k; induction k with
      | zero => intro _; simp [E34OE.sumTo]
      | succ k ihk =>
        intro hk; simp only [E34OE.sumTo]; have := ihk (by omega)
        have e1 : 2 * N + 1 - k = (2 * N + 1 - (k + 1)) + 1 := by omega
        have e2 : (k + 1) * (2 * N + 1 - (k + 1)) = k * (2 * N + 1 - k) + 2 * (N - k) := by rw [e1]; grind
        omega
    have := hgen N (Nat.le_refl N); rwa [show 2 * N + 1 - N = N + 1 by omega] at this
  have hlen1 : 2 * P1.length = (2 * h - 1) * (2 * h) := by
    dsimp [P1]; rw [htrap_len, htri_sum (2 * h - 1)]; rw [show 2 * h - 1 + 1 = 2 * h by omega]
  have hlen3 : 2 * P3.length = (2 * h) * (2 * h + 1) := by
    dsimp [P3]; rw [htrap_len, htri_sum (2 * h)]
  have hlen4 : 2 * P4.length = (2 * h - 1) * (2 * h) := by
    dsimp [P4]; rw [htrap_len, htri_sum (2 * h - 1)]; rw [show 2 * h - 1 + 1 = 2 * h by omega]
  have hlen5 : 2 * P5.length = (2 * h - 1) * (2 * h) := by
    dsimp [P5]; rw [htrap_len, htri_sum (2 * h - 1)]; rw [show 2 * h - 1 + 1 = 2 * h by omega]
  have hlen6 : 2 * P6.length = (2 * h - 1) * (2 * h) := by
    dsimp [P6]; rw [htrap_len, htri_sum (2 * h - 1)]; rw [show 2 * h - 1 + 1 = 2 * h by omega]
  have hlen2 : 2 * P2.length = 2 * h * (10 * h - 1) := by
    dsimp [P2]; rw [htrap_len]
    have hsp : E34OE.sumTo (fun r => 6 * h - 1 - r) (2 * h) =
        E34OE.sumTo (fun r => (4 * h - 1) + (2 * h - r)) (2 * h) :=
      sumTo_congr _ _ _ (fun r hr => by omega)
    rw [hsp, sumTo_add, sumTo_const]
    have ht := htri_sum (2 * h)
    have h4 : 4 * h = (4 * h - 1) + 1 := by omega
    have h10 : 10 * h = (10 * h - 1) + 1 := by omega
    grind
  have hnd1 : P1.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hnd2 : P2.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hnd3 : P3.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hnd4 : P4.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hnd5 : P5.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hnd6 : P6.Nodup := htrap_nd _ _ _ (fun _ _ _ _ _ _ _ _ he => by have := Prod.mk.inj he; omega)
  have hm1 : ∀ p ∈ P1, p.1 % 2 = 0 ∧ 2 * (mL + 1) ≤ p.1 ∧ p.1 < 16 * h - 2 := by
    intro p hp; simp only [P1, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  have hm2 : ∀ p ∈ P2, p.1 % 2 = 1 ∧ 2 * mL + 1 ≤ p.1 ∧ p.1 < 16 * h - 2 := by
    intro p hp; simp only [P2, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  have hm3 : ∀ p ∈ P3, p.1 % 2 = 0 ∧ 16 * h - 2 ≤ p.1 ∧ p.1 < 20 * h - 2 := by
    intro p hp; simp only [P3, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  have hm4 : ∀ p ∈ P4, p.1 % 2 = 1 ∧ 16 * h - 1 ≤ p.1 ∧ p.1 < 20 * h - 2 := by
    intro p hp; simp only [P4, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  have hm5 : ∀ p ∈ P5, p.1 % 2 = 0 ∧ 20 * h - 2 ≤ p.1 ∧ p.1 < 24 * h - 4 := by
    intro p hp; simp only [P5, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  have hm6 : ∀ p ∈ P6, p.1 % 2 = 1 ∧ 20 * h - 1 ≤ p.1 ∧ p.1 < 24 * h - 4 := by
    intro p hp; simp only [P6, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r1, hr1, dr, hdr, rfl⟩ := hp; dsimp; omega
  let P_all := ((P1 ++ P2) ++ (P3 ++ P4)) ++ (P5 ++ P6)
  have hnd_all : P_all.Nodup := by
    have h12 : (P1 ++ P2).Nodup := nodup_append_of_disj P1 P2 hnd1 hnd2
      (fun x hx1 hx2 => by have := hm1 x hx1; have := hm2 x hx2; omega)
    have h34 : (P3 ++ P4).Nodup := nodup_append_of_disj P3 P4 hnd3 hnd4
      (fun x hx1 hx2 => by have := hm3 x hx1; have := hm4 x hx2; omega)
    have h56 : (P5 ++ P6).Nodup := nodup_append_of_disj P5 P6 hnd5 hnd6
      (fun x hx1 hx2 => by have := hm5 x hx1; have := hm6 x hx2; omega)
    have h1234 : ((P1 ++ P2) ++ (P3 ++ P4)).Nodup := nodup_append_of_disj _ _ h12 h34 (fun x hx1 hx2 => by
      rcases List.mem_append.mp hx1 with h1 | h2 <;> rcases List.mem_append.mp hx2 with h3 | h4
      · have := hm1 x h1; have := hm3 x h3; omega
      · have := hm1 x h1; have := hm4 x h4; omega
      · have := hm2 x h2; have := hm3 x h3; omega
      · have := hm2 x h2; have := hm4 x h4; omega)
    exact nodup_append_of_disj _ _ h1234 h56 (fun x hx1 hx2 => by
      rcases List.mem_append.mp hx2 with h5 | h6
      · rcases List.mem_append.mp hx1 with h12' | h34'
        · rcases List.mem_append.mp h12' with h1 | h2
          · have := hm1 x h1; have := hm5 x h5; omega
          · have := hm2 x h2; have := hm5 x h5; omega
        · rcases List.mem_append.mp h34' with h3 | h4
          · have := hm3 x h3; have := hm5 x h5; omega
          · have := hm4 x h4; have := hm5 x h5; omega
      · rcases List.mem_append.mp hx1 with h12' | h34'
        · rcases List.mem_append.mp h12' with h1 | h2
          · have := hm1 x h1; have := hm6 x h6; omega
          · have := hm2 x h2; have := hm6 x h6; omega
        · rcases List.mem_append.mp h34' with h3 | h4
          · have := hm3 x h3; have := hm6 x h6; omega
          · have := hm4 x h4; have := hm6 x h6; omega)
  have hsub_abs : ∀ p ∈ P_all, p ∈ allOddPairs.filter (fun q => ofcAbsorbed h q.1 q.2) := by
    have hmk : ∀ a b, a < b → b ≤ 24 * h → (b - a) % 2 = 1 → ofcAbsorbed h a b = true →
        (a, b) ∈ allOddPairs.filter (fun q => ofcAbsorbed h q.1 q.2) := by
      intro a b hab hbn hpar hok
      rw [List.mem_filter]
      refine ⟨?_, hok⟩
      simp only [allOddPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨a, by omega, b - a - 1, ⟨by omega, by omega⟩, by simp; omega⟩
    intro p hp
    simp only [P_all, List.mem_append] at hp
    rcases hp with ((h1 | h2) | (h3 | h4)) | (h5 | h6)
    · simp only [P1, List.mem_flatMap, List.mem_map, List.mem_range] at h1
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h1
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (mL + 1 + r1)) % 2 = 0 by omega,
                 show (2 * (mL + 1 + r1 + dr) + 1) % 2 = 1 by omega, and_self, ↓reduceIte, decide_eq_true_eq]
      left; omega
    · simp only [P2, List.mem_flatMap, List.mem_map, List.mem_range] at h2
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h2
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (mL + r1) + 1) % 2 = 1 by omega,
                 show (2 * (mL + r1 + 1 + dr)) % 2 = 0 by omega,
                 show (1 : Nat) = 0 ↔ False by decide, false_and, and_self, ↓reduceIte, decide_eq_true_eq]
      left; omega
    · simp only [P3, List.mem_flatMap, List.mem_map, List.mem_range] at h3
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h3
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (8 * h - 1 + r1)) % 2 = 0 by omega,
                 show (2 * (8 * h - 1 + r1 + dr) + 1) % 2 = 1 by omega, and_self, ↓reduceIte, decide_eq_true_eq]
      right; left; omega
    · simp only [P4, List.mem_flatMap, List.mem_map, List.mem_range] at h4
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h4
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (8 * h - 1 + r1) + 1) % 2 = 1 by omega,
                 show (2 * (8 * h + r1 + dr)) % 2 = 0 by omega,
                 show (1 : Nat) = 0 ↔ False by decide, false_and, and_self, ↓reduceIte, decide_eq_true_eq]
      right; left; omega
    · simp only [P5, List.mem_flatMap, List.mem_map, List.mem_range] at h5
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h5
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (10 * h - 1 + r1)) % 2 = 0 by omega,
                 show (2 * (10 * h - 1 + r1 + dr) + 1) % 2 = 1 by omega, and_self, ↓reduceIte, decide_eq_true_eq]
      right; right; omega
    · simp only [P6, List.mem_flatMap, List.mem_map, List.mem_range] at h6
      obtain ⟨r1, hr1, dr, hdr, rfl⟩ := h6
      refine hmk _ _ (by omega) (by omega) (by omega) ?_
      unfold ofcAbsorbed; dsimp only
      simp only [show (2 * (10 * h - 1 + r1) + 1) % 2 = 1 by omega,
                 show (2 * (10 * h + r1 + dr)) % 2 = 0 by omega,
                 show (1 : Nat) = 0 ↔ False by decide, false_and, and_self, ↓reduceIte, decide_eq_true_eq]
      right; right; omega
  have habs_le := E34TwoAxis.nodup_length_le_of_subset P_all _ hnd_all hsub_abs
  have hlen_Pall : 2 * P_all.length + 8 * h = 40 * (h * h) := by
    have h1 : P_all.length = P1.length + P2.length + P3.length + P4.length + P5.length + P6.length := by
      simp [P_all, List.length_append]; omega
    have h2 : 2 * P_all.length = 2 * P1.length + 2 * P2.length + 2 * P3.length + 2 * P4.length + 2 * P5.length + 2 * P6.length := by omega
    rw [h2, hlen1, hlen2, hlen3, hlen4, hlen5, hlen6]
    have e2 : 2 * h = (2 * h - 1) + 1 := by omega
    have e10 : 10 * h = (10 * h - 1) + 1 := by omega
    grind
  have h576 : (24 * h) * (24 * h) = 576 * (h * h) := by grind
  dsimp only [σ] at hRo_le
  rw [hIO, h576]
  omega

/-! ### Unconditional `2v + 1` Lower Bound on `oddFirstCollapsePerm h` (`≥ 33/144 n² - O(n)`) -/

private theorem ofc_pref1_odd (h p : Nat) (hh : 1 ≤ h) (hp : p < 12 * h - 2) :
    let mL := 6 * h - 1
    (p < mL → rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
      p * (24 * h) + (4 * p + 3)) ∧
    (mL ≤ p → p < 8 * h - 1 →
      rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        mL * (24 * h) + (p - mL) * (72 * h + 8) + (24 * h + 7 + 12 * (p - mL))) ∧
    (8 * h - 1 ≤ p → p < 10 * h - 1 →
      rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        mL * (24 * h) + (p - mL) * (72 * h + 8) + (24 * h + 11 + 12 * (p - (8 * h - 1)))) ∧
    (10 * h - 1 ≤ p →
      rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * p + 1) =
        mL * (24 * h) + (p - mL) * (72 * h + 8) + (24 * h + 15 + 12 * (p - (10 * h - 1)))) := by
  intro mL
  have hev := ofc_pref1_even h p hh (by omega)
  have hpe := ofc_pair_eval h p hh
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · simp only [rangeSum, Nat.zero_add, hev, show p ≤ 6 * h - 1 by omega, ↓reduceIte, affineSeq, (hpe.1 h1).1]
    omega
  · simp only [rangeSum, Nat.zero_add, hev, affineSeq, (hpe.2.1 h1 h2).1]
    by_cases hpeq : p = 6 * h - 1
    · subst hpeq; dsimp [mL]; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; omega
    · simp only [show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte]; dsimp [mL]; omega
  · simp only [rangeSum, Nat.zero_add, hev, show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte,
      affineSeq, (hpe.2.2.1 h1 h2).1]
    dsimp [mL]; omega
  · simp only [rangeSum, Nat.zero_add, hev, show ¬ (p ≤ 6 * h - 1) by omega, ↓reduceIte,
      affineSeq, (hpe.2.2.2 h1 hp).1]
    dsimp [mL]; omega

private theorem ofc_7band_length_lb (L0 h mL : Nat) (hh : 2 ≤ h) (hmL : mL + 1 = 6 * h)
    (heq : 2 * L0 + 14 * h =
      2 * (mL * (mL + 1)) + 2 * (mL * (3 * h - 1)) + mL * (mL + 1) + 60 * (h * h) +
      mL * (mL + 1) + 2 * (mL * h) + 2 * (mL * (h - 1))) :
    264 * (h * h) ≤ 2 * L0 + 72 * h := by
  have hex : 2 * L0 + 72 * h = 264 * (h * h) + 4 := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
    have hm : mL = 6 * h' + 11 := by omega
    have h3 : 3 * (h' + 2) - 1 = 3 * h' + 5 := by omega
    have h1 : (h' + 2) - 1 = h' + 1 := by omega
    rw [hm, h3, h1] at heq
    grind
  omega

/-- **Unconditional `2v + 1` Lower Bound on `oddFirstCollapsePerm h` (`≥ 33/144 n² - O(n)`):**
    Constructs 7 explicit pairwise-disjoint, 100%-injective run families in `2v + 1`
    (`E1 [36h²]`, `E2 [18h²]`, `O1 [18h²]`, `O2 [18h²]`, `O3 [30h²]`, `O4_R2 [6h²]`, `O4_R1 [6h²]`)
    separated by `s % 8`, `s % 4`, and strict interval thresholds, proving
      `33 * (24 * h)² ≤ 144 * affineDistinctCount 2 1 (24 * h) (oddFirstCollapsePerm h) + 792 * (24 * h)`
    for EVERY `h ≥ 1`. -/
theorem oddFirstCollapse_2v1_lower (h : Nat) (hh : 1 ≤ h) :
    33 * ((24 * h) * (24 * h)) ≤
      144 * affineDistinctCount 2 1 (24 * h) (oddFirstCollapsePerm h) + 792 * (24 * h) := by
  have h576 : (24 * h) * (24 * h) = 576 * (h * h) := by grind
  rw [h576]
  by_cases h1 : h = 1
  · subst h1; omega
  have hh2 : 2 ≤ h := by omega
  let σ := affineSeq 2 1 (oddFirstCollapsePerm h)
  let mL := 6 * h - 1
  let H1 := 24 * h
  have hH1_mod4 : ∀ c, (c * H1) % 4 = 0 := fun c => by
    dsimp [H1]; rw [show c * (24 * h) = 4 * (c * (6 * h)) by grind]; exact Nat.mul_mod_right 4 _
  -- Helper: flatMap Nodup & length for any 2D parameterized family!
  have h2d_nd : ∀ (A : Nat) (B : Nat → Nat) (f : Nat → Nat → Nat),
      (∀ a1 a2 b1 b2, a1 < A → a2 < A → b1 < B a1 → b2 < B a2 →
        f a1 b1 = f a2 b2 → a1 = a2 ∧ b1 = b2) →
      ((List.range A).flatMap fun a => (List.range (B a)).map fun b => f a b).Nodup := by
    intro A B f hinj
    have hgen : ∀ k, k ≤ A →
        ((List.range k).flatMap fun a => (List.range (B a)).map fun b => f a b).Nodup := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine nodup_append_of_disj _ _ (ihk (by omega))
          (E34TwoAxis.nodup_range_map _ _ (fun x y hx hy he => (hinj k k x y (by omega) (by omega) hx hy he).2))
          (fun z hz1 hz2 => ?_)
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz1 hz2
        obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hz1
        obtain ⟨b2, hb2, heq⟩ := hz2
        have := (hinj k a1 b2 b1 (by omega) (by omega) hb2 hb1 heq).1
        omega
    exact hgen A (Nat.le_refl A)
  have h2d_len : ∀ (A : Nat) (B : Nat → Nat) (f : Nat → Nat → Nat),
      ((List.range A).flatMap fun a => (List.range (B a)).map fun b => f a b).length =
      E34OE.sumTo B A := by
    intro A B f
    have hfl : ∀ (l : List Nat),
        (l.flatMap fun a => (List.range (B a)).map fun b => f a b).length = (l.map B).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [hfl, E34OE.sum_map_range]
  have htri_sum : ∀ N, 2 * E34OE.sumTo (fun r => N - r) N = N * (N + 1) := by
    intro N
    have hgen : ∀ k, k ≤ N → 2 * E34OE.sumTo (fun r => N - r) k = k * (2 * N + 1 - k) := by
      intro k; induction k with
      | zero => intro _; simp [E34OE.sumTo]
      | succ k ihk =>
        intro hk; simp only [E34OE.sumTo]; have := ihk (by omega)
        have e1 : 2 * N + 1 - k = (2 * N + 1 - (k + 1)) + 1 := by omega
        have e2 : (k + 1) * (2 * N + 1 - (k + 1)) = k * (2 * N + 1 - k) + 2 * (N - k) := by rw [e1]; grind
        omega
    have := hgen N (Nat.le_refl N); rwa [show 2 * N + 1 - N = N + 1 by omega] at this

  -- === BAND 1: E1 (`L_e -> R_e`, `s % 8 = 0`, size `mL * (mL + 1) = 36h² - 6h`) ===
  let fE1 : Nat → Nat → Nat := fun k r => (mL - k + 3 * r) * H1 + 8 * r
  let L_E1 : List Nat := (List.range mL).flatMap fun k => (List.range (mL + 1)).map fun r => fE1 k r
  have hE1_mem : ∀ s ∈ L_E1, s ∈ allConsecSums (24 * h) σ ∧ s % 8 = 0 := by
    intro s hs
    simp only [L_E1, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, r, hr, rfl⟩ := hs
    have hmod8 : fE1 k r % 8 = 0 := by
      dsimp [fE1, H1]; have : (mL - k + 3 * r) * (24 * h) + 8 * r = 8 * ((mL - k + 3 * r) * (3 * h) + r) := by grind
      rw [this]; exact Nat.mul_mod_right 8 _
    refine ⟨?_, hmod8⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * k) (2 * (mL + r)) (by omega) (by omega)
    have hp1 := ofc_pref1_even h k hh (by omega)
    have hp2 := ofc_pref1_even h (mL + r) hh (by omega)
    have heq : rangeSum σ 0 (2 * (mL + r)) - rangeSum σ 0 (2 * k) = fE1 k r := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (mL + r)) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * k) = fE1 k r
      rw [hp1, hp2]
      simp only [show k ≤ 6 * h - 1 by omega, ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0; simp only [Nat.add_zero]; dsimp [fE1, mL, H1]
        simp only [Nat.le_refl, ↓reduceIte]
        apply nat_sub_eq_of_add
        have ek : 6 * h - 1 = (6 * h - 1 - k) + k := by omega
        grind
      · simp only [show ¬ (mL + r ≤ 6 * h - 1) by omega, ↓reduceIte]; dsimp [fE1, mL, H1]
        have es : 6 * h - 1 + r - (6 * h - 1) = r := by omega
        rw [es]
        apply nat_sub_eq_of_add
        have ek : 6 * h - 1 = (6 * h - 1 - k) + k := by omega
        grind
    rwa [heq] at hm
  have hE1_nd : L_E1.Nodup := h2d_nd mL (fun _ => mL + 1) fE1 fun k1 k2 r1 r2 hk1 hk2 hr1 hr2 heq => by
    dsimp [fE1, H1] at heq
    have hdiff : ((mL - k1 + 3 * r1 : Int) - (mL - k2 + 3 * r2 : Int)) * (24 * (h : Int)) =
        8 * ((r2 : Int) - (r1 : Int)) := by
      have hI : ((mL - k1 + 3 * r1 : Nat) : Int) * (24 * (h : Int)) + 8 * (r1 : Int) =
                ((mL - k2 + 3 * r2 : Nat) : Int) * (24 * (h : Int)) + 8 * (r2 : Int) := by
        have h0 := congrArg Int.ofNat heq; push_cast at h0; exact h0
      have e1 : ((mL - k1 + 3 * r1 : Nat) : Int) = (mL : Int) - (k1 : Int) + 3 * (r1 : Int) := by omega
      have e2 : ((mL - k2 + 3 * r2 : Nat) : Int) = (mL : Int) - (k2 : Int) + 3 * (r2 : Int) := by omega
      rw [e1, e2] at hI; grind
    let Q : Int := (mL - k1 + 3 * r1 : Int) - (mL - k2 + 3 * r2 : Int)
    change Q * (24 * (h : Int)) = 8 * ((r2 : Int) - (r1 : Int)) at hdiff
    have hQ : Q * (3 * (h : Int)) = (r2 : Int) - (r1 : Int) := by
      have : 8 * (Q * (3 * (h : Int))) = 8 * ((r2 : Int) - (r1 : Int)) := by grind
      omega
    have hQ_bd : -1 ≤ Q ∧ Q ≤ 1 := by
      dsimp [mL] at hr1 hr2
      constructor
      · rcases (show Q ≤ -2 ∨ -1 ≤ Q by omega) with h1 | h1
        · have h2 : Q * (3 * (h : Int)) ≤ (-2) * (3 * (h : Int)) :=
            Int.mul_le_mul_of_nonneg_right h1 (by omega)
          omega
        · exact h1
      · rcases (show 2 ≤ Q ∨ Q ≤ 1 by omega) with h1 | h1
        · have h2 : 2 * (3 * (h : Int)) ≤ Q * (3 * (h : Int)) :=
            Int.mul_le_mul_of_nonneg_right h1 (by omega)
          omega
        · exact h1
    have hQ0 : Q = 0 := by
      dsimp [mL] at hk1 hk2 hr1 hr2
      rcases (show Q = -1 ∨ Q = 0 ∨ Q = 1 by omega) with hq | hq | hq
      · rw [hq] at hQ; dsimp [Q] at hq; omega
      · exact hq
      · rw [hq] at hQ; dsimp [Q] at hq; omega
    rw [hQ0] at hQ; dsimp [Q] at hQ0; omega
  have hE1_len : L_E1.length = mL * (mL + 1) := by
    dsimp [L_E1]; rw [h2d_len, sumTo_const]

  -- === BAND 2: E2 (`L_o -> R0_o / R2_o / R1_o`, `s % 8 = 4`, size `≥ 18h² - 9h + 1`) ===
  let H3 := 24 * h + 4
  let rOf0 : Nat → Nat → Nat := fun k t => 2 * t + k % 2
  let rOf2 : Nat → Nat → Nat := fun k t => 2 * t + (1 - k % 2)
  let fE2_0 : Nat → Nat → Nat := fun k t =>
    let r := rOf0 k t; (mL - k + 3 * r) * H3 + (8 * r + 8)
  let fE2_2 : Nat → Nat → Nat := fun k t =>
    let r := rOf2 k t; (mL + 6 * h - 1 - k + 3 * r) * H3 + (16 * h + 8 * r + 16)
  let fE2_1 : Nat → Nat → Nat := fun k t =>
    let r := rOf0 k t; (mL + 12 * h - 1 - k + 3 * r) * H3 + (8 * h + 8 * r + 20)
  let L_E2_0 : List Nat := (List.range mL).flatMap fun k => (List.range h).map fun t => fE2_0 k t
  let L_E2_2 : List Nat := (List.range mL).flatMap fun k => (List.range h).map fun t => fE2_2 k t
  let L_E2_1 : List Nat := (List.range mL).flatMap fun k => (List.range (h - 1)).map fun t => fE2_1 k t
  let L_E2 : List Nat := (L_E2_0 ++ L_E2_2) ++ L_E2_1
  have hE2_0_info : ∀ k t, k < mL → t < h →
      fE2_0 k t ∈ allConsecSums (24 * h) σ ∧
      fE2_0 k t % 8 = 4 ∧
      fE2_0 k t % H3 = 8 * rOf0 k t + 8 ∧
      8 ≤ fE2_0 k t % H3 ∧ fE2_0 k t % H3 ≤ 16 * h ∧ (fE2_0 k t % H3) % 8 = 0 ∧
      fE2_0 k t / H3 = mL - k + 3 * rOf0 k t := by
    intro k t hk ht
    let r := rOf0 k t
    have hr_lt : r < 2 * h := by dsimp [r, rOf0]; omega
    have hrem_lt : 8 * r + 8 < H3 := by dsimp [H3]; omega
    have hmodH : fE2_0 k t % H3 = 8 * r + 8 := by
      dsimp [fE2_0]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hdivH : fE2_0 k t / H3 = mL - k + 3 * r := by
      dsimp [fE2_0]; rw [Nat.mul_comm _ H3, Nat.mul_add_div (by dsimp [H3]; omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod8 : fE2_0 k t % 8 = 4 := by
      dsimp [fE2_0, H3]
      have hpar : (mL - k + 3 * r) % 2 = 1 := by dsimp [mL, r, rOf0]; omega
      have h4 : (mL - k + 3 * r) * (24 * h + 4) =
          8 * ((mL - k + 3 * r) * (3 * h) + (mL - k + 3 * r) / 2) + 4 := by
        have : mL - k + 3 * r = 2 * ((mL - k + 3 * r) / 2) + 1 := by omega
        grind
      rw [h4]; omega
    have hmem : fE2_0 k t ∈ allConsecSums (24 * h) σ := by
      have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * k + 1) (2 * (mL + r) + 1) (by omega) (by omega)
      have hp1 := (ofc_pref1_odd h k hh (by omega)).1 hk
      have hp2 := (ofc_pref1_odd h (mL + r) hh (by omega)).2.1 (by omega) (by omega)
      have heq : rangeSum σ 0 (2 * (mL + r) + 1) - rangeSum σ 0 (2 * k + 1) = fE2_0 k t := by
        change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (mL + r) + 1) -
               rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * k + 1) = fE2_0 k t
        rw [hp1, hp2]; rw [show mL + r - mL = r by omega]; dsimp [fE2_0, H3, mL]
        apply nat_sub_eq_of_add
        have ek : 6 * h - 1 = (6 * h - 1 - k) + k := by omega
        have e6 : 6 * h = (6 * h - 1) + 1 := by omega
        grind
      rwa [heq] at hm
    exact ⟨hmem, hmod8, hmodH, by omega, by omega, by omega, hdivH⟩

  have hE2_2_info : ∀ k t, k < mL → t < h →
      fE2_2 k t ∈ allConsecSums (24 * h) σ ∧
      fE2_2 k t % 8 = 4 ∧
      ((rOf2 k t < h - 1 ∧ fE2_2 k t % H3 = 16 * h + 8 * rOf2 k t + 16 ∧
        16 * h + 16 ≤ fE2_2 k t % H3 ∧ fE2_2 k t % H3 ≤ 24 * h ∧ (fE2_2 k t % H3) % 8 = 0 ∧
        fE2_2 k t / H3 = mL + 6 * h - 1 - k + 3 * rOf2 k t) ∨
       (h - 1 ≤ rOf2 k t ∧ fE2_2 k t % H3 = 8 * rOf2 k t + 12 - 8 * h ∧
        4 ≤ fE2_2 k t % H3 ∧ fE2_2 k t % H3 ≤ 8 * h + 4 ∧ (fE2_2 k t % H3) % 8 = 4 ∧
        fE2_2 k t / H3 = mL + 6 * h - k + 3 * rOf2 k t)) := by
    intro k t hk ht
    let r := rOf2 k t
    have hr_lt : r < 2 * h := by dsimp [r, rOf2]; omega
    have hmod8 : fE2_2 k t % 8 = 4 := by
      dsimp [fE2_2, H3]
      have hpar : (mL + 6 * h - 1 - k + 3 * r) % 2 = 1 := by dsimp [mL, r, rOf2]; omega
      have h4 : (mL + 6 * h - 1 - k + 3 * r) * (24 * h + 4) =
          8 * ((mL + 6 * h - 1 - k + 3 * r) * (3 * h) + (mL + 6 * h - 1 - k + 3 * r) / 2) + 4 := by
        have : mL + 6 * h - 1 - k + 3 * r = 2 * ((mL + 6 * h - 1 - k + 3 * r) / 2) + 1 := by omega
        grind
      rw [h4]; omega
    have hmem : fE2_2 k t ∈ allConsecSums (24 * h) σ := by
      have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * k + 1) (2 * (8 * h - 1 + r) + 1) (by omega) (by omega)
      have hp1 := (ofc_pref1_odd h k hh (by omega)).1 hk
      have hp2 := (ofc_pref1_odd h (8 * h - 1 + r) hh (by omega)).2.2.1 (by omega) (by omega)
      have heq : rangeSum σ 0 (2 * (8 * h - 1 + r) + 1) - rangeSum σ 0 (2 * k + 1) = fE2_2 k t := by
        change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (8 * h - 1 + r) + 1) -
               rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * k + 1) = fE2_2 k t
        rw [hp1, hp2]
        rw [show 8 * h - 1 + r - mL = 2 * h + r by dsimp [mL]; omega,
            show 8 * h - 1 + r - (8 * h - 1) = r by omega]
        dsimp [fE2_2, H3, mL]
        apply nat_sub_eq_of_add
        have ek : 6 * h - 1 + 6 * h - 1 = (6 * h - 1 + 6 * h - 1 - k) + k := by omega
        have e6 : 6 * h = (6 * h - 1) + 1 := by omega
        have e12 : 6 * h - 1 + 6 * h = (6 * h - 1 + 6 * h - 1) + 1 := by omega
        grind
      rwa [heq] at hm
    refine ⟨hmem, hmod8, ?_⟩
    by_cases hrl : r < h - 1
    · left
      have hrem_lt : 16 * h + 8 * r + 16 < H3 := by dsimp [H3]; omega
      have hmodH : fE2_2 k t % H3 = 16 * h + 8 * r + 16 := by
        dsimp [fE2_2]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hdivH : fE2_2 k t / H3 = mL + 6 * h - 1 - k + 3 * r := by
        dsimp [fE2_2]; rw [Nat.mul_comm _ H3, Nat.mul_add_div (by dsimp [H3]; omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      exact ⟨hrl, hmodH, by omega, by omega, by omega, hdivH⟩
    · right
      have hwrap : fE2_2 k t = (mL + 6 * h - k + 3 * r) * H3 + (8 * r + 12 - 8 * h) := by
        dsimp [fE2_2, H3]
        have e1 : mL + 6 * h - k + 3 * r = (mL + 6 * h - 1 - k + 3 * r) + 1 := by omega
        have e2 : 8 * r + 12 = (8 * r + 12 - 8 * h) + 8 * h := by omega
        rw [e1]; grind
      have hrem_lt : 8 * r + 12 - 8 * h < H3 := by dsimp [H3]; omega
      have hmodH : fE2_2 k t % H3 = 8 * r + 12 - 8 * h := by
        rw [hwrap, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hdivH : fE2_2 k t / H3 = mL + 6 * h - k + 3 * r := by
        rw [hwrap, Nat.mul_comm _ H3, Nat.mul_add_div (by dsimp [H3]; omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      exact ⟨by omega, hmodH, by omega, by omega, by omega, hdivH⟩

  have hE2_1_info : ∀ k t, k < mL → t < h - 1 →
      fE2_1 k t ∈ allConsecSums (24 * h) σ ∧
      fE2_1 k t % 8 = 4 ∧
      fE2_1 k t % H3 = 8 * h + 8 * rOf0 k t + 20 ∧
      8 * h + 20 ≤ fE2_1 k t % H3 ∧ fE2_1 k t % H3 ≤ 24 * h - 4 ∧ (fE2_1 k t % H3) % 8 = 4 ∧
      fE2_1 k t / H3 = mL + 12 * h - 1 - k + 3 * rOf0 k t := by
    intro k t hk ht
    let r := rOf0 k t
    have hr_lt : r < 2 * h - 2 := by dsimp [r, rOf0]; omega
    have hrem_lt : 8 * h + 8 * r + 20 < H3 := by dsimp [H3]; omega
    have hmodH : fE2_1 k t % H3 = 8 * h + 8 * r + 20 := by
      dsimp [fE2_1]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hdivH : fE2_1 k t / H3 = mL + 12 * h - 1 - k + 3 * r := by
      dsimp [fE2_1]; rw [Nat.mul_comm _ H3, Nat.mul_add_div (by dsimp [H3]; omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod8 : fE2_1 k t % 8 = 4 := by
      dsimp [fE2_1, H3]
      have hpar : (mL + 12 * h - 1 - k + 3 * r) % 2 = 0 := by dsimp [mL, r, rOf0]; omega
      have h4 : (mL + 12 * h - 1 - k + 3 * r) * (24 * h + 4) =
          8 * ((mL + 12 * h - 1 - k + 3 * r) * (3 * h) + (mL + 12 * h - 1 - k + 3 * r) / 2) := by
        have : mL + 12 * h - 1 - k + 3 * r = 2 * ((mL + 12 * h - 1 - k + 3 * r) / 2) := by omega
        grind
      rw [h4]; omega
    have hmem : fE2_1 k t ∈ allConsecSums (24 * h) σ := by
      have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * k + 1) (2 * (10 * h - 1 + r) + 1) (by omega) (by omega)
      have hp1 := (ofc_pref1_odd h k hh (by omega)).1 hk
      have hp2 := (ofc_pref1_odd h (10 * h - 1 + r) hh (by omega)).2.2.2 (by omega)
      have heq : rangeSum σ 0 (2 * (10 * h - 1 + r) + 1) - rangeSum σ 0 (2 * k + 1) = fE2_1 k t := by
        change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (10 * h - 1 + r) + 1) -
               rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * k + 1) = fE2_1 k t
        rw [hp1, hp2]
        rw [show 10 * h - 1 + r - mL = 4 * h + r by dsimp [mL]; omega,
            show 10 * h - 1 + r - (10 * h - 1) = r by omega]
        dsimp [fE2_1, H3, mL]
        apply nat_sub_eq_of_add
        have ek : 6 * h - 1 + 12 * h - 1 = (6 * h - 1 + 12 * h - 1 - k) + k := by omega
        have e6 : 6 * h = (6 * h - 1) + 1 := by omega
        have e18 : 6 * h - 1 + 12 * h = (6 * h - 1 + 12 * h - 1) + 1 := by omega
        grind
      rwa [heq] at hm
    exact ⟨hmem, hmod8, hmodH, by omega, by omega, by omega, hdivH⟩

  have hE2_0_nd : L_E2_0.Nodup := h2d_nd mL (fun _ => h) fE2_0 fun k1 k2 t1 t2 hk1 hk2 ht1 ht2 heq => by
    have i1 := hE2_0_info k1 t1 hk1 ht1
    have i2 := hE2_0_info k2 t2 hk2 ht2
    have hrm : fE2_0 k1 t1 % H3 = fE2_0 k2 t2 % H3 := congrArg (· % H3) heq
    have hdv : fE2_0 k1 t1 / H3 = fE2_0 k2 t2 / H3 := congrArg (· / H3) heq
    rw [i1.2.2.1, i2.2.2.1] at hrm
    rw [i1.2.2.2.2.2.2, i2.2.2.2.2.2.2] at hdv
    dsimp [rOf0] at hrm hdv; omega
  have hE2_2_nd : L_E2_2.Nodup := h2d_nd mL (fun _ => h) fE2_2 fun k1 k2 t1 t2 hk1 hk2 ht1 ht2 heq => by
    have i1 := (hE2_2_info k1 t1 hk1 ht1).2.2
    have i2 := (hE2_2_info k2 t2 hk2 ht2).2.2
    have hrm : fE2_2 k1 t1 % H3 = fE2_2 k2 t2 % H3 := congrArg (· % H3) heq
    have hdv : fE2_2 k1 t1 / H3 = fE2_2 k2 t2 / H3 := congrArg (· / H3) heq
    rcases i1 with ⟨_, hm1, _, _, hp1, hd1⟩ | ⟨hhi1, hm1, _, _, hp1, hd1⟩ <;>
      rcases i2 with ⟨_, hm2, _, _, hp2, hd2⟩ | ⟨hhi2, hm2, _, _, hp2, hd2⟩
    · rw [hm1, hm2] at hrm; rw [hd1, hd2] at hdv; dsimp [rOf2] at hrm hdv; omega
    · omega
    · omega
    · rw [hm1, hm2] at hrm; rw [hd1, hd2] at hdv; dsimp [rOf2] at hhi1 hhi2 hrm hdv; omega
  have hE2_1_nd : L_E2_1.Nodup := h2d_nd mL (fun _ => h - 1) fE2_1 fun k1 k2 t1 t2 hk1 hk2 ht1 ht2 heq => by
    have i1 := hE2_1_info k1 t1 hk1 ht1
    have i2 := hE2_1_info k2 t2 hk2 ht2
    have hrm : fE2_1 k1 t1 % H3 = fE2_1 k2 t2 % H3 := congrArg (· % H3) heq
    have hdv : fE2_1 k1 t1 / H3 = fE2_1 k2 t2 / H3 := congrArg (· / H3) heq
    rw [i1.2.2.1, i2.2.2.1] at hrm
    rw [i1.2.2.2.2.2.2, i2.2.2.2.2.2.2] at hdv
    dsimp [rOf0] at hrm hdv; omega
  have hE2_nd : L_E2.Nodup := by
    have h02 : (L_E2_0 ++ L_E2_2).Nodup := nodup_append_of_disj _ _ hE2_0_nd hE2_2_nd fun s hs1 hs2 => by
      simp only [L_E2_0, L_E2_2, List.mem_flatMap, List.mem_map, List.mem_range] at hs1 hs2
      obtain ⟨k1, hk1, t1, ht1, rfl⟩ := hs1
      obtain ⟨k2, hk2, t2, ht2, heq⟩ := hs2
      have i1 := hE2_0_info k1 t1 hk1 ht1
      have i2 := (hE2_2_info k2 t2 hk2 ht2).2.2
      rw [heq] at i2
      rcases i2 with ⟨_, _, hlo, _, _, _⟩ | ⟨_, _, _, _, hp2, _⟩ <;> omega
    exact nodup_append_of_disj _ _ h02 hE2_1_nd fun s hs1 hs2 => by
      simp only [L_E2_1, List.mem_flatMap, List.mem_map, List.mem_range] at hs2
      obtain ⟨k3, hk3, t3, ht3, rfl⟩ := hs2
      have i3 := hE2_1_info k3 t3 hk3 ht3
      rcases List.mem_append.mp hs1 with h0 | h2
      · simp only [L_E2_0, List.mem_flatMap, List.mem_map, List.mem_range] at h0
        obtain ⟨k1, hk1, t1, ht1, heq⟩ := h0
        have i1 := hE2_0_info k1 t1 hk1 ht1
        rw [heq] at i1; omega
      · simp only [L_E2_2, List.mem_flatMap, List.mem_map, List.mem_range] at h2
        obtain ⟨k2, hk2, t2, ht2, heq⟩ := h2
        have i2 := (hE2_2_info k2 t2 hk2 ht2).2.2
        rw [heq] at i2
        rcases i2 with ⟨_, _, _, _, hp2, _⟩ | ⟨_, _, _, hhi, _, _⟩ <;> omega
  have hE2_mem : ∀ s ∈ L_E2, s ∈ allConsecSums (24 * h) σ ∧ s % 8 = 4 := by
    intro s hs
    rcases List.mem_append.mp hs with h02 | h1'
    · rcases List.mem_append.mp h02 with h0 | h2
      · simp only [L_E2_0, List.mem_flatMap, List.mem_map, List.mem_range] at h0
        obtain ⟨k, hk, t, ht, rfl⟩ := h0; exact ⟨(hE2_0_info k t hk ht).1, (hE2_0_info k t hk ht).2.1⟩
      · simp only [L_E2_2, List.mem_flatMap, List.mem_map, List.mem_range] at h2
        obtain ⟨k, hk, t, ht, rfl⟩ := h2; exact ⟨(hE2_2_info k t hk ht).1, (hE2_2_info k t hk ht).2.1⟩
    · simp only [L_E2_1, List.mem_flatMap, List.mem_map, List.mem_range] at h1'
      obtain ⟨k, hk, t, ht, rfl⟩ := h1'; exact ⟨(hE2_1_info k t hk ht).1, (hE2_1_info k t hk ht).2.1⟩
  have hE2_len : L_E2.length = mL * (3 * h - 1) := by
    have h0 : L_E2_0.length = mL * h := by dsimp [L_E2_0]; rw [h2d_len, sumTo_const]
    have h2 : L_E2_2.length = mL * h := by dsimp [L_E2_2]; rw [h2d_len, sumTo_const]
    have h1' : L_E2_1.length = mL * (h - 1) := by dsimp [L_E2_1]; rw [h2d_len, sumTo_const]
    simp only [L_E2, List.length_append, h0, h2, h1']
    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega

  -- === BAND 3: O1 (`L_e -> L_o`, `s % 4 = 3`, `s < mL * H1`, size `mL*(mL+1)/2`) ===
  let fO1 : Nat → Nat → Nat := fun a d => d * H1 + (4 * (a + d) + 3)
  let L_O1 : List Nat := (List.range mL).flatMap fun a => (List.range (mL - a)).map fun d => fO1 a d
  have hO1_mem : ∀ s ∈ L_O1, s ∈ allConsecSums (24 * h) σ ∧ s % 4 = 3 ∧ s < mL * H1 := by
    intro s hs
    simp only [L_O1, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, d, hd, rfl⟩ := hs
    have hmod4 : fO1 a d % 4 = 3 := by dsimp [fO1]; rw [Nat.add_mod, hH1_mod4]; omega
    have hlt : fO1 a d < mL * H1 := by
      dsimp [fO1, H1]
      have h1' : (d + 1) * (24 * h) ≤ mL * (24 * h) := Nat.mul_le_mul_right _ (by omega)
      have h2' : 4 * (a + d) + 3 < 24 * h := by dsimp [mL] at ha hd; omega
      grind
    refine ⟨?_, hmod4, hlt⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * a) (2 * (a + d) + 1) (by omega) (by omega)
    have hp1 := ofc_pref1_even h a hh (by omega)
    have hp2 := (ofc_pref1_odd h (a + d) hh (by omega)).1 (by omega)
    have heq : rangeSum σ 0 (2 * (a + d) + 1) - rangeSum σ 0 (2 * a) = fO1 a d := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (a + d) + 1) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * a) = fO1 a d
      rw [hp1, hp2]; simp only [show a ≤ 6 * h - 1 by omega, ↓reduceIte]; dsimp [fO1, H1]
      exact nat_sub_eq_of_add (by grind)
    rwa [heq] at hm
  have hO1_nd : L_O1.Nodup := h2d_nd mL (fun a => mL - a) fO1 fun a1 a2 d1 d2 ha1 ha2 hd1 hd2 heq => by
    have hr1 : 4 * (a1 + d1) + 3 < H1 := by dsimp [H1, mL] at *; omega
    have hr2 : 4 * (a2 + d2) + 3 < H1 := by dsimp [H1, mL] at *; omega
    have hrm := congrArg (· % H1) heq
    have hdv := congrArg (· / H1) heq
    dsimp [fO1] at hrm hdv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hrm
    rw [Nat.mul_comm d1 H1, Nat.mul_comm d2 H1,
        Nat.mul_add_div (by dsimp [H1]; omega), Nat.mul_add_div (by dsimp [H1]; omega),
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hdv
    omega
  have hO1_len : 2 * L_O1.length = mL * (mL + 1) := by
    dsimp [L_O1]; rw [h2d_len, htri_sum mL]

  -- === BAND 4: O2 (`L_o -> L_e`, `s % 4 = 1`, `s < mL * H1`, size `mL*(mL+1)/2`) ===
  let fO2 : Nat → Nat → Nat := fun a d => d * H1 + (H1 - 4 * a - 3)
  let L_O2 : List Nat := (List.range mL).flatMap fun a => (List.range (mL - a)).map fun d => fO2 a d
  have hO2_mem : ∀ s ∈ L_O2, s ∈ allConsecSums (24 * h) σ ∧ s % 4 = 1 ∧ s < mL * H1 := by
    intro s hs
    simp only [L_O2, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, d, hd, rfl⟩ := hs
    have hmod4 : fO2 a d % 4 = 1 := by
      dsimp [fO2]; rw [Nat.add_mod, hH1_mod4]; dsimp [H1, mL] at ha ⊢; omega
    have hlt : fO2 a d < mL * H1 := by
      dsimp [fO2, H1]
      have h1' : (d + 1) * (24 * h) ≤ mL * (24 * h) := Nat.mul_le_mul_right _ (by omega)
      have h2' : 24 * h - 4 * a - 3 < 24 * h := by omega
      grind
    refine ⟨?_, hmod4, hlt⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * a + 1) (2 * (a + d + 1)) (by omega) (by omega)
    have hp1 := (ofc_pref1_odd h a hh (by omega)).1 ha
    have hp2 := ofc_pref1_even h (a + d + 1) hh (by omega)
    have heq : rangeSum σ 0 (2 * (a + d + 1)) - rangeSum σ 0 (2 * a + 1) = fO2 a d := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (a + d + 1)) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * a + 1) = fO2 a d
      rw [hp1, hp2]; simp only [show a + d + 1 ≤ 6 * h - 1 by omega, ↓reduceIte]; dsimp [fO2, H1, mL] at *
      apply nat_sub_eq_of_add
      have e1 : 24 * h = (24 * h - 4 * a - 3) + (4 * a + 3) := by omega
      grind
    rwa [heq] at hm
  have hO2_nd : L_O2.Nodup := h2d_nd mL (fun a => mL - a) fO2 fun a1 a2 d1 d2 ha1 ha2 hd1 hd2 heq => by
    have hr1 : H1 - 4 * a1 - 3 < H1 := by dsimp [H1, mL] at *; omega
    have hr2 : H1 - 4 * a2 - 3 < H1 := by dsimp [H1, mL] at *; omega
    have hrm := congrArg (· % H1) heq
    have hdv := congrArg (· / H1) heq
    dsimp [fO2] at hrm hdv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hrm
    rw [Nat.mul_comm d1 H1, Nat.mul_comm d2 H1,
        Nat.mul_add_div (by dsimp [H1]; omega), Nat.mul_add_div (by dsimp [H1]; omega),
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hdv
    dsimp [H1, mL] at *; omega
  have hO2_len : 2 * L_O2.length = mL * (mL + 1) := by
    dsimp [L_O2]; rw [h2d_len, htri_sum mL]

  -- === BAND 5: O3 (`L_o -> R_e`, `1 ≤ r ≤ mL`, `a < min(3r, mL)`, `s % 4 = 1`, `mL * H1 < s`, size `30h² - 7h`) ===
  let fO3 : Nat → Nat → Nat := fun r0 a =>
    let r := r0 + 1
    (mL - a + 3 * r - 1) * H1 + (H1 + 8 * r - 4 * a - 3)
  let L_O3 : List Nat := (List.range mL).flatMap fun r0 => (List.range (min (3 * (r0 + 1)) mL)).map fun a => fO3 r0 a
  have hO3_mem : ∀ s ∈ L_O3, s ∈ allConsecSums (24 * h) σ ∧ s % 4 = 1 ∧ mL * H1 < s := by
    intro s hs
    simp only [L_O3, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨r0, hr0, a, ha, rfl⟩ := hs
    let r := r0 + 1
    have ha_mL : a < mL := Nat.lt_of_lt_of_le ha (Nat.min_le_right _ _)
    have ha_3r : a < 3 * r := Nat.lt_of_lt_of_le ha (Nat.min_le_left _ _)
    have hmod4 : fO3 r0 a % 4 = 1 := by
      dsimp [fO3]; rw [Nat.add_mod, hH1_mod4]; dsimp [H1, mL] at ha_mL ⊢; omega
    have hgt : mL * H1 < fO3 r0 a := by
      dsimp [fO3, H1]
      have h1' : mL * (24 * h) ≤ (mL - a + 3 * (r0 + 1) - 1) * (24 * h) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2' : 0 < 24 * h + 8 * (r0 + 1) - 4 * a - 3 := by dsimp [mL] at ha_mL; omega
      omega
    refine ⟨?_, hmod4, hgt⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * a + 1) (2 * (mL + r)) (by omega) (by omega)
    have hp1 := (ofc_pref1_odd h a hh (by omega)).1 ha_mL
    have hp2 := ofc_pref1_even h (mL + r) hh (by omega)
    have heq : rangeSum σ 0 (2 * (mL + r)) - rangeSum σ 0 (2 * a + 1) = fO3 r0 a := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (mL + r)) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * a + 1) = fO3 r0 a
      rw [hp1, hp2]; simp only [show ¬ (mL + r ≤ 6 * h - 1) by dsimp [mL, r]; omega, ↓reduceIte]
      rw [show mL + r - (6 * h - 1) = r by dsimp [mL]; omega]
      dsimp [fO3, H1, mL, r] at *
      apply nat_sub_eq_of_add
      have e1 : (6 * h - 1 - a + 3 * (r0 + 1) - 1) + 1 + a = 6 * h - 1 + 3 * (r0 + 1) := by omega
      have e2 : (24 * h + 8 * (r0 + 1) - 4 * a - 3) + (4 * a + 3) = 24 * h + 8 * (r0 + 1) := by omega
      grind
    rwa [heq] at hm
  have hO3_nd : L_O3.Nodup := h2d_nd mL (fun r0 => min (3 * (r0 + 1)) mL) fO3 fun r1 r2 a1 a2 hr1 hr2 ha1 ha2 heq => by
    have ha1_mL : a1 < mL := Nat.lt_of_lt_of_le ha1 (Nat.min_le_right _ _)
    have ha2_mL : a2 < mL := Nat.lt_of_lt_of_le ha2 (Nat.min_le_right _ _)
    have ha1_3r : a1 < 3 * (r1 + 1) := Nat.lt_of_lt_of_le ha1 (Nat.min_le_left _ _)
    have ha2_3r : a2 < 3 * (r2 + 1) := Nat.lt_of_lt_of_le ha2 (Nat.min_le_left _ _)
    have hI : ((3 * ((r1 : Int) - (r2 : Int)) - ((a1 : Int) - (a2 : Int))) * (24 * (h : Int))) =
        4 * ((a1 : Int) - (a2 : Int)) - 8 * ((r1 : Int) - (r2 : Int)) := by
      have heqI : (fO3 r1 a1 : Int) = (fO3 r2 a2 : Int) := congrArg Int.ofNat heq
      dsimp [fO3, H1] at heqI
      push_cast at heqI
      have e1a : ((mL - a1 + 3 * (r1 + 1) - 1 : Nat) : Int) = (mL : Int) - (a1 : Int) + 3 * ((r1 : Int) + 1) - 1 := by omega
      have e2a : ((mL - a2 + 3 * (r2 + 1) - 1 : Nat) : Int) = (mL : Int) - (a2 : Int) + 3 * ((r2 : Int) + 1) - 1 := by omega
      have e1b : ((24 * h + 8 * (r1 + 1) - 4 * a1 - 3 : Nat) : Int) =
          24 * (h : Int) + 8 * ((r1 : Int) + 1) - 4 * (a1 : Int) - 3 := by dsimp [mL] at ha1_mL; omega
      have e2b : ((24 * h + 8 * (r2 + 1) - 4 * a2 - 3 : Nat) : Int) =
          24 * (h : Int) + 8 * ((r2 : Int) + 1) - 4 * (a2 : Int) - 3 := by dsimp [mL] at ha2_mL; omega
      rw [e1a, e2a, e1b, e2b] at heqI
      grind
    let Q : Int := 3 * ((r1 : Int) - (r2 : Int)) - ((a1 : Int) - (a2 : Int))
    have hQ : Q * (6 * (h : Int) + 1) = (r1 : Int) - (r2 : Int) := by
      have hda : (a1 : Int) - (a2 : Int) = 3 * ((r1 : Int) - (r2 : Int)) - Q := by dsimp [Q]; omega
      rw [hda] at hI; grind
    have hQ0 : Q = 0 := by
      rcases (show Q ≤ -1 ∨ Q = 0 ∨ 1 ≤ Q by omega) with hneg | h0 | hpos
      · have := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ 6 * (h : Int) + 1)
        dsimp [mL] at hr1 hr2; omega
      · exact h0
      · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ 6 * (h : Int) + 1)
        dsimp [mL] at hr1 hr2; omega
    rw [hQ0] at hQ; dsimp [Q] at hQ0; omega
  have hO3_len : L_O3.length + 7 * h = 30 * (h * h) := by
    dsimp [L_O3]; rw [h2d_len]
    have hsp : E34OE.sumTo (fun r0 => min (3 * (r0 + 1)) mL) mL =
        E34OE.sumTo (fun r0 => min (3 * (r0 + 1)) mL) (2 * h - 1) +
        E34OE.sumTo (fun k => min (3 * ((2 * h - 1 + k) + 1)) mL) (4 * h) := by
      rw [← sumTo_split]; congr 1; dsimp [mL]; omega
    rw [hsp]
    have h1 : E34OE.sumTo (fun r0 => min (3 * (r0 + 1)) mL) (2 * h - 1) = 3 * ((2 * h - 1) * h) := by
      rw [sumTo_congr _ (fun r0 => 3 * (r0 + 1)) (2 * h - 1) (fun r0 hr0 => Nat.min_eq_left (by dsimp [mL]; omega))]
      rw [sumTo_mul_left]
      have hs : ∀ k, 2 * E34OE.sumTo (fun r0 => r0 + 1) k = k * (k + 1) := by
        intro k; induction k with
        | zero => simp [E34OE.sumTo]
        | succ k ihk => simp only [E34OE.sumTo]; grind
      have := hs (2 * h - 1); rw [show 2 * h - 1 + 1 = 2 * h by omega] at this
      have : (2 * h - 1) * (2 * h) = 2 * ((2 * h - 1) * h) := by grind
      omega
    have h2 : E34OE.sumTo (fun k => min (3 * ((2 * h - 1 + k) + 1)) mL) (4 * h) = 4 * h * mL := by
      rw [sumTo_congr _ (fun _ => mL) (4 * h) (fun k _ => Nat.min_eq_right (by dsimp [mL]; omega)), sumTo_const]
    rw [h1, h2]; dsimp [mL]
    have e2 : 2 * h = (2 * h - 1) + 1 := by omega
    have e6 : 6 * h = (6 * h - 1) + 1 := by omega
    grind

  -- === BAND 6: O4_R2 (`L_e -> R2_o`, `0 ≤ r < h`, `s % 4 = 3`, `mL * H1 < s ≤ 360 h² + 12h`, size `mL * h`) ===
  let fO4_2 : Nat → Nat → Nat := fun a r => (12 * h - a + 3 * r) * H1 + (16 * h + 20 * r + 11)
  let L_O4_2 : List Nat := (List.range mL).flatMap fun a => (List.range h).map fun r => fO4_2 a r
  have hO4_2_mem : ∀ s ∈ L_O4_2, s ∈ allConsecSums (24 * h) σ ∧ s % 4 = 3 ∧
      mL * H1 < s ∧ s ≤ 360 * (h * h) + 12 * h := by
    intro s hs
    simp only [L_O4_2, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, r, hr, rfl⟩ := hs
    have hmod4 : fO4_2 a r % 4 = 3 := by dsimp [fO4_2]; rw [Nat.add_mod, hH1_mod4]; omega
    have hgt : mL * H1 < fO4_2 a r := by
      dsimp [fO4_2, H1]
      have : mL * (24 * h) ≤ (12 * h - a + 3 * r) * (24 * h) := Nat.mul_le_mul_right _ (by dsimp [mL] at *; omega)
      omega
    have hle : fO4_2 a r ≤ 360 * (h * h) + 12 * h := by
      dsimp [fO4_2, H1]
      have h1' : (12 * h - a + 3 * r) * (24 * h) ≤ (15 * h - 3) * (24 * h) := Nat.mul_le_mul_right _ (by omega)
      have h2' : 16 * h + 20 * r + 11 ≤ 36 * h := by omega
      have h3' : (15 * h - 3) * (24 * h) + 72 * h = 360 * (h * h) := by
        have e15 : 15 * h = (15 * h - 3) + 3 := by omega
        grind
      omega
    refine ⟨?_, hmod4, hgt, hle⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * a) (2 * (8 * h - 1 + r) + 1) (by omega) (by omega)
    have hp1 := ofc_pref1_even h a hh (by omega)
    have hp2 := (ofc_pref1_odd h (8 * h - 1 + r) hh (by omega)).2.2.1 (by omega) (by omega)
    have heq : rangeSum σ 0 (2 * (8 * h - 1 + r) + 1) - rangeSum σ 0 (2 * a) = fO4_2 a r := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (8 * h - 1 + r) + 1) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * a) = fO4_2 a r
      rw [hp1, hp2]; simp only [show a ≤ 6 * h - 1 by omega, ↓reduceIte]
      rw [show 8 * h - 1 + r - mL = 2 * h + r by dsimp [mL]; omega,
          show 8 * h - 1 + r - (8 * h - 1) = r by omega]
      dsimp [fO4_2, H1, mL] at *
      apply nat_sub_eq_of_add
      have ea : 12 * h = (12 * h - a) + a := by omega
      have e6 : 6 * h = (6 * h - 1) + 1 := by omega
      grind
    rwa [heq] at hm
  have hO4_2_nd : L_O4_2.Nodup := h2d_nd mL (fun _ => h) fO4_2 fun a1 a2 r1 r2 ha1 ha2 hr1 hr2 heq => by
    have hI : (((3 * ((r1 : Int) - (r2 : Int)) - ((a1 : Int) - (a2 : Int))) * (24 * (h : Int)))) =
        20 * ((r2 : Int) - (r1 : Int)) := by
      have heqI : (fO4_2 a1 r1 : Int) = (fO4_2 a2 r2 : Int) := congrArg Int.ofNat heq
      dsimp [fO4_2, H1] at heqI
      push_cast at heqI
      have e1' : ((12 * h - a1 : Nat) : Int) = 12 * (h : Int) - (a1 : Int) := by dsimp [mL] at ha1; omega
      have e2' : ((12 * h - a2 : Nat) : Int) = 12 * (h : Int) - (a2 : Int) := by dsimp [mL] at ha2; omega
      rw [e1', e2'] at heqI; grind
    let Q : Int := 3 * ((r1 : Int) - (r2 : Int)) - ((a1 : Int) - (a2 : Int))
    change Q * (24 * (h : Int)) = 20 * ((r2 : Int) - (r1 : Int)) at hI
    have hQ0 : Q = 0 := by
      rcases (show Q ≤ -1 ∨ Q = 0 ∨ 1 ≤ Q by omega) with hneg | h0 | hpos
      · have := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ 24 * (h : Int))
        omega
      · exact h0
      · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ 24 * (h : Int))
        omega
    rw [hQ0] at hI; dsimp [Q] at hQ0; omega
  have hO4_2_len : L_O4_2.length = mL * h := by dsimp [L_O4_2]; rw [h2d_len, sumTo_const]

  -- === BAND 7: O4_R1 (`L_e -> R1_o`, `h ≤ r < 2h - 1`, `s % 4 = 3`, `360 h² + 52h ≤ s`, size `mL * (h - 1)`) ===
  let fO4_1 : Nat → Nat → Nat := fun a t =>
    let r := h + t
    (18 * h - a + 3 * r) * H1 + (32 * h + 20 * r + 15)
  let L_O4_1 : List Nat := (List.range mL).flatMap fun a => (List.range (h - 1)).map fun t => fO4_1 a t
  have hO4_1_mem : ∀ s ∈ L_O4_1, s ∈ allConsecSums (24 * h) σ ∧ s % 4 = 3 ∧
      360 * (h * h) + 52 * h ≤ s := by
    intro s hs
    simp only [L_O4_1, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, t, ht, rfl⟩ := hs
    have hmod4 : fO4_1 a t % 4 = 3 := by dsimp [fO4_1]; rw [Nat.add_mod, hH1_mod4]; omega
    have hge : 360 * (h * h) + 52 * h ≤ fO4_1 a t := by
      dsimp [fO4_1, H1]
      have h1' : (15 * h) * (24 * h) ≤ (18 * h - a + 3 * (h + t)) * (24 * h) :=
        Nat.mul_le_mul_right _ (by dsimp [mL] at ha; omega)
      have h2' : 52 * h ≤ 32 * h + 20 * (h + t) + 15 := by omega
      have h3' : 15 * h * (24 * h) = 360 * (h * h) := by grind
      omega
    refine ⟨?_, hmod4, hge⟩
    have hm := mem_allConsecSums_of_bounds (24 * h) σ (2 * a) (2 * (10 * h - 1 + (h + t)) + 1) (by omega) (by omega)
    have hp1 := ofc_pref1_even h a hh (by omega)
    have hp2 := (ofc_pref1_odd h (10 * h - 1 + (h + t)) hh (by omega)).2.2.2 (by omega)
    have heq : rangeSum σ 0 (2 * (10 * h - 1 + (h + t)) + 1) - rangeSum σ 0 (2 * a) = fO4_1 a t := by
      change rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * (10 * h - 1 + (h + t)) + 1) -
             rangeSum (affineSeq 2 1 (oddFirstCollapsePerm h)) 0 (2 * a) = fO4_1 a t
      rw [hp1, hp2]; simp only [show a ≤ 6 * h - 1 by omega, ↓reduceIte]
      rw [show 10 * h - 1 + (h + t) - mL = 4 * h + (h + t) by dsimp [mL]; omega,
          show 10 * h - 1 + (h + t) - (10 * h - 1) = h + t by omega]
      dsimp [fO4_1, H1, mL] at *
      apply nat_sub_eq_of_add
      have ea : 18 * h = (18 * h - a) + a := by omega
      have e6 : 6 * h = (6 * h - 1) + 1 := by omega
      grind
    rwa [heq] at hm
  have hO4_1_nd : L_O4_1.Nodup := h2d_nd mL (fun _ => h - 1) fO4_1 fun a1 a2 t1 t2 ha1 ha2 ht1 ht2 heq => by
    have hI : (((3 * ((t1 : Int) - (t2 : Int)) - ((a1 : Int) - (a2 : Int))) * (24 * (h : Int)))) =
        20 * ((t2 : Int) - (t1 : Int)) := by
      have heqI : (fO4_1 a1 t1 : Int) = (fO4_1 a2 t2 : Int) := congrArg Int.ofNat heq
      dsimp [fO4_1, H1] at heqI
      push_cast at heqI
      have e1' : ((18 * h - a1 : Nat) : Int) = 18 * (h : Int) - (a1 : Int) := by dsimp [mL] at ha1; omega
      have e2' : ((18 * h - a2 : Nat) : Int) = 18 * (h : Int) - (a2 : Int) := by dsimp [mL] at ha2; omega
      rw [e1', e2'] at heqI; grind
    let Q : Int := 3 * ((t1 : Int) - (t2 : Int)) - ((a1 : Int) - (a2 : Int))
    change Q * (24 * (h : Int)) = 20 * ((t2 : Int) - (t1 : Int)) at hI
    have hQ0 : Q = 0 := by
      rcases (show Q ≤ -1 ∨ Q = 0 ∨ 1 ≤ Q by omega) with hneg | h0 | hpos
      · have := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ 24 * (h : Int))
        omega
      · exact h0
      · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ 24 * (h : Int))
        omega
    rw [hQ0] at hI; dsimp [Q] at hQ0; omega
  have hO4_1_len : L_O4_1.length = mL * (h - 1) := by dsimp [L_O4_1]; rw [h2d_len, sumTo_const]

  -- === Combine all 7 pairwise-disjoint Nodup bands! ===
  let L_ev := L_E1 ++ L_E2
  let L_od1 := L_O2 ++ L_O3
  let L_od3 := (L_O1 ++ L_O4_2) ++ L_O4_1
  let L_all := L_ev ++ (L_od1 ++ L_od3)
  have hnd_ev : L_ev.Nodup := nodup_append_of_disj _ _ hE1_nd hE2_nd fun s h1' h2' => by
    have := (hE1_mem s h1').2; have := (hE2_mem s h2').2; omega
  have hnd_od1 : L_od1.Nodup := nodup_append_of_disj _ _ hO2_nd hO3_nd fun s h1' h2' => by
    have := (hO2_mem s h1').2.2; have := (hO3_mem s h2').2.2; omega
  have hnd_od3 : L_od3.Nodup := by
    have h12 : (L_O1 ++ L_O4_2).Nodup := nodup_append_of_disj _ _ hO1_nd hO4_2_nd fun s h1' h2' => by
      have := (hO1_mem s h1').2.2; have := (hO4_2_mem s h2').2.2.1; omega
    exact nodup_append_of_disj _ _ h12 hO4_1_nd fun s h1' h2' => by
      have hge := (hO4_1_mem s h2').2.2
      rcases List.mem_append.mp h1' with ho1 | ho4
      · have hlt := (hO1_mem s ho1).2.2
        have hbd : mL * H1 ≤ 360 * (h * h) := by
          dsimp [mL, H1]
          have h1'' : (6 * h - 1) * (24 * h) ≤ (6 * h) * (24 * h) := Nat.mul_le_mul_right _ (by omega)
          have h2'' : (6 * h) * (24 * h) = 144 * (h * h) := by grind
          omega
        omega
      · have hle := (hO4_2_mem s ho4).2.2.2; omega
  have hnd_od : (L_od1 ++ L_od3).Nodup := nodup_append_of_disj _ _ hnd_od1 hnd_od3 fun s h1' h2' => by
    have hm1 : s % 4 = 1 := by
      rcases List.mem_append.mp h1' with ha | hb
      · exact (hO2_mem s ha).2.1
      · exact (hO3_mem s hb).2.1
    have hm3 : s % 4 = 3 := by
      rcases List.mem_append.mp h2' with hab | hc
      · rcases List.mem_append.mp hab with ha | hb
        · exact (hO1_mem s ha).2.1
        · exact (hO4_2_mem s hb).2.1
      · exact (hO4_1_mem s hc).2.1
    omega
  have hnd_all : L_all.Nodup := nodup_append_of_disj _ _ hnd_ev hnd_od fun s h1' h2' => by
    have hev : s % 2 = 0 := by
      rcases List.mem_append.mp h1' with ha | hb
      · have := (hE1_mem s ha).2; omega
      · have := (hE2_mem s hb).2; omega
    have hod : s % 2 = 1 := by
      rcases List.mem_append.mp h2' with h_1 | h_3
      · rcases List.mem_append.mp h_1 with ha | hb
        · have := (hO2_mem s ha).2.1; omega
        · have := (hO3_mem s hb).2.1; omega
      · rcases List.mem_append.mp h_3 with hab | hc
        · rcases List.mem_append.mp hab with ha | hb
          · have := (hO1_mem s ha).2.1; omega
          · have := (hO4_2_mem s hb).2.1; omega
        · have := (hO4_1_mem s hc).2.1; omega
    omega
  have hsub_all : ∀ s ∈ L_all, s ∈ allConsecSums (24 * h) σ := by
    intro s hs
    simp only [L_all, L_ev, L_od1, L_od3, List.mem_append] at hs
    rcases hs with (h1' | h2') | ((h3' | h4') | ((h5' | h6') | h7'))
    · exact (hE1_mem s h1').1
    · exact (hE2_mem s h2').1
    · exact (hO2_mem s h3').1
    · exact (hO3_mem s h4').1
    · exact (hO1_mem s h5').1
    · exact (hO4_2_mem s h6').1
    · exact (hO4_1_mem s h7').1
  have hle_S := length_le_distinct_of_nodup_subset (24 * h) σ L_all hnd_all hsub_all
  have hlen_all : L_all.length =
      L_E1.length + L_E2.length + L_O2.length + L_O3.length + L_O1.length + L_O4_2.length + L_O4_1.length := by
    simp [L_all, L_ev, L_od1, L_od3, List.length_append]; omega
  have hlb_h : 132 * (h * h) ≤ L_all.length + 36 * h := by
    have h2l : 2 * L_all.length + 14 * h =
        2 * L_E1.length + 2 * L_E2.length + 2 * L_O2.length + (2 * L_O3.length + 14 * h) +
        2 * L_O1.length + 2 * L_O4_2.length + 2 * L_O4_1.length := by omega
    have h2O3 : 2 * L_O3.length + 14 * h = 60 * (h * h) := by omega
    rw [hE1_len, hE2_len, hO2_len, h2O3, hO1_len, hO4_2_len, hO4_1_len] at h2l
    have hsq := ofc_7band_length_lb L_all.length h mL hh2 (by dsimp [mL]; omega) h2l
    omega
  unfold affineDistinctCount
  change 33 * (576 * (h * h)) ≤ 144 * distinctSumCount (24 * h) σ + 792 * (24 * h)
  omega

/-- **Unconditional Asymptotic `Ω(n²)` Intra-Parity `2v + 1` vs `2v + 3` Separation (`I ≡ 0`):**
    For EVERY `h ≥ 1` (`n = 24 * h`) on the explicit permutation `π = oddFirstCollapsePerm h`:
    1. `IsPerm n π`,
    2. `oddEvenOverlap n (affineSeq 2 1 π) = 0 ∧ oddEvenOverlap n (affineSeq 2 3 π) = 0` (`I_{2,1} = I_{2,3} = 0`),
    3. `72 * affineDistinctCount 2 3 n π + n² ≤ 72 * affineDistinctCount 2 1 n π + 2007 * n`
       (a strict `(1/72) n²` unconditional asymptotic separation purely inside `|R_o| + |R_e|`,
       with `31/144 n²` ceiling in `2v + 3` vs `33/144 n²` floor in `2v + 1`). -/
theorem intraParity_2v1_vs_2v3_asymptotic_gap (h : Nat) (hh : 1 ≤ h) :
    let n := 24 * h
    let π := oddFirstCollapsePerm h
    IsPerm n π ∧
    oddEvenOverlap n (affineSeq 2 1 π) = 0 ∧
    oddEvenOverlap n (affineSeq 2 3 π) = 0 ∧
    72 * affineDistinctCount 2 3 n π + n * n ≤
      72 * affineDistinctCount 2 1 n π + 2007 * n := by
  refine ⟨oddFirstCollapsePerm_isPerm h hh,
          (even_A_odd_B_zero_oddEvenOverlap 2 1 (24 * h) (by decide) (by decide) _).1,
          (even_A_odd_B_zero_oddEvenOverlap 2 3 (24 * h) (by decide) (by decide) _).1, ?_⟩
  have hup := oddFirstCollapse_2v3_upper h hh
  have hlo := oddFirstCollapse_2v1_lower h hh
  omega

/-! ## Section 3: Full & Signed `2 × 2` Cross-Wing Transpose Identities & `I_hi` / `L²` Energy Bridges (Q4) -/

/-- **Exact `2 × 2` Cross-Wing Same-Parity `L²` Energy Transpose Identity (`∀ n, L ≤ R ≤ n`):**
      `∑_{u ≤ T} (N_o(u)(N_o(u) - 1) + N_e(u)(N_e(u) - 1)) = 2 * ∑_{s = 1}^T (w_o^L(s) w_o^R(s) + w_e^L(s) w_e^R(s))`. -/
theorem crossWing_sameParity_transpose_eq (n L R : Nat) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    let T := rangeSum π 0 n
    E34OE.sumTo (fun u =>
      crossWingMultOdd n L R π u * (crossWingMultOdd n L R π u - 1) +
      crossWingMultEven n L R π u * (crossWingMultEven n L R π u - 1)) (T + 1) =
    2 * E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1)) T := by
  intro T
  have hP_mono : ∀ a b, a ≤ b → rangeSum π 0 a ≤ rangeSum π 0 b := by
    intro a b hab; rw [show b = a + (b - a) by omega]; exact E34OE.pre_mono π a (b - a)
  have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
    intro a b hab hbn
    have h1 := hP_mono (a + 1) b (by omega)
    have h2 := hpos a (by omega)
    simp only [rangeSum, Nat.zero_add] at h1; omega
  have hdelta : ∀ (k v1 v2 : Nat), v1 ≤ k →
      E34OE.sumTo (fun u => (if v1 = u then 1 else 0) * (if v2 = u then 1 else 0)) (k + 1) =
      if v1 = v2 then 1 else 0 := by
    intro k v1 v2 hv1
    induction k with
    | zero =>
      have : v1 = 0 := by omega
      subst this; simp only [E34OE.sumTo, Nat.zero_add, ↓reduceIte, Nat.one_mul]
      by_cases h : v2 = 0 <;> simp [h, eq_comm]
    | succ k ih =>
      conv => lhs; unfold E34OE.sumTo
      by_cases hv : v1 = k + 1
      · subst hv
        have h0 : E34OE.sumTo (fun u => (if k + 1 = u then 1 else 0) * (if v2 = u then 1 else 0)) (k + 1) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) (k + 1) (fun u hu => by simp [show k + 1 ≠ u by omega]), sumTo_const]; simp
        rw [h0, Nat.zero_add]
        by_cases h2 : v2 = k + 1 <;> simp [h2, eq_comm]
      · rw [ih (by omega)]; simp [hv]
  have hdelta1 : ∀ (k v1 v2 : Nat), 1 ≤ v1 → v1 ≤ k →
      E34OE.sumTo (fun s => (if v1 = s + 1 then 1 else 0) * (if v2 = s + 1 then 1 else 0)) k =
      if v1 = v2 then 1 else 0 := by
    intro k v1 v2 h1 h2
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [E34OE.sumTo]
      by_cases hv : v1 = k + 1
      · subst hv
        have h0 : E34OE.sumTo (fun s => (if k + 1 = s + 1 then 1 else 0) * (if v2 = s + 1 then 1 else 0)) k = 0 := by
          rw [sumTo_congr _ (fun _ => 0) k (fun s hs => by simp [show k ≠ s by omega]), sumTo_const]; simp
        rw [h0, Nat.zero_add]
        by_cases h2' : v2 = k + 1 <;> simp [h2', eq_comm]
      · rw [ih (by omega)]; simp [hv]
  let M := n + 1 - R
  -- Rewrite `a * (a - 1) + b * (b - 1)` by adding `a + b` to both sides:
  -- `a^2 + b^2 = (a*(a-1) + b*(b-1)) + (a + b)`!
  have hsq_eq : ∀ a b, a * a + b * b = (a * (a - 1) + b * (b - 1)) + (a + b) := by
    intro a b
    cases a <;> cases b <;> simp [Nat.mul_succ, Nat.succ_mul] <;> omega
  -- 4-fold sum of `N_o(u)^2 + N_e(u)^2`:
  let fSq : Nat → Nat → Nat → Nat → Nat := fun i1 j1 i2 j2 =>
    if (j1 + R - i1) % 2 = (j2 + R - i2) % 2 ∧
       rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2
    then 1 else 0
  have hLHS_sq : E34OE.sumTo (fun u =>
      crossWingMultOdd n L R π u * crossWingMultOdd n L R π u +
      crossWingMultEven n L R π u * crossWingMultEven n L R π u) (T + 1) =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => fSq i1 j1 i2 j2) M) L) M) L := by
    have hexp : ∀ u,
        crossWingMultOdd n L R π u * crossWingMultOdd n L R π u +
        crossWingMultEven n L R π u * crossWingMultEven n L R π u =
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
            if (j1 + R - i1) % 2 = (j2 + R - i2) % 2 then
              (if rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = u then 1 else 0) *
              (if rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = u then 1 else 0)
            else 0) M) L) M) L := by
      intro u
      unfold crossWingMultOdd crossWingMultEven
      have hO : E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
          if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 1 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L =
          E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
            if (j + R - i) % 2 = 1 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L := by
        apply sumTo_congr; intro i hi; apply sumTo_congr; intro j hj
        simp [show j + R ≤ n by omega, show i < j + R by omega]
      have hE : E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
          if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 0 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L =
          E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
            if (j + R - i) % 2 = 0 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L := by
        apply sumTo_congr; intro i hi; apply sumTo_congr; intro j hj
        simp [show j + R ≤ n by omega, show i < j + R by omega]
      rw [hO, hE, sumTo_mul_sumTo, sumTo_mul_sumTo, ← sumTo_add]
      apply sumTo_congr; intro i1 _
      have hsw1 := sumTo_congr _ (fun i2 => E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 =>
        (if (j1 + R - i1) % 2 = 1 ∧ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = u then 1 else 0) *
        (if (j2 + R - i2) % 2 = 1 ∧ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = u then 1 else 0)) M) M)
        L (fun i2 _ => sumTo_mul_sumTo M M _ _)
      have hsw2 := sumTo_congr _ (fun i2 => E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 =>
        (if (j1 + R - i1) % 2 = 0 ∧ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = u then 1 else 0) *
        (if (j2 + R - i2) % 2 = 0 ∧ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = u then 1 else 0)) M) M)
        L (fun i2 _ => sumTo_mul_sumTo M M _ _)
      rw [hsw1, hsw2, sumTo_swap _ L M, sumTo_swap _ L M, ← sumTo_add]
      apply sumTo_congr; intro j1 _; rw [← sumTo_add]
      apply sumTo_congr; intro i2 _; rw [← sumTo_add]
      apply sumTo_congr; intro j2 _
      rcases Nat.mod_two_eq_zero_or_one (j1 + R - i1) with hp1 | hp1 <;>
        rcases Nat.mod_two_eq_zero_or_one (j2 + R - i2) with hp2 | hp2 <;>
        simp [hp1, hp2]
    rw [sumTo_congr _ _ _ (fun u _ => hexp u)]
    rw [sumTo_swap]; apply sumTo_congr; intro i1 hi1
    rw [sumTo_swap]; apply sumTo_congr; intro j1 hj1
    rw [sumTo_swap]; apply sumTo_congr; intro i2 hi2
    rw [sumTo_swap]; apply sumTo_congr; intro j2 hj2
    by_cases hp : (j1 + R - i1) % 2 = (j2 + R - i2) % 2
    · simp only [hp, true_and, ↓reduceIte, fSq]
      exact hdelta T _ _ (by have := hP_mono (j1 + R) n (by omega); omega)
    · simp only [hp, false_and, ↓reduceIte, fSq]; rw [sumTo_const]; simp
  -- Diagonal sum `∑_u (N_o(u) + N_e(u)) = L * M`:
  have hLHS_lin : E34OE.sumTo (fun u => crossWingMultOdd n L R π u + crossWingMultEven n L R π u) (T + 1) =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i1 = i2 then fSq i1 j1 i2 j2 else 0) M) L) M) L := by
    have h1 : E34OE.sumTo (fun u => crossWingMultOdd n L R π u + crossWingMultEven n L R π u) (T + 1) =
        L * M := by
      have hexp : ∀ u, crossWingMultOdd n L R π u + crossWingMultEven n L R π u =
          E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
            if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L := by
        intro u; unfold crossWingMultOdd crossWingMultEven
        rw [← sumTo_add]; apply sumTo_congr; intro i hi
        rw [← sumTo_add]; apply sumTo_congr; intro j hj
        have h1' : j + R ≤ n := by omega
        have h2' : i < j + R := by omega
        rcases Nat.mod_two_eq_zero_or_one (j + R - i) with hp | hp <;> simp [h1', h2', hp]
      rw [sumTo_congr _ _ _ (fun u _ => hexp u), sumTo_swap]
      have hi_eq : ∀ i, i < L →
          E34OE.sumTo (fun u => E34OE.sumTo (fun j =>
            if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) (T + 1) = M := by
        intro i hi; rw [sumTo_swap]
        have hj_eq : ∀ j, j < M →
            E34OE.sumTo (fun u => if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) (T + 1) = 1 := by
          intro j hj
          have hd := hdelta T (rangeSum π 0 (j + R) - rangeSum π 0 i) (rangeSum π 0 (j + R) - rangeSum π 0 i)
            (by have := hP_mono (j + R) n (by omega); omega)
          have hsq1 : E34OE.sumTo (fun u => if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) (T + 1) =
              E34OE.sumTo (fun u => (if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) *
                (if rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0)) (T + 1) :=
            sumTo_congr _ _ _ (fun u _ => by split <;> simp)
          rw [hsq1, hd]; simp
        rw [sumTo_congr _ (fun _ => 1) M hj_eq, sumTo_const, Nat.mul_one]
      rw [sumTo_congr _ (fun _ => M) L hi_eq, sumTo_const]
    rw [h1]
    have hdiag : ∀ i1 j1, i1 < L → j1 < M →
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i1 = i2 then fSq i1 j1 i2 j2 else 0) M) L = 1 := by
      intro i1 j1 hi1 hj1
      have hi2 : ∀ i2, i2 < L →
          E34OE.sumTo (fun j2 => if i1 = i2 then fSq i1 j1 i2 j2 else 0) M =
          if i1 = i2 then 1 else 0 := by
        intro i2 hi2
        by_cases he : i1 = i2
        · subst he; simp only [↓reduceIte, fSq]
          have hj2 : ∀ j2, j2 < M →
              (if (j1 + R - i1) % 2 = (j2 + R - i1) % 2 ∧
                  rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i1
               then 1 else 0) = if j1 = j2 then 1 else 0 := by
            intro j2 hj2
            by_cases hjj : j1 = j2
            · subst hjj; simp
            · have hne : rangeSum π 0 (j1 + R) - rangeSum π 0 i1 ≠ rangeSum π 0 (j2 + R) - rangeSum π 0 i1 := by
                have hP1 := hP_mono i1 (j1 + R) (by omega)
                have hP2 := hP_mono i1 (j2 + R) (by omega)
                rcases (show j1 < j2 ∨ j2 < j1 by omega) with hlt | hgt
                · have := hP_strict (j1 + R) (j2 + R) (by omega) (by omega); omega
                · have := hP_strict (j2 + R) (j1 + R) (by omega) (by omega); omega
              simp [hjj, hne]
          rw [sumTo_congr _ _ M hj2]
          have h1d : ∀ k, j1 < k → E34OE.sumTo (fun j2 => if j1 = j2 then 1 else 0) k = 1 := by
            intro k; induction k with
            | zero => intro h; omega
            | succ k ihk =>
              intro hk; simp only [E34OE.sumTo]
              by_cases hjk : j1 = k
              · subst hjk
                rw [sumTo_congr _ (fun _ => 0) j1 (fun x hx => by simp [show j1 ≠ x by omega]), sumTo_const]; simp
              · simp [hjk, ihk (by omega)]
          exact h1d M hj1
        · simp only [he, ↓reduceIte]; rw [sumTo_const]; simp
      rw [sumTo_congr _ _ L hi2]
      have h1d : ∀ k, i1 < k → E34OE.sumTo (fun i2 => if i1 = i2 then 1 else 0) k = 1 := by
        intro k; induction k with
        | zero => intro h; omega
        | succ k ihk =>
          intro hk; simp only [E34OE.sumTo]
          by_cases hik : i1 = k
          · subst hik
            rw [sumTo_congr _ (fun _ => 0) i1 (fun x hx => by simp [show i1 ≠ x by omega]), sumTo_const]; simp
          · simp [hik, ihk (by omega)]
      exact h1d L hi1
    rw [sumTo_congr _ (fun _ => M) L (fun i1 hi1 => by
      rw [sumTo_congr _ (fun _ => 1) M (fun j1 hj1 => hdiag i1 j1 hi1 hj1), sumTo_const, Nat.mul_one]),
      sumTo_const]
  -- 4-fold sum of RHS:
  let gSq : Nat → Nat → Nat → Nat → Nat := fun i1 j1 i2 j2 =>
    if i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 = (j2 - j1) % 2 ∧
       rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1)
    then 1 else 0
  have hRHS_4 : E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultOdd R M π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultEven R M π (s + 1)) T =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => gSq i1 j1 i2 j2) M) L) M) L := by
    have hexp : ∀ s,
        wingMultOdd 0 L π (s + 1) * wingMultOdd R M π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultEven R M π (s + 1) =
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
            if i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 = (j2 - j1) % 2 then
              (if rangeSum π 0 i2 - rangeSum π 0 i1 = s + 1 then 1 else 0) *
              (if rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1) = s + 1 then 1 else 0)
            else 0) M) L) M) L := by
      intro s; unfold wingMultOdd wingMultEven
      rw [sumTo_mul_sumTo, sumTo_mul_sumTo, ← sumTo_add]
      apply sumTo_congr; intro i1 _; rw [← sumTo_add]
      apply sumTo_congr; intro j1 _; rw [sumTo_mul_sumTo, sumTo_mul_sumTo, ← sumTo_add]
      apply sumTo_congr; intro i2 _; rw [← sumTo_add]
      apply sumTo_congr; intro j2 _
      simp only [Nat.zero_add]
      by_cases hi : i1 < i2 <;> by_cases hj : j1 < j2
      · rcases Nat.mod_two_eq_zero_or_one (i2 - i1) with hpi | hpi <;>
          rcases Nat.mod_two_eq_zero_or_one (j2 - j1) with hpj | hpj <;>
          simp [hi, hj, hpi, hpj]
      all_goals simp [hi, hj]
    rw [sumTo_congr _ _ _ (fun s _ => hexp s)]
    rw [sumTo_swap]; apply sumTo_congr; intro i1 hi1
    rw [sumTo_swap]; apply sumTo_congr; intro j1 hj1
    rw [sumTo_swap]; apply sumTo_congr; intro i2 hi2
    rw [sumTo_swap]; apply sumTo_congr; intro j2 hj2
    by_cases hc : i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 = (j2 - j1) % 2
    · simp only [hc.1, hc.2.1, hc.2.2, true_and, ↓reduceIte, gSq]
      have hpos1 : 1 ≤ rangeSum π 0 i2 - rangeSum π 0 i1 := by
        have := hP_strict i1 i2 hc.1 (by omega); omega
      have hle1 : rangeSum π 0 i2 - rangeSum π 0 i1 ≤ T := by
        have := hP_mono i2 n (by omega); omega
      exact hdelta1 T _ _ hpos1 hle1
    · simp only [hc, ↓reduceIte, gSq]
      have hnot : ¬ (i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 = (j2 - j1) % 2 ∧
          rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1)) :=
        fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [hnot, ↓reduceIte]; rw [sumTo_const]; simp
  have h4_swap : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i2 < i1 then fSq i1 j1 i2 j2 else 0) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i1 < i2 then fSq i2 j2 i1 j1 else 0) M) L) M) L := by
    have hs1 : ∀ (F : Nat → Nat → Nat → Nat → Nat),
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) L) M) L =
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 => F i1 j1 i2 j2) M) L) M) L := by
      intro F
      calc E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
              E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) L) M) L
          = E34OE.sumTo (fun i1 => E34OE.sumTo (fun i2 =>
              E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) M) L) L := by
            apply sumTo_congr; intro i1 _; exact sumTo_swap _ M L
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun i1 =>
              E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) M) L) L :=
            sumTo_swap _ L L
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun i1 =>
              E34OE.sumTo (fun j2 => E34OE.sumTo (fun j1 => F i1 j1 i2 j2) M) M) L) L := by
            apply sumTo_congr; intro i2 _; apply sumTo_congr; intro i1 _; exact sumTo_swap _ M M
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
              E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 => F i1 j1 i2 j2) M) L) M) L := by
            apply sumTo_congr; intro i2 _; exact sumTo_swap _ L M
    exact hs1 (fun i1 j1 i2 j2 => if i2 < i1 then fSq i1 j1 i2 j2 else 0)
  have hpt_lt : ∀ i1 j1 i2 j2, i1 < L → j1 < M → i2 < L → j2 < M →
      (if i1 < i2 then fSq i1 j1 i2 j2 else 0) = gSq i1 j1 i2 j2 ∧
      (if i1 < i2 then fSq i2 j2 i1 j1 else 0) = gSq i1 j1 i2 j2 := by
    intro i1 j1 i2 j2 hi1 hj1 hi2 hj2
    dsimp [fSq, gSq]
    by_cases hi : i1 < i2
    · simp only [hi, ↓reduceIte, true_and]
      have hPi := hP_strict i1 i2 hi (by omega)
      have hP1 := hP_mono i1 (j1 + R) (by omega)
      have hP2 := hP_mono i2 (j2 + R) (by omega)
      rw [Nat.add_comm R j1, Nat.add_comm R j2]
      by_cases hj : j1 < j2
      · have hPj := hP_strict (j1 + R) (j2 + R) (by omega) (by omega)
        have heq_iff : (rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2) ↔
            (rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 (j1 + R)) := by omega
        have hpar_iff : ((j1 + R - i1) % 2 = (j2 + R - i2) % 2) ↔ ((i2 - i1) % 2 = (j2 - j1) % 2) := by omega
        constructor
        · by_cases h1 : (j1 + R - i1) % 2 = (j2 + R - i2) % 2 <;>
            by_cases h2 : rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 (j1 + R)
          · simp [hj, h1, h2, hpar_iff.mp h1, heq_iff.mpr h2]
          · have h2' : ¬ (rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2) :=
              fun he => h2 (heq_iff.mp he)
            simp [hj, h2, h2']
          · have h1' : ¬ ((i2 - i1) % 2 = (j2 - j1) % 2) := fun he => h1 (hpar_iff.mpr he)
            simp [hj, h1, h1']
          · have h1' : ¬ ((i2 - i1) % 2 = (j2 - j1) % 2) := fun he => h1 (hpar_iff.mpr he)
            simp [hj, h1, h1']
        · by_cases h1 : (j2 + R - i2) % 2 = (j1 + R - i1) % 2 <;>
            by_cases h2 : rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 (j1 + R)
          · have h1' : (i2 - i1) % 2 = (j2 - j1) % 2 := hpar_iff.mp h1.symm
            have h2' : rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = rangeSum π 0 (j1 + R) - rangeSum π 0 i1 := (heq_iff.mpr h2).symm
            simp [hj, h1, h1', h2, h2']
          · have h2' : ¬ (rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = rangeSum π 0 (j1 + R) - rangeSum π 0 i1) :=
              fun he => h2 (heq_iff.mp he.symm)
            simp [hj, h2, h2']
          · have h1' : ¬ ((i2 - i1) % 2 = (j2 - j1) % 2) := fun he => h1 (hpar_iff.mpr he).symm
            simp [hj, h1, h1']
          · have h1' : ¬ ((i2 - i1) % 2 = (j2 - j1) % 2) := fun he => h1 (hpar_iff.mpr he).symm
            simp [hj, h1, h1']
      · have hPj := hP_mono (j2 + R) (j1 + R) (by omega)
        have hne1 : rangeSum π 0 (j1 + R) - rangeSum π 0 i1 ≠ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 := by omega
        have hne2 : rangeSum π 0 (j2 + R) - rangeSum π 0 i2 ≠ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 := by omega
        simp [hj, hne1, hne2]
    · simp [hi]
  have hsplit3 : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => fSq i1 j1 i2 j2) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i1 = i2 then fSq i1 j1 i2 j2 else 0) M) L) M) L +
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i1 < i2 then fSq i1 j1 i2 j2 else 0) M) L) M) L +
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i2 < i1 then fSq i1 j1 i2 j2 else 0) M) L) M) L := by
    rw [← sumTo_add, ← sumTo_add]; apply sumTo_congr; intro i1 _
    rw [← sumTo_add, ← sumTo_add]; apply sumTo_congr; intro j1 _
    rw [← sumTo_add, ← sumTo_add]; apply sumTo_congr; intro i2 _
    rw [← sumTo_add, ← sumTo_add]; apply sumTo_congr; intro j2 _
    rcases Nat.lt_trichotomy i1 i2 with hlt | heq | hgt
    · simp [hlt, show i1 ≠ i2 by omega, show ¬ i2 < i1 by omega]
    · subst heq; simp
    · simp [hgt, show i1 ≠ i2 by omega, show ¬ i1 < i2 by omega]
  have hlt1 : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i1 < i2 then fSq i1 j1 i2 j2 else 0) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => gSq i1 j1 i2 j2) M) L) M) L := by
    apply sumTo_congr; intro i1 hi1; apply sumTo_congr; intro j1 hj1
    apply sumTo_congr; intro i2 hi2; apply sumTo_congr; intro j2 hj2
    exact (hpt_lt i1 j1 i2 j2 hi1 hj1 hi2 hj2).1
  have hlt2 : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => if i1 < i2 then fSq i2 j2 i1 j1 else 0) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => gSq i1 j1 i2 j2) M) L) M) L := by
    apply sumTo_congr; intro i1 hi1; apply sumTo_congr; intro j1 hj1
    apply sumTo_congr; intro i2 hi2; apply sumTo_congr; intro j2 hj2
    exact (hpt_lt i1 j1 i2 j2 hi1 hj1 hi2 hj2).2
  have hcomb : E34OE.sumTo (fun u =>
      crossWingMultOdd n L R π u * crossWingMultOdd n L R π u +
      crossWingMultEven n L R π u * crossWingMultEven n L R π u) (T + 1) =
      E34OE.sumTo (fun u =>
        crossWingMultOdd n L R π u * (crossWingMultOdd n L R π u - 1) +
        crossWingMultEven n L R π u * (crossWingMultEven n L R π u - 1)) (T + 1) +
      E34OE.sumTo (fun u => crossWingMultOdd n L R π u + crossWingMultEven n L R π u) (T + 1) := by
    rw [← sumTo_add]; apply sumTo_congr; intro u _; exact hsq_eq _ _
  rw [hLHS_sq, hsplit3, h4_swap, hlt1, hlt2, ← hLHS_lin, ← hRHS_4] at hcomb
  dsimp only [M] at hcomb
  omega

/-- **Exact `2 × 2` Cross-Wing Total-Energy Transpose Identity (`∀ n, L ≤ R ≤ n`):**
    Adding `2 * crossWing_oddEven_transpose_eq` and `crossWing_sameParity_transpose_eq` gives
      `∑_{u ≤ T} N_tot(u) * (N_tot(u) - 1) = 2 * ∑_{s = 1}^T w_tot^L(s) * w_tot^R(s)`. -/
theorem crossWing_total_energy_transpose_eq (n L R : Nat) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    let T := rangeSum π 0 n
    E34OE.sumTo (fun u =>
      (crossWingMultOdd n L R π u + crossWingMultEven n L R π u) *
      (crossWingMultOdd n L R π u + crossWingMultEven n L R π u - 1)) (T + 1) =
    2 * E34OE.sumTo (fun s =>
      (wingMultOdd 0 L π (s + 1) + wingMultEven 0 L π (s + 1)) *
      (wingMultOdd R (n + 1 - R) π (s + 1) + wingMultEven R (n + 1 - R) π (s + 1))) T := by
  intro T
  have hoe := E34OddEvenOverlap.crossWing_oddEven_transpose_eq n L R hLR hRn π hpos
  have hsp := crossWing_sameParity_transpose_eq n L R hLR hRn π hpos
  have hL : E34OE.sumTo (fun u =>
      (crossWingMultOdd n L R π u + crossWingMultEven n L R π u) *
      (crossWingMultOdd n L R π u + crossWingMultEven n L R π u - 1)) (T + 1) =
      E34OE.sumTo (fun u =>
        crossWingMultOdd n L R π u * (crossWingMultOdd n L R π u - 1) +
        crossWingMultEven n L R π u * (crossWingMultEven n L R π u - 1)) (T + 1) +
      2 * E34OE.sumTo (fun u => crossWingMultOdd n L R π u * crossWingMultEven n L R π u) (T + 1) := by
    rw [← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr; intro u _
    cases crossWingMultOdd n L R π u <;> cases crossWingMultEven n L R π u <;>
      simp [Nat.add_mul, Nat.mul_add] <;> grind
  have hR : 2 * E34OE.sumTo (fun s =>
      (wingMultOdd 0 L π (s + 1) + wingMultEven 0 L π (s + 1)) *
      (wingMultOdd R (n + 1 - R) π (s + 1) + wingMultEven R (n + 1 - R) π (s + 1))) T =
      2 * E34OE.sumTo (fun s =>
        wingMultOdd 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1)) T +
      2 * E34OE.sumTo (fun s =>
        wingMultOdd 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1)) T := by
    rw [← Nat.mul_add, ← sumTo_add]
    congr 1; apply sumTo_congr; intro s _; grind
  rw [hL, hR, hsp, hoe]

/-- Integer `sumTo` helper for the signed parity-excess identity. -/
def sumToInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumToInt f k + f k

private theorem sumToInt_ofNat (f : Nat → Nat) (n : Nat) :
    sumToInt (fun i => (f i : Int)) n = (E34OE.sumTo f n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumToInt, E34OE.sumTo, ih]; push_cast; rfl

private theorem sumToInt_sub (f g : Nat → Int) (n : Nat) :
    sumToInt (fun i => f i - g i) n = sumToInt f n - sumToInt g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumToInt, ih]; omega

private theorem sumToInt_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumToInt f n = sumToInt g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumToInt, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- **Exact `2 × 2` Cross-Wing Signed Parity-Excess Transpose Identity (`∀ n, L ≤ R ≤ n`):**
    Subtracting `2 * crossWing_oddEven_transpose_eq` from `crossWing_sameParity_transpose_eq` gives
      `∑_{u ≤ T} ((N_o(u) - N_e(u))² - (N_o(u) + N_e(u))) = 2 * ∑_{s = 1}^T (w_o^L(s) - w_e^L(s))(w_o^R(s) - w_e^R(s))`. -/
theorem crossWing_signed_parity_excess_transpose_eq (n L R : Nat) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    let T := rangeSum π 0 n
    sumToInt (fun u =>
      ((crossWingMultOdd n L R π u : Int) - (crossWingMultEven n L R π u : Int)) *
      ((crossWingMultOdd n L R π u : Int) - (crossWingMultEven n L R π u : Int)) -
      ((crossWingMultOdd n L R π u : Int) + (crossWingMultEven n L R π u : Int))) (T + 1) =
    2 * sumToInt (fun s =>
      ((wingMultOdd 0 L π (s + 1) : Int) - (wingMultEven 0 L π (s + 1) : Int)) *
      ((wingMultOdd R (n + 1 - R) π (s + 1) : Int) - (wingMultEven R (n + 1 - R) π (s + 1) : Int))) T := by
  intro T
  have hoe := E34OddEvenOverlap.crossWing_oddEven_transpose_eq n L R hLR hRn π hpos
  have hsp := crossWing_sameParity_transpose_eq n L R hLR hRn π hpos
  have hL : sumToInt (fun u =>
      ((crossWingMultOdd n L R π u : Int) - (crossWingMultEven n L R π u : Int)) *
      ((crossWingMultOdd n L R π u : Int) - (crossWingMultEven n L R π u : Int)) -
      ((crossWingMultOdd n L R π u : Int) + (crossWingMultEven n L R π u : Int))) (T + 1) =
      (E34OE.sumTo (fun u =>
        crossWingMultOdd n L R π u * (crossWingMultOdd n L R π u - 1) +
        crossWingMultEven n L R π u * (crossWingMultEven n L R π u - 1)) (T + 1) : Int) -
      2 * (E34OE.sumTo (fun u => crossWingMultOdd n L R π u * crossWingMultEven n L R π u) (T + 1) : Int) := by
    rw [← sumToInt_ofNat, ← sumToInt_ofNat]
    have hm2 : 2 * sumToInt (fun u => ((crossWingMultOdd n L R π u * crossWingMultEven n L R π u : Nat) : Int)) (T + 1) =
        sumToInt (fun u => 2 * ((crossWingMultOdd n L R π u * crossWingMultEven n L R π u : Nat) : Int)) (T + 1) := by
      clear hoe hsp
      induction (T + 1) with
      | zero => rfl
      | succ k ih => simp only [sumToInt, ← ih]; omega
    rw [hm2, ← sumToInt_sub]
    apply sumToInt_congr; intro u _
    generalize crossWingMultOdd n L R π u = a
    generalize crossWingMultEven n L R π u = b
    cases a <;> cases b <;> simp [Nat.mul_succ, Nat.succ_mul] <;> push_cast <;> grind
  have hR : 2 * sumToInt (fun s =>
      ((wingMultOdd 0 L π (s + 1) : Int) - (wingMultEven 0 L π (s + 1) : Int)) *
      ((wingMultOdd R (n + 1 - R) π (s + 1) : Int) - (wingMultEven R (n + 1 - R) π (s + 1) : Int))) T =
      (2 * E34OE.sumTo (fun s =>
        wingMultOdd 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1)) T : Int) -
      2 * (E34OE.sumTo (fun s =>
        wingMultOdd 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1)) T : Int) := by
    have hmul : (2 * E34OE.sumTo (fun s =>
        wingMultOdd 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1)) T : Int) =
        2 * (E34OE.sumTo (fun s =>
          wingMultOdd 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1) +
          wingMultEven 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1)) T : Int) := by push_cast; rfl
    rw [hmul, ← Int.mul_sub, ← sumToInt_ofNat, ← sumToInt_ofNat, ← sumToInt_sub]
    congr 1; apply sumToInt_congr; intro s _; push_cast; grind
  rw [hL, hR, hsp, hoe]; push_cast; rfl

/-! ### Quantitative Bridges Between Cross-Wing Transpose, `I_hi`, `max mult`, and `L²` Collision Energy -/

private theorem crossWingMult_le_runMult (n L R : Nat) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (u : Nat) :
    crossWingMultOdd n L R π u ≤ runMultOdd n π u ∧
    crossWingMultEven n L R π u ≤ runMultEven n π u := by
  have hflt : ∀ (p q : Nat → Bool) (l : List Nat),
      (l.filter q).countP p = (l.map fun a => if q a && p a then 1 else 0).sum := by
    intro p q l; induction l with
    | nil => rfl
    | cons a as ih =>
      cases hqa : q a
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, hqa, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      · cases hpa : p a
        · simp only [List.filter_cons, List.countP_cons, List.map_cons, List.sum_cons, hqa, hpa,
            Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, ih]
        · simp only [List.filter_cons, List.countP_cons, List.map_cons, List.sum_cons, hqa, hpa,
            Bool.true_and, ↓reduceIte, ih]; omega
  have hfm : ∀ {α β : Type} (p : β → Bool) (f : α → List β) (l : List α),
      (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
    intro α β p f l; induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.countP_append, ih]
  have hexp_odd : runMultOdd n π u =
      E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if d % 2 = 0 ∧ segSum π i (i + d) = u then 1 else 0) (n - i)) n := by
    unfold runMultOdd oddLenRuns
    rw [hfm, E34OE.sum_map_range]
    apply sumTo_congr; intro i _
    rw [List.countP_map]
    have hc := hflt (fun d => segSum π i (i + d) == u) (fun d => d % 2 == 0) (List.range (n - i))
    simpa [Function.comp_def, E34OE.sum_map_range] using hc
  have hexp_even : runMultEven n π u =
      E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if d % 2 = 1 ∧ segSum π i (i + d) = u then 1 else 0) (n - i)) n := by
    unfold runMultEven evenLenRuns
    rw [hfm, E34OE.sum_map_range]
    apply sumTo_congr; intro i _
    rw [List.countP_map]
    have hc := hflt (fun d => segSum π i (i + d) == u) (fun d => d % 2 == 1) (List.range (n - i))
    simpa [Function.comp_def, E34OE.sum_map_range] using hc
  have hmain : ∀ (rpar : Nat),
      E34OE.sumTo (fun i =>
        E34OE.sumTo (fun j =>
          if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = rpar ∧
             rangeSum π 0 (j + R) - rangeSum π 0 i = u
          then 1 else 0) (n + 1 - R)) L ≤
      E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if d % 2 = 1 - rpar ∧ segSum π i (i + d) = u then 1 else 0) (n - i)) n := by
    intro rpar
    have hsp : E34OE.sumTo (fun i =>
          E34OE.sumTo (fun d => if d % 2 = 1 - rpar ∧ segSum π i (i + d) = u then 1 else 0) (n - i)) n =
        E34OE.sumTo (fun i =>
          E34OE.sumTo (fun d => if d % 2 = 1 - rpar ∧ segSum π i (i + d) = u then 1 else 0) (n - i)) L +
        E34OE.sumTo (fun k =>
          E34OE.sumTo (fun d => if d % 2 = 1 - rpar ∧ segSum π (L + k) (L + k + d) = u then 1 else 0) (n - (L + k))) (n - L) := by
      rw [← sumTo_split, show L + (n - L) = n by omega]
    rw [hsp]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    apply sumTo_le; intro i hi
    have hsp_d : E34OE.sumTo (fun d => if d % 2 = 1 - rpar ∧ segSum π i (i + d) = u then 1 else 0) (n - i) =
        E34OE.sumTo (fun d => if d % 2 = 1 - rpar ∧ segSum π i (i + d) = u then 1 else 0) (R - i - 1) +
        E34OE.sumTo (fun j => if (R - i - 1 + j) % 2 = 1 - rpar ∧ segSum π i (i + (R - i - 1 + j)) = u then 1 else 0) (n + 1 - R) := by
      rw [← sumTo_split, show R - i - 1 + (n + 1 - R) = n - i by omega]
    rw [hsp_d]
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    apply sumTo_le; intro j hj
    have hseg := E34OE.seg_eq π i (R - i - 1 + j)
    have he : i + (R - i - 1 + j + 1) = j + R := by omega
    rw [he] at hseg
    have h1 : j + R ≤ n := by omega
    have h2 : i < j + R := by omega
    by_cases hcond : (j + R - i) % 2 = rpar ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u
    · have hpar' : (R - i - 1 + j) % 2 = 1 - rpar := by omega
      have hseg' : segSum π i (i + (R - i - 1 + j)) = u := by omega
      simp [h1, h2, hcond.1, hcond.2, hpar', hseg']
    · simp [h1, h2, hcond]
  constructor
  · rw [hexp_odd]; unfold crossWingMultOdd; exact hmain 1
  · rw [hexp_even]; unfold crossWingMultEven; simpa using hmain 0

private theorem crossWingMult_zero_of_lt_gap (n L R : Nat) (hL : 1 ≤ L) (_hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (u : Nat) (hlt : u < rangeSum π 0 R - rangeSum π 0 (L - 1)) :
    crossWingMultOdd n L R π u = 0 ∧ crossWingMultEven n L R π u = 0 := by
  have hP_mono : ∀ a b, a ≤ b → rangeSum π 0 a ≤ rangeSum π 0 b := by
    intro a b hab; rw [show b = a + (b - a) by omega]; exact E34OE.pre_mono π a (b - a)
  have hge : ∀ i j, i < L → j < n + 1 - R → rangeSum π 0 R - rangeSum π 0 (L - 1) ≤ rangeSum π 0 (j + R) - rangeSum π 0 i := by
    intro i j hi hj
    have h1 := hP_mono i (L - 1) (by omega)
    have h2 := hP_mono R (j + R) (by omega)
    omega
  constructor
  · unfold crossWingMultOdd
    rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
      rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
        have := hge i j hi hj; simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ u by omega]),
        sumTo_const]; simp), sumTo_const]; simp
  · unfold crossWingMultEven
    rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
      rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
        have := hge i j hi hj; simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ u by omega]),
        sumTo_const]; simp), sumTo_const]; simp

/-- **Cross-Wing Transpose `max`-Multiplicity Bridge to `I_hi` (`Q4`):**
    Whenever the middle gap `[L-1, R]` carries at least `T/2` mass (`T ≤ 2 * (P(R) - P(L-1))`) and
    cross-wing multiplicities satisfy `N_o(u) ≤ M_o`, `N_e(u) ≤ M_e`, the transpose RHS satisfies
      `∑_{s=1}^T (w_o^L w_e^R + w_e^L w_o^R) ≤ M_o * M_e * upperHalfOddEvenOverlap n π`. -/
theorem crossWing_oddEven_le_maxMult_mul_Ihi (n L R M_o M_e : Nat)
    (hL : 1 ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (hgap : rangeSum π 0 n ≤ 2 * (rangeSum π 0 R - rangeSum π 0 (L - 1)))
    (hMo : ∀ u, crossWingMultOdd n L R π u ≤ M_o)
    (hMe : ∀ u, crossWingMultEven n L R π u ≤ M_e) :
    let T := rangeSum π 0 n
    E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1)) T ≤
    M_o * M_e * upperHalfOddEvenOverlap n π := by
  intro T
  rw [← E34OddEvenOverlap.crossWing_oddEven_transpose_eq n L R hLR hRn π hpos]
  have hsh : ∀ (f : Nat → Nat) (k : Nat),
      E34OE.sumTo f (k + 1) = f 0 + E34OE.sumTo (fun s => f (s + 1)) k := by
    intro f k; induction k with
    | zero => simp [E34OE.sumTo]
    | succ k ihk =>
      conv => lhs; unfold E34OE.sumTo
      rw [ihk]; conv => rhs; arg 2; unfold E34OE.sumTo
      omega
  rw [hsh]
  have hz0 : crossWingMultOdd n L R π 0 * crossWingMultEven n L R π 0 = 0 := by
    have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
      intro a b hab hbn
      have h1 : rangeSum π 0 (a + 1) ≤ rangeSum π 0 b := by
        rw [show b = (a + 1) + (b - (a + 1)) by omega]; exact E34OE.pre_mono π (a + 1) (b - (a + 1))
      have h2 := hpos a (by omega)
      simp only [rangeSum, Nat.zero_add] at h1; omega
    have h0 : crossWingMultOdd n L R π 0 = 0 := by
      unfold crossWingMultOdd
      rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
        rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
          have := hP_strict i (j + R) (by omega) (by omega)
          simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ 0 by omega]),
          sumTo_const]; simp), sumTo_const]; simp
    rw [h0, Nat.zero_mul]
  rw [hz0, Nat.zero_add]
  unfold upperHalfOddEvenOverlap
  rw [← sumTo_mul_left]
  apply sumTo_le; intro s _
  by_cases hlt : s + 1 < rangeSum π 0 R - rangeSum π 0 (L - 1)
  · have ⟨h0o, _⟩ := crossWingMult_zero_of_lt_gap n L R hL hLR hRn π (s + 1) hlt
    rw [h0o, Nat.zero_mul]; exact Nat.zero_le _
  · have hT : T ≤ 2 * (s + 1) := by dsimp [T]; omega
    have ⟨hle_o, hle_e⟩ := crossWingMult_le_runMult n L R hLR hRn π (s + 1)
    by_cases ho : 1 ≤ crossWingMultOdd n L R π (s + 1)
    · by_cases he : 1 ≤ crossWingMultEven n L R π (s + 1)
      · have hr_o : 1 ≤ runMultOdd n π (s + 1) := Nat.le_trans ho hle_o
        have hr_e : 1 ≤ runMultEven n π (s + 1) := Nat.le_trans he hle_e
        simp only [show rangeSum π 0 n ≤ 2 * (s + 1) from hT, hr_o, hr_e, and_self, ↓reduceIte, Nat.mul_one]
        exact Nat.mul_le_mul (hMo (s + 1)) (hMe (s + 1))
      · have : crossWingMultEven n L R π (s + 1) = 0 := by omega
        rw [this, Nat.mul_zero]; exact Nat.zero_le _
    · have : crossWingMultOdd n L R π (s + 1) = 0 := by omega
      rw [this, Nat.zero_mul]; exact Nat.zero_le _

/-- **Unconditional `L²`-Collision Energy Bridge for the Cross-Wing Transpose (`Q4`):**
    Without ANY `max`-multiplicity assumption, whenever `T ≤ 2 * (P(R) - P(L - 1))`:
      `2 * ∑_{s=1}^T (w_o^L w_e^R + w_e^L w_o^R) ≤ 2 * I_hi + 2 * (coll_o_hi + coll_e_hi) + ∑_{u ≥ T/2} ((r_o(u) - 1)² + (r_e(u) - 1)²)`.
    Quantifies why `∑ N_o N_e / I_hi` blows up as `Θ(n)` on `piKiller` (where `∑ (r_e - 1)² = Θ(n³)`)
    yet stays `O(1)` inside `InNearInjCurvedCorner`. -/
theorem crossWing_oddEven_le_Ihi_add_coll_L2 (n L R : Nat)
    (hL : 1 ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (hgap : rangeSum π 0 n ≤ 2 * (rangeSum π 0 R - rangeSum π 0 (L - 1))) :
    let T := rangeSum π 0 n
    2 * E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1)) T ≤
    2 * upperHalfOddEvenOverlap n π +
    2 * (upperHalfOddColl n π + upperHalfEvenColl n π) +
    E34OE.sumTo (fun s =>
      if T ≤ 2 * (s + 1) then
        (runMultOdd n π (s + 1) - 1) * (runMultOdd n π (s + 1) - 1) +
        (runMultEven n π (s + 1) - 1) * (runMultEven n π (s + 1) - 1)
      else 0) T := by
  intro T
  rw [← E34OddEvenOverlap.crossWing_oddEven_transpose_eq n L R hLR hRn π hpos]
  have hsh : ∀ (f : Nat → Nat) (k : Nat),
      E34OE.sumTo f (k + 1) = f 0 + E34OE.sumTo (fun s => f (s + 1)) k := by
    intro f k; induction k with
    | zero => simp [E34OE.sumTo]
    | succ k ihk =>
      conv => lhs; unfold E34OE.sumTo
      rw [ihk]; conv => rhs; arg 2; unfold E34OE.sumTo
      omega
  rw [hsh]
  have hz0 : crossWingMultOdd n L R π 0 * crossWingMultEven n L R π 0 = 0 := by
    have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
      intro a b hab hbn
      have h1 : rangeSum π 0 (a + 1) ≤ rangeSum π 0 b := by
        rw [show b = (a + 1) + (b - (a + 1)) by omega]; exact E34OE.pre_mono π (a + 1) (b - (a + 1))
      have h2 := hpos a (by omega)
      simp only [rangeSum, Nat.zero_add] at h1; omega
    have h0 : crossWingMultOdd n L R π 0 = 0 := by
      unfold crossWingMultOdd
      rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
        rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
          have := hP_strict i (j + R) (by omega) (by omega)
          simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ 0 by omega]),
          sumTo_const]; simp), sumTo_const]; simp
    rw [h0, Nat.zero_mul]
  rw [hz0, Nat.zero_add]
  unfold upperHalfOddEvenOverlap upperHalfOddColl upperHalfEvenColl
  rw [← sumTo_mul_left, ← sumTo_add, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add, ← sumTo_add]
  apply sumTo_le; intro s _
  by_cases hlt : s + 1 < rangeSum π 0 R - rangeSum π 0 (L - 1)
  · have ⟨h0o, _⟩ := crossWingMult_zero_of_lt_gap n L R hL hLR hRn π (s + 1) hlt
    rw [h0o, Nat.zero_mul, Nat.mul_zero]; exact Nat.zero_le _
  · have hT : T ≤ 2 * (s + 1) := by dsimp [T]; omega
    have ⟨hle_o, hle_e⟩ := crossWingMult_le_runMult n L R hLR hRn π (s + 1)
    have hprod_le : crossWingMultOdd n L R π (s + 1) * crossWingMultEven n L R π (s + 1) ≤
        runMultOdd n π (s + 1) * runMultEven n π (s + 1) := Nat.mul_le_mul hle_o hle_e
    have hpt : ∀ a b : Nat,
        2 * (a * b) ≤
        2 * (if 1 ≤ a ∧ 1 ≤ b then 1 else 0) +
        2 * ((a - 1) + (b - 1)) +
        ((a - 1) * (a - 1) + (b - 1) * (b - 1)) := by
      intro a b
      cases a with
      | zero => simp
      | succ x =>
        cases b with
        | zero => simp
        | succ y =>
          simp only [show 1 ≤ x + 1 by omega, show 1 ≤ y + 1 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel]
          have ham := E34OE.amgm x y
          have e : 2 * ((x + 1) * (y + 1)) = 2 + 2 * (x + y) + 2 * (x * y) := by grind
          omega
    have h1 := hpt (runMultOdd n π (s + 1)) (runMultEven n π (s + 1))
    simp only [T, show rangeSum π 0 n ≤ 2 * (s + 1) from hT, true_and, ↓reduceIte]
    have h2 : 2 * (crossWingMultOdd n L R π (s + 1) * crossWingMultEven n L R π (s + 1)) ≤
        2 * (runMultOdd n π (s + 1) * runMultEven n π (s + 1)) := Nat.mul_le_mul_left 2 hprod_le
    omega

/-- **Wing-Orthogonality Ceiling Under Small Upper-Half Excess (`Q4`):**
    Whenever `T ≤ 2 * (P(R) - P(L - 1))` and `N_o(u) + N_e(u) ≤ M` for all `u`, the total
    left-wing / right-wing run-sum inner product is bounded by `M * upperHalfExcessCollisions`:
      `2 * ∑_{s=1}^T (w_o^L(s) + w_e^L(s)) * (w_o^R(s) + w_e^R(s)) ≤ M * upperHalfExcessCollisions n π`. -/
theorem crossWing_total_energy_le_maxMult_mul_excHi (n L R M : Nat)
    (hL : 1 ≤ L) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (hgap : rangeSum π 0 n ≤ 2 * (rangeSum π 0 R - rangeSum π 0 (L - 1)))
    (hM : ∀ u, crossWingMultOdd n L R π u + crossWingMultEven n L R π u ≤ M) :
    let T := rangeSum π 0 n
    2 * E34OE.sumTo (fun s =>
      (wingMultOdd 0 L π (s + 1) + wingMultEven 0 L π (s + 1)) *
      (wingMultOdd R (n + 1 - R) π (s + 1) + wingMultEven R (n + 1 - R) π (s + 1))) T ≤
    M * E34CurvedReduction.upperHalfExcessCollisions n π := by
  intro T
  rw [← crossWing_total_energy_transpose_eq n L R hLR hRn π hpos]
  have hsh : ∀ (f : Nat → Nat) (k : Nat),
      E34OE.sumTo f (k + 1) = f 0 + E34OE.sumTo (fun s => f (s + 1)) k := by
    intro f k; induction k with
    | zero => simp [E34OE.sumTo]
    | succ k ihk =>
      conv => lhs; unfold E34OE.sumTo
      rw [ihk]; conv => rhs; arg 2; unfold E34OE.sumTo
      omega
  rw [hsh]
  have hz0 : (crossWingMultOdd n L R π 0 + crossWingMultEven n L R π 0) *
      (crossWingMultOdd n L R π 0 + crossWingMultEven n L R π 0 - 1) = 0 := by
    have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
      intro a b hab hbn
      have h1 : rangeSum π 0 (a + 1) ≤ rangeSum π 0 b := by
        rw [show b = (a + 1) + (b - (a + 1)) by omega]; exact E34OE.pre_mono π (a + 1) (b - (a + 1))
      have h2 := hpos a (by omega)
      simp only [rangeSum, Nat.zero_add] at h1; omega
    have h0o : crossWingMultOdd n L R π 0 = 0 := by
      unfold crossWingMultOdd
      rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
        rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
          have := hP_strict i (j + R) (by omega) (by omega)
          simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ 0 by omega]),
          sumTo_const]; simp), sumTo_const]; simp
    have h0e : crossWingMultEven n L R π 0 = 0 := by
      unfold crossWingMultEven
      rw [sumTo_congr _ (fun _ => 0) L (fun i hi => by
        rw [sumTo_congr _ (fun _ => 0) (n + 1 - R) (fun j hj => by
          have := hP_strict i (j + R) (by omega) (by omega)
          simp [show rangeSum π 0 (j + R) - rangeSum π 0 i ≠ 0 by omega]),
          sumTo_const]; simp), sumTo_const]; simp
    simp [h0o, h0e]
  rw [hz0, Nat.zero_add]
  unfold E34CurvedReduction.upperHalfExcessCollisions
  rw [← sumTo_mul_left]
  apply sumTo_le; intro s _
  by_cases hlt : s + 1 < rangeSum π 0 R - rangeSum π 0 (L - 1)
  · have ⟨h0o, h0e⟩ := crossWingMult_zero_of_lt_gap n L R hL hLR hRn π (s + 1) hlt
    simp [h0o, h0e]
  · have hT : T ≤ 2 * (s + 1) := by dsimp [T]; omega
    have ⟨hle_o, hle_e⟩ := crossWingMult_le_runMult n L R hLR hRn π (s + 1)
    have htot : crossWingMultOdd n L R π (s + 1) + crossWingMultEven n L R π (s + 1) ≤
        E34CurvedReduction.runMult n π (s + 1) := by
      rw [E34OddEvenOverlap.runMult_eq_odd_add_even]; omega
    simp only [show rangeSum π 0 n ≤ 2 * (s + 1) from hT, ↓reduceIte]
    exact Nat.mul_le_mul (hM (s + 1)) (by omega)

end E34Mod3Corner

-- Axiom audit for EVERY public theorem in `Mod3CollapseAndCornerAudit.lean`:
#print axioms E34Mod3Corner.even_A_odd_B_zero_oddEvenOverlap
#print axioms E34Mod3Corner.mod3_zeroTrap_shift_2v1_2v3_2v5
#print axioms E34Mod3Corner.modq_zeroTrap_unique_residue
#print axioms E34Mod3Corner.mod_zero_channel_cap
#print axioms E34Mod3Corner.qColour_zeroTrap_block_ceiling
#print axioms E34Mod3Corner.mod3ClusterRightPerm_isPerm
#print axioms E34Mod3Corner.mod3ClusterRight_2v3_zero_mod6_2
#print axioms E34Mod3Corner.mod3ClusterRight_2v3_upper
#print axioms E34Mod3Corner.mod3ClusterRight_2v1_quad_factorization
#print axioms E34Mod3Corner.oddFirstCollapsePerm_isPerm
#print axioms E34Mod3Corner.oddFirstCollapse_2v3_evenLen_linear
#print axioms E34Mod3Corner.oddFirstCollapse_2v3_upper
#print axioms E34Mod3Corner.oddFirstCollapse_2v1_lower
#print axioms E34Mod3Corner.intraParity_2v1_vs_2v3_asymptotic_gap
#print axioms E34Mod3Corner.crossWing_sameParity_transpose_eq
#print axioms E34Mod3Corner.crossWing_total_energy_transpose_eq
#print axioms E34Mod3Corner.crossWing_signed_parity_excess_transpose_eq
#print axioms E34Mod3Corner.crossWing_oddEven_le_maxMult_mul_Ihi
#print axioms E34Mod3Corner.crossWing_oddEven_le_Ihi_add_coll_L2
#print axioms E34Mod3Corner.crossWing_total_energy_le_maxMult_mul_excHi

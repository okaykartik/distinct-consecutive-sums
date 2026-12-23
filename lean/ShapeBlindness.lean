/-
ShapeBlindness.lean — Init-only Core Lean 4 formalization of Macroscopic Shape Blindness
and Microscopic Arithmetic Span directly on `E34OE.distinctSumCount` and `IsPerm` (2026-12-16).

Scopes (`SCOPES.md` §1–§6):
  - `ALL` / `MIN-ALL`:
    * `sameWindowMultiset_prefSum_boundary` & `sameWindowMultiset_prefSum_close`:
      any two permutations with identical `W`-window multisets (`SameWindowMultiset W L`,
      formalizing `win16` at `W = 16`) have identical prefix sums at every window boundary
      `w * L` and uniform prefix-curve deviation `|P_σ(i) - P_π(i)| ≤ L * n` (`|p_σ - p_π| ≤ 1/W`).
    * `sameParityWindowMultiset_prefParity`: preserving entry parities inside each window
      (`SameParityWindowMultiset W L`, formalizing `parW16`) additionally preserves every
      prefix-sum parity `P(i) % 2` and hence `FixedParityZero` (`5:3`).
    * `sameWindowMultiset_microscopic_gap`: for EVERY `W ≥ 1` (including `W = 16` = `win16`)
      and EVERY `k ≥ 1`, at `n = W * 2 * 3^k`, constructs two permutations `π_sn` (`snakeSeq`)
      and `π_dg` (`snakeWindowDigit`) sharing the EXACT same `W`-window multisets
      (`SameWindowMultiset W (2 * 3^k) π_sn π_dg`), while `S(π_sn) ≥ n²/4 + n/2` (`0.2500 n²`)
      and `S(π_dg) ≤ (2*W² + 2*W) * 8^k + n = O_W(n^{1.8928}) = o(n²)`.
  - `ALL` around `snakeSeq` / `DESIGN`:
    * `snake_one_swap_drop`: for EVERY `r ≥ 5` (`n = 12r`), a SINGLE transposition
      `swapFn (2r) (8r + 1)` applied to `snakeSeq (6r)` preserves flat macroscopic shape
      (`HasFlatMacroShape n 3`) and, for odd `r`, preserves every entry parity and
      `FixedParityOne` (`5:3`), yet drops distinct sums from `≥ (1/4) n² + n/2` down to
      `≤ (2/9) n² + 4 n + 6` — a macroscopic `-1/36 n²` (`-0.02778 n²`) discontinuity
      from ONE swap (complementing `SnakeRetention.lean`'s upper retention `≤ 1/4 + O(k²/n)`).
  - `5:3` / `DESIGN`:
    * `seq523_lower_bound`: constructs flat `523` (`seq523 m`, `O_flat ‖ E_flat`, `n = 8m`),
      proving `IsPerm (8m)`, `FixedParityZero (8m)` (`5:3`), `HasFlatMacroShape (8m) 2`,
      exact `≥ 12 m² = (3/16) n²` even sums, and a machine-checked `G = 12` homogeneous
      tile lower bound (`22548` covered `(u, v, c3, c12)` classes) yielding
        `13824 * S(seq523 (72 * t)) ≥ 4471 * n² - 3246912 * n` (`≥ 0.323423 n² - O(n)`),
      strictly above the empirical `[0.277, 0.305]` macroscopic-shape `win16` baseline.
  - `ALL` / `5:3` / `MIN-ALL` / `MIN-5:3`:
    * `flat_macro_shape_microscopic_span`: for EVERY `k ≥ 3`, at the EXACT SAME length
      `n = 2 * 12^k`, exhibits FOUR permutations `π_digit` (`digit_ov12`, `FixedParityZero`),
      `π_1swap` (`snakeOneSwap`), `π_snake` (`snakeSeq`, `FixedParityOne`), and `π_523`
      (`seq523`, `FixedParityZero`), ALL sharing the identical flat macroscopic shape
      `HasFlatMacroShape n 24` (`|p(t) - t/2| ≤ 12/n` uniformly on `[0, 1]`), yet spanning:
        - `π_digit`: `S * 10000^k ≤ 4 * 803100^k + n * 10000^k` (`O(n^{1.765014}) → 0`, `5:3`)
        - `π_1swap`: `S ≤ (2/9) n² + 4 n + 6` (`0.222222`)
        - `π_snake`: `(1/4) n² + n/2 ≤ S ≤ (1/4) n² + (3/2) n` (`0.250000`, `5:3`)
        - `π_523`: `13824 * S ≥ 4471 * n² - 3246912 * n` (`≥ 0.323423`, `5:3`).
      In particular, fixing BOTH exact flat macroscopic shape `p(t) = t/2` AND exact `5:3`
      parity (`FixedParityZero`) still leaves a proved microscopic arithmetic span `> 0.3234 n²`.

Init-only Core Lean 4.37.0 (zero Mathlib, zero `sorry`, zero `native_decide`;
axioms strictly `[propext, Classical.choice, Quot.sound]`).
Imports `DigitAutomatonBounds` and `SnakeRetention`.
-/

import DigitAutomatonBounds
import SnakeRetention

set_option autoImplicit false

open E34OE
open E34FiveThreeTuples
open E34QColourMoment
open E34QColourAtomicDefect
open E34DigitAdditiveDefect
open E34DigitAutomatonBounds
open E34SnakeRetention

namespace E34ShapeBlindness

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-! ## Section 1: Macroscopic Shape Invariance (`SameWindowMultiset`, `SameParityWindowMultiset`, `HasFlatMacroShape`) -/

/-- Two sequences `π, σ` have identical multisets in every window `[w*L, (w+1)*L)` for `w < W`.
    At `W = 16`, this is the exact deterministic specification of `win16`. -/
def SameWindowMultiset (W L : Nat) (π σ : Nat → Nat) : Prop :=
  ∀ w, w < W → ∃ τ : Nat → Nat,
    (∀ j, j < L → τ j < L) ∧
    (∀ j1 j2, j1 < L → j2 < L → τ j1 = τ j2 → j1 = j2) ∧
    (∀ y, y < L → ∃ j, j < L ∧ τ j = y) ∧
    (∀ j, j < L → σ (w * L + j) = π (w * L + τ j))

/-- Identical `W`-window multisets AND identical entry parity at every position `i < W * L`.
    At `W = 16`, this is the exact deterministic specification of `parW16`. -/
def SameParityWindowMultiset (W L : Nat) (π σ : Nat → Nat) : Prop :=
  SameWindowMultiset W L π σ ∧ ∀ i, i < W * L → σ i % 2 = π i % 2

/-- Flat macroscopic prefix-sum shape: normalized prefix sum `P(i)/n²` stays within `C/(2n)` of
    the flat line `i / (2n)` uniformly for all `0 ≤ i ≤ n`, i.e., `|2·P(i) - i·(n+1)| ≤ C·n`. -/
def HasFlatMacroShape (n C : Nat) (π : Nat → Nat) : Prop :=
  ∀ i, i ≤ n →
    (2 * rangeSum π 0 i : Int) - ((i * (n + 1) : Nat) : Int) ≤ ((C * n : Nat) : Int) ∧
    ((i * (n + 1) : Nat) : Int) - (2 * rangeSum π 0 i : Int) ≤ ((C * n : Nat) : Int)

theorem rangeSum_eq_sumTo (π : Nat → Nat) (u : Nat) :
    ∀ k, rangeSum π u k = sumTo (fun j => π (u + j)) k
  | 0 => rfl
  | k + 1 => by simp [rangeSum, sumTo, rangeSum_eq_sumTo π u k]

/-- Sum of `f (τ j)` over `j < L` equals sum of `f j` over `j < L` for any bijection `τ` on `{0..L-1}`. -/
theorem sumTo_comp_bijection (L : Nat) (f τ : Nat → Nat)
    (h1 : ∀ j, j < L → τ j < L)
    (h2 : ∀ j1 j2, j1 < L → j2 < L → τ j1 = τ j2 → j1 = j2)
    (h3 : ∀ y, y < L → ∃ j, j < L ∧ τ j = y) :
    sumTo (fun j => f (τ j)) L = sumTo f L := by
  rw [sumTo_eq_map_sum, sumTo_eq_map_sum]
  have hperm : ((List.range L).map τ).Perm (List.range L) := by
    have hnd1 : ((List.range L).map τ).Nodup :=
      nodup_map_on τ (List.range L) List.nodup_range (fun a ha b hb e =>
        h2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) e)
    have hnd2 : (List.range L).Nodup := List.nodup_range
    rw [List.perm_iff_count]
    intro x
    have hiff : x ∈ (List.range L).map τ ↔ x ∈ List.range L := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨j, hj, he⟩ => he ▸ h1 j hj, fun hx => h3 x hx⟩
    by_cases hm : x ∈ (List.range L).map τ
    · rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp [hm, hiff.mp hm]
    · rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp [hm, mt hiff.mpr hm]
  have hmap : (((List.range L).map τ).map f).Perm ((List.range L).map f) := hperm.map f
  have hcomp : ((List.range L).map τ).map f = (List.range L).map (fun j => f (τ j)) := by
    rw [List.map_map]; rfl
  rw [hcomp] at hmap
  exact perm_sum_eq hmap

/-- Window-sum invariance under `SameWindowMultiset`. -/
theorem sameWindowMultiset_window_sum (W L : Nat) (π σ : Nat → Nat)
    (hsw : SameWindowMultiset W L π σ) (w : Nat) (hw : w < W) :
    rangeSum σ (w * L) L = rangeSum π (w * L) L := by
  obtain ⟨τ, h1, h2, h3, heq⟩ := hsw w hw
  rw [rangeSum_eq_sumTo, rangeSum_eq_sumTo]
  have hext : sumTo (fun j => σ (w * L + j)) L = sumTo (fun j => π (w * L + τ j)) L :=
    sumTo_ext _ _ L heq
  rw [hext]
  exact sumTo_comp_bijection L (fun j => π (w * L + j)) τ h1 h2 h3

/-- **Theorem 1a (`sameWindowMultiset_prefSum_boundary` — Scope `ALL`):**
    Any two sequences with identical `W`-window multisets have IDENTICAL prefix sums
    at every window boundary `w * L` (`0 ≤ w ≤ W`). -/
theorem sameWindowMultiset_prefSum_boundary (W L : Nat) (π σ : Nat → Nat)
    (hsw : SameWindowMultiset W L π σ) :
    ∀ w, w ≤ W → rangeSum σ 0 (w * L) = rangeSum π 0 (w * L) := by
  intro w
  induction w with
  | zero => intro _; simp [rangeSum]
  | succ w ih =>
    intro hw
    have hmul : (w + 1) * L = w * L + L := Nat.succ_mul w L
    rw [hmul, rangeSum_add, rangeSum_add, Nat.zero_add, ih (by omega),
      sameWindowMultiset_window_sum W L π σ hsw w (by omega)]

theorem rangeSum_le_mul_max (π : Nat → Nat) (u k M : Nat)
    (hbd : ∀ j, j < k → π (u + j) ≤ M) :
    rangeSum π u k ≤ k * M := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    simp only [rangeSum]
    have h1 := ih (fun j hj => hbd j (by omega))
    have h2 := hbd k (by omega)
    have hmul : (k + 1) * M = k * M + M := Nat.succ_mul k M
    omega

/-- `SameWindowMultiset` preserves `IsPerm (W * L)`. -/
theorem sameWindowMultiset_isPerm (W L : Nat) (π σ : Nat → Nat)
    (hL : 0 < L) (hp : IsPerm (W * L) π) (hsw : SameWindowMultiset W L π σ) :
    IsPerm (W * L) σ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hw : i / L < W := (Nat.div_lt_iff_lt_mul hL).mpr hi
    have hr : i % L < L := Nat.mod_lt i hL
    obtain ⟨τ, h1, _, _, heq⟩ := hsw (i / L) hw
    have hi_eq : i = i / L * L + i % L := by
      have := Nat.div_add_mod i L; rw [Nat.mul_comm] at this; omega
    have hval := heq (i % L) hr
    rw [← hi_eq] at hval
    rw [hval]
    have hlt : i / L * L + τ (i % L) < W * L := by
      have h1' := h1 (i % L) hr
      have hstep : (i / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hstep; omega
    exact hp.1 _ hlt
  · intro i j hi hj hsig
    have hwi : i / L < W := (Nat.div_lt_iff_lt_mul hL).mpr hi
    have hwj : j / L < W := (Nat.div_lt_iff_lt_mul hL).mpr hj
    have hri : i % L < L := Nat.mod_lt i hL
    have hrj : j % L < L := Nat.mod_lt j hL
    obtain ⟨τi, h1i, h2i, _, heqi⟩ := hsw (i / L) hwi
    obtain ⟨τj, h1j, _, _, heqj⟩ := hsw (j / L) hwj
    have hi_eq : i = i / L * L + i % L := by
      have := Nat.div_add_mod i L; rw [Nat.mul_comm] at this; omega
    have hj_eq : j = j / L * L + j % L := by
      have := Nat.div_add_mod j L; rw [Nat.mul_comm] at this; omega
    have hvi := heqi (i % L) hri; rw [← hi_eq] at hvi
    have hvj := heqj (j % L) hrj; rw [← hj_eq] at hvj
    have hsig1 : π (i / L * L + τi (i % L)) = π (j / L * L + τj (j % L)) := by
      rw [← hvi, ← hvj, hsig]
    have hlti : i / L * L + τi (i % L) < W * L := by
      have := h1i (i % L) hri
      have hs : (i / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hs; omega
    have hltj : j / L * L + τj (j % L) < W * L := by
      have := h1j (j % L) hrj
      have hs : (j / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hs; omega
    have hind := hp.2.1 _ _ hlti hltj hsig1
    have hti := h1i (i % L) hri
    have htj := h1j (j % L) hrj
    have hw_eq : i / L = j / L := by
      have hdi : (i / L * L + τi (i % L)) / L = i / L := by
        rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hti, Nat.add_zero]
      have hdj : (j / L * L + τj (j % L)) / L = j / L := by
        rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt htj, Nat.add_zero]
      rw [← hdi, ← hdj, hind]
    have hsig_j := heqi (j % L) hrj
    have hjj : j = i / L * L + j % L := by rw [hw_eq]; exact hj_eq
    rw [← hjj] at hsig_j
    have hsig2 : π (i / L * L + τi (i % L)) = π (i / L * L + τi (j % L)) := by
      rw [← hvi, ← hsig_j, hsig]
    have hltj' : i / L * L + τi (j % L) < W * L := by
      have := h1i (j % L) hrj
      have hs : (i / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hs; omega
    have hind' := hp.2.1 _ _ hlti hltj' hsig2
    have hr_eq : i % L = j % L := h2i (i % L) (j % L) hri hrj (by omega)
    omega
  · intro y hy1 hy2
    obtain ⟨idx, hidx, rfl⟩ := hp.2.2 y hy1 hy2
    have hw : idx / L < W := (Nat.div_lt_iff_lt_mul hL).mpr hidx
    have hr : idx % L < L := Nat.mod_lt idx hL
    obtain ⟨τ, _, _, h3, heq⟩ := hsw (idx / L) hw
    obtain ⟨j, hj, hτj⟩ := h3 (idx % L) hr
    have hidx_eq : idx = idx / L * L + idx % L := by
      have := Nat.div_add_mod idx L; rw [Nat.mul_comm] at this; omega
    refine ⟨idx / L * L + j, ?_, ?_⟩
    · have hs : (idx / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.succ_mul] at hs; omega
    · rw [heq j hj, hτj, ← hidx_eq]

/-- **Theorem 1b (`sameWindowMultiset_prefSum_close` — Scope `ALL`):**
    If `IsPerm (W * L) π` and `SameWindowMultiset W L π σ`, then uniformly across ALL indices
    `0 ≤ i ≤ W * L`, `|P_σ(i) - P_π(i)| ≤ L * (W * L)` (so `|p_σ(t) - p_π(t)| ≤ 1/W` everywhere!). -/
theorem sameWindowMultiset_prefSum_close (W L : Nat) (π σ : Nat → Nat)
    (hL : 0 < L) (hp : IsPerm (W * L) π) (hsw : SameWindowMultiset W L π σ)
    (i : Nat) (hi : i ≤ W * L) :
    (rangeSum σ 0 i : Int) - (rangeSum π 0 i : Int) ≤ ((L * (W * L) : Nat) : Int) ∧
    (rangeSum π 0 i : Int) - (rangeSum σ 0 i : Int) ≤ ((L * (W * L) : Nat) : Int) := by
  have hpσ := sameWindowMultiset_isPerm W L π σ hL hp hsw
  by_cases hfull : i = W * L
  · subst hfull
    rw [sameWindowMultiset_prefSum_boundary W L π σ hsw W (Nat.le_refl W)]
    omega
  · have hilt : i < W * L := by omega
    have hw : i / L < W := (Nat.div_lt_iff_lt_mul hL).mpr hilt
    have hr : i % L < L := Nat.mod_lt i hL
    have hi_eq : i = i / L * L + i % L := by
      have := Nat.div_add_mod i L; rw [Nat.mul_comm] at this; omega
    rw [hi_eq, rangeSum_add, rangeSum_add, Nat.zero_add,
      sameWindowMultiset_prefSum_boundary W L π σ hsw (i / L) (by omega)]
    have h1 : rangeSum σ (i / L * L) (i % L) ≤ (i % L) * (W * L) :=
      rangeSum_le_mul_max σ (i / L * L) (i % L) (W * L) (fun j hj =>
        (hpσ.1 _ (by
          have hs : (i / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.succ_mul] at hs; omega)).2)
    have h2 : rangeSum π (i / L * L) (i % L) ≤ (i % L) * (W * L) :=
      rangeSum_le_mul_max π (i / L * L) (i % L) (W * L) (fun j hj =>
        (hp.1 _ (by
          have hs : (i / L + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.succ_mul] at hs; omega)).2)
    have hmul : (i % L) * (W * L) ≤ L * (W * L) := Nat.mul_le_mul_right (W * L) (by omega)
    omega

/-- **Theorem 1c (`sameParityWindowMultiset_prefParity` — Scope `ALL` / `5:3`):**
    `SameParityWindowMultiset W L π σ` (`parW16`) preserves EVERY prefix-sum parity `P(i) % 2`
    and hence preserves `FixedParityZero` (`5:3`) identically. -/
theorem sameParityWindowMultiset_prefParity (W L : Nat) (π σ : Nat → Nat)
    (hsp : SameParityWindowMultiset W L π σ) :
    (∀ i, i ≤ W * L → rangeSum σ 0 i % 2 = rangeSum π 0 i % 2) ∧
    (FixedParityZero (W * L) π → FixedParityZero (W * L) σ) := by
  have hpar : ∀ i, i ≤ W * L → rangeSum σ 0 i % 2 = rangeSum π 0 i % 2 := by
    intro i
    induction i with
    | zero => intro _; simp [rangeSum]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hsp.2 i (by omega)
      simp only [rangeSum, Nat.zero_add]
      omega
  refine ⟨hpar, fun hfp i hi hsev => ?_⟩
  have hev : π i % 2 = 0 := by have := hsp.2 i hi; omega
  have h0 := hfp i hi hev
  rw [hpar i (by omega)]
  exact h0

/-- Triangle inequality for `HasFlatMacroShape`: any two flat-shape sequences have uniform
    prefix-sum gap `|P_π(i) - P_σ(i)| ≤ ((C1 + C2) * n) / 2`. -/
theorem hasFlatMacroShape_close (n C1 C2 : Nat) (π σ : Nat → Nat)
    (h1 : HasFlatMacroShape n C1 π) (h2 : HasFlatMacroShape n C2 σ)
    (i : Nat) (hi : i ≤ n) :
    2 * ((rangeSum π 0 i : Int) - (rangeSum σ 0 i : Int)) ≤ (((C1 + C2) * n : Nat) : Int) ∧
    2 * ((rangeSum σ 0 i : Int) - (rangeSum π 0 i : Int)) ≤ (((C1 + C2) * n : Nat) : Int) := by
  have a := h1 i hi
  have b := h2 i hi
  have hadd : (((C1 + C2) * n : Nat) : Int) = ((C1 * n : Nat) : Int) + ((C2 * n : Nat) : Int) := by
    rw [Nat.add_mul, Int.natCast_add]
  omega

/-- Exact prefix sums of `snakeSeq m`. -/
theorem snakeSeq_prefix_even (m : Nat) :
    ∀ j, j ≤ m → rangeSum (snakeSeq m) 0 (2 * j) = j * (2 * m + 1) := by
  intro j
  induction j with
  | zero => intro _; simp [rangeSum]
  | succ j ih =>
    intro hj
    have hstep : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [hstep, rangeSum_add, Nat.zero_add, ih (by omega)]
    simp only [rangeSum, Nat.zero_add, Nat.add_zero]
    rw [snakeSeq_even, snakeSeq_odd]
    have hmul : (j + 1) * (2 * m + 1) = j * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul j _
    omega

theorem snakeSeq_prefix_odd (m j : Nat) (hj : j < m) :
    rangeSum (snakeSeq m) 0 (2 * j + 1) = j * (2 * m + 1) + (j + 1) := by
  simp only [rangeSum, Nat.zero_add]
  rw [snakeSeq_prefix_even m j (by omega), snakeSeq_even]

/-- `snakeSeq m` has flat macroscopic shape with `C = 1` (`|2·P(i) - i·(n+1)| ≤ n`). -/
theorem snakeSeq_hasFlatMacroShape (m : Nat) : HasFlatMacroShape (2 * m) 1 (snakeSeq m) := by
  intro i hi
  by_cases hpar : i % 2 = 0
  · have hi_eq : i = 2 * (i / 2) := by omega
    rw [hi_eq, snakeSeq_prefix_even m (i / 2) (by omega)]
    have hmul : 2 * (i / 2 * (2 * m + 1)) = 2 * (i / 2) * (2 * m + 1) := (Nat.mul_assoc _ _ _).symm
    omega
  · have hj : i / 2 < m := by omega
    have hi_eq : i = 2 * (i / 2) + 1 := by omega
    rw [hi_eq, snakeSeq_prefix_odd m (i / 2) hj]
    have h1 : (2 * (i / 2) + 1) * (2 * m + 1) = 2 * (i / 2 * (2 * m + 1)) + (2 * m + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

/-- Exact total sum of any permutation `π` of `{1, …, n}`: `2 * rangeSum π 0 n = n * (n + 1)`. -/
private theorem perm_total_sum (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  have h1 : rangeSum π 0 n = sumTo (fun u => (π u - 1) + 1) n := by
    rw [rangeSum_eq_sumTo]; apply sumTo_ext; intro u hu; rw [Nat.zero_add]; have := hp.1 u hu; omega
  have hconst : ∀ m, sumTo (fun _ => 1) m = m := fun m => by
    induction m with
    | zero => simp [sumTo]
    | succ m ih => simp [sumTo, ih]
  rw [h1, sumTo_add, hconst]
  have hbij : sumTo (fun u => π u - 1) n = sumTo (fun u => u) n := by
    apply sumTo_bijection_zero n (fun u => π u - 1)
    · intro u hu; have := hp.1 u hu; omega
    · intro u1 u2 h1 h2 heq
      have a1 := hp.1 u1 h1; have a2 := hp.1 u2 h2
      exact hp.2.1 u1 u2 h1 h2 (by omega)
    · intro v hv
      obtain ⟨u, hu, heu⟩ := hp.2.2 (v + 1) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩
  rw [hbij]
  have h2 := two_mul_sumTo_id n
  have hrel : n * (n - 1) + 2 * n = n * (n + 1) := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega
  omega

/-- Upper bound on `prefPE pi e d`: for every valid `(pi, e)` and `d < b`, `prefPE pi e d ≤ 2 * b * d`. -/
theorem prefPE_le_two_mul_b_mul (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ d, d < b → prefPE pi e d ≤ 2 * b * d := by
  intro d
  induction d with
  | zero => intro _; simp [prefPE, sumTo]
  | succ d ih =>
    intro hd
    simp only [prefPE, sumTo] at ih ⊢
    have h1 := ih (by omega)
    have hpi : pi d < b := hpat.2.1 d (by omega)
    have he : e d < b := (hpat.2.2.2.2.1 d (by omega)).2
    have hmul : 2 * b * (d + 1) = 2 * b * d + 2 * b := Nat.mul_succ _ _
    omega

/-- Monotonicity of `digitSum` in its digit-weight function. -/
theorem digitSum_le_of_le (b : Nat) (hb : 2 ≤ b) (W1 W2 : Nat → Nat)
    (hle : ∀ d, d < b → W1 d ≤ W2 d) :
    ∀ k j, digitSum b W1 k j ≤ digitSum b W2 k j
  | 0, _ => by simp [digitSum]
  | k + 1, j => by
    simp only [digitSum]
    have h1 := digitSum_le_of_le b hb W1 W2 hle k (j / b)
    have h2 := hle (j % b) (Nat.mod_lt j (by omega))
    have hmul := Nat.mul_le_mul_left b h1
    omega

theorem digitSum_linear (b c : Nat) (hb : 2 ≤ b) :
    ∀ k j, j < b ^ k → digitSum b (fun d => c * d) k j = c * j := by
  intro k j hj
  have h := digitSum_add_linear b hb (fun _ => 0) c k j hj
  have hzero : ∀ m a, digitSum b (fun _ => 0) m a = 0 := by
    intro m; induction m with
    | zero => intro _; simp [digitSum]
    | succ m ih => intro a; simp [digitSum, ih]
  rw [hzero] at h
  simpa using h

/-- `minDigitSeq b k pi e` has flat macroscopic shape with `C = b + 1` for EVERY `b ≥ 2, k ≥ 1`
    and EVERY valid pattern `(pi, e)` (in particular `digit_ov12` has `C = 13 ≤ 24`). -/
theorem minDigitSeq_hasFlatMacroShape (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    HasFlatMacroShape (2 * b ^ k) (b + 1) (minDigitSeq b k pi e) := by
  have hb : 2 ≤ b := hpat.1
  have hbk_ge : b ≤ b ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.pow_succ]
    have hp := pow_pos_of_ge2 b m hb
    have h1 : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b hp
    omega
  have hlo_w : ∀ d, d < b → (2 * b ^ k - b + 1) * d ≤ wF b k pi e d := by
    intro d _; unfold wF; rw [Nat.mul_comm]; omega
  have hhi_w : ∀ d, d < b → wF b k pi e d ≤ (2 * b ^ k + b + 1) * d := by
    intro d hd
    unfold wF
    have hpe := prefPE_le_two_mul_b_mul b pi e hpat d hd
    have h1 : (2 * b ^ k - b + 1) * d + 2 * b * d = (2 * b ^ k + b + 1) * d := by
      rw [← Nat.add_mul]
      have : (2 * b ^ k - b + 1) + 2 * b = 2 * b ^ k + b + 1 := by omega
      rw [this]
    rw [Nat.mul_comm d (2 * b ^ k - b + 1)]
    omega
  have heven_bd : ∀ j, j ≤ b ^ k →
      (2 * rangeSum (minDigitSeq b k pi e) 0 (2 * j) : Int) -
        ((2 * j * (2 * b ^ k + 1) : Nat) : Int) ≤ ((b * (2 * b ^ k) : Nat) : Int) ∧
      ((2 * j * (2 * b ^ k + 1) : Nat) : Int) -
        (2 * rangeSum (minDigitSeq b k pi e) 0 (2 * j) : Int) ≤ ((b * (2 * b ^ k) : Nat) : Int) := by
    intro j hj
    by_cases hfull : j = b ^ k
    · subst hfull
      have htot := perm_total_sum (2 * b ^ k) (minDigitSeq b k pi e) (minDigit_isPerm b k pi e hpat)
      omega
    · have hjlt : j < b ^ k := by omega
      rw [minDigit_prefix_F b pi e hpat k j hjlt]
      have hlo := digitSum_le_of_le b hb _ (wF b k pi e) hlo_w k j
      have hhi := digitSum_le_of_le b hb (wF b k pi e) _ hhi_w k j
      rw [digitSum_linear b _ hb k j hjlt] at hlo hhi
      have he1 : (2 * b ^ k - b + 1) * j + b * j = (2 * b ^ k + 1) * j := by
        rw [← Nat.add_mul]
        have : 2 * b ^ k - b + 1 + b = 2 * b ^ k + 1 := by omega
        rw [this]
      have he2 : (2 * b ^ k + 1) * j + b * j = (2 * b ^ k + b + 1) * j := by
        rw [← Nat.add_mul]
        have : 2 * b ^ k + 1 + b = 2 * b ^ k + b + 1 := by omega
        rw [this]
      have hjb : b * j ≤ b * b ^ k := Nat.mul_le_mul_left b (by omega)
      have hcomm : 2 * j * (2 * b ^ k + 1) = 2 * ((2 * b ^ k + 1) * j) := by
        rw [Nat.mul_assoc, Nat.mul_comm j (2 * b ^ k + 1)]
      have h2b : 2 * (b * b ^ k) = b * (2 * b ^ k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]
      omega
  intro i hi
  by_cases hpar : i % 2 = 0
  · have hi_eq : i = 2 * (i / 2) := by omega
    rw [hi_eq]
    have h := heven_bd (i / 2) (by omega)
    have hmul : (b + 1) * (2 * b ^ k) = b * (2 * b ^ k) + 2 * b ^ k := Nat.succ_mul b _
    rw [hmul, Int.natCast_add]
    omega
  · have hj : i / 2 < b ^ k := by omega
    have hi_eq : i = 2 * (i / 2) + 1 := by omega
    rw [hi_eq]
    have h := heven_bd (i / 2) (by omega)
    have hstep : rangeSum (minDigitSeq b k pi e) 0 (2 * (i / 2) + 1) =
        rangeSum (minDigitSeq b k pi e) 0 (2 * (i / 2)) + minDigitSeq b k pi e (2 * (i / 2)) := by
      simp [rangeSum]
    have hval := (minDigit_isPerm b k pi e hpat).1 (2 * (i / 2)) (by omega)
    have hmul1 : (2 * (i / 2) + 1) * (2 * b ^ k + 1) = 2 * (i / 2) * (2 * b ^ k + 1) + (2 * b ^ k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : (b + 1) * (2 * b ^ k) = b * (2 * b ^ k) + 2 * b ^ k := Nat.succ_mul b _
    rw [hstep, hmul1, hmul2, Int.natCast_add, Int.natCast_add]
    omega

/-! ## Section 2: Exact `SameWindowMultiset W L` (`winW` / `win16`) Microscopic Collapse Theorem -/

/-- Window-matched digit-additive permutation of length `W * (2 * b^k)`:
    inside each of the `W` windows of length `L = 2 * b^k`, uses the EXACT same multiset of
    values as `snakeSeq (W * b^k)` (`w*m+1..(w+1)*m` at even offsets and
    `W*L-(w+1)*m+1..W*L-w*m` at odd offsets), ordered internally by `minDigitSeq b k pi e`. -/
def snakeWindowDigit (W b k : Nat) (pi e : Nat → Nat) (idx : Nat) : Nat :=
  let m := b ^ k
  let L := 2 * m
  let w := idx / L
  let r := idx % L
  if r % 2 = 0 then w * m + minDigitSeq b k pi e r
  else (W * L - (w + 2) * m) + minDigitSeq b k pi e r

private theorem minDigitSeq_even_bounds (b k : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (u : Nat) (hu : u < b ^ k) :
    1 ≤ minDigitSeq b k pi e (2 * u) ∧ minDigitSeq b k pi e (2 * u) ≤ b ^ k := by
  unfold minDigitSeq
  have hm : 2 * u % 2 = 0 := Nat.mul_mod_right 2 u
  have hd : 2 * u / 2 = u := Nat.mul_div_right u (by omega)
  simp only [hm, hd, ↓reduceIte, xVal]
  have hdv := digitVal_lt b pi e hpat k u hu
  omega

private theorem minDigitSeq_odd_bounds (b k : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (u : Nat) (hu : u < b ^ k) :
    b ^ k + 1 ≤ minDigitSeq b k pi e (2 * u + 1) ∧ minDigitSeq b k pi e (2 * u + 1) ≤ 2 * b ^ k := by
  unfold minDigitSeq
  have hm : (2 * u + 1) % 2 ≠ 0 := by omega
  have hd : (2 * u + 1) / 2 = u := by omega
  simp only [hm, hd, ↓reduceIte]
  have hy := yVal_bounds b pi e hpat k u hu
  omega

/-- Exact window-by-window multiset identity between `snakeSeq (W * b^k)` and
    `snakeWindowDigit W b k pi e` for EVERY `W ≥ 1, b ≥ 2, k ≥ 1` and valid `(pi, e)`. -/
theorem snakeWindowDigit_sameWindowMultiset (W b k : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    SameWindowMultiset W (2 * b ^ k) (snakeSeq (W * b ^ k)) (snakeWindowDigit W b k pi e) := by
  have hb : 2 ≤ b := hpat.1
  have hm_pos : 0 < b ^ k := pow_pos_of_ge2 b k hb
  let m := b ^ k
  let L := 2 * m
  have hp_md : IsPerm L (minDigitSeq b k pi e) := minDigit_isPerm b k pi e hpat
  intro w hw
  let τ : Nat → Nat := fun j =>
    let v := minDigitSeq b k pi e j
    if j % 2 = 0 then 2 * (v - 1) else 2 * (2 * m - v) + 1
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only [τ]
    by_cases hpar : j % 2 = 0
    · have hj_eq : j = 2 * (j / 2) := by omega
      have hbd := minDigitSeq_even_bounds b k pi e hpat (j / 2) (by omega)
      rw [← hj_eq] at hbd
      simp only [hpar, ↓reduceIte]; omega
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have hbd := minDigitSeq_odd_bounds b k pi e hpat (j / 2) (by omega)
      rw [← hj_eq] at hbd
      simp only [hpar, ↓reduceIte]; omega
  · intro j1 j2 hj1 hj2 heq
    dsimp only [τ] at heq
    by_cases h1 : j1 % 2 = 0 <;> by_cases h2 : j2 % 2 = 0
    · simp only [h1, h2, ↓reduceIte] at heq
      have hbd1 := minDigitSeq_even_bounds b k pi e hpat (j1 / 2) (by omega)
      have hbd2 := minDigitSeq_even_bounds b k pi e hpat (j2 / 2) (by omega)
      have e1 : 2 * (j1 / 2) = j1 := by omega
      have e2 : 2 * (j2 / 2) = j2 := by omega
      rw [e1] at hbd1; rw [e2] at hbd2
      exact hp_md.2.1 j1 j2 hj1 hj2 (by omega)
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have hbd1 := minDigitSeq_odd_bounds b k pi e hpat (j1 / 2) (by omega)
      have hbd2 := minDigitSeq_odd_bounds b k pi e hpat (j2 / 2) (by omega)
      have e1 : 2 * (j1 / 2) + 1 = j1 := by omega
      have e2 : 2 * (j2 / 2) + 1 = j2 := by omega
      rw [e1] at hbd1; rw [e2] at hbd2
      exact hp_md.2.1 j1 j2 hj1 hj2 (by omega)
  · intro y hy
    by_cases hpar : y % 2 = 0
    · let val := y / 2 + 1
      obtain ⟨j, hj, hv⟩ := hp_md.2.2 val (by omega) (by omega)
      have hj_even : j % 2 = 0 := by
        by_cases hje : j % 2 = 0
        · exact hje
        · exfalso
          have hbd := minDigitSeq_odd_bounds b k pi e hpat (j / 2) (by omega)
          have e : 2 * (j / 2) + 1 = j := by omega
          rw [e, hv] at hbd; omega
      refine ⟨j, hj, ?_⟩
      dsimp only [τ]; simp only [hj_even, ↓reduceIte, hv]; omega
    · let val := 2 * m - y / 2
      obtain ⟨j, hj, hv⟩ := hp_md.2.2 val (by omega) (by omega)
      have hj_odd : j % 2 ≠ 0 := by
        intro hev
        have hbd := minDigitSeq_even_bounds b k pi e hpat (j / 2) (by omega)
        have e : 2 * (j / 2) = j := by omega
        rw [e, hv] at hbd; omega
      refine ⟨j, hj, ?_⟩
      dsimp only [τ]; simp only [hj_odd, ↓reduceIte, hv]; omega
  · intro j hj
    have hdiv : (w * L + j) / L = w := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (w * L + j) % L = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    unfold snakeWindowDigit
    dsimp only [τ]
    change (if (w * L + j) % L % 2 = 0 then (w * L + j) / L * m + minDigitSeq b k pi e ((w * L + j) % L)
      else W * L - ((w * L + j) / L + 2) * m + minDigitSeq b k pi e ((w * L + j) % L)) =
      snakeSeq (W * m) (w * L + if j % 2 = 0 then 2 * (minDigitSeq b k pi e j - 1)
        else 2 * (2 * m - minDigitSeq b k pi e j) + 1)
    rw [hdiv, hmod]
    by_cases hpar : j % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hbd := minDigitSeq_even_bounds b k pi e hpat (j / 2) (by omega)
      have hj_eq : 2 * (j / 2) = j := by omega
      rw [hj_eq] at hbd
      have hidx : w * L + 2 * (minDigitSeq b k pi e j - 1) = 2 * (w * m + (minDigitSeq b k pi e j - 1)) := by
        have : w * L = 2 * (w * m) := by dsimp only [L]; rw [Nat.mul_left_comm]
        omega
      rw [hidx, snakeSeq_even]; omega
    · simp only [hpar, ↓reduceIte]
      have hbd := minDigitSeq_odd_bounds b k pi e hpat (j / 2) (by omega)
      have hj_eq : 2 * (j / 2) + 1 = j := by omega
      rw [hj_eq] at hbd
      have hidx : w * L + (2 * (2 * m - minDigitSeq b k pi e j) + 1) =
          2 * (w * m + (2 * m - minDigitSeq b k pi e j)) + 1 := by
        have : w * L = 2 * (w * m) := by dsimp only [L]; rw [Nat.mul_left_comm]
        omega
      rw [hidx, snakeSeq_odd]
      have hwl : W * L = 2 * (W * m) := by dsimp only [L]; rw [Nat.mul_left_comm]
      have hw2 : (w + 2) * m = w * m + 2 * m := by rw [Nat.add_mul]
      have hw_le : (w + 1) * m ≤ W * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hw_le
      omega

theorem snakeWindowDigit_isPerm (W b k : Nat) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    IsPerm (W * (2 * b ^ k)) (snakeWindowDigit W b k pi e) := by
  have hb : 2 ≤ b := hpat.1
  have hm_pos : 0 < b ^ k := pow_pos_of_ge2 b k hb
  have hn : W * (2 * b ^ k) = 2 * (W * b ^ k) := by rw [Nat.mul_left_comm]
  have hp_sn : IsPerm (W * (2 * b ^ k)) (snakeSeq (W * b ^ k)) := by
    rw [hn]; exact snakeSeq_isPerm (W * b ^ k)
  exact sameWindowMultiset_isPerm W (2 * b ^ k) _ _ (by omega) hp_sn
    (snakeWindowDigit_sameWindowMultiset W b k pi e hpat)

/-- Single-digit weight for `snakeWindowDigit`: replaces `2 * b^k` with `n = W * (2 * b^k)`. -/
def wFW (W b k : Nat) (pi e : Nat → Nat) (d : Nat) : Nat :=
  d * (W * (2 * b ^ k) - b + 1) + prefPE pi e d

def wGW (W b k : Nat) (pi e : Nat → Nat) (d : Nat) : Nat :=
  wFW W b k pi e d + pi d

/-- Exact even-offset prefix sum of `snakeWindowDigit` inside window `w < W`. -/
theorem snakeWindowDigit_prefix_F (W b k : Nat) (hW : 1 ≤ W) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (w u : Nat) (hw : w < W) (hu : u < b ^ k) :
    rangeSum (snakeWindowDigit W b k pi e) 0 (w * (2 * b ^ k) + 2 * u) =
      w * b ^ k * (W * (2 * b ^ k) + 1) + digitSum b (wFW W b k pi e) k u := by
  have hb : 2 ≤ b := hpat.1
  have hm_pos : 0 < b ^ k := pow_pos_of_ge2 b k hb
  let m := b ^ k
  let L := 2 * m
  let n := W * L
  have hsw := snakeWindowDigit_sameWindowMultiset W b k pi e hpat
  rw [rangeSum_add, Nat.zero_add,
    sameWindowMultiset_prefSum_boundary W L _ _ hsw w (by omega)]
  have hwl : w * L = 2 * (w * m) := by dsimp only [L]; rw [Nat.mul_left_comm]
  have hn : 2 * (W * m) = n := by dsimp only [n, L]; rw [Nat.mul_left_comm]
  rw [hwl, snakeSeq_prefix_even (W * m) (w * m) (Nat.mul_le_mul_right m (by omega)), hn]
  have hpair_add : ∀ j, j ≤ m →
      rangeSum (snakeWindowDigit W b k pi e) (w * L) (2 * j) =
        j * (n - L) + rangeSum (minDigitSeq b k pi e) 0 (2 * j) := by
    intro j
    induction j with
    | zero => intro _; simp [rangeSum]
    | succ j ih =>
      intro hj
      have hstep : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [hstep, rangeSum_add, rangeSum_add, Nat.zero_add, ih (by omega)]
      simp only [rangeSum, Nat.zero_add, Nat.add_zero]
      have h1_lt : 2 * j < L := by omega
      have h2_lt : 2 * j + 1 < L := by omega
      have hdiv0 : (w * L + 2 * j) / L = w := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt h1_lt, Nat.add_zero]
      have hmod0 : (w * L + 2 * j) % L = 2 * j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt]
      have hdiv1 : (w * L + 2 * j + 1) / L = w := by
        have e : w * L + 2 * j + 1 = w * L + (2 * j + 1) := by omega
        rw [e, Nat.mul_comm, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt h2_lt, Nat.add_zero]
      have hmod1 : (w * L + 2 * j + 1) % L = 2 * j + 1 := by
        have e : w * L + 2 * j + 1 = w * L + (2 * j + 1) := by omega
        rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2_lt]
      have hev : snakeWindowDigit W b k pi e (w * L + 2 * j) =
          w * m + minDigitSeq b k pi e (2 * j) := by
        unfold snakeWindowDigit
        change (if (w * L + 2 * j) % L % 2 = 0 then (w * L + 2 * j) / L * m + minDigitSeq b k pi e ((w * L + 2 * j) % L)
          else n - ((w * L + 2 * j) / L + 2) * m + minDigitSeq b k pi e ((w * L + 2 * j) % L)) = _
        rw [hdiv0, hmod0]
        simp [Nat.mul_mod_right]
      have hodd : snakeWindowDigit W b k pi e (w * L + 2 * j + 1) =
          (n - (w + 2) * m) + minDigitSeq b k pi e (2 * j + 1) := by
        unfold snakeWindowDigit
        change (if (w * L + 2 * j + 1) % L % 2 = 0 then (w * L + 2 * j + 1) / L * m + minDigitSeq b k pi e ((w * L + 2 * j + 1) % L)
          else n - ((w * L + 2 * j + 1) / L + 2) * m + minDigitSeq b k pi e ((w * L + 2 * j + 1) % L)) = _
        rw [hdiv1, hmod1]
        have hm1 : (2 * j + 1) % 2 = 1 := by omega
        simp [hm1]
      rw [hev, hodd]
      have hw2 : (w + 2) * m = w * m + L := by dsimp only [L]; rw [Nat.add_mul]
      have hle : w * m + L ≤ n := by
        have h1 : (w + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.succ_mul] at h1
        have h2 : w * m ≤ w * L := Nat.mul_le_mul_left w (by omega)
        omega
      have hmul : (j + 1) * (n - L) = j * (n - L) + (n - L) := Nat.succ_mul j _
      omega
  rw [← hwl, hpair_add u (by omega), minDigit_prefix_F b pi e hpat k u hu]
  have hbk_ge : b ≤ L := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hp := pow_pos_of_ge2 b r hb
    have hpow : b ^ (r + 1) = b ^ r * b := Nat.pow_succ b r
    have : 1 * b ≤ b ^ r * b := Nat.mul_le_mul_right b hp
    dsimp only [L, m]; omega
  have hL_le_n : L ≤ n := by
    have : 1 * L ≤ W * L := Nat.mul_le_mul_right L hW
    omega
  have hw_fun : wFW W b k pi e = fun d => wF b k pi e d + (n - L) * d := by
    funext d
    unfold wFW wF
    have hdiff : n - b + 1 = (L - b + 1) + (n - L) := by omega
    change d * (n - b + 1) + prefPE pi e d = d * (L - b + 1) + prefPE pi e d + (n - L) * d
    rw [hdiff, Nat.mul_add, Nat.mul_comm d (n - L)]
    omega
  rw [hw_fun, digitSum_add_linear b hb (wF b k pi e) (n - L) k u hu]
  rw [Nat.mul_comm u (n - L)]
  dsimp only [m, n, L]
  omega

/-- Exact odd-offset prefix sum of `snakeWindowDigit` inside window `w < W`. -/
theorem snakeWindowDigit_prefix_G (W b k : Nat) (hW : 1 ≤ W) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (w u : Nat) (hw : w < W) (hu : u < b ^ k) :
    rangeSum (snakeWindowDigit W b k pi e) 0 (w * (2 * b ^ k) + (2 * u + 1)) =
      w * b ^ k * (W * (2 * b ^ k) + 1) + w * b ^ k + 1 + digitSum b (wGW W b k pi e) k u := by
  have hb : 2 ≤ b := hpat.1
  have hm_pos : 0 < b ^ k := pow_pos_of_ge2 b k hb
  have hstep : w * (2 * b ^ k) + (2 * u + 1) = (w * (2 * b ^ k) + 2 * u) + 1 := by omega
  rw [hstep]
  simp only [rangeSum, Nat.zero_add]
  rw [snakeWindowDigit_prefix_F W b k hW hk pi e hpat w u hw hu]
  have hlt : 2 * u < 2 * b ^ k := by omega
  have hdiv : (w * (2 * b ^ k) + 2 * u) / (2 * b ^ k) = w := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < 2 * b ^ k), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hmod : (w * (2 * b ^ k) + 2 * u) % (2 * b ^ k) = 2 * u := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hev : snakeWindowDigit W b k pi e (w * (2 * b ^ k) + 2 * u) = w * b ^ k + (1 + digitVal b k pi u) := by
    unfold snakeWindowDigit
    dsimp only []
    rw [hdiv, hmod]
    simp only [Nat.mul_mod_right, ↓reduceIte, minDigitSeq, Nat.mul_div_right _ (by omega : 0 < 2), xVal]
  rw [hev]
  have hadd : ∀ r a, digitSum b (wFW W b k pi e) r a + digitVal b r pi a =
      digitSum b (wGW W b k pi e) r a := by
    intro r; induction r with
    | zero => intro a; simp [digitSum, digitVal]
    | succ r ih =>
      intro a; simp only [digitSum, digitVal, wGW]
      rw [← ih (a / b), Nat.mul_add]; omega
  rw [← hadd k u]; omega

/-- Universal subquadratic upper bound for `snakeWindowDigit W b k pi e` from `k`-independent
    tables `L_FF, L_GG, L_GF` covering `ffPair`, `ggPair`, `gfPair`. -/
theorem snakeWindowDigit_table_bound (W b k : Nat) (hW : 1 ≤ W) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e)
    (L_FF L_GG L_GF : List (Int × Int))
    (hFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffPair pi e d0 d1 ∈ L_FF)
    (hGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggPair pi e d0 d1 ∈ L_GG)
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfPair pi e d0 d1 ∈ L_GF) :
    distinctSumCount (W * (2 * b ^ k)) (snakeWindowDigit W b k pi e) ≤
      W * L_FF.length ^ k + W * L_GG.length ^ k + 2 * W * W * L_GF.length ^ k + W * (2 * b ^ k) := by
  have hb : 2 ≤ b := hpat.1
  have hm_pos : 0 < b ^ k := pow_pos_of_ge2 b k hb
  let K : Int := ((W * (2 * b ^ k) - b + 1 : Nat) : Int)
  have hev_FF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ffPair pi e d0 d1) = (wFW W b k pi e d1 : Int) - (wFW W b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, ffPair, wFW, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hev_GG : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ggPair pi e d0 d1) = (wGW W b k pi e d1 : Int) - (wGW W b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, ggPair, wGW, wFW, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  have hev_GF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (gfPair pi e d0 d1) = (wGW W b k pi e d1 : Int) - (wFW W b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, gfPair, wGW, wFW, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]; omega
  let covFF : List Nat :=
    (List.range W).flatMap fun dw =>
      (listPow L_FF k).map fun xs =>
        (((dw * b ^ k * (W * (2 * b ^ k) + 1) : Nat) : Int) + evalTuple b K xs).natAbs
  let covGG : List Nat :=
    (List.range W).flatMap fun dw =>
      (listPow L_GG k).map fun xs =>
        (((dw * b ^ k * (W * (2 * b ^ k) + 1) + dw * b ^ k : Nat) : Int) + evalTuple b K xs).natAbs
  let covEO : List Nat :=
    (List.range W).flatMap fun w1 =>
      (List.range W).flatMap fun w2 =>
        (listPow L_GF k).map fun xs =>
          ((((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) + w2 * b ^ k + 1 : Nat) : Int) + evalTuple b K xs).natAbs
  let covOE : List Nat :=
    (List.range W).flatMap fun w1 =>
      (List.range W).flatMap fun w2 =>
        (listPow L_GF k).map fun xs =>
          ((((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) : Nat) : Int) -
            ((w1 * b ^ k + 1 : Nat) : Int) - evalTuple b K xs).natAbs
  let covT : List Nat := (List.range (W * (2 * b ^ k))).map fun u =>
    rangeSum (snakeWindowDigit W b k pi e) 0 (W * (2 * b ^ k)) - rangeSum (snakeWindowDigit W b k pi e) 0 u
  let cover : List Nat := covFF ++ covGG ++ covEO ++ covOE ++ covT
  have hsub : ∀ s ∈ (allConsecSums (W * (2 * b ^ k)) (snakeWindowDigit W b k pi e)).eraseDups, s ∈ cover := by
    intro s hs
    rw [List.mem_eraseDups] at hs
    obtain ⟨a, d, ha, hd, rfl⟩ := mem_all (W * (2 * b ^ k)) (snakeWindowDigit W b k pi e) s hs
    have hseg : segSum (snakeWindowDigit W b k pi e) a (a + d) =
        rangeSum (snakeWindowDigit W b k pi e) 0 (a + (d + 1)) - rangeSum (snakeWindowDigit W b k pi e) 0 a := by
      have h := seg_eq (snakeWindowDigit W b k pi e) a d; omega
    have hmono : rangeSum (snakeWindowDigit W b k pi e) 0 a ≤
        rangeSum (snakeWindowDigit W b k pi e) 0 (a + (d + 1)) := by
      have h := seg_eq (snakeWindowDigit W b k pi e) a d; omega
    by_cases hcn : a + (d + 1) = W * (2 * b ^ k)
    · have ht : segSum (snakeWindowDigit W b k pi e) a (a + d) ∈ covT := by
        rw [hseg, hcn]
        exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩
      simp only [cover, List.mem_append]; exact Or.inr ht
    · have hclt : a + (d + 1) < W * (2 * b ^ k) := by omega
      have hLpos : 0 < 2 * b ^ k := by omega
      let w1 := a / (2 * b ^ k)
      let r1 := a % (2 * b ^ k)
      let u1 := r1 / 2
      let w2 := (a + (d + 1)) / (2 * b ^ k)
      let r2 := (a + (d + 1)) % (2 * b ^ k)
      let u2 := r2 / 2
      have hwa : w1 < W := (Nat.div_lt_iff_lt_mul hLpos).mpr ha
      have hwc : w2 < W := (Nat.div_lt_iff_lt_mul hLpos).mpr hclt
      have hra : r1 < 2 * b ^ k := Nat.mod_lt a hLpos
      have hrc : r2 < 2 * b ^ k := Nat.mod_lt (a + (d + 1)) hLpos
      have hwac : w1 ≤ w2 := Nat.div_le_div_right (by omega)
      have ha_eq : a = w1 * (2 * b ^ k) + r1 := by
        have := Nat.div_add_mod a (2 * b ^ k); rw [Nat.mul_comm] at this; dsimp only [w1, r1]; omega
      have hc_eq : a + (d + 1) = w2 * (2 * b ^ k) + r2 := by
        have := Nat.div_add_mod (a + (d + 1)) (2 * b ^ k); rw [Nat.mul_comm] at this; dsimp only [w2, r2]; omega
      have hw21 : w2 - w1 < W := Nat.lt_of_le_of_lt (Nat.sub_le w2 w1) hwc
      have hdw : w2 * b ^ k * (W * (2 * b ^ k) + 1) =
          w1 * b ^ k * (W * (2 * b ^ k) + 1) + (w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) := by
        have e : w2 = w1 + (w2 - w1) := by omega
        calc w2 * b ^ k * (W * (2 * b ^ k) + 1)
            = (w1 + (w2 - w1)) * b ^ k * (W * (2 * b ^ k) + 1) := by rw [← e]
          _ = (w1 * b ^ k + (w2 - w1) * b ^ k) * (W * (2 * b ^ k) + 1) := by rw [Nat.add_mul]
          _ = w1 * b ^ k * (W * (2 * b ^ k) + 1) + (w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) := by rw [Nat.add_mul]
      have hdwm : w2 * b ^ k = w1 * b ^ k + (w2 - w1) * b ^ k := by
        have e : w2 = w1 + (w2 - w1) := by omega
        calc w2 * b ^ k = (w1 + (w2 - w1)) * b ^ k := by rw [← e]
          _ = w1 * b ^ k + (w2 - w1) * b ^ k := Nat.add_mul _ _ _
      by_cases hp1 : r1 % 2 = 0 <;> by_cases hp2 : r2 % 2 = 0
      · -- Even → Even
        have ha' : a = w1 * (2 * b ^ k) + 2 * u1 := by omega
        have hc' : a + (d + 1) = w2 * (2 * b ^ k) + 2 * u2 := by omega
        have hpa := snakeWindowDigit_prefix_F W b k hW hk pi e hpat w1 u1 hwa (by omega)
        have hpc := snakeWindowDigit_prefix_F W b k hW hk pi e hpat w2 u2 hwc (by omega)
        rw [← ha'] at hpa; rw [← hc'] at hpc
        have hev := evalTuple_digitPairs b (wFW W b k pi e) (wFW W b k pi e) (ffPair pi e) K hev_FF hb k u1 u2
        have hcast : ((segSum (snakeWindowDigit W b k pi e) a (a + d) : Nat) : Int) =
            (((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) : Nat) : Int) +
              evalTuple b K (digitPairs b (ffPair pi e) k u1 u2) := by
          rw [hseg, hev]; omega
        have hmem : segSum (snakeWindowDigit W b k pi e) a (a + d) ∈ covFF := by
          simp only [covFF, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨w2 - w1, hw21, digitPairs b (ffPair pi e) k u1 u2,
            digitPairs_mem hb hFF_cov k u1 u2, ?_⟩
          rw [← hcast]; rfl
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hmem)))
      · -- Even → Odd
        have ha' : a = w1 * (2 * b ^ k) + 2 * u1 := by omega
        have hc' : a + (d + 1) = w2 * (2 * b ^ k) + (2 * u2 + 1) := by omega
        have hpa := snakeWindowDigit_prefix_F W b k hW hk pi e hpat w1 u1 hwa (by omega)
        have hpc := snakeWindowDigit_prefix_G W b k hW hk pi e hpat w2 u2 hwc (by omega)
        rw [← ha'] at hpa; rw [← hc'] at hpc
        have hev := evalTuple_digitPairs b (wFW W b k pi e) (wGW W b k pi e) (gfPair pi e) K hev_GF hb k u1 u2
        have hcast : ((segSum (snakeWindowDigit W b k pi e) a (a + d) : Nat) : Int) =
            ((((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) + w2 * b ^ k + 1 : Nat) : Int) +
              evalTuple b K (digitPairs b (gfPair pi e) k u1 u2)) := by
          rw [hseg, hev]; omega
        have hmem : segSum (snakeWindowDigit W b k pi e) a (a + d) ∈ covEO := by
          simp only [covEO, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨w1, hwa, w2, hwc, digitPairs b (gfPair pi e) k u1 u2,
            digitPairs_mem hb hGF_cov k u1 u2, ?_⟩
          rw [← hcast]; rfl
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inr hmem))
      · -- Odd → Even
        have ha' : a = w1 * (2 * b ^ k) + (2 * u1 + 1) := by omega
        have hc' : a + (d + 1) = w2 * (2 * b ^ k) + 2 * u2 := by omega
        have hpa := snakeWindowDigit_prefix_G W b k hW hk pi e hpat w1 u1 hwa (by omega)
        have hpc := snakeWindowDigit_prefix_F W b k hW hk pi e hpat w2 u2 hwc (by omega)
        rw [← ha'] at hpa; rw [← hc'] at hpc
        have hev := evalTuple_digitPairs b (wFW W b k pi e) (wGW W b k pi e) (gfPair pi e) K hev_GF hb k u2 u1
        have hcast : ((segSum (snakeWindowDigit W b k pi e) a (a + d) : Nat) : Int) =
            ((((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) : Nat) : Int) -
              ((w1 * b ^ k + 1 : Nat) : Int) -
              evalTuple b K (digitPairs b (gfPair pi e) k u2 u1)) := by
          rw [hseg, hev]; omega
        have hmem : segSum (snakeWindowDigit W b k pi e) a (a + d) ∈ covOE := by
          simp only [covOE, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨w1, hwa, w2, hwc, digitPairs b (gfPair pi e) k u2 u1,
            digitPairs_mem hb hGF_cov k u2 u1, ?_⟩
          rw [← hcast]; rfl
        simp only [cover, List.mem_append]; exact Or.inl (Or.inr hmem)
      · -- Odd → Odd
        have ha' : a = w1 * (2 * b ^ k) + (2 * u1 + 1) := by omega
        have hc' : a + (d + 1) = w2 * (2 * b ^ k) + (2 * u2 + 1) := by omega
        have hpa := snakeWindowDigit_prefix_G W b k hW hk pi e hpat w1 u1 hwa (by omega)
        have hpc := snakeWindowDigit_prefix_G W b k hW hk pi e hpat w2 u2 hwc (by omega)
        rw [← ha'] at hpa; rw [← hc'] at hpc
        have hev := evalTuple_digitPairs b (wGW W b k pi e) (wGW W b k pi e) (ggPair pi e) K hev_GG hb k u1 u2
        have hcast : ((segSum (snakeWindowDigit W b k pi e) a (a + d) : Nat) : Int) =
            (((w2 - w1) * b ^ k * (W * (2 * b ^ k) + 1) + (w2 - w1) * b ^ k : Nat) : Int) +
              evalTuple b K (digitPairs b (ggPair pi e) k u1 u2) := by
          rw [hseg, hev]; omega
        have hmem : segSum (snakeWindowDigit W b k pi e) a (a + d) ∈ covGG := by
          simp only [covGG, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨w2 - w1, hw21, digitPairs b (ggPair pi e) k u1 u2,
            digitPairs_mem hb hGG_cov k u1 u2, ?_⟩
          rw [← hcast]; rfl
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
  have hle := length_le_of_nodup_subset (nodup_eraseDups (allConsecSums (W * (2 * b ^ k)) (snakeWindowDigit W b k pi e))) hsub
  have hlen_ff : covFF.length = W * L_FF.length ^ k := by
    dsimp only [covFF]
    rw [length_flatMap_const (List.range W) _ (L_FF.length ^ k) (fun _ _ => by simp [listPow_length]),
      List.length_range]
  have hlen_gg : covGG.length = W * L_GG.length ^ k := by
    dsimp only [covGG]
    rw [length_flatMap_const (List.range W) _ (L_GG.length ^ k) (fun _ _ => by simp [listPow_length]),
      List.length_range]
  have hlen_eo : covEO.length = W * (W * L_GF.length ^ k) := by
    dsimp only [covEO]
    rw [length_flatMap_const (List.range W) _ (W * L_GF.length ^ k) (fun _ _ => by
      rw [length_flatMap_const (List.range W) _ (L_GF.length ^ k) (fun _ _ => by simp [listPow_length]),
        List.length_range]), List.length_range]
  have hlen_oe : covOE.length = W * (W * L_GF.length ^ k) := by
    dsimp only [covOE]
    rw [length_flatMap_const (List.range W) _ (W * L_GF.length ^ k) (fun _ _ => by
      rw [length_flatMap_const (List.range W) _ (L_GF.length ^ k) (fun _ _ => by simp [listPow_length]),
        List.length_range]), List.length_range]
  have hlen_t : covT.length = W * (2 * b ^ k) := by simp [covT]
  have hlen_cov : cover.length = covFF.length + covGG.length + covEO.length + covOE.length + covT.length := by
    simp only [cover, List.length_append]
  have h2w : W * (W * L_GF.length ^ k) + W * (W * L_GF.length ^ k) = 2 * W * W * L_GF.length ^ k := by
    calc W * (W * L_GF.length ^ k) + W * (W * L_GF.length ^ k)
        = 2 * (W * (W * L_GF.length ^ k)) := (Nat.two_mul _).symm
      _ = (2 * W) * (W * L_GF.length ^ k) := (Nat.mul_assoc 2 W _).symm
      _ = 2 * W * W * L_GF.length ^ k := (Nat.mul_assoc (2 * W) W _).symm
  unfold distinctSumCount
  omega

private theorem pat3_valid' : ValidPattern 3 pat3_pi pat3_e :=
  validPattern_of_check 3 pat3_pi pat3_e (by decide)

/-- **Theorem 2 (`sameWindowMultiset_microscopic_gap` — Scope `ALL` / `MIN-ALL`):**
    For EVERY window count `W ≥ 1` (in particular `W = 16`, formalizing `win16`) and EVERY `k ≥ 1`,
    at `n = W * (2 * 3^k)`, there exist two permutations `π_sn` and `π_dg` of `{1, …, n}` with:
      1. IDENTICAL `W`-window multisets (`SameWindowMultiset W (2 * 3^k) π_sn π_dg`),
      2. `4 * S(π_sn) ≥ n² + 2*n` (`≥ 1/4 n²`, exact `snakeSeq`),
      3. `S(π_dg) ≤ (2*W² + 2*W) * 8^k + n = O_W(n^{log_3 8}) = O_W(n^{1.8928}) = o(n²)`.
    Thus macroscopic `winW` window distributions CANNOT distinguish `1/4 n²` from `o(n²)`! -/
theorem sameWindowMultiset_microscopic_gap (W k : Nat) (hW : 1 ≤ W) (hk : 1 ≤ k) :
    let n := W * (2 * 3 ^ k)
    let π_sn := snakeSeq (W * 3 ^ k)
    let π_dg := snakeWindowDigit W 3 k pat3_pi pat3_e
    IsPerm n π_sn ∧
    IsPerm n π_dg ∧
    SameWindowMultiset W (2 * 3 ^ k) π_sn π_dg ∧
    4 * distinctSumCount n π_sn ≥ n * n + 2 * n ∧
    distinctSumCount n π_dg ≤ (2 * W * W + 2 * W) * 8 ^ k + n := by
  intro n π_sn π_dg
  have hn : n = 2 * (W * 3 ^ k) := by dsimp only [n]; rw [Nat.mul_left_comm]
  have hp_sn : IsPerm n π_sn := by rw [hn]; exact snakeSeq_isPerm (W * 3 ^ k)
  have hp_dg : IsPerm n π_dg := snakeWindowDigit_isPerm W 3 k pat3_pi pat3_e pat3_valid'
  have hsw : SameWindowMultiset W (2 * 3 ^ k) π_sn π_dg :=
    snakeWindowDigit_sameWindowMultiset W 3 k pat3_pi pat3_e pat3_valid'
  have hlo_sn : 4 * distinctSumCount n π_sn ≥ n * n + 2 * n := by
    have hs := (snakeSeq_exact_sandwich (W * 3 ^ k)).1
    dsimp only [π_sn]
    rw [hn]
    have e1 : 2 * (W * 3 ^ k) * (2 * (W * 3 ^ k)) = 4 * ((W * 3 ^ k) * (W * 3 ^ k)) := by
      calc 2 * (W * 3 ^ k) * (2 * (W * 3 ^ k))
          = 2 * ((W * 3 ^ k) * (2 * (W * 3 ^ k))) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * ((W * 3 ^ k) * (W * 3 ^ k))) := by rw [Nat.mul_left_comm (W * 3 ^ k) 2]
        _ = 4 * ((W * 3 ^ k) * (W * 3 ^ k)) := by rw [← Nat.mul_assoc]
    have e2 : (W * 3 ^ k) * (W * 3 ^ k + 1) = (W * 3 ^ k) * (W * 3 ^ k) + W * 3 ^ k := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [e2] at hs
    omega
  have hhi_dg : distinctSumCount n π_dg ≤ (2 * W * W + 2 * W) * 8 ^ k + n := by
    have hcovFF : ∀ d0 d1, d0 < 3 → d1 < 3 → ffPair pat3_pi pat3_e d0 d1 ∈ tablePairs 3 (ffPair pat3_pi pat3_e) :=
      fun d0 d1 h0 h1 => mem_tablePairs 3 (ffPair pat3_pi pat3_e) d0 d1 h0 h1
    have hcovGG : ∀ d0 d1, d0 < 3 → d1 < 3 → ggPair pat3_pi pat3_e d0 d1 ∈ tablePairs 3 (ggPair pat3_pi pat3_e) :=
      fun d0 d1 h0 h1 => mem_tablePairs 3 (ggPair pat3_pi pat3_e) d0 d1 h0 h1
    have hcovGF : ∀ d0 d1, d0 < 3 → d1 < 3 → gfPair pat3_pi pat3_e d0 d1 ∈ tablePairs 3 (gfPair pat3_pi pat3_e) :=
      fun d0 d1 h0 h1 => mem_tablePairs 3 (gfPair pat3_pi pat3_e) d0 d1 h0 h1
    have htb := snakeWindowDigit_table_bound W 3 k hW hk pat3_pi pat3_e pat3_valid'
      (tablePairs 3 (ffPair pat3_pi pat3_e))
      (tablePairs 3 (ggPair pat3_pi pat3_e))
      (tablePairs 3 (gfPair pat3_pi pat3_e))
      hcovFF hcovGG hcovGF
    have hff : (tablePairs 3 (ffPair pat3_pi pat3_e)).length = 7 := by decide
    have hgg : (tablePairs 3 (ggPair pat3_pi pat3_e)).length = 7 := by decide
    have hgf : (tablePairs 3 (gfPair pat3_pi pat3_e)).length = 8 := by decide
    rw [hff, hgg, hgf] at htb
    have h78 : 7 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by omega) k
    have h1 : W * 7 ^ k ≤ W * 8 ^ k := Nat.mul_le_mul_left W h78
    have h2 : W * 8 ^ k + W * 8 ^ k + 2 * W * W * 8 ^ k = (2 * W * W + 2 * W) * 8 ^ k := by
      rw [Nat.add_mul, Nat.mul_assoc 2 W (8 ^ k)]
      omega
    dsimp only [n, π_dg]
    omega
  exact ⟨hp_sn, hp_dg, hsw, hlo_sn, hhi_dg⟩

/-! ## Section 3: Exact 1-Swap Microscopic Discontinuity on `the snake` (`-1/36 n²`) -/

/-- Single far transposition `swapFn (2*r) (8*r + 1)` on `snakeSeq (6*r)` (`n = 12*r`). -/
def snakeOneSwap (r : Nat) : Nat → Nat :=
  swapFn (2 * r) (8 * r + 1) (snakeSeq (6 * r))

theorem snakeOneSwap_isPerm (r : Nat) (hr : 1 ≤ r) : IsPerm (12 * r) (snakeOneSwap r) := by
  have hn : 12 * r = 2 * (6 * r) := by omega
  rw [hn]
  exact swapFn_isPerm (2 * (6 * r)) (2 * r) (8 * r + 1) (by omega) (by omega)
    (snakeSeq (6 * r)) (snakeSeq_isPerm (6 * r))

/-- Exact prefix-sum shift of `snakeOneSwap r`: shifted by `+(7*r - 1)` on `(2*r, 8*r + 1]`,
    and IDENTICAL to `snakeSeq (6*r)` outside! -/
theorem snakeOneSwap_prefix (r : Nat) (hr : 1 ≤ r) :
    ∀ i, i ≤ 12 * r →
      rangeSum (snakeOneSwap r) 0 i =
        rangeSum (snakeSeq (6 * r)) 0 i +
          if 2 * r < i ∧ i ≤ 8 * r + 1 then 7 * r - 1 else 0 := by
  intro i
  induction i with
  | zero => intro _; simp [rangeSum]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    simp only [rangeSum, Nat.zero_add]
    rw [h1]
    by_cases ha : i = 2 * r
    · subst ha
      have hval : snakeOneSwap r (2 * r) = 8 * r := by
        unfold snakeOneSwap swapFn
        simp only [↓reduceIte]
        have hodd : 8 * r + 1 = 2 * (4 * r) + 1 := by omega
        rw [hodd, snakeSeq_odd]; omega
      have hsn : snakeSeq (6 * r) (2 * r) = r + 1 := by
        rw [snakeSeq_even]
      rw [hval, hsn, ite_f (by omega), ite_t (by omega)]; omega
    · by_cases hb : i = 8 * r + 1
      · subst hb
        have hval : snakeOneSwap r (8 * r + 1) = r + 1 := by
          unfold snakeOneSwap swapFn
          have hne : 8 * r + 1 ≠ 2 * r := by omega
          simp only [hne, ↓reduceIte, snakeSeq_even]
        have hsn : snakeSeq (6 * r) (8 * r + 1) = 8 * r := by
          have hodd : 8 * r + 1 = 2 * (4 * r) + 1 := by omega
          rw [hodd, snakeSeq_odd]; omega
        rw [hval, hsn, ite_t (by omega), ite_f (by omega)]; omega
      · have hval : snakeOneSwap r i = snakeSeq (6 * r) i := by
          unfold snakeOneSwap swapFn
          simp [ha, hb]
        rw [hval]
        by_cases hmid : 2 * r < i ∧ i ≤ 8 * r + 1
        · rw [ite_t hmid, ite_t (by omega)]; omega
        · rw [ite_f hmid, ite_f (by omega)]; omega

/-- `snakeOneSwap r` preserves flat macroscopic shape (`HasFlatMacroShape (12 * r) 3`). -/
theorem snakeOneSwap_hasFlatMacroShape (r : Nat) (hr : 1 ≤ r) :
    HasFlatMacroShape (12 * r) 3 (snakeOneSwap r) := by
  intro i hi
  have hsn := snakeSeq_hasFlatMacroShape (6 * r) i (by omega)
  have hpr := snakeOneSwap_prefix r hr i hi
  have hshift : (if 2 * r < i ∧ i ≤ 8 * r + 1 then 7 * r - 1 else 0) ≤ 12 * r := by
    split <;> omega
  rw [hpr]
  have hn : 2 * (6 * r) = 12 * r := by omega
  rw [hn] at hsn
  omega

/-- When `r` is odd, `snakeOneSwap r` swaps two even entries (`r + 1` and `8*r`), so it preserves
    every entry parity and `FixedParityOne` (`5:3`)! -/
theorem snakeOneSwap_odd_fixedParityOne (r : Nat) (hr : 1 ≤ r) (hrodd : r % 2 = 1) :
    (∀ i, i < 12 * r → snakeOneSwap r i % 2 = snakeSeq (6 * r) i % 2) ∧
    (∀ i, i < 12 * r → snakeOneSwap r i % 2 = 0 → oddPos (snakeOneSwap r) i % 2 = 1) := by
  have hpar : ∀ i, i < 12 * r → snakeOneSwap r i % 2 = snakeSeq (6 * r) i % 2 := by
    intro i _
    unfold snakeOneSwap swapFn
    by_cases ha : i = 2 * r
    · subst ha
      simp only [↓reduceIte]
      have h1 : snakeSeq (6 * r) (8 * r + 1) = 8 * r := by
        have e : 8 * r + 1 = 2 * (4 * r) + 1 := by omega
        rw [e, snakeSeq_odd]; omega
      rw [h1, snakeSeq_even]; omega
    · by_cases hb : i = 8 * r + 1
      · subst hb
        simp only [ha, ↓reduceIte]
        have h1 : snakeSeq (6 * r) (8 * r + 1) = 8 * r := by
          have e : 8 * r + 1 = 2 * (4 * r) + 1 := by omega
          rw [e, snakeSeq_odd]; omega
        rw [h1, snakeSeq_even]; omega
      · simp [ha, hb]
  have hoddPos : ∀ i, i ≤ 12 * r → oddPos (snakeOneSwap r) i = oddPos (snakeSeq (6 * r)) i := by
    intro i
    induction i with
    | zero => intro _; simp [oddPos]
    | succ i ih =>
      intro hi
      rw [oddPos_succ, oddPos_succ, ih (by omega), hpar i (by omega)]
  refine ⟨hpar, fun i hi hev => ?_⟩
  rw [hoddPos i (by omega)]
  exact snakeSeq_fixed_parity_one (6 * r) i (by omega) (by rw [← hpar i hi]; exact hev)

/-- Exact count of pairs `(u, v)` with `0 ≤ u ≤ v < 6*r` outside rectangle `R`
    (`2*r ≤ u < 4*r ∧ 4*r + 1 ≤ v < 6*r - 2`) plus `odd → even` pairs. -/
private def oddLenPairsKept (r : Nat) : List (Nat × Nat) :=
  ((List.range (6 * r)).flatMap fun u =>
    ((List.range (6 * r - u)).filter fun d =>
      !(decide (2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ u + d ∧ u + d < 6 * r - 2))).map fun d =>
      (2 * u, 2 * (u + d) + 1)) ++
  ((List.range (6 * r)).flatMap fun u =>
    (List.range (6 * r - u)).map fun d => (2 * u + 1, 2 * (u + d + 1)))

private theorem filter_interval_length (N lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ N) :
    ((List.range N).filter (fun d => !decide (lo ≤ d ∧ d < hi))).length = N - (hi - lo) := by
  have hsplit := List.length_eq_countP_add_countP (fun d => decide (lo ≤ d ∧ d < hi)) (l := List.range N)
  have hcnt : (List.range N).countP (fun d => decide (lo ≤ d ∧ d < hi)) = hi - lo := by
    have hgen : ∀ M, (List.range M).countP (fun d => decide (lo ≤ d ∧ d < hi)) =
        min M hi - min M lo := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.countP_append, ih]
        simp only [List.countP_cons, List.countP_nil]
        by_cases h : lo ≤ M ∧ M < hi
        · simp [h]; omega
        · simp [h]; omega
    rw [hgen N]; omega
  simp only [List.countP_eq_length_filter] at hsplit hcnt
  have hflt : (List.range N).filter (fun d => !decide (lo ≤ d ∧ d < hi)) =
      (List.range N).filter (fun a => decide (¬decide (lo ≤ a ∧ a < hi) = true)) := by
    apply List.filter_congr; intro x _; cases decide (lo ≤ x ∧ x < hi) <;> rfl
  rw [← hflt] at hsplit
  have hlen : (List.range N).length = N := List.length_range
  omega

private theorem oddLenPairsKept_length (r : Nat) (hr : 5 ≤ r) :
    (oddLenPairsKept r).length = 32 * r * r + 12 * r := by
  let pR : Nat → Nat → Bool := fun u d =>
    !decide (2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ u + d ∧ u + d < 6 * r - 2)
  have hpart1_len : ((List.range (6 * r)).flatMap fun u =>
      ((List.range (6 * r - u)).filter (pR u)).map fun d => (2 * u, 2 * (u + d) + 1)).length =
      sumTo (fun u => ((List.range (6 * r - u)).filter (pR u)).length) (6 * r) := by
    rw [List.length_flatMap, sum_map_range]
    apply sumTo_ext; intro u _; simp
  have hterm : ∀ u, u < 6 * r →
      ((List.range (6 * r - u)).filter (pR u)).length =
        (6 * r - u) - if 2 * r ≤ u ∧ u < 4 * r then 2 * r - 3 else 0 := by
    intro u hu
    by_cases hband : 2 * r ≤ u ∧ u < 4 * r
    · rw [ite_t hband]
      have hcongr : (List.range (6 * r - u)).filter (pR u) =
          (List.range (6 * r - u)).filter (fun d => !decide (4 * r + 1 - u ≤ d ∧ d < 6 * r - 2 - u)) := by
        apply List.filter_congr
        intro d _
        simp only [pR]
        have hiff : (2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ u + d ∧ u + d < 6 * r - 2) ↔
            (4 * r + 1 - u ≤ d ∧ d < 6 * r - 2 - u) := by omega
        by_cases h : 4 * r + 1 - u ≤ d ∧ d < 6 * r - 2 - u
        · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
        · rw [decide_eq_false (fun h' => h (hiff.mp h')), decide_eq_false h]
      rw [hcongr, filter_interval_length (6 * r - u) (4 * r + 1 - u) (6 * r - 2 - u) (by omega) (by omega)]
      have : (6 * r - 2 - u) - (4 * r + 1 - u) = 2 * r - 3 := by omega
      rw [this]
    · rw [ite_f hband, Nat.sub_zero]
      have hall : (List.range (6 * r - u)).filter (pR u) = List.range (6 * r - u) := by
        apply List.filter_eq_self.mpr
        intro d _
        simp only [pR]
        have hnot : ¬ (2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ u + d ∧ u + d < 6 * r - 2) := by omega
        simp [hnot]
      rw [hall, List.length_range]
  have hsum_tri : ∀ N, 2 * sumTo (fun u => N - u) N = N * (N + 1) := by
    intro N
    have h1 := two_mul_tri_flatMap_length N
    have h2 : ((List.range N).flatMap fun u => List.range (N - u)).length = sumTo (fun u => N - u) N := by
      rw [List.length_flatMap, sum_map_range]
      apply sumTo_ext; intro u _; simp
    omega
  have hsum_sub : sumTo (fun u => ((List.range (6 * r - u)).filter (pR u)).length) (6 * r) +
      sumTo (fun u => if 2 * r ≤ u ∧ u < 4 * r then 2 * r - 3 else 0) (6 * r) =
      sumTo (fun u => 6 * r - u) (6 * r) := by
    rw [← sumTo_add]
    apply sumTo_ext
    intro u hu
    rw [hterm u hu]
    split <;> omega
  have hsum_R : sumTo (fun u => if 2 * r ≤ u ∧ u < 4 * r then 2 * r - 3 else 0) (6 * r) =
      2 * r * (2 * r - 3) := by
    have hgen : ∀ M, M ≤ 6 * r →
        sumTo (fun u => if 2 * r ≤ u ∧ u < 4 * r then 2 * r - 3 else 0) M =
          (min M (4 * r) - min M (2 * r)) * (2 * r - 3) := by
      intro M
      induction M with
      | zero => intro _; simp [sumTo]
      | succ M ih =>
        intro hM
        simp only [sumTo, ih (by omega)]
        by_cases h : 2 * r ≤ M ∧ M < 4 * r
        · rw [ite_t h]
          have h1 : min (M + 1) (4 * r) - min (M + 1) (2 * r) =
              (min M (4 * r) - min M (2 * r)) + 1 := by omega
          rw [h1, Nat.add_mul, Nat.one_mul]
        · rw [ite_f h, Nat.add_zero]
          have h1 : min (M + 1) (4 * r) - min (M + 1) (2 * r) =
              min M (4 * r) - min M (2 * r) := by omega
          rw [h1]
    rw [hgen (6 * r) (Nat.le_refl _)]
    have : min (6 * r) (4 * r) - min (6 * r) (2 * r) = 2 * r := by omega
    rw [this]
  have hpart2_len : ((List.range (6 * r)).flatMap fun u =>
      (List.range (6 * r - u)).map fun d => (2 * u + 1, 2 * (u + d + 1))).length =
      sumTo (fun u => 6 * r - u) (6 * r) := by
    rw [List.length_flatMap, sum_map_range]
    apply sumTo_ext; intro u _; simp
  unfold oddLenPairsKept
  rw [List.length_append, hpart1_len, hpart2_len]
  have ht := hsum_tri (6 * r)
  have hrect : 2 * r * (2 * r - 3) = 4 * (r * r) - 6 * r := by
    rw [Nat.mul_sub]
    have e1 : 2 * r * (2 * r) = 4 * (r * r) := by
      calc 2 * r * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (r * r)) := by rw [Nat.mul_left_comm r 2 r]
        _ = 4 * (r * r) := by rw [← Nat.mul_assoc]
    have e2 : 2 * r * 3 = 6 * r := by omega
    rw [e1, e2]
  have h6 : 6 * r * (6 * r + 1) = 36 * (r * r) + 6 * r := by
    rw [Nat.mul_add, Nat.mul_one]
    have e1 : 6 * r * (6 * r) = 36 * (r * r) := by
      calc 6 * r * (6 * r) = 6 * (r * (6 * r)) := Nat.mul_assoc _ _ _
        _ = 6 * (6 * (r * r)) := by rw [Nat.mul_left_comm r 6 r]
        _ = 36 * (r * r) := by rw [← Nat.mul_assoc]
    rw [e1]
  have hrr : 6 * r ≤ 4 * (r * r) := by
    have h5 : 4 * (r * 5) ≤ 4 * (r * r) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left r hr)
    omega
  rw [Nat.mul_assoc 32 r r]
  omega

/-- **Theorem 3a (`snakeOneSwap_upper_bound` — Scope `ALL` around `snakeSeq` / `DESIGN`):**
    For EVERY `r ≥ 5` (`n = 12*r`), the single transposition `snakeOneSwap r` drops distinct sums to
      `distinctSumCount (12 * r) (snakeOneSwap r) ≤ 32 * r² + 48 * r + 6` (`= (2/9) n² + 4 n + 6`). -/
theorem snakeOneSwap_upper_bound (r : Nat) (hr : 5 ≤ r) :
    distinctSumCount (12 * r) (snakeOneSwap r) ≤ 32 * r * r + 48 * r + 6 := by
  let covOdd : List Nat := (oddLenPairsKept r).map fun p =>
    rangeSum (snakeOneSwap r) 0 p.2 - rangeSum (snakeOneSwap r) 0 p.1
  let covEE : List Nat :=
    (List.range (6 * r + 1)).flatMap fun d =>
      [d * (12 * r + 1), d * (12 * r + 1) + (7 * r - 1), d * (12 * r + 1) - (7 * r - 1)]
  let covOO : List Nat :=
    (List.range (6 * r + 1)).flatMap fun d =>
      [d * (12 * r + 2), d * (12 * r + 2) + (7 * r - 1), d * (12 * r + 2) - (7 * r - 1)]
  let cover : List Nat := covOdd ++ covEE ++ covOO
  have hsub : ∀ s ∈ (allConsecSums (12 * r) (snakeOneSwap r)).eraseDups, s ∈ cover := by
    intro s hs
    rw [List.mem_eraseDups] at hs
    obtain ⟨a, d, ha, hd, rfl⟩ := mem_all (12 * r) (snakeOneSwap r) s hs
    let c := a + (d + 1)
    have hseg : segSum (snakeOneSwap r) a (a + d) =
        rangeSum (snakeOneSwap r) 0 c - rangeSum (snakeOneSwap r) 0 a := by
      have h := seg_eq (snakeOneSwap r) a d; dsimp only [c]; omega
    have hmono : rangeSum (snakeOneSwap r) 0 a ≤ rangeSum (snakeOneSwap r) 0 c := by
      have h := seg_eq (snakeOneSwap r) a d; dsimp only [c]; omega
    have hpa := snakeOneSwap_prefix r (by omega) a (by omega)
    have hpc := snakeOneSwap_prefix r (by omega) c (by omega)
    have hM : 2 * (6 * r) + 1 = 12 * r + 1 := by omega
    by_cases hp1 : a % 2 = 0 <;> by_cases hp2 : c % 2 = 0
    · -- Even → Even (`a = 2u, c = 2v`)
      have ha' : a = 2 * (a / 2) := by omega
      have hc' : c = 2 * (c / 2) := by omega
      have hpa' := hpa; rw [ha', snakeSeq_prefix_even (6 * r) (a / 2) (by omega), hM] at hpa'
      have hpc' := hpc; rw [hc', snakeSeq_prefix_even (6 * r) (c / 2) (by omega), hM] at hpc'
      rw [← ha'] at hpa'; rw [← hc'] at hpc'
      have hdiff : (c / 2) * (12 * r + 1) = (a / 2) * (12 * r + 1) + (c / 2 - a / 2) * (12 * r + 1) := by
        have e : c / 2 = a / 2 + (c / 2 - a / 2) := by omega
        calc (c / 2) * (12 * r + 1) = (a / 2 + (c / 2 - a / 2)) * (12 * r + 1) := by rw [← e]
          _ = (a / 2) * (12 * r + 1) + (c / 2 - a / 2) * (12 * r + 1) := Nat.add_mul _ _ _
      have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covEE := by
        simp only [covEE, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨c / 2 - a / 2, by omega, ?_⟩
        rw [hseg, hpa', hpc']
        by_cases h1 : 2 * r < a ∧ a ≤ 8 * r + 1 <;>
        by_cases h2 : 2 * r < c ∧ c ≤ 8 * r + 1
        · rw [ite_t h1, ite_t h2]; left; omega
        · rw [ite_t h1, ite_f h2]; right; right; omega
        · rw [ite_f h1, ite_t h2]; right; left; omega
        · rw [ite_f h1, ite_f h2]; left; omega
      simp only [cover, List.mem_append]; exact Or.inl (Or.inr hmem)
    · -- Even → Odd (`a = 2u, c = 2v + 1`)
      let u := a / 2
      let v := c / 2
      have ha' : a = 2 * u := by omega
      have hc' : c = 2 * v + 1 := by omega
      by_cases hinR : 2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ v ∧ v < 6 * r - 2
      · -- Inside redundant rectangle `R`: exhibit exact colliding pair outside `R`!
        have hpa' := hpa; rw [ha', snakeSeq_prefix_even (6 * r) u (by omega), hM] at hpa'
        have hpc' := hpc; rw [hc', snakeSeq_prefix_odd (6 * r) v (by omega), hM] at hpc'
        rw [← ha'] at hpa'; rw [← hc'] at hpc'
        rw [ite_t (by omega)] at hpa'
        rw [ite_f (by omega), Nat.add_zero] at hpc'
        have hdiff : v * (12 * r + 1) = u * (12 * r + 1) + (v - u) * (12 * r + 1) := by
          have e : v = u + (v - u) := by omega
          calc v * (12 * r + 1) = (u + (v - u)) * (12 * r + 1) := by rw [← e]
            _ = u * (12 * r + 1) + (v - u) * (12 * r + 1) := Nat.add_mul _ _ _
        have hsumR : segSum (snakeOneSwap r) a (a + d) = (v - u) * (12 * r + 1) + v + 1 - (7 * r - 1) := by
          rw [hseg, hpa', hpc']; omega
        by_cases hhi : 3 * r - 3 ≤ u
        · -- Branch 1 (`Bo → Be`): `i2 = 2*(7r-3-v) + 1`, `j2 = 2*(7r-3-u)`
          let u2 := 7 * r - 3 - v
          let v2 := 7 * r - 3 - u
          have hp_i2 := snakeOneSwap_prefix r (by omega) (2 * u2 + 1) (by omega)
          have hp_j2 := snakeOneSwap_prefix r (by omega) (2 * v2) (by omega)
          rw [snakeSeq_prefix_odd (6 * r) u2 (by omega), hM, ite_t (by omega)] at hp_i2
          rw [snakeSeq_prefix_even (6 * r) v2 (by omega), hM, ite_t (by omega)] at hp_j2
          have hdiff2 : v2 * (12 * r + 1) = u2 * (12 * r + 1) + (v - u) * (12 * r + 1) := by
            have e : v2 = u2 + (v - u) := by omega
            calc v2 * (12 * r + 1) = (u2 + (v - u)) * (12 * r + 1) := by rw [← e]
              _ = u2 * (12 * r + 1) + (v - u) * (12 * r + 1) := Nat.add_mul _ _ _
          have hcol : rangeSum (snakeOneSwap r) 0 (2 * v2) - rangeSum (snakeOneSwap r) 0 (2 * u2 + 1) =
              segSum (snakeOneSwap r) a (a + d) := by
            have hvu1 : (v - u) * (12 * r + 1) = (v - u - 1) * (12 * r + 1) + (12 * r + 1) := by
              have e : v - u = (v - u - 1) + 1 := by omega
              calc (v - u) * (12 * r + 1) = ((v - u - 1) + 1) * (12 * r + 1) := by rw [← e]
                _ = (v - u - 1) * (12 * r + 1) + (12 * r + 1) := Nat.succ_mul _ _
            rw [hp_i2, hp_j2, hsumR]; omega
          have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covOdd := by
            rw [← hcol]
            simp only [covOdd, oddLenPairsKept, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range]
            refine ⟨(2 * u2 + 1, 2 * v2), Or.inr ⟨u2, by omega, v2 - u2 - 1, by omega, ?_⟩, rfl⟩
            have : u2 + (v2 - u2 - 1) + 1 = v2 := by omega
            rw [this]
          simp only [cover, List.mem_append]; exact Or.inl (Or.inl hmem)
        · -- Branch 2 (`Ae → Bo`): `u2 = u - 2r + 4`, `v2 = v - 2r + 3`
          let u2 := u - 2 * r + 4
          let v2 := v - 2 * r + 3
          have hp_i2 := snakeOneSwap_prefix r (by omega) (2 * u2) (by omega)
          have hp_j2 := snakeOneSwap_prefix r (by omega) (2 * v2 + 1) (by omega)
          rw [snakeSeq_prefix_even (6 * r) u2 (by omega), hM, ite_f (by omega), Nat.add_zero] at hp_i2
          rw [snakeSeq_prefix_odd (6 * r) v2 (by omega), hM, ite_t (by omega)] at hp_j2
          have hdiff2 : v2 * (12 * r + 1) = u2 * (12 * r + 1) + (v - u - 1) * (12 * r + 1) := by
            have e : v2 = u2 + (v - u - 1) := by omega
            calc v2 * (12 * r + 1) = (u2 + (v - u - 1)) * (12 * r + 1) := by rw [← e]
              _ = u2 * (12 * r + 1) + (v - u - 1) * (12 * r + 1) := Nat.add_mul _ _ _
          have hcol : rangeSum (snakeOneSwap r) 0 (2 * v2 + 1) - rangeSum (snakeOneSwap r) 0 (2 * u2) =
              segSum (snakeOneSwap r) a (a + d) := by
            have hvu1 : (v - u) * (12 * r + 1) = (v - u - 1) * (12 * r + 1) + (12 * r + 1) := by
              have e : v - u = (v - u - 1) + 1 := by omega
              calc (v - u) * (12 * r + 1) = ((v - u - 1) + 1) * (12 * r + 1) := by rw [← e]
                _ = (v - u - 1) * (12 * r + 1) + (12 * r + 1) := Nat.succ_mul _ _
            rw [hp_i2, hp_j2, hsumR]; omega
          have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covOdd := by
            rw [← hcol]
            simp only [covOdd, oddLenPairsKept, List.mem_map, List.mem_append, List.mem_flatMap,
              List.mem_filter, List.mem_range]
            refine ⟨(2 * u2, 2 * v2 + 1), Or.inl ⟨u2, by omega, v2 - u2, ⟨by omega, ?_⟩, ?_⟩, rfl⟩
            · have hnot : ¬ (2 * r ≤ u2 ∧ u2 < 4 * r ∧ 4 * r + 1 ≤ u2 + (v2 - u2) ∧ u2 + (v2 - u2) < 6 * r - 2) := by
                omega
              simp [hnot]
            · have : u2 + (v2 - u2) = v2 := by omega
              rw [this]
          simp only [cover, List.mem_append]; exact Or.inl (Or.inl hmem)
      · -- Outside `R`: directly in `covOdd`!
        have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covOdd := by
          rw [hseg]
          simp only [covOdd, oddLenPairsKept, List.mem_map, List.mem_append, List.mem_flatMap,
            List.mem_filter, List.mem_range]
          refine ⟨(a, c), Or.inl ⟨u, by omega, v - u, ⟨by omega, ?_⟩, ?_⟩, rfl⟩
          · have hnot : ¬ (2 * r ≤ u ∧ u < 4 * r ∧ 4 * r + 1 ≤ u + (v - u) ∧ u + (v - u) < 6 * r - 2) := by omega
            simp [hnot]
          · have e1 : u + (v - u) = v := by omega
            rw [e1, ha', hc']
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl hmem)
    · -- Odd → Even (`a = 2u + 1, c = 2v`)
      let u := a / 2
      let v := c / 2
      have ha' : a = 2 * u + 1 := by omega
      have hc' : c = 2 * v := by omega
      have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covOdd := by
        rw [hseg]
        simp only [covOdd, oddLenPairsKept, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range]
        refine ⟨(a, c), Or.inr ⟨u, by omega, v - u - 1, by omega, ?_⟩, rfl⟩
        have e : u + (v - u - 1) + 1 = v := by omega
        rw [e, ha', hc']
      simp only [cover, List.mem_append]; exact Or.inl (Or.inl hmem)
    · -- Odd → Odd (`a = 2u + 1, c = 2v + 1`)
      have ha' : a = 2 * (a / 2) + 1 := by omega
      have hc' : c = 2 * (c / 2) + 1 := by omega
      have hpa' := hpa; rw [ha', snakeSeq_prefix_odd (6 * r) (a / 2) (by omega), hM] at hpa'
      have hpc' := hpc; rw [hc', snakeSeq_prefix_odd (6 * r) (c / 2) (by omega), hM] at hpc'
      rw [← ha'] at hpa'; rw [← hc'] at hpc'
      have hdiff : (c / 2) * (12 * r + 2) = (a / 2) * (12 * r + 2) + (c / 2 - a / 2) * (12 * r + 2) := by
        have e : c / 2 = a / 2 + (c / 2 - a / 2) := by omega
        calc (c / 2) * (12 * r + 2) = (a / 2 + (c / 2 - a / 2)) * (12 * r + 2) := by rw [← e]
          _ = (a / 2) * (12 * r + 2) + (c / 2 - a / 2) * (12 * r + 2) := Nat.add_mul _ _ _
      have hmul1 : (c / 2) * (12 * r + 2) = (c / 2) * (12 * r + 1) + c / 2 := by
        have : 12 * r + 2 = (12 * r + 1) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      have hmul2 : (a / 2) * (12 * r + 2) = (a / 2) * (12 * r + 1) + a / 2 := by
        have : 12 * r + 2 = (12 * r + 1) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      have hmem : segSum (snakeOneSwap r) a (a + d) ∈ covOO := by
        simp only [covOO, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨c / 2 - a / 2, by omega, ?_⟩
        rw [hseg, hpa', hpc']
        by_cases h1 : 2 * r < a ∧ a ≤ 8 * r + 1 <;>
        by_cases h2 : 2 * r < c ∧ c ≤ 8 * r + 1
        · rw [ite_t h1, ite_t h2]; left; omega
        · rw [ite_t h1, ite_f h2]; right; right; omega
        · rw [ite_f h1, ite_t h2]; right; left; omega
        · rw [ite_f h1, ite_f h2]; left; omega
      simp only [cover, List.mem_append]; exact Or.inr hmem
  have hle := length_le_of_nodup_subset (nodup_eraseDups (allConsecSums (12 * r) (snakeOneSwap r))) hsub
  have h1 : covOdd.length = 32 * r * r + 12 * r := by
    simp only [covOdd, List.length_map, oddLenPairsKept_length r hr]
  have h2 : covEE.length = (6 * r + 1) * 3 := by
    dsimp only [covEE]
    rw [length_flatMap_const (List.range (6 * r + 1)) _ 3 (fun _ _ => by simp), List.length_range]
  have h3 : covOO.length = (6 * r + 1) * 3 := by
    dsimp only [covOO]
    rw [length_flatMap_const (List.range (6 * r + 1)) _ 3 (fun _ _ => by simp), List.length_range]
  have hlen : cover.length = covOdd.length + covEE.length + covOO.length := by
    simp only [cover, List.length_append]
  unfold distinctSumCount
  omega

/-- **Theorem 3b (`snake_one_swap_drop` — Scope `ALL` around `snakeSeq`):**
    At `n = 12 * r` (`r ≥ 5`), ONE SINGLE transposition on `snakeSeq (6*r)` preserves flat
    macroscopic shape (`C = 3`) yet drops `S(π)` from `≥ n²/4 + n/2` (`0.2500 n²`) to
    `≤ (2/9) n² + 4 n + 6` (`0.2222 n²`), an exact `-1/36 n²` macroscopic discontinuity! -/
theorem snake_one_swap_drop (r : Nat) (hr : 5 ≤ r) :
    let n := 12 * r
    IsPerm n (snakeSeq (6 * r)) ∧
    IsPerm n (snakeOneSwap r) ∧
    HasFlatMacroShape n 3 (snakeOneSwap r) ∧
    4 * distinctSumCount n (snakeSeq (6 * r)) ≥ n * n + 2 * n ∧
    9 * distinctSumCount n (snakeOneSwap r) ≤ 2 * n * n + 36 * n + 54 := by
  intro n
  have hn : n = 2 * (6 * r) := by omega
  have hp1 : IsPerm n (snakeSeq (6 * r)) := by rw [hn]; exact snakeSeq_isPerm (6 * r)
  have hp2 : IsPerm n (snakeOneSwap r) := snakeOneSwap_isPerm r (by omega)
  have hfl : HasFlatMacroShape n 3 (snakeOneSwap r) := snakeOneSwap_hasFlatMacroShape r (by omega)
  have hlo : 4 * distinctSumCount n (snakeSeq (6 * r)) ≥ n * n + 2 * n := by
    have hs := (snakeSeq_exact_sandwich (6 * r)).1
    have e0 : 6 * r * (6 * r) = 36 * (r * r) := by
      calc 6 * r * (6 * r) = 6 * (r * (6 * r)) := Nat.mul_assoc _ _ _
        _ = 6 * (6 * (r * r)) := by rw [Nat.mul_left_comm r 6 r]
        _ = 36 * (r * r) := by rw [← Nat.mul_assoc]
    have e1 : 6 * r * (6 * r + 1) = 36 * (r * r) + 6 * r := by
      rw [Nat.mul_add, Nat.mul_one, e0]
    have e2 : n * n = 144 * (r * r) := by
      dsimp only [n]
      calc 12 * r * (12 * r) = 12 * (r * (12 * r)) := Nat.mul_assoc _ _ _
        _ = 12 * (12 * (r * r)) := by rw [Nat.mul_left_comm r 12 r]
        _ = 144 * (r * r) := by rw [← Nat.mul_assoc]
    rw [e1] at hs; rw [e2]; rw [hn]
    omega
  have hhi : 9 * distinctSumCount n (snakeOneSwap r) ≤ 2 * n * n + 36 * n + 54 := by
    have hu := snakeOneSwap_upper_bound r hr
    rw [Nat.mul_assoc 32 r r] at hu
    have e2 : n * n = 144 * (r * r) := by
      dsimp only [n]
      calc 12 * r * (12 * r) = 12 * (r * (12 * r)) := Nat.mul_assoc _ _ _
        _ = 12 * (12 * (r * r)) := by rw [Nat.mul_left_comm r 12 r]
        _ = 144 * (r * r) := by rw [← Nat.mul_assoc]
    have e3 : 2 * n * n = 288 * (r * r) := by
      rw [Nat.mul_assoc 2 n n, e2, ← Nat.mul_assoc]
    rw [e3]
    dsimp only [n]
    omega
  exact ⟨hp1, hp2, hfl, hlo, hhi⟩

/-! ## Section 4: Certified Flat `523` (`O_flat ‖ E_flat`) Lower Bound (`≥ 4471/13824 n²`) -/

/-- Exact flat `523` (`O_flat ‖ E_flat`) permutation of length `8 * m`:
    * `O0` (`[0, 2m)`): `(4j + 1, 8m - 1 - 4j)` (pair sum `8m`)
    * `O1` (`[2m, 4m)`): `(4j + 3, 8m - 3 - 4j)` (pair sum `8m`)
    * `E0` (`[4m, 6m)`): `(8m - 2 - 4j, 4j + 4)` (pair sum `8m + 2`)
    * `E1` (`[6m, 8m)`): `(4m - 2 - 4j, 4m + 4 + 4j)` (pair sum `8m + 2`). -/
def seq523 (m idx : Nat) : Nat :=
  if idx < 2 * m then
    if idx % 2 = 0 then 4 * (idx / 2) + 1 else 8 * m - 1 - 4 * (idx / 2)
  else if idx < 4 * m then
    if idx % 2 = 0 then 4 * ((idx - 2 * m) / 2) + 3 else 8 * m - 3 - 4 * ((idx - 2 * m) / 2)
  else if idx < 6 * m then
    if idx % 2 = 0 then 8 * m - 2 - 4 * ((idx - 4 * m) / 2) else 4 * ((idx - 4 * m) / 2) + 4
  else
    if idx % 2 = 0 then 4 * m - 2 - 4 * ((idx - 6 * m) / 2) else 4 * m + 4 + 4 * ((idx - 6 * m) / 2)

theorem seq523_isPerm (m : Nat) : IsPerm (8 * m) (seq523 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold seq523
    repeat (first | split | omega)
  · intro i1 i2 h1 h2 heq
    unfold seq523 at heq
    repeat (first | split at heq | omega)
  · intro y hy1 hy2
    by_cases hr1 : y % 4 = 1
    · by_cases hlo : y < 4 * m
      · refine ⟨2 * (y / 4), by omega, ?_⟩
        unfold seq523; simp only [show 2 * (y / 4) < 2 * m by omega, ↓reduceIte,
          show 2 * (y / 4) % 2 = 0 by omega]; omega
      · refine ⟨2 * m + 2 * ((8 * m - 3 - y) / 4) + 1, by omega, ?_⟩
        unfold seq523
        simp only [show ¬ (2 * m + 2 * ((8 * m - 3 - y) / 4) + 1 < 2 * m) by omega,
          show 2 * m + 2 * ((8 * m - 3 - y) / 4) + 1 < 4 * m by omega,
          show (2 * m + 2 * ((8 * m - 3 - y) / 4) + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
    · by_cases hr3 : y % 4 = 3
      · by_cases hlo : y < 4 * m
        · refine ⟨2 * m + 2 * (y / 4), by omega, ?_⟩
          unfold seq523
          simp only [show ¬ (2 * m + 2 * (y / 4) < 2 * m) by omega,
            show 2 * m + 2 * (y / 4) < 4 * m by omega,
            show (2 * m + 2 * (y / 4)) % 2 = 0 by omega, ↓reduceIte]; omega
        · refine ⟨2 * ((8 * m - 1 - y) / 4) + 1, by omega, ?_⟩
          unfold seq523
          simp only [show 2 * ((8 * m - 1 - y) / 4) + 1 < 2 * m by omega,
            show (2 * ((8 * m - 1 - y) / 4) + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      · by_cases hr2 : y % 4 = 2
        · by_cases hhi : 4 * m ≤ y
          · refine ⟨4 * m + 2 * ((8 * m - 2 - y) / 4), by omega, ?_⟩
            unfold seq523
            simp only [show ¬ (4 * m + 2 * ((8 * m - 2 - y) / 4) < 2 * m) by omega,
              show ¬ (4 * m + 2 * ((8 * m - 2 - y) / 4) < 4 * m) by omega,
              show 4 * m + 2 * ((8 * m - 2 - y) / 4) < 6 * m by omega,
              show (4 * m + 2 * ((8 * m - 2 - y) / 4)) % 2 = 0 by omega, ↓reduceIte]; omega
          · refine ⟨6 * m + 2 * ((4 * m - 2 - y) / 4), by omega, ?_⟩
            unfold seq523
            simp only [show ¬ (6 * m + 2 * ((4 * m - 2 - y) / 4) < 2 * m) by omega,
              show ¬ (6 * m + 2 * ((4 * m - 2 - y) / 4) < 4 * m) by omega,
              show ¬ (6 * m + 2 * ((4 * m - 2 - y) / 4) < 6 * m) by omega,
              show (6 * m + 2 * ((4 * m - 2 - y) / 4)) % 2 = 0 by omega, ↓reduceIte]; omega
        · -- `y % 4 = 0`
          by_cases hlo : y ≤ 4 * m
          · refine ⟨4 * m + 2 * (y / 4 - 1) + 1, by omega, ?_⟩
            unfold seq523
            simp only [show ¬ (4 * m + 2 * (y / 4 - 1) + 1 < 2 * m) by omega,
              show ¬ (4 * m + 2 * (y / 4 - 1) + 1 < 4 * m) by omega,
              show 4 * m + 2 * (y / 4 - 1) + 1 < 6 * m by omega,
              show (4 * m + 2 * (y / 4 - 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
          · refine ⟨6 * m + 2 * ((y - 4 * m) / 4 - 1) + 1, by omega, ?_⟩
            unfold seq523
            simp only [show ¬ (6 * m + 2 * ((y - 4 * m) / 4 - 1) + 1 < 2 * m) by omega,
              show ¬ (6 * m + 2 * ((y - 4 * m) / 4 - 1) + 1 < 4 * m) by omega,
              show ¬ (6 * m + 2 * ((y - 4 * m) / 4 - 1) + 1 < 6 * m) by omega,
              show (6 * m + 2 * ((y - 4 * m) / 4 - 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega

/-- Closed-form prefix sums of `seq523 m` across all four blocks (`O0, O1, E0, E1`). -/
theorem seq523_prefix_O (m : Nat) :
    ∀ k, k ≤ 2 * m → rangeSum (seq523 m) 0 (2 * k) = 8 * m * k := by
  intro k
  induction k with
  | zero => intro _; simp [rangeSum]
  | succ k ih =>
    intro hk
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, rangeSum_add, Nat.zero_add, ih (by omega)]
    simp only [rangeSum, Nat.zero_add, Nat.add_zero]
    have hpair : seq523 m (2 * k) + seq523 m (2 * k + 1) = 8 * m := by
      unfold seq523
      by_cases h1 : k < m
      · simp only [show 2 * k < 2 * m by omega, show 2 * k + 1 < 2 * m by omega,
          show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      · simp only [show ¬ (2 * k < 2 * m) by omega, show ¬ (2 * k + 1 < 2 * m) by omega,
          show 2 * k < 4 * m by omega, show 2 * k + 1 < 4 * m by omega,
          show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
    rw [hpair, Nat.mul_succ]

theorem seq523_prefix_O0_odd (m j : Nat) (hj : j < m) :
    rangeSum (seq523 m) 0 (2 * j + 1) = 8 * m * j + 4 * j + 1 := by
  simp only [rangeSum, Nat.zero_add]
  rw [seq523_prefix_O m j (by omega)]
  unfold seq523
  simp only [show 2 * j < 2 * m by omega, show 2 * j % 2 = 0 by omega, ↓reduceIte]; omega

theorem seq523_prefix_O1_odd (m j : Nat) (hj : j < m) :
    rangeSum (seq523 m) 0 (2 * m + 2 * j + 1) = 8 * m * (m + j) + 4 * j + 3 := by
  simp only [rangeSum, Nat.zero_add]
  have hev : 2 * m + 2 * j = 2 * (m + j) := by omega
  rw [hev, seq523_prefix_O m (m + j) (by omega)]
  unfold seq523
  simp only [show ¬ (2 * (m + j) < 2 * m) by omega, show 2 * (m + j) < 4 * m by omega,
    show (2 * (m + j)) % 2 = 0 by omega, ↓reduceIte]; omega

theorem seq523_prefix_E_even (m : Nat) :
    ∀ b, b ≤ 2 * m → rangeSum (seq523 m) 0 (4 * m + 2 * b) = 16 * m * m + b * (8 * m + 2) := by
  intro b
  induction b with
  | zero =>
    intro _
    have h4m : 4 * m + 2 * 0 = 2 * (2 * m) := by omega
    rw [h4m, seq523_prefix_O m (2 * m) (Nat.le_refl _)]
    have : 8 * m * (2 * m) = 16 * m * m := by
      calc 8 * m * (2 * m) = 8 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 8 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 16 * (m * m) := by rw [← Nat.mul_assoc]
        _ = 16 * m * m := (Nat.mul_assoc 16 m m).symm
    omega
  | succ b ih =>
    intro hb
    have hstep : 4 * m + 2 * (b + 1) = (4 * m + 2 * b) + 2 := by omega
    rw [hstep, rangeSum_add, Nat.zero_add, ih (by omega)]
    simp only [rangeSum, Nat.zero_add, Nat.add_zero]
    have hpair : seq523 m (4 * m + 2 * b) + seq523 m (4 * m + 2 * b + 1) = 8 * m + 2 := by
      unfold seq523
      by_cases h1 : b < m
      · simp only [show ¬ (4 * m + 2 * b < 2 * m) by omega, show ¬ (4 * m + 2 * b < 4 * m) by omega,
          show 4 * m + 2 * b < 6 * m by omega, show (4 * m + 2 * b) % 2 = 0 by omega,
          show ¬ (4 * m + 2 * b + 1 < 2 * m) by omega, show ¬ (4 * m + 2 * b + 1 < 4 * m) by omega,
          show 4 * m + 2 * b + 1 < 6 * m by omega, show (4 * m + 2 * b + 1) % 2 ≠ 0 by omega,
          ↓reduceIte]; omega
      · simp only [show ¬ (4 * m + 2 * b < 2 * m) by omega, show ¬ (4 * m + 2 * b < 4 * m) by omega,
          show ¬ (4 * m + 2 * b < 6 * m) by omega, show (4 * m + 2 * b) % 2 = 0 by omega,
          show ¬ (4 * m + 2 * b + 1 < 2 * m) by omega, show ¬ (4 * m + 2 * b + 1 < 4 * m) by omega,
          show ¬ (4 * m + 2 * b + 1 < 6 * m) by omega, show (4 * m + 2 * b + 1) % 2 ≠ 0 by omega,
          ↓reduceIte]; omega
    rw [hpair, Nat.succ_mul b (8 * m + 2)]; omega

/-- Uniform closed form for `P(4m + 2b + 1)` across BOTH `E0` and `E1` (`0 ≤ b < 2*m`)! -/
theorem seq523_prefix_E_odd (m b : Nat) (hb : b < 2 * m) :
    rangeSum (seq523 m) 0 (4 * m + 2 * b + 1) = 16 * m * m + 8 * m * b + (8 * m - 2 - 2 * b) := by
  simp only [rangeSum, Nat.zero_add]
  rw [seq523_prefix_E_even m b (by omega)]
  have hmul : b * (8 * m + 2) = 8 * m * b + 2 * b := by
    rw [Nat.mul_add, Nat.mul_comm b (8 * m), Nat.mul_comm b 2]
  rw [hmul]
  unfold seq523
  by_cases h1 : b < m
  · simp only [show ¬ (4 * m + 2 * b < 2 * m) by omega, show ¬ (4 * m + 2 * b < 4 * m) by omega,
      show 4 * m + 2 * b < 6 * m by omega, show (4 * m + 2 * b) % 2 = 0 by omega, ↓reduceIte]; omega
  · simp only [show ¬ (4 * m + 2 * b < 2 * m) by omega, show ¬ (4 * m + 2 * b < 4 * m) by omega,
      show ¬ (4 * m + 2 * b < 6 * m) by omega, show (4 * m + 2 * b) % 2 = 0 by omega, ↓reduceIte]; omega

/-- `seq523 m` is strictly `5:3` (`FixedParityZero (8 * m)`). -/
theorem seq523_fixedParityZero (m : Nat) : FixedParityZero (8 * m) (seq523 m) := by
  intro i hi hev
  have hi4 : 4 * m ≤ i := by
    by_cases h4 : 4 * m ≤ i
    · exact h4
    · exfalso
      unfold seq523 at hev
      by_cases h2 : i < 2 * m
      · simp only [h2, ↓reduceIte] at hev; split at hev <;> omega
      · simp only [h2, show i < 4 * m by omega, ↓reduceIte] at hev; split at hev <;> omega
  let r := i - 4 * m
  have hi_eq : i = 4 * m + r := by omega
  rw [hi_eq]
  by_cases hp : r % 2 = 0
  · have hr_eq : r = 2 * (r / 2) := by omega
    rw [hr_eq, seq523_prefix_E_even m (r / 2) (by omega)]
    have h1 : 16 * m * m % 2 = 0 := by
      have : 16 * m * m = 2 * (8 * m * m) := by
        rw [Nat.mul_assoc 16 m m, Nat.mul_assoc 8 m m, ← Nat.mul_assoc 2 8]
      rw [this, Nat.mul_mod_right]
    have h2 : (r / 2) * (8 * m + 2) % 2 = 0 := by
      have : (r / 2) * (8 * m + 2) = 2 * ((r / 2) * (4 * m + 1)) := by
        rw [Nat.mul_left_comm, show 2 * (4 * m + 1) = 8 * m + 2 by omega]
      rw [this, Nat.mul_mod_right]
    omega
  · have hr_eq : r = 2 * (r / 2) + 1 := by omega
    rw [hr_eq, show 4 * m + (2 * (r / 2) + 1) = 4 * m + 2 * (r / 2) + 1 by omega,
      seq523_prefix_E_odd m (r / 2) (by omega)]
    have h1 : 16 * m * m % 2 = 0 := by
      have : 16 * m * m = 2 * (8 * m * m) := by
        rw [Nat.mul_assoc 16 m m, Nat.mul_assoc 8 m m, ← Nat.mul_assoc 2 8]
      rw [this, Nat.mul_mod_right]
    have h2 : 8 * m * (r / 2) % 2 = 0 := by
      have : 8 * m * (r / 2) = 2 * (4 * m * (r / 2)) := by
        rw [Nat.mul_assoc 8 m (r / 2), Nat.mul_assoc 4 m (r / 2), ← Nat.mul_assoc 2 4]
      rw [this, Nat.mul_mod_right]
    omega

/-- `seq523 m` has flat macroscopic shape (`HasFlatMacroShape (8 * m) 2`). -/
theorem seq523_hasFlatMacroShape (m : Nat) : HasFlatMacroShape (8 * m) 2 (seq523 m) := by
  intro i hi
  by_cases h1 : i ≤ 4 * m
  · by_cases hp : i % 2 = 0
    · have he : i = 2 * (i / 2) := by omega
      rw [he, seq523_prefix_O m (i / 2) (by omega)]
      have e1 : 2 * (i / 2) * (8 * m + 1) = 2 * (8 * m * (i / 2)) + 2 * (i / 2) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm (i / 2) (8 * m)]
      omega
    · have hlt : i < 4 * m := by omega
      by_cases h2 : i < 2 * m
      · have he : i = 2 * (i / 2) + 1 := by omega
        rw [he, seq523_prefix_O0_odd m (i / 2) (by omega)]
        have e1 : (2 * (i / 2) + 1) * (8 * m + 1) = 2 * (8 * m * (i / 2)) + 2 * (i / 2) + 8 * m + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm (i / 2) (8 * m)]
          omega
        omega
      · let j := (i - 2 * m) / 2
        have he : i = 2 * m + 2 * j + 1 := by omega
        rw [he, seq523_prefix_O1_odd m j (by omega)]
        have e1 : (2 * m + 2 * j + 1) * (8 * m + 1) =
            2 * (8 * m * (m + j)) + (2 * m + 2 * j) + 8 * m + 1 := by
          have ea : 2 * (m + j) = 2 * m + 2 * j := by omega
          rw [← ea, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc,
            Nat.mul_comm (m + j) (8 * m)]
          omega
        omega
  · let r := i - 4 * m
    have hi_eq : i = 4 * m + r := by omega
    rw [hi_eq]
    by_cases hp : r % 2 = 0
    · have hr : r = 2 * (r / 2) := by omega
      rw [hr, seq523_prefix_E_even m (r / 2) (by omega)]
      have e1 : (4 * m + 2 * (r / 2)) * (8 * m + 1) =
          2 * (16 * m * m + (r / 2) * (8 * m + 2)) + 4 * m - 2 * (r / 2) := by
        have ea : 4 * m * (8 * m) = 32 * m * m := by
          calc 4 * m * (8 * m) = 4 * (m * (8 * m)) := Nat.mul_assoc _ _ _
            _ = 4 * (8 * (m * m)) := by rw [Nat.mul_left_comm m 8 m]
            _ = 32 * (m * m) := by rw [← Nat.mul_assoc]
            _ = 32 * m * m := (Nat.mul_assoc 32 m m).symm
        have eb : 2 * (16 * m * m) = 32 * m * m := by
          rw [Nat.mul_assoc 16 m m, Nat.mul_assoc 32 m m, ← Nat.mul_assoc 2 16]
        have ec : 2 * (r / 2) * (8 * m + 1) = 2 * ((r / 2) * (8 * m)) + 2 * (r / 2) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        have ed : 2 * ((r / 2) * (8 * m + 2)) = 2 * ((r / 2) * (8 * m)) + 4 * (r / 2) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        rw [Nat.add_mul, Nat.mul_add (4 * m) (8 * m) 1, Nat.mul_one, ea, ec, Nat.mul_add, eb, ed]
        omega
      omega
    · have hr : r = 2 * (r / 2) + 1 := by omega
      rw [hr, show 4 * m + (2 * (r / 2) + 1) = 4 * m + 2 * (r / 2) + 1 by omega,
        seq523_prefix_E_odd m (r / 2) (by omega)]
      have e1 : (4 * m + 2 * (r / 2) + 1) * (8 * m + 1) =
          32 * m * m + 16 * m * (r / 2) + 12 * m + 2 * (r / 2) + 1 := by
        have ea : 4 * m * (8 * m) = 32 * m * m := by
          calc 4 * m * (8 * m) = 4 * (m * (8 * m)) := Nat.mul_assoc _ _ _
            _ = 4 * (8 * (m * m)) := by rw [Nat.mul_left_comm m 8 m]
            _ = 32 * (m * m) := by rw [← Nat.mul_assoc]
            _ = 32 * m * m := (Nat.mul_assoc 32 m m).symm
        have eb : 2 * (r / 2) * (8 * m) = 16 * m * (r / 2) := by
          calc 2 * (r / 2) * (8 * m) = 2 * ((r / 2) * (8 * m)) := Nat.mul_assoc _ _ _
            _ = 2 * (8 * m * (r / 2)) := by rw [Nat.mul_comm (r / 2)]
            _ = 16 * m * (r / 2) := by rw [Nat.mul_assoc 8 m (r / 2), Nat.mul_assoc 16 m (r / 2), ← Nat.mul_assoc 2 8]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add (4 * m), Nat.mul_one,
          Nat.mul_add (2 * (r / 2)), Nat.mul_one, ea, eb]
        omega
      have e2 : 2 * (16 * m * m) = 32 * m * m := by
        rw [Nat.mul_assoc 16 m m, Nat.mul_assoc 32 m m, ← Nat.mul_assoc 2 16]
      have e3 : 2 * (8 * m * (r / 2)) = 16 * m * (r / 2) := by
        rw [Nat.mul_assoc 8 m (r / 2), Nat.mul_assoc 16 m (r / 2), ← Nat.mul_assoc 2 8]
      omega

/-! ### 4.1 Exact `12 * m² = (3/16) n²` Even Sums of `seq523 m` -/

/-- Exact list of `12 * m²` distinct even sums of `seq523 m`:
    * `E1` (`8 m²`): `P(4m + j) - P(2k)` (`k < 2m, j < 4m`)
    * `E2` (`m(2m + 1)`): `P(4m + 2b + 1) - P(4m + 2a)` (`a ≤ b < 2m`)
    * `E3` (`m(2m - 1)`): `P(4m + 2b) - P(4m + 2a + 1)` (`a < b < 2m`). -/
private def evenList523_E1 (m : Nat) : List Nat :=
  (List.range (2 * m)).flatMap fun k =>
    (List.range (4 * m)).map fun j =>
      rangeSum (seq523 m) 0 (4 * m + j) - rangeSum (seq523 m) 0 (2 * k)

private def evenList523_E2 (m : Nat) : List Nat :=
  (List.range (2 * m)).flatMap fun a =>
    (List.range (2 * m - a)).map fun d =>
      rangeSum (seq523 m) 0 (4 * m + 2 * (a + d) + 1) - rangeSum (seq523 m) 0 (4 * m + 2 * a)

private def evenList523_E3 (m : Nat) : List Nat :=
  (List.range (2 * m)).flatMap fun a =>
    (List.range (2 * m - a - 1)).map fun d =>
      rangeSum (seq523 m) 0 (4 * m + 2 * (a + d + 1)) - rangeSum (seq523 m) 0 (4 * m + 2 * a + 1)

private def evenList523 (m : Nat) : List Nat :=
  evenList523_E1 m ++ evenList523_E2 m ++ evenList523_E3 m

private theorem val523_E1_form (m k j : Nat) (hk : k < 2 * m) (hj : j < 4 * m) :
    let s := rangeSum (seq523 m) 0 (4 * m + j) - rangeSum (seq523 m) 0 (2 * k)
    (j % 2 = 0 → s = (2 * m + j / 2 - k) * (8 * m) + 2 * (j / 2)) ∧
    (j % 2 = 1 → s = (2 * m + j / 2 - k) * (8 * m) + (8 * m - 2 - 2 * (j / 2))) := by
  have hm : 1 ≤ m := by omega
  have h16 : 16 * m * m = (2 * m) * (8 * m) := by
    calc 16 * m * m = 16 * (m * m) := Nat.mul_assoc 16 m m
      _ = 2 * (8 * (m * m)) := by rw [← Nat.mul_assoc 2 8]
      _ = 2 * (m * (8 * m)) := by rw [Nat.mul_left_comm 8 m m]
      _ = (2 * m) * (8 * m) := (Nat.mul_assoc 2 m (8 * m)).symm
  have hpk := seq523_prefix_O m k (by omega)
  have hcomm : 8 * m * k = k * (8 * m) := Nat.mul_comm _ _
  have hkle : k * (8 * m) ≤ (2 * m) * (8 * m) := Nat.mul_le_mul_right (8 * m) (by omega)
  have hsub : (2 * m) * (8 * m) + (j / 2) * (8 * m) - k * (8 * m) =
      (2 * m + j / 2 - k) * (8 * m) := by
    rw [← Nat.add_mul, ← Nat.sub_mul]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hj' : j = 2 * (j / 2) := by omega
    have hLHS : rangeSum (seq523 m) 0 (4 * m + j) = (2 * m) * (8 * m) + (j / 2) * (8 * m) + 2 * (j / 2) := by
      have hpe := seq523_prefix_E_even m (j / 2) (by omega)
      rw [← hj'] at hpe
      have h2 : (j / 2) * (8 * m + 2) = (j / 2) * (8 * m) + 2 * (j / 2) := by
        rw [Nat.mul_add]; omega
      rw [hpe, h16, h2]; omega
    change rangeSum (seq523 m) 0 (4 * m + j) - rangeSum (seq523 m) 0 (2 * k) = _
    rw [hLHS, hpk, hcomm]; omega
  · have hj' : j = 2 * (j / 2) + 1 := by omega
    have hLHS : rangeSum (seq523 m) 0 (4 * m + j) =
        (2 * m) * (8 * m) + (j / 2) * (8 * m) + (8 * m - 2 - 2 * (j / 2)) := by
      have hpe := seq523_prefix_E_odd m (j / 2) (by omega)
      have e : 4 * m + 2 * (j / 2) + 1 = 4 * m + j := by omega
      rw [e] at hpe
      have hcomm2 : 8 * m * (j / 2) = (j / 2) * (8 * m) := Nat.mul_comm _ _
      rw [hpe, h16, hcomm2]
    change rangeSum (seq523 m) 0 (4 * m + j) - rangeSum (seq523 m) 0 (2 * k) = _
    rw [hLHS, hpk, hcomm]; omega

private theorem val523_E2_form (m a b : Nat) (hab : a ≤ b) (hb : b < 2 * m) :
    rangeSum (seq523 m) 0 (4 * m + 2 * b + 1) - rangeSum (seq523 m) 0 (4 * m + 2 * a) =
      (b - a) * (8 * m) + (8 * m - 2 - 2 * a - 2 * b) := by
  rw [seq523_prefix_E_odd m b hb, seq523_prefix_E_even m a (by omega)]
  have h1 : a * (8 * m + 2) = a * (8 * m) + 2 * a := by rw [Nat.mul_add]; omega
  have h2 : 8 * m * b = b * (8 * m) := Nat.mul_comm _ _
  have h3 : b * (8 * m) = a * (8 * m) + (b - a) * (8 * m) := by
    have e : b = a + (b - a) := by omega
    calc b * (8 * m) = (a + (b - a)) * (8 * m) := by rw [← e]
      _ = a * (8 * m) + (b - a) * (8 * m) := Nat.add_mul _ _ _
  rw [h1, h2, h3]; omega

private theorem val523_E3_form (m a b : Nat) (hab : a < b) (hb : b < 2 * m) :
    rangeSum (seq523 m) 0 (4 * m + 2 * b) - rangeSum (seq523 m) 0 (4 * m + 2 * a + 1) =
      (b - a - 1) * (8 * m) + (2 * a + 2 * b + 2) := by
  rw [seq523_prefix_E_even m b (by omega), seq523_prefix_E_odd m a (by omega)]
  have h1 : b * (8 * m + 2) = b * (8 * m) + 2 * b := by rw [Nat.mul_add]; omega
  have h2 : 8 * m * a = a * (8 * m) := Nat.mul_comm _ _
  have h3 : b * (8 * m) = a * (8 * m) + (b - a - 1) * (8 * m) + 8 * m := by
    have e : b = a + (b - a - 1) + 1 := by omega
    calc b * (8 * m) = (a + (b - a - 1) + 1) * (8 * m) := by rw [← e]
      _ = (a + (b - a - 1)) * (8 * m) + 8 * m := by rw [Nat.add_mul, Nat.one_mul]
      _ = a * (8 * m) + (b - a - 1) * (8 * m) + 8 * m := by rw [Nat.add_mul]
  rw [h1, h2, h3]; omega

private theorem div_mod_unique {M q1 r1 q2 r2 : Nat} (hr1 : r1 < M) (hr2 : r2 < M)
    (heq : q1 * M + r1 = q2 * M + r2) : q1 = q2 ∧ r1 = r2 := by
  have hM : 0 < M := by omega
  have hq1 : (q1 * M + r1) / M = q1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr1, Nat.add_zero]
  have hq2 : (q2 * M + r2) / M = q2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr2, Nat.add_zero]
  have hq : q1 = q2 := by rw [← hq1, ← hq2, heq]
  exact ⟨hq, by rw [hq] at heq; omega⟩

/-- Helper: `flatMap` of injective maps with disjoint ranges is `Nodup`. -/
private theorem nodup_flatMap_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hnd (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne), ?_⟩
    intro z hz1 z' hz2 hzz
    subst hzz
    rw [List.mem_flatMap] at hz2
    obtain ⟨y, hy, hzy⟩ := hz2
    have hne : a ≠ y := fun h => hna (h ▸ hy)
    exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hy) hne z hz1 hzy

/-- `evenList523 m` has length `12 * m²`, is `Nodup`, contains only even integers, and every
    entry belongs to `allConsecSums (8 * m) (seq523 m)`. -/
theorem evenList523_spec (m : Nat) (hm : 1 ≤ m) :
    (evenList523 m).length = 12 * m * m ∧
    (evenList523 m).Nodup ∧
    (∀ s ∈ evenList523 m, s % 2 = 0 ∧ s ∈ allConsecSums (8 * m) (seq523 m)) := by
  -- 1. Length
  have hlen1 : (evenList523_E1 m).length = 8 * (m * m) := by
    dsimp only [evenList523_E1]
    rw [length_flatMap_const (List.range (2 * m)) _ (4 * m) (fun _ _ => by simp), List.length_range]
    calc 2 * m * (4 * m) = 2 * (m * (4 * m)) := Nat.mul_assoc _ _ _
      _ = 2 * (4 * (m * m)) := by rw [Nat.mul_left_comm m 4 m]
      _ = 8 * (m * m) := by rw [← Nat.mul_assoc]
  have hlen2 : 2 * (evenList523_E2 m).length = 2 * m * (2 * m + 1) := by
    have h1 : (evenList523_E2 m).length = ((List.range (2 * m)).flatMap fun a => List.range (2 * m - a)).length := by
      dsimp only [evenList523_E2]; rw [List.length_flatMap, List.length_flatMap]
      congr 1; apply List.map_congr_left; intro _ _; simp
    rw [h1]; exact two_mul_tri_flatMap_length (2 * m)
  have hlen3 : 2 * (evenList523_E3 m).length = (2 * m - 1) * (2 * m) := by
    have h1 : (evenList523_E3 m).length = sumTo (fun a => 2 * m - a - 1) (2 * m) := by
      dsimp only [evenList523_E3]; rw [List.length_flatMap, sum_map_range]
      apply sumTo_ext; intro a _; simp
    have h2 : sumTo (fun a => 2 * m - a - 1) (2 * m) = sumTo (fun a => (2 * m - 1) - a) (2 * m - 1) := by
      have e : 2 * m = (2 * m - 1) + 1 := by omega
      have hs : sumTo (fun a => 2 * m - a - 1) (2 * m) =
          sumTo (fun a => 2 * m - a - 1) ((2 * m - 1) + 1) := by rw [← e]
      rw [hs]; simp only [sumTo]
      have h0 : 2 * m - (2 * m - 1) - 1 = 0 := by omega
      rw [h0, Nat.add_zero]
      apply sumTo_ext; intro a _; omega
    have h3 : ((List.range (2 * m - 1)).flatMap fun a => List.range ((2 * m - 1) - a)).length =
        sumTo (fun a => (2 * m - 1) - a) (2 * m - 1) := by
      rw [List.length_flatMap, sum_map_range]; apply sumTo_ext; intro a _; simp
    have h4 := two_mul_tri_flatMap_length (2 * m - 1)
    have h5 : (2 * m - 1) + 1 = 2 * m := by omega
    rw [h1, h2, ← h3, h4, h5]
  have hlen_tot : (evenList523 m).length = 12 * m * m := by
    dsimp only [evenList523]; rw [List.length_append, List.length_append]
    have e0 : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    have e2 : 2 * m * (2 * m + 1) = 4 * (m * m) + 2 * m := by
      rw [Nat.mul_add, Nat.mul_one, e0]
    have e3 : (2 * m - 1) * (2 * m) = 4 * (m * m) - 2 * m := by
      rw [Nat.sub_mul, Nat.one_mul, e0]
    have hm2 : 2 * m ≤ 4 * (m * m) := by
      have : 4 * (m * 1) ≤ 4 * (m * m) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hm)
      omega
    rw [Nat.mul_assoc 12 m m]
    omega
  -- 2. Nodup of E1, E2, E3 individually + exact separation invariants
  have hinj1 : ∀ k1 j1 k2 j2, k1 < 2 * m → j1 < 4 * m → k2 < 2 * m → j2 < 4 * m →
      rangeSum (seq523 m) 0 (4 * m + j1) - rangeSum (seq523 m) 0 (2 * k1) =
      rangeSum (seq523 m) 0 (4 * m + j2) - rangeSum (seq523 m) 0 (2 * k2) →
      k1 = k2 ∧ j1 = j2 := by
    intro k1 j1 k2 j2 hk1 hj1 hk2 hj2 heq
    have f1 := val523_E1_form m k1 j1 hk1 hj1
    have f2 := val523_E1_form m k2 j2 hk2 hj2
    by_cases p1 : j1 % 2 = 0 <;> by_cases p2 : j2 % 2 = 0
    · rw [f1.1 p1, f2.1 p2] at heq
      have ⟨hq, hr⟩ := div_mod_unique (by omega : 2 * (j1 / 2) < 8 * m) (by omega : 2 * (j2 / 2) < 8 * m) heq
      omega
    · have p2' : j2 % 2 = 1 := by omega
      rw [f1.1 p1, f2.2 p2'] at heq
      have ⟨_, hr⟩ := div_mod_unique (by omega : 2 * (j1 / 2) < 8 * m) (by omega : 8 * m - 2 - 2 * (j2 / 2) < 8 * m) heq
      omega
    · have p1' : j1 % 2 = 1 := by omega
      rw [f1.2 p1', f2.1 p2] at heq
      have ⟨_, hr⟩ := div_mod_unique (by omega : 8 * m - 2 - 2 * (j1 / 2) < 8 * m) (by omega : 2 * (j2 / 2) < 8 * m) heq
      omega
    · have p1' : j1 % 2 = 1 := by omega
      have p2' : j2 % 2 = 1 := by omega
      rw [f1.2 p1', f2.2 p2'] at heq
      have ⟨hq, hr⟩ := div_mod_unique (by omega : 8 * m - 2 - 2 * (j1 / 2) < 8 * m)
        (by omega : 8 * m - 2 - 2 * (j2 / 2) < 8 * m) heq
      omega
  have hnd1 : (evenList523_E1 m).Nodup := by
    apply nodup_flatMap_disjoint _ _ List.nodup_range
    · intro k hk
      apply nodup_map_on _ _ List.nodup_range
      intro j1 hj1 j2 hj2 heq
      exact (hinj1 k j1 k j2 (List.mem_range.mp hk) (List.mem_range.mp hj1)
        (List.mem_range.mp hk) (List.mem_range.mp hj2) heq).2
    · intro k1 hk1 k2 hk2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      obtain ⟨j1, hj1, rfl⟩ := hz1
      obtain ⟨j2, hj2, heq⟩ := hz2
      exact hne (hinj1 k1 j1 k2 j2 (List.mem_range.mp hk1) (List.mem_range.mp hj1)
        (List.mem_range.mp hk2) (List.mem_range.mp hj2) heq.symm).1
  have hinj2 : ∀ a1 b1 a2 b2, a1 ≤ b1 → b1 < 2 * m → a2 ≤ b2 → b2 < 2 * m →
      rangeSum (seq523 m) 0 (4 * m + 2 * b1 + 1) - rangeSum (seq523 m) 0 (4 * m + 2 * a1) =
      rangeSum (seq523 m) 0 (4 * m + 2 * b2 + 1) - rangeSum (seq523 m) 0 (4 * m + 2 * a2) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 h1 hb1 h2 hb2 heq
    rw [val523_E2_form m a1 b1 h1 hb1, val523_E2_form m a2 b2 h2 hb2] at heq
    have ⟨hq, hr⟩ := div_mod_unique (by omega : 8 * m - 2 - 2 * a1 - 2 * b1 < 8 * m)
      (by omega : 8 * m - 2 - 2 * a2 - 2 * b2 < 8 * m) heq
    omega
  have hnd2 : (evenList523_E2 m).Nodup := by
    apply nodup_flatMap_disjoint _ _ List.nodup_range
    · intro a ha
      apply nodup_map_on _ _ List.nodup_range
      intro d1 hd1 d2 hd2 heq
      have h := hinj2 a (a + d1) a (a + d2) (by omega) (by have := List.mem_range.mp hd1; omega)
        (by omega) (by have := List.mem_range.mp hd2; omega) heq
      omega
    · intro a1 ha1 a2 ha2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      obtain ⟨d1, hd1, rfl⟩ := hz1
      obtain ⟨d2, hd2, heq⟩ := hz2
      exact hne (hinj2 a1 (a1 + d1) a2 (a2 + d2) (by omega) (by have := List.mem_range.mp hd1; omega)
        (by omega) (by have := List.mem_range.mp hd2; omega) heq.symm).1
  have hinj3 : ∀ a1 b1 a2 b2, a1 < b1 → b1 < 2 * m → a2 < b2 → b2 < 2 * m →
      rangeSum (seq523 m) 0 (4 * m + 2 * b1) - rangeSum (seq523 m) 0 (4 * m + 2 * a1 + 1) =
      rangeSum (seq523 m) 0 (4 * m + 2 * b2) - rangeSum (seq523 m) 0 (4 * m + 2 * a2 + 1) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 h1 hb1 h2 hb2 heq
    rw [val523_E3_form m a1 b1 h1 hb1, val523_E3_form m a2 b2 h2 hb2] at heq
    have ⟨hq, hr⟩ := div_mod_unique (by omega : 2 * a1 + 2 * b1 + 2 < 8 * m)
      (by omega : 2 * a2 + 2 * b2 + 2 < 8 * m) heq
    omega
  have hnd3 : (evenList523_E3 m).Nodup := by
    apply nodup_flatMap_disjoint _ _ List.nodup_range
    · intro a ha
      apply nodup_map_on _ _ List.nodup_range
      intro d1 hd1 d2 hd2 heq
      have h := hinj3 a (a + d1 + 1) a (a + d2 + 1) (by omega) (by have := List.mem_range.mp hd1; omega)
        (by omega) (by have := List.mem_range.mp hd2; omega) heq
      omega
    · intro a1 ha1 a2 ha2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      obtain ⟨d1, hd1, rfl⟩ := hz1
      obtain ⟨d2, hd2, heq⟩ := hz2
      exact hne (hinj3 a1 (a1 + d1 + 1) a2 (a2 + d2 + 1) (by omega) (by have := List.mem_range.mp hd1; omega)
        (by omega) (by have := List.mem_range.mp hd2; omega) heq.symm).1
  -- Separation invariants modulo `8 * m`
  have hmul8_ev : ∀ x, (x * (8 * m)) % 2 = 0 := fun x => by
    have : x * (8 * m) = 2 * (x * (4 * m)) := by
      calc x * (8 * m) = x * (2 * (4 * m)) := by congr 1; omega
        _ = 2 * (x * (4 * m)) := Nat.mul_left_comm x 2 (4 * m)
    rw [this, Nat.mul_mod_right]
  have hinv1 : ∀ s ∈ evenList523_E1 m,
      s % 2 = 0 ∧ ¬ (s / (8 * m) < s % (8 * m) / 2 ∧ s / (8 * m) < 4 * m - s % (8 * m) / 2) := by
    intro s hs
    simp only [evenList523_E1, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, j, hj, rfl⟩ := hs
    have f := val523_E1_form m k j hk hj
    by_cases hp : j % 2 = 0
    · rw [f.1 hp]
      have hq : ((2 * m + j / 2 - k) * (8 * m) + 2 * (j / 2)) / (8 * m) = 2 * m + j / 2 - k := by
        rw [Nat.mul_comm _ (8 * m), Nat.mul_add_div (by omega : 0 < 8 * m),
          Nat.div_eq_of_lt (show 2 * (j / 2) < 8 * m by omega), Nat.add_zero]
      have hr : ((2 * m + j / 2 - k) * (8 * m) + 2 * (j / 2)) % (8 * m) = 2 * (j / 2) := by
        rw [Nat.mul_comm _ (8 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hev : ((2 * m + j / 2 - k) * (8 * m) + 2 * (j / 2)) % 2 = 0 := by
        have := hmul8_ev (2 * m + j / 2 - k); omega
      rw [hq, hr]; exact ⟨hev, by omega⟩
    · have hp' : j % 2 = 1 := by omega
      rw [f.2 hp']
      have hq : ((2 * m + j / 2 - k) * (8 * m) + (8 * m - 2 - 2 * (j / 2))) / (8 * m) = 2 * m + j / 2 - k := by
        rw [Nat.mul_comm _ (8 * m), Nat.mul_add_div (by omega : 0 < 8 * m),
          Nat.div_eq_of_lt (show 8 * m - 2 - 2 * (j / 2) < 8 * m by omega), Nat.add_zero]
      have hr : ((2 * m + j / 2 - k) * (8 * m) + (8 * m - 2 - 2 * (j / 2))) % (8 * m) = 8 * m - 2 - 2 * (j / 2) := by
        rw [Nat.mul_comm _ (8 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hev : ((2 * m + j / 2 - k) * (8 * m) + (8 * m - 2 - 2 * (j / 2))) % 2 = 0 := by
        have := hmul8_ev (2 * m + j / 2 - k); omega
      rw [hq, hr]; exact ⟨hev, by omega⟩
  have hinv2 : ∀ s ∈ evenList523_E2 m,
      s % 2 = 0 ∧ s / (8 * m) < s % (8 * m) / 2 ∧ s / (8 * m) < 4 * m - s % (8 * m) / 2 ∧
      (s / (8 * m) + s % (8 * m) / 2) % 2 = 1 := by
    intro s hs
    simp only [evenList523_E2, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, d, hd, rfl⟩ := hs
    rw [val523_E2_form m a (a + d) (by omega) (by omega)]
    have hq : ((a + d - a) * (8 * m) + (8 * m - 2 - 2 * a - 2 * (a + d))) / (8 * m) = a + d - a := by
      rw [Nat.mul_comm _ (8 * m), Nat.mul_add_div (by omega : 0 < 8 * m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hr : ((a + d - a) * (8 * m) + (8 * m - 2 - 2 * a - 2 * (a + d))) % (8 * m) = 8 * m - 2 - 2 * a - 2 * (a + d) := by
      rw [Nat.mul_comm _ (8 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hev : ((a + d - a) * (8 * m) + (8 * m - 2 - 2 * a - 2 * (a + d))) % 2 = 0 := by
      have := hmul8_ev (a + d - a); omega
    rw [hq, hr]; exact ⟨hev, by omega, by omega, by omega⟩
  have hinv3 : ∀ s ∈ evenList523_E3 m,
      s % 2 = 0 ∧ s / (8 * m) < s % (8 * m) / 2 ∧ s / (8 * m) < 4 * m - s % (8 * m) / 2 ∧
      (s / (8 * m) + s % (8 * m) / 2) % 2 = 0 := by
    intro s hs
    simp only [evenList523_E3, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨a, ha, d, hd, rfl⟩ := hs
    rw [val523_E3_form m a (a + d + 1) (by omega) (by omega)]
    have hq : ((a + d + 1 - a - 1) * (8 * m) + (2 * a + 2 * (a + d + 1) + 2)) / (8 * m) = a + d + 1 - a - 1 := by
      rw [Nat.mul_comm _ (8 * m), Nat.mul_add_div (by omega : 0 < 8 * m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hr : ((a + d + 1 - a - 1) * (8 * m) + (2 * a + 2 * (a + d + 1) + 2)) % (8 * m) = 2 * a + 2 * (a + d + 1) + 2 := by
      rw [Nat.mul_comm _ (8 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hev : ((a + d + 1 - a - 1) * (8 * m) + (2 * a + 2 * (a + d + 1) + 2)) % 2 = 0 := by
      have := hmul8_ev (a + d + 1 - a - 1); omega
    rw [hq, hr]; exact ⟨hev, by omega, by omega, by omega⟩
  have hnd_all : (evenList523 m).Nodup := by
    dsimp only [evenList523]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd1, hnd2, ?_⟩, hnd3, ?_⟩
    · intro a ha b hb h; subst h
      have i1 := (hinv1 a ha).2; have i2 := hinv2 a hb; exact i1 ⟨i2.2.1, i2.2.2.1⟩
    · intro a ha b hb h; subst h
      rw [List.mem_append] at ha
      rcases ha with h1 | h2
      · have i1 := (hinv1 a h1).2; have i3 := hinv3 a hb; exact i1 ⟨i3.2.1, i3.2.2.1⟩
      · have i2 := (hinv2 a h2).2.2.2; have i3 := (hinv3 a hb).2.2.2; omega
  -- 3. Membership in `allConsecSums (8 * m) (seq523 m)`
  have hmem_all : ∀ s ∈ evenList523 m, s % 2 = 0 ∧ s ∈ allConsecSums (8 * m) (seq523 m) := by
    have hseg_mem : ∀ i j, i < j → j ≤ 8 * m →
        rangeSum (seq523 m) 0 j - rangeSum (seq523 m) 0 i ∈ allConsecSums (8 * m) (seq523 m) := by
      intro i j hij hj
      have h := seg_eq (seq523 m) i (j - i - 1)
      have e1 : i + (j - i - 1 + 1) = j := by omega
      rw [e1] at h
      have hval : rangeSum (seq523 m) 0 j - rangeSum (seq523 m) 0 i = segSum (seq523 m) i (i + (j - i - 1)) := by omega
      rw [hval]
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, by omega, j - i - 1, by omega, rfl⟩
    intro s hs
    dsimp only [evenList523] at hs
    rw [List.mem_append, List.mem_append] at hs
    rcases hs with (h1 | h2) | h3
    · refine ⟨(hinv1 s h1).1, ?_⟩
      simp only [evenList523_E1, List.mem_flatMap, List.mem_map, List.mem_range] at h1
      obtain ⟨k, hk, j, hj, rfl⟩ := h1
      exact hseg_mem (2 * k) (4 * m + j) (by omega) (by omega)
    · refine ⟨(hinv2 s h2).1, ?_⟩
      simp only [evenList523_E2, List.mem_flatMap, List.mem_map, List.mem_range] at h2
      obtain ⟨a, ha, d, hd, rfl⟩ := h2
      exact hseg_mem (4 * m + 2 * a) (4 * m + 2 * (a + d) + 1) (by omega) (by omega)
    · refine ⟨(hinv3 s h3).1, ?_⟩
      simp only [evenList523_E3, List.mem_flatMap, List.mem_map, List.mem_range] at h3
      obtain ⟨a, ha, d, hd, rfl⟩ := h3
      exact hseg_mem (4 * m + 2 * a + 1) (4 * m + 2 * (a + d + 1)) (by omega) (by omega)
  exact ⟨hlen_tot, hnd_all, hmem_all⟩

/-! ### 4.2 Certified Homogeneous Tile Lower Bound on Odd Sums of `seq523 (6 * G * t)` (`G = 12`) -/

/-- Pure-`Nat` geometric coverage check for witness `wid ∈ 0..21` on tile `(u, v)` at resolution `G`. -/
def geom523 (G u v wid : Nat) : Bool :=
  if wid < 2 then
    decide (v + 1 ≤ 2 * G ∧ 2 * u + 2 ≤ v)
  else if wid = 2 then
    decide (v + 1 ≤ 2 * G ∧ 2 * u + 2 ≤ 2 * G + v ∧ v + 1 ≤ 2 * u)
  else if wid = 3 || wid = 5 then
    decide (v + 1 ≤ 4 * G ∧ 2 * G + 2 * u + 2 ≤ v)
  else if wid = 4 then
    decide (v + 1 ≤ 4 * G ∧ 2 * G ≤ v ∧ v + 1 ≤ 2 * G + 2 * u ∧ 2 * u + 2 ≤ v)
  else if wid < 14 then
    let idx := wid - 6
    let i := idx / 4
    let j := (idx / 2) % 2
    let w := idx % 2
    decide (
      2 * v + 2 + 4 * G ≤ 2 * u + (8 * w + 2 * i) * G ∧
      2 * u + 2 + (8 * w + 2 * i) * G ≤ 2 * v + 6 * G ∧
      2 * v + 2 + (8 + 2 * j) * G ≤ 4 * u + (8 * w + 4 * i) * G ∧
      4 * u + 4 + (8 * w + 4 * i) * G ≤ 2 * v + (10 + 2 * j) * G)
  else
    let idx := wid - 14
    let i := idx / 4
    let j := (idx / 2) % 2
    let w := idx % 2
    decide (
      2 * u + 2 * v + 4 + 2 * i * G ≤ (8 * w + 4 + 8 * j) * G ∧
      (8 * w + 4 + 8 * j) * G ≤ 2 * u + 2 * v + (6 + 2 * i) * G ∧
      2 * v + 2 + 8 * G ≤ 4 * u + (8 * w + 2 * j + 4 * i) * G ∧
      4 * u + 4 + (8 * w + 2 * j + 4 * i) * G ≤ 2 * v + 14 * G)

/-- Pure-`Nat` residue check for witness `wid ∈ 0..21` on `(c3, c12)`. -/
def res523 (c3 c12 wid : Nat) : Bool :=
  if wid = 0 || wid = 5 then c12 % 4 == 1
  else if wid < 5 then c12 % 4 == 3
  else if wid < 14 then c12 % 2 == 1
  else
    let idx := wid - 14
    let i := idx / 4
    let j := (idx / 2) % 2
    let w := idx % 2
    (4 * c3 + 5 * c12 + 4 * w + 5 + 4 * j + 4 * i) % 6 == 0

/-- The 18 odd residue classes `(c3, c12) ∈ {0, 1, 2} × {1, 3, 5, 7, 9, 11}`. -/
def resPairs18 : List (Nat × Nat) :=
  [(0,1),(0,3),(0,5),(0,7),(0,9),(0,11),
   (1,1),(1,3),(1,5),(1,7),(1,9),(1,11),
   (2,1),(2,3),(2,5),(2,7),(2,9),(2,11)]

/-- Fast O(1) tile score out of 18 for tile `(u, v)` at resolution `G`. -/
def tileScore523 (G u v : Nat) : Nat :=
  let hasAll := geom523 G u v 6 || geom523 G u v 7 || geom523 G u v 8 || geom523 G u v 9 ||
                geom523 G u v 10 || geom523 G u v 11 || geom523 G u v 12 || geom523 G u v 13
  let hasM1 := geom523 G u v 0 || geom523 G u v 5
  let hasM3 := geom523 G u v 1 || geom523 G u v 2 || geom523 G u v 3 || geom523 G u v 4
  -- `wid 14..21`: `(4w+5+4j+4i) % 6`:
  --   `14 (0,0,0): 5 -> cls 1`; `15 (0,0,1): 3 -> cls 3`;
  --   `16 (0,1,0): 3 -> cls 3`; `17 (0,1,1): 1 -> cls 5`;
  --   `18 (1,0,0): 3 -> cls 3`; `19 (1,0,1): 1 -> cls 5`;
  --   `20 (1,1,0): 1 -> cls 5`; `21 (1,1,1): 5 -> cls 1`.
  let hasR1 := geom523 G u v 14 || geom523 G u v 21
  let hasR3 := geom523 G u v 15 || geom523 G u v 16 || geom523 G u v 18
  let hasR5 := geom523 G u v 17 || geom523 G u v 19 || geom523 G u v 20
  let rCnt := (if hasR1 then 1 else 0) + (if hasR3 then 1 else 0) + (if hasR5 then 1 else 0)
  (if hasAll || hasM1 then 9 else 3 * rCnt) +
  (if hasAll || hasM3 then 9 else 3 * rCnt)

/-- Covered `(c3, c12)` pairs in tile `(u, v)`. -/
def tileCovered523 (G u v c3 c12 : Nat) : Bool :=
  let hasAll := geom523 G u v 6 || geom523 G u v 7 || geom523 G u v 8 || geom523 G u v 9 ||
                geom523 G u v 10 || geom523 G u v 11 || geom523 G u v 12 || geom523 G u v 13
  let hasM1 := geom523 G u v 0 || geom523 G u v 5
  let hasM3 := geom523 G u v 1 || geom523 G u v 2 || geom523 G u v 3 || geom523 G u v 4
  let hasR1 := geom523 G u v 14 || geom523 G u v 21
  let hasR3 := geom523 G u v 15 || geom523 G u v 16 || geom523 G u v 18
  let hasR5 := geom523 G u v 17 || geom523 G u v 19 || geom523 G u v 20
  hasAll || (if c12 % 4 == 1 then hasM1 else hasM3) ||
    (match (4 * c3 + 5 * c12) % 6 with | 1 => hasR1 | 3 => hasR3 | _ => hasR5)

private theorem fastScore_eq_filter_len (a m1 m3 r1 r3 r5 : Bool) :
    (resPairs18.filter (fun p =>
      a || (if p.2 % 4 == 1 then m1 else m3) ||
      (match (4 * p.1 + 5 * p.2) % 6 with | 1 => r1 | 3 => r3 | _ => r5))).length =
    (if a || m1 then 9 else 3 * ((if r1 then 1 else 0) + (if r3 then 1 else 0) + (if r5 then 1 else 0))) +
    (if a || m3 then 9 else 3 * ((if r1 then 1 else 0) + (if r3 then 1 else 0) + (if r5 then 1 else 0))) := by
  cases a <;> cases m1 <;> cases m3 <;> cases r1 <;> cases r3 <;> cases r5 <;> rfl

theorem tileScore523_eq_filter_len (G u v : Nat) :
    (resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).length = tileScore523 G u v :=
  fastScore_eq_filter_len _ _ _ _ _ _

/-- Total tile score across all `4G × 4G` tiles. -/
def totalScore523 (G : Nat) : Nat :=
  sumTo (fun u => sumTo (fun v => tileScore523 G u v) (4 * G)) (4 * G)

/-- Certified `G = 12` kernel evaluation: `totalScore523 12 = 22548`! -/
theorem totalScore523_12 : totalScore523 12 = 22548 := by decide

private theorem wid6_13_arith (m q r i j w k b : Nat)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (hw : w = 0 ∨ w = 1)
    (hk_lo : r + 4 * m + (1 + 2 * i) ≤ 2 * q + (8 * w + 2 * i) * m + 2 * w)
    (hk_hi : 2 * q + (8 * w + 2 * i) * m + 2 * w + 2 ≤ r + 6 * m + (1 + 2 * i))
    (hb_lo : r + (8 + 2 * j) * m + (1 + 2 * i) ≤ 4 * q + (8 * w + 4 * i) * m + 4 * w)
    (hb_hi : 4 * q + (8 * w + 4 * i) * m + 4 * w + 2 ≤ r + (10 + 2 * j) * m + (1 + 2 * i))
    (hk_eq : 2 * k = 2 * q + (8 * w + 2 * i) * m + 2 * w - (r + 4 * m + (1 + 2 * i)))
    (hb_eq : 2 * b = 4 * q + (8 * w + 4 * i) * m + 4 * w - (r + (8 + 2 * j) * m + (1 + 2 * i))) :
    k < m ∧ b < m ∧ b + (2 - i + j) * m = k + q + w ∧
      2 * b + 2 * j * m + 8 * m * w = 4 * k + 1 + 2 * i + r := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

private theorem wid14_21_arith (m q r i j w k b : Nat)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (hw : w = 0 ∨ w = 1)
    (hk_lo : 2 * q + r + 2 * i * m + (2 * w + 1 + 2 * j + 2 * i) ≤ (8 * w + 4 + 8 * j) * m)
    (hk_hi : (8 * w + 4 + 8 * j) * m + 6 ≤ 2 * q + r + (6 + 2 * i) * m + (2 * w + 1 + 2 * j + 2 * i))
    (hb_lo : r + 8 * m + (7 + 2 * i) ≤ 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j))
    (hb_hi : 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j) + 6 ≤ r + 14 * m + (7 + 2 * i))
    (hk_eq : 6 * k = (8 * w + 4 + 8 * j) * m - (2 * q + r + 2 * i * m + (2 * w + 1 + 2 * j + 2 * i)))
    (hb_eq : 6 * b = 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j) - (r + 8 * m + (7 + 2 * i))) :
    k < m ∧ b < m ∧ b + (2 + j - i) * m + (1 - j) = k + q + w ∧
      (8 * m - 2 - 2 * (j * m + b)) + 8 * m * w = 8 * m * (1 - j) + 4 * k + 1 + 2 * i + r := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

/-- Helper: every `wid ∈ 0..21` with `geom523 G u v wid = true` and `res523 c3 c12 wid = true`
    realizes `8*m*q + r` as an odd run sum of `seq523 m` for `m = 6 * G * t`, `t ≥ 3`,
    `6*t*u + 3 ≤ q < 6*t*(u + 1) - 3`, `12*t*v + 12 ≤ r < 12*t*(v + 1) - 12`, `q % 3 = c3`, `r % 12 = c12`. -/
private theorem witness523_sound (G t u v c3 c12 wid : Nat)
    (_ht : 3 ≤ t) (hc12 : c12 % 2 = 1) (hwid : wid < 22)
    (q r : Nat)
    (hq1 : 6 * t * u + 3 ≤ q) (hq2 : q + 3 < 6 * t * (u + 1)) (hqc : q % 3 = c3)
    (hr1 : 12 * t * v + 12 ≤ r) (hr2 : r + 12 < 12 * t * (v + 1)) (hrc : r % 12 = c12)
    (hgeom : geom523 G u v wid = true) (hres : res523 c3 c12 wid = true) :
    8 * (6 * G * t) * q + r ∈ allConsecSums (8 * (6 * G * t)) (seq523 (6 * G * t)) := by
  let m := 6 * G * t
  change 8 * m * q + r ∈ allConsecSums (8 * m) (seq523 m)
  have hseg_mem : ∀ i j, i < j → j ≤ 8 * m →
      rangeSum (seq523 m) 0 j - rangeSum (seq523 m) 0 i = 8 * m * q + r →
      8 * m * q + r ∈ allConsecSums (8 * m) (seq523 m) := by
    intro i j hij hj heq
    have h := seg_eq (seq523 m) i (j - i - 1)
    have e1 : i + (j - i - 1 + 1) = j := by omega
    rw [e1] at h
    rw [← heq]
    have hval : rangeSum (seq523 m) 0 j - rangeSum (seq523 m) 0 i = segSum (seq523 m) i (i + (j - i - 1)) := by omega
    rw [hval]
    simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, by omega, j - i - 1, by omega, rfl⟩
  have htu : 6 * t * (u + 1) = 6 * t * u + 6 * t := Nat.mul_succ _ _
  have htv : 12 * t * (v + 1) = 12 * t * v + 12 * t := Nat.mul_succ _ _
  have hm_eq : m = 6 * t * G := by dsimp only [m]; rw [Nat.mul_right_comm]
  have h2u : 12 * t * (2 * u + 2) = 4 * (6 * t * (u + 1)) := by
    have e1 : 2 * u + 2 = 2 * (u + 1) := by omega
    calc 12 * t * (2 * u + 2) = 12 * t * (2 * (u + 1)) := by rw [e1]
      _ = (12 * t * 2) * (u + 1) := (Nat.mul_assoc _ _ _).symm
      _ = (4 * (6 * t)) * (u + 1) := by congr 1; omega
      _ = 4 * (6 * t * (u + 1)) := Nat.mul_assoc _ _ _
  have h2u0 : 12 * t * (2 * u) = 4 * (6 * t * u) := by
    calc 12 * t * (2 * u) = (12 * t * 2) * u := (Nat.mul_assoc _ _ _).symm
      _ = (4 * (6 * t)) * u := by congr 1; omega
      _ = 4 * (6 * t * u) := Nat.mul_assoc _ _ _
  have h2G : 12 * t * (2 * G) = 4 * m := by
    calc 12 * t * (2 * G) = (12 * t * 2) * G := (Nat.mul_assoc _ _ _).symm
      _ = (4 * (6 * t)) * G := by congr 1; omega
      _ = 4 * (6 * t * G) := Nat.mul_assoc _ _ _
      _ = 4 * m := by rw [hm_eq]
  have h4G : 12 * t * (4 * G) = 8 * m := by
    calc 12 * t * (4 * G) = (12 * t * 4) * G := (Nat.mul_assoc _ _ _).symm
      _ = (8 * (6 * t)) * G := by congr 1; omega
      _ = 8 * (6 * t * G) := Nat.mul_assoc _ _ _
      _ = 8 * m := by rw [hm_eq]
  have hs_u : 6 * t * (2 * u) = 2 * (6 * t * u) := by rw [Nat.mul_left_comm]
  have hs_4u : 6 * t * (4 * u) = 4 * (6 * t * u) := by rw [Nat.mul_left_comm]
  have hs_v : 6 * t * (2 * v) = 12 * t * v := by
    calc 6 * t * (2 * v) = (6 * t * 2) * v := (Nat.mul_assoc _ _ _).symm
      _ = 12 * t * v := by congr 1; omega
  have hs_G : ∀ c : Nat, 6 * t * (c * G) = c * m := fun c => by
    rw [hm_eq, Nat.mul_left_comm]
  by_cases hw0 : wid = 0
  · subst hw0
    dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
    have hr4 : r % 4 = 1 := by omega
    have hvG : 12 * t * (v + 1) ≤ 12 * t * (2 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
    have hvu : 12 * t * (2 * u + 2) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2
    let b := (r - 1) / 4
    let a := b - q
    apply hseg_mem (2 * a) (2 * b + 1) (by omega) (by omega)
    rw [seq523_prefix_O0_odd m b (by omega), seq523_prefix_O m a (by omega)]
    have hmul : 8 * m * b = 8 * m * a + 8 * m * q := by
      have e : b = a + q := by omega
      rw [e, Nat.mul_add]
    omega
  · by_cases hw1 : wid = 1
    · subst hw1
      dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
      have hr4 : r % 4 = 3 := by omega
      have hvG : 12 * t * (v + 1) ≤ 12 * t * (2 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
      have hvu : 12 * t * (2 * u + 2) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2
      let b := (r - 3) / 4
      let a := b - q
      apply hseg_mem (2 * m + 2 * a) (2 * m + 2 * b + 1) (by omega) (by omega)
      have ha_eq : 2 * m + 2 * a = 2 * (m + a) := by omega
      rw [ha_eq, seq523_prefix_O1_odd m b (by omega), seq523_prefix_O m (m + a) (by omega)]
      have hmul : 8 * m * (m + b) = 8 * m * (m + a) + 8 * m * q := by
        have e : m + b = (m + a) + q := by omega
        rw [e, Nat.mul_add]
      omega
    · by_cases hw2 : wid = 2
      · subst hw2
        dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
        have hr4 : r % 4 = 3 := by omega
        have hvG : 12 * t * (v + 1) ≤ 12 * t * (2 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
        have hlo : 12 * t * (2 * u + 2) ≤ 12 * t * (2 * G + v) := Nat.mul_le_mul_left (12 * t) hgeom.2.1
        have hhi : 12 * t * (v + 1) ≤ 12 * t * (2 * u) := Nat.mul_le_mul_left (12 * t) hgeom.2.2
        rw [Nat.mul_add (12 * t) (2 * G) v, h2G, h2u] at hlo
        let b := (r - 3) / 4
        let a := m + b - q
        apply hseg_mem (2 * a) (2 * m + 2 * b + 1) (by omega) (by omega)
        rw [seq523_prefix_O1_odd m b (by omega), seq523_prefix_O m a (by omega)]
        have hmul : 8 * m * (m + b) = 8 * m * a + 8 * m * q := by
          have e : m + b = a + q := by omega
          rw [e, Nat.mul_add]
        omega
      · by_cases hw3 : wid = 3
        · subst hw3
          dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
          have hr4 : r % 4 = 3 := by omega
          have hvG : 12 * t * (v + 1) ≤ 12 * t * (4 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
          have hlo : 12 * t * (2 * G + 2 * u + 2) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2
          have hsplit : 12 * t * (2 * G + 2 * u + 2) = 12 * t * (2 * G) + 12 * t * (2 * u + 2) := by
            rw [Nat.add_assoc, Nat.mul_add]
          rw [hsplit, h2G, h2u] at hlo
          let a := (8 * m - 1 - r) / 4
          let b := a + q + 1
          apply hseg_mem (2 * a + 1) (2 * b) (by omega) (by omega)
          rw [seq523_prefix_O m b (by omega), seq523_prefix_O0_odd m a (by omega)]
          have hmul : 8 * m * b = 8 * m * a + 8 * m * q + 8 * m := by
            have e : b = a + q + 1 := rfl
            rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        · by_cases hw4 : wid = 4
          · subst hw4
            dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
            have hr4 : r % 4 = 3 := by omega
            have hvG : 12 * t * (v + 1) ≤ 12 * t * (4 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
            have hv2 : 12 * t * (2 * G) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2.1
            have hlo : 12 * t * (v + 1) ≤ 12 * t * (2 * G + 2 * u) := Nat.mul_le_mul_left (12 * t) hgeom.2.2.1
            have hhi : 12 * t * (2 * u + 2) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2.2.2
            rw [Nat.mul_add (12 * t) (2 * G) (2 * u), h2G, h2u0] at hlo
            let a := (8 * m - 1 - r) / 4
            let b := a + q + 1 - m
            apply hseg_mem (2 * a + 1) (2 * (m + b)) (by omega) (by omega)
            rw [seq523_prefix_O m (m + b) (by omega), seq523_prefix_O0_odd m a (by omega)]
            have hmul : 8 * m * (m + b) = 8 * m * a + 8 * m * q + 8 * m := by
              have e : m + b = a + q + 1 := by omega
              rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
            omega
          · by_cases hw5 : wid = 5
            · subst hw5
              dsimp only [geom523, res523] at hgeom hres; simp at hgeom hres
              have hr4 : r % 4 = 1 := by omega
              have hvG : 12 * t * (v + 1) ≤ 12 * t * (4 * G) := Nat.mul_le_mul_left (12 * t) hgeom.1
              have hlo : 12 * t * (2 * G + 2 * u + 2) ≤ 12 * t * v := Nat.mul_le_mul_left (12 * t) hgeom.2
              have hsplit : 12 * t * (2 * G + 2 * u + 2) = 12 * t * (2 * G) + 12 * t * (2 * u + 2) := by
                rw [Nat.add_assoc, Nat.mul_add]
              rw [hsplit, h2G, h2u] at hlo
              let a := (8 * m - 3 - r) / 4
              let b := a + q + 1
              apply hseg_mem (2 * m + 2 * a + 1) (2 * (m + b)) (by omega) (by omega)
              rw [seq523_prefix_O m (m + b) (by omega), seq523_prefix_O1_odd m a (by omega)]
              have hmul : 8 * m * (m + b) = 8 * m * (m + a) + 8 * m * q + 8 * m := by
                have e : m + b = (m + a) + q + 1 := by omega
                rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
              omega
            · by_cases hw14 : wid < 14
              · -- `wid ∈ 6..13`: `O_i_o(k) → E_j_e(b)`!
                have hgt1 : ¬ (wid < 2) := by omega
                have h35 : ¬ ((decide (wid = 3) || decide (wid = 5)) = true) := by simp [hw3, hw5]
                unfold geom523 at hgeom
                rw [ite_f hgt1, ite_f hw2, ite_f h35, ite_f hw4, ite_t hw14] at hgeom
                simp only [decide_eq_true_eq] at hgeom
                let idx := wid - 6
                let i := idx / 4
                let j := (idx / 2) % 2
                let w := idx % 2
                have hi_b : i = 0 ∨ i = 1 := by omega
                have hj_b : j = 0 ∨ j = 1 := by omega
                have hw_b : w = 0 ∨ w = 1 := by omega
                have hsc1 := Nat.mul_le_mul_left (6 * t) hgeom.1
                have hsc2 := Nat.mul_le_mul_left (6 * t) hgeom.2.1
                have hsc3 := Nat.mul_le_mul_left (6 * t) hgeom.2.2.1
                have hsc4 := Nat.mul_le_mul_left (6 * t) hgeom.2.2.2
                have hk_lo : r + 4 * m + (1 + 2 * i) ≤ 2 * q + (8 * w + 2 * i) * m + 2 * w := by
                  have e1 : 6 * t * (2 * v + 2 + 4 * G) = 12 * t * v + 12 * t + 4 * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_v, hs_G 4]; omega
                  have e2 : 6 * t * (2 * u + (8 * w + 2 * i) * G) = 2 * (6 * t * u) + (8 * w + 2 * i) * m := by
                    rw [Nat.mul_add, hs_u, hs_G]
                  rw [e1, e2] at hsc1; omega
                have hk_hi : 2 * q + (8 * w + 2 * i) * m + 2 * w + 2 ≤ r + 6 * m + (1 + 2 * i) := by
                  have e1 : 6 * t * (2 * u + 2 + (8 * w + 2 * i) * G) = 2 * (6 * t * u) + 12 * t + (8 * w + 2 * i) * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_u, hs_G]; omega
                  have e2 : 6 * t * (2 * v + 6 * G) = 12 * t * v + 6 * m := by
                    rw [Nat.mul_add, hs_v, hs_G 6]
                  rw [e1, e2] at hsc2; omega
                have hb_lo : r + (8 + 2 * j) * m + (1 + 2 * i) ≤ 4 * q + (8 * w + 4 * i) * m + 4 * w := by
                  have e1 : 6 * t * (2 * v + 2 + (8 + 2 * j) * G) = 12 * t * v + 12 * t + (8 + 2 * j) * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_v, hs_G]; omega
                  have e2 : 6 * t * (4 * u + (8 * w + 4 * i) * G) = 4 * (6 * t * u) + (8 * w + 4 * i) * m := by
                    rw [Nat.mul_add, hs_4u, hs_G]
                  rw [e1, e2] at hsc3; omega
                have hb_hi : 4 * q + (8 * w + 4 * i) * m + 4 * w + 2 ≤ r + (10 + 2 * j) * m + (1 + 2 * i) := by
                  have e1 : 6 * t * (4 * u + 4 + (8 * w + 4 * i) * G) = 4 * (6 * t * u) + 24 * t + (8 * w + 4 * i) * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_4u, hs_G]; omega
                  have e2 : 6 * t * (2 * v + (10 + 2 * j) * G) = 12 * t * v + (10 + 2 * j) * m := by
                    rw [Nat.mul_add, hs_v, hs_G]
                  rw [e1, e2] at hsc4; omega
                let k2 := 2 * q + (8 * w + 2 * i) * m + 2 * w - (r + 4 * m + (1 + 2 * i))
                let b2 := 4 * q + (8 * w + 4 * i) * m + 4 * w - (r + (8 + 2 * j) * m + (1 + 2 * i))
                have hk2_ev : k2 % 2 = 0 := by
                  have : (8 * w + 2 * i) * m % 2 = 0 := by
                    have : 8 * w + 2 * i = 2 * (4 * w + i) := by omega
                    rw [this, Nat.mul_assoc, Nat.mul_mod_right]
                  omega
                have hb2_ev : b2 % 2 = 0 := by
                  have : (8 * w + 4 * i) * m % 2 = 0 := by
                    have : 8 * w + 4 * i = 2 * (4 * w + 2 * i) := by omega
                    rw [this, Nat.mul_assoc, Nat.mul_mod_right]
                  have : (8 + 2 * j) * m % 2 = 0 := by
                    have : 8 + 2 * j = 2 * (4 + j) := by omega
                    rw [this, Nat.mul_assoc, Nat.mul_mod_right]
                  omega
                let k := k2 / 2
                let b := b2 / 2
                have ⟨hk_lt, hb_lt, hbk_rel, h2b_eq⟩ :=
                  wid6_13_arith m q r i j w k b hi_b hj_b hw_b hk_lo hk_hi hb_lo hb_hi (by omega) (by omega)
                apply hseg_mem (2 * i * m + 2 * k + 1) (4 * m + 2 * (j * m + b))
                  (by rcases hi_b with h | h <;> simp [h] <;> omega)
                  (by rcases hj_b with h | h <;> simp [h] <;> omega)
                rw [seq523_prefix_E_even m (j * m + b) (by rcases hj_b with h | h <;> simp [h] <;> omega)]
                have hP_O : rangeSum (seq523 m) 0 (2 * i * m + 2 * k + 1) =
                    8 * m * (i * m + k) + 4 * k + 1 + 2 * i := by
                  rcases hi_b with h | h
                  · rw [h]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                    rw [seq523_prefix_O0_odd m k hk_lt]
                  · rw [h]; simp only [Nat.mul_one, Nat.one_mul]
                    rw [seq523_prefix_O1_odd m k hk_lt]
                rw [hP_O]
                have h16 : 16 * m * m = 8 * m * (2 * m) := by
                  calc 16 * m * m = 16 * (m * m) := Nat.mul_assoc 16 m m
                    _ = 8 * (2 * (m * m)) := by rw [← Nat.mul_assoc 8 2]
                    _ = 8 * (m * (2 * m)) := by rw [Nat.mul_left_comm 2 m m]
                    _ = 8 * m * (2 * m) := (Nat.mul_assoc 8 m (2 * m)).symm
                have hmul_E : (j * m + b) * (8 * m + 2) = 8 * m * (j * m + b) + 2 * (j * m + b) := by
                  rw [Nat.mul_add, Nat.mul_comm (j * m + b) (8 * m), Nat.mul_comm _ 2]
                rw [h16, hmul_E]
                have hq_id : 2 * m + (j * m + b) = (i * m + k) + q + w := by
                  rcases hi_b with h | h <;> rcases hj_b with h' | h' <;>
                    simp only [h, h', Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hbk_rel ⊢ <;> omega
                have h8_id : 8 * m * (2 * m) + 8 * m * (j * m + b) =
                    8 * m * (i * m + k) + 8 * m * q + 8 * m * w := by
                  rw [← Nat.mul_add, hq_id, Nat.mul_add, Nat.mul_add]
                have hjm : 2 * (j * m + b) = 2 * j * m + 2 * b := by
                  rw [Nat.mul_add, Nat.mul_assoc]
                omega
              · -- `wid ∈ 14..21`: `O_i_o(k) → E_j_o(b)`!
                have hgt1 : ¬ (wid < 2) := by omega
                have h35 : ¬ ((decide (wid = 3) || decide (wid = 5)) = true) := by simp [hw3, hw5]
                have h05 : ¬ ((decide (wid = 0) || decide (wid = 5)) = true) := by simp [hw0, hw5]
                have hgt5 : ¬ (wid < 5) := by omega
                unfold geom523 at hgeom
                rw [ite_f hgt1, ite_f hw2, ite_f h35, ite_f hw4, ite_f hw14] at hgeom
                unfold res523 at hres
                rw [ite_f h05, ite_f hgt5, ite_f hw14] at hres
                simp only [decide_eq_true_eq, beq_iff_eq] at hgeom hres
                let idx := wid - 14
                let i := idx / 4
                let j := (idx / 2) % 2
                let w := idx % 2
                have hi_b : i = 0 ∨ i = 1 := by dsimp only [i, idx]; omega
                have hj_b : j = 0 ∨ j = 1 := by dsimp only [j, idx]; omega
                have hw_b : w = 0 ∨ w = 1 := by dsimp only [w, idx]; omega
                have hsc1 := Nat.mul_le_mul_left (6 * t) hgeom.1
                have hsc2 := Nat.mul_le_mul_left (6 * t) hgeom.2.1
                have hsc3 := Nat.mul_le_mul_left (6 * t) hgeom.2.2.1
                have hsc4 := Nat.mul_le_mul_left (6 * t) hgeom.2.2.2
                have hk_lo : 2 * q + r + 2 * i * m + (2 * w + 1 + 2 * j + 2 * i) ≤ (8 * w + 4 + 8 * j) * m := by
                  have e1 : 6 * t * (2 * u + 2 * v + 4 + 2 * i * G) =
                      2 * (6 * t * u) + 12 * t * v + 24 * t + 2 * i * m := by
                    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, hs_u, hs_v, hs_G]; omega
                  have e2 := hs_G (8 * w + 4 + 8 * j)
                  rw [e1, e2] at hsc1; omega
                have hk_hi : (8 * w + 4 + 8 * j) * m + 6 ≤ 2 * q + r + (6 + 2 * i) * m + (2 * w + 1 + 2 * j + 2 * i) := by
                  have e1 := hs_G (8 * w + 4 + 8 * j)
                  have e2 : 6 * t * (2 * u + 2 * v + (6 + 2 * i) * G) =
                      2 * (6 * t * u) + 12 * t * v + (6 + 2 * i) * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_u, hs_v, hs_G]
                  rw [e1, e2] at hsc2; omega
                have hb_lo : r + 8 * m + (7 + 2 * i) ≤ 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j) := by
                  have e1 : 6 * t * (2 * v + 2 + 8 * G) = 12 * t * v + 12 * t + 8 * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_v, hs_G 8]; omega
                  have e2 : 6 * t * (4 * u + (8 * w + 2 * j + 4 * i) * G) =
                      4 * (6 * t * u) + (8 * w + 2 * j + 4 * i) * m := by
                    rw [Nat.mul_add, hs_4u, hs_G]
                  rw [e1, e2] at hsc3; omega
                have hb_hi : 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j) + 6 ≤ r + 14 * m + (7 + 2 * i) := by
                  have e1 : 6 * t * (4 * u + 4 + (8 * w + 2 * j + 4 * i) * G) =
                      4 * (6 * t * u) + 24 * t + (8 * w + 2 * j + 4 * i) * m := by
                    rw [Nat.mul_add, Nat.mul_add, hs_4u, hs_G]; omega
                  have e2 : 6 * t * (2 * v + 14 * G) = 12 * t * v + 14 * m := by
                    rw [Nat.mul_add, hs_v, hs_G 14]
                  rw [e1, e2] at hsc4; omega
                let k6 := (8 * w + 4 + 8 * j) * m - (2 * q + r + 2 * i * m + (2 * w + 1 + 2 * j + 2 * i))
                let b6 := 4 * q + (8 * w + 2 * j + 4 * i) * m + (4 * w + 4 * j) - (r + 8 * m + (7 + 2 * i))
                have hm6 : m % 6 = 0 := by
                  dsimp only [m]; rw [Nat.mul_assoc, Nat.mul_mod_right]
                have hk6_mod : k6 % 6 = 0 := by
                  have hm1 : (8 * w + 4 + 8 * j) * m % 6 = 0 := by
                    rw [Nat.mul_mod, hm6, Nat.mul_zero, Nat.zero_mod]
                  have hm2 : 2 * i * m % 6 = 0 := by
                    rw [Nat.mul_mod, hm6, Nat.mul_zero, Nat.zero_mod]
                  omega
                have hb6_mod : b6 % 6 = 0 := by
                  have hm1 : (8 * w + 2 * j + 4 * i) * m % 6 = 0 := by
                    rw [Nat.mul_mod, hm6, Nat.mul_zero, Nat.zero_mod]
                  have hm2 : 8 * m % 6 = 0 := by
                    rw [Nat.mul_mod, hm6, Nat.mul_zero, Nat.zero_mod]
                  omega
                let k := k6 / 6
                let b := b6 / 6
                have ⟨hk_lt, hb_lt, hbk_rel, hrem⟩ :=
                  wid14_21_arith m q r i j w k b hi_b hj_b hw_b hk_lo hk_hi hb_lo hb_hi (by omega) (by omega)
                apply hseg_mem (2 * i * m + 2 * k + 1) (4 * m + 2 * (j * m + b) + 1)
                  (by rcases hi_b with h | h <;> simp [h] <;> omega)
                  (by rcases hj_b with h | h <;> simp [h] <;> omega)
                rw [seq523_prefix_E_odd m (j * m + b) (by rcases hj_b with h | h <;> simp [h] <;> omega)]
                have hP_O : rangeSum (seq523 m) 0 (2 * i * m + 2 * k + 1) =
                    8 * m * (i * m + k) + 4 * k + 1 + 2 * i := by
                  rcases hi_b with h | h
                  · rw [h]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                    rw [seq523_prefix_O0_odd m k hk_lt]
                  · rw [h]; simp only [Nat.mul_one, Nat.one_mul]
                    rw [seq523_prefix_O1_odd m k hk_lt]
                rw [hP_O]
                have h16 : 16 * m * m = 8 * m * (2 * m) := by
                  calc 16 * m * m = 16 * (m * m) := Nat.mul_assoc 16 m m
                    _ = 8 * (2 * (m * m)) := by rw [← Nat.mul_assoc 8 2]
                    _ = 8 * (m * (2 * m)) := by rw [Nat.mul_left_comm 2 m m]
                    _ = 8 * m * (2 * m) := (Nat.mul_assoc 8 m (2 * m)).symm
                rw [h16]
                have hq_id : 2 * m + (j * m + b) + (1 - j) = (i * m + k) + q + w := by
                  rcases hi_b with h | h <;> rcases hj_b with h' | h' <;>
                    simp only [h, h', Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hbk_rel ⊢ <;> omega
                have h8_id : 8 * m * (2 * m) + 8 * m * (j * m + b) + 8 * m * (1 - j) =
                    8 * m * (i * m + k) + 8 * m * q + 8 * m * w := by
                  rw [← Nat.mul_add, ← Nat.mul_add, hq_id, Nat.mul_add, Nat.mul_add]
                omega

private theorem tileCovered523_sound (G t u v c3 c12 : Nat)
    (ht : 3 ≤ t) (hc12 : c12 % 2 = 1)
    (q r : Nat)
    (hq1 : 6 * t * u + 3 ≤ q) (hq2 : q + 3 < 6 * t * (u + 1)) (hqc : q % 3 = c3)
    (hr1 : 12 * t * v + 12 ≤ r) (hr2 : r + 12 < 12 * t * (v + 1)) (hrc : r % 12 = c12)
    (hcov : tileCovered523 G u v c3 c12 = true) :
    8 * (6 * G * t) * q + r ∈ allConsecSums (8 * (6 * G * t)) (seq523 (6 * G * t)) := by
  have call := fun (wid : Nat) (hwid : wid < 22) (hg : geom523 G u v wid = true) (hr : res523 c3 c12 wid = true) =>
    witness523_sound G t u v c3 c12 wid ht hc12 hwid q r hq1 hq2 hqc hr1 hr2 hrc hg hr
  unfold tileCovered523 at hcov
  -- Case split on the disjuncts in `tileCovered523`:
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with (hA | hM) | hR
  · -- `hasAll` (`wid ∈ 6..13`)
    rcases hA with ((((((h6 | h7) | h8) | h9) | h10) | h11) | h12) | h13
    · exact call 6 (by omega) h6 (by simp [res523, hc12])
    · exact call 7 (by omega) h7 (by simp [res523, hc12])
    · exact call 8 (by omega) h8 (by simp [res523, hc12])
    · exact call 9 (by omega) h9 (by simp [res523, hc12])
    · exact call 10 (by omega) h10 (by simp [res523, hc12])
    · exact call 11 (by omega) h11 (by simp [res523, hc12])
    · exact call 12 (by omega) h12 (by simp [res523, hc12])
    · exact call 13 (by omega) h13 (by simp [res523, hc12])
  · -- `hasM1` or `hasM3`
    by_cases hm1 : c12 % 4 = 1
    · simp only [hm1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hM
      rcases hM with h0 | h5
      · exact call 0 (by omega) h0 (by simp [res523, hm1])
      · exact call 5 (by omega) h5 (by simp [res523, hm1])
    · have hm3 : c12 % 4 = 3 := by omega
      have hne : (c12 % 4 == 1) = false := by simp [hm3]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hM
      rcases hM with ((h1 | h2) | h3) | h4
      · exact call 1 (by omega) h1 (by simp [res523, hm3])
      · exact call 2 (by omega) h2 (by simp [res523, hm3])
      · exact call 3 (by omega) h3 (by simp [res523, hm3])
      · exact call 4 (by omega) h4 (by simp [res523, hm3])
  · -- `hasR1`, `hasR3`, or `hasR5`
    have hcls : (4 * c3 + 5 * c12) % 6 = 1 ∨ (4 * c3 + 5 * c12) % 6 = 3 ∨ (4 * c3 + 5 * c12) % 6 = 5 := by omega
    rcases hcls with h1 | h3 | h5
    · rw [h1] at hR; simp only [Bool.or_eq_true] at hR
      rcases hR with h14 | h21
      · exact call 14 (by omega) h14 (by simp [res523]; omega)
      · exact call 21 (by omega) h21 (by simp [res523]; omega)
    · rw [h3] at hR; simp only [Bool.or_eq_true] at hR
      rcases hR with (h15 | h16) | h18
      · exact call 15 (by omega) h15 (by simp [res523]; omega)
      · exact call 16 (by omega) h16 (by simp [res523]; omega)
      · exact call 18 (by omega) h18 (by simp [res523]; omega)
    · rw [h5] at hR; simp only [Bool.or_eq_true] at hR
      rcases hR with (h17 | h19) | h20
      · exact call 17 (by omega) h17 (by simp [res523]; omega)
      · exact call 19 (by omega) h19 (by simp [res523]; omega)
      · exact call 20 (by omega) h20 (by simp [res523]; omega)

/-- Explicit `Nodup` list of certified odd sums of `seq523 (6 * G * t)` from all covered
    `(u, v, c3, c12)` tile-residue classes, with `(2t - 2) * (t - 2)` points per class! -/
private def oddList523 (G t : Nat) : List Nat :=
  let m := 6 * G * t
  (List.range (4 * G)).flatMap fun u =>
    (List.range (4 * G)).flatMap fun v =>
      (resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).flatMap fun p =>
        (List.range (2 * t - 2)).flatMap fun a =>
          (List.range (t - 2)).map fun b =>
            8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)

private theorem resPairs18_nodup : resPairs18.Nodup := by decide

private theorem resPairs18_spec (p : Nat × Nat) (hp : p ∈ resPairs18) :
    p.1 < 3 ∧ p.2 < 12 ∧ p.2 % 2 = 1 := by
  have hall : resPairs18.all (fun x => decide (x.1 < 3 ∧ x.2 < 12 ∧ x.2 % 2 = 1)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

/-- Complete lower-bound theorem for `oddList523 G t`: exact length `totalScore523 G * (2t - 2) * (t - 2)`,
    `Nodup`, all elements odd and present in `allConsecSums (8 * (6 * G * t)) (seq523 (6 * G * t))`. -/
theorem oddList523_spec (G t : Nat) (_hG : 1 ≤ G) (ht : 3 ≤ t) :
    let m := 6 * G * t
    (oddList523 G t).length = totalScore523 G * ((2 * t - 2) * (t - 2)) ∧
    (oddList523 G t).Nodup ∧
    (∀ s ∈ oddList523 G t, s % 2 = 1 ∧ s ∈ allConsecSums (8 * m) (seq523 m)) := by
  intro m
  -- 1. Length
  have hlen : (oddList523 G t).length = totalScore523 G * ((2 * t - 2) * (t - 2)) := by
    dsimp only [oddList523]
    have hinner : ∀ u v, ((resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).flatMap fun p =>
        (List.range (2 * t - 2)).flatMap fun a =>
          (List.range (t - 2)).map fun b =>
            8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)).length =
        tileScore523 G u v * ((2 * t - 2) * (t - 2)) := by
      intro u v
      rw [length_flatMap_const _ _ ((2 * t - 2) * (t - 2)) (fun _ _ => by
        rw [length_flatMap_const (List.range (2 * t - 2)) _ (t - 2) (fun _ _ => by simp),
          List.length_range])]
      rw [tileScore523_eq_filter_len]
    have hrow : ∀ u, ((List.range (4 * G)).flatMap fun v =>
        (resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).flatMap fun p =>
          (List.range (2 * t - 2)).flatMap fun a =>
            (List.range (t - 2)).map fun b =>
              8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)).length =
        sumTo (fun v => tileScore523 G u v) (4 * G) * ((2 * t - 2) * (t - 2)) := by
      intro u
      rw [List.length_flatMap, sum_map_range]
      have hext : sumTo (fun v => ((resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).flatMap fun p =>
          (List.range (2 * t - 2)).flatMap fun a =>
            (List.range (t - 2)).map fun b =>
              8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)).length) (4 * G) =
          sumTo (fun v => tileScore523 G u v * ((2 * t - 2) * (t - 2))) (4 * G) :=
        sumTo_ext _ _ (4 * G) (fun v _ => hinner u v)
      rw [hext]
      have hmul_sum : ∀ N (f : Nat → Nat) (c : Nat), sumTo (fun i => f i * c) N = sumTo f N * c := by
        intro N f c; induction N with
        | zero => simp [sumTo]
        | succ N ih => simp only [sumTo, ih, Nat.add_mul]
      exact hmul_sum (4 * G) (fun v => tileScore523 G u v) _
    rw [List.length_flatMap, sum_map_range]
    have hext : sumTo (fun u => ((List.range (4 * G)).flatMap fun v =>
        (resPairs18.filter (fun p => tileCovered523 G u v p.1 p.2)).flatMap fun p =>
          (List.range (2 * t - 2)).flatMap fun a =>
            (List.range (t - 2)).map fun b =>
              8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)).length) (4 * G) =
        sumTo (fun u => sumTo (fun v => tileScore523 G u v) (4 * G) * ((2 * t - 2) * (t - 2))) (4 * G) :=
      sumTo_ext _ _ (4 * G) (fun u _ => hrow u)
    rw [hext]
    have hmul_sum : ∀ N (f : Nat → Nat) (c : Nat), sumTo (fun i => f i * c) N = sumTo f N * c := by
      intro N f c; induction N with
      | zero => simp [sumTo]
      | succ N ih => simp only [sumTo, ih, Nat.add_mul]
    rw [hmul_sum]; rfl
  -- 2. Full 5-tuple injectivity (`(u, v, p, a, b) ↦ 8*m*q + r`)
  have hinj : ∀ u1 v1 p1 a1 b1 u2 v2 p2 a2 b2,
      u1 < 4 * G → v1 < 4 * G → p1 ∈ resPairs18 → a1 < 2 * t - 2 → b1 < t - 2 →
      u2 < 4 * G → v2 < 4 * G → p2 ∈ resPairs18 → a2 < 2 * t - 2 → b2 < t - 2 →
      8 * m * (6 * t * u1 + 3 + 3 * a1 + p1.1) + (12 * t * v1 + 12 + 12 * b1 + p1.2) =
      8 * m * (6 * t * u2 + 3 + 3 * a2 + p2.1) + (12 * t * v2 + 12 + 12 * b2 + p2.2) →
      u1 = u2 ∧ v1 = v2 ∧ p1 = p2 ∧ a1 = a2 ∧ b1 = b2 := by
    intro u1 v1 p1 a1 b1 u2 v2 p2 a2 b2 hu1 hv1 hp1 ha1 hb1 hu2 hv2 hp2 ha2 hb2 heq
    have sp1 := resPairs18_spec p1 hp1
    have sp2 := resPairs18_spec p2 hp2
    have h4G : 12 * t * (4 * G) = 8 * m := by
      dsimp only [m]
      calc 12 * t * (4 * G) = (12 * t * 4) * G := (Nat.mul_assoc _ _ _).symm
        _ = (8 * (6 * t)) * G := by congr 1; omega
        _ = 8 * (6 * t * G) := Nat.mul_assoc _ _ _
        _ = 8 * (6 * G * t) := by rw [Nat.mul_right_comm 6 t G]
    have hr1_lt : 12 * t * v1 + 12 + 12 * b1 + p1.2 < 8 * m := by
      have hv_le : 12 * t * (v1 + 1) ≤ 12 * t * (4 * G) := Nat.mul_le_mul_left (12 * t) (by omega)
      rw [Nat.mul_succ] at hv_le; omega
    have hr2_lt : 12 * t * v2 + 12 + 12 * b2 + p2.2 < 8 * m := by
      have hv_le : 12 * t * (v2 + 1) ≤ 12 * t * (4 * G) := Nat.mul_le_mul_left (12 * t) (by omega)
      rw [Nat.mul_succ] at hv_le; omega
    have heq' : (6 * t * u1 + 3 + 3 * a1 + p1.1) * (8 * m) + (12 * t * v1 + 12 + 12 * b1 + p1.2) =
        (6 * t * u2 + 3 + 3 * a2 + p2.1) * (8 * m) + (12 * t * v2 + 12 + 12 * b2 + p2.2) := by
      rw [Nat.mul_comm _ (8 * m), Nat.mul_comm _ (8 * m)]; exact heq
    have ⟨hq, hr⟩ := div_mod_unique hr1_lt hr2_lt heq'
    have hqu : u1 = u2 ∧ 3 + 3 * a1 + p1.1 = 3 + 3 * a2 + p2.1 := by
      have e : u1 * (6 * t) + (3 + 3 * a1 + p1.1) = u2 * (6 * t) + (3 + 3 * a2 + p2.1) := by
        rw [Nat.mul_comm u1 (6 * t), Nat.mul_comm u2 (6 * t)]; omega
      exact div_mod_unique (by omega) (by omega) e
    have hrv : v1 = v2 ∧ 12 + 12 * b1 + p1.2 = 12 + 12 * b2 + p2.2 := by
      have e : v1 * (12 * t) + (12 + 12 * b1 + p1.2) = v2 * (12 * t) + (12 + 12 * b2 + p2.2) := by
        rw [Nat.mul_comm v1 (12 * t), Nat.mul_comm v2 (12 * t)]; omega
      exact div_mod_unique (by omega) (by omega) e
    have hp_eq : p1 = p2 := by
      cases p1; cases p2; simp only [Prod.mk.injEq] at sp1 sp2 hqu hrv ⊢; omega
    exact ⟨hqu.1, hrv.1, hp_eq, by omega, by omega⟩
  have hnd : (oddList523 G t).Nodup := by
    dsimp only [oddList523]
    apply nodup_flatMap_disjoint _ _ List.nodup_range
    · intro u hu
      apply nodup_flatMap_disjoint _ _ List.nodup_range
      · intro v hv
        apply nodup_flatMap_disjoint _ _ (List.Nodup.sublist List.filter_sublist resPairs18_nodup)
        · intro p hp
          apply nodup_flatMap_disjoint _ _ List.nodup_range
          · intro a ha
            apply nodup_map_on _ _ List.nodup_range
            intro b1 hb1 b2 hb2 heq
            exact (hinj u v p a b1 u v p a b2
              (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp).1
              (List.mem_range.mp ha) (List.mem_range.mp hb1)
              (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp).1
              (List.mem_range.mp ha) (List.mem_range.mp hb2) heq).2.2.2.2
          · intro a1 ha1 a2 ha2 hne z hz1 hz2
            rw [List.mem_map] at hz1 hz2
            obtain ⟨b1, hb1, rfl⟩ := hz1; obtain ⟨b2, hb2, heq⟩ := hz2
            exact hne (hinj u v p a1 b1 u v p a2 b2
              (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp).1
              (List.mem_range.mp ha1) (List.mem_range.mp hb1)
              (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp).1
              (List.mem_range.mp ha2) (List.mem_range.mp hb2) heq.symm).2.2.2.1
        · intro p1 hp1 p2 hp2 hne z hz1 hz2
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz1 hz2
          obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hz1; obtain ⟨a2, ha2, b2, hb2, heq⟩ := hz2
          exact hne (hinj u v p1 a1 b1 u v p2 a2 b2
            (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp1).1 ha1 hb1
            (List.mem_range.mp hu) (List.mem_range.mp hv) (List.mem_filter.mp hp2).1 ha2 hb2
            heq.symm).2.2.1
      · intro v1 hv1 v2 hv2 hne z hz1 hz2
        simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hz1 hz2
        obtain ⟨p1, ⟨hp1, _⟩, a1, ha1, b1, hb1, rfl⟩ := hz1
        obtain ⟨p2, ⟨hp2, _⟩, a2, ha2, b2, hb2, heq⟩ := hz2
        exact hne (hinj u v1 p1 a1 b1 u v2 p2 a2 b2
          (List.mem_range.mp hu) (List.mem_range.mp hv1) hp1 ha1 hb1
          (List.mem_range.mp hu) (List.mem_range.mp hv2) hp2 ha2 hb2 heq.symm).2.1
    · intro u1 hu1 u2 hu2 hne z hz1 hz2
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hz1 hz2
      obtain ⟨v1, hv1, p1, ⟨hp1, _⟩, a1, ha1, b1, hb1, rfl⟩ := hz1
      obtain ⟨v2, hv2, p2, ⟨hp2, _⟩, a2, ha2, b2, hb2, heq⟩ := hz2
      exact hne (hinj u1 v1 p1 a1 b1 u2 v2 p2 a2 b2
        (List.mem_range.mp hu1) hv1 hp1 ha1 hb1
        (List.mem_range.mp hu2) hv2 hp2 ha2 hb2 heq.symm).1
  -- 3. Oddness + membership in `allConsecSums (8 * m) (seq523 m)`
  have hmem : ∀ s ∈ oddList523 G t, s % 2 = 1 ∧ s ∈ allConsecSums (8 * m) (seq523 m) := by
    intro s hs
    simp only [oddList523, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hs
    obtain ⟨u, hu, v, hv, p, ⟨hp, hcov⟩, a, ha, b, hb, rfl⟩ := hs
    have sp := resPairs18_spec p hp
    have hq_mod : (6 * t * u + 3 + 3 * a + p.1) % 3 = p.1 := by
      have h6 : 6 * t * u = 3 * (2 * t * u) := by
        calc 6 * t * u = (3 * 2) * t * u := rfl
          _ = 3 * (2 * t * u) := by rw [Nat.mul_assoc 3 2 t, Nat.mul_assoc 3 (2 * t) u]
      have : 6 * t * u + 3 + 3 * a = 3 * (2 * t * u + 1 + a) := by
        rw [Nat.mul_add, Nat.mul_add, h6]
      omega
    have hr_mod : (12 * t * v + 12 + 12 * b + p.2) % 12 = p.2 := by
      have h12 : 12 * t * v = 12 * (t * v) := Nat.mul_assoc 12 t v
      have : 12 * t * v + 12 + 12 * b = 12 * (t * v + 1 + b) := by
        rw [Nat.mul_add, Nat.mul_add, h12]
      omega
    have hodd : (8 * m * (6 * t * u + 3 + 3 * a + p.1) + (12 * t * v + 12 + 12 * b + p.2)) % 2 = 1 := by
      have h1 : 8 * m * (6 * t * u + 3 + 3 * a + p.1) % 2 = 0 := by
        have : 8 * m * (6 * t * u + 3 + 3 * a + p.1) = 2 * (4 * m * (6 * t * u + 3 + 3 * a + p.1)) := by
          calc 8 * m * (6 * t * u + 3 + 3 * a + p.1)
              = (2 * 4) * m * (6 * t * u + 3 + 3 * a + p.1) := rfl
            _ = 2 * (4 * m * (6 * t * u + 3 + 3 * a + p.1)) := by
              rw [Nat.mul_assoc 2 4 m, Nat.mul_assoc 2 (4 * m)]
        rw [this, Nat.mul_mod_right]
      have h2 : 12 * t * v % 2 = 0 := by
        have : 12 * t * v = 2 * (6 * t * v) := by
          calc 12 * t * v = (2 * 6) * t * v := rfl
            _ = 2 * (6 * t * v) := by rw [Nat.mul_assoc 2 6 t, Nat.mul_assoc 2 (6 * t) v]
        rw [this, Nat.mul_mod_right]
      omega
    refine ⟨hodd, ?_⟩
    have htu : 6 * t * (u + 1) = 6 * t * u + 6 * t := Nat.mul_succ _ _
    have htv : 12 * t * (v + 1) = 12 * t * v + 12 * t := Nat.mul_succ _ _
    exact tileCovered523_sound G t u v p.1 p.2 ht sp.2.2 _ _
      (by omega) (by omega) hq_mod (by omega) (by omega) hr_mod hcov
  exact ⟨hlen, hnd, hmem⟩

/-- **Theorem 4 (`seq523_lower_bound` — Scope `5:3` / `DESIGN`):**
    For EVERY `t ≥ 3`, letting `m = 72 * t` and `n = 8 * m = 576 * t`, the flat `523` permutation
    `seq523 m` satisfies:
      1. `IsPerm n (seq523 m)`,
      2. `FixedParityZero n (seq523 m)` (strictly `5:3`),
      3. `HasFlatMacroShape n 2 (seq523 m)` (flat macroscopic shape `p(t) = t/2 + O(1/n)`),
      4. `distinctSumCount n (seq523 m) ≥ 107304 * t² - 135288 * t`, equivalently
         `13824 * distinctSumCount n (seq523 m) + 3246912 * n ≥ 4471 * n²`
         (`S / n² ≥ 4471 / 13824 - 234.875 / n = 0.323423 - O(1/n)`),
         strictly exceeding the empirical `[0.277, 0.305]` macroscopic-shape `win16` baseline! -/
theorem seq523_lower_bound (t : Nat) (ht : 3 ≤ t) :
    let m := 72 * t
    let n := 576 * t
    IsPerm n (seq523 m) ∧
    FixedParityZero n (seq523 m) ∧
    HasFlatMacroShape n 2 (seq523 m) ∧
    13824 * distinctSumCount n (seq523 m) + 3246912 * n ≥ 4471 * n * n := by
  intro m n
  have h8m : 8 * m = n := by omega
  have hp : IsPerm n (seq523 m) := by rw [← h8m]; exact seq523_isPerm m
  have h53 : FixedParityZero n (seq523 m) := by rw [← h8m]; exact seq523_fixedParityZero m
  have hfl : HasFlatMacroShape n 2 (seq523 m) := by rw [← h8m]; exact seq523_hasFlatMacroShape m
  have ⟨he_len, he_nd, he_mem⟩ := evenList523_spec m (by omega)
  have hm_eq : 6 * 12 * t = m := by omega
  have ⟨ho_len, ho_nd, ho_mem⟩ := oddList523_spec 12 t (by omega) ht
  rw [totalScore523_12] at ho_len
  rw [hm_eq] at ho_mem
  let comb := evenList523 m ++ oddList523 12 t
  have hcomb_nd : comb.Nodup := by
    dsimp only [comb]
    rw [List.nodup_append]
    refine ⟨he_nd, ho_nd, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (he_mem a ha).1
    have h2 := (ho_mem a hb).1
    omega
  have hcomb_sub : ∀ s ∈ comb, s ∈ (allConsecSums n (seq523 m)).eraseDups := by
    intro s hs
    rw [List.mem_eraseDups, ← h8m]
    dsimp only [comb] at hs
    rw [List.mem_append] at hs
    rcases hs with h1 | h2
    · exact (he_mem s h1).2
    · exact (ho_mem s h2).2
  have hle := length_le_of_nodup_subset hcomb_nd hcomb_sub
  have hlen_c : comb.length = 12 * m * m + 22548 * ((2 * t - 2) * (t - 2)) := by
    dsimp only [comb]; rw [List.length_append, he_len, ho_len]
  have hS : 12 * m * m + 22548 * ((2 * t - 2) * (t - 2)) ≤ distinctSumCount n (seq523 m) := by
    unfold distinctSumCount; omega
  -- Exact arithmetic:
  -- `12 * m^2 = 12 * 5184 * t^2 = 62208 * t^2`
  -- `22548 * (2t - 2)(t - 2) = 22548 * (2t^2 - 6t + 4) = 45096 * t^2 - 135288 * t + 90192`
  -- Sum `≥ 107304 * t^2 - 135288 * t`
  -- Multiply by `13824`: `13824 * 107304 = 1483370496 = 4471 * 576^2 = 4471 * 331776`,
  -- and `13824 * 135288 * t = 3246912 * (576 * t) = 3246912 * n`!
  have hmm : 12 * m * m = 62208 * (t * t) := by
    dsimp only [m]
    calc 12 * (72 * t) * (72 * t)
        = (12 * 72) * t * (72 * t) := by rw [Nat.mul_assoc 12 72 t]
      _ = 864 * (t * (72 * t)) := Nat.mul_assoc _ _ _
      _ = 864 * (72 * (t * t)) := by rw [Nat.mul_left_comm t 72 t]
      _ = (864 * 72) * (t * t) := (Nat.mul_assoc 864 72 (t * t)).symm
      _ = 62208 * (t * t) := rfl
  have htt : (2 * t - 2) * (t - 2) + 6 * t = 2 * (t * t) + 4 := by
    have e1 : 2 * t - 2 = 2 * (t - 1) := by omega
    rw [e1, Nat.mul_assoc]
    have e2 : (t - 1) * (t - 2) + 3 * t = t * t + 2 := by
      have ea : t * t = ((t - 1) + 1) * ((t - 2) + 2) := by
        have h1 : t = (t - 1) + 1 := by omega
        have h2 : t = (t - 2) + 2 := by omega
        calc t * t = ((t - 1) + 1) * t := by rw [← h1]
          _ = ((t - 1) + 1) * ((t - 2) + 2) := by rw [← h2]
      rw [ea, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    omega
  have hnn : n * n = 331776 * (t * t) := by
    dsimp only [n]
    calc 576 * t * (576 * t)
        = 576 * (t * (576 * t)) := Nat.mul_assoc _ _ _
      _ = 576 * (576 * (t * t)) := by rw [Nat.mul_left_comm t 576 t]
      _ = (576 * 576) * (t * t) := (Nat.mul_assoc 576 576 (t * t)).symm
      _ = 331776 * (t * t) := rfl
  have hbd : 13824 * distinctSumCount n (seq523 m) + 3246912 * n ≥ 4471 * n * n := by
    have h4471 : 4471 * n * n = 4471 * (n * n) := Nat.mul_assoc 4471 n n
    rw [h4471, hnn, ← Nat.mul_assoc 4471 331776]
    have h1 : 22548 * ((2 * t - 2) * (t - 2)) + 22548 * (6 * t) = 22548 * (2 * (t * t) + 4) := by
      rw [← Nat.mul_add, htt]
    have h2 : 22548 * (2 * (t * t) + 4) = 45096 * (t * t) + 90192 := by
      rw [Nat.mul_add, ← Nat.mul_assoc 22548 2]
    have h3 : 13824 * (62208 * (t * t)) = 859963392 * (t * t) := by rw [← Nat.mul_assoc]
    have h4 : 13824 * (45096 * (t * t)) = 623407104 * (t * t) := by rw [← Nat.mul_assoc]
    have h5 : 13824 * (22548 * (6 * t)) = 3246912 * (576 * t) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h6 : 13824 * (12 * m * m + 22548 * ((2 * t - 2) * (t - 2))) ≤ 13824 * distinctSumCount n (seq523 m) :=
      Nat.mul_le_mul_left 13824 hS
    rw [Nat.mul_add, hmm] at h6
    omega
  exact ⟨hp, h53, hfl, hbd⟩

/-! ## Section 5: Master Simultaneous Flat-Shape Microscopic Span Theorem -/

private theorem base12_overlap_valid' : ValidPattern 12 base12_overlap_pi base12_overlap_e :=
  validPattern_of_check 12 base12_overlap_pi base12_overlap_e (by decide)

/-- Helper: weaken `HasFlatMacroShape n C1 π` to `HasFlatMacroShape n C2 π` when `C1 ≤ C2`. -/
theorem hasFlatMacroShape_mono (n C1 C2 : Nat) (hC : C1 ≤ C2) (π : Nat → Nat)
    (h : HasFlatMacroShape n C1 π) : HasFlatMacroShape n C2 π := by
  intro i hi
  have ⟨a, b⟩ := h i hi
  have hle : C1 * n ≤ C2 * n := Nat.mul_le_mul_right n hC
  omega

/-- **Theorem 5 (`flat_macro_shape_microscopic_span` — Master Theorem, Scope `ALL` / `5:3` / `MIN-ALL` / `MIN-5:3`):**
    For EVERY `k ≥ 3`, at the EXACT SAME length `n = 2 * 12^k`, there exist FOUR valid permutations
    `π_digit` (`digit_ov12`, `FixedParityZero`), `π_1swap` (`snakeOneSwap`), `π_snake` (`snakeSeq`,
    `FixedParityOne`), and `π_523` (`seq523`, `FixedParityZero`) of `{1, …, n}` such that:
      - **ALL FOUR share the EXACT SAME flat macroscopic shape** `HasFlatMacroShape n 24`
        (uniformly `|p(t) - t/2| ≤ 12/n → 0` on `[0, 1]`),
      - Yet their distinct consecutive sum counts span FOUR separated asymptotic regimes:
        1. `π_digit` (`5:3`): `S * 10000^k ≤ 4 * 803100^k + n * 10000^k` (`O(n^{1.765014}) → 0`),
        2. `π_1swap`: `9 * S ≤ 2 * n² + 36 * n + 54` (`≤ (2/9) n² + O(n) = 0.2222 n²`),
        3. `π_snake` (`5:3`): `n² + 2*n ≤ 4 * S ≤ n² + 6*n` (`= (1/4) n² + O(n) = 0.2500 n²`),
        4. `π_523` (`5:3`): `13824 * S + 3246912 * n ≥ 4471 * n²` (`≥ 0.323423 n² - O(n)`).
    In particular, fixing BOTH the flat macroscopic profile `p(t) = t/2` AND exact `5:3` parity
    (`FixedParityZero`) leaves a proved microscopic arithmetic span of `> 0.3234 n²`! -/
theorem flat_macro_shape_microscopic_span (k : Nat) (hk : 3 ≤ k) :
    let n := 2 * 12 ^ k
    let r := 2 * 12 ^ (k - 1)
    let t := 6 * 12 ^ (k - 3)
    let π_digit := minDigitSeq 12 k base12_overlap_pi base12_overlap_e
    let π_1swap := snakeOneSwap r
    let π_snake := snakeSeq (12 ^ k)
    let π_523   := seq523 (72 * t)
    -- All four are valid permutations of `{1, …, n}` with identical flat macroscopic shape `C = 24`:
    IsPerm n π_digit ∧ HasFlatMacroShape n 24 π_digit ∧ FixedParityZero n π_digit ∧
    IsPerm n π_1swap ∧ HasFlatMacroShape n 24 π_1swap ∧
    IsPerm n π_snake ∧ HasFlatMacroShape n 24 π_snake ∧
    IsPerm n π_523   ∧ HasFlatMacroShape n 24 π_523   ∧ FixedParityZero n π_523 ∧
    -- Four separated microscopic sum-count regimes at the exact same `n`:
    distinctSumCount n π_digit * 10000 ^ k ≤ 4 * 803100 ^ k + n * 10000 ^ k ∧
    9 * distinctSumCount n π_1swap ≤ 2 * n * n + 36 * n + 54 ∧
    (n * n + 2 * n ≤ 4 * distinctSumCount n π_snake ∧ 4 * distinctSumCount n π_snake ≤ n * n + 6 * n) ∧
    13824 * distinctSumCount n π_523 + 3246912 * n ≥ 4471 * n * n := by
  intro n r t π_digit π_1swap π_snake π_523
  -- Exact divisibility identities at `k ≥ 3`:
  have h12k1 : 12 ^ k = 12 * 12 ^ (k - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have h12k3 : 12 ^ k = 1728 * 12 ^ (k - 3) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.pow_add, Nat.mul_comm]
  have hn_r : n = 12 * r := by dsimp only [n, r]; omega
  have hn_t : n = 576 * t := by dsimp only [n, t]; omega
  have hr5 : 5 ≤ r := by
    dsimp only [r]
    have h12 : 12 ≤ 12 ^ (k - 1) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k - 1)
      rw [hd, Nat.pow_succ]
      have hpos := pow_pos_of_ge2 12 d (by omega)
      have : 1 * 12 ≤ 12 ^ d * 12 := Nat.mul_le_mul_right 12 hpos
      omega
    omega
  have ht3 : 3 ≤ t := by
    dsimp only [t]
    have hp := pow_pos_of_ge2 12 (k - 3) (by omega)
    omega
  -- 1. `π_digit` (`digit_ov12`)
  have ⟨hdp, hd53, _, _, hdbnd⟩ := base12_overlap_automaton_bound k (by omega)
  have hdfl : HasFlatMacroShape n 24 π_digit :=
    hasFlatMacroShape_mono n 13 24 (by omega) π_digit
      (minDigitSeq_hasFlatMacroShape 12 k (by omega) base12_overlap_pi base12_overlap_e base12_overlap_valid')
  -- 2. `π_1swap` (`snakeOneSwap r`)
  have ⟨_, h1p, h1fl3, _, h1bnd⟩ := snake_one_swap_drop r hr5
  have h1p' : IsPerm n π_1swap := by rw [hn_r]; exact h1p
  have h1fl : HasFlatMacroShape n 24 π_1swap :=
    hasFlatMacroShape_mono n 3 24 (by omega) π_1swap (by rw [hn_r]; exact h1fl3)
  have h1bnd' : 9 * distinctSumCount n π_1swap ≤ 2 * n * n + 36 * n + 54 := by
    rw [hn_r]; exact h1bnd
  -- 3. `π_snake` (`snakeSeq (12^k)`)
  have hsp : IsPerm n π_snake := snakeSeq_isPerm (12 ^ k)
  have hsfl : HasFlatMacroShape n 24 π_snake :=
    hasFlatMacroShape_mono n 1 24 (by omega) π_snake (snakeSeq_hasFlatMacroShape (12 ^ k))
  have ⟨hs_lo, hs_hi⟩ := snakeSeq_exact_sandwich (12 ^ k)
  have hs_sand : n * n + 2 * n ≤ 4 * distinctSumCount n π_snake ∧
      4 * distinctSumCount n π_snake ≤ n * n + 6 * n := by
    have e1 : n * n = 4 * (12 ^ k * 12 ^ k) := by
      dsimp only [n]
      calc 2 * 12 ^ k * (2 * 12 ^ k) = 2 * (12 ^ k * (2 * 12 ^ k)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (12 ^ k * 12 ^ k)) := by rw [Nat.mul_left_comm (12 ^ k) 2]
        _ = 4 * (12 ^ k * 12 ^ k) := by rw [← Nat.mul_assoc]
    have e2 : 12 ^ k * (12 ^ k + 1) = 12 ^ k * 12 ^ k + 12 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    rw [e2] at hs_lo
    dsimp only [n, π_snake] at e1 ⊢
    omega
  -- 4. `π_523` (`seq523 (72 * t)`)
  have ⟨h5p, h553, h5fl2, h5bnd⟩ := seq523_lower_bound t ht3
  have h5p' : IsPerm n π_523 := by rw [hn_t]; exact h5p
  have h553' : FixedParityZero n π_523 := by rw [hn_t]; exact h553
  have h5fl : HasFlatMacroShape n 24 π_523 :=
    hasFlatMacroShape_mono n 2 24 (by omega) π_523 (by rw [hn_t]; exact h5fl2)
  have h5bnd' : 13824 * distinctSumCount n π_523 + 3246912 * n ≥ 4471 * n * n := by
    rw [hn_t]; exact h5bnd
  exact ⟨hdp, hdfl, hd53, h1p', h1fl, hsp, hsfl, h5p', h5fl, h553', hdbnd, h1bnd', hs_sand, h5bnd'⟩

/-! ## Axiom Audit -/

#print axioms sameWindowMultiset_prefSum_boundary
#print axioms sameWindowMultiset_prefSum_close
#print axioms sameParityWindowMultiset_prefParity
#print axioms minDigitSeq_hasFlatMacroShape
#print axioms sameWindowMultiset_microscopic_gap
#print axioms snakeOneSwap_odd_fixedParityOne
#print axioms snake_one_swap_drop
#print axioms seq523_lower_bound
#print axioms flat_macro_shape_microscopic_span

end E34ShapeBlindness

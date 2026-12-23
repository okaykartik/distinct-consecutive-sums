import OEUpper
import TwoAxisAndAffineViews

/-!
# Compressed-Drift Same-Length Anti-Sidon Theorem & Compressed Costas Ceiling (Erdős #34 & `2v + 1`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34TwoAxis.sameLenCount` (`E(π)`), and `E34TwoAxis.affineDistinctCount` (`S_{A,B}(π)`)
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

## Mathematical Summary (`CNT-43`, `METH-120`)

For any integer sequence `y_0, …, y_n ∈ [0, K]` (or any permutation `π ∈ S_n` of `{1, …, n}` with
prefix-sum drift `δ_k = P_k - k(n+1)/2` confined to an interval of width `K = H/2`, i.e.,
`z_k = 2 P_k - k(n+1) - z_0 ∈ [0, H]`), let `E` be the total number of distinct same-length
differences (`sameLenCount n π` for permutations, affine-invariant across every view `A v + B`
with `A > 0`, and bounding `S_{A,B}(π) ≤ E(π)` for `#34`, `2v + 1`, `3v + 1`, `4v + 3`, `6v + 1`, …).

With ZERO parity assumptions, ZERO lane assumptions, and ZERO pair-sum assumptions, two elementary
exact integer inequalities pinch the drift variance `V_z = (n+1) ∑ z_k² - (∑ z_k)²`:

1. **Step 1 (Cyclic Window Variance Lower Bound):**
   Summing `(s_t - s_r)²` over all `n + 1` cyclic index windows of length `L` and applying the exact
   step-2 sum-of-squares bound `3 ∑ x² ≥ D³ - D` + weighted cubic Jensen across all lengths
   `1 ≤ ℓ < L` forces:
     `(n + 1) · M_L³ ≤ 3 · L² · W_L² · V_z + (n + 1) · W_L³ · n`,
   asymptotically `Var(y) ≥ (1/24) n²` whenever `E = (1/2 - o(1)) n²`.

2. **Step 2 (Fejér Convolution + Exact Discrete Legendre-`P_2` Bound):**
   Convolving `z_k ∈ [0, H]` with a box of even width `W_z` gives `B = H + W_z` bin counts `c_w`
   satisfying the exact zero-error discrete Legendre-`P_2` Cauchy–Schwarz inequality:
     `4 B⁵ (n + 1)² S₂ ≥ 4 B⁴ W_z² (n + 1)⁴ + 5 W_z² · max(0, 12 V_z - (B² - W_z²)(n + 1)²)²`,
   while same-length multiplicity capping gives the exact upper bound:
     `S₂ ≤ n · W_z² + 2 W_z · C_same + (n + 1) W_z`.

Combining Steps 1 and 2 gives a contradiction for every `α = K/n = H/(2n) < α_* = 0.5983…`
(the unique root of `1 + 180(1/(24 α²) - 1/12)² = 2 α`).

## Exported Theorems (`E34CompressedDrift`)
- `sum_sq_distinct_step2` & `sum_sq_distinct_step1`: exact `3 ∑ x² ≥ |L|³ - |L|` (`12 ∑ y² ≥ |L|³ - |L|`).
- `step1_cyclic_variance_lower`: exact finite-`n` cyclic-window variance lower bound.
- `step2_fejer_legendre_lower`: exact zero-error finite-`B` Legendre-`P_2` lower bound on `S₂`.
- `step2_fejer_sameLen_upper_even` & `step2_fejer_sameLen_upper_parity`: exact upper bounds on `S₂`.
- `minimal_drift_sameLen_ceiling` & `minimal_drift_all_affine_ceiling`:
  for ALL `n ≥ 800`, ANY `IsPerm n π` with drift diameter `H ≤ n` (`K ≤ n/2` in `#34`,
  `≤ n` in `2v + 1`), and EVERY affine view `A > 0, B`:
    `500 · affineDistinctCount A B n π ≤ 500 · sameLenCount n π ≤ 249 n² + 250 n`.
- `drift_59_all_affine_ceiling`:
  for ALL `n ≥ 100000`, ANY `IsPerm n π` with `100 · H ≤ 118 · n` (`K ≤ 0.59 n`), and EVERY `A > 0, B`:
    `1000000 · affineDistinctCount A B n π ≤ 1000000 · sameLenCount n π ≤ 499999 n² + 500000 n`.
- `compressed_costas_half_ceiling` & `compressed_costas_59_ceiling`:
  for ANY integer sequence `y : Nat → Int` with `0 ≤ y k ≤ K` (no permutation assumption at all!),
  `2 K ≤ n` (`n ≥ 800`) forces `E(y) ≤ 0.498 n² + 0.5 n`, and `100 K ≤ 59 n` (`n ≥ 100000`) forces
  `E(y) ≤ 0.499999 n² + 0.5 n`.
-/

set_option autoImplicit false

namespace E34CompressedDrift

open E34OE
open E34TwoAxis

/-! ## Section 1: Exact `Int` Finite Sums, Closed Forms, Cauchy–Schwarz, & Cubic Jensen -/

/-- `∑_{k < m} f k` in `Int`. -/
def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumI m f + f m

/-- `∑_{k < m} f k` in `Nat`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumN m f + f m

theorem sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  have e : a ^ 2 = a * a := by grind
  rw [e]
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have hneg : (-a) * (-a) = a * a := by grind
    omega

theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : a * a ≤ b * b := Int.mul_le_mul hab hab ha (by omega)
  have e1 : a ^ 2 = a * a := by grind
  have e2 : b ^ 2 = b * b := by grind
  omega

theorem cube_le_cube_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have h2 := sq_le_sq_of_nonneg ha hab
  have h2nn : 0 ≤ a ^ 2 := sq_nonneg a
  have h3 : a ^ 2 * a ≤ b ^ 2 * b := Int.mul_le_mul h2 hab ha (by omega)
  have e1 : a ^ 3 = a ^ 2 * a := by grind
  have e2 : b ^ 3 = b ^ 2 * b := by grind
  omega

theorem nat_even_or_odd (k : Nat) : (∃ m, k = 2 * m) ∨ (∃ m, k = 2 * m + 1) := by
  by_cases h : k % 2 = 0
  · exact Or.inl ⟨k / 2, by omega⟩
  · exact Or.inr ⟨k / 2, by omega⟩

theorem sumN_const_one (m : Nat) : sumN m (fun _ => 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumN, ih]

theorem nodup_map_of_inj {α β : Type} (f : α → β) (L : List α) (hnd : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun u hu v hv => hinj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv))⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfeq⟩ := hm
    have heq := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hfeq.symm
    exact hnd.1 (heq ▸ hb)

theorem two_mul_half_tri (L : Nat) (hL : 2 ≤ L) :
    2 * ((L * (L - 1) / 2 : Nat) : Int) = (L : Int) * ((L : Int) - 1) := by
  have hev : 2 ∣ L * (L - 1) := by
    rcases nat_even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (L - 1), by rw [hk]; grind⟩
    · exact ⟨L * k, by have h1 : L - 1 = 2 * k := (by omega); rw [h1]; grind⟩
  have hd : 2 * (L * (L - 1) / 2) = L * (L - 1) := Nat.mul_div_cancel' hev
  have hL1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  have hc : ((L * (L - 1) : Nat) : Int) = (L : Int) * ((L : Int) - 1) := by
    rw [Int.natCast_mul, hL1]
  omega

theorem six_mul_sixth_triple (L : Nat) (hL : 2 ≤ L) :
    6 * ((((L - 1) * L * (L - 2) / 6 : Nat) : Int)) =
      (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := by
  have hd6 : 6 ∣ (L - 1) * L * (L - 2) := by
    have hm2 : (L - 1) * L * (L - 2) % 2 = 0 := by
      rcases nat_even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
      · have : (L - 1) * L * (L - 2) = 2 * ((L - 1) * k * (L - 2)) := by rw [hk]; grind
        omega
      · have h1 : L - 1 = 2 * k := by omega
        have : (L - 1) * L * (L - 2) = 2 * (k * L * (L - 2)) := by rw [h1]; grind
        omega
    have hm3 : (L - 1) * L * (L - 2) % 3 = 0 := by
      have hmod : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · obtain ⟨q, hq⟩ : ∃ q, L = 3 * q := ⟨L / 3, by omega⟩
        have : (L - 1) * L * (L - 2) = 3 * ((L - 1) * q * (L - 2)) := by
          rw [hq]; grind
        omega
      · obtain ⟨q, hq⟩ : ∃ q, L - 1 = 3 * q := ⟨(L - 1) / 3, by omega⟩
        have : (L - 1) * L * (L - 2) = 3 * (q * L * (L - 2)) := by
          rw [hq]; grind
        omega
      · obtain ⟨q, hq⟩ : ∃ q, L - 2 = 3 * q := ⟨(L - 2) / 3, by omega⟩
        have : (L - 1) * L * (L - 2) = 3 * ((L - 1) * L * q) := by
          rw [hq]; grind
        omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hd : 6 * ((L - 1) * L * (L - 2) / 6) = (L - 1) * L * (L - 2) := Nat.mul_div_cancel' hd6
  have hL1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  have hL2 : ((L - 2 : Nat) : Int) = (L : Int) - 2 := by omega
  have hc : (((L - 1) * L * (L - 2) : Nat) : Int) = (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := by
    rw [Int.natCast_mul, Int.natCast_mul, hL1, hL2]; grind
  omega

theorem sumI_zero (f : Nat → Int) : sumI 0 f = 0 := rfl
theorem sumI_succ (m : Nat) (f : Nat → Int) : sumI (m + 1) f = sumI m f + f m := rfl

theorem sumI_congr (m : Nat) (f g : Nat → Int) (h : ∀ k, k < m → f k = g k) :
    sumI m f = sumI m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumI]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumI_add (m : Nat) (f g : Nat → Int) :
    sumI m (fun k => f k + g k) = sumI m f + sumI m g := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih]; omega

theorem sumI_sub (m : Nat) (f g : Nat → Int) :
    sumI m (fun k => f k - g k) = sumI m f - sumI m g := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih]; omega

theorem sumI_mul_left (c : Int) (m : Nat) (f : Nat → Int) :
    sumI m (fun k => c * f k) = c * sumI m f := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih, Int.mul_add]

theorem sumI_mul_right (c : Int) (m : Nat) (f : Nat → Int) :
    sumI m (fun k => f k * c) = sumI m f * c := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih, Int.add_mul]

theorem sumI_const (m : Nat) (c : Int) : sumI m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumI_nonneg (m : Nat) (f : Nat → Int) (h : ∀ k, k < m → 0 ≤ f k) :
    0 ≤ sumI m f := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    omega

theorem sumI_le (m : Nat) (f g : Nat → Int) (h : ∀ k, k < m → f k ≤ g k) :
    sumI m f ≤ sumI m g := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    omega

theorem sumI_swap (a b : Nat) (f : Nat → Nat → Int) :
    sumI a (fun i => sumI b (fun j => f i j)) = sumI b (fun j => sumI a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumI]
    symm
    have h0 : sumI b (fun _ => (0 : Int)) = 0 := by rw [sumI_const]; simp
    exact h0
  | succ a ih =>
    simp only [sumI, ih]
    rw [← sumI_add]

theorem sumI_split (a b : Nat) (f : Nat → Int) :
    sumI (a + b) f = sumI a f + sumI b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumI]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, sumI, sumI, ih]
    omega

theorem sumI_split_eq {m a b : Nat} (h : m = a + b) (f : Nat → Int) :
    sumI m f = sumI a f + sumI b (fun i => f (a + i)) := by
  subst h; exact sumI_split a b f

theorem sumI_parity_half (m : Nat) (d : Int) :
    sumI (2 * m) (fun r => if (((r + 1 : Nat) : Int) - d) % 2 = 0 then (1 : Int) else 0) = (m : Int) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [e, sumI_succ, sumI_succ, ih]
    have hd_cases : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hd_cases with hd0 | hd1
    · have h1 : ¬ ((((2 * m + 1 : Nat) : Int) - d) % 2 = 0) := by omega
      have h2 : ((((2 * m + 1 + 1 : Nat) : Int) - d) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · have h1 : ((((2 * m + 1 : Nat) : Int) - d) % 2 = 0) := by omega
      have h2 : ¬ ((((2 * m + 1 + 1 : Nat) : Int) - d) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]; omega

theorem sumI_of_nat (m : Nat) (f : Nat → Nat) :
    (sumN m f : Int) = sumI m (fun k => (f k : Int)) := by
  induction m with
  | zero => simp [sumN, sumI]
  | succ m ih => simp only [sumN, sumI, ← ih]; omega

theorem sumN_congr (m : Nat) (f g : Nat → Nat) (h : ∀ k, k < m → f k = g k) :
    sumN m f = sumN m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumN_add (m : Nat) (f g : Nat → Nat) :
    sumN m (fun k => f k + g k) = sumN m f + sumN m g := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => simp only [sumN, ih]; omega

theorem sumN_le (m : Nat) (f g : Nat → Nat) (h : ∀ k, k < m → f k ≤ g k) :
    sumN m f ≤ sumN m g := by
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    simp only [sumN]; omega

theorem sumI_indicator_eq (m j : Nat) (hj : j < m) (c : Int) :
    sumI m (fun k => if k = j then c else 0) = c := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumI]
    by_cases hjm : j = m
    · subst hjm
      have hz : sumI j (fun k => if k = j then c else 0) = 0 := by
        rw [sumI_congr j _ (fun _ => 0) (fun k hk => by simp [Nat.ne_of_lt hk]), sumI_const]; simp
      simp [hz]
    · have hj' : j < m := by omega
      have hne : m ≠ j := fun h => hjm h.symm
      simp [hne, ih hj']

/-- Cyclic shift invariance of `sumI m`: shifting index by `r` mod `m` preserves the sum. -/
theorem sumI_cyclic_shift (m r : Nat) (hm : 0 < m) (f : Nat → Int) :
    sumI m (fun a => f ((a + r) % m)) = sumI m f := by
  have hr : r % m < m := Nat.mod_lt r hm
  let s := r % m
  have h1 : sumI m (fun a => f ((a + r) % m)) = sumI m (fun a => f ((a + s) % m)) :=
    sumI_congr m _ _ (fun a _ => by
      have : (a + r) % m = (a + s) % m := by
        dsimp [s]; rw [Nat.add_mod a r m, Nat.add_mod a (r % m) m, Nat.mod_mod]
      rw [this])
  rw [h1]
  have hsplit1 : m = (m - s) + s := by omega
  have hsplit2 : m = s + (m - s) := by omega
  rw [sumI_split_eq hsplit1]
  have hA : sumI (m - s) (fun a => f ((a + s) % m)) = sumI (m - s) (fun a => f (s + a)) :=
    sumI_congr (m - s) _ _ (fun a ha => by
      have : (a + s) % m = s + a := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this])
  have hB : sumI s (fun i => f (((m - s + i) + s) % m)) = sumI s f :=
    sumI_congr s _ _ (fun i hi => by
      have : ((m - s + i) + s) % m = i := by
        have e : (m - s + i) + s = m + i := by omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this])
  rw [hA, hB, sumI_split_eq hsplit2]
  omega

/-- Exact closed forms for sums of powers `k^1, k^2, k^3, k^4` on `k < m`. -/
theorem sumI_linear (m : Nat) :
    2 * sumI m (fun k => (k : Int)) = (m : Int) * ((m : Int) - 1) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, Int.mul_add]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [ih, hm]; grind

theorem sumI_sq (m : Nat) :
    6 * sumI m (fun k => (k : Int) ^ 2) = (m : Int) * ((m : Int) - 1) * (2 * (m : Int) - 1) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, Int.mul_add]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [ih, hm]; grind

theorem sumI_cube (m : Nat) :
    4 * sumI m (fun k => (k : Int) ^ 3) = (m : Int) ^ 2 * ((m : Int) - 1) ^ 2 := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, Int.mul_add]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [ih, hm]; grind

theorem sumI_fourth (m : Nat) :
    30 * sumI m (fun k => (k : Int) ^ 4) =
      (m : Int) * ((m : Int) - 1) * (2 * (m : Int) - 1) * (3 * (m : Int) ^ 2 - 3 * (m : Int) - 1) := by
  induction m with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, Int.mul_add]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [ih, hm]; grind

theorem sumI_centered_sq (B : Nat) :
    3 * sumI B (fun w => (2 * (w : Int) - ((B : Int) - 1)) ^ 2) =
      (B : Int) * ((B : Int) ^ 2 - 1) := by
  have h1 : sumI B (fun w => (2 * (w : Int) - ((B : Int) - 1)) ^ 2) =
      sumI B (fun w => 4 * (w : Int) ^ 2 - 4 * ((B : Int) - 1) * (w : Int) + ((B : Int) - 1) ^ 2) :=
    sumI_congr B _ _ (fun w _ => by grind)
  rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const]
  have hs1 := sumI_linear B
  have hs2 := sumI_sq B
  grind

theorem sumI_centered_fourth (B : Nat) :
    15 * sumI B (fun w => (2 * (w : Int) - ((B : Int) - 1)) ^ 4) =
      (B : Int) * ((B : Int) ^ 2 - 1) * (3 * (B : Int) ^ 2 - 7) := by
  have h1 : sumI B (fun w => (2 * (w : Int) - ((B : Int) - 1)) ^ 4) =
      sumI B (fun w =>
        16 * (w : Int) ^ 4 - 32 * ((B : Int) - 1) * (w : Int) ^ 3 +
        24 * ((B : Int) - 1) ^ 2 * (w : Int) ^ 2 - 8 * ((B : Int) - 1) ^ 3 * (w : Int) +
        ((B : Int) - 1) ^ 4) :=
    sumI_congr B _ _ (fun w _ => by grind)
  rw [h1, sumI_add, sumI_sub, sumI_add, sumI_sub,
      sumI_mul_left, sumI_mul_left, sumI_mul_left, sumI_mul_left, sumI_const]
  have hs1 := sumI_linear B
  have hs2 := sumI_sq B
  have hs3 := sumI_cube B
  have hs4 := sumI_fourth B
  grind

/-- Exact discrete Legendre-`P_2` vector `q_w = 3(2w - (B - 1))² - (B² - 1)` on `{0, …, B - 1}`. -/
def legQ (B : Nat) (w : Nat) : Int :=
  3 * (2 * (w : Int) - ((B : Int) - 1)) ^ 2 - ((B : Int) ^ 2 - 1)

theorem sumI_legQ_zero (B : Nat) : sumI B (legQ B) = 0 := by
  unfold legQ
  rw [sumI_sub, sumI_mul_left, sumI_const, sumI_centered_sq]
  grind

theorem sumI_legQ_sq (B : Nat) :
    5 * sumI B (fun w => (legQ B w) ^ 2) =
      4 * (B : Int) * ((B : Int) ^ 2 - 1) * ((B : Int) ^ 2 - 4) := by
  have h1 : sumI B (fun w => (legQ B w) ^ 2) =
      sumI B (fun w =>
        9 * (2 * (w : Int) - ((B : Int) - 1)) ^ 4 -
        6 * ((B : Int) ^ 2 - 1) * (2 * (w : Int) - ((B : Int) - 1)) ^ 2 +
        ((B : Int) ^ 2 - 1) ^ 2) :=
    sumI_congr B _ _ (fun w _ => by unfold legQ; grind)
  rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const]
  have h2 := sumI_centered_sq B
  have h4 := sumI_centered_fourth B
  grind

/-- Exact Cauchy–Schwarz inequality in `Int`. -/
theorem cauchy_schwarz_int (m : Nat) (a b : Nat → Int) :
    (sumI m (fun i => a i * b i)) ^ 2 ≤
      sumI m (fun i => (a i) ^ 2) * sumI m (fun i => (b i) ^ 2) := by
  have hnn : 0 ≤ sumI m (fun i => sumI m (fun j => (a i * b j - a j * b i) ^ 2)) :=
    sumI_nonneg m _ (fun i _ => sumI_nonneg m _ (fun j _ => sq_nonneg _))
  have hexp : sumI m (fun i => sumI m (fun j => (a i * b j - a j * b i) ^ 2)) =
      2 * (sumI m (fun i => (a i) ^ 2) * sumI m (fun j => (b j) ^ 2) -
           (sumI m (fun i => a i * b i)) ^ 2) := by
    have hinner : ∀ i, sumI m (fun j => (a i * b j - a j * b i) ^ 2) =
        (a i) ^ 2 * sumI m (fun j => (b j) ^ 2) -
        2 * (a i * b i) * sumI m (fun j => a j * b j) +
        (b i) ^ 2 * sumI m (fun j => (a j) ^ 2) := by
      intro i
      have he : sumI m (fun j => (a i * b j - a j * b i) ^ 2) =
          sumI m (fun j => (a i) ^ 2 * (b j) ^ 2 - (2 * (a i * b i)) * (a j * b j) +
                           (b i) ^ 2 * (a j) ^ 2) :=
        sumI_congr m _ _ (fun j _ => by grind)
      rw [he, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_mul_left]
    rw [sumI_congr m _ _ (fun i _ => hinner i), sumI_add, sumI_sub,
        sumI_mul_right, sumI_mul_right, sumI_mul_right]
    have hmul : sumI m (fun i => 2 * (a i * b i)) = 2 * sumI m (fun i => a i * b i) :=
      sumI_mul_left 2 m (fun i => a i * b i)
    rw [hmul]; grind
  omega

/-- Exact weighted cubic Jensen inequality in `Int`:
    `(∑ w_i x_i)³ ≤ (∑ w_i)² · (∑ w_i x_i³)` for all `w_i ≥ 0`, `x_i ≥ 0`. -/
theorem weighted_cubic_jensen (m : Nat) (w x : Nat → Int)
    (hw : ∀ i, i < m → 0 ≤ w i) (hx : ∀ i, i < m → 0 ≤ x i) :
    (sumI m (fun i => w i * x i)) ^ 3 ≤
      (sumI m w) ^ 2 * sumI m (fun i => w i * (x i) ^ 3) := by
  let W := sumI m w
  let S := sumI m (fun i => w i * x i)
  have hW : 0 ≤ W := sumI_nonneg m w hw
  have hS : 0 ≤ S := sumI_nonneg m _ (fun i hi => Int.mul_nonneg (hw i hi) (hx i hi))
  by_cases hW0 : W = 0
  · have hS0 : S = 0 := by
      have hwi0 : ∀ i, i < m → w i = 0 := by
        intro i hi
        have hle : w i ≤ sumI m w := by
          have hsub : sumI m (fun k => if k = i then w i else 0) ≤ sumI m w :=
            sumI_le m _ _ (fun k hk => by
              by_cases hki : k = i
              · subst hki; simp
              · simp [hki]; exact hw k hk)
          rw [sumI_indicator_eq m i hi] at hsub; exact hsub
        have := hw i hi; omega
      change sumI m (fun i => w i * x i) = 0
      rw [sumI_congr m _ (fun _ => 0) (fun i hi => by rw [hwi0 i hi]; simp), sumI_const]; simp
    change S ^ 3 ≤ W ^ 2 * _
    rw [hS0, hW0]; simp
  · have hWpos : 0 < W := by omega
    have hpt : ∀ i, i < m →
        0 ≤ w i * ((W * x i) ^ 3 - S ^ 3 - 3 * S ^ 2 * (W * x i - S)) := by
      intro i hi
      have hfac : (W * x i) ^ 3 - S ^ 3 - 3 * S ^ 2 * (W * x i - S) =
          (W * x i - S) ^ 2 * (W * x i + 2 * S) := by grind
      rw [hfac]
      have hlin : 0 ≤ W * x i + 2 * S := by
        have := Int.mul_nonneg hW (hx i hi); omega
      exact Int.mul_nonneg (hw i hi) (Int.mul_nonneg (sq_nonneg _) hlin)
    have hsum := sumI_nonneg m _ hpt
    have hexp : sumI m (fun i => w i * ((W * x i) ^ 3 - S ^ 3 - 3 * S ^ 2 * (W * x i - S))) =
        W ^ 3 * sumI m (fun i => w i * (x i) ^ 3) - W * S ^ 3 := by
      have h1 : sumI m (fun i => w i * ((W * x i) ^ 3 - S ^ 3 - 3 * S ^ 2 * (W * x i - S))) =
          sumI m (fun i => W ^ 3 * (w i * (x i) ^ 3) - (3 * S ^ 2 * W) * (w i * x i) +
                           (2 * S ^ 3) * w i) :=
        sumI_congr m _ _ (fun i _ => by grind)
      rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_mul_left]
      change W ^ 3 * sumI m (fun i => w i * (x i) ^ 3) - 3 * S ^ 2 * W * S + 2 * S ^ 3 * W = _
      grind
    rw [hexp] at hsum
    have hmul : W * S ^ 3 ≤ W * (W ^ 2 * sumI m (fun i => w i * (x i) ^ 3)) := by grind
    exact Int.le_of_mul_le_mul_left hmul hWpos

/-! ## Section 2: Exact Sum-of-Squares Lower Bound for Same-Parity Distinct Integers -/

/-- Sum of squares of a list of integers. -/
def listSumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x ^ 2 + listSumSqInt xs

theorem listSumSqInt_append (L1 L2 : List Int) :
    listSumSqInt (L1 ++ L2) = listSumSqInt L1 + listSumSqInt L2 := by
  induction L1 with
  | nil => simp [listSumSqInt]
  | cons x xs ih => simp only [List.cons_append, listSumSqInt, ih]; omega

theorem listSumSqInt_nonneg : ∀ (L : List Int), 0 ≤ listSumSqInt L
  | [] => Int.le_refl 0
  | x :: xs => by
    simp only [listSumSqInt]
    have h1 := sq_nonneg x
    have h2 := listSumSqInt_nonneg xs
    omega

/-- Extract an element of maximum absolute value from a non-empty list of integers. -/
theorem list_extract_max_abs :
    ∀ (L : List Int), L ≠ [] →
      ∃ m L1 L2, L = L1 ++ m :: L2 ∧ ∀ x ∈ L, x.natAbs ≤ m.natAbs
  | [], h => absurd rfl h
  | [x], _ => ⟨x, [], [], rfl, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
    obtain ⟨m, L1, L2, heq, hmax⟩ := list_extract_max_abs (y :: rest) (by simp)
    by_cases hxm : m.natAbs ≤ x.natAbs
    · refine ⟨x, [], y :: rest, rfl, fun z hz => ?_⟩
      simp at hz
      rcases hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax z (by simp [hz])) hxm
    · refine ⟨m, x :: L1, L2, by simp [heq], fun z hz => ?_⟩
      simp at hz
      rcases hz with rfl | hz
      · omega
      · exact hmax z (by simp [hz])

/-- Same-parity pigeonhole: a `Nodup` list of integers all congruent mod 2 to `m0` with
    `|x| ≤ |m0|` has length at most `|m0| + 1`. -/
theorem step2_card_bound (L : List Int) (m0 : Int) (hnd : L.Nodup)
    (hpar : ∀ x ∈ L, (x - m0) % 2 = 0) (hb : ∀ x ∈ L, x.natAbs ≤ m0.natAbs) :
    L.length ≤ m0.natAbs + 1 := by
  let M : Nat := m0.natAbs
  let f : Int → Nat := fun x => ((x + (M : Int)) / 2).toNat
  have hf_rec : ∀ x ∈ L, 2 * ((f x : Int)) = x + (M : Int) ∧ f x < M + 1 := by
    intro x hx
    have hpx := hpar x hx
    have hbx := hb x hx
    have hpm : (m0 - (M : Int)) % 2 = 0 := by
      have : m0 = (M : Int) ∨ m0 = -(M : Int) := by dsimp [M]; omega
      rcases this with h | h <;> rw [h] <;> omega
    have hpe : (x + (M : Int)) % 2 = 0 := by omega
    have hnn : 0 ≤ x + (M : Int) := by dsimp [M] at hbx ⊢; omega
    have hhi : x + (M : Int) ≤ 2 * (M : Int) := by dsimp [M] at hbx ⊢; omega
    have hdiv : 2 * ((x + (M : Int)) / 2) = x + (M : Int) := by omega
    have hcast : ((f x : Int)) = (x + (M : Int)) / 2 := by dsimp [f]; omega
    constructor <;> omega
  have hnd_map : (L.map f).Nodup :=
    nodup_map_of_inj f L hnd (fun a ha b hb' heq => by
      have ha1 := (hf_rec a ha).1
      have hb1 := (hf_rec b hb').1
      omega)
  have hsub : ∀ v ∈ L.map f, v ∈ List.range (M + 1) := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact List.mem_range.mpr (hf_rec x hx).2
  have hle := nodup_length_le_of_subset (L.map f) (List.range (M + 1)) hnd_map hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

/-- **Exact Step-2 Sum-of-Squares Lower Bound:**
    Any `Nodup` list `L` of integers all of the same parity satisfies
      `|L|³ - |L| ≤ 3 · ∑_{x ∈ L} x²`. -/
theorem sum_sq_distinct_step2_aux :
    ∀ (k : Nat) (L : List Int), L.length = k → L.Nodup →
      (∀ x ∈ L, ∀ y ∈ L, (x - y) % 2 = 0) →
      ((k : Int) ^ 3 - (k : Int)) ≤ 3 * listSumSqInt L := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hlen hnd hpar
    match k with
    | 0 =>
      have h0 : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst h0; simp [listSumSqInt]
    | 1 =>
      match L with
      | [x] =>
        simp only [listSumSqInt]
        have := sq_nonneg x; omega
    | k' + 2 =>
      have hne : L ≠ [] := by intro h; subst h; simp at hlen
      obtain ⟨m1, A1, B1, rfl, hmax1⟩ := list_extract_max_abs L hne
      have hnd1 := nodup_split_remove A1 B1 m1 hnd
      let L1 := A1 ++ B1
      have hlen1 : L1.length = k' + 1 := by
        simp only [L1, List.length_append, List.length_cons] at hlen ⊢; omega
      have hcard1 : k' + 2 ≤ m1.natAbs + 1 := by
        have hc := step2_card_bound (A1 ++ m1 :: B1) m1 hnd
          (fun x hx => hpar x hx m1 (by simp)) hmax1
        omega
      have hm1_ge : k' + 1 ≤ m1.natAbs := by omega
      have hne1 : L1 ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
      obtain ⟨m2, A2, B2, heq1, hmax2⟩ := list_extract_max_abs L1 hne1
      have hnd1' : (A2 ++ m2 :: B2).Nodup := heq1 ▸ hnd1.1
      have hnd2 := nodup_split_remove A2 B2 m2 hnd1'
      let L2 := A2 ++ B2
      have hlen2 : L2.length = k' := by
        have : (A2 ++ m2 :: B2).length = k' + 1 := heq1 ▸ hlen1
        simp only [L2, List.length_append, List.length_cons] at this ⊢; omega
      have hpar1 : ∀ x ∈ L1, ∀ y ∈ L1, (x - y) % 2 = 0 := fun x hx y hy => by
        have hx0 : x ∈ A1 ++ m1 :: B1 := by
          simp [L1] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hy0 : y ∈ A1 ++ m1 :: B1 := by
          simp [L1] at hy ⊢
          rcases hy with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact hpar x hx0 y hy0
      have hcard2 : k' + 1 ≤ m2.natAbs + 1 := by
        have hc := step2_card_bound (A2 ++ m2 :: B2) m2 hnd1'
          (fun x hx => hpar1 x (heq1 ▸ hx) m2 (heq1 ▸ by simp))
          (fun x hx => hmax2 x (heq1 ▸ hx))
        have hlen1' : (A2 ++ m2 :: B2).length = k' + 1 := heq1 ▸ hlen1
        omega
      have hm2_ge : k' ≤ m2.natAbs := by omega
      have hpar2 : ∀ x ∈ L2, ∀ y ∈ L2, (x - y) % 2 = 0 := fun x hx y hy => by
        have hx1 : x ∈ L1 := by
          rw [heq1]; simp [L2] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hy1 : y ∈ L1 := by
          rw [heq1]; simp [L2] at hy ⊢
          rcases hy with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact hpar1 x hx1 y hy1
      have hih := ih k' (by omega) L2 hlen2 hnd2.1 hpar2
      have hsum_eq : listSumSqInt (A1 ++ m1 :: B1) = m1 ^ 2 + m2 ^ 2 + listSumSqInt L2 := by
        have h1 : listSumSqInt (A1 ++ m1 :: B1) = m1 ^ 2 + listSumSqInt L1 := by
          simp only [L1, listSumSqInt_append, listSumSqInt]; omega
        have h2 : listSumSqInt L1 = m2 ^ 2 + listSumSqInt L2 := by
          rw [heq1]; simp only [L2, listSumSqInt_append, listSumSqInt]; omega
        omega
      rw [hsum_eq]
      have hm1_sq : m1 ^ 2 = (m1.natAbs : Int) ^ 2 := by grind
      have hm2_sq : m2 ^ 2 = (m2.natAbs : Int) ^ 2 := by grind
      have hpar12 : (m1 - m2) % 2 = 0 := by
        have hm2_in : m2 ∈ A1 ++ m1 :: B1 := by
          have : m2 ∈ L1 := heq1 ▸ by simp
          simp [L1] at this ⊢
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        exact hpar m1 (by simp) m2 hm2_in
      have hpar_abs : ((m1.natAbs : Int) - (m2.natAbs : Int)) % 2 = 0 := by omega
      have hpair : 2 * ((k' : Int) + 1) ^ 2 ≤ (m1.natAbs : Int) ^ 2 + (m2.natAbs : Int) ^ 2 := by
        by_cases hcase : k' + 1 ≤ m2.natAbs
        · have h1 := sq_le_sq_of_nonneg (a := (k' : Int) + 1) (b := (m1.natAbs : Int)) (by omega) (by omega)
          have h2 := sq_le_sq_of_nonneg (a := (k' : Int) + 1) (b := (m2.natAbs : Int)) (by omega) (by omega)
          omega
        · have hm2_eq : m2.natAbs = k' := by omega
          have hm1_ge2 : k' + 2 ≤ m1.natAbs := by omega
          have h1 := sq_le_sq_of_nonneg (a := (k' : Int) + 2) (b := (m1.natAbs : Int)) (by omega) (by omega)
          have h2 : (m2.natAbs : Int) ^ 2 = (k' : Int) ^ 2 := by rw [hm2_eq]
          have halg : 2 * ((k' : Int) + 1) ^ 2 ≤ ((k' : Int) + 2) ^ 2 + (k' : Int) ^ 2 := by grind
          omega
      have hk_cast : ((k' + 2 : Nat) : Int) = (k' : Int) + 2 := by omega
      rw [hk_cast, hm1_sq, hm2_sq]
      grind

theorem sum_sq_distinct_step2 (L : List Int) (hnd : L.Nodup)
    (hpar : ∀ x ∈ L, ∀ y ∈ L, (x - y) % 2 = 0) :
    ((L.length : Int) ^ 3 - (L.length : Int)) ≤ 3 * listSumSqInt L :=
  sum_sq_distinct_step2_aux L.length L rfl hnd hpar

/-- **Exact Step-1 Sum-of-Squares Lower Bound:**
    Any `Nodup` list `L` of integers satisfies `|L|³ - |L| ≤ 12 · ∑_{x ∈ L} x²`. -/
theorem sum_sq_distinct_step1 (L : List Int) (hnd : L.Nodup) :
    ((L.length : Int) ^ 3 - (L.length : Int)) ≤ 12 * listSumSqInt L := by
  let L2 := L.map (fun x => 2 * x)
  have hnd2 : L2.Nodup :=
    nodup_map_of_inj (fun x => 2 * x) L hnd (fun a _ b _ heq => by omega)
  have hpar2 : ∀ x ∈ L2, ∀ y ∈ L2, (x - y) % 2 = 0 := by
    intro x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    omega
  have hsum2 : listSumSqInt L2 = 4 * listSumSqInt L := by
    induction L with
    | nil => simp [L2, listSumSqInt]
    | cons a as ih =>
      simp only [L2, List.map_cons, listSumSqInt] at ih ⊢
      grind
  have hst := sum_sq_distinct_step2 L2 hnd2 hpar2
  simp only [L2, List.length_map] at hst
  rw [hsum2] at hst
  omega

/-- Generic `List.eraseDups.Nodup` for `Int`. -/
theorem nodup_eraseDups_int : (l : List Int) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_int (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

theorem listSumSqInt_sublist_le :
    ∀ {L1 L2 : List Int}, L1.Nodup → (∀ x ∈ L1, x ∈ L2) →
      listSumSqInt L1 ≤ listSumSqInt L2
  | [], L2, _, _ => by simp [listSumSqInt]; exact listSumSqInt_nonneg L2
  | a :: as, L2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L2 := hsub a (by simp)
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x ∈ as, x ∈ P ++ Q := fun x hx => by
      have hx2 := hsub x (by simp [hx])
      simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      rcases hx2 with h | rfl | h
      · exact Or.inl h
      · exact absurd hx hnd.1
      · exact Or.inr h
    have ih := listSumSqInt_sublist_le hnd.2 hsub'
    simp only [listSumSqInt, listSumSqInt_append] at ih ⊢
    omega

theorem listSumSqInt_map_range (m : Nat) (f : Nat → Int) :
    listSumSqInt ((List.range m).map f) = sumI m (fun i => (f i) ^ 2) := by
  induction m with
  | zero => simp [listSumSqInt, sumI]
  | succ m ih =>
    rw [List.range_succ, List.map_append, listSumSqInt_append, ih]
    simp [listSumSqInt, sumI]

theorem sumI_sq_ge_eraseDups (m : Nat) (f : Nat → Int) :
    listSumSqInt ((List.range m).map f).eraseDups ≤ sumI m (fun i => (f i) ^ 2) := by
  rw [← listSumSqInt_map_range]
  exact listSumSqInt_sublist_le (nodup_eraseDups_int _) (fun x hx => (List.mem_eraseDups).mp hx)

/-! ## Section 3: Step 1 — Cyclic Window Variance Lower Bound -/

/-- Total sum `∑_{k ≤ n} z_k`. -/
def totalZ (n : Nat) (z : Nat → Int) : Int := sumI (n + 1) z

/-- Scaled variance `V_z = (n + 1) · ∑_{k ≤ n} z_k² - (∑_{k ≤ n} z_k)² = (n + 1)² · Var(z)`. -/
def varNum (n : Nat) (z : Nat → Int) : Int :=
  ((n + 1 : Nat) : Int) * sumI (n + 1) (fun k => (z k) ^ 2) - (totalZ n z) ^ 2

/-- Distinct length-`ℓ` differences of `z` on `{0, …, n}`. -/
def lenDiffList (n : Nat) (z : Nat → Int) (ℓ : Nat) : List Int :=
  ((List.range (n + 1 - ℓ)).map (fun i => z (i + ℓ) - z i)).eraseDups

/-- Count `D_ℓ = |{z(i + ℓ) - z(i) : 0 ≤ i ≤ n - ℓ}|`. -/
def lenDiffCount (n : Nat) (z : Nat → Int) (ℓ : Nat) : Nat :=
  (lenDiffList n z ℓ).length

/-- Total same-length distinct difference count `E(z) = ∑_{ℓ=1}^n D_ℓ`. -/
def sameLenCountZ (n : Nat) (z : Nat → Int) : Nat :=
  sumN n (fun r => lenDiffCount n z (r + 1))

theorem lenDiffCount_le (n : Nat) (z : Nat → Int) (ℓ : Nat) :
    lenDiffCount n z ℓ ≤ n + 1 - ℓ := by
  unfold lenDiffCount lenDiffList
  have h1 : (((List.range (n + 1 - ℓ)).map (fun i => z (i + ℓ) - z i)).eraseDups).length ≤
      ((List.range (n + 1 - ℓ)).map (fun i => z (i + ℓ) - z i)).length :=
    nodup_length_le_of_subset _ _ (nodup_eraseDups_int _) (fun x hx => List.mem_eraseDups.mp hx)
  simp only [List.length_map, List.length_range] at h1
  exact h1

theorem sumN_tri (n : Nat) : 2 * sumN n (fun r => n - r) = n * (n + 1) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have hshift : sumN (n + 1) (fun r => n + 1 - r) = (n + 1) + sumN n (fun r => n - r) := by
      have h1 : sumN (n + 1) (fun r => n + 1 - r) =
          sumN n (fun r => (n - r) + 1) + (n + 1 - n) := by
        simp only [sumN]
        congr 1
        exact sumN_congr n _ _ (fun r hr => by omega)
      have hadd := sumN_add n (fun r => n - r) (fun _ => 1)
      rw [h1, hadd, sumN_const_one]; omega
    rw [hshift]; grind

theorem sameLenCountZ_le (n : Nat) (z : Nat → Int) :
    2 * sameLenCountZ n z ≤ n * (n + 1) := by
  have h1 : sameLenCountZ n z ≤ sumN n (fun r => n - r) :=
    sumN_le n _ _ (fun r hr => by
      have := lenDiffCount_le n z (r + 1)
      have e : n + 1 - (r + 1) = n - r := by omega
      omega)
  have h2 := sumN_tri n
  omega

/-- Total same-length collision count `C_same(z) = n(n + 1)/2 - E(z)`. -/
def sameLenCollZ (n : Nat) (z : Nat → Int) : Nat :=
  n * (n + 1) / 2 - sameLenCountZ n z

theorem sumN_sameLenColl (n : Nat) (z : Nat → Int) :
    sumN n (fun r => (n - r) - lenDiffCount n z (r + 1)) = sameLenCollZ n z := by
  have hadd : sumN n (fun r => (n - r) - lenDiffCount n z (r + 1)) + sameLenCountZ n z =
      sumN n (fun r => n - r) := by
    unfold sameLenCountZ
    rw [← sumN_add]
    exact sumN_congr n _ _ (fun r hr => by
      have := lenDiffCount_le n z (r + 1)
      omega)
  have htri := sumN_tri n
  unfold sameLenCollZ
  omega

/-- Window variance identity: `∑_{r<L} ∑_{t<L} (s t - s r)² ≤ 2 L ∑_{r<L} s r²`. -/
theorem window_sq_le (L : Nat) (s : Nat → Int) :
    sumI L (fun r => sumI L (fun t => (s t - s r) ^ 2)) ≤
      2 * (L : Int) * sumI L (fun r => (s r) ^ 2) := by
  have hexp : sumI L (fun r => sumI L (fun t => (s t - s r) ^ 2)) =
      2 * (L : Int) * sumI L (fun r => (s r) ^ 2) - 2 * (sumI L s) ^ 2 := by
    have hinner : ∀ r, sumI L (fun t => (s t - s r) ^ 2) =
        sumI L (fun t => (s t) ^ 2) - (2 * s r) * sumI L s + (L : Int) * (s r) ^ 2 := by
      intro r
      have he : sumI L (fun t => (s t - s r) ^ 2) =
          sumI L (fun t => (s t) ^ 2 - (2 * s r) * s t + (s r) ^ 2) :=
        sumI_congr L _ _ (fun t _ => by grind)
      rw [he, sumI_add, sumI_sub, sumI_mul_left, sumI_const]
    rw [sumI_congr L _ _ (fun r _ => hinner r), sumI_add, sumI_sub, sumI_const,
        sumI_mul_right, sumI_mul_left, sumI_mul_left]
    grind
  rw [hexp]
  have := sq_nonneg (sumI L s)
  omega

/-- Centered scaled sum of squares equals `(n + 1) · varNum n z`. -/
theorem centered_sq_sum_eq (n : Nat) (z : Nat → Int) :
    sumI (n + 1) (fun k => (((n + 1 : Nat) : Int) * z k - totalZ n z) ^ 2) =
      ((n + 1 : Nat) : Int) * varNum n z := by
  have h1 : sumI (n + 1) (fun k => (((n + 1 : Nat) : Int) * z k - totalZ n z) ^ 2) =
      sumI (n + 1) (fun k =>
        ((n + 1 : Nat) : Int) ^ 2 * (z k) ^ 2 -
        (2 * ((n + 1 : Nat) : Int) * totalZ n z) * z k + (totalZ n z) ^ 2) :=
    sumI_congr (n + 1) _ _ (fun k _ => by grind)
  rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const]
  unfold varNum totalZ
  grind

/-- Exact cyclic double-counting bound:
    `(n + 1) · ∑_{ℓ=1}^{L-1} (L - ℓ) ∑_{i=0}^{n-ℓ} (z(i + ℓ) - z(i))² ≤ L² · V_z`. -/
theorem cyclic_window_sq_bound (n L : Nat) (hL : 2 ≤ L) (hLn : L ≤ n) (z : Nat → Int) :
    ((n + 1 : Nat) : Int) *
      sumI (L - 1) (fun r =>
        (((L - 1 - r : Nat) : Int)) *
          sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2)) ≤
      (L : Int) ^ 2 * varNum n z := by
  let N := n + 1
  let s : Nat → Int := fun k => (N : Int) * z k - totalZ n z
  have hNpos : 0 < N := by dsimp [N]; omega
  -- Step A: Upper bound ∑_{a<N} ∑_{r<L} ∑_{t<L} (s((a+t)%N) - s((a+r)%N))² ≤ 2 L² N V_z.
  have hUpper : sumI N (fun a => sumI L (fun r => sumI L (fun t =>
      (s ((a + t) % N) - s ((a + r) % N)) ^ 2))) ≤ 2 * (L : Int) ^ 2 * (N : Int) * varNum n z := by
    have hwin : ∀ a, a < N →
        sumI L (fun r => sumI L (fun t => (s ((a + t) % N) - s ((a + r) % N)) ^ 2)) ≤
          2 * (L : Int) * sumI L (fun r => (s ((a + r) % N)) ^ 2) :=
      fun a _ => window_sq_le L (fun r => s ((a + r) % N))
    have h1 := sumI_le N _ _ hwin
    rw [sumI_mul_left] at h1
    have hsw := sumI_swap N L (fun a r => (s ((a + r) % N)) ^ 2)
    rw [hsw] at h1
    have hshift : sumI L (fun r => sumI N (fun a => (s ((a + r) % N)) ^ 2)) =
        (L : Int) * sumI N (fun k => (s k) ^ 2) := by
      have hc := sumI_congr L
        (fun r => sumI N (fun a => (s ((a + r) % N)) ^ 2))
        (fun _ => sumI N (fun k => (s k) ^ 2))
        (fun r _ => sumI_cyclic_shift N r hNpos (fun k => (s k) ^ 2))
      rw [hc, sumI_const]
    rw [hshift, centered_sq_sum_eq] at h1
    grind
  -- Step B: Lower bound LHS by restricting to pairs (r, t) with r < t (doubled by symmetry)
  -- and non-wrapping pairs (a + r) % N = i, (a + t) % N = i + ℓ.
  have hSym : ∀ a,
      2 * sumI L (fun r => sumI (L - 1 - r) (fun d =>
        (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2)) ≤
      sumI L (fun r => sumI L (fun t => (s ((a + t) % N) - s ((a + r) % N)) ^ 2)) := by
    intro a
    -- For each (r, t), split t < r, t = r, t > r:
    let F : Nat → Nat → Int := fun r t => (s ((a + t) % N) - s ((a + r) % N)) ^ 2
    have hFsym : ∀ r t, F t r = F r t := fun r t => by dsimp [F]; grind
    have hFnn : ∀ r t, 0 ≤ F r t := fun r t => sq_nonneg _
    have hdiag : ∀ r, r < L →
        sumI L (fun t => F r t) =
          sumI r (fun t => F r t) + F r r + sumI (L - 1 - r) (fun d => F r (r + 1 + d)) := by
      intro r hr
      have eL : L = (r + 1) + (L - 1 - r) := by omega
      rw [sumI_split_eq eL, sumI_succ]
    have htot : sumI L (fun r => sumI L (fun t => F r t)) =
        sumI L (fun r => sumI r (fun t => F r t)) +
        sumI L (fun r => F r r) +
        sumI L (fun r => sumI (L - 1 - r) (fun d => F r (r + 1 + d))) := by
      rw [sumI_congr L _ _ hdiag, sumI_add, sumI_add]
    -- Show upper triangle = lower triangle by symmetry F t r = F r t:
    have htri_eq : sumI L (fun r => sumI r (fun t => F r t)) =
        sumI L (fun r => sumI (L - 1 - r) (fun d => F r (r + 1 + d))) := by
      -- Express both as ∑_{r<L} ∑_{t<L} (if t < r then F r t else 0) vs (if r < t then F r t else 0)
      have hlo : sumI L (fun r => sumI r (fun t => F r t)) =
          sumI L (fun r => sumI L (fun t => if t < r then F r t else 0)) := by
        apply sumI_congr; intro r hr
        have eL : L = r + (L - r) := by omega
        rw [sumI_split_eq eL]
        have hA : sumI r (fun t => if t < r then F r t else 0) = sumI r (fun t => F r t) :=
          sumI_congr r _ _ (fun t ht => by simp [ht])
        have hB : sumI (L - r) (fun d => if r + d < r then F r (r + d) else 0) = 0 := by
          rw [sumI_congr (L - r) _ (fun _ => 0) (fun d _ => by
            have : ¬ (r + d < r) := by omega
            simp [this]), sumI_const]; simp
        rw [hA, hB]; omega
      have hhi : sumI L (fun r => sumI (L - 1 - r) (fun d => F r (r + 1 + d))) =
          sumI L (fun r => sumI L (fun t => if r < t then F r t else 0)) := by
        apply sumI_congr; intro r hr
        have eL : L = (r + 1) + (L - 1 - r) := by omega
        rw [sumI_split_eq eL]
        have hA : sumI (r + 1) (fun t => if r < t then F r t else 0) = 0 := by
          rw [sumI_congr (r + 1) _ (fun _ => 0) (fun t ht => by
            have : ¬ (r < t) := by omega
            simp [this]), sumI_const]; simp
        have hB : sumI (L - 1 - r) (fun d => if r < r + 1 + d then F r (r + 1 + d) else 0) =
            sumI (L - 1 - r) (fun d => F r (r + 1 + d)) :=
          sumI_congr (L - 1 - r) _ _ (fun d _ => by
            have : r < r + 1 + d := by omega
            simp [this])
        rw [hA, hB]; omega
      rw [hlo, hhi, sumI_swap]
      apply sumI_congr; intro t _
      apply sumI_congr; intro r _
      by_cases h : t < r
      · simp [h, hFsym]
      · simp [h]
    have hcongr_d : sumI L (fun r => sumI (L - 1 - r) (fun d => F r (r + 1 + d))) =
        sumI L (fun r => sumI (L - 1 - r) (fun d =>
          (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2)) := by
      apply sumI_congr; intro r _
      apply sumI_congr; intro d _
      have e : r + 1 + d = r + d + 1 := by omega
      simp only [F, e]
    have hdiag_nn : 0 ≤ sumI L (fun r => F r r) := sumI_nonneg L _ (fun r _ => hFnn r r)
    rw [htot, htri_eq, hcongr_d]
    omega
  have hStepB : 2 * sumI N (fun a => sumI L (fun r => sumI (L - 1 - r) (fun d =>
      (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2))) ≤
      2 * (L : Int) ^ 2 * (N : Int) * varNum n z := by
    have h1 := sumI_le N _ _ (fun a _ => hSym a)
    rw [sumI_mul_left] at h1
    omega
  have hDiv2 : sumI N (fun a => sumI L (fun r => sumI (L - 1 - r) (fun d =>
      (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2))) ≤
      (L : Int) ^ 2 * (N : Int) * varNum n z := by
    have hfac : 2 * ((L : Int) ^ 2 * (N : Int) * varNum n z) =
        2 * (L : Int) ^ 2 * (N : Int) * varNum n z := by grind
    omega
  -- Swap `a` inside, apply cyclic shift `(a + r) % N ↦ i`, and drop wrapping `i ≥ n - d`:
  rw [sumI_swap] at hDiv2
  have hInnerShift : ∀ r, r < L →
      sumI N (fun a => sumI (L - 1 - r) (fun d =>
        (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2)) =
      sumI (L - 1 - r) (fun d => sumI N (fun i =>
        (s ((i + (d + 1)) % N) - s i) ^ 2)) := by
    intro r _
    rw [sumI_swap]
    apply sumI_congr; intro d _
    have hcon : sumI N (fun a => (s ((a + (r + d + 1)) % N) - s ((a + r) % N)) ^ 2) =
        sumI N (fun a => (s (((a + r) % N + (d + 1)) % N) - s ((a + r) % N)) ^ 2) := by
      apply sumI_congr; intro a _
      have e : ((a + r) % N + (d + 1)) % N = (a + (r + d + 1)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [e]
    rw [hcon]
    exact sumI_cyclic_shift N r hNpos (fun i => (s ((i + (d + 1)) % N) - s i) ^ 2)
  rw [sumI_congr L _ _ hInnerShift] at hDiv2
  -- Re-index ∑_{r<L} ∑_{d < L - 1 - r} g d = ∑_{d < L - 1} (L - 1 - d) * g d:
  let g : Nat → Int := fun d => sumI N (fun i => (s ((i + (d + 1)) % N) - s i) ^ 2)
  have hReidx : sumI L (fun r => sumI (L - 1 - r) g) =
      sumI (L - 1) (fun d => ((L - 1 - d : Nat) : Int) * g d) := by
    have h1 : sumI L (fun r => sumI (L - 1 - r) g) =
        sumI L (fun r => sumI (L - 1) (fun d => if d < L - 1 - r then g d else 0)) := by
      apply sumI_congr; intro r hr
      have e : L - 1 = (L - 1 - r) + (L - 1 - (L - 1 - r)) := by omega
      rw [sumI_split_eq e]
      have hA : sumI (L - 1 - r) (fun d => if d < L - 1 - r then g d else 0) = sumI (L - 1 - r) g :=
        sumI_congr _ _ _ (fun d hd => by simp [hd])
      have hB : sumI (L - 1 - (L - 1 - r)) (fun u => if (L - 1 - r) + u < L - 1 - r then g ((L - 1 - r) + u) else 0) = 0 := by
        rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
          have : ¬ ((L - 1 - r) + u < L - 1 - r) := by omega
          simp [this]), sumI_const]; simp
      rw [hA, hB]; omega
    rw [h1, sumI_swap]
    apply sumI_congr; intro d hd
    have e : L = (L - 1 - d) + (d + 1) := by omega
    rw [sumI_split_eq e]
    have hA : sumI (L - 1 - d) (fun r => if d < L - 1 - r then g d else 0) =
        ((L - 1 - d : Nat) : Int) * g d := by
      rw [sumI_congr _ _ (fun _ => g d) (fun r hr => by
        have : d < L - 1 - r := by omega
        simp [this]), sumI_const]
    have hB : sumI (d + 1) (fun u => if d < L - 1 - ((L - 1 - d) + u) then g d else 0) = 0 := by
      rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
        have : ¬ (d < L - 1 - ((L - 1 - d) + u)) := by omega
        simp [this]), sumI_const]; simp
    rw [hA, hB]; omega
  change sumI L (fun r => sumI (L - 1 - r) g) ≤ _ at hDiv2
  rw [hReidx] at hDiv2
  -- Drop wrapping indices i ≥ n - d, and factor out s(i+d+1) - s(i) = N * (z(i+d+1) - z(i)):
  have hDrop : ∀ d, d < L - 1 →
      (N : Int) ^ 2 * sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2) ≤ g d := by
    intro d hd
    dsimp [g]
    have eN : N = (n - d) + (d + 1) := by dsimp [N]; omega
    rw [sumI_split_eq eN]
    have htail : 0 ≤ sumI (d + 1) (fun u =>
        (s ((((n - d) + u) + (d + 1)) % N) - s ((n - d) + u)) ^ 2) :=
      sumI_nonneg _ _ (fun _ _ => sq_nonneg _)
    have hhead : sumI (n - d) (fun i => (s ((i + (d + 1)) % N) - s i) ^ 2) =
        (N : Int) ^ 2 * sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2) := by
      rw [← sumI_mul_left]
      apply sumI_congr; intro i hi
      have hlt : i + (d + 1) < N := by dsimp [N]; omega
      rw [Nat.mod_eq_of_lt hlt]
      dsimp [s]; grind
    rw [hhead]; omega
  have hScaled : (N : Int) ^ 2 *
      sumI (L - 1) (fun d => ((L - 1 - d : Nat) : Int) *
        sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2)) ≤
      (L : Int) ^ 2 * (N : Int) * varNum n z := by
    have h1 : (N : Int) ^ 2 *
        sumI (L - 1) (fun d => ((L - 1 - d : Nat) : Int) *
          sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2)) =
        sumI (L - 1) (fun d => ((L - 1 - d : Nat) : Int) *
          ((N : Int) ^ 2 * sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2))) := by
      rw [← sumI_mul_left]
      apply sumI_congr; intro d _; grind
    rw [h1]
    exact Int.le_trans
      (sumI_le (L - 1) _ _ (fun d hd => Int.mul_le_mul_of_nonneg_left (hDrop d hd) (by omega)))
      hDiv2
  have hFactor : (N : Int) * ((N : Int) *
      sumI (L - 1) (fun d => ((L - 1 - d : Nat) : Int) *
        sumI (n - d) (fun i => (z (i + (d + 1)) - z i) ^ 2))) ≤
      (N : Int) * ((L : Int) ^ 2 * varNum n z) := by grind
  exact Int.le_of_mul_le_mul_left hFactor (by dsimp [N]; omega)

theorem sumI_weight_L (L : Nat) :
    2 * sumI (L - 1) (fun r => ((L - 1 - r : Nat) : Int)) = (L : Int) * ((L : Int) - 1) := by
  cases L with
  | zero => simp [sumI]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp [sumI]
    | succ m ih =>
      have h1 : sumI (m + 1) (fun r => ((m + 1 - r : Nat) : Int)) =
          sumI m (fun r => ((m - r : Nat) : Int) + 1) + 1 := by
        simp only [sumI]
        have e : m + 1 - m = 1 := by omega
        rw [e]; congr 1
        exact sumI_congr m _ _ (fun r hr => by omega)
      rw [h1, sumI_add, sumI_const]
      have hm1 : ((m + 1 + 1 : Nat) : Int) = (m : Int) + 2 := by omega
      have hm0 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hm1]; rw [hm0] at ih; grind

theorem sumI_weight_L_mul_r (L : Nat) :
    6 * sumI (L - 1) (fun r => ((L - 1 - r : Nat) : Int) * (r : Int)) =
      (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := by
  have h1 : sumI (L - 1) (fun r => ((L - 1 - r : Nat) : Int) * (r : Int)) =
      sumI (L - 1) (fun r => ((L - 1 : Nat) : Int) * (r : Int) - (r : Int) ^ 2) :=
    sumI_congr (L - 1) _ _ (fun r hr => by
      have : ((L - 1 - r : Nat) : Int) = ((L - 1 : Nat) : Int) - (r : Int) := by omega
      rw [this]; grind)
  rw [h1, sumI_sub, sumI_mul_left]
  have hs1 := sumI_linear (L - 1)
  have hs2 := sumI_sq (L - 1)
  cases L with
  | zero => simp [sumI]
  | succ m =>
    simp only [Nat.add_sub_cancel] at hs1 hs2 ⊢
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hm]; grind

/-- **Step 1 Master Theorem (`step1_cyclic_variance_lower`):**
    If every fixed-length difference `z(i + ℓ) - z(i)` has constant parity in `i` (which holds
    both for `z_k = 2 y_k` and for every permutation drift `z_k = 2 P_k - k(n + 1)`), then for
    every `2 ≤ L ≤ n`, letting `W_L = L(L - 1)/2`, `sumR = L(L - 1)(L - 2)/6`, and
    `M_L = W_L · n - sumR - (L - 1) · C_same`:
      if `0 ≤ M_L`, then
        `(n + 1) · M_L³ ≤ 3 · L² · W_L² · V_z + (n + 1) · W_L³ · n`. -/
theorem step1_cyclic_variance_lower (n L : Nat) (hL : 2 ≤ L) (hLn : L ≤ n) (z : Nat → Int)
    (hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0) :
    let WL : Int := ((L * (L - 1) / 2 : Nat) : Int)
    let sumR : Int := (((L - 1) * L * (L - 2) / 6 : Nat) : Int)
    let ML : Int := WL * (n : Int) - sumR - ((L - 1 : Nat) : Int) * (sameLenCollZ n z : Int)
    0 ≤ ML →
      ((n + 1 : Nat) : Int) * ML ^ 3 ≤
        3 * (L : Int) ^ 2 * WL ^ 2 * varNum n z + ((n + 1 : Nat) : Int) * WL ^ 3 * (n : Int) := by
  intro WL sumR ML hML
  let w : Nat → Int := fun r => ((L - 1 - r : Nat) : Int)
  let x : Nat → Int := fun r => (lenDiffCount n z (r + 1) : Int)
  have hw_nn : ∀ r, r < L - 1 → 0 ≤ w r := fun r _ => by dsimp [w]; omega
  have hx_nn : ∀ r, r < L - 1 → 0 ≤ x r := fun r _ => by dsimp [x]; omega
  have hW_eq : sumI (L - 1) w = WL := by
    have h2 := sumI_weight_L L
    have ht := two_mul_half_tri L hL
    dsimp [WL, w]; omega
  have hsumR_eq : sumI (L - 1) (fun r => w r * (r : Int)) = sumR := by
    have h6 := sumI_weight_L_mul_r L
    have hs := six_mul_sixth_triple L hL
    change 6 * sumR = _ at hs
    dsimp [w]
    omega
  -- Show ML ≤ ∑_{r < L-1} w r * x r:
  have hML_le : ML ≤ sumI (L - 1) (fun r => w r * x r) := by
    let c : Nat → Nat := fun r => (n - r) - lenDiffCount n z (r + 1)
    have hcr : ∀ r, r < L - 1 → x r = (n : Int) - (r : Int) - (c r : Int) := by
      intro r hr
      have hle := lenDiffCount_le n z (r + 1)
      dsimp [x, c]; omega
    have hsum_x : sumI (L - 1) (fun r => w r * x r) =
        WL * (n : Int) - sumR - sumI (L - 1) (fun r => w r * (c r : Int)) := by
      have h1 : sumI (L - 1) (fun r => w r * x r) =
          sumI (L - 1) (fun r => w r * (n : Int) - w r * (r : Int) - w r * (c r : Int)) :=
        sumI_congr (L - 1) _ _ (fun r hr => by rw [hcr r hr]; grind)
      rw [h1, sumI_sub, sumI_sub, sumI_mul_right, hW_eq, hsumR_eq]
    have hcoll_le : sumI (L - 1) (fun r => w r * (c r : Int)) ≤
        ((L - 1 : Nat) : Int) * (sameLenCollZ n z : Int) := by
      have h1 : sumI (L - 1) (fun r => w r * (c r : Int)) ≤
          sumI (L - 1) (fun r => ((L - 1 : Nat) : Int) * (c r : Int)) :=
        sumI_le (L - 1) _ _ (fun r hr =>
          Int.mul_le_mul_of_nonneg_right (by dsimp [w]; omega) (by omega))
      rw [sumI_mul_left] at h1
      have h2 : sumI (L - 1) (fun r => (c r : Int)) ≤ (sameLenCollZ n z : Int) := by
        have htot : (sameLenCollZ n z : Int) = sumI n (fun r => (c r : Int)) := by
          rw [← sumN_sameLenColl n z, sumI_of_nat]
        have hsp : n = (L - 1) + (n - (L - 1)) := by omega
        rw [htot, sumI_split_eq hsp]
        have hnn : 0 ≤ sumI (n - (L - 1)) (fun u => (c (L - 1 + u) : Int)) :=
          sumI_nonneg _ _ (fun _ _ => by omega)
        omega
      exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (by omega))
    dsimp [ML]; omega
  -- Apply weighted cubic Jensen:
  have hJen := weighted_cubic_jensen (L - 1) w x hw_nn hx_nn
  rw [hW_eq] at hJen
  have hML3 : ML ^ 3 ≤ WL ^ 2 * sumI (L - 1) (fun r => w r * (x r) ^ 3) :=
    Int.le_trans (cube_le_cube_of_nonneg hML hML_le) hJen
  -- Bound each (x r)^3 - x r ≤ 3 * ∑_{i < n - r} (z(i + r + 1) - z i)^2 via step-2 sum of squares:
  have hCubeBound : sumI (L - 1) (fun r => w r * (x r) ^ 3) ≤
      3 * sumI (L - 1) (fun r => w r * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2)) +
      WL * (n : Int) := by
    have hpt : ∀ r, r < L - 1 →
        w r * (x r) ^ 3 ≤
          w r * (3 * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2)) + w r * (n : Int) := by
      intro r hr
      have hnd : (lenDiffList n z (r + 1)).Nodup := nodup_eraseDups_int _
      have hpar : ∀ a ∈ lenDiffList n z (r + 1), ∀ b ∈ lenDiffList n z (r + 1), (a - b) % 2 = 0 := by
        intro a ha b hb
        unfold lenDiffList at ha hb
        rw [List.mem_eraseDups, List.mem_map] at ha hb
        obtain ⟨i, _, rfl⟩ := ha
        obtain ⟨j, _, rfl⟩ := hb
        exact hstep2 (r + 1) i j
      have hst := sum_sq_distinct_step2 (lenDiffList n z (r + 1)) hnd hpar
      have hge := sumI_sq_ge_eraseDups (n - r) (fun i => z (i + (r + 1)) - z i)
      have heq_len : n + 1 - (r + 1) = n - r := by omega
      have hlist_eq : lenDiffList n z (r + 1) =
          ((List.range (n - r)).map (fun i => z (i + (r + 1)) - z i)).eraseDups := by
        unfold lenDiffList; rw [heq_len]
      rw [← hlist_eq] at hge
      have hx_le : x r ≤ (n : Int) := by
        have := lenDiffCount_le n z (r + 1); dsimp [x]; omega
      have hcore : (x r) ^ 3 ≤ 3 * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2) + (n : Int) := by
        dsimp [x, lenDiffCount] at hx_le ⊢; omega
      have hmul := Int.mul_le_mul_of_nonneg_left hcore (hw_nn r hr)
      grind
    have hsum := sumI_le (L - 1) _ _ hpt
    rw [sumI_add, sumI_mul_right, hW_eq] at hsum
    have hfac : sumI (L - 1) (fun r => w r * (3 * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2))) =
        3 * sumI (L - 1) (fun r => w r * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2)) := by
      rw [← sumI_mul_left]; apply sumI_congr; intro r _; grind
    rw [hfac] at hsum; exact hsum
  -- Combine with cyclic_window_sq_bound:
  have hCyc := cyclic_window_sq_bound n L hL hLn z
  have hN_nn : (0 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
  have hW2_nn : (0 : Int) ≤ WL ^ 2 := sq_nonneg WL
  have hComb1 : ((n + 1 : Nat) : Int) * ML ^ 3 ≤
      ((n + 1 : Nat) : Int) * (WL ^ 2 * (3 * sumI (L - 1) (fun r =>
        w r * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2)) + WL * (n : Int))) :=
    Int.mul_le_mul_of_nonneg_left
      (Int.le_trans hML3 (Int.mul_le_mul_of_nonneg_left hCubeBound hW2_nn)) hN_nn
  have hComb2 : 3 * WL ^ 2 * (((n + 1 : Nat) : Int) *
      sumI (L - 1) (fun r => w r * sumI (n - r) (fun i => (z (i + (r + 1)) - z i) ^ 2))) ≤
      3 * WL ^ 2 * ((L : Int) ^ 2 * varNum n z) :=
    Int.mul_le_mul_of_nonneg_left hCyc (by omega)
  grind

/-! ## Section 4: Step 2 — Fejér Box Convolution & Exact Discrete Legendre-`P_2` Bound -/

/-- Shifted Fejér box count `c_w = #{k ≤ n : z_k ≤ w < z_k + Wz}` for `w ∈ {0, …, H + Wz - 1}`. -/
def binCount (n : Nat) (z : Nat → Int) (Wz : Nat) (w : Nat) : Int :=
  sumI (n + 1) (fun k => if z k ≤ (w : Int) ∧ (w : Int) < z k + (Wz : Int) then 1 else 0)

/-- Sum of squared bin counts `S₂ = ∑_{w < B} c_w²` (`B = H + Wz`). -/
def binSqSum (n H Wz : Nat) (z : Nat → Int) : Int :=
  sumI (H + Wz) (fun w => (binCount n z Wz w) ^ 2)

/-- Exact identity for summing any function `g w` against `binCount`:
    `∑_{w < H + Wz} c_w · g w = ∑_{k ≤ n} ∑_{u < Wz} g (z_k + u)`. -/
theorem sumI_binCount_weight (n H Wz : Nat) (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int)) (g : Nat → Int) :
    sumI (H + Wz) (fun w => binCount n z Wz w * g w) =
      sumI (n + 1) (fun k => sumI Wz (fun u => g ((z k).toNat + u))) := by
  have h1 : sumI (H + Wz) (fun w => binCount n z Wz w * g w) =
      sumI (H + Wz) (fun w => sumI (n + 1) (fun k =>
        if z k ≤ (w : Int) ∧ (w : Int) < z k + (Wz : Int) then g w else 0)) := by
    apply sumI_congr; intro w _
    unfold binCount
    rw [← sumI_mul_right]
    apply sumI_congr; intro k _
    split <;> simp
  rw [h1, sumI_swap]
  apply sumI_congr; intro k hk
  have hzk := hz k (by omega)
  let a := (z k).toNat
  have ha_cast : (a : Int) = z k := by dsimp [a]; omega
  have ha_le : a ≤ H := by dsimp [a]; omega
  have hsplit : H + Wz = a + (Wz + (H - a)) := by omega
  rw [sumI_split_eq hsplit, sumI_split]
  have hLeft : sumI a (fun w => if z k ≤ (w : Int) ∧ (w : Int) < z k + (Wz : Int) then g w else 0) = 0 := by
    rw [sumI_congr a _ (fun _ => 0) (fun w hw => by
      have : ¬ (z k ≤ (w : Int) ∧ (w : Int) < z k + (Wz : Int)) := by omega
      simp [this]), sumI_const]; simp
  have hMid : sumI Wz (fun u =>
      if z k ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < z k + (Wz : Int) then g (a + u) else 0) =
      sumI Wz (fun u => g (a + u)) :=
    sumI_congr Wz _ _ (fun u hu => by split <;> omega)
  have hRight : sumI (H - a) (fun v =>
      if z k ≤ ((a + (Wz + v) : Nat) : Int) ∧ ((a + (Wz + v) : Nat) : Int) < z k + (Wz : Int)
      then g (a + (Wz + v)) else 0) = 0 := by
    rw [sumI_congr (H - a) _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
  rw [hLeft, hMid, hRight]; dsimp [a]; omega

/-- **Step 2a (Exact Zero-Error Discrete Legendre-`P_2` Lower Bound on `S₂`):**
    For EVERY `n, H, Wz` with `B = H + Wz ≥ 2` and `0 ≤ z_k ≤ H` for all `k ≤ n`:
      `4 B⁵ (n + 1)² S₂ ≥ 4 B⁴ Wz² (n + 1)⁴ + 5 Wz² · (max 0 (12 V_z - (B² - Wz²)(n + 1)²))²`. -/
theorem step2_fejer_legendre_lower (n H Wz : Nat) (hB : 2 ≤ H + Wz) (hWz : 1 ≤ Wz)
    (z : Nat → Int) (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int)) :
    let B : Int := ((H + Wz : Nat) : Int)
    let D : Int := 12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * ((n + 1 : Nat) : Int) ^ 2
    0 ≤ D →
      4 * B ^ 4 * (Wz : Int) ^ 2 * ((n + 1 : Nat) : Int) ^ 4 + 5 * (Wz : Int) ^ 2 * D ^ 2 ≤
        4 * B ^ 5 * ((n + 1 : Nat) : Int) ^ 2 * binSqSum n H Wz z := by
  intro B D hD
  let N : Int := ((n + 1 : Nat) : Int)
  let c : Nat → Int := binCount n z Wz
  let S1 : Int := sumI (H + Wz) c
  let S2 : Int := binSqSum n H Wz z
  let M1 : Int := sumI (H + Wz) (fun w => c w * (w : Int))
  let M2 : Int := sumI (H + Wz) (fun w => c w * (w : Int) ^ 2)
  let T2 : Int := sumI (H + Wz) (fun w => c w * (2 * (w : Int) - (B - 1)) ^ 2)
  have hBpos : 0 < B := by dsimp [B]; omega
  -- 1. Compute exact moments S1, M1, M2 via sumI_binCount_weight:
  have hS1 : S1 = (Wz : Int) * N := by
    have h := sumI_binCount_weight n H Wz z hz (fun _ => 1)
    have hlhs : sumI (H + Wz) (fun w => c w * 1) = S1 :=
      sumI_congr (H + Wz) _ _ (fun w _ => Int.mul_one _)
    rw [hlhs] at h
    rw [h]
    have hr : sumI (n + 1) (fun k => sumI Wz (fun _ => (1 : Int))) = (Wz : Int) * N := by
      rw [sumI_congr (n + 1) _ (fun _ => (Wz : Int)) (fun k _ => by rw [sumI_const]; omega),
          sumI_const]
      dsimp [N]; grind
    exact hr
  have hM1 : 2 * M1 = 2 * (Wz : Int) * totalZ n z + N * (Wz : Int) * ((Wz : Int) - 1) := by
    have h := sumI_binCount_weight n H Wz z hz (fun w => (w : Int))
    change sumI (H + Wz) (fun w => c w * (w : Int)) = _ at h
    change 2 * sumI (H + Wz) (fun w => c w * (w : Int)) = _
    rw [h]
    have hinner : ∀ k, k < n + 1 →
        2 * sumI Wz (fun u => (((z k).toNat + u : Nat) : Int)) =
          2 * (Wz : Int) * z k + (Wz : Int) * ((Wz : Int) - 1) := by
      intro k hk
      have hzk := hz k (by omega)
      have hc : sumI Wz (fun u => (((z k).toNat + u : Nat) : Int)) =
          sumI Wz (fun u => z k + (u : Int)) :=
        sumI_congr Wz _ _ (fun u _ => by omega)
      rw [hc, sumI_add, sumI_const]
      have hl := sumI_linear Wz
      grind
    rw [← sumI_mul_left, sumI_congr (n + 1) _ _ hinner, sumI_add, sumI_mul_left, sumI_const]
    unfold totalZ; dsimp [N]; grind
  have hM2 : 6 * M2 =
      6 * (Wz : Int) * sumI (n + 1) (fun k => (z k) ^ 2) +
      6 * (Wz : Int) * ((Wz : Int) - 1) * totalZ n z +
      N * (Wz : Int) * ((Wz : Int) - 1) * (2 * (Wz : Int) - 1) := by
    have h := sumI_binCount_weight n H Wz z hz (fun w => (w : Int) ^ 2)
    change sumI (H + Wz) (fun w => c w * (w : Int) ^ 2) = _ at h
    change 6 * sumI (H + Wz) (fun w => c w * (w : Int) ^ 2) = _
    rw [h]
    have hinner : ∀ k, k < n + 1 →
        6 * sumI Wz (fun u => (((z k).toNat + u : Nat) : Int) ^ 2) =
          6 * (Wz : Int) * (z k) ^ 2 + 6 * (Wz : Int) * ((Wz : Int) - 1) * z k +
          (Wz : Int) * ((Wz : Int) - 1) * (2 * (Wz : Int) - 1) := by
      intro k hk
      have hzk := hz k (by omega)
      have hc : sumI Wz (fun u => (((z k).toNat + u : Nat) : Int) ^ 2) =
          sumI Wz (fun u => (z k) ^ 2 + (2 * z k) * (u : Int) + (u : Int) ^ 2) :=
        sumI_congr Wz _ _ (fun u _ => by
          have : (((z k).toNat + u : Nat) : Int) = z k + (u : Int) := by omega
          rw [this]; grind)
      rw [hc, sumI_add, sumI_add, sumI_const, sumI_mul_left]
      have hl := sumI_linear Wz
      have hq := sumI_sq Wz
      grind
    rw [← sumI_mul_left, sumI_congr (n + 1) _ _ hinner, sumI_add, sumI_add,
        sumI_mul_left, sumI_mul_left, sumI_const]
    unfold totalZ; dsimp [N]; grind
  -- 2. Exact independent-sum variance identity: 12(S1 M2 - M1²) = 12 Wz² V_z + Wz²(Wz² - 1) N².
  have hVarW : 12 * (S1 * M2 - M1 ^ 2) =
      12 * (Wz : Int) ^ 2 * varNum n z + (Wz : Int) ^ 2 * ((Wz : Int) ^ 2 - 1) * N ^ 2 := by
    unfold varNum
    dsimp [N] at hS1 hM1 hM2 ⊢
    grind
  -- 3. Centering inequality: S1 * T2 ≥ 4 * (S1 * M2 - M1²).
  have hT2_ge : 4 * (S1 * M2 - M1 ^ 2) ≤ S1 * T2 := by
    have hT2_exp : T2 = 4 * M2 - 4 * (B - 1) * M1 + (B - 1) ^ 2 * S1 := by
      have h1 : sumI (H + Wz) (fun w => c w * (2 * (w : Int) - (B - 1)) ^ 2) =
          sumI (H + Wz) (fun w =>
            4 * (c w * (w : Int) ^ 2) - (4 * (B - 1)) * (c w * (w : Int)) +
            ((B - 1) ^ 2) * c w) :=
        sumI_congr (H + Wz) _ _ (fun w _ => by grind)
      change sumI (H + Wz) (fun w => c w * (2 * (w : Int) - (B - 1)) ^ 2) = _
      rw [h1, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_mul_left]
    rw [hT2_exp]
    have hsq := sq_nonneg (2 * M1 - (B - 1) * S1)
    grind
  -- 4. Hence 3 S1 T2 - (B² - 1) S1² ≥ Wz² * D:
  have hLegProj : (Wz : Int) ^ 2 * D ≤ S1 * (3 * T2 - (B ^ 2 - 1) * S1) := by
    have h3 : 12 * (S1 * M2 - M1 ^ 2) ≤ 3 * (S1 * T2) := by omega
    rw [hVarW] at h3
    have hS1_sq : S1 ^ 2 = (Wz : Int) ^ 2 * N ^ 2 := by rw [hS1]; grind
    have hrew : S1 * (3 * T2 - (B ^ 2 - 1) * S1) = 3 * (S1 * T2) - (B ^ 2 - 1) * S1 ^ 2 := by grind
    rw [hrew, hS1_sq]
    dsimp [D, N] at h3 ⊢
    grind
  -- 5. Exact discrete Legendre-P2 Cauchy–Schwarz:
  --    (B * (3 T2 - (B² - 1) S1))² ≤ B(B S2 - S1²) * ∑ (legQ B w)²
  have hCS := cauchy_schwarz_int (H + Wz) (fun w => B * c w - S1) (legQ (H + Wz))
  have hInner : sumI (H + Wz) (fun w => (B * c w - S1) * legQ (H + Wz) w) =
      B * (3 * T2 - (B ^ 2 - 1) * S1) := by
    have h1 : sumI (H + Wz) (fun w => (B * c w - S1) * legQ (H + Wz) w) =
        B * sumI (H + Wz) (fun w => c w * legQ (H + Wz) w) - S1 * sumI (H + Wz) (legQ (H + Wz)) := by
      have he : sumI (H + Wz) (fun w => (B * c w - S1) * legQ (H + Wz) w) =
          sumI (H + Wz) (fun w => B * (c w * legQ (H + Wz) w) - S1 * legQ (H + Wz) w) :=
        sumI_congr (H + Wz) _ _ (fun w _ => by grind)
      rw [he, sumI_sub, sumI_mul_left, sumI_mul_left]
    rw [h1, sumI_legQ_zero, Int.mul_zero, Int.sub_zero]
    have h2 : sumI (H + Wz) (fun w => c w * legQ (H + Wz) w) = 3 * T2 - (B ^ 2 - 1) * S1 := by
      have he : sumI (H + Wz) (fun w => c w * legQ (H + Wz) w) =
          sumI (H + Wz) (fun w =>
            3 * (c w * (2 * (w : Int) - (B - 1)) ^ 2) - (B ^ 2 - 1) * c w) :=
        sumI_congr (H + Wz) _ _ (fun w _ => by unfold legQ; dsimp [B]; grind)
      rw [he, sumI_sub, sumI_mul_left, sumI_mul_left]
    rw [h2]
  have hNormC : sumI (H + Wz) (fun w => (B * c w - S1) ^ 2) = B * (B * S2 - S1 ^ 2) := by
    have he : sumI (H + Wz) (fun w => (B * c w - S1) ^ 2) =
        sumI (H + Wz) (fun w => B ^ 2 * (c w) ^ 2 - (2 * B * S1) * c w + S1 ^ 2) :=
      sumI_congr (H + Wz) _ _ (fun w _ => by grind)
    rw [he, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const]
    change B ^ 2 * S2 - 2 * B * S1 * S1 + B * S1 ^ 2 = _
    grind
  have hNormQ := sumI_legQ_sq (H + Wz)
  have hNormQ_le : 5 * sumI (H + Wz) (fun w => (legQ (H + Wz) w) ^ 2) ≤ 4 * B ^ 5 := by
    rw [hNormQ]
    change 4 * B * (B ^ 2 - 1) * (B ^ 2 - 4) ≤ 4 * B ^ 5
    have hB2 : 4 ≤ B ^ 2 := by
      have := sq_le_sq_of_nonneg (a := (2 : Int)) (b := B) (by omega) (by dsimp [B]; omega)
      omega
    have hpos1 : 0 ≤ 4 * B * (B ^ 2 - 1) := Int.mul_nonneg (by omega) (by omega)
    have hstep1 : 4 * B * (B ^ 2 - 1) * (B ^ 2 - 4) ≤ 4 * B * (B ^ 2 - 1) * B ^ 2 :=
      Int.mul_le_mul_of_nonneg_left (by omega) hpos1
    have hstep2 : 4 * B * (B ^ 2 - 1) * B ^ 2 ≤ 4 * B * B ^ 2 * B ^ 2 := by
      have hpos2 : 0 ≤ 4 * B := by omega
      have hpos3 : 0 ≤ B ^ 2 := sq_nonneg B
      exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (by omega) hpos2) hpos3
    have h5 : 4 * B * B ^ 2 * B ^ 2 = 4 * B ^ 5 := by grind
    omega
  have hBS2_ge : 0 ≤ B * S2 - S1 ^ 2 := by
    have hnn := sumI_nonneg (H + Wz) (fun w => (B * c w - S1) ^ 2) (fun _ _ => sq_nonneg _)
    rw [hNormC] at hnn
    have : B * 0 ≤ B * (B * S2 - S1 ^ 2) := by omega
    exact Int.le_of_mul_le_mul_left this hBpos
  rw [hInner, hNormC] at hCS
  have hCS5 : 5 * (B * (3 * T2 - (B ^ 2 - 1) * S1)) ^ 2 ≤
      4 * B ^ 6 * (B * S2 - S1 ^ 2) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hCS (by omega : (0 : Int) ≤ 5)
    have h2 : B * (B * S2 - S1 ^ 2) * (5 * sumI (H + Wz) (fun w => (legQ (H + Wz) w) ^ 2)) ≤
        B * (B * S2 - S1 ^ 2) * (4 * B ^ 5) :=
      Int.mul_le_mul_of_nonneg_left hNormQ_le (Int.mul_nonneg (by omega) hBS2_ge)
    have hre1 : 5 * (B * (B * S2 - S1 ^ 2) * sumI (H + Wz) (fun w => (legQ (H + Wz) w) ^ 2)) =
        B * (B * S2 - S1 ^ 2) * (5 * sumI (H + Wz) (fun w => (legQ (H + Wz) w) ^ 2)) := by grind
    have hre2 : B * (B * S2 - S1 ^ 2) * (4 * B ^ 5) = 4 * B ^ 6 * (B * S2 - S1 ^ 2) := by grind
    omega
  -- Cancel B² (> 0):
  have hB2_pos : 0 < B ^ 2 := by
    have := sq_le_sq_of_nonneg (a := (2 : Int)) (b := B) (by omega) (by dsimp [B]; omega)
    omega
  have hCS_clean : 5 * (3 * T2 - (B ^ 2 - 1) * S1) ^ 2 ≤ 4 * B ^ 4 * (B * S2 - S1 ^ 2) := by
    have : B ^ 2 * (5 * (3 * T2 - (B ^ 2 - 1) * S1) ^ 2) ≤
        B ^ 2 * (4 * B ^ 4 * (B * S2 - S1 ^ 2)) := by grind
    exact Int.le_of_mul_le_mul_left this hB2_pos
  -- Multiply by S1² = Wz² N², substitute (Wz² D)² ≤ (S1 (3 T2 - (B²-1) S1))², and cancel Wz² > 0:
  have hD_sq : ((Wz : Int) ^ 2 * D) ^ 2 ≤ (S1 * (3 * T2 - (B ^ 2 - 1) * S1)) ^ 2 :=
    sq_le_sq_of_nonneg (Int.mul_nonneg (sq_nonneg _) hD) hLegProj
  have hMulS1 : 5 * ((Wz : Int) ^ 2 * D) ^ 2 ≤ 4 * B ^ 4 * S1 ^ 2 * (B * S2 - S1 ^ 2) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hCS_clean (sq_nonneg S1)
    grind
  rw [hS1] at hMulS1
  have hWz2_pos : 0 < (Wz : Int) ^ 2 := by
    have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (Wz : Int)) (by omega) (by omega)
    omega
  have hFinal : (Wz : Int) ^ 2 *
      (4 * B ^ 4 * (Wz : Int) ^ 2 * N ^ 4 + 5 * (Wz : Int) ^ 2 * D ^ 2) ≤
      (Wz : Int) ^ 2 * (4 * B ^ 5 * N ^ 2 * S2) := by grind
  exact Int.le_of_mul_le_mul_left hFinal hWz2_pos

/-- Exact double-counting identity for `binSqSum`:
    `S₂ = ∑_{i ≤ n} ∑_{j ≤ n} max(0, Wz - |z_j - z_i|)`. -/
def fejerKer (Wz : Nat) (d : Int) : Int :=
  if d.natAbs < Wz then (Wz : Int) - (d.natAbs : Int) else 0

theorem binSqSum_eq_pair_fejer (n H Wz : Nat) (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int)) :
    binSqSum n H Wz z =
      sumI (n + 1) (fun i => sumI (n + 1) (fun j => fejerKer Wz (z j - z i))) := by
  unfold binSqSum
  have h1 : sumI (H + Wz) (fun w => (binCount n z Wz w) ^ 2) =
      sumI (H + Wz) (fun w =>
        sumI (n + 1) (fun i => sumI (n + 1) (fun j =>
          if (z i ≤ (w : Int) ∧ (w : Int) < z i + (Wz : Int)) ∧
             (z j ≤ (w : Int) ∧ (w : Int) < z j + (Wz : Int)) then 1 else 0))) := by
    apply sumI_congr; intro w _
    have hsq : (binCount n z Wz w) ^ 2 = binCount n z Wz w * binCount n z Wz w := by grind
    rw [hsq]
    unfold binCount
    rw [← sumI_mul_right]
    apply sumI_congr; intro i _
    rw [← sumI_mul_left]
    apply sumI_congr; intro j _
    split <;> split <;> simp_all
  rw [h1, sumI_swap]
  apply sumI_congr; intro i hi
  rw [sumI_swap]
  apply sumI_congr; intro j hj
  have hzi := hz i (by omega)
  have hzj := hz j (by omega)
  let lo := max (z i).toNat (z j).toNat
  let hi := min ((z i).toNat + Wz) ((z j).toNat + Wz)
  have hlo_cast : (lo : Int) = max (z i) (z j) := by dsimp [lo]; omega
  have hhi_cast : (hi : Int) = min (z i + (Wz : Int)) (z j + (Wz : Int)) := by dsimp [hi]; omega
  have hhi_le : hi ≤ H + Wz := by dsimp [hi]; omega
  by_cases hnon : lo ≤ hi
  · have hsplit : H + Wz = lo + ((hi - lo) + (H + Wz - hi)) := by omega
    rw [sumI_split_eq hsplit, sumI_split]
    have hA : sumI lo (fun w =>
        if (z i ≤ (w : Int) ∧ (w : Int) < z i + (Wz : Int)) ∧
           (z j ≤ (w : Int) ∧ (w : Int) < z j + (Wz : Int)) then (1 : Int) else 0) = 0 := by
      rw [sumI_congr lo _ (fun _ => 0) (fun w hw => by
        have : ¬ ((z i ≤ (w : Int) ∧ (w : Int) < z i + (Wz : Int)) ∧
                  (z j ≤ (w : Int) ∧ (w : Int) < z j + (Wz : Int))) := by omega
        simp [this]), sumI_const]; simp
    have hB : sumI (hi - lo) (fun u =>
        if (z i ≤ ((lo + u : Nat) : Int) ∧ ((lo + u : Nat) : Int) < z i + (Wz : Int)) ∧
           (z j ≤ ((lo + u : Nat) : Int) ∧ ((lo + u : Nat) : Int) < z j + (Wz : Int))
        then (1 : Int) else 0) = ((hi - lo : Nat) : Int) := by
      rw [sumI_congr (hi - lo) _ (fun _ => (1 : Int)) (fun u hu => by split <;> omega), sumI_const]; omega
    have hC : sumI (H + Wz - hi) (fun v =>
        if (z i ≤ ((lo + ((hi - lo) + v) : Nat) : Int) ∧
            ((lo + ((hi - lo) + v) : Nat) : Int) < z i + (Wz : Int)) ∧
           (z j ≤ ((lo + ((hi - lo) + v) : Nat) : Int) ∧
            ((lo + ((hi - lo) + v) : Nat) : Int) < z j + (Wz : Int))
        then (1 : Int) else 0) = 0 := by
      rw [sumI_congr (H + Wz - hi) _ (fun _ => 0) (fun v _ => by split <;> omega), sumI_const]; simp
    rw [hA, hB, hC]
    unfold fejerKer
    split <;> omega
  · have hzero : sumI (H + Wz) (fun w =>
        if (z i ≤ (w : Int) ∧ (w : Int) < z i + (Wz : Int)) ∧
           (z j ≤ (w : Int) ∧ (w : Int) < z j + (Wz : Int)) then (1 : Int) else 0) = 0 := by
      rw [sumI_congr (H + Wz) _ (fun _ => 0) (fun w _ => by
        have : ¬ ((z i ≤ (w : Int) ∧ (w : Int) < z i + (Wz : Int)) ∧
                  (z j ≤ (w : Int) ∧ (w : Int) < z j + (Wz : Int))) := by omega
        simp [this]), sumI_const]; simp
    rw [hzero]
    unfold fejerKer
    have : ¬ ((z j - z i).natAbs < Wz) := by omega
    simp [this]

/-- Count of occurrences of difference `d` among pairs `(i, i + ℓ)` at fixed length `ℓ`. -/
def lenMultAt (n : Nat) (z : Nat → Int) (ℓ : Nat) (d : Int) : Nat :=
  sumN (n + 1 - ℓ) (fun i => if z (i + ℓ) - z i = d then 1 else 0)

/-- Indicator `1` if difference `d` occurs at length `ℓ`, else `0`. -/
def lenHitAt (n : Nat) (z : Nat → Int) (ℓ : Nat) (d : Int) : Nat :=
  if lenMultAt n z ℓ d = 0 then 0 else 1

/-- Collision excess at `(ℓ, d)`: `lenMultAt - lenHitAt`. -/
def lenExcessAt (n : Nat) (z : Nat → Int) (ℓ : Nat) (d : Int) : Nat :=
  lenMultAt n z ℓ d - lenHitAt n z ℓ d

theorem lenHitAt_le_lenMultAt (n : Nat) (z : Nat → Int) (ℓ : Nat) (d : Int) :
    lenHitAt n z ℓ d ≤ lenMultAt n z ℓ d := by
  unfold lenHitAt; split <;> omega

theorem lenMultAt_eq_zero_iff (n : Nat) (z : Nat → Int) (ℓ : Nat) (d : Int) :
    lenMultAt n z ℓ d = 0 ↔ d ∉ lenDiffList n z ℓ := by
  unfold lenMultAt lenDiffList
  rw [List.mem_eraseDups, List.mem_map]
  constructor
  · intro hz ⟨i, hi, heq⟩
    have hi' : i < n + 1 - ℓ := List.mem_range.mp hi
    have h1 : 1 ≤ sumN (n + 1 - ℓ) (fun k => if z (k + ℓ) - z k = d then 1 else 0) := by
      have hge : sumI (n + 1 - ℓ) (fun k => if k = i then (1 : Int) else 0) ≤
          sumI (n + 1 - ℓ) (fun k => if z (k + ℓ) - z k = d then (1 : Int) else 0) :=
        sumI_le (n + 1 - ℓ) _ _ (fun k hk => by
          by_cases hki : k = i
          · subst hki; simp [heq]
          · simp [hki]; split <;> omega)
      rw [sumI_indicator_eq (n + 1 - ℓ) i hi' 1] at hge
      have hcast : (sumN (n + 1 - ℓ) (fun k => if z (k + ℓ) - z k = d then 1 else 0) : Int) =
          sumI (n + 1 - ℓ) (fun k => if z (k + ℓ) - z k = d then (1 : Int) else 0) := by
        rw [sumI_of_nat]; apply sumI_congr; intro k _; split <;> rfl
      omega
    omega
  · intro hnot
    have hall : ∀ i, i < n + 1 - ℓ → (if z (i + ℓ) - z i = d then 1 else 0) = 0 := by
      intro i hi
      by_cases heq : z (i + ℓ) - z i = d
      · exact absurd ⟨i, List.mem_range.mpr hi, heq⟩ hnot
      · simp [heq]
    rw [sumN_congr (n + 1 - ℓ) _ (fun _ => 0) hall]
    clear hall hnot
    induction (n + 1 - ℓ) with
    | zero => rfl
    | succ m ih => simp [sumN, ih]

/-- Summing `lenExcessAt` over any `Nodup` list `D` of differences is bounded by the total
    collisions at length `ℓ`: `∑_{d ∈ D} lenExcessAt n z ℓ d ≤ (n + 1 - ℓ) - lenDiffCount n z ℓ`. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

theorem listSumNat_append (a b : List Nat) :
    listSumNat (a ++ b) = listSumNat a + listSumNat b := by
  induction a with
  | nil => simp [listSumNat]
  | cons x xs ih => simp only [List.cons_append, listSumNat, ih]; omega

theorem listSumNat_map_add {α : Type} (L : List α) (f g : α → Nat) :
    listSumNat (L.map (fun x => f x + g x)) = listSumNat (L.map f) + listSumNat (L.map g) := by
  induction L with
  | nil => simp [listSumNat]
  | cons x xs ih => simp only [List.map_cons, listSumNat, ih]; omega

theorem listSumNat_le_of_pointwise {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : listSumNat (L.map f) ≤ listSumNat (L.map g) := by
  induction L with
  | nil => simp [listSumNat]
  | cons x xs ih =>
    simp only [List.map_cons, listSumNat]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem lenExcess_sum_le_len_coll (n : Nat) (z : Nat → Int) (ℓ : Nat) (D : List Int) (hnd : D.Nodup) :
    listSumNat (D.map (fun d => lenExcessAt n z ℓ d)) ≤ (n + 1 - ℓ) - lenDiffCount n z ℓ := by
  -- Every `d ∈ D` with `d ∉ lenDiffList` contributes `0` to `lenExcessAt`;
  -- split `lenDiffList` into those in `D` and those outside `D`, and note
  -- ∑_{d ∈ lenDiffList} lenMultAt n z ℓ d = n + 1 - ℓ and ∑_{d ∈ lenDiffList} lenHitAt = lenDiffCount!
  let U := lenDiffList n z ℓ
  have hU_nd : U.Nodup := nodup_eraseDups_int _
  -- Step 1: ∑_{d ∈ U} lenMultAt n z ℓ d = n + 1 - ℓ.
  have hSumMult : listSumNat (U.map (fun d => lenMultAt n z ℓ d)) = n + 1 - ℓ := by
    have hgen : ∀ (m : Nat) (L : List Int), L.Nodup →
        (∀ i, i < m → z (i + ℓ) - z i ∈ L) →
        listSumNat (L.map (fun d => sumN m (fun i => if z (i + ℓ) - z i = d then 1 else 0))) = m := by
      intro m
      induction m with
      | zero =>
        intro L hLnd hLcov
        clear hU_nd hLnd hLcov
        induction L with
        | nil => rfl
        | cons _ _ ihL => simp only [List.map_cons, listSumNat, sumN, Nat.zero_add]; exact ihL
      | succ m ih =>
        intro L hLnd hLcov
        have hstep : listSumNat (L.map (fun d =>
            sumN (m + 1) (fun i => if z (i + ℓ) - z i = d then 1 else 0))) =
            listSumNat (L.map (fun d => sumN m (fun i => if z (i + ℓ) - z i = d then 1 else 0))) +
            listSumNat (L.map (fun d => if z (m + ℓ) - z m = d then 1 else 0)) := by
          simp only [sumN]
          exact listSumNat_map_add L _ _
        rw [hstep, ih L hLnd (fun i hi => hLcov i (by omega))]
        -- Show listSumNat (L.map (if x = d then 1 else 0)) = 1 since x ∈ L and L.Nodup:
        have hx : z (m + ℓ) - z m ∈ L := hLcov m (by omega)
        have h1 : ∀ (K : List Int) (x : Int), K.Nodup → x ∈ K →
            listSumNat (K.map (fun d => if x = d then 1 else 0)) = 1 := by
          intro K x hKnd hxK
          induction K with
          | nil => simp at hxK
          | cons a as ihK =>
            rw [List.nodup_cons] at hKnd
            simp only [List.map_cons, listSumNat]
            by_cases hxa : x = a
            · subst hxa
              have hnot : x ∉ as := hKnd.1
              have hz : listSumNat (as.map (fun d => if x = d then 1 else 0)) = 0 := by
                clear ihK hxK hKnd
                induction as with
                | nil => rfl
                | cons b bs ihb =>
                  simp only [List.map_cons, listSumNat]
                  have hne : x ≠ b := fun h => hnot (by simp [h])
                  have hnot' : x ∉ bs := fun hm => hnot (by simp [hm])
                  simp [hne, ihb hnot']
              simp [hz]
            · have hxas : x ∈ as := by
                rcases List.mem_cons.mp hxK with rfl | hm
                · exact absurd rfl hxa
                · exact hm
              simp [hxa, ihK hKnd.2 hxas]
        rw [h1 L (z (m + ℓ) - z m) hLnd hx]
    exact hgen (n + 1 - ℓ) U hU_nd (fun i hi => by
      dsimp [U, lenDiffList]
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨i, List.mem_range.mpr hi, rfl⟩)
  -- Step 2: ∑_{d ∈ U} lenHitAt n z ℓ d = U.length = lenDiffCount n z ℓ.
  have hSumHit : listSumNat (U.map (fun d => lenHitAt n z ℓ d)) = lenDiffCount n z ℓ := by
    have hall1 : ∀ d ∈ U, lenHitAt n z ℓ d = 1 := by
      intro d hd
      have hne : lenMultAt n z ℓ d ≠ 0 := fun hz =>
        (lenMultAt_eq_zero_iff n z ℓ d).mp hz hd
      unfold lenHitAt; simp [hne]
    have hgen : ∀ (K : List Int), (∀ d ∈ K, lenHitAt n z ℓ d = 1) →
        listSumNat (K.map (fun d => lenHitAt n z ℓ d)) = K.length := by
      intro K hK
      induction K with
      | nil => rfl
      | cons a as ihK =>
        simp only [List.map_cons, listSumNat, List.length_cons, hK a (by simp)]
        rw [ihK (fun d hd => hK d (by simp [hd]))]; omega
    exact hgen U hall1
  -- Step 3: ∑_{d ∈ U} lenExcessAt = (n + 1 - ℓ) - lenDiffCount.
  have hSumExcU : listSumNat (U.map (fun d => lenExcessAt n z ℓ d)) =
      (n + 1 - ℓ) - lenDiffCount n z ℓ := by
    have hadd : listSumNat (U.map (fun d => lenExcessAt n z ℓ d)) +
        listSumNat (U.map (fun d => lenHitAt n z ℓ d)) =
        listSumNat (U.map (fun d => lenMultAt n z ℓ d)) := by
      rw [← listSumNat_map_add]
      congr 1
      apply List.map_congr_left
      intro d _
      have := lenHitAt_le_lenMultAt n z ℓ d
      unfold lenExcessAt; omega
    omega
  -- Step 4: ∑_{d ∈ D} lenExcessAt ≤ ∑_{d ∈ U} lenExcessAt (since d ∉ U ⇒ lenExcessAt = 0).
  rw [← hSumExcU]
  have hsub_le : ∀ (A B : List Int), A.Nodup →
      (∀ d ∈ A, d ∉ B → lenExcessAt n z ℓ d = 0) →
      listSumNat (A.map (fun d => lenExcessAt n z ℓ d)) ≤
        listSumNat (B.map (fun d => lenExcessAt n z ℓ d)) := by
    intro A
    induction A with
    | nil => intro B _ _; simp [listSumNat]
    | cons a as ihA =>
      intro B hAnd hzero
      rw [List.nodup_cons] at hAnd
      simp only [List.map_cons, listSumNat]
      by_cases haB : a ∈ B
      · obtain ⟨P, Q, rfl⟩ := List.append_of_mem haB
        have hih := ihA (P ++ Q) hAnd.2 (fun d hd hdn => by
          have hda : d ≠ a := fun h => hAnd.1 (h ▸ hd)
          have hdB : d ∉ P ++ a :: Q := by
            intro hm; simp only [List.mem_append, List.mem_cons] at hm hdn
            rcases hm with h | rfl | h
            · exact hdn (Or.inl h)
            · exact hda rfl
            · exact hdn (Or.inr h)
          exact hzero d (by simp [hd]) hdB)
        simp only [List.map_append, List.map_cons, listSumNat_append, listSumNat] at hih ⊢
        omega
      · have haz : lenExcessAt n z ℓ a = 0 := hzero a (by simp) haB
        have hih := ihA B hAnd.2 (fun d hd hdn => hzero d (by simp [hd]) hdn)
        omega
  exact hsub_le D U hnd (fun d _ hdn => by
    have hz := (lenMultAt_eq_zero_iff n z ℓ d).mpr hdn
    unfold lenExcessAt lenHitAt; simp [hz])

/-- List of differences `d` in `(-(Wz - 1), …, +(Wz - 1))`: mapped from `u < 2 * Wz - 1` via `u - (Wz - 1)`. -/
def diffWindow (Wz : Nat) : List Int :=
  (List.range (2 * Wz - 1)).map (fun u : Nat => (u : Int) - ((Wz - 1 : Nat) : Int))

theorem nodup_diffWindow (Wz : Nat) : (diffWindow Wz).Nodup :=
  nodup_map_of_inj (fun u : Nat => (u : Int) - ((Wz - 1 : Nat) : Int))
    (List.range (2 * Wz - 1)) List.nodup_range (fun a _ b _ h => by omega)

theorem mem_diffWindow (Wz : Nat) (hWz : 1 ≤ Wz) (d : Int) :
    d ∈ diffWindow Wz ↔ d.natAbs < Wz := by
  unfold diffWindow
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have := List.mem_range.mp hu; omega
  · intro hd
    refine ⟨(d + ((Wz - 1 : Nat) : Int)).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Express `2 · ∑_{i < j} fejerKer Wz (z j - z i)` as `2 · ∑_{d ∈ diffWindow Wz} fejerKer Wz d · M(d)`. -/
theorem pair_fejer_by_diff (n Wz : Nat) (hWz : 1 ≤ Wz) (z : Nat → Int) :
    sumI (n + 1) (fun i => sumI (n + 1) (fun j => fejerKer Wz (z j - z i))) =
      ((n + 1 : Nat) : Int) * (Wz : Int) +
      2 * sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) := by
  -- Step 1: Split ∑_{i≤n} ∑_{j≤n} into diagonal (i = j) + 2 * upper triangle (i < j):
  have hSplitDiag : sumI (n + 1) (fun i => sumI (n + 1) (fun j => fejerKer Wz (z j - z i))) =
      ((n + 1 : Nat) : Int) * (Wz : Int) +
      2 * sumI n (fun r => sumI (n - r) (fun i => fejerKer Wz (z (i + (r + 1)) - z i))) := by
    let F : Nat → Nat → Int := fun i j => fejerKer Wz (z j - z i)
    have hFsym : ∀ i j, F j i = F i j := by
      intro i j; dsimp [F, fejerKer]
      have : (z i - z j).natAbs = (z j - z i).natAbs := by omega
      rw [this]
    have hFdiag : ∀ i, F i i = (Wz : Int) := by
      intro i; dsimp [F, fejerKer]
      have : (z i - z i).natAbs = 0 := by simp
      have h0 : 0 < Wz := by omega
      rw [this]; simp [h0]
    have hrow : ∀ i, i < n + 1 →
        sumI (n + 1) (fun j => F i j) =
          sumI i (fun j => F i j) + (Wz : Int) + sumI (n - i) (fun r => F i (i + (r + 1))) := by
      intro i hi
      have e : n + 1 = (i + 1) + (n - i) := by omega
      rw [sumI_split_eq e, sumI_succ, hFdiag i]
      congr 1
      apply sumI_congr; intro r _
      have : i + 1 + r = i + (r + 1) := by omega
      rw [this]
    have htot : sumI (n + 1) (fun i => sumI (n + 1) (fun j => F i j)) =
        sumI (n + 1) (fun i => sumI i (fun j => F i j)) +
        ((n + 1 : Nat) : Int) * (Wz : Int) +
        sumI (n + 1) (fun i => sumI (n - i) (fun r => F i (i + (r + 1)))) := by
      rw [sumI_congr (n + 1) _ _ hrow, sumI_add, sumI_add, sumI_const]
    have hlo_eq_hi : sumI (n + 1) (fun i => sumI i (fun j => F i j)) =
        sumI (n + 1) (fun i => sumI (n - i) (fun r => F i (i + (r + 1)))) := by
      have hlo : sumI (n + 1) (fun i => sumI i (fun j => F i j)) =
          sumI (n + 1) (fun i => sumI (n + 1) (fun j => if j < i then F i j else 0)) := by
        apply sumI_congr; intro i hi
        have e : n + 1 = i + (n + 1 - i) := by omega
        rw [sumI_split_eq e]
        have hA : sumI i (fun j => if j < i then F i j else 0) = sumI i (fun j => F i j) :=
          sumI_congr i _ _ (fun j hj => by simp [hj])
        have hB : sumI (n + 1 - i) (fun d => if i + d < i then F i (i + d) else 0) = 0 := by
          rw [sumI_congr _ _ (fun _ => 0) (fun d _ => by
            have : ¬ (i + d < i) := by omega
            simp [this]), sumI_const]; simp
        rw [hA, hB]; omega
      have hhi : sumI (n + 1) (fun i => sumI (n - i) (fun r => F i (i + (r + 1)))) =
          sumI (n + 1) (fun i => sumI (n + 1) (fun j => if i < j then F i j else 0)) := by
        apply sumI_congr; intro i hi
        have e : n + 1 = (i + 1) + (n - i) := by omega
        rw [sumI_split_eq e]
        have hA : sumI (i + 1) (fun j => if i < j then F i j else 0) = 0 := by
          rw [sumI_congr _ _ (fun _ => 0) (fun j hj => by
            have : ¬ (i < j) := by omega
            simp [this]), sumI_const]; simp
        have hB : sumI (n - i) (fun r => if i < i + 1 + r then F i (i + 1 + r) else 0) =
            sumI (n - i) (fun r => F i (i + (r + 1))) :=
          sumI_congr (n - i) _ _ (fun r _ => by
            have he : i + 1 + r = i + (r + 1) := by omega
            simp [he])
        rw [hA, hB]; omega
      rw [hlo, hhi, sumI_swap]
      apply sumI_congr; intro j _
      apply sumI_congr; intro i _
      by_cases h : j < i
      · simp [h, hFsym]
      · simp [h]
    -- Re-index ∑_{i<n+1} ∑_{r<n-i} F i (i+r+1) = ∑_{r<n} ∑_{i<n-r} F i (i+r+1):
    have hReidx : sumI (n + 1) (fun i => sumI (n - i) (fun r => F i (i + (r + 1)))) =
        sumI n (fun r => sumI (n - r) (fun i => F i (i + (r + 1)))) := by
      have h1 : sumI (n + 1) (fun i => sumI (n - i) (fun r => F i (i + (r + 1)))) =
          sumI (n + 1) (fun i => sumI n (fun r => if r < n - i then F i (i + (r + 1)) else 0)) := by
        apply sumI_congr; intro i hi
        have e : n = (n - i) + (n - (n - i)) := by omega
        rw [sumI_split_eq e]
        have hA : sumI (n - i) (fun r => if r < n - i then F i (i + (r + 1)) else 0) =
            sumI (n - i) (fun r => F i (i + (r + 1))) :=
          sumI_congr _ _ _ (fun r hr => by simp [hr])
        have hB : sumI (n - (n - i)) (fun u => if (n - i) + u < n - i then F i (i + ((n - i) + u + 1)) else 0) = 0 := by
          rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
            have : ¬ ((n - i) + u < n - i) := by omega
            simp [this]), sumI_const]; simp
        rw [hA, hB]; omega
      rw [h1, sumI_swap]
      apply sumI_congr; intro r hr
      have e : n + 1 = (n - r) + (r + 1) := by omega
      rw [sumI_split_eq e]
      have hA : sumI (n - r) (fun i => if r < n - i then F i (i + (r + 1)) else 0) =
          sumI (n - r) (fun i => F i (i + (r + 1))) :=
        sumI_congr _ _ _ (fun i hi => by have hc : r < n - i := (by omega); simp [hc])
      have hB : sumI (r + 1) (fun u => if r < n - ((n - r) + u) then F ((n - r) + u) (((n - r) + u) + (r + 1)) else 0) = 0 := by
        rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
          have : ¬ (r < n - ((n - r) + u)) := by omega
          simp [this]), sumI_const]; simp
      rw [hA, hB]; omega
    rw [hlo_eq_hi, hReidx] at htot; dsimp [F] at htot; rw [htot]; grind
  rw [hSplitDiag]
  congr 1; congr 1
  -- Step 2: Group each length (r + 1)'s sum over i < n - r by difference d = u - (Wz - 1):
  have hSwap : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) =
      sumI n (fun r => sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenMultAt n z (r + 1) d : Int))) := by
    have h1 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) =
        sumI (2 * Wz - 1) (fun u => sumI n (fun r =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * (lenMultAt n z (r + 1) d : Int))) :=
      sumI_congr _ _ _ (fun u _ => (sumI_mul_left _ n _).symm)
    rw [h1, sumI_swap]
  rw [hSwap]
  apply sumI_congr; intro r hr
  -- Show ∑_{i < n - r} fejerKer Wz (z(i+r+1) - z i) = ∑_{u < 2Wz - 1} fejerKer Wz d * lenMultAt:
  have hinner : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * (lenMultAt n z (r + 1) d : Int)) =
      sumI (2 * Wz - 1) (fun u => sumI (n - r) (fun i =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        if z (i + (r + 1)) - z i = d then fejerKer Wz d else 0)) := by
    apply sumI_congr; intro u _
    dsimp only
    unfold lenMultAt
    have he : n + 1 - (r + 1) = n - r := by omega
    rw [he, sumI_of_nat, ← sumI_mul_left]
    apply sumI_congr; intro i _
    split <;> simp
  rw [hinner, sumI_swap]
  apply sumI_congr; intro i _
  let val := z (i + (r + 1)) - z i
  by_cases hlt : val.natAbs < Wz
  · let u0 := (val + ((Wz - 1 : Nat) : Int)).toNat
    have hu0_lt : u0 < 2 * Wz - 1 := by dsimp [u0]; omega
    have hu0_eq : (u0 : Int) - ((Wz - 1 : Nat) : Int) = val := by dsimp [u0]; omega
    have hcon : sumI (2 * Wz - 1) (fun u =>
        if val = (u : Int) - ((Wz - 1 : Nat) : Int) then
          fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) else 0) =
        sumI (2 * Wz - 1) (fun u => if u = u0 then fejerKer Wz val else 0) :=
      sumI_congr _ _ _ (fun u _ => by
        by_cases hu : u = u0
        · subst hu; simp [hu0_eq]
        · have hne : val ≠ (u : Int) - ((Wz - 1 : Nat) : Int) := by omega
          simp [hu, hne])
    rw [hcon, sumI_indicator_eq (2 * Wz - 1) u0 hu0_lt]
  · have hzero : fejerKer Wz val = 0 := by unfold fejerKer; simp [hlt]
    change fejerKer Wz val = _
    rw [hzero]
    symm
    rw [sumI_congr (2 * Wz - 1) _ (fun _ => 0) (fun u hu => by
      have hne : z (i + (r + 1)) - z i ≠ (u : Int) - ((Wz - 1 : Nat) : Int) := by dsimp [val] at hlt; omega
      simp [hne]), sumI_const]; simp

/-- Exact Fejér sum `∑_{|d| < Wz} (Wz - |d|) = Wz²`. -/
theorem sumI_fejer_all (Wz : Nat) (hWz : 1 ≤ Wz) :
    sumI (2 * Wz - 1) (fun u => fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int))) = (Wz : Int) ^ 2 := by
  have hsplit : 2 * Wz - 1 = (Wz - 1) + Wz := by omega
  rw [hsplit, sumI_split]
  have hA : sumI (Wz - 1) (fun u => fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int))) =
      sumI (Wz - 1) (fun u => (u : Int) + 1) :=
    sumI_congr (Wz - 1) _ _ (fun u hu => by
      unfold fejerKer
      have h1 : ((u : Int) - ((Wz - 1 : Nat) : Int)).natAbs = Wz - 1 - u := by omega
      rw [h1]; have h2 : Wz - 1 - u < Wz := by omega
      simp [h2]; omega)
  have hB : sumI Wz (fun v => fejerKer Wz (((Wz - 1 + v : Nat) : Int) - ((Wz - 1 : Nat) : Int))) =
      sumI Wz (fun v => (Wz : Int) - (v : Int)) :=
    sumI_congr Wz _ _ (fun v hv => by
      unfold fejerKer
      have h1 : (((Wz - 1 + v : Nat) : Int) - ((Wz - 1 : Nat) : Int)).natAbs = v := by omega
      rw [h1]; simp [hv])
  rw [hA, hB, sumI_add, sumI_sub, sumI_const, sumI_const]
  have hl1 := sumI_linear (Wz - 1)
  have hl2 := sumI_linear Wz
  have hW1 : ((Wz - 1 : Nat) : Int) = (Wz : Int) - 1 := by omega
  rw [hW1] at hl1 ⊢
  grind

/-- Exact even-only Fejér sum for even `Wz = 2 * W`:
    `∑_{|d| < 2W, d even} (2W - |d|) = 2 W² = Wz² / 2`. -/
theorem sumI_fejer_even (W : Nat) (hW : 1 ≤ W) :
    2 * sumI (2 * (2 * W) - 1) (fun u =>
      let d : Int := (u : Int) - ((2 * W - 1 : Nat) : Int)
      if d % 2 = 0 then fejerKer (2 * W) d else 0) = ((2 * W : Nat) : Int) ^ 2 := by
  -- Even indices in {0, ..., 4W - 2} are u = 2v + 1 (since d = u - (2W - 1) is even iff u is odd!).
  have hlen : 2 * (2 * W) - 1 = 2 * (2 * W - 1) + 1 := by omega
  have hpair : ∀ m : Nat, ∀ g : Nat → Int,
      sumI (2 * m + 1) (fun u => if (u : Int) % 2 = 1 then g u else 0) =
      sumI m (fun v => g (2 * v + 1)) := by
    intro m g
    induction m with
    | zero => simp [sumI]
    | succ m ih =>
      have e : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [e, sumI_succ, sumI_succ, ih]
      have h1 : (((2 * m + 1 : Nat) : Int)) % 2 = 1 := by omega
      have h2 : ¬ ((((2 * m + 1 + 1 : Nat) : Int)) % 2 = 1) := by omega
      simp only [h1, h2, ↓reduceIte, sumI_succ]; omega
  have hcon : sumI (2 * (2 * W) - 1) (fun u =>
      let d : Int := (u : Int) - ((2 * W - 1 : Nat) : Int)
      if d % 2 = 0 then fejerKer (2 * W) d else 0) =
      sumI (2 * (2 * W - 1) + 1) (fun u =>
        if (u : Int) % 2 = 1 then fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0) := by
    rw [hlen]
    apply sumI_congr; intro u _
    have hiff : ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 ↔ (u : Int) % 2 = 1 := by omega
    by_cases h : (u : Int) % 2 = 1
    · simp [h, hiff.mpr h]
    · have h0 : ¬ (((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0) := fun hc => h (hiff.mp hc)
      simp [h, h0]
  rw [hcon, hpair]
  have hdouble : sumI (2 * W - 1) (fun v => fejerKer (2 * W) (((2 * v + 1 : Nat) : Int) - ((2 * W - 1 : Nat) : Int))) =
      2 * sumI (2 * W - 1) (fun v => fejerKer W ((v : Int) - ((W - 1 : Nat) : Int))) := by
    rw [← sumI_mul_left]
    apply sumI_congr; intro v _
    unfold fejerKer
    have habs : (((2 * v + 1 : Nat) : Int) - ((2 * W - 1 : Nat) : Int)).natAbs =
        2 * ((v : Int) - ((W - 1 : Nat) : Int)).natAbs := by omega
    rw [habs]
    by_cases hlt : ((v : Int) - ((W - 1 : Nat) : Int)).natAbs < W
    · have hlt2 : 2 * ((v : Int) - ((W - 1 : Nat) : Int)).natAbs < 2 * W := by omega
      simp [hlt, hlt2]; omega
    · have hlt2 : ¬ (2 * ((v : Int) - ((W - 1 : Nat) : Int)).natAbs < 2 * W) := by omega
      simp [hlt, hlt2]
  rw [hdouble, sumI_fejer_all W hW]
  grind

/-- Helper converting `sumI (2 * Wz - 1)` of `lenExcessAt` to `listSumNat` on `diffWindow Wz`. -/
theorem sumI_diffWindow_eq_listSumNat (Wz : Nat) (f : Int → Nat) :
    sumI (2 * Wz - 1) (fun u => (f ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) =
      (listSumNat ((diffWindow Wz).map f) : Int) := by
  unfold diffWindow
  rw [List.map_map]
  have hgen : ∀ (m : Nat) (g : Nat → Nat),
      sumI m (fun u => (g u : Int)) = (listSumNat ((List.range m).map g) : Int) := by
    intro m g
    induction m with
    | zero => simp [sumI, listSumNat]
    | succ m ih =>
      rw [sumI_succ, ih, List.range_succ, List.map_append, listSumNat_append]
      simp [listSumNat]
  exact hgen (2 * Wz - 1) (fun u => f ((u : Int) - ((Wz - 1 : Nat) : Int)))

/-- **Step 2b (Case A — All-Even `z_k` & Even `Wz = 2W`):**
    If `∀ k ≤ n, 0 ≤ z k ≤ H` and `∀ k ≤ n, z k % 2 = 0`, then for every `W ≥ 1` (`Wz = 2 W`):
      `S₂ ≤ n · Wz² + 2 Wz · C_same + (n + 1) · Wz`. -/
theorem step2_fejer_sameLen_upper_even (n H W : Nat) (hW : 1 ≤ W) (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int))
    (heven : ∀ k, k ≤ n → z k % 2 = 0) :
    binSqSum n H (2 * W) z ≤
      (n : Int) * ((2 * W : Nat) : Int) ^ 2 +
      2 * ((2 * W : Nat) : Int) * (sameLenCollZ n z : Int) +
      ((n + 1 : Nat) : Int) * ((2 * W : Nat) : Int) := by
  let Wz := 2 * W
  have hWz : 1 ≤ Wz := by dsimp [Wz]; omega
  rw [binSqSum_eq_pair_fejer n H Wz z hz, pair_fejer_by_diff n Wz hWz z]
  -- Split lenMultAt = lenHitAt + lenExcessAt for each (r, d):
  have hHitCap : ∀ u, u < 2 * Wz - 1 →
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      sumI n (fun r => (lenHitAt n z (r + 1) d : Int)) ≤ if d % 2 = 0 then (n : Int) else 0 := by
    intro u _
    dsimp only
    by_cases hd : ((u : Int) - ((Wz - 1 : Nat) : Int)) % 2 = 0
    · simp only [hd, ↓reduceIte]
      have h1 : sumI n (fun r => (lenHitAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) ≤
          sumI n (fun _ => (1 : Int)) :=
        sumI_le n _ _ (fun r _ => by unfold lenHitAt; split <;> omega)
      rw [sumI_const] at h1; omega
    · simp only [hd, ↓reduceIte]
      have hall0 : ∀ r, r < n →
          (lenHitAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int) = 0 := by
        intro r hr
        have hmult0 : lenMultAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) = 0 := by
          unfold lenMultAt
          have h0 : ∀ i, i < n + 1 - (r + 1) →
              (if z (i + (r + 1)) - z i = (u : Int) - ((Wz - 1 : Nat) : Int) then 1 else 0) = 0 := by
            intro i hi
            have h1 := heven (i + (r + 1)) (by omega)
            have h2 := heven i (by omega)
            have hne : z (i + (r + 1)) - z i ≠ (u : Int) - ((Wz - 1 : Nat) : Int) := by omega
            simp [hne]
          rw [sumN_congr _ _ (fun _ => 0) h0]
          clear h0
          induction (n + 1 - (r + 1)) with
          | zero => rfl
          | succ m ih => simp [sumN, ih]
        unfold lenHitAt; simp [hmult0]
      rw [sumI_congr n _ (fun _ => 0) hall0, sumI_const]; simp
  -- Bound the sum over u:
  have hMain : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) ≤
      (n : Int) * sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        if d % 2 = 0 then fejerKer Wz d else 0) +
      (Wz : Int) * (sameLenCollZ n z : Int) := by
    have hsplit : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) =
        sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenHitAt n z (r + 1) d : Int))) +
        sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) := by
      rw [← sumI_add]
      apply sumI_congr; intro u _
      have he : sumI n (fun r => (lenMultAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) =
          sumI n (fun r => (lenHitAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) +
          sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) := by
        rw [← sumI_add]
        apply sumI_congr; intro r _
        have hle := lenHitAt_le_lenMultAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int))
        unfold lenExcessAt; omega
      dsimp only; rw [he, Int.mul_add]
    rw [hsplit]
    have hPart1 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenHitAt n z (r + 1) d : Int))) ≤
        (n : Int) * sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          if d % 2 = 0 then fejerKer Wz d else 0) := by
      rw [← sumI_mul_left]
      apply sumI_le; intro u hu
      have hfk_nn : 0 ≤ fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) := by
        unfold fejerKer; split <;> omega
      have h1 := Int.mul_le_mul_of_nonneg_left (hHitCap u hu) hfk_nn
      dsimp only at h1 ⊢
      by_cases hmod : ((u : Int) - ((Wz - 1 : Nat) : Int)) % 2 = 0
      · simp only [hmod, ↓reduceIte] at h1 ⊢; grind
      · simp only [hmod, ↓reduceIte] at h1 ⊢; omega
    have hPart2 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) ≤
        (Wz : Int) * (sameLenCollZ n z : Int) := by
      have h1 : sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) ≤
          (Wz : Int) * sumI (2 * Wz - 1) (fun u =>
            sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int))) := by
        rw [← sumI_mul_left]
        apply sumI_le; intro u _
        have hfk_le : fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) ≤ (Wz : Int) := by
          unfold fejerKer; split <;> omega
        have hnn : 0 ≤ sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) :=
          sumI_nonneg n _ (fun _ _ => by omega)
        exact Int.mul_le_mul_of_nonneg_right hfk_le hnn
      rw [sumI_swap] at h1
      have h2 : sumI n (fun r => sumI (2 * Wz - 1) (fun u =>
          (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int))) ≤
          (sameLenCollZ n z : Int) := by
        rw [← sumN_sameLenColl n z, sumI_of_nat]
        apply sumI_le; intro r hr
        rw [sumI_diffWindow_eq_listSumNat Wz (fun d => lenExcessAt n z (r + 1) d)]
        have hle := lenExcess_sum_le_len_coll n z (r + 1) (diffWindow Wz) (nodup_diffWindow Wz)
        have he : n + 1 - (r + 1) = n - r := by omega
        omega
      exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (by omega))
    omega
  have hfe := sumI_fejer_even W hW
  dsimp [Wz] at hMain ⊢
  have h2M := Int.mul_le_mul_of_nonneg_left hMain (by omega : (0 : Int) ≤ 2)
  have hrew : 2 * ((n : Int) * sumI (2 * (2 * W) - 1) (fun u =>
      if ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 then
        fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0)) =
      (n : Int) * ((2 * W : Nat) : Int) ^ 2 := by
    calc 2 * ((n : Int) * _)
        = (n : Int) * (2 * sumI (2 * (2 * W) - 1) (fun u =>
            if ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 then
              fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0)) := by grind
      _ = (n : Int) * ((2 * W : Nat) : Int) ^ 2 := by rw [hfe]
  have h2mul : 2 * ((n : Int) * sumI (2 * (2 * W) - 1) (fun u =>
      if ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 then
        fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0) +
      2 * (W : Int) * (sameLenCollZ n z : Int)) =
      (n : Int) * (2 * (W : Int)) ^ 2 +
      2 * (2 * (W : Int)) * (sameLenCollZ n z : Int) := by
    have hcast : ((2 * W : Nat) : Int) = 2 * (W : Int) := by omega
    rw [Int.mul_add, hrew, hcast]; grind
  rw [h2mul] at h2M
  omega

/-- **Step 2b (Case B — Alternating-Parity `z_k ≡ k (mod 2)` & Even `n = 2m`):**
    If `n % 2 = 0`, `∀ k ≤ n, 0 ≤ z k ≤ H`, and `∀ k ≤ n, (z k - (k : Int)) % 2 = 0`,
    then for EVERY `Wz ≥ 1`:
      `S₂ ≤ n · Wz² + 2 Wz · C_same + (n + 1) · Wz`. -/
theorem step2_fejer_sameLen_upper_parity (n H Wz : Nat) (hn : n % 2 = 0) (hWz : 1 ≤ Wz)
    (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int))
    (hpar : ∀ k, k ≤ n → (z k - (k : Int)) % 2 = 0) :
    binSqSum n H Wz z ≤
      (n : Int) * (Wz : Int) ^ 2 +
      2 * (Wz : Int) * (sameLenCollZ n z : Int) +
      ((n + 1 : Nat) : Int) * (Wz : Int) := by
  rw [binSqSum_eq_pair_fejer n H Wz z hz, pair_fejer_by_diff n Wz hWz z]
  -- Every difference d ∈ Z forces (r + 1) ≡ d (mod 2), so at most n / 2 lengths r < n can hit d!
  have hHitCap : ∀ d : Int, sumI n (fun r => (lenHitAt n z (r + 1) d : Int)) ≤ ((n / 2 : Nat) : Int) := by
    intro d
    have hpt : ∀ r, r < n →
        (lenHitAt n z (r + 1) d : Int) ≤ if (((r + 1 : Nat) : Int) - d) % 2 = 0 then 1 else 0 := by
      intro r hr
      by_cases hp : (((r + 1 : Nat) : Int) - d) % 2 = 0
      · simp only [hp, ↓reduceIte]; unfold lenHitAt; split <;> omega
      · simp only [hp, ↓reduceIte]
        have hm0 : lenMultAt n z (r + 1) d = 0 := by
          unfold lenMultAt
          have h0 : ∀ i, i < n + 1 - (r + 1) → (if z (i + (r + 1)) - z i = d then 1 else 0) = 0 := by
            intro i hi
            have h1 := hpar (i + (r + 1)) (by omega)
            have h2 := hpar i (by omega)
            have hne : z (i + (r + 1)) - z i ≠ d := by omega
            simp [hne]
          rw [sumN_congr _ _ (fun _ => 0) h0]
          clear h0
          induction (n + 1 - (r + 1)) with
          | zero => rfl
          | succ m ih => simp [sumN, ih]
        unfold lenHitAt; simp [hm0]
    have h1 := sumI_le n _ _ hpt
    -- Count how many r < 2m satisfy ((r + 1) - d) % 2 = 0: exactly m = n / 2!
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [sumI_parity_half m d] at h1
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]; exact h1
  have hMain : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) ≤
      ((n / 2 : Nat) : Int) * (Wz : Int) ^ 2 + (Wz : Int) * (sameLenCollZ n z : Int) := by
    have hsplit : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenMultAt n z (r + 1) d : Int))) =
        sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenHitAt n z (r + 1) d : Int))) +
        sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) := by
      rw [← sumI_add]
      apply sumI_congr; intro u _
      have he : sumI n (fun r => (lenMultAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) =
          sumI n (fun r => (lenHitAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) +
          sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) := by
        rw [← sumI_add]
        apply sumI_congr; intro r _
        have hle := lenHitAt_le_lenMultAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int))
        unfold lenExcessAt; omega
      dsimp only; rw [he, Int.mul_add]
    rw [hsplit]
    have hPart1 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenHitAt n z (r + 1) d : Int))) ≤
        ((n / 2 : Nat) : Int) * (Wz : Int) ^ 2 := by
      have h1 : sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenHitAt n z (r + 1) d : Int))) ≤
          sumI (2 * Wz - 1) (fun u =>
            fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) * ((n / 2 : Nat) : Int)) :=
        sumI_le _ _ _ (fun u _ =>
          Int.mul_le_mul_of_nonneg_left (hHitCap _) (by unfold fejerKer; split <;> omega))
      rw [sumI_mul_right, sumI_fejer_all Wz hWz] at h1
      grind
    have hPart2 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) ≤
        (Wz : Int) * (sameLenCollZ n z : Int) := by
      have h1 : sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          fejerKer Wz d * sumI n (fun r => (lenExcessAt n z (r + 1) d : Int))) ≤
          (Wz : Int) * sumI (2 * Wz - 1) (fun u =>
            sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int))) := by
        rw [← sumI_mul_left]
        apply sumI_le; intro u _
        have hfk_le : fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) ≤ (Wz : Int) := by
          unfold fejerKer; split <;> omega
        have hnn : 0 ≤ sumI n (fun r => (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) :=
          sumI_nonneg n _ (fun _ _ => by omega)
        exact Int.mul_le_mul_of_nonneg_right hfk_le hnn
      rw [sumI_swap] at h1
      have h2 : sumI n (fun r => sumI (2 * Wz - 1) (fun u =>
          (lenExcessAt n z (r + 1) ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int))) ≤
          (sameLenCollZ n z : Int) := by
        rw [← sumN_sameLenColl n z, sumI_of_nat]
        apply sumI_le; intro r hr
        rw [sumI_diffWindow_eq_listSumNat Wz (fun d => lenExcessAt n z (r + 1) d)]
        have hle := lenExcess_sum_le_len_coll n z (r + 1) (diffWindow Wz) (nodup_diffWindow Wz)
        have he : n + 1 - (r + 1) = n - r := by omega
        omega
      exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (by omega))
    omega
  have h2half : 2 * ((n / 2 : Nat) : Int) = (n : Int) := by omega
  have h2M := Int.mul_le_mul_of_nonneg_left hMain (by omega : (0 : Int) ≤ 2)
  have h2mul : 2 * (((n / 2 : Nat) : Int) * (Wz : Int) ^ 2 + (Wz : Int) * (sameLenCollZ n z : Int)) =
      (n : Int) * (Wz : Int) ^ 2 + 2 * (Wz : Int) * (sameLenCollZ n z : Int) := by
    rw [Int.mul_add, ← Int.mul_assoc, h2half]; grind
  omega

/-! ## Section 5: Master Pinch Closures, Permutations (`#34` & All `A v + B`), & Compressed Costas -/

/-- Exact integer closure for **minimal drift** `H ≤ n` (`n ≥ 800`):
    if `Step 1` and `Step 2` hold for `z` on `[0, H]` with `H ≤ n`, then `500 · C_same ≥ n²`. -/
theorem pinch_closure_half (n H : Nat) (hn : 800 ≤ n) (hH : H ≤ n) (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int))
    (hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0)
    (hS2_up : ∀ W : Nat, 1 ≤ W →
      binSqSum n H (2 * W) z ≤
        (n : Int) * ((2 * W : Nat) : Int) ^ 2 +
        2 * ((2 * W : Nat) : Int) * (sameLenCollZ n z : Int) +
        ((n + 1 : Nat) : Int) * ((2 * W : Nat) : Int)) :
    n * n ≤ 500 * sameLenCollZ n z := by
  apply Nat.le_of_not_lt
  intro hlt
  let C : Int := (sameLenCollZ n z : Int)
  let N : Int := ((n + 1 : Nat) : Int)
  let L : Nat := n / 10
  let W : Nat := n / 40
  let Wz : Nat := 2 * W
  have hL_lo : 80 ≤ L := by dsimp [L]; omega
  have hL_hi : 10 * L ≤ n ∧ n < 10 * L + 10 := by dsimp [L]; omega
  have hW_lo : 20 ≤ W := by dsimp [W]; omega
  have hWz_bounds : 20 * Wz ≤ n ∧ n < 20 * Wz + 40 := by dsimp [Wz, W]; omega
  have hC_hi : 500 * C < (n : Int) ^ 2 := by
    dsimp [C]; have : (n : Int) ^ 2 = ((n * n : Nat) : Int) := by rw [Int.natCast_mul]; grind
    omega
  -- 1. Apply Step 1 with L = n / 10:
  let WL : Int := ((L * (L - 1) / 2 : Nat) : Int)
  let sumR : Int := (((L - 1) * L * (L - 2) / 6 : Nat) : Int)
  let ML : Int := WL * (n : Int) - sumR - ((L - 1 : Nat) : Int) * C
  have h2WL : 2 * WL = (L : Int) * ((L : Int) - 1) := two_mul_half_tri L (by omega)
  have h6sumR : 6 * sumR = (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := six_mul_sixth_triple L (by omega)
  have hWL_pos : 0 < WL := by
    have : 80 * 79 ≤ (L : Int) * ((L : Int) - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- Linear lower bound: 1000 * ML ≥ 923 * n * WL (actually ≥ 925 * n * WL!)
  have hML_lb : 924 * (n : Int) * WL ≤ 1000 * ML := by
    -- 3 * sumR = WL * (L - 2), so 1000 * sumR ≤ 34 * n * WL (since 1000*(L-2) ≤ 100*n ≤ 102*n = 3*34*n)
    have hsumR_ub : 1000 * sumR ≤ 34 * (n : Int) * WL := by
      have h1 : 3 * sumR = WL * ((L : Int) - 2) := by grind
      have h2 : 1000 * ((L : Int) - 2) ≤ 102 * (n : Int) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ WL)
      grind
    -- (L - 1) * C: 500 * ((L - 1) * C) ≤ (L - 1) * n^2; and 2 * WL = L * (L - 1), so
    -- 42 * n * WL = 21 * n * L * (L - 1); need 1000 * (L - 1) * C ≤ 42 * n * WL, i.e., 2 * n^2 ≤ 21 * n * L
    -- Check: 21 * L ≥ 21 * (n - 9) / 10 = 2.1 n - 18.9 ≥ 2.0 n for n ≥ 800! Exact!
    have hLC_ub : 1000 * ((L - 1 : Nat) : Int) * C ≤ 42 * (n : Int) * WL := by
      have h1 : 1000 * ((L - 1 : Nat) : Int) * C ≤ 2 * ((L - 1 : Nat) : Int) * (n : Int) ^ 2 := by
        have hmul := Int.mul_le_mul_of_nonneg_left (by omega : 500 * C ≤ (n : Int) ^ 2)
          (by omega : (0 : Int) ≤ 2 * ((L - 1 : Nat) : Int))
        grind
      have h2 : 2 * (n : Int) ≤ 21 * (L : Int) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_left h2
        (Int.mul_nonneg (by omega : (0 : Int) ≤ ((L - 1 : Nat) : Int)) (by omega : (0 : Int) ≤ (n : Int)))
      have hL1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
      have h4 : 2 * ((L - 1 : Nat) : Int) * (n : Int) ^ 2 = (((L - 1 : Nat) : Int) * (n : Int)) * (2 * (n : Int)) := by grind
      have h5 : (((L - 1 : Nat) : Int) * (n : Int)) * (21 * (L : Int)) = 21 * (n : Int) * ((L : Int) * ((L : Int) - 1)) := by
        rw [hL1]; grind
      have h6 : 21 * (n : Int) * ((L : Int) * ((L : Int) - 1)) = 42 * (n : Int) * WL := by
        rw [← h2WL]; grind
      omega
    have hsum : 924 * (n : Int) * WL + 34 * (n : Int) * WL + 42 * (n : Int) * WL = 1000 * (WL * (n : Int)) := by grind
    have h2 : 1000 * (((L - 1 : Nat) : Int) * C) = 1000 * ((L - 1 : Nat) : Int) * C := by grind
    dsimp [ML]; omega
  have hML_nn : 0 ≤ ML := by
    have : 0 ≤ 924 * (n : Int) * WL := Int.mul_nonneg (by omega) (by omega)
    omega
  have hSt1 := step1_cyclic_variance_lower n L (by omega) (by omega) z hstep2 hML_nn
  -- Derive 1000 * Vz ≥ 128 * N^4 (in fact ≥ 129 * N^4!):
  have hVz_lb : 128 * N ^ 4 ≤ 1000 * varNum n z := by
    -- From hML_lb: 924^3 * n^3 * WL^3 ≤ 1000^3 * ML^3.
    have hM3 := cube_le_cube_of_nonneg (Int.mul_nonneg (by omega) (by omega)) hML_lb
    have hM3' : 924 ^ 3 * (n : Int) ^ 3 * WL ^ 3 ≤ 1000 ^ 3 * ML ^ 3 := by grind
    have hS1_mul := Int.mul_le_mul_of_nonneg_left hSt1 (by omega : (0 : Int) ≤ (1000 : Int) ^ 3)
    -- Bound 1000^3 * (N * WL^3 * n) + 1000^3 * 3 * L^2 * WL^2 * Vz ≥ N * 924^3 * n^3 * WL^3.
    -- Cancel WL^2 > 0!
    have hWL2_pos : 0 < WL ^ 2 := by
      have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := WL) (by omega) (by omega); omega
    have hCancel : N * (924 ^ 3 * (n : Int) ^ 3 - 1000 ^ 3 * (n : Int)) * WL ≤
        3 * 1000 ^ 3 * (L : Int) ^ 2 * varNum n z := by
      have hcomb : WL ^ 2 * (N * (924 ^ 3 * (n : Int) ^ 3 - 1000 ^ 3 * (n : Int)) * WL) ≤
          WL ^ 2 * (3 * 1000 ^ 3 * (L : Int) ^ 2 * varNum n z) := by
        have hNm := Int.mul_le_mul_of_nonneg_left hM3' (by omega : 0 ≤ N)
        dsimp [N, WL, sumR, ML] at hS1_mul hNm ⊢
        grind
      exact Int.le_of_mul_le_mul_left hcomb hWL2_pos
    -- Now use 160 * WL ≥ 79 * L^2 (since 2 * WL = L*(L-1) and 80 ≤ L ⇒ 80*(L-1) ≥ 79*L):
    have hWL_L2 : 79 * (L : Int) ^ 2 ≤ 160 * WL := by
      have h1 : 79 * (L : Int) ≤ 80 * ((L : Int) - 1) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (L : Int))
      grind
    -- And 800^3 * N^3 ≤ 801^3 * n^3 (since 800*(n+1) ≤ 801*n for n ≥ 800):
    have hN_n : 800 * N ≤ 801 * (n : Int) := by dsimp [N]; omega
    have hN3_n3 : 800 ^ 3 * N ^ 3 ≤ 801 ^ 3 * (n : Int) ^ 3 := by
      have := cube_le_cube_of_nonneg (by dsimp [N]; omega) hN_n
      grind
    -- Also 1000^3 * n ≤ 1563 * n^3 (since n^2 ≥ 640000 and 1563 * 640000 = 1000320000 > 10^9):
    have hn_n3 : 1000 ^ 3 * (n : Int) ≤ 1563 * (n : Int) ^ 3 := by
      have hn2 : 640000 ≤ (n : Int) ^ 2 := by
        have := sq_le_sq_of_nonneg (a := (800 : Int)) (b := (n : Int)) (by omega) (by omega); omega
      have := Int.mul_le_mul_of_nonneg_left (by omega : (1000 : Int) ^ 3 ≤ 1563 * (n : Int) ^ 2)
        (by omega : (0 : Int) ≤ (n : Int))
      grind
    -- So (924^3 - 1563) * n^3 = 788887461 * n^3 ≤ 924^3 * n^3 - 1000^3 * n!
    -- Multiply by 79 * L^2 ≤ 160 * WL and cancel L^2 > 0:
    have hL2_pos : 0 < (L : Int) ^ 2 := by
      have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (L : Int)) (by omega) (by omega); omega
    have hcoef_nn : 0 ≤ 924 ^ 3 * (n : Int) ^ 3 - 1000 ^ 3 * (n : Int) := by
      have hn3_nn : 0 ≤ (n : Int) ^ 3 := by
        have heq : (n : Int) ^ 3 = (n : Int) ^ 2 * (n : Int) := by grind
        rw [heq]; exact Int.mul_nonneg (sq_nonneg _) (by omega)
      omega
    have hStepA : N * (788887461 * (n : Int) ^ 3) * (79 * (L : Int) ^ 2) ≤
        160 * (3 * 1000 ^ 3 * (L : Int) ^ 2 * varNum n z) := by
      have h1 : 788887461 * (n : Int) ^ 3 ≤ 924 ^ 3 * (n : Int) ^ 3 - 1000 ^ 3 * (n : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by dsimp [N]; omega : 0 ≤ N)
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ 79 * (L : Int) ^ 2)
      have h4 := Int.mul_le_mul_of_nonneg_left hWL_L2 (Int.mul_nonneg (by omega : 0 ≤ N) hcoef_nn)
      have h5 := Int.mul_le_mul_of_nonneg_left hCancel (by omega : (0 : Int) ≤ 160)
      grind
    have hStepB : (L : Int) ^ 2 * (788887461 * 79 * N * (n : Int) ^ 3) ≤
        (L : Int) ^ 2 * (480 * 1000 ^ 3 * varNum n z) := by grind
    have hStepC := Int.le_of_mul_le_mul_left hStepB hL2_pos
    -- Plug in 800^3 * N^3 ≤ 801^3 * n^3:
    -- 788887461 * 79 * 800^3 = 31908926237184000000
    -- vs 480 * 1000^3 * 801^3 * (128 / 1000) = 480 * 10^6 * 513922401 * 128 = 31575392317440000000!
    -- 319089... > 315753... -> pure integer arithmetic!
    have hFinalV : 801 ^ 3 * (480 * 1000 ^ 2) * (128 * N ^ 4) ≤
        801 ^ 3 * (480 * 1000 ^ 2) * (1000 * varNum n z) := by
      have hmul1 := Int.mul_le_mul_of_nonneg_left hStepC (by omega : (0 : Int) ≤ 801 ^ 3)
      have hmul2 := Int.mul_le_mul_of_nonneg_left hN3_n3 (by dsimp [N]; omega : 0 ≤ 788887461 * 79 * N)
      have hN4_nn : 0 ≤ N ^ 4 := by
        have : N ^ 4 = (N ^ 2) ^ 2 := by grind
        rw [this]; exact sq_nonneg _
      have hnum : ((801 : Int) ^ 3 * (480 * 1000 ^ 2) * 128) ≤ 788887461 * 79 * 800 ^ 3 := by decide
      have hmul3 := Int.mul_le_mul_of_nonneg_right hnum hN4_nn
      grind
    exact Int.le_of_mul_le_mul_left hFinalV (by omega)
  -- 2. Apply Step 2 with W = n / 40 (Wz = 2 * W):
  let B : Int := ((H + Wz : Nat) : Int)
  have hB_le : 20 * B ≤ 21 * N := by dsimp [B, N, Wz, W]; omega
  have hB_pos : 0 < B := by dsimp [B, Wz, W]; omega
  have hWz_lo : 22 * (Wz : Int) ≥ (n : Int) := by dsimp [Wz, W]; omega
  have hN4_nn : 0 ≤ N ^ 4 := by have hq : N ^ 4 = (N ^ 2) ^ 2 := (by grind); rw [hq]; exact sq_nonneg _
  have hD_lb : 433 * N ^ 4 ≤ 1000 * (12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2) := by
    have hB2 : 400 * B ^ 2 ≤ 441 * N ^ 2 := by
      have := sq_le_sq_of_nonneg (by omega : 0 ≤ 20 * B) hB_le; grind
    have hB2N2 : 400 * (B ^ 2 * N ^ 2) ≤ 441 * N ^ 4 := by
      have := Int.mul_le_mul_of_nonneg_right hB2 (sq_nonneg N); grind
    have hWz2N2 : 0 ≤ (Wz : Int) ^ 2 * N ^ 2 := Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdist : (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2 = B ^ 2 * N ^ 2 - (Wz : Int) ^ 2 * N ^ 2 := by grind
    omega
  have hD_nn : 0 ≤ 12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2 := by omega
  have hSt2 := step2_fejer_legendre_lower n H Wz (by dsimp [Wz, W]; omega) (by dsimp [Wz, W]; omega) z hz hD_nn
  have hUp2 := hS2_up W (by dsimp [W]; omega)
  -- Upper bound S2 ≤ (1120 / 1000) * n * Wz^2 (actually ≤ 1.117 * n * Wz^2):
  have hS2_ub : 1000 * binSqSum n H Wz z ≤ 1118 * (n : Int) * (Wz : Int) ^ 2 := by
    -- 2 * Wz * C < 2 * Wz * (n^2 / 500) ≤ 2 * Wz * (22 * Wz * n / 500) = 88/1000 * n * Wz^2
    have h2C : 1000 * (2 * (Wz : Int) * C) ≤ 88 * (n : Int) * (Wz : Int) ^ 2 := by
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 500 * C ≤ (n : Int) ^ 2)
        (by omega : (0 : Int) ≤ 4 * (Wz : Int))
      have h2 := Int.mul_le_mul_of_nonneg_left hWz_lo
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 4 * (Wz : Int)) (by omega : (0 : Int) ≤ (n : Int)))
      grind
    -- (n + 1) * Wz ≤ (30 / 1000) * n * Wz^2 (since Wz ≥ 40 and 1000*(n+1) ≤ 30*40*n = 1200*n for n ≥ 800!):
    have hDiag : 1000 * (N * (Wz : Int)) ≤ 30 * (n : Int) * (Wz : Int) ^ 2 := by
      have h1 : 1000 * N ≤ 1200 * (n : Int) := by dsimp [N]; omega
      have h2 : 40 ≤ (Wz : Int) := by dsimp [Wz, W]; omega
      have h3 : 1200 * (n : Int) ≤ 30 * (n : Int) * (Wz : Int) := by
        have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ 30 * (n : Int))
        grind
      have h4 := Int.mul_le_mul_of_nonneg_right (by omega : 1000 * N ≤ 30 * (n : Int) * (Wz : Int))
        (by omega : (0 : Int) ≤ (Wz : Int))
      grind
    change binSqSum n H Wz z ≤ (n : Int) * (Wz : Int) ^ 2 + 2 * (Wz : Int) * C + N * (Wz : Int) at hUp2
    have hsum : 1000 * ((n : Int) * (Wz : Int) ^ 2) + 88 * (n : Int) * (Wz : Int) ^ 2 + 30 * (n : Int) * (Wz : Int) ^ 2 =
        1118 * (n : Int) * (Wz : Int) ^ 2 := by grind
    omega
  have hD2 := sq_le_sq_of_nonneg (by omega : 0 ≤ 433 * N ^ 4) hD_lb
  have hWz2_pos : 0 < (Wz : Int) ^ 2 := by
    have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (Wz : Int)) (by omega) (by dsimp [Wz, W]; omega)
    omega
  have hB4_nn : 0 ≤ B ^ 4 := by
    have hq : B ^ 4 = (B ^ 2) ^ 2 := (by grind); rw [hq]; exact sq_nonneg _
  have hS2_N : 1000 * binSqSum n H Wz z ≤ 1118 * N * (Wz : Int) ^ 2 := by
    have := Int.mul_le_mul_of_nonneg_right (by dsimp [N]; omega : 1118 * (n : Int) ≤ 1118 * N) (sq_nonneg (Wz : Int))
    omega
  have hElim : 4000000 * B ^ 4 * N ^ 4 + 937445 * N ^ 8 ≤ 4472000 * B ^ 5 * N ^ 3 := by
    have hmul_st2 := Int.mul_le_mul_of_nonneg_left hSt2 (by omega : (0 : Int) ≤ 1000000)
    have hmul_ub := Int.mul_le_mul_of_nonneg_left hS2_N
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 4000) (Int.mul_nonneg hB4_nn (by omega : 0 ≤ B)))
        (sq_nonneg N))
    have hcomb : (Wz : Int) ^ 2 * (4000000 * B ^ 4 * N ^ 4 + 937445 * N ^ 8) ≤
        (Wz : Int) ^ 2 * (4472000 * B ^ 5 * N ^ 3) := by
      have h5D2 : 937445 * N ^ 8 ≤
          5 * (1000 * (12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2)) ^ 2 := by
        have h1 : 937445 = 5 * 433 ^ 2 := by decide
        have h2 : (433 * N ^ 4) ^ 2 = 433 ^ 2 * N ^ 8 := by grind
        grind
      have h5D2' := Int.mul_le_mul_of_nonneg_left h5D2 (sq_nonneg (Wz : Int))
      dsimp [B, N, Wz, W] at hmul_st2 hmul_ub h5D2' ⊢
      grind
    exact Int.le_of_mul_le_mul_left hcomb hWz2_pos
  have hDiff : 937445 * N ^ 8 ≤ B ^ 4 * N ^ 3 * (4472000 * B - 4000000 * N) := by grind
  have hLin : 4472000 * B - 4000000 * N ≤ 695600 * N := by omega
  have hB4_ub : 160000 * B ^ 4 ≤ 194481 * N ^ 4 := by
    have h2 := sq_le_sq_of_nonneg (by omega : 0 ≤ 20 * B) hB_le
    have h4 := sq_le_sq_of_nonneg (sq_nonneg (20 * B)) h2
    grind
  have hN3_nn : 0 ≤ N ^ 3 := by
    have heq : N ^ 3 = N ^ 2 * N := by grind
    rw [heq]; exact Int.mul_nonneg (sq_nonneg N) (by omega)
  have hBound : 160000 * (B ^ 4 * N ^ 3 * (4472000 * B - 4000000 * N)) ≤
      194481 * 695600 * N ^ 8 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hLin (Int.mul_nonneg hB4_nn hN3_nn)
    have h2 := Int.mul_le_mul_of_nonneg_right hB4_ub (Int.mul_nonneg hN3_nn (by dsimp [N]; omega : 0 ≤ 695600 * N))
    grind
  have hN8_pos : 0 < N ^ 8 := by
    have h1 : 1 ≤ N := by dsimp [N]; omega
    have h2 := sq_le_sq_of_nonneg (by omega) h1
    have h4 := sq_le_sq_of_nonneg (by omega) h2
    have h8 := sq_le_sq_of_nonneg (by omega) h4
    grind
  have hContra : 160000 * 937445 * N ^ 8 ≤ 194481 * 695600 * N ^ 8 := by grind
  -- 160000 * 937445 = 149991200000 > 135280983600 = 194481 * 695600!
  have hStrict : ((194481 : Int) * 695600) < 160000 * 937445 := by decide
  have := Int.mul_lt_mul_of_pos_right hStrict hN8_pos
  omega

/-- Exact integer closure for **general compressed drift `100 · H ≤ 118 · n`** (`K/n ≤ 0.59`,
    `n ≥ 100000`): if `Step 1` and `Step 2` hold, then `1000000 · C_same ≥ n²`. -/
theorem pinch_closure_59 (n H : Nat) (hn : 100000 ≤ n) (hH : 100 * H ≤ 118 * n) (z : Nat → Int)
    (hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int))
    (hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0)
    (hS2_up : ∀ W : Nat, 1 ≤ W →
      binSqSum n H (2 * W) z ≤
        (n : Int) * ((2 * W : Nat) : Int) ^ 2 +
        2 * ((2 * W : Nat) : Int) * (sameLenCollZ n z : Int) +
        ((n + 1 : Nat) : Int) * ((2 * W : Nat) : Int)) :
    n * n ≤ 1000000 * sameLenCollZ n z := by
  apply Nat.le_of_not_lt
  intro hlt
  let C : Int := (sameLenCollZ n z : Int)
  let N : Int := ((n + 1 : Nat) : Int)
  let L : Nat := n / 200
  let W : Nat := n / 200
  let Wz : Nat := 2 * W
  have hL_lo : 500 ≤ L := by dsimp [L]; omega
  have hL_hi : 200 * L ≤ n ∧ n < 200 * L + 200 := by dsimp [L]; omega
  have hW_lo : 500 ≤ W := by dsimp [W]; omega
  have hWz_bounds : 100 * Wz ≤ n ∧ n < 100 * Wz + 200 := by dsimp [Wz, W]; omega
  have hC_hi : 1000000 * C < (n : Int) ^ 2 := by
    dsimp [C]; have : (n : Int) ^ 2 = ((n * n : Nat) : Int) := by rw [Int.natCast_mul]; grind
    omega
  -- 1. Step 1 with L = n / 200:
  let WL : Int := ((L * (L - 1) / 2 : Nat) : Int)
  let sumR : Int := (((L - 1) * L * (L - 2) / 6 : Nat) : Int)
  let ML : Int := WL * (n : Int) - sumR - ((L - 1 : Nat) : Int) * C
  have h2WL : 2 * WL = (L : Int) * ((L : Int) - 1) := two_mul_half_tri L (by omega)
  have h6sumR : 6 * sumR = (L : Int) * ((L : Int) - 1) * ((L : Int) - 2) := six_mul_sixth_triple L (by omega)
  have hWL_pos : 0 < WL := by
    have : 500 * 499 ≤ (L : Int) * ((L : Int) - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- Lower bound 10000 * ML ≥ 9978 * n * WL:
  have hML_lb : 9978 * (n : Int) * WL ≤ 10000 * ML := by
    have hsumR_ub : 10000 * sumR ≤ 17 * (n : Int) * WL := by
      have h1 : 3 * sumR = WL * ((L : Int) - 2) := by grind
      have h2 : 10000 * ((L : Int) - 2) ≤ 51 * (n : Int) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ WL)
      grind
    have hLC_ub : 10000 * ((L - 1 : Nat) : Int) * C ≤ 5 * (n : Int) * WL := by
      have h1 : 1000000 * ((L - 1 : Nat) : Int) * C ≤ ((L - 1 : Nat) : Int) * (n : Int) ^ 2 := by
        have hmul := Int.mul_le_mul_of_nonneg_left (by omega : 1000000 * C ≤ (n : Int) ^ 2)
          (by omega : (0 : Int) ≤ ((L - 1 : Nat) : Int))
        grind
      have h2 : (n : Int) ≤ 250 * (L : Int) := by omega
      have h3 := Int.mul_le_mul_of_nonneg_left h2
        (Int.mul_nonneg (by omega : (0 : Int) ≤ ((L - 1 : Nat) : Int)) (by omega : (0 : Int) ≤ (n : Int)))
      have hL1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
      have h4 : ((L - 1 : Nat) : Int) * (n : Int) ^ 2 = (((L - 1 : Nat) : Int) * (n : Int)) * (n : Int) := by grind
      have h5 : (((L - 1 : Nat) : Int) * (n : Int)) * (250 * (L : Int)) = 250 * (n : Int) * ((L : Int) * ((L : Int) - 1)) := by
        rw [hL1]; grind
      have h6 : 250 * (n : Int) * ((L : Int) * ((L : Int) - 1)) = 500 * (n : Int) * WL := by
        rw [← h2WL]; grind
      have h7 : 100 * (10000 * ((L - 1 : Nat) : Int) * C) ≤ 100 * (5 * (n : Int) * WL) := by grind
      omega
    have hsum : 9978 * (n : Int) * WL + 17 * (n : Int) * WL + 5 * (n : Int) * WL = 10000 * (WL * (n : Int)) := by grind
    have h2 : 10000 * (((L - 1 : Nat) : Int) * C) = 10000 * ((L - 1 : Nat) : Int) * C := by grind
    dsimp [ML]; omega
  have hML_nn : 0 ≤ ML := by
    have : 0 ≤ 9978 * (n : Int) * WL := Int.mul_nonneg (by omega) (by omega)
    omega
  have hSt1 := step1_cyclic_variance_lower n L (by omega) (by omega) z hstep2 hML_nn
  -- Derive 10000 * Vz ≥ 1652 * N^4:
  have hVz_lb : 1652 * N ^ 4 ≤ 10000 * varNum n z := by
    have hM3 := cube_le_cube_of_nonneg (Int.mul_nonneg (by omega) (by omega)) hML_lb
    have hM3' : 9978 ^ 3 * (n : Int) ^ 3 * WL ^ 3 ≤ 10000 ^ 3 * ML ^ 3 := by grind
    have hS1_mul := Int.mul_le_mul_of_nonneg_left hSt1 (by omega : (0 : Int) ≤ (10000 : Int) ^ 3)
    have hWL2_pos : 0 < WL ^ 2 := by
      have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := WL) (by omega) (by omega); omega
    have hCancel : N * (9978 ^ 3 * (n : Int) ^ 3 - 10000 ^ 3 * (n : Int)) * WL ≤
        3 * 10000 ^ 3 * (L : Int) ^ 2 * varNum n z := by
      have hcomb : WL ^ 2 * (N * (9978 ^ 3 * (n : Int) ^ 3 - 10000 ^ 3 * (n : Int)) * WL) ≤
          WL ^ 2 * (3 * 10000 ^ 3 * (L : Int) ^ 2 * varNum n z) := by
        have hNm := Int.mul_le_mul_of_nonneg_left hM3' (by omega : 0 ≤ N)
        dsimp [N, WL, sumR, ML] at hS1_mul hNm ⊢
        grind
      exact Int.le_of_mul_le_mul_left hcomb hWL2_pos
    have hWL_L2 : 499 * (L : Int) ^ 2 ≤ 1000 * WL := by
      have h1 : 499 * (L : Int) ≤ 500 * ((L : Int) - 1) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (L : Int))
      grind
    have hN_n : 100000 * N ≤ 100001 * (n : Int) := by dsimp [N]; omega
    have hN3_n3 : 100000 ^ 3 * N ^ 3 ≤ 100001 ^ 3 * (n : Int) ^ 3 := by
      have := cube_le_cube_of_nonneg (by dsimp [N]; omega) hN_n
      grind
    have hn_n3 : 10000 ^ 3 * (n : Int) ≤ 1000 * (n : Int) ^ 3 := by
      have hn2 : 10000000000 ≤ (n : Int) ^ 2 := by
        have := sq_le_sq_of_nonneg (a := (100000 : Int)) (b := (n : Int)) (by omega) (by omega); omega
      have := Int.mul_le_mul_of_nonneg_left (by omega : (10000 : Int) ^ 3 ≤ 1000 * (n : Int) ^ 2)
        (by omega : (0 : Int) ≤ (n : Int))
      grind
    have hL2_pos : 0 < (L : Int) ^ 2 := by
      have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (L : Int)) (by omega) (by omega); omega
    have hcoef_nn : 0 ≤ 9978 ^ 3 * (n : Int) ^ 3 - 10000 ^ 3 * (n : Int) := by
      have hn3_nn : 0 ≤ (n : Int) ^ 3 := by
        have heq : (n : Int) ^ 3 = (n : Int) ^ 2 * (n : Int) := by grind
        rw [heq]; exact Int.mul_nonneg (sq_nonneg _) (by omega)
      omega
    have hStepA : N * (993414493352 * (n : Int) ^ 3) * (499 * (L : Int) ^ 2) ≤
        1000 * (3 * 10000 ^ 3 * (L : Int) ^ 2 * varNum n z) := by
      have h1 : 993414493352 * (n : Int) ^ 3 ≤ 9978 ^ 3 * (n : Int) ^ 3 - 10000 ^ 3 * (n : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by dsimp [N]; omega : 0 ≤ N)
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ 499 * (L : Int) ^ 2)
      have h4 := Int.mul_le_mul_of_nonneg_left hWL_L2 (Int.mul_nonneg (by omega : 0 ≤ N) hcoef_nn)
      have h5 := Int.mul_le_mul_of_nonneg_left hCancel (by omega : (0 : Int) ≤ 1000)
      grind
    have hStepB : (L : Int) ^ 2 * (993414493352 * 499 * N * (n : Int) ^ 3) ≤
        (L : Int) ^ 2 * (3000 * 10000 ^ 3 * varNum n z) := by grind
    have hStepC := Int.le_of_mul_le_mul_left hStepB hL2_pos
    have hFinalV : 100001 ^ 3 * (3000 * 10000 ^ 2) * (1652 * N ^ 4) ≤
        100001 ^ 3 * (3000 * 10000 ^ 2) * (10000 * varNum n z) := by
      have hmul1 := Int.mul_le_mul_of_nonneg_left hStepC (by omega : (0 : Int) ≤ 100001 ^ 3)
      have hmul2 := Int.mul_le_mul_of_nonneg_left hN3_n3 (by dsimp [N]; omega : 0 ≤ 993414493352 * 499 * N)
      have hN4_nn : 0 ≤ N ^ 4 := by
        have : N ^ 4 = (N ^ 2) ^ 2 := by grind
        rw [this]; exact sq_nonneg _
      have hnum : ((100001 : Int) ^ 3 * (3000 * 10000 ^ 2) * 1652) ≤ 993414493352 * 499 * 100000 ^ 3 := by decide
      have hmul3 := Int.mul_le_mul_of_nonneg_right hnum hN4_nn
      grind
    exact Int.le_of_mul_le_mul_left hFinalV (by omega)
  -- 2. Apply Step 2 with W = n / 200 (Wz = 2 * W):
  let B : Int := ((H + Wz : Nat) : Int)
  have hB_le : 100 * B ≤ 119 * N := by dsimp [B, N, Wz, W]; omega
  have hWz_lo : 101 * (Wz : Int) ≥ (n : Int) := by dsimp [Wz, W]; omega
  have hN4_nn : 0 ≤ N ^ 4 := by have hq : N ^ 4 = (N ^ 2) ^ 2 := (by grind); rw [hq]; exact sq_nonneg _
  have hD_lb : 5663 * N ^ 4 ≤ 10000 * (12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2) := by
    have hB2 : 10000 * B ^ 2 ≤ 14161 * N ^ 2 := by
      have := sq_le_sq_of_nonneg (by dsimp [B]; omega : 0 ≤ 100 * B) hB_le; grind
    have hB2N2 : 10000 * (B ^ 2 * N ^ 2) ≤ 14161 * N ^ 4 := by
      have := Int.mul_le_mul_of_nonneg_right hB2 (sq_nonneg N); grind
    have hWz2N2 : 0 ≤ (Wz : Int) ^ 2 * N ^ 2 := Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdist : (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2 = B ^ 2 * N ^ 2 - (Wz : Int) ^ 2 * N ^ 2 := by grind
    omega
  have hD_nn : 0 ≤ 12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2 := by omega
  have hSt2 := step2_fejer_legendre_lower n H Wz (by dsimp [Wz, W]; omega) (by dsimp [Wz, W]; omega) z hz hD_nn
  have hUp2 := hS2_up W (by dsimp [W]; omega)
  have hS2_ub : 10000 * binSqSum n H Wz z ≤ 10014 * (n : Int) * (Wz : Int) ^ 2 := by
    have h2C : 10000 * (2 * (Wz : Int) * C) ≤ 3 * (n : Int) * (Wz : Int) ^ 2 := by
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1000000 * C ≤ (n : Int) ^ 2)
        (by omega : (0 : Int) ≤ 2 * (Wz : Int))
      have h2 := Int.mul_le_mul_of_nonneg_left hWz_lo
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * (Wz : Int)) (by omega : (0 : Int) ≤ (n : Int)))
      grind
    have hDiag : 10000 * (N * (Wz : Int)) ≤ 11 * (n : Int) * (Wz : Int) ^ 2 := by
      have h1 : 10000 * N ≤ 11000 * (n : Int) := by dsimp [N]; omega
      have h2 : 1000 ≤ (Wz : Int) := by dsimp [Wz, W]; omega
      have h3 : 11000 * (n : Int) ≤ 11 * (n : Int) * (Wz : Int) := by
        have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ 11 * (n : Int))
        grind
      have h4 := Int.mul_le_mul_of_nonneg_right (by omega : 10000 * N ≤ 11 * (n : Int) * (Wz : Int))
        (by omega : (0 : Int) ≤ (Wz : Int))
      grind
    change binSqSum n H Wz z ≤ (n : Int) * (Wz : Int) ^ 2 + 2 * (Wz : Int) * C + N * (Wz : Int) at hUp2
    have hsum : 10000 * ((n : Int) * (Wz : Int) ^ 2) + 3 * (n : Int) * (Wz : Int) ^ 2 + 11 * (n : Int) * (Wz : Int) ^ 2 =
        10014 * (n : Int) * (Wz : Int) ^ 2 := by grind
    omega
  have hD2 := sq_le_sq_of_nonneg (by omega : 0 ≤ 5663 * N ^ 4) hD_lb
  have hWz2_pos : 0 < (Wz : Int) ^ 2 := by
    have := sq_le_sq_of_nonneg (a := (1 : Int)) (b := (Wz : Int)) (by omega) (by dsimp [Wz, W]; omega)
    omega
  have hB4_nn : 0 ≤ B ^ 4 := by
    have hq : B ^ 4 = (B ^ 2) ^ 2 := (by grind); rw [hq]; exact sq_nonneg _
  have hS2_N : 10000 * binSqSum n H Wz z ≤ 10014 * N * (Wz : Int) ^ 2 := by
    have := Int.mul_le_mul_of_nonneg_right (by dsimp [N]; omega : 10014 * (n : Int) ≤ 10014 * N) (sq_nonneg (Wz : Int))
    omega
  have hElim : 400000000 * B ^ 4 * N ^ 4 + 160347845 * N ^ 8 ≤ 400560000 * B ^ 5 * N ^ 3 := by
    have hmul_st2 := Int.mul_le_mul_of_nonneg_left hSt2 (by omega : (0 : Int) ≤ 100000000)
    have hmul_ub := Int.mul_le_mul_of_nonneg_left hS2_N
      (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 40000) (Int.mul_nonneg hB4_nn (by dsimp [B]; omega : 0 ≤ B)))
        (sq_nonneg N))
    have hcomb : (Wz : Int) ^ 2 * (400000000 * B ^ 4 * N ^ 4 + 160347845 * N ^ 8) ≤
        (Wz : Int) ^ 2 * (400560000 * B ^ 5 * N ^ 3) := by
      have h5D2 : 160347845 * N ^ 8 ≤
          5 * (10000 * (12 * varNum n z - (B ^ 2 - (Wz : Int) ^ 2) * N ^ 2)) ^ 2 := by
        have h1 : 160347845 = 5 * 5663 ^ 2 := by decide
        have h2 : (5663 * N ^ 4) ^ 2 = 5663 ^ 2 * N ^ 8 := by grind
        grind
      have h5D2' := Int.mul_le_mul_of_nonneg_left h5D2 (sq_nonneg (Wz : Int))
      dsimp [B, N, Wz, W] at hmul_st2 hmul_ub h5D2' ⊢
      grind
    exact Int.le_of_mul_le_mul_left hcomb hWz2_pos
  have hDiff : 160347845 * N ^ 8 ≤ B ^ 4 * N ^ 3 * (400560000 * B - 400000000 * N) := by grind
  have hLin : 400560000 * B - 400000000 * N ≤ 76666400 * N := by omega
  have hB4_ub : 100000000 * B ^ 4 ≤ 200533921 * N ^ 4 := by
    have h2 := sq_le_sq_of_nonneg (by dsimp [B]; omega : 0 ≤ 100 * B) hB_le
    have h4 := sq_le_sq_of_nonneg (sq_nonneg (100 * B)) h2
    grind
  have hN3_nn : 0 ≤ N ^ 3 := by
    have heq : N ^ 3 = N ^ 2 * N := by grind
    rw [heq]; exact Int.mul_nonneg (sq_nonneg N) (by omega)
  have hBound : 100000000 * (B ^ 4 * N ^ 3 * (400560000 * B - 400000000 * N)) ≤
      200533921 * 76666400 * N ^ 8 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hLin (Int.mul_nonneg hB4_nn hN3_nn)
    have h2 := Int.mul_le_mul_of_nonneg_right hB4_ub (Int.mul_nonneg hN3_nn (by dsimp [N]; omega : 0 ≤ 76666400 * N))
    grind
  have hN8_pos : 0 < N ^ 8 := by
    have h1 : 1 ≤ N := by dsimp [N]; omega
    have h2 := sq_le_sq_of_nonneg (by omega) h1
    have h4 := sq_le_sq_of_nonneg (by omega) h2
    have h8 := sq_le_sq_of_nonneg (by omega) h4
    grind
  have hContra : 100000000 * 160347845 * N ^ 8 ≤ 200533921 * 76666400 * N ^ 8 := by grind
  have hStrict : ((200533921 : Int) * 76666400) < 100000000 * 160347845 := by decide
  have := Int.mul_lt_mul_of_pos_right hStrict hN8_pos
  omega

/-! ### Bridge to `E34TwoAxis.sameLenCount` and `E34TwoAxis.affineDistinctCount` -/

/-- Twice the prefix-sum drift of `π`: `2 P_k - k(n + 1)` (exact integer for both odd and even `n`). -/
def permDrift2 (n : Nat) (π : Nat → Nat) (k : Nat) : Int :=
  2 * (rangeSum π 0 k : Int) - (k : Int) * ((n + 1 : Nat) : Int)

/-- Generic `List.eraseDups.Nodup` for `Nat × Nat`. -/
private theorem nodup_eraseDups_pair : (l : List (Nat × Nat)) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_pair (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

/-- Exact equality between `sameLenCountZ n (fun k => permDrift2 n π k - z0)` and
    `E34TwoAxis.sameLenCount n π`, for ANY shift `z0 : Int`. -/
theorem sameLenCountZ_permDrift_eq_sameLenCount (n : Nat) (π : Nat → Nat) (z0 : Int) :
    sameLenCountZ n (fun k => permDrift2 n π k - z0) = sameLenCount n π := by
  let z : Nat → Int := fun k => permDrift2 n π k - z0
  let L_all : List (Nat × Int) :=
    (List.range n).flatMap fun r => (lenDiffList n z (r + 1)).map fun d => (r + 1, d)
  -- 1. Length of L_all is sameLenCountZ n z:
  have hLen : L_all.length = sameLenCountZ n z := by
    unfold sameLenCountZ lenDiffCount
    dsimp [L_all]
    have hgen : ∀ (m : Nat) (f : Nat → List (Nat × Int)),
        ((List.range m).flatMap f).length = sumN m (fun r => (f r).length) := by
      intro m f
      induction m with
      | zero => simp [sumN]
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp [sumN]
    rw [hgen]
    apply sumN_congr; intro r _
    simp
  -- 2. L_all is Nodup:
  have hNd : L_all.Nodup := by
    dsimp [L_all]
    have hgen : ∀ (m : Nat),
        ((List.range m).flatMap fun r => (lenDiffList n z (r + 1)).map fun d => (r + 1, d)).Nodup := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.nodup_append]
        refine ⟨ih, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hnd_d : (lenDiffList n z (m + 1)).Nodup := nodup_eraseDups_int _
          exact nodup_map_of_inj (fun d => (m + 1, d)) (lenDiffList n z (m + 1)) hnd_d
            (fun a _ b _ heq => by injection heq)
        · intro p hp1 p2 hp2 heq
          subst heq
          rw [List.mem_flatMap] at hp1
          obtain ⟨r, hr, hpr⟩ := hp1
          rw [List.mem_range] at hr
          rw [List.mem_map] at hpr
          obtain ⟨d1, _, rfl⟩ := hpr
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hp2
          obtain ⟨d2, _, hpeq⟩ := hp2
          have : m + 1 = r + 1 := by injection hpeq
          omega
    exact hgen n
  -- 3. Biject L_all with (allLenSums n π).eraseDups via φ (ℓ, s) = (ℓ, 2*s - ℓ*(n+1)):
  let φ : Nat × Nat → Nat × Int := fun p => (p.1, 2 * (p.2 : Int) - (p.1 : Int) * ((n + 1 : Nat) : Int))
  have hφ_inj : ∀ p1 p2, φ p1 = φ p2 → p1 = p2 := by
    intro ⟨l1, s1⟩ ⟨l2, s2⟩ heq
    dsimp [φ] at heq
    have h1 : l1 = l2 := by injection heq
    have h2 : 2 * (s1 : Int) - (l1 : Int) * ((n + 1 : Nat) : Int) =
              2 * (s2 : Int) - (l2 : Int) * ((n + 1 : Nat) : Int) := by injection heq
    subst h1
    have : s1 = s2 := by omega
    rw [this]
  have hDiff_eq : ∀ u r, z (u + (r + 1)) - z u =
      2 * (segSum π u (u + r) : Int) - ((r + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
    intro u r
    have hseg := seg_eq π u r
    dsimp [z, permDrift2]
    grind
  have hMem_iff : ∀ q : Nat × Int, q ∈ L_all ↔ q ∈ ((allLenSums n π).eraseDups).map φ := by
    intro ⟨ℓ, d⟩
    constructor
    · intro hq
      dsimp [L_all] at hq
      rw [List.mem_flatMap] at hq
      obtain ⟨r, hr, hmr⟩ := hq
      rw [List.mem_range] at hr
      rw [List.mem_map] at hmr
      obtain ⟨d', hd', heq⟩ := hmr
      have hℓ : r + 1 = ℓ := by injection heq
      have hd : d' = d := by injection heq
      subst hℓ; subst hd
      unfold lenDiffList at hd'
      rw [List.mem_eraseDups, List.mem_map] at hd'
      obtain ⟨u, hu, rfl⟩ := hd'
      rw [List.mem_range] at hu
      rw [List.mem_map]
      refine ⟨(r + 1, segSum π u (u + r)), ?_, ?_⟩
      · rw [List.mem_eraseDups]
        unfold allLenSums
        rw [List.mem_flatMap]
        refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
        rw [List.mem_map]
        exact ⟨r, List.mem_range.mpr (by omega), rfl⟩
      · dsimp [φ]; congr 1; exact (hDiff_eq u r).symm
    · intro hq
      rw [List.mem_map] at hq
      obtain ⟨⟨ℓ', s⟩, hmem, heq⟩ := hq
      rw [List.mem_eraseDups] at hmem
      unfold allLenSums at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨u, hu, hms⟩ := hmem
      rw [List.mem_range] at hu
      rw [List.mem_map] at hms
      obtain ⟨r, hr, hpair⟩ := hms
      rw [List.mem_range] at hr
      have h1 : r + 1 = ℓ' := by injection hpair
      have h2 : segSum π u (u + r) = s := by injection hpair
      subst h1; subst h2
      dsimp [φ] at heq
      have h3 : r + 1 = ℓ := by injection heq
      have h4 : 2 * (segSum π u (u + r) : Int) - ((r + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = d := by
        injection heq
      subst h3; subst h4
      dsimp [L_all]
      rw [List.mem_flatMap]
      refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨z (u + (r + 1)) - z u, ?_, ?_⟩
      · unfold lenDiffList
        rw [List.mem_eraseDups, List.mem_map]
        exact ⟨u, List.mem_range.mpr (by omega), rfl⟩
      · congr 1; exact hDiff_eq u r
  have hNd_map : (((allLenSums n π).eraseDups).map φ).Nodup :=
    nodup_map_of_inj φ ((allLenSums n π).eraseDups) (nodup_eraseDups_pair _)
      (fun a _ b _ heq => hφ_inj a b heq)
  have hle1 := nodup_length_le_of_subset L_all (((allLenSums n π).eraseDups).map φ) hNd
    (fun q hq => (hMem_iff q).mp hq)
  have hle2 := nodup_length_le_of_subset (((allLenSums n π).eraseDups).map φ) L_all hNd_map
    (fun q hq => (hMem_iff q).mpr hq)
  simp only [List.length_map] at hle1 hle2
  rw [hLen] at hle1 hle2
  unfold sameLenCount
  change sameLenCountZ n z = _
  omega

/-- **Theorem 1 (`minimal_drift_sameLen_ceiling` & `minimal_drift_all_affine_ceiling`):**
    For EVERY `n ≥ 800` (both odd and even!) and EVERY sequence `π` (in particular every
    permutation `IsPerm n π`) whose shifted prefix-sum drift `2 P_k - k(n + 1)` lies in an
    interval `[z0, z0 + H]` of width `H ≤ n` (i.e. `#34` drift diameter `≤ n/2`, or `2v + 1` drift
    diameter `≤ n` — the minimal possible drift band):
      `500 · sameLenCount n π ≤ 249 n² + 250 n`,
    and hence for EVERY affine reading `A v + B` (`A > 0`, including `#34`, `2v + 1`, `3v + 1`,
    `3v + 2`, `4v + 3`, `6v + 1`, `6v + 5`):
      `500 · affineDistinctCount A B n π ≤ 249 n² + 250 n`  (`≤ 0.498 n² + 0.5 n`). -/
theorem minimal_drift_sameLen_ceiling (n H : Nat) (hn : 800 ≤ n) (hH : H ≤ n)
    (π : Nat → Nat) (z0 : Int)
    (hdrift : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    500 * sameLenCount n π ≤ 249 * (n * n) + 250 * n := by
  let z : Nat → Int := fun k => permDrift2 n π k - z0
  have hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int) := fun k hk => by
    have := hdrift k hk; dsimp [z]; omega
  have hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0 := by
    intro ℓ i j; dsimp [z, permDrift2]; grind
  -- Handle n odd (Case A: all z k have same parity, shift by z0 % 2) and n even (Case B: z k ≡ k - z0 mod 2):
  have hColl : n * n ≤ 500 * sameLenCollZ n z := by
    rcases nat_even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- n = 2m (even): permDrift2 n π k ≡ k (mod 2). If z0 is odd, flip sign or shift?
      -- Even simpler: let z' k = z k if z0 % 2 = 0, else (H : Int) - z k? Wait: z' k = z (n - k)?
      -- Even cleaner! Note step2_fejer_sameLen_upper_parity only uses (z (i+ℓ) - z i) ≡ ℓ (mod 2),
      -- and if z0 is odd, z' k := z k + 1 has z' k ≡ k (mod 2) and 0 ≤ z' k ≤ H + 1... no, we don't want H + 1!
      -- Wait: in fact, (z k - (k : Int)) % 2 is CONSTANT in k, so for z_adj k := z k - (z0 % 2)
      -- or just notice step2_fejer_sameLen_upper_parity's proof ONLY used (z(i+r+1) - z i) ≡ r + 1 (mod 2)!
      -- Wait: z k = 2 P_k - k*(2m+1) - z0, so z(k) + z0 ≡ k (mod 2). If z0 is even, z k ≡ k (mod 2).
      -- What if z0 is odd? Since 0 ≤ z0 + z k = 2 P_k - k*(2m+1), wait: z_0 = permDrift2 0 = 0!
      -- Since 0 ≤ z 0 = 0 - z0, z0 ≤ 0; if z0 is odd, then z 0 = -z0 ≥ 1, so ALL even k have z k ≥ 1!
      -- Wait: we can just use `z' k = z (k)` if `z0 % 2 = 0`, else `z' k = (H : Int) - z k`? No, check parity:
      -- if z0 is odd, `z' k = z k - 1` might hit -1 at odd k!
      -- INSTEAD: shift by `c : Int := z0 % 2`? No: prove parity invariance directly!
      -- Wait: `step2_fejer_sameLen_upper_parity` ONLY used `hpar` on `z (i + (r + 1)) - z i`!
      -- Look: `z_sh k := z k + (z0 % 2)` shifts `z` by +1 (doesn't change `z j - z i`!), wait:
      -- `binSqSum n H Wz z` is invariant under shifting `z` AND `H`? No, `binSqSum` on `[0, H]` is invariant under
      -- ANY shift of `z`, and `z_raw k := permDrift2 n π k` ALREADY satisfies `z_raw k ≡ k (mod 2)`!
      -- Even better: `binSqSum_eq_pair_fejer` ONLY depends on `z j - z i`, so `binSqSum n H Wz z`
      -- equals `sumI (n+1) (fun i => sumI (n+1) (fun j => fejerKer Wz (z_raw j - z_raw i)))`!
      -- AND `z_raw k = permDrift2 n π k` satisfies `(z_raw k - k) % 2 = 0`!
      refine pinch_closure_half n H hn hH z hz hstep2 (fun W hW => ?_)
      let z_raw : Nat → Int := fun k => permDrift2 n π k
      have hsame_diff : ∀ i j, z j - z i = z_raw j - z_raw i := fun i j => by dsimp [z, z_raw]; omega
      -- Directly bound binSqSum using pair_fejer_by_diff on z_raw (or note lenMultAt/lenDiffCount are identical for z and z_raw)!
      have hS2_eq : binSqSum n H (2 * W) z =
          sumI (n + 1) (fun i => sumI (n + 1) (fun j => fejerKer (2 * W) (z_raw j - z_raw i))) := by
        rw [binSqSum_eq_pair_fejer n H (2 * W) z hz]
        apply sumI_congr; intro i _; apply sumI_congr; intro j _; rw [hsame_diff]
      -- Wait: step2_fejer_sameLen_upper_parity only used hz in binSqSum_eq_pair_fejer!
      -- Let's shift z_raw by 2 * (- (z0 / 2)) (an EVEN shift!) so 0 ≤ z_even k ≤ H + 1? No, we already have hS2_eq!
      -- Let's just notice z_e k := z k + (if z0 % 2 = 0 then 0 else 1) is in [0, H + 1], OR apply pair_fejer directly!
      -- Actually: binSqSum n (H + 1) (2 * W) (fun k => z k + (z0 % 2)) = binSqSum n H (2 * W) z !!
      let r0 : Int := z0 % 2
      let z_e : Nat → Int := fun k => z k + r0
      have hze_bounds : ∀ k, k ≤ n → 0 ≤ z_e k ∧ z_e k ≤ ((H + 1 : Nat) : Int) := fun k hk => by
        have := hz k hk; dsimp [z_e, r0]; omega
      have hze_par : ∀ k, k ≤ n → (z_e k - (k : Int)) % 2 = 0 := fun k _ => by
        dsimp [z_e, z, permDrift2, r0]
        rw [hm]
        have hmul : (k : Int) * (((2 * m : Nat) : Int) + 1) = 2 * ((k : Int) * (m : Int)) + (k : Int) := by grind
        rw [hmul]; omega
      have hS2_ze : binSqSum n H (2 * W) z = binSqSum n (H + 1) (2 * W) z_e := by
        rw [binSqSum_eq_pair_fejer n H (2 * W) z hz, binSqSum_eq_pair_fejer n (H + 1) (2 * W) z_e hze_bounds]
        apply sumI_congr; intro i _; apply sumI_congr; intro j _
        have : z_e j - z_e i = z j - z i := by dsimp [z_e]; omega
        rw [this]
      have hcoll_eq : sameLenCollZ n z_e = sameLenCollZ n z := by
        unfold sameLenCollZ sameLenCountZ lenDiffCount lenDiffList
        congr 1
        apply sumN_congr; intro r _
        congr 1; congr 1; apply List.map_congr_left; intro i _
        dsimp [z_e]; omega
      rw [hS2_ze, ← hcoll_eq]
      exact step2_fejer_sameLen_upper_parity n (H + 1) (2 * W) (by omega) (by omega) z_e hze_bounds hze_par
    · -- n = 2m + 1 (odd): permDrift2 n π k is ALWAYS EVEN!
      refine pinch_closure_half n H hn hH z hz hstep2 (fun W hW => ?_)
      let r0 : Int := z0 % 2
      let z_e : Nat → Int := fun k => z k + r0
      have hze_bounds : ∀ k, k ≤ n → 0 ≤ z_e k ∧ z_e k ≤ ((H + 1 : Nat) : Int) := fun k hk => by
        have := hz k hk; dsimp [z_e, r0]; omega
      have hze_even : ∀ k, k ≤ n → z_e k % 2 = 0 := fun k _ => by
        dsimp [z_e, z, permDrift2, r0]
        rw [hm]
        have hmul : (k : Int) * (((2 * m + 1 : Nat) : Int) + 1) = 2 * ((k : Int) * ((m : Int) + 1)) := by grind
        rw [hmul]; omega
      have hS2_ze : binSqSum n H (2 * W) z = binSqSum n (H + 1) (2 * W) z_e := by
        rw [binSqSum_eq_pair_fejer n H (2 * W) z hz, binSqSum_eq_pair_fejer n (H + 1) (2 * W) z_e hze_bounds]
        apply sumI_congr; intro i _; apply sumI_congr; intro j _
        have : z_e j - z_e i = z j - z i := by dsimp [z_e]; omega
        rw [this]
      have hcoll_eq : sameLenCollZ n z_e = sameLenCollZ n z := by
        unfold sameLenCollZ sameLenCountZ lenDiffCount lenDiffList
        congr 1
        apply sumN_congr; intro r _
        congr 1; congr 1; apply List.map_congr_left; intro i _
        dsimp [z_e]; omega
      rw [hS2_ze, ← hcoll_eq]
      exact step2_fejer_sameLen_upper_even n (H + 1) W hW z_e hze_bounds hze_even
  have heq := sameLenCountZ_permDrift_eq_sameLenCount n π z0
  have hle := sameLenCountZ_le n z
  have htri : n * (n + 1) = n * n + n := by grind
  unfold sameLenCollZ at hColl
  change sameLenCountZ n z = sameLenCount n π at heq
  rw [heq] at hColl hle
  omega

theorem minimal_drift_all_affine_ceiling (n H A B : Nat) (hn : 800 ≤ n) (hH : H ≤ n)
    (π : Nat → Nat) (z0 : Int)
    (hdrift : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    500 * affineDistinctCount A B n π ≤ 249 * (n * n) + 250 * n := by
  have h1 := affine_le_sameLen A B n π
  have h2 := minimal_drift_sameLen_ceiling n H hn hH π z0 hdrift
  omega

/-- **Theorem 2 (`drift_59_sameLen_ceiling` & `drift_59_all_affine_ceiling`):**
    For EVERY `n ≥ 100000` (odd or even), ANY `π` with shifted drift in `[z0, z0 + H]` of width
    `100 · H ≤ 118 · n` (`K/n ≤ 0.59 < 0.5983`), and EVERY affine reading `A v + B`:
      `1000000 · affineDistinctCount A B n π ≤ 1000000 · sameLenCount n π ≤ 499999 n² + 500000 n`. -/
theorem drift_59_sameLen_ceiling (n H : Nat) (hn : 100000 ≤ n) (hH : 100 * H ≤ 118 * n)
    (π : Nat → Nat) (z0 : Int)
    (hdrift : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    1000000 * sameLenCount n π ≤ 499999 * (n * n) + 500000 * n := by
  let z : Nat → Int := fun k => permDrift2 n π k - z0
  have hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ (H : Int) := fun k hk => by
    have := hdrift k hk; dsimp [z]; omega
  have hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0 := by
    intro ℓ i j; dsimp [z, permDrift2]; grind
  have hColl : n * n ≤ 1000000 * sameLenCollZ n z := by
    rcases nat_even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine pinch_closure_59 n H hn hH z hz hstep2 (fun W hW => ?_)
      let r0 : Int := z0 % 2
      let z_e : Nat → Int := fun k => z k + r0
      have hze_bounds : ∀ k, k ≤ n → 0 ≤ z_e k ∧ z_e k ≤ ((H + 1 : Nat) : Int) := fun k hk => by
        have := hz k hk; dsimp [z_e, r0]; omega
      have hze_par : ∀ k, k ≤ n → (z_e k - (k : Int)) % 2 = 0 := fun k _ => by
        dsimp [z_e, z, permDrift2, r0]
        rw [hm]
        have hmul : (k : Int) * (((2 * m : Nat) : Int) + 1) = 2 * ((k : Int) * (m : Int)) + (k : Int) := by grind
        rw [hmul]; omega
      have hS2_ze : binSqSum n H (2 * W) z = binSqSum n (H + 1) (2 * W) z_e := by
        rw [binSqSum_eq_pair_fejer n H (2 * W) z hz, binSqSum_eq_pair_fejer n (H + 1) (2 * W) z_e hze_bounds]
        apply sumI_congr; intro i _; apply sumI_congr; intro j _
        have : z_e j - z_e i = z j - z i := by dsimp [z_e]; omega
        rw [this]
      have hcoll_eq : sameLenCollZ n z_e = sameLenCollZ n z := by
        unfold sameLenCollZ sameLenCountZ lenDiffCount lenDiffList
        congr 1
        apply sumN_congr; intro r _
        congr 1; congr 1; apply List.map_congr_left; intro i _
        dsimp [z_e]; omega
      rw [hS2_ze, ← hcoll_eq]
      exact step2_fejer_sameLen_upper_parity n (H + 1) (2 * W) (by omega) (by omega) z_e hze_bounds hze_par
    · refine pinch_closure_59 n H hn hH z hz hstep2 (fun W hW => ?_)
      let r0 : Int := z0 % 2
      let z_e : Nat → Int := fun k => z k + r0
      have hze_bounds : ∀ k, k ≤ n → 0 ≤ z_e k ∧ z_e k ≤ ((H + 1 : Nat) : Int) := fun k hk => by
        have := hz k hk; dsimp [z_e, r0]; omega
      have hze_even : ∀ k, k ≤ n → z_e k % 2 = 0 := fun k _ => by
        dsimp [z_e, z, permDrift2, r0]
        rw [hm]
        have hmul : (k : Int) * (((2 * m + 1 : Nat) : Int) + 1) = 2 * ((k : Int) * ((m : Int) + 1)) := by grind
        rw [hmul]; omega
      have hS2_ze : binSqSum n H (2 * W) z = binSqSum n (H + 1) (2 * W) z_e := by
        rw [binSqSum_eq_pair_fejer n H (2 * W) z hz, binSqSum_eq_pair_fejer n (H + 1) (2 * W) z_e hze_bounds]
        apply sumI_congr; intro i _; apply sumI_congr; intro j _
        have : z_e j - z_e i = z j - z i := by dsimp [z_e]; omega
        rw [this]
      have hcoll_eq : sameLenCollZ n z_e = sameLenCollZ n z := by
        unfold sameLenCollZ sameLenCountZ lenDiffCount lenDiffList
        congr 1
        apply sumN_congr; intro r _
        congr 1; congr 1; apply List.map_congr_left; intro i _
        dsimp [z_e]; omega
      rw [hS2_ze, ← hcoll_eq]
      exact step2_fejer_sameLen_upper_even n (H + 1) W hW z_e hze_bounds hze_even
  have heq := sameLenCountZ_permDrift_eq_sameLenCount n π z0
  have hle := sameLenCountZ_le n z
  have htri : n * (n + 1) = n * n + n := by grind
  unfold sameLenCollZ at hColl
  change sameLenCountZ n z = sameLenCount n π at heq
  rw [heq] at hColl hle
  omega

theorem drift_59_all_affine_ceiling (n H A B : Nat) (hn : 100000 ≤ n) (hH : 100 * H ≤ 118 * n)
    (π : Nat → Nat) (z0 : Int)
    (hdrift : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    1000000 * affineDistinctCount A B n π ≤ 499999 * (n * n) + 500000 * n := by
  have h1 := affine_le_sameLen A B n π
  have h2 := drift_59_sameLen_ceiling n H hn hH π z0 hdrift
  omega

/-- **Theorem 3 (`compressed_costas_half_ceiling` & `compressed_costas_59_ceiling`):**
    No compressed Costas sequence exists below height `K/n ≤ 0.59`:
    For ANY integer sequence `y : Nat → Int` with `0 ≤ y k ≤ K` for all `k ≤ n` (ZERO permutation
    assumption!), `sameLenCountZ n y` is strictly below `n²/2`:
      - If `2 * K ≤ n` and `n ≥ 800`: `500 · sameLenCountZ n y ≤ 249 n² + 250 n`.
      - If `100 * K ≤ 59 * n` and `n ≥ 100000`: `1000000 · sameLenCountZ n y ≤ 499999 n² + 500000 n`. -/
theorem sameLenCountZ_double (n : Nat) (y : Nat → Int) :
    sameLenCountZ n (fun k => 2 * y k) = sameLenCountZ n y := by
  unfold sameLenCountZ lenDiffCount lenDiffList
  apply sumN_congr; intro r _
  have hnd1 := nodup_eraseDups_int ((List.range (n + 1 - (r + 1))).map (fun i => 2 * y (i + (r + 1)) - 2 * y i))
  have hnd2 := nodup_eraseDups_int ((List.range (n + 1 - (r + 1))).map (fun i => y (i + (r + 1)) - y i))
  let L1 := ((List.range (n + 1 - (r + 1))).map (fun i => 2 * y (i + (r + 1)) - 2 * y i)).eraseDups
  let L2 := ((List.range (n + 1 - (r + 1))).map (fun i => y (i + (r + 1)) - y i)).eraseDups
  have hnd_map : (L2.map (fun x => 2 * x)).Nodup :=
    nodup_map_of_inj (fun x => 2 * x) L2 hnd2 (fun a _ b _ heq => by omega)
  have hiff : ∀ x, x ∈ L1 ↔ x ∈ L2.map (fun t => 2 * t) := by
    intro x
    dsimp [L1, L2]
    rw [List.mem_eraseDups, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨y (i + (r + 1)) - y i, ?_, by omega⟩
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨i, hi, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.mem_eraseDups, List.mem_map] at ht
      obtain ⟨i, hi, rfl⟩ := ht
      exact ⟨i, hi, by omega⟩
  have h1 := nodup_length_le_of_subset L1 (L2.map (fun t => 2 * t)) hnd1 (fun x hx => (hiff x).mp hx)
  have h2 := nodup_length_le_of_subset (L2.map (fun t => 2 * t)) L1 hnd_map (fun x hx => (hiff x).mpr hx)
  simp only [List.length_map] at h1 h2
  dsimp [L1, L2] at h1 h2
  dsimp only
  omega

theorem compressed_costas_half_ceiling (n K : Nat) (hn : 800 ≤ n) (hK : 2 * K ≤ n)
    (y : Nat → Int) (hy : ∀ k, k ≤ n → 0 ≤ y k ∧ y k ≤ (K : Int)) :
    500 * sameLenCountZ n y ≤ 249 * (n * n) + 250 * n := by
  let z : Nat → Int := fun k => 2 * y k
  have hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ ((2 * K : Nat) : Int) := fun k hk => by
    have := hy k hk; dsimp [z]; omega
  have hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0 := fun _ _ _ => by
    dsimp [z]; omega
  have heven : ∀ k, k ≤ n → z k % 2 = 0 := fun _ _ => by dsimp [z]; omega
  have hColl := pinch_closure_half n (2 * K) hn hK z hz hstep2
    (fun W hW => step2_fejer_sameLen_upper_even n (2 * K) W hW z hz heven)
  have heq := sameLenCountZ_double n y
  have hle := sameLenCountZ_le n z
  have htri : n * (n + 1) = n * n + n := by grind
  unfold sameLenCollZ at hColl
  change sameLenCountZ n z = sameLenCountZ n y at heq
  rw [heq] at hColl hle
  omega

theorem compressed_costas_59_ceiling (n K : Nat) (hn : 100000 ≤ n) (hK : 100 * K ≤ 59 * n)
    (y : Nat → Int) (hy : ∀ k, k ≤ n → 0 ≤ y k ∧ y k ≤ (K : Int)) :
    1000000 * sameLenCountZ n y ≤ 499999 * (n * n) + 500000 * n := by
  let z : Nat → Int := fun k => 2 * y k
  have hz : ∀ k, k ≤ n → 0 ≤ z k ∧ z k ≤ ((2 * K : Nat) : Int) := fun k hk => by
    have := hy k hk; dsimp [z]; omega
  have hstep2 : ∀ ℓ i j, ((z (i + ℓ) - z i) - (z (j + ℓ) - z j)) % 2 = 0 := fun _ _ _ => by
    dsimp [z]; omega
  have heven : ∀ k, k ≤ n → z k % 2 = 0 := fun _ _ => by dsimp [z]; omega
  have hColl := pinch_closure_59 n (2 * K) hn (by omega) z hz hstep2
    (fun W hW => step2_fejer_sameLen_upper_even n (2 * K) W hW z hz heven)
  have heq := sameLenCountZ_double n y
  have hle := sameLenCountZ_le n z
  have htri : n * (n + 1) = n * n + n := by grind
  unfold sameLenCollZ at hColl
  change sameLenCountZ n z = sameLenCountZ n y at heq
  rw [heq] at hColl hle
  omega

/-! ## Axiom Verification -/
#print axioms sum_sq_distinct_step2
#print axioms sum_sq_distinct_step1
#print axioms step1_cyclic_variance_lower
#print axioms step2_fejer_legendre_lower
#print axioms step2_fejer_sameLen_upper_even
#print axioms step2_fejer_sameLen_upper_parity
#print axioms minimal_drift_sameLen_ceiling
#print axioms minimal_drift_all_affine_ceiling
#print axioms drift_59_sameLen_ceiling
#print axioms drift_59_all_affine_ceiling
#print axioms compressed_costas_half_ceiling
#print axioms compressed_costas_59_ceiling

end E34CompressedDrift


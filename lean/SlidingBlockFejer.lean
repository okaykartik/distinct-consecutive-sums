import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction

/-!
# Sharp Sliding-Block Fejér Anti-Sidon Theorem (`H < 2n`), `q`-Strand Harmonic-Mean Ceilings,
# Universal Prime-AP Discrepancy Floor, and Sharp Mesoscopic Flat Trap (`ODD-ALL`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34TwoAxis.sameLenCount`, `E34TwoAxis.affineDistinctCount`, `E34CompressedDrift.permDrift2`,
and `E34OddFlat.IsMacroFlatOdd` (ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).

## Mathematical Summary (`CNT-46`, `METH-123`, `L131`)

In `CompressedDriftAntiSidon.lean` (`CNT-43 ✓`), a 2-step cyclic-variance + Legendre-`P₂` Fejér
pinch broke `1/2` up to drift height `H ≤ 1.18 n` (`K/n ≤ 0.59 < α_* = 0.598331…`), leaving a gap
below the exact quadratic-`U³` escape boundary `H = 2 n` (`K/n = 1`, where `y_k = (k² mod p)`
achieves zero same-length collisions) and missing `the open chain`, `523`, `4717`, `two snakes`,
and `flat_alive_both` (all at `H ≈ 1.5 n`, `K/n ≈ 3/4`).

Here, a single **15-line elementary Book method** — applying Fejér sliding windows (`Wz = 2W`)
inside **sliding time blocks of length `T`** across **`q` residue strands `s_r(t) = z(q t + r)`** —
completely closes the gap all the way to the exact sharp threshold **`H < 2 n` (`K/n < 1`)**,
with ZERO Legendre polynomials, ZERO cyclic wrapping, ZERO `n₀ = 100000` threshold, and explicit
all-`n` constants:

1. **Master Local-Block `q`-Strand Sliding-Block Fejér Inequality (`qstrand_sliding_fejer_master`):**
   For EVERY `q ≥ 1`, `T ≥ 2`, `W ≥ 1` (`Wz = 2 W`), ANY parity-consistent sequence `z`
   (`∀ L i j, (z(i+L) - z i) % 2 = (z(j+L) - z j) % 2`, automatic for `permDrift2` and `2*y`),
   and ANY local block bounds `(lo r a, H r a)` on `[a, a + T)` in strand `r < q`:
     `2 ∑_{r < q} ∑_{a < nb r} blkSq(r, a) ≤ 2 (∑ nb r) T Wz + T(T - 1) Wz² + 4(T - 1) Wz · C_{same, q}(z, T)`,
   paired with local Cauchy–Schwarz `(H r a + Wz) · blkSq(r, a) ≥ (T Wz)²`.

2. **Exact Sharp `H < 2 n` (`K/n < 1`) All-Affine & Costas Ceilings (`sharp_drift_lt_2n_sameLen_ceiling`,
   `sharp_drift_lt_2n_all_affine_ceiling`, `sharp_costas_lt_n_ceiling`):**
   For EVERY rational `r / s ∈ (0, 2]` and EVERY `n : Nat` (ZERO `n₀`!), if `s · H ≤ (2 s - r) · n`:
   - `500 s³ · C_same + 600 s³ · (n + 1) ≥ r³ · n²`;
   - `1000 s³ · S_{A,B}(π) ≤ 1000 s³ · E(π) ≤ (500 s³ - 2 r³) n² + 1700 s³ n + 1200 s³`
     simultaneously across EVERY affine reading `A·v + B` (covering `the open chain`, `523`, `4717`,
     `6277`, `two snakes`, `flat_alive_right`, `flat_alive_both`, `flat_cut_g2..g16` unconditionally);
   - identical sharp `K/n ≤ 1 - r/(2s) < 1` ceiling for arbitrary integer sequences `0 ≤ y k ≤ K`
     (exact sharp limit of `y_k = (k² mod p)`).

3. **`q`-Strand & Two-Strand Harmonic-Mean Ceilings (`qstrand_uniform_all_affine_ceiling`,
   `single_strand_lt_n_all_affine_ceiling`, `two_strand_harmonic_all_affine_ceiling`):**
   - **Single-strand (`q = 2`):** If EITHER the even-position strand OR the odd-position strand has
     diameter `H_b ≤ (1 - r/s) n` — with ZERO constraint on the other strand (even if `H_global ≈ 3n`!) —
     **even-length same-length collisions alone** force `500 s³ · S_{A,B}(π) ≤ (250 s³ - 2 r³) n² + O(n)`.
   - **Two-strand harmonic mean (`q = 2`):** Whenever `n/H₀ + n/H₁ > 1` (`s(p₀ + p₁) > p₀ p₁`,
     independent of any offset between strands — e.g. `H₀ = 1.2 n, H₁ = 4 n` or `the open chain`
     `(1.5 n, 1.0 n)`), even-length same-length collisions alone force `S_{A,B}(π) ≤ (1/2 - δ) n² + O(n)`.
   - **General `q`-strand (`q ≥ 1`):** Uniform strand height `≤ (2 - r/s) n` forces
     `500 q s³ · C_{same, q} + 600 q s³ · (n + 1) ≥ r³ · n²` regardless of inter-strand offsets.

4. **Universal Prime-AP Discrepancy Floor (`zero_sameLen_forces_drift_ge_2n`) & Upgraded Sharp
   Mesoscopic Flat Trap (`odd_sharp_mesoscopic_flat_trap`, `sharp_mesoscopic_flat_implies_below_half`):**
   - Every permutation with ZERO same-length collisions (`E(π) = n(n+1)/2`, e.g. every prime AP
     `v_i = 1 + (d i mod p)`) must satisfy `diam(permDrift2) > (2 - r/s) n` for all `r³ n > 600 s³`.
   - Raises the lower drift wall of `OddFlatShapeReduction.lean`'s mesoscopic flat trap from `1.18 n`
     all the way to `(2 - r/s) n` for EVERY `r/s > 0` across ALL `n : Nat` (zero `n₀ = 100000`).
-/

set_option autoImplicit false

namespace E34SlidingFejer

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat

/-! ## Section 1: Basic Parity-Consistent Sequences & Odd-Parity Fejér Identity -/

/-- A sequence `z : Nat → Int` has constant difference parity on `0 … n` if for every length `L`,
    all length-`L` differences `z(i + L) - z(i)` have the same parity mod 2. -/
def HasConstantDiffParity (n : Nat) (z : Nat → Int) : Prop :=
  ∀ L i j, 1 ≤ L → i + L ≤ n → j + L ≤ n →
    (z (i + L) - z i) % 2 = (z (j + L) - z j) % 2

theorem permDrift2_const_diff_parity (n : Nat) (π : Nat → Nat) :
    HasConstantDiffParity n (permDrift2 n π) := by
  intro L i j _ _ _
  unfold permDrift2
  have h1 := E34OE.rangeSum_add π 0 i L
  have h2 := E34OE.rangeSum_add π 0 j L
  have he1 : rangeSum π 0 (i + L) = rangeSum π 0 i + rangeSum π i L := by simpa using h1
  have he2 : rangeSum π 0 (j + L) = rangeSum π 0 j + rangeSum π j L := by simpa using h2
  rw [he1, he2]
  have hd1 : (2 * ((rangeSum π 0 i + rangeSum π i L : Nat) : Int) -
      ((i + L : Nat) : Int) * ((n + 1 : Nat) : Int)) -
      (2 * ((rangeSum π 0 i : Nat) : Int) - (i : Int) * ((n + 1 : Nat) : Int)) =
      2 * ((rangeSum π i L : Nat) : Int) - (L : Int) * ((n + 1 : Nat) : Int) := by
    push_cast; grind
  have hd2 : (2 * ((rangeSum π 0 j + rangeSum π j L : Nat) : Int) -
      ((j + L : Nat) : Int) * ((n + 1 : Nat) : Int)) -
      (2 * ((rangeSum π 0 j : Nat) : Int) - (j : Int) * ((n + 1 : Nat) : Int)) =
      2 * ((rangeSum π j L : Nat) : Int) - (L : Int) * ((n + 1 : Nat) : Int) := by
    push_cast; grind
  rw [hd1, hd2]
  omega

theorem twoMul_const_diff_parity (n : Nat) (y : Nat → Int) :
    HasConstantDiffParity n (fun k => 2 * y k) := by
  intro L i j _ _ _
  have h1 : 2 * y (i + L) - 2 * y i = 2 * (y (i + L) - y i) := by omega
  have h2 : 2 * y (j + L) - 2 * y j = 2 * (y (j + L) - y j) := by omega
  rw [h1, h2, Int.mul_emod_right, Int.mul_emod_right]

/-- Exact odd-only Fejér sum for even `Wz = 2 * W`:
    `∑_{|d| < 2W, d odd} (2W - |d|) = 2 W² = Wz² / 2`. -/
theorem sumI_fejer_odd (W : Nat) (hW : 1 ≤ W) :
    2 * sumI (2 * (2 * W) - 1) (fun u =>
      let d : Int := (u : Int) - ((2 * W - 1 : Nat) : Int)
      if d % 2 = 1 then fejerKer (2 * W) d else 0) = ((2 * W : Nat) : Int) ^ 2 := by
  have hall := sumI_fejer_all (2 * W) (by omega)
  have hev := sumI_fejer_even W hW
  have hsplit : sumI (2 * (2 * W) - 1) (fun u =>
      fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int))) =
      sumI (2 * (2 * W) - 1) (fun u =>
        if ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 then
          fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0) +
      sumI (2 * (2 * W) - 1) (fun u =>
        if ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 1 then
          fejerKer (2 * W) ((u : Int) - ((2 * W - 1 : Nat) : Int)) else 0) := by
    rw [← sumI_add]
    apply sumI_congr; intro u _
    have hmod : ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 0 ∨
        ((u : Int) - ((2 * W - 1 : Nat) : Int)) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  dsimp only at hev ⊢
  omega

/-! ## Section 2: Single-Block Fejér Split, Cauchy–Schwarz, & Fixed-Length Parity Ceiling -/

/-- Exact Cauchy–Schwarz lower bound on a single sliding block `[0, T)` of shifted values
    `0 ≤ s t - lo ≤ H` with Fejér window `Wz ≥ 1`. -/
theorem single_block_cs (T H Wz : Nat) (hT : 1 ≤ T) (_hWz : 1 ≤ Wz)
    (s : Nat → Int) (lo : Int)
    (hs : ∀ t, t < T → lo ≤ s t ∧ s t ≤ lo + (H : Int)) :
    ((T : Int) * (Wz : Int)) ^ 2 ≤
      ((H + Wz : Nat) : Int) * binSqSum (T - 1) H Wz (fun t => s t - lo) := by
  let z' : Nat → Int := fun t => s t - lo
  have hz' : ∀ t, t ≤ T - 1 → 0 ≤ z' t ∧ z' t ≤ (H : Int) := fun t ht => by
    have := hs t (by omega)
    dsimp [z']; omega
  have hS1 : sumI (H + Wz) (binCount (T - 1) z' Wz) = (T : Int) * (Wz : Int) := by
    have h := sumI_binCount_weight (T - 1) H Wz z' hz' (fun _ => (1 : Int))
    have hL : sumI (H + Wz) (fun w => binCount (T - 1) z' Wz w * (1 : Int)) =
        sumI (H + Wz) (binCount (T - 1) z' Wz) :=
      sumI_congr (H + Wz) _ _ (fun w _ => Int.mul_one _)
    have hR : sumI ((T - 1) + 1) (fun _ => sumI Wz (fun _ => (1 : Int))) = (T : Int) * (Wz : Int) := by
      have hT1 : (T - 1) + 1 = T := by omega
      rw [hT1, sumI_congr T _ (fun _ => (Wz : Int)) (fun _ _ => by rw [sumI_const]; omega), sumI_const]
    rw [hL, hR] at h
    exact h
  have hCS := cauchy_schwarz_int (H + Wz) (fun _ => (1 : Int)) (binCount (T - 1) z' Wz)
  have h1 : sumI (H + Wz) (fun w => (1 : Int) * binCount (T - 1) z' Wz w) = (T : Int) * (Wz : Int) := by
    rw [sumI_congr (H + Wz) _ _ (fun w _ => Int.one_mul _), hS1]
  have h2 : sumI (H + Wz) (fun _ => ((1 : Int) ^ 2)) = ((H + Wz : Nat) : Int) := by
    rw [sumI_const]; omega
  rw [h1, h2] at hCS
  unfold binSqSum
  exact hCS

/-- Exact Fejér diagonal + pair-length split on a single block `[0, T)` (shift-invariant in `lo`). -/
theorem single_block_fejer_split (T H Wz : Nat) (hT : 1 ≤ T) (hWz : 1 ≤ Wz)
    (s : Nat → Int) (lo : Int)
    (hs : ∀ t, t < T → lo ≤ s t ∧ s t ≤ lo + (H : Int)) :
    binSqSum (T - 1) H Wz (fun t => s t - lo) =
      (T : Int) * (Wz : Int) +
      2 * sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
        fejerKer Wz (s (t + (d + 1)) - s t))) := by
  let z' : Nat → Int := fun t => s t - lo
  have hz' : ∀ t, t ≤ T - 1 → 0 ≤ z' t ∧ z' t ≤ (H : Int) := fun t ht => by
    have := hs t (by omega)
    dsimp [z']; omega
  rw [binSqSum_eq_pair_fejer (T - 1) H Wz z' hz']
  have hT1 : (T - 1) + 1 = T := by omega
  -- Split ∑_{i < T} ∑_{j < T} F i j into diagonal + 2 * upper triangle:
  let F : Nat → Nat → Int := fun i j => fejerKer Wz (s j - s i)
  have hF_eq : sumI ((T - 1) + 1) (fun i => sumI ((T - 1) + 1) (fun j => fejerKer Wz (z' j - z' i))) =
      sumI T (fun i => sumI T (fun j => F i j)) := by
    rw [hT1]
    apply sumI_congr; intro i _
    apply sumI_congr; intro j _
    dsimp [F, z']
    have he : s j - lo - (s i - lo) = s j - s i := by omega
    rw [he]
  rw [hF_eq]
  have hFsym : ∀ i j, F j i = F i j := by
    intro i j; dsimp [F, fejerKer]
    have : (s i - s j).natAbs = (s j - s i).natAbs := by omega
    rw [this]
  have hFdiag : ∀ i, F i i = (Wz : Int) := by
    intro i; dsimp [F, fejerKer]
    have h0 : 0 < Wz := by omega
    have : (s i - s i).natAbs = 0 := by simp
    rw [this]; simp [h0]
  have htot : sumI T (fun i => sumI T (fun j => F i j)) =
      sumI T (fun i => F i i) +
      sumI T (fun i => sumI T (fun j => if j < i then F i j else 0)) +
      sumI T (fun i => sumI T (fun j => if i < j then F i j else 0)) := by
    rw [← sumI_add, ← sumI_add]
    apply sumI_congr; intro i hi
    have hdiag_i : F i i = sumI T (fun j => if j = i then F i j else 0) :=
      (sumI_indicator_eq T i hi (F i i)).symm.trans (sumI_congr T _ _ (fun j _ => by
        by_cases h : j = i
        · subst h; simp
        · simp [h]))
    rw [hdiag_i, ← sumI_add, ← sumI_add]
    apply sumI_congr; intro j _
    by_cases h1 : j = i
    · simp [h1]
    · by_cases h2 : j < i
      · have h3 : ¬ (i < j) := by omega
        simp [h1, h2, h3]
      · have h3 : i < j := by omega
        simp [h1, h2, h3]
  have hdiag : sumI T (fun i => F i i) = (T : Int) * (Wz : Int) := by
    rw [sumI_congr T _ (fun _ => (Wz : Int)) (fun i _ => hFdiag i), sumI_const]
  have hlo_eq_hi : sumI T (fun i => sumI T (fun j => if j < i then F i j else 0)) =
      sumI T (fun i => sumI T (fun j => if i < j then F i j else 0)) := by
    rw [sumI_swap]
    apply sumI_congr; intro j _
    apply sumI_congr; intro i _
    by_cases h : j < i
    · simp [h, hFsym]
    · simp [h]
  have hhi : sumI T (fun i => sumI T (fun j => if i < j then F i j else 0)) =
      sumI T (fun i => sumI (T - 1 - i) (fun d => F i (i + (d + 1)))) := by
    apply sumI_congr; intro i hi
    have e : T = (i + 1) + (T - 1 - i) := by omega
    rw [sumI_split_eq e]
    have hA : sumI (i + 1) (fun j => if i < j then F i j else 0) = 0 := by
      rw [sumI_congr _ _ (fun _ => 0) (fun j hj => by
        have : ¬ (i < j) := by omega
        simp [this]), sumI_const]; simp
    have hB : sumI (T - 1 - i) (fun d => if i < i + 1 + d then F i (i + 1 + d) else 0) =
        sumI (T - 1 - i) (fun d => F i (i + (d + 1))) :=
      sumI_congr _ _ _ (fun d _ => by
        have he : i + 1 + d = i + (d + 1) := by omega
        simp [he])
    rw [hA, hB]; omega
  have hReidx : sumI T (fun i => sumI (T - 1 - i) (fun d => F i (i + (d + 1)))) =
      sumI (T - 1) (fun d => sumI (T - 1 - d) (fun i => F i (i + (d + 1)))) := by
    have h1 : sumI T (fun i => sumI (T - 1 - i) (fun d => F i (i + (d + 1)))) =
        sumI T (fun i => sumI (T - 1) (fun d => if d < T - 1 - i then F i (i + (d + 1)) else 0)) := by
      apply sumI_congr; intro i hi
      have e : T - 1 = (T - 1 - i) + (T - 1 - (T - 1 - i)) := by omega
      rw [sumI_split_eq e]
      have hA : sumI (T - 1 - i) (fun d => if d < T - 1 - i then F i (i + (d + 1)) else 0) =
          sumI (T - 1 - i) (fun d => F i (i + (d + 1))) :=
        sumI_congr _ _ _ (fun d hd => by simp [hd])
      have hB : sumI (T - 1 - (T - 1 - i)) (fun u =>
          if (T - 1 - i) + u < T - 1 - i then F i (i + ((T - 1 - i) + u + 1)) else 0) = 0 := by
        rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
          have : ¬ ((T - 1 - i) + u < T - 1 - i) := by omega
          simp [this]), sumI_const]; simp
      rw [hA, hB]; omega
    rw [h1, sumI_swap]
    apply sumI_congr; intro d hd
    have e : T = (T - 1 - d) + (d + 1) := by omega
    rw [sumI_split_eq e]
    have hA : sumI (T - 1 - d) (fun i => if d < T - 1 - i then F i (i + (d + 1)) else 0) =
        sumI (T - 1 - d) (fun i => F i (i + (d + 1))) :=
      sumI_congr _ _ _ (fun i hi => by
        have hc : d < T - 1 - i := by omega
        simp [hc])
    have hB : sumI (d + 1) (fun u =>
        if d < T - 1 - ((T - 1 - d) + u) then F ((T - 1 - d) + u) (((T - 1 - d) + u) + (d + 1)) else 0) = 0 := by
      rw [sumI_congr _ _ (fun _ => 0) (fun u _ => by
        have : ¬ (d < T - 1 - ((T - 1 - d) + u)) := by omega
        simp [this]), sumI_const]; simp
    rw [hA, hB]; omega
  rw [htot, hdiag, hlo_eq_hi, hhi, hReidx]
  dsimp [F]; grind

/-- Same-length collision count at a single fixed length `ℓ` (`1 ≤ ℓ ≤ n`). -/
def lenCollAt (n : Nat) (z : Nat → Int) (ℓ : Nat) : Nat :=
  (n + 1 - ℓ) - lenDiffCount n z ℓ

/-- **Exact Fixed-Length Parity-Consistent Fejér Ceiling (`fixed_len_fejer_parity_upper`):**
    For ANY `n, L, W : Nat` (`1 ≤ L ≤ n`, `1 ≤ W`), EVEN window `Wz = 2 * W`, and any `z` whose
    length-`L` differences have constant parity mod 2:
      `2 · ∑_{i=0}^{n-L} fejerKer (2W) (z(i+L) - z i) ≤ (2W)² + 2(2W) · lenCollAt n z L`. -/
theorem fixed_len_fejer_parity_upper (n L W : Nat) (_hL1 : 1 ≤ L) (hLn : L ≤ n) (hW : 1 ≤ W)
    (z : Nat → Int)
    (hpar : ∀ i j, i + L ≤ n → j + L ≤ n → (z (i + L) - z i) % 2 = (z (j + L) - z j) % 2) :
    2 * sumI (n + 1 - L) (fun i => fejerKer (2 * W) (z (i + L) - z i)) ≤
      ((2 * W : Nat) : Int) ^ 2 + 2 * ((2 * W : Nat) : Int) * (lenCollAt n z L : Int) := by
  let Wz := 2 * W
  have hWz : 1 ≤ Wz := by dsimp [Wz]; omega
  -- Rewrite ∑_{i < n + 1 - L} fejerKer Wz (z(i+L) - z i) = ∑_{u < 2Wz-1} fejerKer Wz d * lenMultAt n z L d:
  have hGroup : sumI (n + 1 - L) (fun i => fejerKer Wz (z (i + L) - z i)) =
      sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenMultAt n z L d : Int)) := by
    have hinner : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenMultAt n z L d : Int)) =
        sumI (2 * Wz - 1) (fun u => sumI (n + 1 - L) (fun i =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          if z (i + L) - z i = d then fejerKer Wz d else 0)) := by
      apply sumI_congr; intro u _
      dsimp only
      unfold lenMultAt
      rw [sumI_of_nat, ← sumI_mul_left]
      apply sumI_congr; intro i _
      split <;> simp
    rw [hinner, sumI_swap]
    apply sumI_congr; intro i _
    let val := z (i + L) - z i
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
      symm
      rw [hcon, sumI_indicator_eq (2 * Wz - 1) u0 hu0_lt]
    · have hzero : fejerKer Wz val = 0 := by unfold fejerKer; simp [hlt]
      change fejerKer Wz val = _
      rw [hzero]; symm
      rw [sumI_congr (2 * Wz - 1) _ (fun _ => 0) (fun u _ => by
        have hne : z (i + L) - z i ≠ (u : Int) - ((Wz - 1 : Nat) : Int) := by
          dsimp [val] at hlt; omega
        simp [hne]), sumI_const]; simp
  rw [hGroup]
  -- Split lenMultAt = lenHitAt + lenExcessAt:
  have hSplit : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * (lenMultAt n z L d : Int)) =
      sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenHitAt n z L d : Int)) +
      sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenExcessAt n z L d : Int)) := by
    rw [← sumI_add]
    apply sumI_congr; intro u _
    have hle := lenHitAt_le_lenMultAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int))
    have he : (lenMultAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int) =
        (lenHitAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int) +
        (lenExcessAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int) := by
      unfold lenExcessAt; omega
    dsimp only; rw [he, Int.mul_add]
  rw [hSplit]
  -- Part 1: Hit term is bounded by (2W)² / 2 (using constant parity p = (z L - z 0) % 2):
  let p : Int := (z L - z 0) % 2
  have hp_cases : p = 0 ∨ p = 1 := by dsimp [p]; omega
  have hHit : 2 * sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * (lenHitAt n z L d : Int)) ≤ ((2 * W : Nat) : Int) ^ 2 := by
    have hle_par : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenHitAt n z L d : Int)) ≤
        sumI (2 * Wz - 1) (fun u =>
          let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
          if d % 2 = p then fejerKer Wz d else 0) := by
      apply sumI_le; intro u _
      dsimp only
      have hfk_nn : 0 ≤ fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) := by unfold fejerKer; split <;> omega
      by_cases hdp : ((u : Int) - ((Wz - 1 : Nat) : Int)) % 2 = p
      · simp only [hdp, ↓reduceIte]
        have h1 : (lenHitAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int) ≤ 1 := by
          unfold lenHitAt; split <;> omega
        have := Int.mul_le_mul_of_nonneg_left h1 hfk_nn
        omega
      · simp only [hdp, ↓reduceIte]
        have hmult0 : lenMultAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) = 0 := by
          unfold lenMultAt
          have h0 : ∀ i, i < n + 1 - L →
              (if z (i + L) - z i = (u : Int) - ((Wz - 1 : Nat) : Int) then 1 else 0) = 0 := by
            intro i hi
            have hp_eq := hpar i 0 (by omega) (by omega)
            simp only [Nat.zero_add] at hp_eq
            have hne : z (i + L) - z i ≠ (u : Int) - ((Wz - 1 : Nat) : Int) := by dsimp [p] at hdp; omega
            simp [hne]
          rw [sumN_congr _ _ (fun _ => 0) h0]
          clear h0
          induction (n + 1 - L) with
          | zero => rfl
          | succ m ih => simp [sumN, ih]
        have hhit0 : lenHitAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) = 0 := by
          unfold lenHitAt; simp [hmult0]
        rw [hhit0]; simp
    have h2le := Int.mul_le_mul_of_nonneg_left hle_par (by omega : (0 : Int) ≤ 2)
    rcases hp_cases with hp0 | hp1
    · have hev := sumI_fejer_even W hW
      dsimp only [Wz] at h2le hev ⊢
      rw [hp0] at h2le
      omega
    · have hod := sumI_fejer_odd W hW
      dsimp only [Wz] at h2le hod ⊢
      rw [hp1] at h2le
      omega
  -- Part 2: Excess term is bounded by Wz * lenCollAt n z L:
  have hExc : sumI (2 * Wz - 1) (fun u =>
      let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
      fejerKer Wz d * (lenExcessAt n z L d : Int)) ≤
      (Wz : Int) * (lenCollAt n z L : Int) := by
    have h1 : sumI (2 * Wz - 1) (fun u =>
        let d : Int := (u : Int) - ((Wz - 1 : Nat) : Int)
        fejerKer Wz d * (lenExcessAt n z L d : Int)) ≤
        (Wz : Int) * sumI (2 * Wz - 1) (fun u =>
          (lenExcessAt n z L ((u : Int) - ((Wz - 1 : Nat) : Int)) : Int)) := by
      rw [← sumI_mul_left]
      apply sumI_le; intro u _
      have hfk_le : fejerKer Wz ((u : Int) - ((Wz - 1 : Nat) : Int)) ≤ (Wz : Int) := by
        unfold fejerKer; split <;> omega
      exact Int.mul_le_mul_of_nonneg_right hfk_le (by omega)
    rw [sumI_diffWindow_eq_listSumNat Wz (fun d => lenExcessAt n z L d)] at h1
    have hle := lenExcess_sum_le_len_coll n z L (diffWindow Wz) (nodup_diffWindow Wz)
    unfold lenCollAt
    have hmul := Int.mul_le_mul_of_nonneg_left (by omega :
      (listSumNat ((diffWindow Wz).map (fun d => lenExcessAt n z L d)) : Int) ≤
      (((n + 1 - L) - lenDiffCount n z L : Nat) : Int)) (by omega : 0 ≤ (Wz : Int))
    exact Int.le_trans h1 hmul
  dsimp only [Wz] at hHit hExc ⊢
  grind

/-! ## Section 3: Master Local-Block `q`-Strand Sliding-Block Fejér Theorem -/

/-- Exact total collisions on lengths `q * (d + 1)` for `0 ≤ d < T - 1` (`1 ≤ d + 1 < T`). -/
def sameLenCollStep (q n T : Nat) (z : Nat → Int) : Nat :=
  sumN (T - 1) (fun d => lenCollAt n z (q * (d + 1)))

/-- All step-`q` collisions (`1 ≤ L < T`, `q * L ≤ n`) are at most `sameLenCollZ n z`. -/
theorem sameLenCollStep_le_sameLenCollZ (q n T : Nat) (hq : 1 ≤ q) (hQT : q * (T - 1) ≤ n)
    (z : Nat → Int) :
    sameLenCollStep q n T z ≤ sameLenCollZ n z := by
  rw [← sumN_sameLenColl n z]
  unfold sameLenCollStep
  -- Show ∑_{d < T - 1} f(q * (d + 1) - 1) ≤ ∑_{r < n} f(r) via indicator filter on r < n:
  let f : Nat → Nat := fun r => (n - r) - lenDiffCount n z (r + 1)
  have hterm : ∀ d, d < T - 1 → lenCollAt n z (q * (d + 1)) = f (q * (d + 1) - 1) := by
    intro d hd
    have hpos : 1 ≤ q * (d + 1) := Nat.mul_pos hq (by omega)
    have h1 : (q * (d + 1) - 1) + 1 = q * (d + 1) := by omega
    have h2 : n + 1 - q * (d + 1) = n - (q * (d + 1) - 1) := by omega
    unfold lenCollAt; dsimp [f]; rw [h1, h2]
  rw [sumN_congr (T - 1) _ _ hterm]
  -- Every index q*(d+1) - 1 is distinct and < n:
  have hgen : ∀ (k : Nat), k ≤ T - 1 →
      sumN k (fun d => f (q * (d + 1) - 1)) ≤
      sumN n (fun r => if r < q * k ∧ (r + 1) % q = 0 then f r else 0) := by
    intro k hk
    induction k with
    | zero => simp [sumN]
    | succ k ih =>
      have hk_le : k ≤ T - 1 := by omega
      have hih := ih hk_le
      have hpos : 1 ≤ q * (k + 1) := Nat.mul_pos hq (by omega)
      have hlt_n : q * (k + 1) - 1 < n := by
        have hmul : q * (k + 1) ≤ q * (T - 1) := Nat.mul_le_mul_left q hk
        omega
      let r0 : Nat := q * (k + 1) - 1
      have hsplit : sumN n (fun r => if r < q * (k + 1) ∧ (r + 1) % q = 0 then f r else 0) =
          sumN n (fun r => if r < q * k ∧ (r + 1) % q = 0 then f r else 0) +
          sumN n (fun r => if r = r0 then f r else 0) := by
        rw [← sumN_add]
        apply sumN_congr; intro r hr
        by_cases hA : r < q * k ∧ (r + 1) % q = 0
        · have hne : r ≠ r0 := by
            dsimp [r0]
            have : q * k + 1 ≤ q * (k + 1) := by grind
            omega
          have hB : r < q * (k + 1) ∧ (r + 1) % q = 0 := ⟨by grind, hA.2⟩
          simp [hA, hne, hB]
        · by_cases hEq : r = r0
          · have hmod : (r + 1) % q = 0 := by
              rw [hEq]; dsimp [r0]
              have : q * (k + 1) - 1 + 1 = q * (k + 1) := by omega
              rw [this, Nat.mul_mod_right]
            have hlt : r < q * (k + 1) := by rw [hEq]; dsimp [r0]; omega
            rw [ite_eq_left ⟨hlt, hmod⟩, ite_eq_right hA, ite_eq_left hEq]; omega
          · have hno : ¬ (r < q * (k + 1) ∧ (r + 1) % q = 0) := by
              intro ⟨hlt, hmod⟩
              have hdvd : q ∣ r + 1 := Nat.dvd_of_mod_eq_zero hmod
              obtain ⟨m, hm⟩ := hdvd
              have hm_pos : 1 ≤ m := by
                rcases m with _ | m
                · omega
                · omega
              have hm_le : m ≤ k + 1 := by
                have : q * m < q * (k + 1) + 1 := by omega
                by_cases hgt : k + 2 ≤ m
                · have := Nat.mul_le_mul_left q hgt; grind
                · omega
              by_cases hmk : m ≤ k
              · have h1 : q * m ≤ q * k := Nat.mul_le_mul_left q hmk
                exact hA ⟨by omega, hmod⟩
              · have hmeq : m = k + 1 := by omega
                exact hEq (by dsimp [r0]; rw [hmeq] at hm; omega)
            simp [hA, hEq, hno]
      have hind : sumN n (fun r => if r = r0 then f r else 0) = f r0 := by
        have hgenI : ∀ (m : Nat), r0 < m → sumN m (fun r => if r = r0 then f r else 0) = f r0 := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            simp only [sumN]
            by_cases he : m = r0
            · have hz : sumN m (fun r => if r = r0 then f r else 0) = 0 := by
                rw [sumN_congr m _ (fun _ => 0) (fun r hr => by
                  have : r ≠ r0 := by omega
                  simp [this])]
                clear ihm hm he; induction m with | zero => rfl | succ t iht => simp [sumN, iht]
              rw [ite_eq_left he, hz, he]; omega
            · have hlt' : r0 < m := by omega
              simp [he, ihm hlt']
        exact hgenI n hlt_n
      simp only [sumN]
      rw [hsplit, hind]
      dsimp [r0]; omega
  have h1 := hgen (T - 1) (Nat.le_refl _)
  have h2 : sumN n (fun r => if r < q * (T - 1) ∧ (r + 1) % q = 0 then f r else 0) ≤ sumN n f :=
    sumN_le n _ _ (fun r _ => by split <;> omega)
  exact Nat.le_trans h1 h2

/-- Key counting lemma: for fixed strand `r < q`, fixed block length `T ≥ 2`, and fixed gap `L = d + 1`
    (`0 ≤ d < T - 1`), summing `fejerKer Wz (z(q*(a+t+L)+r) - z(q*(a+t)+r))` over all blocks `a < nb r`
    and local offsets `t < T - 1 - d` hits each global start `i = q * u + r` at most `T - 1 - d` times! -/
theorem strand_blocks_pair_sum_le (n q T Wz : Nat) (hq : 1 ≤ q) (_hT : 2 ≤ T) (d : Nat) (_hd : d < T - 1)
    (z : Nat → Int) (nb : Nat → Nat)
    (hnb : ∀ r, r < q → ∀ a, a < nb r → ∀ t, t < T → q * (a + t) + r ≤ n) :
    sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
      fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r))))) ≤
      ((T - 1 - d : Nat) : Int) *
        sumI (n + 1 - q * (d + 1)) (fun i => fejerKer Wz (z (i + q * (d + 1)) - z i)) := by
  let L : Nat := q * (d + 1)
  let g : Nat → Int := fun i => fejerKer Wz (z (i + L) - z i)
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by dsimp [g, fejerKer]; split <;> omega
  -- Swap (a, t) inside each strand r:
  have hStep1 : sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
      fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r))))) =
      sumI (T - 1 - d) (fun t => sumI q (fun r => sumI (nb r) (fun a => g (q * (a + t) + r)))) := by
    have h1 : sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
        fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r))))) =
        sumI q (fun r => sumI (T - 1 - d) (fun t => sumI (nb r) (fun a => g (q * (a + t) + r)))) := by
      apply sumI_congr; intro r _
      rw [sumI_swap]
      apply sumI_congr; intro t _
      apply sumI_congr; intro a _
      dsimp [g, L]
      have he : q * (a + (t + (d + 1))) + r = (q * (a + t) + r) + q * (d + 1) := by grind
      rw [he]
    rw [h1, sumI_swap]
  rw [hStep1, ← sumI_const (T - 1 - d) (sumI (n + 1 - L) g)]
  apply sumI_le; intro t ht
  -- For a FIXED t < T - 1 - d, all indices `q * (a + t) + r` (`r < q, a < nb r`) are DISTINCT and `< n + 1 - L`!
  -- Show ∑_{r < q} ∑_{a < nb r} g(q*(a+t)+r) ≤ ∑_{i < n + 1 - L} g(i) via mod-q residue partition!
  have hPart : sumI (n + 1 - L) g =
      sumI q (fun r => sumI (n + 1 - L) (fun i => if i % q = r then g i else 0)) := by
    rw [sumI_swap]
    apply sumI_congr; intro i _
    have hq_pos : 0 < q := by omega
    have hmod_lt : i % q < q := Nat.mod_lt i hq_pos
    have hcon : sumI q (fun r => if i % q = r then g i else 0) =
        sumI q (fun r => if r = i % q then g i else 0) :=
      sumI_congr q _ _ (fun r _ => by by_cases h : r = i % q <;> simp [h, eq_comm])
    rw [hcon, sumI_indicator_eq q (i % q) hmod_lt (g i)]
  rw [hPart]
  apply sumI_le; intro r hr
  -- For fixed r < q and t < T - 1 - d: every a < nb r gives i = q*(a+t)+r < n + 1 - L with i % q = r!
  have hBound_r : ∀ (k : Nat), k ≤ nb r →
      sumI k (fun a => g (q * (a + t) + r)) ≤
      sumI (n + 1 - L) (fun i => if i % q = r ∧ i < q * (k + t) + r then g i else 0) := by
    intro k hk
    induction k with
    | zero =>
      simp only [sumI]
      exact sumI_nonneg _ _ (fun i _ => by
        by_cases hc : i % q = r ∧ i < q * (0 + t) + r
        · rw [ite_eq_left hc]; exact hg_nn i
        · rw [ite_eq_right hc]; omega)
    | succ k ih =>
      have hih := ih (by omega)
      have ha_lt : k < nb r := by omega
      have hEnd : q * (k + (t + (d + 1))) + r ≤ n := hnb r hr k ha_lt (t + (d + 1)) (by omega)
      let i0 : Nat := q * (k + t) + r
      have hi0_lt : i0 < n + 1 - L := by dsimp [i0, L]; grind
      have hsplit : sumI (n + 1 - L) (fun i => if i % q = r ∧ i < q * (k + 1 + t) + r then g i else 0) =
          sumI (n + 1 - L) (fun i => if i % q = r ∧ i < q * (k + t) + r then g i else 0) +
          sumI (n + 1 - L) (fun i => if i = i0 then g i else 0) := by
        rw [← sumI_add]
        apply sumI_congr; intro i _
        by_cases hA : i % q = r ∧ i < q * (k + t) + r
        · have hne : i ≠ i0 := by dsimp [i0]; omega
          have hB : i % q = r ∧ i < q * (k + 1 + t) + r := ⟨hA.1, by grind⟩
          simp [hA, hne, hB]
        · by_cases hEq : i = i0
          · have hmod : i % q = r := by
              rw [hEq]; dsimp [i0]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            have hlt : i < q * (k + 1 + t) + r := by rw [hEq]; dsimp [i0]; grind
            rw [ite_eq_left ⟨hmod, hlt⟩, ite_eq_right hA, ite_eq_left hEq]; omega
          · have hno : ¬ (i % q = r ∧ i < q * (k + 1 + t) + r) := by
              intro ⟨hmod, hlt⟩
              have hdiv : i = q * (i / q) + i % q := (Nat.div_add_mod i q).symm
              rw [hmod] at hdiv
              have hq_le : i / q ≤ k + t := by
                by_cases hgt : k + 1 + t ≤ i / q
                · have := Nat.mul_le_mul_left q hgt; grind
                · omega
              by_cases hlt' : i / q < k + t
              · have h1 : q * (i / q) + q ≤ q * (k + t) := by
                  have := Nat.mul_le_mul_left q (by omega : i / q + 1 ≤ k + t); grind
                exact hA ⟨hmod, by omega⟩
              · have heq : i / q = k + t := by omega
                rw [heq] at hdiv
                exact hEq (by dsimp [i0]; omega)
            simp [hA, hEq, hno]
      have hind : sumI (n + 1 - L) (fun i => if i = i0 then g i else 0) = g i0 := by
        rw [sumI_congr _ _ (fun i => if i = i0 then g i0 else 0) (fun i _ => by
          by_cases h : i = i0 <;> simp [h]), sumI_indicator_eq (n + 1 - L) i0 hi0_lt (g i0)]
      simp only [sumI]
      rw [hsplit, hind]
      dsimp [i0]; omega
  have h1 := hBound_r (nb r) (Nat.le_refl _)
  have h2 : sumI (n + 1 - L) (fun i => if i % q = r ∧ i < q * (nb r + t) + r then g i else 0) ≤
      sumI (n + 1 - L) (fun i => if i % q = r then g i else 0) :=
    sumI_le _ _ _ (fun i _ => by
      by_cases h1 : i % q = r
      · by_cases h2 : i < q * (nb r + t) + r
        · simp [h1, h2]
        · simp [h1, h2]; exact hg_nn i
      · simp [h1])
  exact Int.le_trans h1 h2

/-- **Theorem 1 (`qstrand_sliding_fejer_master`, Master Local-Block `q`-Strand Sliding-Block Fejér):**
    For EVERY `q ≥ 1`, `T ≥ 2`, `W ≥ 1` (`Wz = 2 W`), ANY parity-consistent `z : Nat → Int`,
    ANY block counts `nb r` keeping `q * (a + t) + r ≤ n`, and ANY **local** block bounds
    `lo r a ≤ z (q * (a + t) + r) ≤ lo r a + H r a`:
      `2 ∑_{r < q} ∑_{a < nb r} blkSq(r, a) ≤ 2 (∑ nb r) T (2W) + T(T-1)(2W)² + 4(T-1)(2W) · sameLenCollStep q n T z`. -/
theorem qstrand_sliding_fejer_master (n q T W : Nat) (hq : 1 ≤ q) (hT : 2 ≤ T) (hW : 1 ≤ W)
    (hQT : q * (T - 1) ≤ n)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (nb : Nat → Nat) (lo : Nat → Nat → Int) (H : Nat → Nat → Nat)
    (hnb : ∀ r, r < q → ∀ a, a < nb r → ∀ t, t < T → q * (a + t) + r ≤ n)
    (hBnd : ∀ r, r < q → ∀ a, a < nb r → ∀ t, t < T →
      lo r a ≤ z (q * (a + t) + r) ∧ z (q * (a + t) + r) ≤ lo r a + (H r a : Int)) :
    let Wz := 2 * W
    2 * sumI q (fun r => sumI (nb r) (fun a =>
          binSqSum (T - 1) (H r a) Wz (fun t => z (q * (a + t) + r) - lo r a))) ≤
      2 * sumI q (fun r => (nb r : Int)) * (T : Int) * (Wz : Int) +
      (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
      4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep q n T z : Int) := by
  intro Wz
  have hWz : 1 ≤ Wz := by dsimp [Wz]; omega
  -- Expand each block via single_block_fejer_split:
  have hExp : sumI q (fun r => sumI (nb r) (fun a =>
        binSqSum (T - 1) (H r a) Wz (fun t => z (q * (a + t) + r) - lo r a))) =
      sumI q (fun r => (nb r : Int)) * (T : Int) * (Wz : Int) +
      2 * sumI (T - 1) (fun d => sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
        fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) := by
    have h1 : sumI q (fun r => sumI (nb r) (fun a =>
          binSqSum (T - 1) (H r a) Wz (fun t => z (q * (a + t) + r) - lo r a))) =
        sumI q (fun r => sumI (nb r) (fun a =>
          (T : Int) * (Wz : Int) +
          2 * sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
            fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) := by
      apply sumI_congr; intro r hr
      apply sumI_congr; intro a ha
      exact single_block_fejer_split T (H r a) Wz (by omega) hWz
        (fun t => z (q * (a + t) + r)) (lo r a) (hBnd r hr a ha)
    rw [h1]
    have h2 : sumI q (fun r => sumI (nb r) (fun a =>
          (T : Int) * (Wz : Int) +
          2 * sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
            fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) =
        sumI q (fun r => (nb r : Int) * ((T : Int) * (Wz : Int))) +
        2 * sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
          fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) := by
      rw [← sumI_mul_left, ← sumI_add]
      apply sumI_congr; intro r _
      rw [sumI_add, sumI_const, sumI_mul_left]
    rw [h2]
    have hDiag : sumI q (fun r => (nb r : Int) * ((T : Int) * (Wz : Int))) =
        sumI q (fun r => (nb r : Int)) * (T : Int) * (Wz : Int) := by
      rw [sumI_mul_right]; grind
    have hSwap : sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
          fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) =
        sumI (T - 1) (fun d => sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
          fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) := by
      have ha : sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1) (fun d => sumI (T - 1 - d) (fun t =>
            fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) =
          sumI q (fun r => sumI (T - 1) (fun d => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
            fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) :=
        sumI_congr q _ _ (fun r _ => sumI_swap _ _ _)
      rw [ha, sumI_swap]
    rw [hDiag, hSwap]
  rw [hExp]
  -- Bound 4 * ∑_{d < T-1} (inner) using strand_blocks_pair_sum_le + fixed_len_fejer_parity_upper:
  have hMain : 4 * sumI (T - 1) (fun d => sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
        fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r)))))) ≤
      (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
      4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep q n T z : Int) := by
    have hPerD : ∀ d, d < T - 1 →
        4 * sumI q (fun r => sumI (nb r) (fun a => sumI (T - 1 - d) (fun t =>
          fejerKer Wz (z (q * (a + (t + (d + 1))) + r) - z (q * (a + t) + r))))) ≤
        2 * ((T - 1 - d : Nat) : Int) * (Wz : Int) ^ 2 +
        4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int) := by
      intro d hd
      have h1 := strand_blocks_pair_sum_le n q T Wz hq hT d hd z nb hnb
      have hL1 : 1 ≤ q * (d + 1) := Nat.mul_pos hq (by omega)
      have hLn : q * (d + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_left q (by omega : d + 1 ≤ T - 1)) hQT
      have h2 := fixed_len_fejer_parity_upper n (q * (d + 1)) W hL1 hLn hW z
        (fun i j hi hj => hpar (q * (d + 1)) i j hL1 hi hj)
      have hmul1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ 4)
      have hmul2 := Int.mul_le_mul_of_nonneg_left h2
        (by omega : (0 : Int) ≤ 2 * ((T - 1 - d : Nat) : Int))
      have hcast : 4 * (((T - 1 - d : Nat) : Int) *
          sumI (n + 1 - q * (d + 1)) (fun i => fejerKer Wz (z (i + q * (d + 1)) - z i))) =
          2 * ((T - 1 - d : Nat) : Int) *
          (2 * sumI (n + 1 - q * (d + 1)) (fun i => fejerKer (2 * W) (z (i + q * (d + 1)) - z i))) := by
        dsimp [Wz]; grind
      have hStep := Int.le_trans hmul1 (by rw [hcast]; exact hmul2)
      have hW_eq : ((2 * W : Nat) : Int) = (Wz : Int) := by dsimp [Wz]
      rw [hW_eq] at hStep
      have hCollLe : 2 * ((T - 1 - d : Nat) : Int) * (2 * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int)) ≤
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int) := by
        have hd_le : ((T - 1 - d : Nat) : Int) ≤ ((T - 1 : Nat) : Int) := by omega
        have hnn : 0 ≤ 4 * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have h := Int.mul_le_mul_of_nonneg_right hd_le hnn
        grind
      have hExp2 : 2 * ((T - 1 - d : Nat) : Int) * ((Wz : Int) ^ 2 + 2 * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int)) =
          2 * ((T - 1 - d : Nat) : Int) * (Wz : Int) ^ 2 +
          2 * ((T - 1 - d : Nat) : Int) * (2 * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int)) := by grind
      omega
    rw [← sumI_mul_left]
    have hSumLe := sumI_le (T - 1) _ _ hPerD
    rw [sumI_add] at hSumLe
    have hSum1 : sumI (T - 1) (fun d => 2 * ((T - 1 - d : Nat) : Int) * (Wz : Int) ^ 2) =
        (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 := by
      rw [sumI_mul_right]
      have hgen : ∀ m : Nat, sumI m (fun d => 2 * ((m - d : Nat) : Int)) =
          ((m + 1 : Nat) : Int) * (m : Int) := by
        intro m
        induction m with
        | zero => simp [sumI]
        | succ m ih =>
          have h1 : sumI (m + 1) (fun d => 2 * ((m + 1 - d : Nat) : Int)) =
              sumI m (fun d => 2 * ((m - d : Nat) : Int) + 2) + 2 := by
            simp only [sumI]
            have he : m + 1 - m = 1 := by omega
            rw [he]
            congr 1
            exact sumI_congr m _ _ (fun d hd => by
              have : ((m + 1 - d : Nat) : Int) = ((m - d : Nat) : Int) + 1 := by omega
              omega)
          rw [h1, sumI_add, sumI_const, ih]
          push_cast; grind
      have hT1 : (T - 1) + 1 = T := by omega
      have hTri := hgen (T - 1)
      rw [hT1] at hTri
      rw [hTri]
    have hSum2 : sumI (T - 1) (fun d => 4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (lenCollAt n z (q * (d + 1)) : Int)) =
        4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep q n T z : Int) := by
      rw [sumI_mul_left]
      congr 1
      unfold sameLenCollStep
      exact (sumI_of_nat (T - 1) (fun d => lenCollAt n z (q * (d + 1)))).symm
    rw [hSum1, hSum2] at hSumLe
    exact hSumLe
  grind

/-! ## Section 4: Exact Sharp `H < 2 n` (`K/n < 1`) & General `q`-Strand Ceilings -/

/-- **Theorem 2 (`qstrand_uniform_coll_floor`):**
    For EVERY `q ≥ 1`, EVERY rational gap `r / s ∈ (0, 2]` (`0 < r`, `r ≤ 2 * s`), EVERY `n : Nat`,
    and EVERY parity-consistent `z` whose `q` strands each stay inside a strip `[lo r, lo r + H]`
    of height `s * H ≤ (2 * s - r) * n` (with arbitrary inter-strand shifts `lo r`!):
      `500 q s³ · sameLenCollZ n z + 600 q s³ · (n + 1) ≥ r³ · n²`.
    In particular, at `q = 1` this hits the **exact sharp quadratic-`U³` threshold `H < 2 n`**
    with ZERO `n₀` threshold! -/
theorem qstrand_uniform_coll_floor (n q r s H : Nat) (hq : 1 ≤ q) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hH : s * H ≤ (2 * s - r) * n)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (lo : Nat → Int)
    (hBnd : ∀ j, j < q → ∀ t, q * t + j ≤ n →
      lo j ≤ z (q * t + j) ∧ z (q * t + j) ≤ lo j + (H : Int)) :
    r ^ 3 * (n * n) ≤ 500 * q * s ^ 3 * sameLenCollZ n z + 600 * q * s ^ 3 * (n + 1) := by
  have hs_pos : 0 < s := by omega
  have hs3_pos : 0 < s ^ 3 := Nat.pow_pos (n := 3) hs_pos
  -- Small-n regime: r * n < 150 * q * s ⇒ r³ n² ≤ 600 q s³ n!
  by_cases hsmall : r * n < 150 * q * s
  · have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
      have : r * r ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hrs hrs
      have e1 : r ^ 2 = r * r := by grind
      have e2 : (2 * s) * (2 * s) = 4 * s ^ 2 := by grind
      omega
    have h1 : r ^ 3 * (n * n) = (r * n) * (r ^ 2 * n) := by grind
    have h2 : (r * n) * (r ^ 2 * n) ≤ (150 * q * s) * (4 * s ^ 2 * n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hr2)
    have h3 : (150 * q * s) * (4 * s ^ 2 * n) = 600 * q * s ^ 3 * n := by grind
    grind
  · -- Large-n regime: r * n ≥ 150 * q * s.
    have hbig : 150 * q * s ≤ r * n := by omega
    let T : Nat := (r * n) / (6 * q * s)
    let W : Nat := (r * n) / (6 * s)
    let Wz : Nat := 2 * W
    have h6qs_pos : 0 < 6 * q * s := Nat.mul_pos (Nat.mul_pos (by omega) hq) hs_pos
    have h6s_pos : 0 < 6 * s := by omega
    have hT_ge : 25 ≤ T := by
      dsimp [T]
      exact (Nat.le_div_iff_mul_le h6qs_pos).mpr (by grind)
    have hW_ge : 25 ≤ W := by
      dsimp [W]
      have h1 : 150 * s ≤ r * n := by
        have := Nat.mul_le_mul_right (150 * s) hq; grind
      exact (Nat.le_div_iff_mul_le h6s_pos).mpr (by grind)
    have hT_ub : 6 * q * s * T ≤ r * n := Nat.mul_div_le (r * n) (6 * q * s)
    have hT_lb : r * n < 6 * q * s * T + 6 * q * s := by
      have h := Nat.div_add_mod (r * n) (6 * q * s)
      have hm := Nat.mod_lt (r * n) h6qs_pos
      dsimp [T]; grind
    have hW_ub : 6 * s * W ≤ r * n := Nat.mul_div_le (r * n) (6 * s)
    have hW_lb : r * n < 6 * s * W + 6 * s := by
      have h := Nat.div_add_mod (r * n) (6 * s)
      have hm := Nat.mod_lt (r * n) h6s_pos
      dsimp [W]; grind
    have hWz_ub : 3 * s * Wz ≤ r * n := by dsimp [Wz]; grind
    have hWz_lb : r * n < 3 * s * Wz + 6 * s := by dsimp [Wz]; grind
    -- Check q * T ≤ n / 3 and q * (T - 1) ≤ n:
    have hqT_le : 3 * (q * T) ≤ n := by
      have h1 : 6 * s * (q * T) ≤ 2 * s * n := by
        have h2 : r * n ≤ 2 * s * n := Nat.mul_le_mul_right n hrs
        grind
      have h2 : s * (3 * (q * T)) ≤ s * n := by grind
      exact Nat.le_of_mul_le_mul_left h2 hs_pos
    have hQT_le : q * (T - 1) ≤ n := by
      have : q * (T - 1) ≤ q * T := Nat.mul_le_mul_left q (by omega)
      omega
    -- Uniform block count per strand: nb_const = n / q + 1 - T:
    have hn_ge_qT : q * T ≤ n := by omega
    have hdiv_ge : T ≤ n / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by grind)
    let nb0 : Nat := n / q + 1 - T
    have hnb_ok : ∀ j, j < q → ∀ a, a < nb0 → ∀ t, t < T → q * (a + t) + j ≤ n := by
      intro j hj a ha t ht
      have h1 : a + t + 1 ≤ n / q := by dsimp [nb0] at ha; omega
      have h2 : q * (a + t + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
      have h3 : q * (n / q) ≤ n := Nat.mul_div_le n q
      grind
    -- Apply Master Theorem + single_block_cs on all q * nb0 blocks!
    have hMaster := qstrand_sliding_fejer_master n q T W hq (by omega) (by omega) hQT_le
      z hpar (fun _ => nb0) (fun j _ => lo j) (fun _ _ => H) hnb_ok
      (fun j hj a ha t ht => hBnd j hj (a + t) (hnb_ok j hj a ha t ht))
    -- Lower bound LHS using single_block_cs on every block:
    have hCS_all : ((q : Int) * (nb0 : Int)) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((H + Wz : Nat) : Int) *
          sumI q (fun j => sumI nb0 (fun a =>
            binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo j))) := by
      rw [← sumI_mul_left]
      have h1 : ((q : Int) * (nb0 : Int)) * ((T : Int) * (Wz : Int)) ^ 2 =
          sumI q (fun _ => sumI nb0 (fun _ => ((T : Int) * (Wz : Int)) ^ 2)) := by
        rw [sumI_const, sumI_const]; grind
      rw [h1]
      apply sumI_le; intro j hj
      rw [← sumI_mul_left]
      apply sumI_le; intro a ha
      exact single_block_cs T H Wz (by omega) (by dsimp [Wz]; omega)
        (fun t => z (q * (a + t) + j)) (lo j)
        (fun t ht => hBnd j hj (a + t) (hnb_ok j hj a ha t ht))
    have hNbSum : sumI q (fun _ => (nb0 : Int)) = (q : Int) * (nb0 : Int) := by
      rw [sumI_const]
    dsimp only at hMaster
    rw [hNbSum] at hMaster
    have hCollLe : sameLenCollStep q n T z ≤ sameLenCollZ n z :=
      sameLenCollStep_le_sameLenCollZ q n T hq hQT_le z
    have hHW_pos : (0 : Int) < ((H + Wz : Nat) : Int) := by dsimp [Wz]; omega
    -- Combine hCS_all and hMaster:
    have hComb : 2 * ((q : Int) * (nb0 : Int)) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((H + Wz : Nat) : Int) *
          (2 * ((q : Int) * (nb0 : Int)) * (T : Int) * (Wz : Int) +
           (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
           4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
      have hL := Int.mul_le_mul_of_nonneg_left hCS_all (by omega : (0 : Int) ≤ 2)
      have hR := Int.mul_le_mul_of_nonneg_left hMaster (by omega : (0 : Int) ≤ ((H + Wz : Nat) : Int))
      have hM_le : 2 * ((q : Int) * (nb0 : Int)) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep q n T z : Int) ≤
          2 * ((q : Int) * (nb0 : Int)) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
        have hnn : 0 ≤ 4 * ((T - 1 : Nat) : Int) * (Wz : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have := Int.mul_le_mul_of_nonneg_left (by omega : (sameLenCollStep q n T z : Int) ≤ (sameLenCollZ n z : Int)) hnn
        omega
      have hR' := Int.le_trans hR (Int.mul_le_mul_of_nonneg_left hM_le (by omega : 0 ≤ ((H + Wz : Nat) : Int)))
      have he1 : 2 * (((q : Int) * (nb0 : Int)) * ((T : Int) * (Wz : Int)) ^ 2) =
          2 * ((q : Int) * (nb0 : Int)) * ((T : Int) * (Wz : Int)) ^ 2 := by grind
      have he2 : 2 * (((H + Wz : Nat) : Int) * sumI q (fun j => sumI nb0 (fun a =>
            binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo j)))) =
          ((H + Wz : Nat) : Int) * (2 * sumI q (fun j => sumI nb0 (fun a =>
            binSqSum (T - 1) H Wz (fun t => z (q * (a + t) + j) - lo j)))) := by grind
      rw [he1] at hL; rw [he2] at hL
      exact Int.le_trans hL hR'
    -- Cancel T * Wz > 0 (using T - 1 ≤ T):
    have hTWz_pos : (0 : Int) < (T : Int) * (Wz : Int) :=
      Int.mul_pos (by omega) (by dsimp [Wz]; omega)
    have hDivTW : (T : Int) * (Wz : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int)) ≤
        ((H + Wz : Nat) : Int) * (2 * ((q : Int) * (nb0 : Int)) + 4 * (sameLenCollZ n z : Int)) := by
      have h1 : (T : Int) * (Wz : Int) *
          ((T : Int) * (Wz : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int))) ≤
          (T : Int) * (Wz : Int) *
          (((H + Wz : Nat) : Int) * (2 * ((q : Int) * (nb0 : Int)) + 4 * (sameLenCollZ n z : Int))) := by
        have hT1_le : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
        have hsq_le : ((H + Wz : Nat) : Int) * ((T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2) ≤
            ((H + Wz : Nat) : Int) * ((T : Int) * (T : Int) * (Wz : Int) ^ 2) := by
          have hnn : 0 ≤ ((H + Wz : Nat) : Int) * (T : Int) * (Wz : Int) ^ 2 :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg _)
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn
          grind
        have hcl_le : ((H + Wz : Nat) : Int) * (4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) ≤
            ((H + Wz : Nat) : Int) * (4 * (T : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
          have hnn : 0 ≤ 4 * ((H + Wz : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn
          grind
        grind
      exact Int.le_of_mul_le_mul_left h1 hTWz_pos
    -- Bound q * nb0 ≥ n + 1 - q * T AND q * nb0 ≤ n + q:
    have hqnb_ge : (n : Int) + 1 - (q : Int) * (T : Int) ≤ (q : Int) * (nb0 : Int) := by
      have hdm := Nat.div_add_mod n q
      have hml := Nat.mod_lt n (by omega : 0 < q)
      have hnb0_cast : (nb0 : Int) = ((n / q : Nat) : Int) + 1 - (T : Int) := by dsimp [nb0]; omega
      rw [hnb0_cast]; grind
    have hqnb_le : (q : Int) * (nb0 : Int) ≤ (n : Int) + (q : Int) := by
      have hle : q * (n / q) ≤ n := Nat.mul_div_le n q
      have hnb0_cast : (nb0 : Int) = ((n / q : Nat) : Int) + 1 - (T : Int) := by dsimp [nb0]; omega
      rw [hnb0_cast]; grind
    -- Bound H + Wz ≤ 2 * n AND 3 * s * (2 * q * nb0 - (H + Wz)) ≥ r * n:
    have hHW_le_2n : ((H + Wz : Nat) : Int) ≤ 2 * (n : Int) := by
      have h1 : 3 * (s : Int) * ((H + Wz : Nat) : Int) ≤ 3 * (s : Int) * (2 * (n : Int)) := by
        have hHc : (s : Int) * (H : Int) ≤ (2 * (s : Int) - (r : Int)) * (n : Int) := by
          have := Int.ofNat_le.mpr hH
          have h2sr : ((2 * s - r : Nat) : Int) = 2 * (s : Int) - (r : Int) := by omega
          rw [Int.natCast_mul, Int.natCast_mul, h2sr] at this; exact this
        have hWzc : 3 * (s : Int) * (Wz : Int) ≤ (r : Int) * (n : Int) := by
          have := Int.ofNat_le.mpr hWz_ub; push_cast at this; grind
        have hHWc : ((H + Wz : Nat) : Int) = (H : Int) + (Wz : Int) := by omega
        rw [hHWc]; grind
      exact Int.le_of_mul_le_mul_left h1 (by omega : (0 : Int) < 3 * (s : Int))
    have hMargin : (r : Int) * (n : Int) ≤
        3 * (s : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int)) := by
      have hHc : (s : Int) * (H : Int) ≤ (2 * (s : Int) - (r : Int)) * (n : Int) := by
        have := Int.ofNat_le.mpr hH
        have h2sr : ((2 * s - r : Nat) : Int) = 2 * (s : Int) - (r : Int) := by omega
        rw [Int.natCast_mul, Int.natCast_mul, h2sr] at this; exact this
      have hWzc : 3 * (s : Int) * (Wz : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hWz_ub; push_cast at this; grind
      have hTc : 6 * (s : Int) * ((q : Int) * (T : Int)) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hT_ub; push_cast at this; grind
      have hHWc : ((H + Wz : Nat) : Int) = (H : Int) + (Wz : Int) := by omega
      rw [hHWc]
      have hmul6 := Int.mul_le_mul_of_nonneg_left hqnb_ge (by omega : (0 : Int) ≤ 6 * (s : Int))
      grind
    -- Bound T and Wz from below: 25 * (6 * q * s * T) ≥ 24 * (r * n) and 25 * (3 * s * Wz) ≥ 24 * (r * n):
    have hT_frac : 24 * ((r : Int) * (n : Int)) ≤ 25 * (6 * (q : Int) * (s : Int) * (T : Int)) := by
      have hbigI : 150 * (q : Int) * (s : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hbig; push_cast at this; grind
      have hlbI : (r : Int) * (n : Int) < 6 * (q : Int) * (s : Int) * (T : Int) + 6 * (q : Int) * (s : Int) := by
        have := Int.ofNat_lt.mpr hT_lb; push_cast at this; grind
      grind
    have hWz_frac : 24 * ((r : Int) * (n : Int)) ≤ 25 * (3 * (s : Int) * (Wz : Int)) := by
      have hbigI : 150 * (s : Int) ≤ (r : Int) * (n : Int) := by
        have h1 : 150 * s ≤ 150 * q * s := by
          have := Nat.mul_le_mul_right (150 * s) hq; grind
        have := Int.ofNat_le.mpr (Nat.le_trans h1 hbig); push_cast at this; grind
      have hlbI : (r : Int) * (n : Int) < 3 * (s : Int) * (Wz : Int) + 6 * (s : Int) := by
        have := Int.ofNat_lt.mpr hWz_lb; push_cast at this; grind
      grind
    -- Multiply T_frac, Wz_frac, and hMargin to get the cubic lower bound:
    have hProd : (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) * ((r : Int) * (n : Int)) ≤
        (25 * (6 * (q : Int) * (s : Int) * (T : Int))) * (25 * (3 * (s : Int) * (Wz : Int))) *
        (3 * (s : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int))) := by
      have h1 := Int.mul_le_mul hT_frac hWz_frac (by omega) (by
        exact Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)))
      have hnn1 : 0 ≤ (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) :=
        Int.mul_nonneg (by omega) (by omega)
      have hnn2 : 0 ≤ (25 * (6 * (q : Int) * (s : Int) * (T : Int))) * (25 * (3 * (s : Int) * (Wz : Int))) :=
        Int.le_trans hnn1 h1
      exact Int.mul_le_mul h1 hMargin (by omega) hnn2
    -- Plug hDivTW into hProd:
    have hCoeff : 0 ≤ 33750 * (q : Int) * (s : Int) ^ 3 :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.pow_nonneg (by omega))
    have hRHS_eq : (25 * (6 * (q : Int) * (s : Int) * (T : Int))) * (25 * (3 * (s : Int) * (Wz : Int))) *
        (3 * (s : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int))) =
        33750 * (q : Int) * (s : Int) ^ 3 *
        ((T : Int) * (Wz : Int) * (2 * ((q : Int) * (nb0 : Int)) - ((H + Wz : Nat) : Int))) := by grind
    rw [hRHS_eq] at hProd
    have hStep2 := Int.le_trans hProd (Int.mul_le_mul_of_nonneg_left hDivTW hCoeff)
    -- Replace H + Wz ≤ 2 * n and q * nb0 ≤ n + q (note 2 * n + 2 * q ≤ 4 * n since q ≤ r*n/(150*s) ≤ n/75):
    have hq_le_n : (q : Int) ≤ (n : Int) := by
      have h1 : 150 * q * s ≤ 2 * s * n := Nat.le_trans hbig (Nat.mul_le_mul_right n hrs)
      have h2 : s * q ≤ s * n := by grind
      have := Nat.le_of_mul_le_mul_left h2 hs_pos; omega
    have hHW_step : ((H + Wz : Nat) : Int) * (2 * ((q : Int) * (nb0 : Int)) + 4 * (sameLenCollZ n z : Int)) ≤
        (2 * (n : Int)) * (4 * (n : Int) + 4 * (sameLenCollZ n z : Int)) := by
      have h1 : 2 * ((q : Int) * (nb0 : Int)) + 4 * (sameLenCollZ n z : Int) ≤
          4 * (n : Int) + 4 * (sameLenCollZ n z : Int) := by omega
      have hnn : 0 ≤ 2 * ((q : Int) * (nb0 : Int)) + 4 * (sameLenCollZ n z : Int) := by
        have : 0 ≤ (q : Int) * (nb0 : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
      exact Int.mul_le_mul hHW_le_2n h1 hnn (by omega)
    have hStep3 := Int.le_trans hStep2 (Int.mul_le_mul_of_nonneg_left hHW_step hCoeff)
    -- Cancel n > 0! Notice 24 * 24 = 576, 33750 * 8 = 270000, and 270000 / 576 = 468.75 < 500!
    have hn_pos : (0 : Int) < (n : Int) := by
      have h150 : 0 < 150 * q * s := Nat.mul_pos (Nat.mul_pos (by omega) hq) hs_pos
      have : 0 < r * n := by omega
      rcases n with _ | n'
      · simp at this
      · omega
    have hFinalI : (n : Int) * (576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int)))) ≤
        (n : Int) * (270000 * (q : Int) * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + (n : Int))) := by
      have hL_eq : (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) * ((r : Int) * (n : Int)) =
          (n : Int) * (576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int)))) := by grind
      have hR_eq : 33750 * (q : Int) * (s : Int) ^ 3 * ((2 * (n : Int)) * (4 * (n : Int) + 4 * (sameLenCollZ n z : Int))) =
          (n : Int) * (270000 * (q : Int) * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + (n : Int))) := by grind
      rw [← hL_eq, ← hR_eq]; exact hStep3
    have hCanc := Int.le_of_mul_le_mul_left hFinalI hn_pos
    -- 576 * 500 = 288000 ≥ 270000!
    have hL_cast : ((576 * (r ^ 3 * (n * n)) : Nat) : Int) =
        576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int))) := by
      simp only [Int.natCast_mul, Int.natCast_pow]; rfl
    have hR_cast : ((270000 * q * s ^ 3 * (sameLenCollZ n z + n) : Nat) : Int) =
        270000 * (q : Int) * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + (n : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]; rfl
    have hNat : 576 * (r ^ 3 * (n * n)) ≤ 270000 * q * s ^ 3 * (sameLenCollZ n z + n) :=
      Int.ofNat_le.mp (by rw [hL_cast, hR_cast]; exact hCanc)
    have h500 : 270000 * q * s ^ 3 * (sameLenCollZ n z + n) ≤
        576 * (500 * q * s ^ 3 * sameLenCollZ n z + 600 * q * s ^ 3 * (n + 1)) := by
      grind
    omega

/-- **Theorem 3 (`qstrand_uniform_all_affine_ceiling`):**
    For EVERY `q ≥ 1`, `0 < r ≤ 2 * s`, `n : Nat`, `π : Nat → Nat`, and EVERY affine reading
    `A·v + B` (`A ≥ 1`), if each of the `q` residue strands of `permDrift2 n π` stays inside a strip
    of height `≤ (2 - r/s) n` (arbitrary inter-strand offsets!):
      `1000 q s³ · affineDistinctCount A B n π ≤ 1000 q s³ · sameLenCount n π ≤ (500 q s³ - 2 r³) n² + 1700 q s³ n + 1200 q s³`. -/
theorem qstrand_uniform_all_affine_ceiling (n q r s H A B : Nat) (hq : 1 ≤ q) (hr : 0 < r)
    (hrs : r ≤ 2 * s) (hH : s * H ≤ (2 * s - r) * n) (_hA : 1 ≤ A)
    (π : Nat → Nat) (lo : Nat → Int)
    (hBnd : ∀ j, j < q → ∀ t, q * t + j ≤ n →
      lo j ≤ permDrift2 n π (q * t + j) ∧ permDrift2 n π (q * t + j) ≤ lo j + (H : Int)) :
    1000 * q * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * q * s ^ 3 * sameLenCount n π ∧
    1000 * q * s ^ 3 * sameLenCount n π ≤
      (500 * q * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * q * s ^ 3 * n + 1200 * q * s ^ 3 := by
  have hAff := E34TwoAxis.affine_le_sameLen A B n π
  have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h; exact h
  have hColl := qstrand_uniform_coll_floor n q r s H hq hr hrs hH (permDrift2 n π)
    (permDrift2_const_diff_parity n π) lo hBnd
  have hLe := sameLenCountZ_le n (permDrift2 n π)
  unfold sameLenCollZ at hColl
  rw [hEeq] at hColl hLe
  have h2tri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have hd : 2 ∣ n * (n + 1) := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; grind⟩
      · exact ⟨n * (k + 1), by rw [hk]; grind⟩
    exact Nat.mul_div_cancel' hd
  have h2E : 2 * sameLenCount n π + 2 * (n * (n + 1) / 2 - sameLenCount n π) = n * (n + 1) := by
    omega
  have hr3_le : 2 * r ^ 3 ≤ 500 * q * s ^ 3 := by
    have : r ^ 3 ≤ 8 * s ^ 3 := by
      have h2 := Nat.mul_le_mul hrs hrs
      have h3 := Nat.mul_le_mul h2 hrs
      have e1 : r ^ 3 = r * r * r := by grind
      have e2 : (2 * s) * (2 * s) * (2 * s) = 8 * s ^ 3 := by grind
      omega
    have hq1 : 8 * s ^ 3 ≤ 8 * q * s ^ 3 := by
      have := Nat.mul_le_mul_right (8 * s ^ 3) hq; grind
    grind
  refine ⟨Nat.mul_le_mul_left (1000 * q * s ^ 3) hAff, ?_⟩
  have hmul := Nat.mul_le_mul_left (500 * q * s ^ 3) (Nat.le_of_eq h2E)
  have hnn : 2 * (r ^ 3 * (n * n)) ≤
      2 * (500 * q * s ^ 3 * (n * (n + 1) / 2 - sameLenCount n π) + 600 * q * s ^ 3 * (n + 1)) :=
    Nat.mul_le_mul_left 2 hColl
  have hSub : (500 * q * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
      500 * q * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr3_le]
  have hn2 : n * (n + 1) = n * n + n := by grind
  grind

/-- **Theorem 4 (`sharp_drift_lt_2n_all_affine_ceiling`, Exact Sharp `H < 2 n` / `K/n < 1` Wall):**
    Specialization of `qstrand_uniform_all_affine_ceiling` to `q = 1`:
    for EVERY rational `r / s ∈ (0, 2]`, EVERY `n : Nat`, EVERY `π : Nat → Nat` whose drift diameter
    satisfies `s * H ≤ (2 * s - r) * n`, and EVERY affine reading `A·v + B` (`A ≥ 1`):
      `1000 s³ · S_{A,B}(π) ≤ 1000 s³ · E(π) ≤ (500 s³ - 2 r³) n² + 1700 s³ n + 1200 s³`.
    Completely supersedes `CNT-43 ✓`'s `0.59` ceiling and reaches the exact sharp `K/n < 1` limit! -/
theorem sharp_drift_lt_2n_all_affine_ceiling (n r s H A B : Nat) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hH : s * H ≤ (2 * s - r) * n) (hA : 1 ≤ A)
    (π : Nat → Nat) (z0 : Int)
    (hz : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    1000 * s ^ 3 * affineDistinctCount A B n π ≤ 1000 * s ^ 3 * sameLenCount n π ∧
    1000 * s ^ 3 * sameLenCount n π ≤
      (500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * s ^ 3 * n + 1200 * s ^ 3 := by
  have h := qstrand_uniform_all_affine_ceiling n 1 r s H A B (by omega) hr hrs hH hA π
    (fun _ => z0) (fun j hj t ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hz (1 * t + 0) ht)
  simpa only [Nat.mul_one] using h

/-- **Theorem 5 (`sharp_costas_lt_n_ceiling`, Sharp `K/n < 1` Compressed Costas Ceiling):**
    With ZERO permutation assumption, for EVERY `0 < r ≤ 2 * s`, EVERY `n : Nat`, and EVERY integer
    sequence `y : Nat → Int` with `0 ≤ y k ≤ K` and `2 * s * K ≤ (2 * s - r) * n` (`K/n ≤ 1 - r/(2s) < 1`):
      `1000 s³ · sameLenCountZ n y ≤ (500 s³ - 2 r³) n² + 1700 s³ n + 1200 s³`.
    EXACTLY SHARP: `y_k = (k² mod p)` achieves `sameLenCountZ = p(p-1)/2` (zero collisions) at `K/n = (p-1)/p → 1`. -/
theorem sharp_costas_lt_n_ceiling (n r s K : Nat) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hK : 2 * s * K ≤ (2 * s - r) * n)
    (y : Nat → Int) (hy : ∀ k, k ≤ n → 0 ≤ y k ∧ y k ≤ (K : Int)) :
    1000 * s ^ 3 * sameLenCountZ n y ≤
      (500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * s ^ 3 * n + 1200 * s ^ 3 := by
  let z : Nat → Int := fun k => 2 * y k
  have hH : s * (2 * K) ≤ (2 * s - r) * n := by grind
  have hColl := qstrand_uniform_coll_floor n 1 r s (2 * K) (by omega) hr hrs hH z
    (twoMul_const_diff_parity n y) (fun _ => 0)
    (fun j hj t ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      have := hy (1 * t) (by omega)
      dsimp [z]; omega)
  have hEq : sameLenCountZ n z = sameLenCountZ n y := sameLenCountZ_double n y
  have hLe := sameLenCountZ_le n y
  unfold sameLenCollZ at hColl
  rw [hEq] at hColl
  have h2tri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have hd : 2 ∣ n * (n + 1) := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; grind⟩
      · exact ⟨n * (k + 1), by rw [hk]; grind⟩
    exact Nat.mul_div_cancel' hd
  have h2E : 2 * sameLenCountZ n y + 2 * (n * (n + 1) / 2 - sameLenCountZ n y) = n * (n + 1) := by
    omega
  have hr3_le : 2 * r ^ 3 ≤ 500 * s ^ 3 := by
    have : r ^ 3 ≤ 8 * s ^ 3 := by
      have h2 := Nat.mul_le_mul hrs hrs
      have h3 := Nat.mul_le_mul h2 hrs
      have e1 : r ^ 3 = r * r * r := by grind
      have e2 : (2 * s) * (2 * s) * (2 * s) = 8 * s ^ 3 := by grind
      omega
    omega
  have hSub : (500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
      500 * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr3_le]
  have hn2 : n * (n + 1) = n * n + n := by grind
  simp only [Nat.mul_one] at hColl
  have hmul := Nat.mul_le_mul_left (500 * s ^ 3) (Nat.le_of_eq h2E)
  have hnn : 2 * (r ^ 3 * (n * n)) ≤
      2 * (500 * s ^ 3 * (n * (n + 1) / 2 - sameLenCountZ n y) + 600 * s ^ 3 * (n + 1)) :=
    Nat.mul_le_mul_left 2 hColl
  grind

/-! ## Section 5: Single-Strand `< n` Ceiling & Two-Strand Harmonic-Mean Theorem (`q = 2`) -/

/-- **Theorem 6 (`single_strand_lt_n_coll_floor`):**
    If **EITHER** the even-position strand (`b = 0`) **OR** the odd-position strand (`b = 1`)
    has diameter `s * Hb ≤ (s - r) * n` (`0 < r ≤ s`), with **ZERO constraint on the other strand**,
    then even-length same-length collisions ALONE satisfy:
      `250 s³ · sameLenCollZ n z + 300 s³ · (n + 1) ≥ r³ · n²`. -/
theorem single_strand_lt_n_coll_floor (n b r s Hb : Nat) (hb : b < 2) (hr : 0 < r) (hrs : r ≤ s)
    (hHb : s * Hb ≤ (s - r) * n)
    (z : Nat → Int) (hpar : HasConstantDiffParity n z)
    (lo_b : Int)
    (hBnd : ∀ t, 2 * t + b ≤ n → lo_b ≤ z (2 * t + b) ∧ z (2 * t + b) ≤ lo_b + (Hb : Int)) :
    r ^ 3 * (n * n) ≤ 250 * s ^ 3 * sameLenCollZ n z + 300 * s ^ 3 * (n + 1) := by
  have hs_pos : 0 < s := by omega
  by_cases hsmall : r * n < 150 * s
  · have hr2 : r ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hrs 2
    have h1 : r ^ 3 * (n * n) = (r * n) * (r ^ 2 * n) := by grind
    have h2 : (r * n) * (r ^ 2 * n) ≤ (150 * s) * (s ^ 2 * n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hr2)
    have h3 : (150 * s) * (s ^ 2 * n) = 150 * s ^ 3 * n := by grind
    grind
  · have hbig : 150 * s ≤ r * n := by omega
    let T : Nat := (r * n) / (6 * s)
    let W : Nat := (r * n) / (6 * s)
    let Wz : Nat := 2 * W
    have h6s_pos : 0 < 6 * s := by omega
    have hT_ge : 25 ≤ T := (Nat.le_div_iff_mul_le h6s_pos).mpr (by grind)
    have hW_ge : 25 ≤ W := hT_ge
    have hT_ub : 6 * s * T ≤ r * n := Nat.mul_div_le (r * n) (6 * s)
    have hT_lb : r * n < 6 * s * T + 6 * s := by
      have h := Nat.div_add_mod (r * n) (6 * s)
      have hm := Nat.mod_lt (r * n) h6s_pos
      dsimp [T]; grind
    have hWz_ub : 3 * s * Wz ≤ r * n := by dsimp [Wz, W]; grind
    have hWz_lb : r * n < 3 * s * Wz + 6 * s := by dsimp [Wz, W]; grind
    have h2T_le : 2 * T ≤ n := by
      have h1 : 6 * s * T ≤ s * n := Nat.le_trans hT_ub (Nat.mul_le_mul_right n hrs)
      have h2 : s * (2 * T) ≤ s * n := by grind
      exact Nat.le_of_mul_le_mul_left h2 hs_pos
    have h2T1_le : 2 * (T - 1) ≤ n := by omega
    -- Choose nb b = n / 2 - T + 1 (if b = 0, even better; for b = 1, 2*(a+t)+1 ≤ n needs a+t < (n+1)/2):
    -- Clean universal choice: nb_b = (n - b) / 2 + 1 - T; other strand gets nb = 0 (dropped cleanly!).
    have hmb_ge : T ≤ (n - b) / 2 := by
      have h1 : 2 * T ≤ n - b := by
        have h1' : 6 * s * T ≤ s * n := Nat.le_trans hT_ub (Nat.mul_le_mul_right n hrs)
        have hn_ge : 150 ≤ n := by
          have : 150 * s ≤ s * n := Nat.le_trans hbig (Nat.mul_le_mul_right n hrs)
          exact Nat.le_of_mul_le_mul_left (by grind : s * 150 ≤ s * n) hs_pos
        have h3T : 3 * T ≤ n := by
          have : s * (3 * T) ≤ s * n := by grind
          exact Nat.le_of_mul_le_mul_left this hs_pos
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by grind)
    let nb_b : Nat := (n - b) / 2 + 1 - T
    let nbFn : Nat → Nat := fun j => if j = b then nb_b else 0
    have hnb_ok : ∀ j, j < 2 → ∀ a, a < nbFn j → ∀ t, t < T → 2 * (a + t) + j ≤ n := by
      intro j hj a ha t ht
      by_cases hjb : j = b
      · subst hjb; simp only [nbFn, ↓reduceIte, nb_b] at ha
        have h1 : a + t ≤ (n - j) / 2 := by omega
        have h2 : 2 * (a + t) ≤ 2 * ((n - j) / 2) := Nat.mul_le_mul_left 2 h1
        have h3 : 2 * ((n - j) / 2) ≤ n - j := Nat.mul_div_le (n - j) 2
        omega
      · simp [nbFn, hjb] at ha
    have hBndFn : ∀ j, j < 2 → ∀ a, a < nbFn j → ∀ t, t < T →
        lo_b ≤ z (2 * (a + t) + j) ∧ z (2 * (a + t) + j) ≤ lo_b + (Hb : Int) := by
      intro j hj a ha t ht
      by_cases hjb : j = b
      · subst hjb; exact hBnd (a + t) (hnb_ok j hj a ha t ht)
      · simp [nbFn, hjb] at ha
    have hMaster := qstrand_sliding_fejer_master n 2 T W (by omega) (by omega) (by omega) h2T1_le
      z hpar nbFn (fun _ _ => lo_b) (fun _ _ => Hb) hnb_ok hBndFn
    have hNbSum : sumI 2 (fun j => (nbFn j : Int)) = (nb_b : Int) := by
      have h01 : b = 0 ∨ b = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [sumI, nbFn]
    have hLhsEq : sumI 2 (fun j => sumI (nbFn j) (fun a =>
          binSqSum (T - 1) Hb Wz (fun t => z (2 * (a + t) + j) - lo_b))) =
        sumI nb_b (fun a => binSqSum (T - 1) Hb Wz (fun t => z (2 * (a + t) + b) - lo_b)) := by
      have h01 : b = 0 ∨ b = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [sumI, nbFn]
    dsimp only at hMaster
    rw [hNbSum, hLhsEq] at hMaster
    -- Cauchy–Schwarz on the nb_b blocks of strand b:
    have hCS_b : (nb_b : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((Hb + Wz : Nat) : Int) *
          sumI nb_b (fun a => binSqSum (T - 1) Hb Wz (fun t => z (2 * (a + t) + b) - lo_b)) := by
      rw [← sumI_mul_left, ← sumI_const nb_b (((T : Int) * (Wz : Int)) ^ 2)]
      apply sumI_le; intro a ha
      exact single_block_cs T Hb Wz (by omega) (by dsimp [Wz]; omega)
        (fun t => z (2 * (a + t) + b)) lo_b
        (fun t ht => hBnd (a + t) (hnb_ok b hb a (by simp [nbFn, ha]) t ht))
    have hCollLe : sameLenCollStep 2 n T z ≤ sameLenCollZ n z :=
      sameLenCollStep_le_sameLenCollZ 2 n T (by omega) h2T1_le z
    have hComb : 2 * (nb_b : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        ((Hb + Wz : Nat) : Int) *
          (2 * (nb_b : Int) * (T : Int) * (Wz : Int) +
           (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
           4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
      have hL := Int.mul_le_mul_of_nonneg_left hCS_b (by omega : (0 : Int) ≤ 2)
      have hR := Int.mul_le_mul_of_nonneg_left hMaster (by omega : (0 : Int) ≤ ((Hb + Wz : Nat) : Int))
      have hM_le : 2 * (nb_b : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 2 n T z : Int) ≤
          2 * (nb_b : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) := by
        have hnn : 0 ≤ 4 * ((T - 1 : Nat) : Int) * (Wz : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have := Int.mul_le_mul_of_nonneg_left (by omega : (sameLenCollStep 2 n T z : Int) ≤ (sameLenCollZ n z : Int)) hnn
        omega
      have hR' := Int.le_trans hR (Int.mul_le_mul_of_nonneg_left hM_le (by omega : 0 ≤ ((Hb + Wz : Nat) : Int)))
      have he1 : 2 * ((nb_b : Int) * ((T : Int) * (Wz : Int)) ^ 2) =
          2 * (nb_b : Int) * ((T : Int) * (Wz : Int)) ^ 2 := by grind
      have he2 : 2 * (((Hb + Wz : Nat) : Int) * sumI nb_b (fun a =>
            binSqSum (T - 1) Hb Wz (fun t => z (2 * (a + t) + b) - lo_b))) =
          ((Hb + Wz : Nat) : Int) * (2 * sumI nb_b (fun a =>
            binSqSum (T - 1) Hb Wz (fun t => z (2 * (a + t) + b) - lo_b))) := by grind
      rw [he1, he2] at hL
      exact Int.le_trans hL hR'
    have hTWz_pos : (0 : Int) < (T : Int) * (Wz : Int) :=
      Int.mul_pos (by omega) (by dsimp [Wz]; omega)
    have hDivTW : (T : Int) * (Wz : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int)) ≤
        ((Hb + Wz : Nat) : Int) * (2 * (nb_b : Int) + 4 * (sameLenCollZ n z : Int)) := by
      have h1 : (T : Int) * (Wz : Int) *
          ((T : Int) * (Wz : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int))) ≤
          (T : Int) * (Wz : Int) *
          (((Hb + Wz : Nat) : Int) * (2 * (nb_b : Int) + 4 * (sameLenCollZ n z : Int))) := by
        have hT1_le : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
        have hsq_le : ((Hb + Wz : Nat) : Int) * ((T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2) ≤
            ((Hb + Wz : Nat) : Int) * ((T : Int) * (T : Int) * (Wz : Int) ^ 2) := by
          have hnn : 0 ≤ ((Hb + Wz : Nat) : Int) * (T : Int) * (Wz : Int) ^ 2 :=
            Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg _)
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn
          grind
        have hcl_le : ((Hb + Wz : Nat) : Int) * (4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) ≤
            ((Hb + Wz : Nat) : Int) * (4 * (T : Int) * (Wz : Int) * (sameLenCollZ n z : Int)) := by
          have hnn : 0 ≤ 4 * ((Hb + Wz : Nat) : Int) * (Wz : Int) * (sameLenCollZ n z : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn
          grind
        grind
      exact Int.le_of_mul_le_mul_left h1 hTWz_pos
    -- 2 * nb_b ≥ n - 2 * T (since 2 * ((n - b) / 2 + 1) ≥ n - b + 1 ≥ n!) and 2 * nb_b ≤ n + 2:
    have h2nb_ge : (n : Int) - 2 * (T : Int) ≤ 2 * (nb_b : Int) := by
      have hnb_cast : (nb_b : Int) = (((n - b) / 2 : Nat) : Int) + 1 - (T : Int) := by dsimp [nb_b]; omega
      rw [hnb_cast]; omega
    have h2nb_le : 2 * (nb_b : Int) ≤ (n : Int) + 2 := by
      have hnb_cast : (nb_b : Int) = (((n - b) / 2 : Nat) : Int) + 1 - (T : Int) := by dsimp [nb_b]; omega
      rw [hnb_cast]; omega
    -- Hb + Wz ≤ n AND 3 * s * (2 * nb_b - (Hb + Wz)) ≥ r * n:
    have hHb_I : (s : Int) * (Hb : Int) ≤ ((s : Int) - (r : Int)) * (n : Int) := by
      have := Int.ofNat_le.mpr hHb
      have hsr : ((s - r : Nat) : Int) = (s : Int) - (r : Int) := by omega
      rw [Int.natCast_mul, Int.natCast_mul, hsr] at this; exact this
    have hWz_I : 3 * (s : Int) * (Wz : Int) ≤ (r : Int) * (n : Int) := by
      have := Int.ofNat_le.mpr hWz_ub; push_cast at this; grind
    have hT_I : 6 * (s : Int) * (T : Int) ≤ (r : Int) * (n : Int) := by
      have := Int.ofNat_le.mpr hT_ub; push_cast at this; grind
    have hHW_le_n : ((Hb + Wz : Nat) : Int) ≤ (n : Int) := by
      have h1 : 3 * (s : Int) * ((Hb + Wz : Nat) : Int) ≤ 3 * (s : Int) * (n : Int) := by
        have hcast : ((Hb + Wz : Nat) : Int) = (Hb : Int) + (Wz : Int) := by omega
        rw [hcast]; grind
      exact Int.le_of_mul_le_mul_left h1 (by omega : (0 : Int) < 3 * (s : Int))
    have hMargin : (r : Int) * (n : Int) ≤ 3 * (s : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int)) := by
      have hcast : ((Hb + Wz : Nat) : Int) = (Hb : Int) + (Wz : Int) := by omega
      rw [hcast]
      have hmul := Int.mul_le_mul_of_nonneg_left h2nb_ge (by omega : (0 : Int) ≤ 3 * (s : Int))
      grind
    have hT_frac : 24 * ((r : Int) * (n : Int)) ≤ 25 * (6 * (s : Int) * (T : Int)) := by
      have hbigI : 150 * (s : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hbig; push_cast at this; grind
      have hlbI : (r : Int) * (n : Int) < 6 * (s : Int) * (T : Int) + 6 * (s : Int) := by
        have := Int.ofNat_lt.mpr hT_lb; push_cast at this; grind
      grind
    have hWz_frac : 24 * ((r : Int) * (n : Int)) ≤ 25 * (3 * (s : Int) * (Wz : Int)) := by
      have hbigI : 150 * (s : Int) ≤ (r : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hbig; push_cast at this; grind
      have hlbI : (r : Int) * (n : Int) < 3 * (s : Int) * (Wz : Int) + 6 * (s : Int) := by
        have := Int.ofNat_lt.mpr hWz_lb; push_cast at this; grind
      grind
    have hProd : (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) * ((r : Int) * (n : Int)) ≤
        (25 * (6 * (s : Int) * (T : Int))) * (25 * (3 * (s : Int) * (Wz : Int))) *
        (3 * (s : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int))) := by
      have h1 := Int.mul_le_mul hT_frac hWz_frac (by omega)
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)))
      have hnn1 : 0 ≤ (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) :=
        Int.mul_nonneg (by omega) (by omega)
      exact Int.mul_le_mul h1 hMargin (by omega) (Int.le_trans hnn1 h1)
    have hCoeff : 0 ≤ 33750 * (s : Int) ^ 3 :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    have hRHS_eq : (25 * (6 * (s : Int) * (T : Int))) * (25 * (3 * (s : Int) * (Wz : Int))) *
        (3 * (s : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int))) =
        33750 * (s : Int) ^ 3 *
        ((T : Int) * (Wz : Int) * (2 * (nb_b : Int) - ((Hb + Wz : Nat) : Int))) := by grind
    rw [hRHS_eq] at hProd
    have hStep2 := Int.le_trans hProd (Int.mul_le_mul_of_nonneg_left hDivTW hCoeff)
    have hHW_step : ((Hb + Wz : Nat) : Int) * (2 * (nb_b : Int) + 4 * (sameLenCollZ n z : Int)) ≤
        (n : Int) * (2 * ((n : Int) + 1) + 4 * (sameLenCollZ n z : Int)) := by
      have h1 : 2 * (nb_b : Int) + 4 * (sameLenCollZ n z : Int) ≤
          2 * ((n : Int) + 1) + 4 * (sameLenCollZ n z : Int) := by omega
      exact Int.mul_le_mul hHW_le_n h1 (by omega) (by omega)
    have hStep3 := Int.le_trans hStep2 (Int.mul_le_mul_of_nonneg_left hHW_step hCoeff)
    have hn_pos : (0 : Int) < (n : Int) := by
      have h150 : 0 < 150 * s := by omega
      have : 0 < r * n := by omega
      rcases n with _ | n'
      · simp at this
      · omega
    have hFinalI : (n : Int) * (576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int)))) ≤
        (n : Int) * (135000 * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + ((n : Int) + 1))) := by
      have hL_eq : (24 * ((r : Int) * (n : Int))) * (24 * ((r : Int) * (n : Int))) * ((r : Int) * (n : Int)) =
          (n : Int) * (576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int)))) := by grind
      have hR_eq : 33750 * (s : Int) ^ 3 * ((n : Int) * (2 * ((n : Int) + 1) + 4 * (sameLenCollZ n z : Int))) ≤
          (n : Int) * (135000 * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + ((n : Int) + 1))) := by
        have hnn : 0 ≤ (n : Int) * (33750 * (s : Int) ^ 3) := Int.mul_nonneg (by omega) hCoeff
        have : (n : Int) * (33750 * (s : Int) ^ 3) * (2 * ((n : Int) + 1) + 4 * (sameLenCollZ n z : Int)) ≤
            (n : Int) * (33750 * (s : Int) ^ 3) * (4 * ((n : Int) + 1) + 4 * (sameLenCollZ n z : Int)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) hnn
        grind
      rw [← hL_eq]; exact Int.le_trans hStep3 hR_eq
    have hCanc := Int.le_of_mul_le_mul_left hFinalI hn_pos
    -- 576 * 250 = 144000 ≥ 135000!
    have hL_cast : ((576 * (r ^ 3 * (n * n)) : Nat) : Int) =
        576 * ((r : Int) ^ 3 * ((n : Int) * (n : Int))) := by
      simp only [Int.natCast_mul, Int.natCast_pow]; rfl
    have hR_cast : ((135000 * s ^ 3 * (sameLenCollZ n z + (n + 1)) : Nat) : Int) =
        135000 * (s : Int) ^ 3 * ((sameLenCollZ n z : Int) + ((n : Int) + 1)) := by
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]; rfl
    have hNat : 576 * (r ^ 3 * (n * n)) ≤ 135000 * s ^ 3 * (sameLenCollZ n z + (n + 1)) :=
      Int.ofNat_le.mp (by rw [hL_cast, hR_cast]; exact hCanc)
    have h250 : 135000 * s ^ 3 * (sameLenCollZ n z + (n + 1)) ≤
        576 * (250 * s ^ 3 * sameLenCollZ n z + 300 * s ^ 3 * (n + 1)) := by
      grind
    omega

/-- **Theorem 7 (`single_strand_lt_n_all_affine_ceiling`):**
    If EITHER the even-position strand (`b = 0`) OR the odd-position strand (`b = 1`) of
    `permDrift2 n π` has diameter `≤ (1 - r/s) n` (`0 < r ≤ s`), with **ZERO constraint on the
    other strand**, then across EVERY affine reading `A·v + B` (`A ≥ 1`):
      `500 s³ · S_{A,B}(π) ≤ 500 s³ · E(π) ≤ (250 s³ - 2 r³) n² + 850 s³ n + 600 s³`. -/
theorem single_strand_lt_n_all_affine_ceiling (n b r s Hb A B : Nat) (hb : b < 2)
    (hr : 0 < r) (hrs : r ≤ s) (hHb : s * Hb ≤ (s - r) * n) (_hA : 1 ≤ A)
    (π : Nat → Nat) (lo_b : Int)
    (hBnd : ∀ t, 2 * t + b ≤ n →
      lo_b ≤ permDrift2 n π (2 * t + b) ∧ permDrift2 n π (2 * t + b) ≤ lo_b + (Hb : Int)) :
    500 * s ^ 3 * affineDistinctCount A B n π ≤ 500 * s ^ 3 * sameLenCount n π ∧
    500 * s ^ 3 * sameLenCount n π ≤
      (250 * s ^ 3 - 2 * r ^ 3) * (n * n) + 850 * s ^ 3 * n + 600 * s ^ 3 := by
  have hAff := E34TwoAxis.affine_le_sameLen A B n π
  have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h; exact h
  have hColl := single_strand_lt_n_coll_floor n b r s Hb hb hr hrs hHb (permDrift2 n π)
    (permDrift2_const_diff_parity n π) lo_b hBnd
  have hLe := sameLenCountZ_le n (permDrift2 n π)
  unfold sameLenCollZ at hColl
  rw [hEeq] at hColl hLe
  have h2tri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    have hd : 2 ∣ n * (n + 1) := by
      rcases nat_even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by rw [hk]; grind⟩
      · exact ⟨n * (k + 1), by rw [hk]; grind⟩
    exact Nat.mul_div_cancel' hd
  have h2E : 2 * sameLenCount n π + 2 * (n * (n + 1) / 2 - sameLenCount n π) = n * (n + 1) := by
    omega
  have hr3_le : 2 * r ^ 3 ≤ 250 * s ^ 3 := by
    have := Nat.pow_le_pow_left hrs 3; omega
  have hSub : (250 * s ^ 3 - 2 * r ^ 3) * (n * n) + 2 * r ^ 3 * (n * n) =
      250 * s ^ 3 * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr3_le]
  have hn2 : n * (n + 1) = n * n + n := by grind
  have hmul := Nat.mul_le_mul_left (250 * s ^ 3) (Nat.le_of_eq h2E)
  have hnn : 2 * (r ^ 3 * (n * n)) ≤
      2 * (250 * s ^ 3 * (n * (n + 1) / 2 - sameLenCount n π) + 300 * s ^ 3 * (n + 1)) :=
    Nat.mul_le_mul_left 2 hColl
  refine ⟨Nat.mul_le_mul_left (500 * s ^ 3) hAff, ?_⟩
  grind

private theorem harmonic_mono_id (nb s B0 B1 B0m B1m : Int) :
    B0m * B1m * (2 * nb * (B0 + B1) - B0 * B1) -
      B0 * B1 * (2 * nb * s * (B0m + B1m) - B0m * B1m) =
      2 * nb * (B0 * B0m * (B1m - s * B1) + B1 * B1m * (B0m - s * B0)) := by
  grind

private theorem mul_four_comm_int (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  grind

private theorem harmonic_finish_nat (n D N0 E C : Nat) (hn : 1 ≤ n) (hD : 2 ≤ D)
    (h2E : 2 * E + 2 * C = n * (n + 1))
    (hCB : 4 * (n * n) ≤ D * (2 * n + 4 + 4 * C)) :
    2 * D * E ≤ (D - 2 * 1) * (n * n) + 2 * D * (N0 + 2) * n := by
  have hSub : (D - 2 * 1) * (n * n) + 2 * (n * n) = D * (n * n) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h1 : 2 * D * E + 2 * D * C = D * (n * n) + D * n := by
    have := congrArg (D * ·) h2E; grind
  have h2 : 4 * (n * n) ≤ 2 * D * n + 4 * D + 4 * D * C := by grind
  have h3 : 4 * D ≤ 4 * D * n := by
    have := Nat.mul_le_mul_left (4 * D) hn; grind
  have h4 : 2 * (n * n) ≤ 2 * D * C + 3 * D * n := by grind
  have h5 : 4 * D ≤ 2 * D * (N0 + 2) := by
    have := Nat.mul_le_mul_left (2 * D) (by omega : 2 ≤ N0 + 2); grind
  have h6 : 4 * D * n ≤ 2 * D * (N0 + 2) * n := Nat.mul_le_mul_right n h5
  grind

private theorem harmonic_gap_aux (p0 p1 s Δ M n T Wz nb : Int)
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hs : 1 ≤ s) (hΔ1 : 1 ≤ Δ)
    (hn : 0 < n) (hT : 0 ≤ T) (hWz : 0 ≤ Wz)
    (hM : M = p0 + p1 + s)
    (hΔ : Δ = s * (p0 + p1) - p0 * p1)
    (h2nb : n - 2 * T ≤ 2 * nb)
    (h4M : 4 * M * (s * Wz) ≤ n)
    (h8M : 8 * s * M * (2 * T) ≤ n) :
    let B0m : Int := p0 * n + s * Wz
    let B1m : Int := p1 * n + s * Wz
    Δ * (n * n) ≤ 2 * (2 * nb * s * (B0m + B1m) - B0m * B1m) := by
  intro B0m B1m
  have hB0m_nn : 0 ≤ B0m := by
    dsimp [B0m]; exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hWz)
  have hB1m_nn : 0 ≤ B1m := by
    dsimp [B1m]; exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hWz)
  have hStepA : (n - 2 * T) * s * (B0m + B1m) ≤ 2 * nb * s * (B0m + B1m) := by
    have hnn : 0 ≤ s * (B0m + B1m) := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_right h2nb hnn
    grind
  have h2sWz : 2 * (s * Wz) ≤ n := by
    have h1 : 2 * (s * Wz) ≤ 4 * M * (s * Wz) :=
      Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ 4 * M) (Int.mul_nonneg (by omega) hWz)
    omega
  have hsn : n ≤ s * n := by
    have := Int.mul_le_mul_of_nonneg_right hs (by omega : 0 ≤ n); omega
  have hSumBm : B0m + B1m ≤ M * n := by
    dsimp [B0m, B1m]; rw [hM]; grind
  have hLossT : 4 * (2 * T * s * (B0m + B1m)) ≤ n * n := by
    have h1 : 4 * (2 * T * s * (B0m + B1m)) ≤ 4 * (2 * T * s * (M * n)) := by
      have hnn : 0 ≤ 4 * (2 * T * s) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have := Int.mul_le_mul_of_nonneg_left hSumBm hnn; grind
    have h2 : 4 * (2 * T * s * (M * n)) ≤ (8 * s * M * (2 * T)) * n := by
      have hnn : 0 ≤ s * M * (2 * T) * n :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have h48 := Int.mul_le_mul_of_nonneg_right (by omega : (4 : Int) ≤ 8) hnn
      grind
    have h3 := Int.mul_le_mul_of_nonneg_right h8M (by omega : 0 ≤ n)
    omega
  have hLossW : 4 * ((p0 + p1) * n * (s * Wz) + (s * Wz) ^ 2) ≤ n * n := by
    have h1 : (p0 + p1) * n + s * Wz ≤ M * n := by rw [hM]; grind
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega : 0 ≤ s) hWz)
    have h3 := Int.mul_le_mul_of_nonneg_left h4M (by omega : 0 ≤ n)
    grind
  have hExp : n * s * (B0m + B1m) - B0m * B1m =
      Δ * (n * n) + 2 * s ^ 2 * n * Wz - ((p0 + p1) * n * (s * Wz) + (s * Wz) ^ 2) := by
    dsimp [B0m, B1m]; rw [hΔ]; grind
  have hnnW : 0 ≤ 2 * s ^ 2 * n * Wz :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg s)) (by omega)) hWz
  have hΔ_ge1 : n * n ≤ Δ * (n * n) := by
    have hn2_nn : 0 ≤ n * n := Int.mul_nonneg (Int.le_of_lt hn) (Int.le_of_lt hn)
    have := Int.mul_le_mul_of_nonneg_right hΔ1 hn2_nn
    omega
  have hDiff : 2 * nb * s * (B0m + B1m) - B0m * B1m ≥
      n * s * (B0m + B1m) - B0m * B1m - 2 * T * s * (B0m + B1m) := by
    have : (n - 2 * T) * s * (B0m + B1m) = n * s * (B0m + B1m) - 2 * T * s * (B0m + B1m) := by grind
    omega
  omega

/-- **Theorem 8 (`two_strand_harmonic_all_affine_ceiling`, Asymmetric Harmonic-Mean `< 2 n` Wall):**
    For ANY rational strand caps `H₀ ≤ (p₀ / s) n`, `H₁ ≤ (p₁ / s) n` (`p₀, p₁, s > 0`) whose
    harmonic mean is strictly below `2 n` (i.e. `s/p₀ + s/p₁ > 1`, equivalently `p₀ * p₁ < s * (p₀ + p₁)`,
    catching e.g. `H₀ = 1.2 n, H₁ = 4 n` or `the open chain` `(1.5 n, 1.0 n)` with arbitrary inter-strand
    shift!), there exist explicit `D, δ, C` (`0 < δ`, `2 * δ < D`) such that for EVERY `n : Nat`,
    EVERY `π : Nat → Nat` obeying those strand caps, and EVERY affine reading `A·v + B` (`A ≥ 1`):
      `2 D · S_{A,B}(π) ≤ 2 D · E(π) ≤ (D - 2 δ) n² + C n`. -/
theorem two_strand_harmonic_all_affine_ceiling (p0 p1 s : Nat) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hs : 0 < s) (hHarm : p0 * p1 < s * (p0 + p1)) :
    ∃ (D δ C : Nat), 0 < δ ∧ 2 * δ < D ∧
      ∀ (n H0 H1 A B : Nat) (π : Nat → Nat) (lo0 lo1 : Int),
        1 ≤ A →
        s * H0 ≤ p0 * n → s * H1 ≤ p1 * n →
        (∀ t, 2 * t ≤ n → lo0 ≤ permDrift2 n π (2 * t) ∧ permDrift2 n π (2 * t) ≤ lo0 + (H0 : Int)) →
        (∀ t, 2 * t + 1 ≤ n → lo1 ≤ permDrift2 n π (2 * t + 1) ∧ permDrift2 n π (2 * t + 1) ≤ lo1 + (H1 : Int)) →
        2 * D * affineDistinctCount A B n π ≤ 2 * D * sameLenCount n π ∧
        2 * D * sameLenCount n π ≤ (D - 2 * δ) * (n * n) + C * n := by
  let Δ : Nat := s * (p0 + p1) - p0 * p1
  have hΔ : 1 ≤ Δ := by dsimp [Δ]; omega
  let M : Nat := p0 + p1 + s
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  let KT : Nat := 16 * s * M
  let KW : Nat := 8 * s * M
  have hKT_pos : 0 < KT := by dsimp [KT]; exact Nat.mul_pos (Nat.mul_pos (by omega) hs) hM_pos
  have hKW_pos : 0 < KW := by dsimp [KW]; exact Nat.mul_pos (Nat.mul_pos (by omega) hs) hM_pos
  let Pmax : Nat := (p0 + 1) * (p1 + 1)
  have hPmax_pos : 0 < Pmax := Nat.mul_pos (by omega) (by omega)
  let D : Nat := 64 * KT * KW * Pmax * s
  have hD_ge : 64 ≤ D := by
    dsimp [D]
    have h1 : 1 ≤ KT * KW * Pmax * s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hKT_pos hKW_pos) hPmax_pos) hs
    have h2 := Nat.mul_le_mul_left 64 h1
    grind
  -- Cutoff N0: large enough that T ≥ 16, W ≥ 16, and O(n) error < half of main term:
  let N0 : Nat := 64 * D
  refine ⟨D, 1, 2 * D * (N0 + 2), by omega, by omega, fun n H0 H1 A B π lo0 lo1 _hA hH0 hH1 hB0 hB1 => ?_⟩
  have hAff := E34TwoAxis.affine_le_sameLen A B n π
  refine ⟨Nat.mul_le_mul_left (2 * D) hAff, ?_⟩
  by_cases hn : n < N0
  · -- Small n < N0: 2 * D * E(π) ≤ D * n * (n + 1) ≤ D * (N0 + 1) * n ≤ C * n!
    have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
      have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
      have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
      rw [hcon] at h; exact h
    have hLe := sameLenCountZ_le n (permDrift2 n π)
    rw [hEeq] at hLe
    have h1 : n * (n + 1) ≤ (N0 + 1) * n := by
      have := Nat.mul_le_mul_left n (by omega : n + 1 ≤ N0 + 1); grind
    have h2 : 2 * D * sameLenCount n π ≤ D * ((N0 + 1) * n) := by
      have := Nat.mul_le_mul_left D (Nat.le_trans hLe h1); grind
    grind
  · have hn_ge : N0 ≤ n := by omega
    let T : Nat := n / KT
    let W : Nat := n / KW
    let Wz : Nat := 2 * W
    have hT_ge : 256 ≤ T := by
      dsimp [T, N0, D]
      have h1 : 256 * KT ≤ 64 * (64 * KT * KW * Pmax * s) := by
        have hpos : 1 ≤ KW * Pmax * s := Nat.mul_pos (Nat.mul_pos hKW_pos hPmax_pos) hs
        have hmul := Nat.mul_le_mul_left (64 * 64 * KT) hpos
        grind
      exact (Nat.le_div_iff_mul_le hKT_pos).mpr (Nat.le_trans h1 hn_ge)
    have hW_ge : 256 ≤ W := by
      dsimp [W, N0, D]
      have h1 : 256 * KW ≤ 64 * (64 * KT * KW * Pmax * s) := by
        have hpos : 1 ≤ KT * Pmax * s := Nat.mul_pos (Nat.mul_pos hKT_pos hPmax_pos) hs
        have hmul := Nat.mul_le_mul_left (64 * 64 * KW) hpos
        grind
      exact (Nat.le_div_iff_mul_le hKW_pos).mpr (Nat.le_trans h1 hn_ge)
    have hT_ub : KT * T ≤ n := Nat.mul_div_le n KT
    have hT_lb : n < KT * T + KT := by
      have := Nat.div_add_mod n KT; have := Nat.mod_lt n hKT_pos; dsimp [T]; grind
    have hW_ub : KW * W ≤ n := Nat.mul_div_le n KW
    have hW_lb : n < KW * W + KW := by
      have := Nat.div_add_mod n KW; have := Nat.mod_lt n hKW_pos; dsimp [W]; grind
    have hKT_ge16 : 16 ≤ KT := by dsimp [KT]; have := Nat.mul_pos hs hM_pos; grind
    have h2T_le : 2 * T ≤ n / 2 := by
      have h1 : 16 * T ≤ n := by
        have := Nat.mul_le_mul_right T hKT_ge16; omega
      omega
    have h2T1_le : 2 * (T - 1) ≤ n := by omega
    -- Uniform block count nb0 = (n - 1) / 2 + 1 - T for both strands:
    let nb0 : Nat := (n - 1) / 2 + 1 - T
    have hnb_ok : ∀ j, j < 2 → ∀ a, a < nb0 → ∀ t, t < T → 2 * (a + t) + j ≤ n := by
      intro j hj a ha t ht
      dsimp [nb0] at ha
      have h1 : a + t ≤ (n - 1) / 2 := by omega
      have h2 : 2 * (a + t) ≤ n - 1 := by
        have := Nat.mul_le_mul_left 2 h1
        have := Nat.mul_div_le (n - 1) 2; omega
      omega
    let loFn : Nat → Int := fun j => if j = 0 then lo0 else lo1
    let HFn : Nat → Nat := fun j => if j = 0 then H0 else H1
    have hBndFn : ∀ j, j < 2 → ∀ a, a < nb0 → ∀ t, t < T →
        loFn j ≤ permDrift2 n π (2 * (a + t) + j) ∧
        permDrift2 n π (2 * (a + t) + j) ≤ loFn j + (HFn j : Int) := by
      intro j hj a ha t ht
      have hle := hnb_ok j hj a ha t ht
      by_cases hj0 : j = 0
      · subst hj0; simpa [loFn, HFn] using hB0 (a + t) (by omega)
      · have hj1 : j = 1 := by omega
        subst hj1; simpa [loFn, HFn] using hB1 (a + t) hle
    have hMaster := qstrand_sliding_fejer_master n 2 T W (by omega) (by omega) (by omega) h2T1_le
      (permDrift2 n π) (permDrift2_const_diff_parity n π)
      (fun _ => nb0) (fun j _ => loFn j) (fun j _ => HFn j) hnb_ok hBndFn
    -- Expand sumI 2 explicitly:
    have hSumNb : sumI 2 (fun _ => (nb0 : Int)) = 2 * (nb0 : Int) := by simp [sumI]; omega
    let S0 : Int := sumI nb0 (fun a => binSqSum (T - 1) H0 Wz (fun t => permDrift2 n π (2 * (a + t) + 0) - lo0))
    let S1 : Int := sumI nb0 (fun a => binSqSum (T - 1) H1 Wz (fun t => permDrift2 n π (2 * (a + t) + 1) - lo1))
    have hSumSq : sumI 2 (fun j => sumI nb0 (fun a =>
          binSqSum (T - 1) (HFn j) Wz (fun t => permDrift2 n π (2 * (a + t) + j) - loFn j))) = S0 + S1 := by
      simp [sumI, HFn, loFn, S0, S1]
    dsimp only at hMaster
    rw [hSumNb, hSumSq] at hMaster
    -- Apply single_block_cs to S0 and S1 separately:
    have hCS0 : (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤ ((H0 + Wz : Nat) : Int) * S0 := by
      dsimp [S0]; rw [← sumI_mul_left, ← sumI_const nb0]
      apply sumI_le; intro a ha
      exact single_block_cs T H0 Wz (by omega) (by dsimp [Wz]; omega)
        (fun t => permDrift2 n π (2 * (a + t) + 0)) lo0
        (fun t ht => hB0 (a + t) (by have := hnb_ok 0 (by omega) a ha t ht; omega))
    have hCS1 : (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤ ((H1 + Wz : Nat) : Int) * S1 := by
      dsimp [S1]; rw [← sumI_mul_left, ← sumI_const nb0]
      apply sumI_le; intro a ha
      exact single_block_cs T H1 Wz (by omega) (by dsimp [Wz]; omega)
        (fun t => permDrift2 n π (2 * (a + t) + 1)) lo1
        (fun t ht => hB1 (a + t) (hnb_ok 1 (by omega) a ha t ht))
    -- Cross-multiply: ((H0+Wz) + (H1+Wz)) * nb0 * (T*Wz)^2 ≤ (H0+Wz)*(H1+Wz)*(S0 + S1)!
    let B0 : Int := ((H0 + Wz : Nat) : Int)
    let B1 : Int := ((H1 + Wz : Nat) : Int)
    have hB0_pos : 0 < B0 := by dsimp [B0, Wz]; omega
    have hB1_pos : 0 < B1 := by dsimp [B1, Wz]; omega
    have hCS_comb : (B0 + B1) * (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤ B0 * B1 * (S0 + S1) := by
      have h0 := Int.mul_le_mul_of_nonneg_left hCS0 (by omega : 0 ≤ B1)
      have h1 := Int.mul_le_mul_of_nonneg_left hCS1 (by omega : 0 ≤ B0)
      grind
    have hCollLe : sameLenCollStep 2 n T (permDrift2 n π) ≤ sameLenCollZ n (permDrift2 n π) :=
      sameLenCollStep_le_sameLenCollZ 2 n T (by omega) h2T1_le (permDrift2 n π)
    let Ccoll : Int := (sameLenCollZ n (permDrift2 n π) : Int)
    have hCcoll_nn : 0 ≤ Ccoll := by dsimp [Ccoll]; omega
    have hComb : 2 * (B0 + B1) * (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 ≤
        B0 * B1 * (4 * (nb0 : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * Ccoll) := by
      have hL := Int.mul_le_mul_of_nonneg_left hCS_comb (by omega : (0 : Int) ≤ 2)
      have hB01_nn : 0 ≤ B0 * B1 := Int.mul_nonneg (by omega) (by omega)
      have hR := Int.mul_le_mul_of_nonneg_left hMaster hB01_nn
      have hM_le : 2 * (2 * (nb0 : Int)) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * (sameLenCollStep 2 n T (permDrift2 n π) : Int) ≤
          4 * (nb0 : Int) * (T : Int) * (Wz : Int) +
          (T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2 +
          4 * ((T - 1 : Nat) : Int) * (Wz : Int) * Ccoll := by
        have hnn : 0 ≤ 4 * ((T - 1 : Nat) : Int) * (Wz : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have := Int.mul_le_mul_of_nonneg_left (by dsimp [Ccoll]; omega :
          (sameLenCollStep 2 n T (permDrift2 n π) : Int) ≤ Ccoll) hnn
        grind
      have hR' := Int.le_trans hR (Int.mul_le_mul_of_nonneg_left hM_le hB01_nn)
      have he1 : 2 * ((B0 + B1) * (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2) =
          2 * (B0 + B1) * (nb0 : Int) * ((T : Int) * (Wz : Int)) ^ 2 := by grind
      have he2 : 2 * (B0 * B1 * (S0 + S1)) = B0 * B1 * (2 * (S0 + S1)) := by grind
      rw [he1, he2] at hL; exact Int.le_trans hL hR'
    -- Cancel T * Wz > 0:
    have hTWz_pos : (0 : Int) < (T : Int) * (Wz : Int) := Int.mul_pos (by omega) (by dsimp [Wz]; omega)
    have hDivTW : (T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (B0 + B1) - B0 * B1) ≤
        B0 * B1 * (4 * (nb0 : Int) + 4 * Ccoll) := by
      have h1 : (T : Int) * (Wz : Int) *
          ((T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (B0 + B1) - B0 * B1)) ≤
          (T : Int) * (Wz : Int) * (B0 * B1 * (4 * (nb0 : Int) + 4 * Ccoll)) := by
        have hT1_le : ((T - 1 : Nat) : Int) ≤ (T : Int) := by omega
        have hB01_nn : 0 ≤ B0 * B1 := Int.mul_nonneg (by omega) (by omega)
        have hsq_le : B0 * B1 * ((T : Int) * ((T - 1 : Nat) : Int) * (Wz : Int) ^ 2) ≤
            B0 * B1 * ((T : Int) * (T : Int) * (Wz : Int) ^ 2) := by
          have hnn : 0 ≤ B0 * B1 * (T : Int) * (Wz : Int) ^ 2 :=
            Int.mul_nonneg (Int.mul_nonneg hB01_nn (by omega)) (sq_nonneg _)
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn; grind
        have hcl_le : B0 * B1 * (4 * ((T - 1 : Nat) : Int) * (Wz : Int) * Ccoll) ≤
            B0 * B1 * (4 * (T : Int) * (Wz : Int) * Ccoll) := by
          have hnn : 0 ≤ 4 * (B0 * B1) * (Wz : Int) * Ccoll :=
            Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hB01_nn) (by omega)) hCcoll_nn
          have := Int.mul_le_mul_of_nonneg_left hT1_le hnn; grind
        grind
      exact Int.le_of_mul_le_mul_left h1 hTWz_pos
    -- Now prove the harmonic-mean margin in pure integers:
    --   2 * s^2 * (2 * nb0 * (B0 + B1) - B0 * B1) ≥ Δ * n^2 !
    -- Actually, observe the monotonicity in B0, B1!
    --   2 * nb0 * (B0 + B1) - B0 * B1 = 4 * nb0^2 - (2 * nb0 - B0) * (2 * nb0 - B1)  — no, better:
    --   Notice: 2 * nb0 ≥ n - 2 * T (since 2*((n-1)/2 + 1) ≥ n).
    --   And B0 = H0 + Wz ≤ (p0/s + 1/(4*s*M)) * n, B1 = H1 + Wz ≤ (p1/s + 1/(4*s*M)) * n.
    --   Wait: 2 * nb0 * (B0 + B1) - B0 * B1 is DECREASING in B0 (whenever B1 ≤ 2*nb0?) — NO!
    --   What if B1 > 2 * nb0 (like H1 = 4n)?!
    --   AHA! DON'T differentiate wrt B0 linearly — divide by B0 * B1!!
    --   2 * nb0 * (B0 + B1) - B0 * B1 = B0 * B1 * (2 * nb0 / B0 + 2 * nb0 / B1 - 1) !!
    --   WAIT A SECOND!! IN INTEGER FORM, THAT'S JUST:
    --     (2 * nb0 / B0 + 2 * nb0 / B1 - 1) ≥ (2 * nb0 / B0_max + 2 * nb0 / B1_max - 1) !!
    --   Let B0_max := (p0 * n + s * Wz) (scaled by s: s * B0 ≤ B0_max) and B1_max := (p1 * n + s * Wz) (s * B1 ≤ B1_max)!
    --   Since B0 > 0, B1 > 0, s*B0 ≤ B0_max, s*B1 ≤ B1_max:
    --     B0_max * B1_max * (2 * nb0 * (B0 + B1) - B0 * B1)
    --     ≥ B0 * B1 * (2 * nb0 * s * (B0_max + B1_max) - B0_max * B1_max) !!
    --   CHECK THAT ONE-LINE IDENTITY!!
    --     B0_max * B1_max * (2*nb0*(B0+B1) - B0*B1) - B0 * B1 * (2*nb0*s*(B0_max+B1_max) - B0_max*B1_max)
    --     = 2 * nb0 * [ B0_max*B1_max*(B0+B1) - s*B0*B1*(B0_max+B1_max) ]
    --     = 2 * nb0 * [ B0 * B1_max * (B0_max - s*B0) + B1 * B0_max * (B1_max - s*B1) ] ≥ 0 !!
    --   WAIT A SECOND — THAT'S AN EXACT 1-LINE POSITIVE ALGEBRAIC IDENTITY THAT WORKS EVEN WHEN B1 ≫ 2*nb0!!
    have hn_pos_I : (0 : Int) < (n : Int) := by dsimp [N0] at hn_ge; omega
    let B0m : Int := (p0 : Int) * (n : Int) + (s : Int) * (Wz : Int)
    let B1m : Int := (p1 : Int) * (n : Int) + (s : Int) * (Wz : Int)
    have hB0_le : (s : Int) * B0 ≤ B0m := by
      dsimp [B0, B0m]
      have h0 : (s : Int) * (H0 : Int) ≤ (p0 : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hH0; rw [Int.natCast_mul, Int.natCast_mul] at this; exact this
      rw [Int.mul_add]; omega
    have hB1_le : (s : Int) * B1 ≤ B1m := by
      dsimp [B1, B1m]
      have h1 : (s : Int) * (H1 : Int) ≤ (p1 : Int) * (n : Int) := by
        have := Int.ofNat_le.mpr hH1; rw [Int.natCast_mul, Int.natCast_mul] at this; exact this
      rw [Int.mul_add]; omega
    have hB0m_pos : 0 < B0m := by
      dsimp [B0m]; have : 0 < (p0 : Int) * (n : Int) := Int.mul_pos (by omega) hn_pos_I
      have : 0 ≤ (s : Int) * (Wz : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    have hB1m_pos : 0 < B1m := by
      dsimp [B1m]; have : 0 < (p1 : Int) * (n : Int) := Int.mul_pos (by omega) hn_pos_I
      have : 0 ≤ (s : Int) * (Wz : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    have hMono : B0 * B1 * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m) ≤
        B0m * B1m * (2 * (nb0 : Int) * (B0 + B1) - B0 * B1) := by
      have hId := harmonic_mono_id (nb0 : Int) (s : Int) B0 B1 B0m B1m
      have hnn1 : 0 ≤ B0 * B0m * (B1m - (s : Int) * B1) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hnn2 : 0 ≤ B1 * B1m * (B0m - (s : Int) * B0) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hnn3 : 0 ≤ 2 * (nb0 : Int) * (B0 * B0m * (B1m - (s : Int) * B1) + B1 * B1m * (B0m - (s : Int) * B0)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    -- Multiply hDivTW by B0m * B1m, apply hMono, and CANCEL B0 * B1 > 0!!
    have hB01_pos : 0 < B0 * B1 := Int.mul_pos hB0_pos hB1_pos
    have hClean : (T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m) ≤
        B0m * B1m * (4 * (nb0 : Int) + 4 * Ccoll) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hMono (by omega : 0 ≤ (T : Int) * (Wz : Int))
      have h2 := Int.mul_le_mul_of_nonneg_left hDivTW (Int.mul_nonneg (by omega : 0 ≤ B0m) (by omega : 0 ≤ B1m))
      have hL : B0 * B1 * ((T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m)) =
          (T : Int) * (Wz : Int) * (B0 * B1 * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m)) :=
        (Int.mul_left_comm _ _ _).symm
      have hMid : (T : Int) * (Wz : Int) * (B0m * B1m * (2 * (nb0 : Int) * (B0 + B1) - B0 * B1)) =
          B0m * B1m * ((T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (B0 + B1) - B0 * B1)) :=
        Int.mul_left_comm _ _ _
      have hR : B0m * B1m * (B0 * B1 * (4 * (nb0 : Int) + 4 * Ccoll)) =
          B0 * B1 * (B0m * B1m * (4 * (nb0 : Int) + 4 * Ccoll)) :=
        Int.mul_left_comm _ _ _
      have hStep := Int.le_trans h1 (by rw [hMid]; exact h2)
      rw [← hL, hR] at hStep
      exact Int.le_of_mul_le_mul_left hStep hB01_pos
    -- Now bound 2 * nb0 * s * (B0m + B1m) - B0m * B1m ≥ (1/2) * Δ * n^2 via harmonic_gap_aux:
    have h4MsWz : 4 * (M : Int) * ((s : Int) * (Wz : Int)) ≤ (n : Int) := by
      have h1 : 4 * M * (s * Wz) = KW * W := by dsimp [KW, Wz]; grind
      have h2 := Int.ofNat_le.mpr (by rw [← h1] at hW_ub; exact hW_ub)
      simp only [Int.natCast_mul] at h2; exact h2
    have h2nb_ge : (n : Int) - 2 * (T : Int) ≤ 2 * (nb0 : Int) := by
      have hnb_cast : (nb0 : Int) = (((n - 1) / 2 : Nat) : Int) + 1 - (T : Int) := by dsimp [nb0]; omega
      rw [hnb_cast]; omega
    have h2nb_le : 2 * (nb0 : Int) ≤ (n : Int) + 2 := by
      have hnb_cast : (nb0 : Int) = (((n - 1) / 2 : Nat) : Int) + 1 - (T : Int) := by dsimp [nb0]; omega
      rw [hnb_cast]; omega
    have h8sM2T : 8 * (s : Int) * (M : Int) * (2 * (T : Int)) ≤ (n : Int) := by
      have h1 : 8 * s * M * (2 * T) = KT * T := by dsimp [KT]; grind
      have h2 := Int.ofNat_le.mpr (by rw [← h1] at hT_ub; exact hT_ub)
      simp only [Int.natCast_mul] at h2; exact h2
    have hsWz_le_n : (s : Int) * (Wz : Int) ≤ (n : Int) := by
      have h1 : (s : Int) * (Wz : Int) ≤ 4 * (M : Int) * ((s : Int) * (Wz : Int)) := by
        have hnn : 0 ≤ (s : Int) * (Wz : Int) := Int.mul_nonneg (by omega) (by omega)
        have := Int.mul_le_mul_of_nonneg_right (by dsimp [M]; omega : (1 : Int) ≤ 4 * (M : Int)) hnn
        omega
      omega
    have hB0m_le : B0m ≤ ((p0 + 1 : Nat) : Int) * (n : Int) := by
      dsimp [B0m]; rw [Int.add_mul, Int.one_mul]; omega
    have hB1m_le : B1m ≤ ((p1 + 1 : Nat) : Int) * (n : Int) := by
      dsimp [B1m]; rw [Int.add_mul, Int.one_mul]; omega
    have hB01m_le : B0m * B1m ≤ (Pmax : Int) * ((n : Int) * (n : Int)) := by
      have h := Int.mul_le_mul hB0m_le hB1m_le (by omega) (Int.mul_nonneg (by omega) (by omega))
      have hP : (Pmax : Int) = ((p0 + 1 : Nat) : Int) * ((p1 + 1 : Nat) : Int) := by dsimp [Pmax]
      have heq : (((p0 + 1 : Nat) : Int) * (n : Int)) * (((p1 + 1 : Nat) : Int) * (n : Int)) =
          (Pmax : Int) * ((n : Int) * (n : Int)) := by
        rw [hP]; exact mul_four_comm_int _ _ _ _
      rw [heq] at h; exact h
    have hΔ_eq : (Δ : Int) = (s : Int) * ((p0 : Int) + (p1 : Int)) - (p0 : Int) * (p1 : Int) := by
      dsimp [Δ]; rw [Int.ofNat_sub (Nat.le_of_lt hHarm)]; simp only [Int.natCast_mul, Int.natCast_add]
    have hM_eq : (M : Int) = (p0 : Int) + (p1 : Int) + (s : Int) := by dsimp [M]
    have hGap : (Δ : Int) * ((n : Int) * (n : Int)) ≤
        2 * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m) :=
      harmonic_gap_aux (p0 : Int) (p1 : Int) (s : Int) (Δ : Int) (M : Int) (n : Int)
        (T : Int) (Wz : Int) (nb0 : Int)
        (by omega) (by omega) (by omega) (by omega) hn_pos_I (by omega) (by omega)
        hM_eq hΔ_eq h2nb_ge h4MsWz h8sM2T
    -- Combine hGap with hClean, bounding T ≥ n/(2*KT) and Wz ≥ n/KW!
    have hT_half : (n : Int) ≤ 2 * (KT : Int) * (T : Int) := by
      have h1 : (KT : Int) ≤ (KT : Int) * (T : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ (T : Int)) (by omega : 0 ≤ (KT : Int))
        omega
      have hlbI : (n : Int) < (KT : Int) * (T : Int) + (KT : Int) := Int.ofNat_lt.mpr hT_lb
      have h2 : 2 * (KT : Int) * (T : Int) = 2 * ((KT : Int) * (T : Int)) := Int.mul_assoc 2 _ _
      omega
    have hWz_half : (n : Int) ≤ (KW : Int) * (Wz : Int) := by
      have h1 : (KW : Int) ≤ (KW : Int) * (W : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ (W : Int)) (by omega : 0 ≤ (KW : Int))
        omega
      have hlbI : (n : Int) < (KW : Int) * (W : Int) + (KW : Int) := Int.ofNat_lt.mpr hW_lb
      have hWz_eq : (KW : Int) * (Wz : Int) = 2 * ((KW : Int) * (W : Int)) := by
        dsimp [Wz]; exact (Int.mul_left_comm 2 (KW : Int) (W : Int)).symm
      omega
    have hTW_lb : (n : Int) * (n : Int) ≤ 2 * (KT : Int) * (KW : Int) * ((T : Int) * (Wz : Int)) := by
      have h := Int.mul_le_mul hT_half hWz_half (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
      grind
    -- Now: n^4 ≤ Δ * n^4 ≤ 4 * KT * KW * (T*Wz * (2*nb0*s*(B0m+B1m) - B0m*B1m))
    --          ≤ 4 * KT * KW * B0m * B1m * (4*nb0 + 4*Ccoll)
    --          ≤ 4 * KT * KW * Pmax * n^2 * (2*n + 4 + 4*Ccoll)!
    have hQuad : ((n : Int) * (n : Int)) * ((n : Int) * (n : Int)) ≤
        4 * (KT : Int) * (KW : Int) * (Pmax : Int) * ((n : Int) * (n : Int)) * (2 * (n : Int) + 4 + 4 * Ccoll) := by
      have hΔn2 : (n : Int) * (n : Int) ≤ 2 * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m) := by
        have hn2_nn : 0 ≤ (n : Int) * (n : Int) := Int.mul_nonneg (Int.le_of_lt hn_pos_I) (Int.le_of_lt hn_pos_I)
        have h1 : (n : Int) * (n : Int) ≤ (Δ : Int) * ((n : Int) * (n : Int)) := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (Δ : Int)) hn2_nn
          omega
        omega
      have hP1 := Int.mul_le_mul hTW_lb hΔn2 (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
      have hP1' : ((n : Int) * (n : Int)) * ((n : Int) * (n : Int)) ≤
          4 * (KT : Int) * (KW : Int) * ((T : Int) * (Wz : Int) * (2 * (nb0 : Int) * (s : Int) * (B0m + B1m) - B0m * B1m)) := by
        grind
      have hK_nn : 0 ≤ 4 * (KT : Int) * (KW : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hP2 := Int.le_trans hP1' (Int.mul_le_mul_of_nonneg_left hClean hK_nn)
      have hB_step : B0m * B1m * (4 * (nb0 : Int) + 4 * Ccoll) ≤
          (Pmax : Int) * ((n : Int) * (n : Int)) * (2 * (n : Int) + 4 + 4 * Ccoll) :=
        Int.mul_le_mul hB01m_le (by omega) (by omega) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
      have hP3 := Int.le_trans hP2 (Int.mul_le_mul_of_nonneg_left hB_step hK_nn)
      grind
    -- Cancel n^2 > 0!
    have hn2_pos : (0 : Int) < (n : Int) * (n : Int) := Int.mul_pos hn_pos_I hn_pos_I
    have hCanc : (n : Int) * (n : Int) ≤
        4 * (KT : Int) * (KW : Int) * (Pmax : Int) * (2 * (n : Int) + 4 + 4 * Ccoll) := by
      have h1 : ((n : Int) * (n : Int)) * ((n : Int) * (n : Int)) ≤
          ((n : Int) * (n : Int)) * (4 * (KT : Int) * (KW : Int) * (Pmax : Int) * (2 * (n : Int) + 4 + 4 * Ccoll)) := by
        grind
      exact Int.le_of_mul_le_mul_left h1 hn2_pos
    have hD_ge16 : 16 * (KT : Int) * (KW : Int) * (Pmax : Int) ≤ (D : Int) := by
      dsimp [D]
      have hpos : 0 ≤ 16 * (KT : Int) * (KW : Int) * (Pmax : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ 4 * (s : Int)) hpos
      grind
    have hCollBound : 4 * ((n : Int) * (n : Int)) ≤ (D : Int) * (2 * (n : Int) + 4 + 4 * Ccoll) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hCanc (by omega : (0 : Int) ≤ 4)
      have h2 := Int.mul_le_mul_of_nonneg_right hD_ge16 (by omega : 0 ≤ 2 * (n : Int) + 4 + 4 * Ccoll)
      grind
    -- Convert to Nat and conclude via harmonic_finish_nat!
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
    have h2E : 2 * sameLenCount n π + 2 * sameLenCollZ n (permDrift2 n π) = n * (n + 1) := by
      unfold sameLenCollZ; rw [hEeq]; omega
    have hCB_nat : 4 * (n * n) ≤ D * (2 * n + 4 + 4 * sameLenCollZ n (permDrift2 n π)) := by
      have : ((4 * (n * n) : Nat) : Int) ≤ ((D * (2 * n + 4 + 4 * sameLenCollZ n (permDrift2 n π)) : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_add]
        dsimp [Ccoll] at hCollBound; exact hCollBound
      exact Int.ofNat_le.mp this
    exact harmonic_finish_nat n D N0 (sameLenCount n π) (sameLenCollZ n (permDrift2 n π))
      (by omega) (by omega) h2E hCB_nat

/-! ## Section 6: Universal Prime-AP Discrepancy Floor & Sharp Mesoscopic Flat Trap -/

/-- **Theorem 9 (`zero_sameLen_forces_drift_ge_2n`, Universal Prime-AP Discrepancy Floor):**
    For EVERY `0 < r ≤ 2 * s`, EVERY `n` with `600 * s³ * (n + 1) < r³ * n²` (in particular
    every `n > 600 * s³ / r³`), and EVERY permutation `π` with ZERO same-length collisions
    (`sameLenCount n π = n * (n + 1) / 2`, such as every prime AP `v_i = 1 + (d i mod p)`!):
    the signed prefix-sum drift diameter MUST exceed `(2 - r/s) n` (`(2 * s - r) * n < s * H`). -/
theorem zero_sameLen_forces_drift_ge_2n (n r s H : Nat) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hn : 600 * s ^ 3 * (n + 1) < r ^ 3 * (n * n))
    (π : Nat → Nat) (hZero : sameLenCount n π = n * (n + 1) / 2)
    (z0 : Int) (hz : ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)) :
    (2 * s - r) * n < s * H := by
  apply Classical.byContradiction
  intro hnot
  have hH : s * H ≤ (2 * s - r) * n := by omega
  have hColl := qstrand_uniform_coll_floor n 1 r s H (by omega) hr hrs hH
    (permDrift2 n π) (permDrift2_const_diff_parity n π) (fun _ => z0)
    (fun j hj t ht => by
      have hj0 : j = 0 := by omega
      subst hj0; exact hz (1 * t + 0) ht)
  have hEeq : sameLenCountZ n (permDrift2 n π) = sameLenCount n π := by
    have h := sameLenCountZ_permDrift_eq_sameLenCount n π 0
    have hcon : (fun k => permDrift2 n π k - 0) = permDrift2 n π := by funext k; omega
    rw [hcon] at h; exact h
  have hC0 : sameLenCollZ n (permDrift2 n π) = 0 := by
    unfold sameLenCollZ; rw [hEeq, hZero]; omega
  rw [hC0] at hColl
  simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] at hColl
  omega

/-- A permutation has drift diameter at most `(2 - r/s) n`. -/
def HasDriftLe2Minus (r s n : Nat) (π : Nat → Nat) : Prop :=
  ∃ z0 : Int, ∃ H : Nat, s * H ≤ (2 * s - r) * n ∧
    ∀ k, k ≤ n → z0 ≤ permDrift2 n π k ∧ permDrift2 n π k ≤ z0 + (H : Int)

/-- **The Sharp Mesoscopic Flat Strip (`InSharpMesoscopicFlatStrip p q r s n π`):**
    Simultaneously:
    1. Macroscopically flat (`max |permDrift2| < (p/q)(n² + 2n)`), AND
    2. Super-sharp drift diameter (`diam(permDrift2) > (2 - r/s) n`, raising the lower wall
       of `OddFlatShapeReduction.InMesoscopicFlatStrip` from `1.18 n` all the way to `(2 - δ) n`!). -/
def InSharpMesoscopicFlatStrip (p q r s n : Nat) (π : Nat → Nat) : Prop :=
  IsMacroFlatOdd p q n π ∧ ¬ HasDriftLe2Minus r s n π

/-- **Theorem 10 (`odd_sharp_mesoscopic_flat_trap`, Sharp Dual-End Mesoscopic Trap for ALL `n : Nat`):**
    For EVERY `0 < p`, `4 * p ≤ q`, EVERY `0 < r ≤ 2 * s`, EVERY `n : Nat` (ZERO `n₀ = 100000`!),
    and EVERY `IsPerm n π`:
    - Either `1000 s³ · S_odd(π) ≤ (500 s³ - 2 r³) n² + 1700 s³ n + 1200 s³` (drift `≤ (2 - r/s) n`),
    - Or `10 q⁴ · S_odd(π) ≤ (5 q⁴ - 2 p⁴) n² + 13 q⁴ n` (non-flat macro shape `≥ (p/q) N`),
    - Or `π` is trapped in `InSharpMesoscopicFlatStrip p q r s n π` (`(2 - r/s) n < diam(permDrift2)`
      AND `max |permDrift2| < (p/q)(n² + 2n)`). -/
theorem odd_sharp_mesoscopic_flat_trap (n p q r s : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (π : Nat → Nat) (hperm : IsPerm n π) :
    (1000 * s ^ 3 * affineDistinctCount 2 1 n π ≤
      (500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * s ^ 3 * n + 1200 * s ^ 3) ∨
    (10 * q ^ 4 * affineDistinctCount 2 1 n π ≤
      (5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) ∨
    InSharpMesoscopicFlatStrip p q r s n π := by
  by_cases hcomp : HasDriftLe2Minus r s n π
  · obtain ⟨z0, H, hH, hz⟩ := hcomp
    have ⟨h1, h2⟩ := sharp_drift_lt_2n_all_affine_ceiling n r s H 2 1 hr hrs hH (by omega) π z0 hz
    exact Or.inl (Nat.le_trans h1 h2)
  · by_cases hflat : IsMacroFlatOdd p q n π
    · exact Or.inr (Or.inr ⟨hflat, hcomp⟩)
    · have hdev : ∃ k, k ≤ n ∧ (p : Int) * ((n * n + 2 * n : Nat) : Int) ≤
          (q : Int) * (((permDrift2 n π k).natAbs : Nat) : Int) := by
        apply Classical.byContradiction
        intro hno
        apply hflat
        intro k hk
        apply Classical.byContradiction
        intro hge
        exact hno ⟨k, hk, by omega⟩
      exact Or.inr (Or.inl (odd_flat_shape_stability n p q hp hpq π hperm hdev))

/-- **The Sharp Mesoscopic Flat-Odd Anti-Tiling Bolt (pure `Prop`, ZERO custom axioms):**
    Anti-tiling restricted ONLY to `InSharpMesoscopicFlatStrip p q r s n π` (`(2 - r/s) n < diam(permDrift2)`
    AND `max |permDrift2| < (p/q)(n² + 2n)`). -/
def SharpMesoscopicFlatOddAntiTiling (p q r s c_num c_den : Nat) : Prop :=
  ∃ C : Nat, ∀ n π, IsPerm n π → InSharpMesoscopicFlatStrip p q r s n π →
    2 * c_den * affineDistinctCount 2 1 n π ≤ (c_den - 2 * c_num) * (n * n) + C * n

/-- **Theorem 11 (`sharp_mesoscopic_flat_implies_below_half`, Zero-Axiom Conditional `c_odd < 1/2`):**
    Assuming `SharpMesoscopicFlatOddAntiTiling p q r s c_num c_den` as a pure `Prop` hypothesis
    (ZERO custom axioms!) implies an explicit uniform ceiling strictly below `1/2` (`BND-13`)
    across ALL `n : Nat` and ALL `IsPerm n π`. -/
theorem sharp_mesoscopic_flat_implies_below_half (p q r s c_num c_den : Nat)
    (hp : 0 < p) (hpq : 4 * p ≤ q) (hr : 0 < r) (hrs : r ≤ 2 * s)
    (hcn : 0 < c_num) (hcd : 2 * c_num < c_den)
    (hBolt : SharpMesoscopicFlatOddAntiTiling p q r s c_num c_den) :
    let D : Nat := 500 * s ^ 3 * q ^ 4 * c_den
    let δ : Nat := min (r ^ 3 * q ^ 4 * c_den)
      (min (100 * s ^ 3 * p ^ 4 * c_den) (500 * s ^ 3 * q ^ 4 * c_num))
    0 < δ ∧ 2 * δ < D ∧
    ∃ C' : Nat, ∀ n π, IsPerm n π →
      2 * D * affineDistinctCount 2 1 n π ≤ (D - 2 * δ) * (n * n) + C' * n + 1200 * s ^ 3 * q ^ 4 * c_den := by
  intro D δ
  obtain ⟨C, hC⟩ := hBolt
  have hq4_pos : 0 < q ^ 4 := Nat.pow_pos (n := 4) (by omega)
  have hp4_pos : 0 < p ^ 4 := Nat.pow_pos (n := 4) hp
  have hs3_pos : 0 < s ^ 3 := Nat.pow_pos (n := 3) (by omega)
  have hr3_pos : 0 < r ^ 3 := Nat.pow_pos (n := 3) hr
  have hcd_pos : 0 < c_den := by omega
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine Nat.lt_min.mpr ⟨Nat.mul_pos (Nat.mul_pos hr3_pos hq4_pos) hcd_pos, Nat.lt_min.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hs3_pos) hp4_pos) hcd_pos
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hs3_pos) hq4_pos) hcn
  have h2δ_lt : 2 * δ < D := by
    dsimp [δ, D]
    have h1 : 2 * δ ≤ 2 * (500 * s ^ 3 * q ^ 4 * c_num) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
    have h2 : 2 * (500 * s ^ 3 * q ^ 4 * c_num) < 500 * s ^ 3 * q ^ 4 * c_den := by
      have := Nat.mul_lt_mul_of_pos_left hcd (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 500) hs3_pos) hq4_pos)
      grind
    omega
  let C_big : Nat := max (1700 * s ^ 3 * q ^ 4 * c_den)
    (max (1300 * s ^ 3 * q ^ 4 * c_den) (500 * s ^ 3 * q ^ 4 * C))
  refine ⟨hδ_pos, h2δ_lt, C_big, fun n π hperm => ?_⟩
  rcases odd_sharp_mesoscopic_flat_trap n p q r s hp hpq hr hrs π hperm with h1 | h2 | h3
  · -- Branch 1: drift ≤ (2 - r/s) n
    have hmul := Nat.mul_le_mul_right (q ^ 4 * c_den) h1
    have hL : 1000 * s ^ 3 * affineDistinctCount 2 1 n π * (q ^ 4 * c_den) =
        2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
    have hR : ((500 * s ^ 3 - 2 * r ^ 3) * (n * n) + 1700 * s ^ 3 * n + 1200 * s ^ 3) * (q ^ 4 * c_den) =
        (D - 2 * (r ^ 3 * q ^ 4 * c_den)) * (n * n) + (1700 * s ^ 3 * q ^ 4 * c_den) * n +
          1200 * s ^ 3 * q ^ 4 * c_den := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm, Nat.mul_sub_right_distrib]
      dsimp [D]; grind
    have hδ_le : 2 * δ ≤ 2 * (r ^ 3 * q ^ 4 * c_den) :=
      Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
    have hsub_le : D - 2 * (r ^ 3 * q ^ 4 * c_den) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
    have hlin_le : 1700 * s ^ 3 * q ^ 4 * c_den ≤ C_big := Nat.le_max_left _ _
    have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
    have hm2 := Nat.mul_le_mul_right n hlin_le
    omega
  · -- Branch 2: non-flat (`odd_flat_shape_stability`)
    have hmul := Nat.mul_le_mul_right (100 * s ^ 3 * c_den) h2
    have hL : 10 * q ^ 4 * affineDistinctCount 2 1 n π * (100 * s ^ 3 * c_den) =
        2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
    have hR : ((5 * q ^ 4 - 2 * p ^ 4) * (n * n) + 13 * q ^ 4 * n) * (100 * s ^ 3 * c_den) =
        (D - 2 * (100 * s ^ 3 * p ^ 4 * c_den)) * (n * n) + (1300 * s ^ 3 * q ^ 4 * c_den) * n := by
      rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_sub_right_distrib]
      dsimp [D]; grind
    have hδ_le : 2 * δ ≤ 2 * (100 * s ^ 3 * p ^ 4 * c_den) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
    have hsub_le : D - 2 * (100 * s ^ 3 * p ^ 4 * c_den) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
    have hlin_le : 1300 * s ^ 3 * q ^ 4 * c_den ≤ C_big :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
    have hm2 := Nat.mul_le_mul_right n hlin_le
    omega
  · -- Branch 3: sharp mesoscopic flat strip (`hBolt`)
    have hb := hC n π hperm h3
    have hmul := Nat.mul_le_mul_left (500 * s ^ 3 * q ^ 4) hb
    have hL : 500 * s ^ 3 * q ^ 4 * (2 * c_den * affineDistinctCount 2 1 n π) =
        2 * D * affineDistinctCount 2 1 n π := by dsimp [D]; grind
    have hR : 500 * s ^ 3 * q ^ 4 * ((c_den - 2 * c_num) * (n * n) + C * n) =
        (D - 2 * (500 * s ^ 3 * q ^ 4 * c_num)) * (n * n) + (500 * s ^ 3 * q ^ 4 * C) * n := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_sub_left_distrib]
      dsimp [D]; grind
    have hδ_le : 2 * δ ≤ 2 * (500 * s ^ 3 * q ^ 4 * c_num) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
    have hsub_le : D - 2 * (500 * s ^ 3 * q ^ 4 * c_num) ≤ D - 2 * δ := Nat.sub_le_sub_left hδ_le D
    have hlin_le : 500 * s ^ 3 * q ^ 4 * C ≤ C_big :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hm1 := Nat.mul_le_mul_right (n * n) hsub_le
    have hm2 := Nat.mul_le_mul_right n hlin_le
    omega

/-! ## Axiom Verification -/
#print axioms single_block_cs
#print axioms single_block_fejer_split
#print axioms fixed_len_fejer_parity_upper
#print axioms qstrand_sliding_fejer_master
#print axioms qstrand_uniform_coll_floor
#print axioms qstrand_uniform_all_affine_ceiling
#print axioms sharp_drift_lt_2n_all_affine_ceiling
#print axioms sharp_costas_lt_n_ceiling
#print axioms single_strand_lt_n_coll_floor
#print axioms single_strand_lt_n_all_affine_ceiling
#print axioms two_strand_harmonic_all_affine_ceiling
#print axioms zero_sameLen_forces_drift_ge_2n
#print axioms odd_sharp_mesoscopic_flat_trap
#print axioms sharp_mesoscopic_flat_implies_below_half

end E34SlidingFejer

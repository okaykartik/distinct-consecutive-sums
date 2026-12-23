import OEUpper
import Layouts
import PairedSplitBounds
import MomentChirality
import QColourMoment

/-!
# Bounded-Drift `q`-Colour Ceilings, `4717 ≤ 3/8`, and Macroscopic `Θ(n²)` `O`-Curvature (`CNT-16`)

Core Lean 4 formalization directly on `E34OE.distinctSumCount` (no Mathlib, Init-only, no `sorry`,
no `native_decide`).

This file relaxes the exact flat-pair hypothesis (`P_B(2k) = k · n`) of `PairedSplitBounds.lean`,
`MomentChirality.lean`, and `QColourMoment.lean` to a **one-sided prefix-drift bound**
`P_B(2k) ≤ k · n + B`, yielding four main results with explicit `SCOPES.md` scope tags:

1. **General `q`-colour bounded-drift ceilings (`A‖B` mod `q`, arbitrary `q ≥ 2`, neutral-mod-`q` pairs):**
   - `q_colour_drift_first_moment_bound`:
     `8(qL)·S(qL, π) ≤ (3q² + q - 4)qL³ + 4(q + 1)qL² + 8 M(A) + 8 L B`
     (asymptotically `S/n² ≤ (3q+1)/(8q) - (1 - μ_A)/(2q²) + O(1/n) + B/(q n²)`, adding only `B/q`
     total sums!).
   - `q_colour_drift_universal_cap`:
     `24 q · S(qL, π) ≤ q(9q² + 3q - 4)L² + q(12q + 24)L + 4q + 24 B`.
   - `q_colour_drift_reversed_chirality_bound` (`B‖A` mod `q` with lower drift `k·n ≤ P_B(2k) + B`):
     `8(qL)·S(qL, π) + 8 M(A) ≤ (3q² + q)qL³ + 4(q + 3)qL² + 4qL + 8 L B`.
   - `q_colour_escape_forces_macro_B_curvature`: beating `(3q+1)/(8q) - (1 - μ_A)/(2q²)` by
     `(a/b) n²` forces `∃ k ≤ K, P_B(2k) - k·n ≥ q(a/b) n²`.

2. **Scope `E‖O` bounded-drift ceilings (`q = 2`, ZERO pair-sum or mod assumptions on `O`):**
   - `eo_drift_first_moment_bound`: `4h · S ≤ 20h³ + 12h² + M(E) + 2h B` (`5/16 + μ_E/8 + O(1/n) + B/(2n²)`).
   - `eo_drift_19_48`: `48 · S ≤ 19(4h)² + 48(4h) + 8 + 24 B`.
   - `eo_drift_one_step_3_8`: `8 · S ≤ 3(4h)² + 9(4h) + 4 + 4 B` (flat `E` pairs `4h + 2`).
   - `eo_drift_two_step_25_64`: `64 · S ≤ 25(8q)² + 72(8q) + 32 + 32 B` (2-step `E`).

3. **Closing `4717` under `3/8` and all flat `2r`-tuple odd blocks (Scope `E‖O`, stored `O‖E`):**
   - `oe_alt_odd_pairs_flat_e_3_8`: ANY `O‖E` permutation (`n = 8q`) whose odd pairs alternate
     `(8q - δ, 8q + δ)` or `(8q + δ, 8q - δ)` (`δ ≤ 8q`) with flat even pairs `8q + 2` satisfies
     `8 · S(8q, π) ≤ 3(8q)² + 9(8q) + 4 + 4 δ`. At `δ = 4`, **`4717` satisfies `8·S ≤ 3n² + 9n + 20`**
     (`≤ 3/8 + O(1/n)`), closing the exact gap noted in `SCOPES.md` §3.
   - `eo_flat_2r_tuples_19_48` and `eo_flat_2r_tuples_flat_e_3_8`: ANY `E‖O` permutation whose odd
     block is grouped into `2r`-tuples summing to `r · n` satisfies `B ≤ (r - 1)n`, hence
     `≤ 19/48 + (r+1)/(2n)` for arbitrary `E` and `≤ 3/8 + (4r+5)/(8n)` for flat `E`.

4. **Macroscopic `Θ(n²)` `O`-curvature theorems (Scope `E‖O` — ZERO drift/pair hypotheses on `O`):**
   - `eo_maxDrift_first_moment_bound`: `4h · S ≤ 20h³ + 12h² + M(E) + 2h · maxDrift_O(π)`.
   - `eo_escape_forces_macro_O_curvature`: beating `5/16 + μ_E/8 + 3/(4n)` by `(a/b) n²` forces
     `∃ k ≤ h, P_O(2k) - k·n ≥ 2(a/b) n²` (`Θ(n²)` positive curvature pushing heavy odds toward `E|O`).
   - `eo_escape_19_48_forces_macro_O_curvature`, `eo_escape_3_8_flat_e_forces_macro_O_curvature`,
     `eo_escape_25_64_twostep_e_forces_macro_O_curvature`, and `oe_escape_19_48_forces_macro_O_curvature`
     (stored `O‖E` orientation, forcing `k·n - P_O(2k) ≥ 2(a/b) n²`).
   In particular, ANY `O(n)` or `o(n²)` running drift on `O` (periodic like `4717`, flat `2r`-tuples,
   or Sidon/Costas jitter of amplitude `c/10`) cannot raise the asymptotic ceiling above
   `5/16 + μ_E/8` (`3/8` flat `E`, `25/64` 2-step `E`, `19/48` arbitrary `E`).
-/

namespace E34BoundedDrift

open E34OE
open E34PairedSplit
open E34MomentChirality
open E34QColourMoment

/-! ## 1. Constructive `maxDrift` and Exact `B`-Total / Mod-`q` Colour Count -/

/-- Maximum positive one-sided prefix drift `max_{0 ≤ k ≤ m} (rangeSum π L (2*k) - k * stride)`. -/
def maxDrift (π : Nat → Nat) (L stride : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => max (maxDrift π L stride m) (rangeSum π L (2 * (m + 1)) - (m + 1) * stride)

theorem le_add_maxDrift (π : Nat → Nat) (L stride : Nat) :
    ∀ m k, k ≤ m → rangeSum π L (2 * k) ≤ k * stride + maxDrift π L stride m := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [rangeSum, maxDrift]
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · have h1 := ih k hkm
      have h2 : maxDrift π L stride m ≤ maxDrift π L stride (m + 1) := by
        simp only [maxDrift]; omega
      omega
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have h2 : rangeSum π L (2 * (m + 1)) - (m + 1) * stride ≤ maxDrift π L stride (m + 1) := by
        simp only [maxDrift]; omega
      omega

theorem exists_eq_maxDrift (π : Nat → Nat) (L stride : Nat) :
    ∀ m, ∃ k, k ≤ m ∧ rangeSum π L (2 * k) - k * stride = maxDrift π L stride m := by
  intro m
  induction m with
  | zero =>
    exact ⟨0, by omega, by simp [rangeSum, maxDrift]⟩
  | succ m ih =>
    obtain ⟨k, hk, heq⟩ := ih
    simp only [maxDrift]
    by_cases hcmp : maxDrift π L stride m ≤ rangeSum π L (2 * (m + 1)) - (m + 1) * stride
    · refine ⟨m + 1, by omega, ?_⟩
      omega
    · refine ⟨k, by omega, ?_⟩
      omega

/-- Exact sum of any permutation of `{1, …, n}`: `2 * rangeSum π 0 n = n * (n + 1)`. -/
theorem perm_rangeSum_total (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  let l1 := (List.range n).map π
  let l2 := posUpTo n
  have hnd_aux : ∀ m, m ≤ n → ((List.range m).map π).Nodup := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨ih (by omega), by simp, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb; subst hb
      rw [List.mem_map] at ha
      obtain ⟨i, hi, hpi⟩ := ha
      rw [List.mem_range] at hi
      have hidx := hp.2.1 i m (by omega) (by omega) (by omega)
      omega
  have hnd1 : l1.Nodup := hnd_aux n (Nat.le_refl n)
  have hnd2 : l2.Nodup := posUpTo_nodup n
  have hsub12 : ∀ x ∈ l1, x ∈ l2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    exact mem_posUpTo n (π i) (hp.1 i hi).1 (hp.1 i hi).2
  have hsub21 : ∀ x ∈ l2, x ∈ l1 := by
    intro x hx
    simp only [l2, posUpTo, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨i, hi, hpi⟩ := hp.2.2 (j + 1) (by omega) (by omega)
    rw [List.mem_map]
    exact ⟨i, List.mem_range.mpr hi, hpi⟩
  have hle1 := sum_nodup_subset_le l1 l2 hnd1 hsub12
  have hle2 := sum_nodup_subset_le l2 l1 hnd2 hsub21
  have hsum_eq : l1.sum = l2.sum := by omega
  have hrg : rangeSum π 0 n = l1.sum := rangeSum_eq_sum_range π n
  rw [hrg, hsum_eq, posUpTo_sum]

/-- In ANY `q`-colour split `A ‖ B` of `{1, …, qL}` (`2K = (q - 1)L`), the moving block total is
    automatically `T_B = K * (q * L)` — with ZERO pair-sum assumption on `B`. -/
theorem q_colour_TB_eq (q L K : Nat) (hq : 2 ≤ q) (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBne : ∀ i, L ≤ i → i < q * L → π i % q ≠ 0) :
    rangeSum π L (2 * K) = K * (q * L) := by
  have hn_eq : L + 2 * K = q * L := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  have hTA := q_colour_TA_eq q L (by omega) π hp hA hBne
  have hTot := perm_rangeSum_total (q * L) π hp
  have hadd := rangeSum_add π 0 L (2 * K)
  simp only [Nat.zero_add, hn_eq] at hadd
  have h2TB : 2 * rangeSum π L (2 * K) = 2 * (K * (q * L)) := by
    have hsub : q * L * (q * L + 1) = q * (L * (L + 1)) + 2 * (K * (q * L)) := by
      have e1 : q * L * (q * L + 1) = (q * q) * (L * L) + q * L := by
        rw [Nat.mul_add, Nat.mul_one]
        congr 1
        rw [Nat.mul_assoc q L, Nat.mul_left_comm L q L, ← Nat.mul_assoc]
      have e2 : q * (L * (L + 1)) = q * (L * L) + q * L := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have e3 : 2 * (K * (q * L)) = q * (q - 1) * (L * L) := by
        calc 2 * (K * (q * L)) = (2 * K) * (q * L) := (Nat.mul_assoc 2 K (q * L)).symm
          _ = ((q - 1) * L) * (q * L) := by rw [hK]
          _ = (q - 1) * q * (L * L) := by
                rw [Nat.mul_assoc (q - 1) L, Nat.mul_left_comm L q L, ← Nat.mul_assoc]
          _ = q * (q - 1) * (L * L) := by rw [Nat.mul_comm (q - 1) q]
      have e4 : q + q * (q - 1) = q * q := by
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
        have : t + 2 - 1 = t + 1 := by omega
        rw [this]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
      rw [e1, e2, e3]
      have e5 : q * (L * L) + q * (q - 1) * (L * L) = (q * q) * (L * L) := by
        rw [← Nat.add_mul, e4]
      omega
    omega
  omega

/-- Prefix-sum mod-`q` parity inside `A ‖ B` when `B`'s pairs are neutral mod `q` (`(b₀ + b₁) % q = 0`)
    and start off colour `0` (`b₀ % q ≠ 0`) — ZERO assumption on pair-sum sizes. -/
theorem q_colour_pre_mod (q L K : Nat) (_hq : 2 ≤ q) (π : Nat → Nat)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0) :
    (∀ u, u ≤ L → rangeSum π 0 u % q = 0) ∧
    (∀ k, k ≤ K → rangeSum π 0 (L + 2 * k) % q = 0) ∧
    (∀ j, j < K → rangeSum π 0 (L + 2 * j + 1) % q ≠ 0) := by
  have hpreA : ∀ u, u ≤ L → rangeSum π 0 u % q = 0 := by
    intro u hu
    induction u with
    | zero => simp [rangeSum]
    | succ u ih =>
      simp only [rangeSum, Nat.zero_add]
      rw [Nat.add_mod, ih (by omega), hA u (by omega)]; simp
  have hpreBeven : ∀ k, k ≤ K → rangeSum π 0 (L + 2 * k) % q = 0 := by
    intro k hk
    induction k with
    | zero => simpa using hpreA L (by omega)
    | succ k ih =>
      have e1 : L + 2 * (k + 1) = (L + 2 * k) + 1 + 1 := by omega
      rw [e1]
      simp only [rangeSum, Nat.zero_add]
      have hassoc : rangeSum π 0 (L + 2 * k) + π (L + 2 * k) + π (L + 2 * k + 1) =
          rangeSum π 0 (L + 2 * k) + (π (L + 2 * k) + π (L + 2 * k + 1)) := by omega
      rw [hassoc, Nat.add_mod, ih (by omega), hBmod k (by omega)]; simp
  have hpreBodd : ∀ j, j < K → rangeSum π 0 (L + 2 * j + 1) % q ≠ 0 := by
    intro j hj
    have hstep : rangeSum π 0 (L + 2 * j + 1) = rangeSum π 0 (L + 2 * j) + π (L + 2 * j) := by
      simp [rangeSum]
    rw [hstep, Nat.add_mod, hpreBeven j (by omega), Nat.zero_add, Nat.mod_mod]
    exact hBmid j hj
  exact ⟨hpreA, hpreBeven, hpreBodd⟩

/-- Exact colour-`0` count in `A ‖ B` under neutral-mod-`q` pairs only (no constant pair sums). -/
theorem q_colour_cls0_mod (q L K : Nat) (hq : 2 ≤ q) (π : Nat → Nat)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0) :
    clsQ q π 0 (L + 2 * K + 1) = L + K + 1 := by
  obtain ⟨hpreA, hpreBeven, hpreBodd⟩ := q_colour_pre_mod q L K hq π hA hBmid hBmod
  have hAcls : clsQ q π 0 (L + 1) = L + 1 := by
    unfold clsQ
    have : sumTo (fun j => if rangeSum π 0 j % q = 0 then 1 else 0) (L + 1) =
        sumTo (fun _ => 1) (L + 1) :=
      sumTo_ext _ _ (L + 1) (fun j hj => by simp [hpreA j (by omega)])
    rw [this, sumTo_const, Nat.mul_one]
  have hBcls : ∀ k, k ≤ K → clsQ q π 0 (L + 1 + 2 * k) = L + 1 + k := by
    intro k hk
    induction k with
    | zero => simpa using hAcls
    | succ k ih =>
      have ih' := ih (by omega)
      have e1 : L + 1 + 2 * (k + 1) = (L + 1 + 2 * k) + 1 + 1 := by omega
      rw [e1]
      unfold clsQ at ih' ⊢
      simp only [sumTo]
      have hMid : rangeSum π 0 (L + 1 + 2 * k) % q ≠ 0 := by
        rw [show L + 1 + 2 * k = L + 2 * k + 1 from by omega]
        exact hpreBodd k (by omega)
      have hEnd : rangeSum π 0 (L + 1 + 2 * k + 1) % q = 0 := by
        rw [show L + 1 + 2 * k + 1 = L + 2 * (k + 1) from by omega]
        exact hpreBeven (k + 1) (by omega)
      simp only [hMid, hEnd, ↓reduceIte]
      omega
  have e : L + 2 * K + 1 = L + 1 + 2 * K := by omega
  rw [e, hBcls K (by omega)]; omega

/-! ## 2. General `q`-Colour Bounded-Drift Ceilings (Scope: `A‖B` mod `q`, arbitrary `q ≥ 2`) -/

/-- **Theorem 1 (Universal `q`-Colour Bounded-Drift First-Moment Ceiling — EVERY `q ≥ 2`):**
    Scope: `A‖B` mod `q` (`q ≥ 2`, `L ≥ 1`, `2K = (q - 1)L`, `n = qL`, keeping steps in `A`
    in arbitrary order, neutral-mod-`q` pairs in `B` with one-sided prefix drift
    `rangeSum π L (2 * k) ≤ k * (q * L) + B`).
    Proves directly on `E34OE.distinctSumCount`:
    `8(qL) · S(qL, π) ≤ (3q² + q - 4) qL³ + 4(q + 1) qL² + 8 M(A) + 8 L B`
    (asymptotically `S/n² ≤ (3q+1)/(8q) - (1 - μ_A)/(2q²) + O(1/n) + B/(q n²)`). -/
theorem q_colour_drift_first_moment_bound (q L K B : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0)
    (hBdrift : ∀ k, k ≤ K → rangeSum π L (2 * k) ≤ k * (q * L) + B) :
    8 * (q * L) * distinctSumCount (q * L) π ≤
      (3 * (q * q) + q - 4) * (q * (L * (L * L))) +
      4 * (q + 1) * (q * (L * L)) +
      8 * sumTo (fun i => (i + 1) * π i) L +
      8 * L * B := by
  let n := q * L
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) hL
  have hn_eq : L + 2 * K = n := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  have hBne : ∀ i, L ≤ i → i < n → π i % q ≠ 0 := by
    intro i hi1 hi2
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hmod := hBmod j hj
      have hne := hBmid j hj
      intro h0
      apply hne
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod
      exact hmod
  have hTA := q_colour_TA_eq q L (by omega) π hp hA hBne
  have hTB : rangeSum π L (2 * K) = K * n := q_colour_TB_eq q L K hq hK π hp hA hBne
  have hTA_le : rangeSum π 0 L ≤ (K + 1) * n := by
    have h2 : 2 * rangeSum π 0 L ≤ 2 * ((K + 1) * n) := by
      rw [hTA]
      have hLle : L + 1 ≤ 2 * K + 2 := by
        have h1 : 1 * L ≤ (q - 1) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.one_mul] at h1; omega
      have hmul : q * (L * (L + 1)) ≤ q * (L * (2 * K + 2)) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left L hLle)
      have eR : q * (L * (2 * K + 2)) = 2 * ((K + 1) * (q * L)) := by
        rw [← Nat.mul_assoc q L, show 2 * K + 2 = 2 * (K + 1) from by omega,
            Nat.mul_comm (q * L) (2 * (K + 1)), Nat.mul_assoc 2 (K + 1)]
      rw [eR] at hmul; exact hmul
    omega
  obtain ⟨hpreA, _, hpreBodd⟩ := q_colour_pre_mod q L K hq π hA hBmid hBmod
  let U := (allConsecSums n π).eraseDups
  have hU_nd : U.Nodup := nodup_eraseDups _
  let L1 := (posUpTo ((K + 1) * L)).map (fun t => q * t)
  have hL1_len : L1.length = (K + 1) * L := by
    simp [L1, List.length_map, length_posUpTo]
  let L2 := (List.range L).flatMap fun u =>
    (List.range ((rangeSum π 0 L - rangeSum π 0 u + B) / n)).map fun r =>
      (rangeSum π 0 L - rangeSum π 0 u) + rangeSum π L (2 * (K - r))
  have hL2_len : L2.length = sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u + B) / n) L := by
    unfold L2
    rw [length_flatMap_range]
    apply sumTo_ext; intro u _; simp
  let U0 := U.filter (fun s => decide (s % q = 0))
  let U1 := U.filter (fun s => decide (s % q ≠ 0))
  have hU_split : U.length = U0.length + U1.length := by
    have hfilt : ∀ (l : List Nat) (p : Nat → Bool),
        l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
      intro l p
      induction l with
      | nil => simp
      | cons a xs ih =>
        cases hpa : p a <;> simp [hpa] <;> omega
    have h := hfilt U (fun s => decide (s % q = 0))
    have hcomp : U.filter (fun a => !decide (a % q = 0)) = U1 := by
      apply List.filter_congr; intro x _; simp
    rw [hcomp] at h; exact h
  have hnodup_filter : ∀ (l : List Nat) (p : Nat → Bool), l.Nodup → (l.filter p).Nodup := by
    intro l p hnd
    induction l with
    | nil => simp
    | cons a xs ih =>
      have ⟨hna, hndxs⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp [hpa]; exact ih hndxs
      · simp only [List.filter_cons, hpa]
        refine List.nodup_cons.mpr ⟨?_, ih hndxs⟩
        intro hmem
        exact hna (List.mem_filter.mp hmem).1
  have hU0_le : U0.length ≤ L1.length + L2.length := by
    apply nodup_length_le_append _ _ _ (hnodup_filter U _ hU_nd)
    intro s hs
    rw [List.mem_filter, List.mem_eraseDups] at hs
    obtain ⟨hs_all, hs0⟩ := hs
    simp only [decide_eq_true_eq] at hs0
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n π s hs_all
    by_cases hle : segSum π u (u + d) ≤ (K + 1) * n
    · left
      simp only [L1, List.mem_map]
      have hpos_s : 1 ≤ segSum π u (u + d) := seg_pos π u d (hp.1 _ (by omega)).1
      have ed := Nat.div_add_mod (segSum π u (u + d)) q
      have hlo : 1 ≤ segSum π u (u + d) / q := by
        by_cases h0 : segSum π u (u + d) / q = 0
        · rw [h0] at ed; simp at ed; omega
        · exact Nat.pos_of_ne_zero h0
      have hhi : segSum π u (u + d) / q ≤ (K + 1) * L := by
        have eR : q * ((K + 1) * L) = (K + 1) * n := by
          simp only [n]; rw [Nat.mul_left_comm q (K + 1) L]
        have : q * (segSum π u (u + d) / q) ≤ q * ((K + 1) * L) := by
          rw [eR]; omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨segSum π u (u + d) / q, mem_posUpTo _ _ hlo hhi, ?_⟩
      omega
    · right
      have hgt : (K + 1) * n < segSum π u (u + d) := by omega
      have hseg := seg_eq π u d
      have ev_eq : u + (d + 1) = u + d + 1 := by omega
      rw [ev_eq] at hseg
      let v := u + d + 1
      change rangeSum π 0 v = rangeSum π 0 u + segSum π u (u + d) at hseg
      have hv_le : v ≤ n := by omega
      have huL : u < L := by
        by_cases hge : L ≤ u
        · exfalso
          have hadd := rangeSum_add π 0 L (2 * K)
          simp only [Nat.zero_add, hn_eq] at hadd
          have hPn : rangeSum π 0 n = rangeSum π 0 L + K * n := by rw [hadd, hTB]
          have h1 := pre_mono π L (u - L)
          have e1 : L + (u - L) = u := by omega
          rw [e1] at h1
          have h2 := pre_mono π v (n - v)
          have e2 : v + (n - v) = n := by omega
          rw [e2] at h2
          have hKn : K * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega
        · omega
      have hvL : L < v := by
        by_cases hle' : v ≤ L
        · exfalso
          have h2 := pre_mono π v (L - v)
          have e2 : v + (L - v) = L := by omega
          rw [e2] at h2
          omega
        · omega
      have hPu0 : rangeSum π 0 u % q = 0 := hpreA u (by omega)
      have hPv0 : rangeSum π 0 v % q = 0 := by
        rw [hseg, Nat.add_mod, hPu0, hs0]; simp
      have hv_even : (v - L) % 2 = 0 := by
        by_cases hodd : (v - L) % 2 = 1
        · exfalso
          let j := (v - L) / 2
          have hj : j < K := by omega
          have evj : v = L + 2 * j + 1 := by omega
          rw [evj] at hPv0
          exact hpreBodd j hj hPv0
        · omega
      let k := (v - L) / 2
      have hk1 : 1 ≤ k := by omega
      have hkK : k ≤ K := by omega
      have evk : v = L + 2 * k := by omega
      have hPv_add : rangeSum π 0 v = rangeSum π 0 L + rangeSum π L (2 * k) := by
        rw [evk]; simpa using rangeSum_add π 0 L (2 * k)
      have hPu_le : rangeSum π 0 u ≤ rangeSum π 0 L := by
        have h := pre_mono π u (L - u)
        have e : u + (L - u) = L := by omega
        rw [e] at h; exact h
      have hs_eq : segSum π u (u + d) =
          (rangeSum π 0 L - rangeSum π 0 u) + rangeSum π L (2 * k) := by omega
      have hdrift_k : rangeSum π L (2 * k) ≤ k * n + B := hBdrift k hkK
      let r := K - k
      have hrK : K - r = k := by omega
      have hlt_r : r < (rangeSum π 0 L - rangeSum π 0 u + B) / n := by
        have hstep : (r + 1) * n < rangeSum π 0 L - rangeSum π 0 u + B := by
          have e1 : (r + 1) * n + k * n = (K + 1) * n := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        have hdiv : r + 1 ≤ (rangeSum π 0 L - rangeSum π 0 u + B) / n := by
          have := Nat.div_le_div_right (c := n)
            (by omega : (r + 1) * n ≤ rangeSum π 0 L - rangeSum π 0 u + B)
          rw [Nat.mul_div_cancel (r + 1) (by omega)] at this
          exact this
        omega
      simp only [L2, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨u, huL, r, hlt_r, by rw [hrK, hs_eq]⟩
  have hU1_le : U1.length ≤ (allConsecSums n π).countP (fun s => decide (s % q ≠ 0)) := by
    rw [List.countP_eq_length_filter]
    apply length_le_of_nodup_subset (hnodup_filter U _ hU_nd)
    intro x hx
    rw [List.mem_filter, List.mem_eraseDups] at hx
    rw [List.mem_filter]; exact hx
  let D := (allConsecSums n π).countP (fun s => decide (s % q ≠ 0))
  have hDM := diffRunsQ_master q (by omega) n π
  change 2 * D + sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q = n * (n + 1) at hDM
  have hz0 : clsQ q π 0 (n + 1) = L + K + 1 := by
    rw [← hn_eq]; exact q_colour_cls0_mod q L K hq π hA hBmid hBmod
  have hcls_split : sumTo (fun c => clsQ q π c (n + 1)) q =
      clsQ q π 0 (n + 1) + sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1) := by
    have hsp := sumTo_split (fun c => clsQ q π c (n + 1)) 1 (q - 1)
    have e : 1 + (q - 1) = q := by omega
    rw [e] at hsp; rw [hsp]
    have h1 : sumTo (fun c => clsQ q π c (n + 1)) 1 = clsQ q π 0 (n + 1) := by simp [sumTo]
    rw [h1]; congr 1
    exact sumTo_ext _ _ (q - 1) (fun r _ => by congr 1; omega)
  have hsum_minor : sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1) = K := by
    have htot := clsQ_sum q (by omega) π (n + 1)
    rw [hcls_split, hz0] at htot; omega
  have hpairs_split :
      sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) q =
      (L + K + 1) * (L + K) +
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) := by
    have hsp := sumTo_split (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) 1 (q - 1)
    have e : 1 + (q - 1) = q := by omega
    rw [e] at hsp; rw [hsp]
    have h1 : sumTo (fun c => clsQ q π c (n + 1) * (clsQ q π c (n + 1) - 1)) 1 =
        (L + K + 1) * (L + K) := by simp [sumTo, hz0]
    rw [h1]; congr 1
    exact sumTo_ext _ _ (q - 1) (fun r _ => by
      have : 1 + r = r + 1 := by omega
      rw [this])
  have hsq_rel :
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) + K =
      sumTo (fun r => clsQ q π (r + 1) (n + 1) * clsQ q π (r + 1) (n + 1)) (q - 1) := by
    rw [← hsum_minor, ← sumTo_add]
    apply sumTo_ext; intro r _
    cases hz : clsQ q π (r + 1) (n + 1) with
    | zero => simp
    | succ k =>
      have e : k + 1 - 1 = k := by omega
      rw [e, Nat.mul_add, Nat.mul_one]
  have hCS := cauchy_schwarz_sumTo (fun r => clsQ q π (r + 1) (n + 1)) (q - 1)
  rw [hsum_minor] at hCS
  have hD_raw : 2 * (q - 1) * D + (q - 1) * ((L + K + 1) * (L + K)) + K * K ≤
      (q - 1) * (n * (n + 1)) + (q - 1) * K := by
    rw [hpairs_split] at hDM
    have hmul : (q - 1) * (2 * D) + (q - 1) * ((L + K + 1) * (L + K)) +
        (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) =
        (q - 1) * (n * (n + 1)) := by
      have h1 := congrArg ((q - 1) * ·) hDM
      rw [Nat.mul_add (q - 1) (2 * D), Nat.mul_add (q - 1) ((L + K + 1) * (L + K))] at h1
      omega
    have hsq_m : (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * (clsQ q π (r + 1) (n + 1) - 1)) (q - 1) +
        (q - 1) * K =
        (q - 1) * sumTo (fun r => clsQ q π (r + 1) (n + 1) * clsQ q π (r + 1) (n + 1)) (q - 1) := by
      rw [← Nat.mul_add, hsq_rel]
    have e2D : (q - 1) * (2 * D) = 2 * (q - 1) * D := by
      rw [Nat.mul_left_comm (q - 1) 2 D, Nat.mul_assoc 2 (q - 1) D]
    rw [e2D] at hmul
    omega
  have hD_bound : 8 * D ≤ 3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L := by
    have h4 := Nat.mul_le_mul_left 4 hD_raw
    have h2K2 : 4 * (K * K) = (q - 1) * ((q - 1) * (L * L)) := by
      have e1 : 4 * (K * K) = (2 * K) * (2 * K) := by
        rw [Nat.mul_assoc 2 K, Nat.mul_left_comm K 2 K, ← Nat.mul_assoc 2 2]
      rw [e1, hK, Nat.mul_assoc (q - 1) L, Nat.mul_left_comm L (q - 1) L]
    have h2LK : 2 * (L + K) = (q + 1) * L := by
      have e : (q - 1) * L + 2 * L = (q + 1) * L := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hLK_prod : 4 * ((L + K + 1) * (L + K)) =
        ((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L := by
      have e1 : 4 * ((L + K + 1) * (L + K)) = (2 * (L + K) + 2) * (2 * (L + K)) := by
        have a1 : 2 * (L + K + 1) = 2 * (L + K) + 2 := by omega
        rw [← a1, Nat.mul_assoc 2 (L + K + 1), Nat.mul_left_comm (L + K + 1) 2 (L + K),
            ← Nat.mul_assoc 2 2]
      rw [e1, h2LK, Nat.add_mul]
      have a2 : (q + 1) * L * ((q + 1) * L) = (q + 1) * (q + 1) * (L * L) := by
        rw [Nat.mul_assoc (q + 1) L, Nat.mul_left_comm L (q + 1) L, ← Nat.mul_assoc]
      have a3 : 2 * ((q + 1) * L) = 2 * (q + 1) * L := (Nat.mul_assoc 2 (q + 1) L).symm
      rw [a2, a3]
    have hn_prod : 4 * (n * (n + 1)) = 4 * (q * q) * (L * L) + 4 * q * L := by
      have a1 : n * (n + 1) = (q * q) * (L * L) + q * L := by
        rw [Nat.mul_add, Nat.mul_one]
        congr 1
        simp only [n]; rw [Nat.mul_assoc q L, Nat.mul_left_comm L q L, ← Nat.mul_assoc]
      rw [a1, Nat.mul_add, ← Nat.mul_assoc 4 (q * q) (L * L), ← Nat.mul_assoc 4 q L]
    have h4K : 4 * K = 2 * (q - 1) * L := by
      have : 4 * K = 2 * (2 * K) := by omega
      rw [this, hK, Nat.mul_assoc]
    have hcancel : (q - 1) * (8 * D) ≤
        (q - 1) * (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) := by
      have eL1 : 4 * (2 * (q - 1) * D) = (q - 1) * (8 * D) := by
        calc 4 * (2 * (q - 1) * D)
            = 4 * (2 * ((q - 1) * D)) := by rw [Nat.mul_assoc 2 (q - 1) D]
          _ = (4 * 2) * ((q - 1) * D) := (Nat.mul_assoc 4 2 _).symm
          _ = 8 * ((q - 1) * D) := rfl
          _ = (q - 1) * (8 * D) := Nat.mul_left_comm 8 (q - 1) D
      have eL2 : 4 * ((q - 1) * ((L + K + 1) * (L + K))) =
          (q - 1) * (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), hLK_prod]
      have eR1 : 4 * ((q - 1) * (n * (n + 1))) =
          (q - 1) * (4 * (q * q) * (L * L) + 4 * q * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), hn_prod]
      have eR2 : 4 * ((q - 1) * K) = (q - 1) * (2 * (q - 1) * L) := by
        rw [Nat.mul_left_comm 4 (q - 1), h4K]
      rw [Nat.mul_add 4 _ (K * K), Nat.mul_add 4 (2 * (q - 1) * D),
          Nat.mul_add 4 ((q - 1) * (n * (n + 1)))] at h4
      rw [eL1, eL2, h2K2, eR1, eR2] at h4
      have hpoly :
          (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) + (q - 1) * (L * L) +
          (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) =
          (4 * (q * q) * (L * L) + 4 * q * L) + 2 * (q - 1) * L := by
        have hcoef2 : (q + 1) * (q + 1) + (q - 1) + 3 * q * (q - 1) = 4 * (q * q) := by
          obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
          have e1 : t + 2 - 1 = t + 1 := by omega
          rw [e1]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have ea : 3 * t * t = 3 * (t * t) := Nat.mul_assoc 3 t t
          omega
        have hcoef1 : 2 * (q + 1) + 4 * (q - 1) = 4 * q + 2 * (q - 1) := by omega
        have eLL : ((q + 1) * (q + 1)) * (L * L) + (q - 1) * (L * L) + 3 * q * (q - 1) * (L * L) =
            4 * (q * q) * (L * L) := by
          rw [← Nat.add_mul, ← Nat.add_mul, hcoef2]
        have eL : 2 * (q + 1) * L + 4 * (q - 1) * L = 4 * q * L + 2 * (q - 1) * L := by
          rw [← Nat.add_mul, ← Nat.add_mul, hcoef1]
        omega
      have hpoly_m :
          (q - 1) * (((q + 1) * (q + 1)) * (L * L) + 2 * (q + 1) * L) +
          (q - 1) * ((q - 1) * (L * L)) +
          (q - 1) * (3 * q * (q - 1) * (L * L) + 4 * (q - 1) * L) =
          (q - 1) * (4 * (q * q) * (L * L) + 4 * q * L) +
          (q - 1) * (2 * (q - 1) * L) := by
        rw [← Nat.mul_add (q - 1), ← Nat.mul_add (q - 1), ← Nat.mul_add (q - 1), hpoly]
      omega
    exact Nat.le_of_mul_le_mul_left hcancel (by omega : 0 < q - 1)
  -- Bound n * L2.length ≤ M(A) + L * B via summation by parts!
  have hnL2 : n * L2.length ≤ sumTo (fun i => (i + 1) * π i) L + L * B := by
    rw [hL2_len, ← sumTo_mul_left]
    have hle : sumTo (fun u => n * ((rangeSum π 0 L - rangeSum π 0 u + B) / n)) L ≤
        sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u) + B) L :=
      sumTo_le_of_le _ _ L (fun u _ => Nat.mul_div_le _ n)
    have hsplitB : sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u) + B) L =
        sumTo (fun u => rangeSum π 0 L - rangeSum π 0 u) L + L * B := by
      rw [sumTo_add, sumTo_const]
    have hsub : sumTo (fun u => rangeSum π 0 L - rangeSum π 0 u) L + sumTo (rangeSum π 0) L =
        L * rangeSum π 0 L := by
      rw [← sumTo_add]
      have h1 : sumTo (fun u => (rangeSum π 0 L - rangeSum π 0 u) + rangeSum π 0 u) L =
          sumTo (fun _ => rangeSum π 0 L) L := by
        apply sumTo_ext; intro u hu
        have hm := pre_mono π u (L - u)
        have e : u + (L - u) = L := by omega
        rw [e] at hm; omega
      rw [h1, sumTo_const]
    have hMom := sumTo_rangeSum_eq_moment π L
    omega
  have hS_le : distinctSumCount n π ≤ (K + 1) * L + L2.length + D := by
    change U.length ≤ (K + 1) * L + L2.length + D
    rw [hU_split, ← hL1_len]; omega
  have h8L1 : 8 * ((K + 1) * L) = 4 * (q - 1) * (L * L) + 8 * L := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    congr 1
    calc 8 * (K * L) = (4 * 2) * (K * L) := rfl
      _ = 4 * (2 * K) * L := by rw [Nat.mul_assoc 4 2, ← Nat.mul_assoc 2 K L, ← Nat.mul_assoc 4 (2 * K) L]
      _ = 4 * ((q - 1) * L) * L := by rw [hK]
      _ = 4 * (q - 1) * (L * L) := by rw [← Nat.mul_assoc 4 (q - 1) L, Nat.mul_assoc (4 * (q - 1)) L L]
  have h8LD : 8 * ((K + 1) * L + D) ≤ (3 * (q * q) + q - 4) * (L * L) + 4 * (q + 1) * L := by
    have hcoef2 : 4 * (q - 1) + 3 * q * (q - 1) = 3 * (q * q) + q - 4 := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
      have e1 : t + 2 - 1 = t + 1 := by omega
      rw [e1]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have ea : 3 * t * t = 3 * (t * t) := Nat.mul_assoc 3 t t
      omega
    have hcoef1 : 8 + 4 * (q - 1) = 4 * (q + 1) := by omega
    have e2 : 4 * (q - 1) * (L * L) + 3 * q * (q - 1) * (L * L) = (3 * (q * q) + q - 4) * (L * L) := by
      rw [← Nat.add_mul, hcoef2]
    have e1 : 8 * L + 4 * (q - 1) * L = 4 * (q + 1) * L := by
      rw [← Nat.add_mul, hcoef1]
    rw [Nat.mul_add, h8L1]
    omega
  have h8nLD := Nat.mul_le_mul_left n h8LD
  have eLHS : n * (8 * ((K + 1) * L + D)) = 8 * n * ((K + 1) * L + D) := by
    rw [Nat.mul_left_comm n 8, Nat.mul_assoc 8 n]
  have eRHS : n * ((3 * (q * q) + q - 4) * (L * L) + 4 * (q + 1) * L) =
      (3 * (q * q) + q - 4) * (q * (L * (L * L))) + 4 * (q + 1) * (q * (L * L)) := by
    rw [Nat.mul_add]
    congr 1
    · simp only [n]
      rw [Nat.mul_left_comm (q * L) (3 * (q * q) + q - 4) (L * L), Nat.mul_assoc q L (L * L)]
    · simp only [n]
      rw [Nat.mul_left_comm (q * L) (4 * (q + 1)) L, Nat.mul_assoc q L L]
  rw [eLHS, eRHS] at h8nLD
  have h8nS : 8 * n * distinctSumCount n π ≤ 8 * n * ((K + 1) * L + D) + 8 * (n * L2.length) := by
    have hm := Nat.mul_le_mul_left (8 * n) hS_le
    have e : 8 * n * ((K + 1) * L + L2.length + D) = 8 * n * ((K + 1) * L + D) + 8 * (n * L2.length) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; omega
    rw [e] at hm; exact hm
  have h8LB : 8 * (sumTo (fun i => (i + 1) * π i) L + L * B) =
      8 * sumTo (fun i => (i + 1) * π i) L + 8 * L * B := by
    rw [Nat.mul_add, Nat.mul_assoc]
  change 8 * n * distinctSumCount n π ≤ _
  omega

/-- **Theorem 2 (Universal `q`-Colour Bounded-Drift Ceiling — Arbitrary `A`, Every `q ≥ 2`):**
    Scope: `A‖B` mod `q` (arbitrary ordering `A`, neutral-mod-`q` pairs in `B` with drift `B`).
    Plugs Hardy–Littlewood `μ_A ≤ 2/3` into Theorem 1:
    `24 q · S(qL, π) ≤ q(9q² + 3q - 4) L² + q(12q + 24) L + 4 q + 24 B`. -/
theorem q_colour_drift_universal_cap (q L K B : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0)
    (hBdrift : ∀ k, k ≤ K → rangeSum π L (2 * k) ≤ k * (q * L) + B) :
    24 * q * distinctSumCount (q * L) π ≤
      q * (9 * (q * q) + 3 * q - 4) * (L * L) + q * (12 * q + 24) * L + 4 * q + 24 * B := by
  have hFM := q_colour_drift_first_moment_bound q L K B hq hL hK π hp hA hBmid hBmod hBdrift
  have hn_eq : L + 2 * K = q * L := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  have hBne : ∀ i, L ≤ i → i < q * L → π i % q ≠ 0 := by
    intro i hi1 hi2
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hmod := hBmod j hj; have hne := hBmid j hj
      intro h0; apply hne
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod; exact hmod
  have hTA := q_colour_TA_eq q L (by omega) π hp hA hBne
  have hLle : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega)
  have hUp := first_moment_upper_mult_q q L (by omega) π
    (fun i hi => ⟨(hp.1 i (by omega)).1, hA i hi⟩)
    (fun i j hi hj e => hp.2.1 i j (by omega) (by omega) e)
    hTA
  have h3FM := Nat.mul_le_mul_left 3 hFM
  have h4Up := Nat.mul_le_mul_left 4 hUp
  have hmul : L * (24 * q * distinctSumCount (q * L) π) ≤
      L * (q * (9 * (q * q) + 3 * q - 4) * (L * L) + q * (12 * q + 24) * L + 4 * q + 24 * B) := by
    have eL : L * (24 * q * distinctSumCount (q * L) π) =
        3 * (8 * (q * L) * distinctSumCount (q * L) π) := by
      calc L * (24 * q * distinctSumCount (q * L) π)
          = L * ((3 * 8) * q * distinctSumCount (q * L) π) := rfl
        _ = 3 * (L * (8 * q * distinctSumCount (q * L) π)) := by
              rw [Nat.mul_assoc 3 8, Nat.mul_assoc 3 (8 * q), Nat.mul_left_comm L 3]
        _ = 3 * (8 * (q * L) * distinctSumCount (q * L) π) := by
              congr 1
              rw [Nat.mul_left_comm L (8 * q), Nat.mul_left_comm (8 * q) L]
              have : L * (8 * q) = 8 * (q * L) := by
                rw [Nat.mul_comm L (8 * q), Nat.mul_assoc 8 q L]
              rw [← Nat.mul_assoc L (8 * q), this]
    have eR : L * (q * (9 * (q * q) + 3 * q - 4) * (L * L) + q * (12 * q + 24) * L + 4 * q + 24 * B) =
        3 * ((3 * (q * q) + q - 4) * (q * (L * (L * L)))) +
        3 * (4 * (q + 1) * (q * (L * L))) +
        4 * (q * (2 * (L * (L * L)) + 3 * (L * L) + L)) +
        3 * (8 * L * B) := by
      have h1 : L * (q * (9 * (q * q) + 3 * q - 4) * (L * L)) =
          (9 * (q * q) + 3 * q - 4) * (q * (L * (L * L))) := by
        calc L * (q * (9 * (q * q) + 3 * q - 4) * (L * L))
            = q * (9 * (q * q) + 3 * q - 4) * (L * (L * L)) := by
                rw [Nat.mul_left_comm L (q * (9 * (q * q) + 3 * q - 4)) (L * L)]
          _ = ((9 * (q * q) + 3 * q - 4) * q) * (L * (L * L)) := by
                rw [Nat.mul_comm q (9 * (q * q) + 3 * q - 4)]
          _ = (9 * (q * q) + 3 * q - 4) * (q * (L * (L * L))) := Nat.mul_assoc _ _ _
      have h2 : L * (q * (12 * q + 24) * L) = (12 * q + 24) * (q * (L * L)) := by
        rw [Nat.mul_comm L (q * (12 * q + 24) * L), Nat.mul_assoc (q * (12 * q + 24)) L L,
            Nat.mul_comm q (12 * q + 24), Nat.mul_assoc (12 * q + 24) q (L * L)]
      have h3 : L * (4 * q) = 4 * (q * L) := by
        rw [Nat.mul_comm L (4 * q), Nat.mul_assoc 4 q L]
      have h4 : L * (24 * B) = 3 * (8 * L * B) := by
        calc L * (24 * B) = L * ((3 * 8) * B) := rfl
          _ = 3 * (8 * L * B) := by
                rw [Nat.mul_assoc 3 8 B, Nat.mul_left_comm L 3, Nat.mul_left_comm L 8 B, Nat.mul_assoc 8 L B]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, h1, h2, h3, h4]
      have a1 : 3 * ((3 * (q * q) + q - 4) * (q * (L * (L * L)))) =
          (3 * (3 * (q * q) + q - 4)) * (q * (L * (L * L))) := (Nat.mul_assoc _ _ _).symm
      have a2 : 3 * (4 * (q + 1) * (q * (L * L))) = (12 * (q + 1)) * (q * (L * L)) := by
        rw [← Nat.mul_assoc 3 (4 * (q + 1)), ← Nat.mul_assoc 3 4]
      have a3 : 4 * (q * (2 * (L * (L * L)) + 3 * (L * L) + L)) =
          8 * (q * (L * (L * L))) + 12 * (q * (L * L)) + 4 * (q * L) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have b1 : 4 * (q * (2 * (L * (L * L)))) = 8 * (q * (L * (L * L))) := by
          rw [Nat.mul_left_comm q 2, ← Nat.mul_assoc 4 2]
        have b2 : 4 * (q * (3 * (L * L))) = 12 * (q * (L * L)) := by
          rw [Nat.mul_left_comm q 3, ← Nat.mul_assoc 4 3]
        rw [b1, b2]
      rw [a1, a2, a3]
      have c3 : 3 * (3 * (q * q) + q - 4) + 8 = 9 * (q * q) + 3 * q - 4 := by
        have hqq : 4 ≤ 3 * (q * q) + q := by
          have : 4 ≤ q * q := Nat.mul_le_mul hq hq; omega
        omega
      have c2 : 12 * (q + 1) + 12 = 12 * q + 24 := by omega
      have m3 : (3 * (3 * (q * q) + q - 4)) * (q * (L * (L * L))) + 8 * (q * (L * (L * L))) =
          (9 * (q * q) + 3 * q - 4) * (q * (L * (L * L))) := by
        rw [← Nat.add_mul, c3]
      have m2 : (12 * (q + 1)) * (q * (L * L)) + 12 * (q * (L * L)) =
          (12 * q + 24) * (q * (L * L)) := by
        rw [← Nat.add_mul, c2]
      omega
    have e3M : 3 * (8 * sumTo (fun i => (i + 1) * π i) L) =
        4 * (6 * sumTo (fun i => (i + 1) * π i) L) := by
      rw [← Nat.mul_assoc 3 8, ← Nat.mul_assoc 4 6]
    simp only [Nat.mul_add] at h3FM
    rw [eL, eR]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < L)

/-- **Theorem 3 (Universal `q`-Colour Reversed-Chirality Bounded-Drift Ceiling for `B‖A`):**
    Scope: `B‖A` mod `q` (moving block `B` first with lower prefix drift `k * (q*L) ≤ rangeSum π 0 (2*k) + B`,
    keeping block `A` second in arbitrary order):
    `8(qL) · S(qL, π) + 8 M(A) ≤ (3q² + q) qL³ + 4(q + 3) qL² + 4 qL + 8 L B`. -/
theorem q_colour_drift_reversed_chirality_bound (q L K B : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hBmid : ∀ j, j < K → π (2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (2 * j) + π (2 * j + 1)) % q = 0)
    (hBdrift : ∀ k, k ≤ K → k * (q * L) ≤ rangeSum π 0 (2 * k) + B)
    (hA : ∀ i, i < L → π (2 * K + i) % q = 0) :
    8 * (q * L) * distinctSumCount (q * L) π +
      8 * sumTo (fun i => (i + 1) * π (2 * K + i)) L ≤
      (3 * (q * q) + q) * (q * (L * (L * L))) +
      4 * (q + 3) * (q * (L * L)) +
      4 * (q * L) + 8 * L * B := by
  have hn_eq : 2 * K + L = q * L := by
    have e : (q - 1) * L + L = q * L := by
      have : q - 1 + 1 = q := by omega
      calc (q - 1) * L + L = (q - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = (q - 1 + 1) * L := (Nat.add_mul _ _ _).symm
        _ = q * L := by rw [this]
    omega
  let π' := revPerm (q * L) π
  rw [(distinctSumCount_rev (q * L) π).symm]
  have hp' : IsPerm (q * L) π' := isPerm_rev (q * L) π hp
  have hA' : ∀ i, i < L → π' i % q = 0 := by
    intro i hi
    have e : q * L - 1 - i = 2 * K + (L - 1 - i) := by omega
    simp only [π', revPerm, e]
    exact hA (L - 1 - i) (by omega)
  have hBmod' : ∀ j, j < K → (π' (L + 2 * j) + π' (L + 2 * j + 1)) % q = 0 := by
    intro j hj
    have e1 : q * L - 1 - (L + 2 * j) = 2 * (K - 1 - j) + 1 := by omega
    have e2 : q * L - 1 - (L + 2 * j + 1) = 2 * (K - 1 - j) := by omega
    simp only [π', revPerm, e1, e2]
    rw [Nat.add_comm]
    exact hBmod (K - 1 - j) (by omega)
  have hBmid' : ∀ j, j < K → π' (L + 2 * j) % q ≠ 0 := by
    intro j hj
    have e1 : q * L - 1 - (L + 2 * j) = 2 * (K - 1 - j) + 1 := by omega
    simp only [π', revPerm, e1]
    have hmod := hBmod (K - 1 - j) (by omega)
    have hne := hBmid (K - 1 - j) (by omega)
    intro h0; apply hne
    rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod; exact hmod
  have hBne' : ∀ i, L ≤ i → i < q * L → π' i % q ≠ 0 := by
    intro i hi1 hi2
    let j := (i - L) / 2
    have hj : j < K := by omega
    by_cases hpar : (i - L) % 2 = 0
    · have ei : i = L + 2 * j := by omega
      rw [ei]; exact hBmid' j hj
    · have ei : i = L + 2 * j + 1 := by omega
      rw [ei]
      have hmod := hBmod' j hj; have hne := hBmid' j hj
      intro h0; apply hne
      rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod] at hmod; exact hmod
  have hTB' : rangeSum π' L (2 * K) = K * (q * L) := q_colour_TB_eq q L K hq hK π' hp' hA' hBne'
  -- Reversing lower drift on B gives upper drift on rev(B):
  have hBdrift' : ∀ k, k ≤ K → rangeSum π' L (2 * k) ≤ k * (q * L) + B := by
    intro k hk
    have hrev : rangeSum π' L (2 * k) = rangeSum π (2 * (K - k)) (2 * k) := by
      have hr := rangeSum_rev π (q * L) L (2 * k) (by omega)
      have e : q * L - L - 2 * k = 2 * (K - k) := by omega
      rw [e] at hr; exact hr
    have hrevFull : rangeSum π' L (2 * K) = rangeSum π 0 (2 * K) := by
      have hr := rangeSum_rev π (q * L) L (2 * K) (by omega)
      have e : q * L - L - 2 * K = 0 := by omega
      rw [e] at hr; exact hr
    have hadd := rangeSum_add π 0 (2 * (K - k)) (2 * k)
    have e2K : 2 * (K - k) + 2 * k = 2 * K := by omega
    simp only [Nat.zero_add, e2K] at hadd
    have hlow := hBdrift (K - k) (by omega)
    have eK : (K - k) * (q * L) + k * (q * L) = K * (q * L) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hFM := q_colour_drift_first_moment_bound q L K B hq hL hK π' hp' hA' hBmid' hBmod' hBdrift'
  let A := fun i => π (2 * K + i)
  have hM_eq : sumTo (fun i => (i + 1) * π' i) L =
      sumTo (fun i => (i + 1) * revPerm L A i) L := by
    apply sumTo_ext; intro i hi
    have e : q * L - 1 - i = 2 * K + (L - 1 - i) := by omega
    simp only [π', A, revPerm, e]
  have hDual := rev_moment_duality A L
  have hTA' := q_colour_TA_eq q L (by omega) π' hp' hA' hBne'
  have hTA_A : 2 * rangeSum A 0 L = q * (L * (L + 1)) := by
    have hrev : rangeSum A 0 L = rangeSum π' 0 L := by
      rw [← rangeSum_rev_full A L]
      have hgen : ∀ u, u ≤ L → rangeSum (revPerm L A) 0 u = rangeSum π' 0 u := by
        intro u hu
        induction u with
        | zero => simp [rangeSum]
        | succ u ih =>
          simp only [rangeSum, ih (by omega), A, π', revPerm]
          congr 1; congr 1; omega
      exact hgen L (by omega)
    rw [hrev]; exact hTA'
  have h8Dual : 8 * sumTo (fun i => (i + 1) * A i) L + 8 * sumTo (fun i => (i + 1) * π' i) L =
      4 * (q * (L * (L * L))) + 8 * (q * (L * L)) + 4 * (q * L) := by
    rw [hM_eq, ← Nat.mul_add, hDual]
    have e1 : 8 * ((L + 1) * rangeSum A 0 L) = 4 * ((L + 1) * (2 * rangeSum A 0 L)) := by
      rw [Nat.mul_left_comm (L + 1) 2, ← Nat.mul_assoc 4 2]
    rw [e1, hTA_A]
    have e2 : (L + 1) * (q * (L * (L + 1))) = q * (L * (L * L) + 2 * (L * L) + L) := by
      rw [Nat.mul_left_comm (L + 1) q]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have b1 : L * L * L = L * (L * L) := Nat.mul_assoc L L L
      omega
    rw [e2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have b2 : 4 * (q * (2 * (L * L))) = 8 * (q * (L * L)) := by
      rw [Nat.mul_left_comm q 2, ← Nat.mul_assoc 4 2]
    rw [b2]
  have hcoef3 : (3 * (q * q) + q - 4) + 4 = 3 * (q * q) + q := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq; omega
  have hsum3 : (3 * (q * q) + q - 4) * (q * (L * (L * L))) + 4 * (q * (L * (L * L))) =
      (3 * (q * q) + q) * (q * (L * (L * L))) := by
    rw [← Nat.add_mul, hcoef3]
  have hsum2 : 4 * (q + 1) * (q * (L * L)) + 8 * (q * (L * L)) = 4 * (q + 3) * (q * (L * L)) := by
    rw [← Nat.add_mul]; congr 1
  change 8 * (q * L) * distinctSumCount (q * L) π' + 8 * sumTo (fun i => (i + 1) * A i) L ≤ _
  omega

/-- **Theorem 4 (General `q`-Colour Macroscopic `Θ(n²)` `B`-Curvature Theorem):**
    Scope: `A‖B` mod `q` (`q ≥ 2`, neutral-mod-`q` pairs in `B`, NO drift hypothesis on `B`).
    Beating `(3q + 1)/(8q) - (1 - μ_A)/(2q²) + O(1/n)` by `(a/b) n²` forces an even index `k ≤ K`
    inside `B` with macroscopic positive prefix curvature `P_B(2k) - k·n ≥ q · (a/b) · n²`. -/
theorem q_colour_escape_forces_macro_B_curvature (q L K a b : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (_hb : 1 ≤ b) (hK : 2 * K = (q - 1) * L) (π : Nat → Nat)
    (hp : IsPerm (q * L) π)
    (hA : ∀ i, i < L → π i % q = 0)
    (hBmid : ∀ j, j < K → π (L + 2 * j) % q ≠ 0)
    (hBmod : ∀ j, j < K → (π (L + 2 * j) + π (L + 2 * j + 1)) % q = 0)
    (hesc : b * (8 * (q * L) * distinctSumCount (q * L) π) ≥
      b * ((3 * (q * q) + q - 4) * (q * (L * (L * L))) +
           4 * (q + 1) * (q * (L * L)) +
           8 * sumTo (fun i => (i + 1) * π i) L) +
      8 * a * ((q * L) * ((q * L) * (q * L)))) :
    ∃ k, k ≤ K ∧ b * rangeSum π L (2 * k) ≥ b * (k * (q * L)) + a * q * ((q * L) * (q * L)) := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, by omega, by simp [rangeSum]⟩
  · let B := maxDrift π L (q * L) K
    have hdrift : ∀ k, k ≤ K → rangeSum π L (2 * k) ≤ k * (q * L) + B :=
      le_add_maxDrift π L (q * L) K
    have hFM := q_colour_drift_first_moment_bound q L K B hq hL hK π hp hA hBmid hBmod hdrift
    have hbFM := Nat.mul_le_mul_left b hFM
    rw [Nat.mul_add b _ (8 * L * B)] at hbFM
    have h8LB : 8 * a * ((q * L) * ((q * L) * (q * L))) ≤ b * (8 * L * B) := by omega
    have eL : 8 * a * ((q * L) * ((q * L) * (q * L))) =
        (8 * L) * (a * q * ((q * L) * (q * L))) := by
      calc 8 * a * ((q * L) * ((q * L) * (q * L)))
          = 8 * a * (q * (L * ((q * L) * (q * L)))) := by rw [Nat.mul_assoc q L]
        _ = 8 * (a * q * (L * ((q * L) * (q * L)))) := by rw [Nat.mul_assoc 8 a, Nat.mul_assoc a q]
        _ = 8 * (L * (a * q * ((q * L) * (q * L)))) := by
              congr 1; rw [Nat.mul_left_comm (a * q) L]
        _ = (8 * L) * (a * q * ((q * L) * (q * L))) := (Nat.mul_assoc 8 L _).symm
    have eR : b * (8 * L * B) = (8 * L) * (b * B) := by
      rw [Nat.mul_left_comm b (8 * L) B]
    rw [eL, eR] at h8LB
    have hbB : a * q * ((q * L) * (q * L)) ≤ b * B :=
      Nat.le_of_mul_le_mul_left h8LB (by omega : 0 < 8 * L)
    obtain ⟨k, hkK, hkeq⟩ := exists_eq_maxDrift π L (q * L) K
    have hpos_rhs : 1 ≤ a * q * ((q * L) * (q * L)) := by
      have ha1 : 1 ≤ a := by omega
      have hqL1 : 1 ≤ q * L := Nat.mul_pos (by omega) hL
      exact Nat.mul_pos (Nat.mul_pos ha1 (by omega)) (Nat.mul_pos hqL1 hqL1)
    have hB_pos : 1 ≤ B := by
      by_cases hB0 : B = 0
      · rw [hB0, Nat.mul_zero] at hbB; omega
      · omega
    have hgt_sub : k * (q * L) < rangeSum π L (2 * k) := by
      change rangeSum π L (2 * k) - k * (q * L) = B at hkeq
      omega
    refine ⟨k, hkK, ?_⟩
    have hexact : rangeSum π L (2 * k) = k * (q * L) + B := by
      change rangeSum π L (2 * k) - k * (q * L) = B at hkeq
      omega
    rw [hexact, Nat.mul_add]
    omega

/-! ## 3. Scope `E‖O` Bounded-Drift Ceilings (`q = 2`, ZERO Pair/Mod Hypotheses on `O`) -/

/-- **Theorem 5 (Scope `E‖O` First-Moment + Bounded-Drift Ceiling):**
    Scope: `E‖O` (`IsPerm (4*h) π`, `heven`, `hodd`) with one-sided drift parameter `B`
    (`∀ k ≤ h, rangeSum π (2*h) (2*k) ≤ k * (4*h) + B`).
    Zero constant-pair-sum hypothesis on `O`:
    `4h · S(4h, π) ≤ 20h³ + 12h² + M(E) + 2h · B` (`S/n² ≤ 5/16 + μ_E/8 + 3/(4n) + B/(2n²)`). -/
theorem eo_drift_first_moment_bound (h B : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hOdrift : ∀ k, k ≤ h → rangeSum π (2 * h) (2 * k) ≤ k * (4 * h) + B) :
    4 * h * distinctSumCount (4 * h) π ≤
      20 * (h * (h * h)) + 12 * (h * h) + sumTo (fun i => (i + 1) * π i) (2 * h) + 2 * h * B := by
  have hBmid : ∀ j, j < h → π (2 * h + 2 * j) % 2 ≠ 0 := by
    intro j hj; have := hodd (2 * h + 2 * j) (by omega) (by omega); omega
  have hBmod : ∀ j, j < h → (π (2 * h + 2 * j) + π (2 * h + 2 * j + 1)) % 2 = 0 := by
    intro j hj
    have h1 := hodd (2 * h + 2 * j) (by omega) (by omega)
    have h2 := hodd (2 * h + 2 * j + 1) (by omega) (by omega)
    omega
  have h4h : 2 * (2 * h) = 4 * h := by omega
  have hFM := q_colour_drift_first_moment_bound 2 (2 * h) h B (by omega) (by omega) (by omega) π
    (by rw [h4h]; exact hp) heven hBmid hBmod (by rw [h4h]; exact hOdrift)
  rw [h4h] at hFM
  have eL : 8 * (4 * h) * distinctSumCount (4 * h) π = 8 * (4 * h * distinctSumCount (4 * h) π) := by
    rw [Nat.mul_assoc]
  have e1 : (3 * (2 * 2) + 2 - 4) * (2 * (2 * h * (2 * h * (2 * h)))) =
      8 * (20 * (h * (h * h))) := by
    have a1 : 2 * h * (2 * h * (2 * h)) = 8 * (h * (h * h)) := by
      calc 2 * h * (2 * h * (2 * h))
          = 2 * h * (4 * (h * h)) := by
              congr 1; rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc 2 2]
        _ = 8 * (h * (h * h)) := by
              rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 4 (h * h), ← Nat.mul_assoc 2 4]
    rw [a1]
    have c1 : 3 * (2 * 2) + 2 - 4 = 10 := by omega
    rw [c1]
    calc 10 * (2 * (8 * (h * (h * h)))) = (10 * 2 * 8) * (h * (h * h)) := by
            simp only [Nat.mul_assoc]
      _ = (8 * 20) * (h * (h * h)) := rfl
      _ = 8 * (20 * (h * (h * h))) := Nat.mul_assoc 8 20 _
  have e2 : 4 * (2 + 1) * (2 * (2 * h * (2 * h))) = 8 * (12 * (h * h)) := by
    have a2 : 2 * h * (2 * h) = 4 * (h * h) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc 2 2]
    rw [a2]
    calc 4 * (2 + 1) * (2 * (4 * (h * h))) = (4 * 3 * 2 * 4) * (h * h) := by
            simp only [Nat.mul_assoc]
      _ = (8 * 12) * (h * h) := rfl
      _ = 8 * (12 * (h * h)) := Nat.mul_assoc 8 12 _
  have e3 : 8 * (2 * h) * B = 8 * (2 * h * B) := Nat.mul_assoc 8 (2 * h) B
  rw [eL, e1, e2, e3] at hFM
  omega

/-- **Theorem 6 (Scope `E‖O` Universal `19/48` Bounded-Drift Ceiling — Arbitrary `E`):**
    Scope: `E‖O` with drift `B` on `O` (`∀ k ≤ h, P_O(2k) ≤ k·(4h) + B`), arbitrary even block `E`:
    `48 · S(4h, π) ≤ 19(4h)² + 48(4h) + 8 + 24 B`. -/
theorem eo_drift_19_48 (h B : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hOdrift : ∀ k, k ≤ h → rangeSum π (2 * h) (2 * k) ≤ k * (4 * h) + B) :
    48 * distinctSumCount (4 * h) π ≤ 19 * (4 * h) * (4 * h) + 48 * (4 * h) + 8 + 24 * B := by
  have hBmid : ∀ j, j < h → π (2 * h + 2 * j) % 2 ≠ 0 := by
    intro j hj; have := hodd (2 * h + 2 * j) (by omega) (by omega); omega
  have hBmod : ∀ j, j < h → (π (2 * h + 2 * j) + π (2 * h + 2 * j + 1)) % 2 = 0 := by
    intro j hj
    have h1 := hodd (2 * h + 2 * j) (by omega) (by omega)
    have h2 := hodd (2 * h + 2 * j + 1) (by omega) (by omega)
    omega
  have h4h : 2 * (2 * h) = 4 * h := by omega
  have hU := q_colour_drift_universal_cap 2 (2 * h) h B (by omega) (by omega) (by omega) π
    (by rw [h4h]; exact hp) heven hBmid hBmod (by rw [h4h]; exact hOdrift)
  rw [h4h] at hU
  have e1 : 2 * (9 * (2 * 2) + 3 * 2 - 4) * (2 * h * (2 * h)) = 19 * (4 * h) * (4 * h) := by
    have c1 : 9 * (2 * 2) + 3 * 2 - 4 = 38 := by omega
    rw [c1]
    have a1 : 2 * h * (2 * h) = 4 * (h * h) := by
      rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc 2 2]
    have a2 : 19 * (4 * h) * (4 * h) = 304 * (h * h) := by
      calc 19 * (4 * h) * (4 * h) = 19 * (4 * h * (4 * h)) := Nat.mul_assoc 19 (4 * h) (4 * h)
        _ = 19 * (16 * (h * h)) := by
              congr 1; rw [Nat.mul_assoc 4 h, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc 4 4]
        _ = 304 * (h * h) := (Nat.mul_assoc 19 16 (h * h)).symm
    rw [a1, a2]
    calc 2 * 38 * (4 * (h * h)) = (2 * 38 * 4) * (h * h) := (Nat.mul_assoc (2 * 38) 4 (h * h)).symm
      _ = 304 * (h * h) := rfl
  have e2 : 2 * (12 * 2 + 24) * (2 * h) = 48 * (4 * h) := by omega
  rw [e1, e2] at hU
  exact hU

/-- **Theorem 7 (Scope `E‖O` Flat-`E` + Bounded-Drift `O` Ceiling `≤ 3/8`):**
    Scope: `E‖O` with flat even pairs `π(2j) + π(2j+1) = 4h + 2` and drift `B` on `O`:
    `8 · S(4h, π) ≤ 3(4h)² + 9(4h) + 4 + 4 B`. -/
theorem eo_drift_one_step_3_8 (h B : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairE : ∀ j, j < h → π (2 * j) + π (2 * j + 1) = 4 * h + 2)
    (hOdrift : ∀ k, k ≤ h → rangeSum π (2 * h) (2 * k) ≤ k * (4 * h) + B) :
    8 * distinctSumCount (4 * h) π ≤ 3 * (4 * h) * (4 * h) + 9 * (4 * h) + 4 + 4 * B := by
  have hFM := eo_drift_first_moment_bound h B hh π hp heven hodd hOdrift
  have hME := sumTo_moment_pairs_le π 0 h (4 * h + 2) (by
    intro j hj; simpa using hpairE j hj)
  simp only [Nat.zero_add, Nat.mul_zero] at hME
  have hME_exp : h * (h + 1) * (4 * h + 2) = 4 * (h * (h * h)) + 6 * (h * h) + 2 * h := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have a1 : h * h * (4 * h) = 4 * (h * (h * h)) := by
      rw [Nat.mul_comm (h * h) (4 * h), Nat.mul_assoc 4 h (h * h)]
    have a2 : h * h * 2 = 2 * (h * h) := Nat.mul_comm (h * h) 2
    have a3 : h * (4 * h) = 4 * (h * h) := by rw [Nat.mul_left_comm h 4 h]
    have a4 : h * 2 = 2 * h := Nat.mul_comm h 2
    omega
  rw [hME_exp] at hME
  have hmul : h * (8 * distinctSumCount (4 * h) π) ≤
      h * (3 * (4 * h) * (4 * h) + 9 * (4 * h) + 4 + 4 * B) := by
    have eL : h * (8 * distinctSumCount (4 * h) π) = 2 * (4 * h * distinctSumCount (4 * h) π) := by
      calc h * (8 * distinctSumCount (4 * h) π) = (8 * h) * distinctSumCount (4 * h) π := by
              rw [Nat.mul_left_comm h 8, ← Nat.mul_assoc 8 h]
        _ = 2 * (4 * h * distinctSumCount (4 * h) π) := by
              rw [← Nat.mul_assoc 2 (4 * h), show 2 * (4 * h) = 8 * h from by omega]
    have eR : h * (3 * (4 * h) * (4 * h) + 9 * (4 * h) + 4 + 4 * B) =
        48 * (h * (h * h)) + 36 * (h * h) + 4 * h + 4 * h * B := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : h * (3 * (4 * h) * (4 * h)) = 48 * (h * (h * h)) := by
        have : 3 * (4 * h) * (4 * h) = 48 * (h * h) := by
          calc 3 * (4 * h) * (4 * h) = 3 * (4 * h * (4 * h)) := Nat.mul_assoc 3 (4 * h) (4 * h)
            _ = 3 * (16 * (h * h)) := by
                  congr 1; rw [Nat.mul_assoc 4 h, Nat.mul_left_comm h 4 h, ← Nat.mul_assoc 4 4]
            _ = 48 * (h * h) := (Nat.mul_assoc 3 16 (h * h)).symm
        rw [this, Nat.mul_left_comm h 48 (h * h)]
      have a2 : h * (9 * (4 * h)) = 36 * (h * h) := by
        rw [show 9 * (4 * h) = 36 * h from by omega, Nat.mul_left_comm h 36 h]
      have a3 : h * 4 = 4 * h := Nat.mul_comm h 4
      have a4 : h * (4 * B) = 4 * h * B := by rw [Nat.mul_left_comm h 4 B, ← Nat.mul_assoc 4 h B]
      rw [a1, a2, a3, a4]
    have e2B : 2 * (2 * h * B) = 4 * h * B := by
      rw [← Nat.mul_assoc 2 (2 * h) B, show 2 * (2 * h) = 4 * h from by omega]
    rw [eL, eR]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < h)

/-- **Theorem 8 (Scope `E‖O` 2-Step `E` + Bounded-Drift `O` Ceiling `≤ 25/64`):**
    Scope: `E‖O` (`n = 8q`) with 2-step even pairs (`4q + 2` on first `q` pairs, `12q + 2` on
    second `q` pairs) and drift `B` on `O`:
    `64 · S(8q, π) ≤ 25(8q)² + 72(8q) + 32 + 32 B`. -/
theorem eo_drift_two_step_25_64 (q B : Nat) (hq : 1 ≤ q) (π : Nat → Nat)
    (hp : IsPerm (8 * q) π)
    (heven : ∀ i, i < 4 * q → π i % 2 = 0)
    (hodd : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 1)
    (hpairE1 : ∀ j, j < q → π (2 * j) + π (2 * j + 1) = 4 * q + 2)
    (hpairE2 : ∀ j, j < q → π (2 * q + 2 * j) + π (2 * q + 2 * j + 1) = 12 * q + 2)
    (hOdrift : ∀ k, k ≤ 2 * q → rangeSum π (4 * q) (2 * k) ≤ k * (8 * q) + B) :
    64 * distinctSumCount (8 * q) π ≤ 25 * (8 * q) * (8 * q) + 72 * (8 * q) + 32 + 32 * B := by
  have e8 : 4 * (2 * q) = 8 * q := by omega
  have e4 : 2 * (2 * q) = 4 * q := by omega
  have hFM := eo_drift_first_moment_bound (2 * q) B (by omega) π
    (by rw [e8]; exact hp) (by rw [e4]; exact heven)
    (by rw [e4, e8]; exact hodd) (by rw [e4, e8]; exact hOdrift)
  rw [e8, e4] at hFM
  have hME_split : sumTo (fun i => (i + 1) * π i) (4 * q) =
      sumTo (fun i => (i + 1) * π i) (2 * q) +
      sumTo (fun i => (2 * q + i + 1) * π (2 * q + i)) (2 * q) := by
    have hsp := sumTo_split (fun i => (i + 1) * π i) (2 * q) (2 * q)
    rw [show 2 * q + 2 * q = 4 * q from by omega] at hsp
    exact hsp
  have hM1 := sumTo_moment_pairs_le π 0 q (4 * q + 2) (by
    intro j hj; simpa using hpairE1 j hj)
  simp only [Nat.zero_add, Nat.mul_zero] at hM1
  have hM2 := sumTo_moment_pairs_le π (2 * q) q (12 * q + 2) hpairE2
  have hME_le : sumTo (fun i => (i + 1) * π i) (4 * q) ≤
      40 * (q * (q * q)) + 24 * (q * q) + 4 * q := by
    have p1 : q * (q + 1) * (4 * q + 2) = 4 * (q * (q * q)) + 6 * (q * q) + 2 * q := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have a1 : q * q * (4 * q) = 4 * (q * (q * q)) := by
        rw [Nat.mul_comm (q * q) (4 * q), Nat.mul_assoc 4 q (q * q)]
      have a2 : q * q * 2 = 2 * (q * q) := Nat.mul_comm (q * q) 2
      have a3 : q * (4 * q) = 4 * (q * q) := by rw [Nat.mul_left_comm q 4 q]
      have a4 : q * 2 = 2 * q := Nat.mul_comm q 2
      omega
    have p2 : (q * (2 * q) + q * (q + 1)) * (12 * q + 2) =
        36 * (q * (q * q)) + 18 * (q * q) + 2 * q := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      have a1 : q * (2 * q) * (12 * q) = 24 * (q * (q * q)) := by
        have b : q * (2 * q) = 2 * (q * q) := Nat.mul_left_comm q 2 q
        rw [b, Nat.mul_comm (2 * (q * q)) (12 * q), Nat.mul_assoc 12 q,
            Nat.mul_left_comm q 2 (q * q), ← Nat.mul_assoc 12 2]
      have a2 : q * (2 * q) * 2 = 4 * (q * q) := by
        have b : q * (2 * q) = 2 * (q * q) := Nat.mul_left_comm q 2 q
        rw [b, Nat.mul_comm (2 * (q * q)) 2, ← Nat.mul_assoc 2 2]
      have a3 : q * q * (12 * q) = 12 * (q * (q * q)) := by
        rw [Nat.mul_comm (q * q) (12 * q), Nat.mul_assoc 12 q (q * q)]
      have a4 : q * q * 2 = 2 * (q * q) := Nat.mul_comm (q * q) 2
      have a5 : q * (12 * q) = 12 * (q * q) := by rw [Nat.mul_left_comm q 12 q]
      have a6 : q * 2 = 2 * q := Nat.mul_comm q 2
      omega
    rw [p1] at hM1; rw [p2] at hM2
    rw [hME_split]
    omega
  have hFM_q : 8 * q * distinctSumCount (8 * q) π ≤
      200 * (q * (q * q)) + 72 * (q * q) + 4 * q + 4 * q * B := by
    have a1 : 20 * (2 * q * (2 * q * (2 * q))) = 160 * (q * (q * q)) := by
      have b1 : 2 * q * (2 * q * (2 * q)) = 8 * (q * (q * q)) := by
        calc 2 * q * (2 * q * (2 * q)) = 2 * q * (4 * (q * q)) := by
                congr 1; rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
          _ = 8 * (q * (q * q)) := by
                rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 4 (q * q), ← Nat.mul_assoc 2 4]
      rw [b1, ← Nat.mul_assoc 20 8]
    have a2 : 12 * (2 * q * (2 * q)) = 48 * (q * q) := by
      have b2 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
      rw [b2, ← Nat.mul_assoc 12 4]
    rw [a1, a2] at hFM
    omega
  have hmul : q * (64 * distinctSumCount (8 * q) π) ≤
      q * (25 * (8 * q) * (8 * q) + 72 * (8 * q) + 32 + 32 * B) := by
    have eL : q * (64 * distinctSumCount (8 * q) π) = 8 * (8 * q * distinctSumCount (8 * q) π) := by
      calc q * (64 * distinctSumCount (8 * q) π) = (64 * q) * distinctSumCount (8 * q) π := by
              rw [Nat.mul_left_comm q 64, ← Nat.mul_assoc 64 q]
        _ = 8 * (8 * q * distinctSumCount (8 * q) π) := by
              rw [← Nat.mul_assoc 8 (8 * q), show 8 * (8 * q) = 64 * q from by omega]
    have eR : q * (25 * (8 * q) * (8 * q) + 72 * (8 * q) + 32 + 32 * B) =
        1600 * (q * (q * q)) + 576 * (q * q) + 32 * q + 32 * q * B := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : q * (25 * (8 * q) * (8 * q)) = 1600 * (q * (q * q)) := by
        have : 25 * (8 * q) * (8 * q) = 1600 * (q * q) := by
          calc 25 * (8 * q) * (8 * q) = 25 * (8 * q * (8 * q)) := Nat.mul_assoc 25 (8 * q) (8 * q)
            _ = 25 * (64 * (q * q)) := by
                  congr 1; rw [Nat.mul_assoc 8 q, Nat.mul_left_comm q 8 q, ← Nat.mul_assoc 8 8]
            _ = 1600 * (q * q) := (Nat.mul_assoc 25 64 (q * q)).symm
        rw [this, Nat.mul_left_comm q 1600 (q * q)]
      have a2 : q * (72 * (8 * q)) = 576 * (q * q) := by
        rw [show 72 * (8 * q) = 576 * q from by omega, Nat.mul_left_comm q 576 q]
      have a3 : q * 32 = 32 * q := Nat.mul_comm q 32
      have a4 : q * (32 * B) = 32 * q * B := by rw [Nat.mul_left_comm q 32 B, ← Nat.mul_assoc 32 q B]
      rw [a1, a2, a3, a4]
    have a5 : 8 * (4 * q * B) = 32 * q * B := by
      rw [← Nat.mul_assoc 8 (4 * q) B, show 8 * (4 * q) = 32 * q from by omega]
    rw [eL, eR]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q)

/-! ## 4. Closing `4717` Under `3/8` & All Flat `2r`-Tuple Odd Blocks -/

/-- **Theorem 9 (Direct `4717` Ceiling — Alternating Odd Pairs `(n - δ, n + δ)` + Flat `E`):**
    Scope: `E‖O` (stored `O‖E` order, `n = 8q`).
    For ANY `O‖E` permutation of `{1, …, 8q}` where every consecutive odd 4-tuple splits into
    alternating pairs `(8q - δ, 8q + δ)` or `(8q + δ, 8q - δ)` (`δ ≤ 8q`) and every even pair sums
    to `8q + 2`:
    `8 · S(8q, π) ≤ 3(8q)² + 9(8q) + 4 + 4 δ`.
    At `δ = 4` (`q = 2m`, `n = 16m`), **`4717` satisfies `8 · S ≤ 3n² + 9n + 20`** (`≤ 3/8 + O(1/n)`),
    closing the exact scope gap recorded in `SCOPES.md` §3. -/
theorem oe_alt_odd_pairs_flat_e_3_8 (q δ : Nat) (hq : 1 ≤ q) (hδ : δ ≤ 8 * q) (π : Nat → Nat)
    (hp : IsPerm (8 * q) π)
    (hodd : ∀ i, i < 4 * q → π i % 2 = 1)
    (heven : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 0)
    (hOalt : ∀ j, j < q →
      (π (4 * j) + π (4 * j + 1) = 8 * q - δ ∧ π (4 * j + 2) + π (4 * j + 3) = 8 * q + δ) ∨
      (π (4 * j) + π (4 * j + 1) = 8 * q + δ ∧ π (4 * j + 2) + π (4 * j + 3) = 8 * q - δ))
    (hpairE : ∀ j, j < 2 * q → π (4 * q + 2 * j) + π (4 * q + 2 * j + 1) = 8 * q + 2) :
    8 * distinctSumCount (8 * q) π ≤ 3 * (8 * q) * (8 * q) + 9 * (8 * q) + 4 + 4 * δ := by
  let π' := revPerm (8 * q) π
  rw [(distinctSumCount_rev (8 * q) π).symm]
  have hp' : IsPerm (8 * q) π' := isPerm_rev (8 * q) π hp
  have heven' : ∀ i, i < 4 * q → π' i % 2 = 0 := by
    intro i hi
    simp only [π', revPerm]
    exact heven (8 * q - 1 - i) (by omega) (by omega)
  have hodd' : ∀ i, 4 * q ≤ i → i < 8 * q → π' i % 2 = 1 := by
    intro i hi1 hi2
    simp only [π', revPerm]
    exact hodd (8 * q - 1 - i) (by omega)
  have hpairE' : ∀ j, j < 2 * q → π' (2 * j) + π' (2 * j + 1) = 8 * q + 2 := by
    intro j hj
    have h1 := hpairE (2 * q - 1 - j) (by omega)
    have e1 : 8 * q - 1 - (2 * j) = 4 * q + 2 * (2 * q - 1 - j) + 1 := by omega
    have e2 : 8 * q - 1 - (2 * j + 1) = 4 * q + 2 * (2 * q - 1 - j) := by omega
    simp only [π', revPerm, e1, e2]
    omega
  have hOquad : ∀ j, j ≤ q → rangeSum π 0 (4 * j) = (2 * j) * (8 * q) := by
    intro j hj
    induction j with
    | zero => simp [rangeSum]
    | succ j ih =>
      have e4 : 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 := by omega
      rw [e4]
      simp only [rangeSum, Nat.zero_add]
      have ha := hOalt j (by omega)
      have e2 : 2 * (j + 1) * (8 * q) = 2 * j * (8 * q) + (8 * q + 8 * q) := by
        rw [show 2 * (j + 1) = 2 * j + 2 from by omega, Nat.add_mul,
            show 2 * (8 * q) = 8 * q + 8 * q from by omega]
      rw [ih (by omega), e2]
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hOlow : ∀ k, k ≤ 2 * q → k * (8 * q) ≤ rangeSum π 0 (2 * k) + δ := by
    intro k hk
    by_cases hpar : k % 2 = 0
    · let j := k / 2
      have ek : 2 * k = 4 * j := by omega
      have ek2 : k = 2 * j := by omega
      rw [ek, hOquad j (by omega), ← ek2]; omega
    · let j := k / 2
      have hj : j < q := by omega
      have ek : 2 * k = 4 * j + 1 + 1 := by omega
      have ek2 : k = 2 * j + 1 := by omega
      rw [ek]
      simp only [rangeSum, Nat.zero_add]
      rw [hOquad j (by omega), ek2, Nat.add_mul, Nat.one_mul]
      rcases hOalt j hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hOdrift' : ∀ k, k ≤ 2 * q → rangeSum π' (4 * q) (2 * k) ≤ k * (8 * q) + δ := by
    intro k hk
    have hrev : rangeSum π' (4 * q) (2 * k) = rangeSum π (2 * (2 * q - k)) (2 * k) := by
      have hr := rangeSum_rev π (8 * q) (4 * q) (2 * k) (by omega)
      have e : 8 * q - 4 * q - 2 * k = 2 * (2 * q - k) := by omega
      rw [e] at hr; exact hr
    have hadd := rangeSum_add π 0 (2 * (2 * q - k)) (2 * k)
    have e4q : 2 * (2 * q - k) + 2 * k = 4 * q := by omega
    simp only [Nat.zero_add, e4q] at hadd
    have hfull := hOquad q (by omega)
    have hlow := hOlow (2 * q - k) (by omega)
    have eK : (2 * q - k) * (8 * q) + k * (8 * q) = (2 * q) * (8 * q) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have e8 : 4 * (2 * q) = 8 * q := by omega
  have e4 : 2 * (2 * q) = 4 * q := by omega
  have hRes := eo_drift_one_step_3_8 (2 * q) δ (by omega) π'
    (by rw [e8]; exact hp') (by rw [e4]; exact heven') (by rw [e4, e8]; exact hodd')
    (by rw [e8]; exact hpairE') (by rw [e4, e8]; exact hOdrift')
  rw [e8] at hRes
  exact hRes

/-- Helper: any flat `2r`-tuple odd block summing to `r * n` has one-sided drift `≤ (r - 1) * n`. -/
theorem flat_2r_tuples_drift (r m : Nat) (hr : 1 ≤ r) (π : Nat → Nat)
    (hOtup : ∀ j, j < m → rangeSum π (2 * (r * m) + 2 * r * j) (2 * r) = r * (4 * (r * m))) :
    ∀ k, k ≤ r * m → rangeSum π (2 * (r * m)) (2 * k) ≤ k * (4 * (r * m)) + (r - 1) * (4 * (r * m)) := by
  let h := r * m
  let n := 4 * h
  have hblk : ∀ j, j ≤ m → rangeSum π (2 * h) (2 * r * j) = j * (r * n) := by
    intro j hj
    induction j with
    | zero => simp [rangeSum]
    | succ j ih =>
      have e1 : 2 * r * (j + 1) = 2 * r * j + 2 * r := by rw [Nat.mul_add, Nat.mul_one]
      rw [e1, rangeSum_add, ih (by omega), hOtup j (by omega), Nat.add_mul, Nat.one_mul]
  intro k hk
  by_cases hkm : k = h
  · rw [hkm]
    have e1 : 2 * h = 2 * r * m := by simp only [h]; rw [Nat.mul_assoc]
    have e2 : m * (r * n) = h * n := by
      simp only [h]; rw [Nat.mul_left_comm m r n, ← Nat.mul_assoc r m n]
    have hval := hblk m (Nat.le_refl m)
    rw [← e1, e2] at hval
    change rangeSum π (2 * h) (2 * h) ≤ h * n + (r - 1) * n
    omega
  · let j := k / r
    let s := k % r
    have hj : j < m := Nat.div_lt_of_lt_mul (by omega)
    have hs : s < r := Nat.mod_lt k (by omega)
    have hk_eq : k = r * j + s := by
      have hd := Nat.div_add_mod k r
      change r * j + s = k at hd
      omega
    by_cases hs0 : s = 0
    · have ek : 2 * k = 2 * r * j := by
        rw [hk_eq, hs0, Nat.add_zero, Nat.mul_assoc]
      have e2 : j * (r * n) = k * n := by
        rw [hk_eq, hs0, Nat.add_zero, Nat.mul_comm r j, Nat.mul_assoc]
      change rangeSum π (2 * h) (2 * k) ≤ k * n + (r - 1) * n
      rw [ek, hblk j (by omega), e2]; omega
    · have hle_next : rangeSum π (2 * h) (2 * k) ≤ rangeSum π (2 * h) (2 * r * (j + 1)) := by
        have e1 : 2 * r * (j + 1) = 2 * k + 2 * (r - s) := by
          rw [hk_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 r j]
          have : 2 * s + 2 * (r - s) = 2 * r := by omega
          omega
        rw [e1, rangeSum_add]; omega
      rw [hblk (j + 1) (by omega)] at hle_next
      have eRHS : (j + 1) * (r * n) ≤ k * n + (r - 1) * n := by
        have e1 : (j + 1) * (r * n) = (r * j + r) * n := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc j r n, Nat.mul_comm j r, ← Nat.add_mul]
        rw [e1, ← Nat.add_mul]
        exact Nat.mul_le_mul_right n (by omega)
      change rangeSum π (2 * h) (2 * k) ≤ k * n + (r - 1) * n
      omega

/-- **Theorem 10a (Scope `E‖O` Flat `2r`-Tuple Odd Block — Arbitrary `E`, `≤ 19/48 + (r+1)/(2n)`):**
    Scope: `E‖O` (`h = r * m`, `n = 4h`). If `O` is partitioned into `m` blocks of `2r` odds each
    summing to `r * n` (e.g., `r = 2` flat quads of sum `2n` as in `4717`), then automatically
    `rangeSum π (2h) (2k) ≤ k * n + (r - 1) * n` for every `k ≤ h`, giving:
    `48 · S(4h, π) ≤ 19(4h)² + (24 r + 24)(4h) + 8`. -/
theorem eo_flat_2r_tuples_19_48 (r m : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (4 * (r * m)) π)
    (heven : ∀ i, i < 2 * (r * m) → π i % 2 = 0)
    (hodd : ∀ i, 2 * (r * m) ≤ i → i < 4 * (r * m) → π i % 2 = 1)
    (hOtup : ∀ j, j < m → rangeSum π (2 * (r * m) + 2 * r * j) (2 * r) = r * (4 * (r * m))) :
    48 * distinctSumCount (4 * (r * m)) π ≤
      19 * (4 * (r * m)) * (4 * (r * m)) + (24 * r + 24) * (4 * (r * m)) + 8 := by
  have hh : 1 ≤ r * m := Nat.mul_pos hr hm
  have h19 := eo_drift_19_48 (r * m) ((r - 1) * (4 * (r * m))) hh π hp heven hodd
    (flat_2r_tuples_drift r m hr π hOtup)
  have e24 : 48 * (4 * (r * m)) + 8 + 24 * ((r - 1) * (4 * (r * m))) =
      (24 * r + 24) * (4 * (r * m)) + 8 := by
    have e1 : 24 * ((r - 1) * (4 * (r * m))) = 24 * (r - 1) * (4 * (r * m)) :=
      (Nat.mul_assoc 24 (r - 1) (4 * (r * m))).symm
    have e2 : 48 + 24 * (r - 1) = 24 * r + 24 := by omega
    rw [e1]
    have e3 : 48 * (4 * (r * m)) + 24 * (r - 1) * (4 * (r * m)) = (24 * r + 24) * (4 * (r * m)) := by
      rw [← Nat.add_mul, e2]
    omega
  omega

/-- **Theorem 10b (Scope `E‖O` Flat `2r`-Tuple Odd Block + Flat `E` — `≤ 3/8 + (4r+5)/(8n)`):**
    Scope: `E‖O` (`h = r * m`, `n = 4h`) with flat even pairs `n + 2` and flat `2r`-tuple odd blocks
    summing to `r * n`:
    `8 · S(4h, π) ≤ 3(4h)² + (4 r + 5)(4h) + 4`. -/
theorem eo_flat_2r_tuples_flat_e_3_8 (r m : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (4 * (r * m)) π)
    (heven : ∀ i, i < 2 * (r * m) → π i % 2 = 0)
    (hodd : ∀ i, 2 * (r * m) ≤ i → i < 4 * (r * m) → π i % 2 = 1)
    (hpairE : ∀ j, j < r * m → π (2 * j) + π (2 * j + 1) = 4 * (r * m) + 2)
    (hOtup : ∀ j, j < m → rangeSum π (2 * (r * m) + 2 * r * j) (2 * r) = r * (4 * (r * m))) :
    8 * distinctSumCount (4 * (r * m)) π ≤
      3 * (4 * (r * m)) * (4 * (r * m)) + (4 * r + 5) * (4 * (r * m)) + 4 := by
  have hh : 1 ≤ r * m := Nat.mul_pos hr hm
  have h38 := eo_drift_one_step_3_8 (r * m) ((r - 1) * (4 * (r * m))) hh π hp heven hodd hpairE
    (flat_2r_tuples_drift r m hr π hOtup)
  have e4 : 9 * (4 * (r * m)) + 4 + 4 * ((r - 1) * (4 * (r * m))) =
      (4 * r + 5) * (4 * (r * m)) + 4 := by
    have e1 : 4 * ((r - 1) * (4 * (r * m))) = 4 * (r - 1) * (4 * (r * m)) :=
      (Nat.mul_assoc 4 (r - 1) (4 * (r * m))).symm
    have e2 : 9 + 4 * (r - 1) = 4 * r + 5 := by omega
    rw [e1]
    have e3 : 9 * (4 * (r * m)) + 4 * (r - 1) * (4 * (r * m)) = (4 * r + 5) * (4 * (r * m)) := by
      rw [← Nat.add_mul, e2]
    omega
  omega

/-! ## 5. Macroscopic `Θ(n²)` `O`-Curvature Theorems (Scope `E‖O` — ZERO Drift/Pair Hypotheses on `O`) -/

/-- **Theorem 11 (Unconditional `E‖O` First-Moment + `maxDrift` Identity):**
    Scope: `E‖O` (EVERY `E‖O` permutation of `{1, …, 4h}` — ZERO hypotheses on `E` or `O` beyond parity):
    `4h · S(4h, π) ≤ 20h³ + 12h² + M(E) + 2h · maxDrift_O(π)`. -/
theorem eo_maxDrift_first_moment_bound (h : Nat) (hh : 1 ≤ h) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1) :
    4 * h * distinctSumCount (4 * h) π ≤
      20 * (h * (h * h)) + 12 * (h * h) + sumTo (fun i => (i + 1) * π i) (2 * h) +
      2 * h * maxDrift π (2 * h) (4 * h) h :=
  eo_drift_first_moment_bound h (maxDrift π (2 * h) (4 * h) h) hh π hp heven hodd
    (le_add_maxDrift π (2 * h) (4 * h) h)

/-- **Theorem 12 (Escaping `5/16 + μ_E/8` Requires Macroscopic `Θ(n²)` Curvature in `O`):**
    Scope: `E‖O` (EVERY `E‖O` permutation — ZERO hypotheses on `E` or `O` beyond parity).
    If `S(4h, π)/n²` exceeds `5/16 + μ_E/8 + 3/(4n)` by `a / b`, i.e.
    `b · (4h · S) ≥ b · (20h³ + 12h² + M(E)) + 64 a h³`,
    then there exists an even index `k ≤ h` inside `O` with macroscopic positive prefix curvature:
    `b · P_O(2k) ≥ b · (k · 4h) + 32 a h²`, i.e., **`P_O(2k) - k · n ≥ 2(a/b) · n² = Θ(n²)`**
    (heavy odds pushed macroscopically toward the `E|O` junction). -/
theorem eo_escape_forces_macro_O_curvature (h a b : Nat) (hh : 1 ≤ h) (_hb : 1 ≤ b) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hesc : b * (4 * h * distinctSumCount (4 * h) π) ≥
      b * (20 * (h * (h * h)) + 12 * (h * h) + sumTo (fun i => (i + 1) * π i) (2 * h)) +
      64 * a * (h * (h * h))) :
    ∃ k, k ≤ h ∧ b * rangeSum π (2 * h) (2 * k) ≥ b * (k * (4 * h)) + 32 * a * (h * h) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by omega, by simp [rangeSum]⟩
  · let B := maxDrift π (2 * h) (4 * h) h
    have hFM := eo_maxDrift_first_moment_bound h hh π hp heven hodd
    have hbFM := Nat.mul_le_mul_left b hFM
    rw [Nat.mul_add b _ (2 * h * B)] at hbFM
    have h2hB : 64 * a * (h * (h * h)) ≤ b * (2 * h * B) := by omega
    have eL : 64 * a * (h * (h * h)) = (2 * h) * (32 * a * (h * h)) := by
      calc 64 * a * (h * (h * h)) = (2 * 32) * a * (h * (h * h)) := rfl
        _ = 2 * (32 * a * (h * (h * h))) := by rw [Nat.mul_assoc 2 32, Nat.mul_assoc 2 (32 * a)]
        _ = 2 * (h * (32 * a * (h * h))) := by congr 1; rw [Nat.mul_left_comm (32 * a) h (h * h)]
        _ = (2 * h) * (32 * a * (h * h)) := (Nat.mul_assoc 2 h _).symm
    have eR : b * (2 * h * B) = (2 * h) * (b * B) := Nat.mul_left_comm b (2 * h) B
    rw [eL, eR] at h2hB
    have hbB : 32 * a * (h * h) ≤ b * B :=
      Nat.le_of_mul_le_mul_left h2hB (by omega : 0 < 2 * h)
    obtain ⟨k, hkh, hkeq⟩ := exists_eq_maxDrift π (2 * h) (4 * h) h
    have hpos : 1 ≤ 32 * a * (h * h) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < a)) (Nat.mul_pos hh hh)
    have hBpos : 1 ≤ B := by
      by_cases h0 : B = 0
      · rw [h0, Nat.mul_zero] at hbB; omega
      · omega
    have hexact : rangeSum π (2 * h) (2 * k) = k * (4 * h) + B := by
      change rangeSum π (2 * h) (2 * k) - k * (4 * h) = B at hkeq
      omega
    refine ⟨k, hkh, ?_⟩
    rw [hexact, Nat.mul_add]; omega

/-- **Theorem 13 (Escaping `19/48` in Scope `E‖O` Requires Macroscopic `Θ(n²)` `O`-Curvature):**
    Scope: `E‖O` (arbitrary `E`, arbitrary `O`).
    Beating `19/48 + 1/n + 1/(6n²)` by `a / b` forces `∃ k ≤ h, P_O(2k) - k·n ≥ 2(a/b)·n²`. -/
theorem eo_escape_19_48_forces_macro_O_curvature (h a b : Nat) (hh : 1 ≤ h) (_hb : 1 ≤ b) (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hesc : b * (48 * distinctSumCount (4 * h) π) ≥
      b * (19 * (4 * h) * (4 * h) + 48 * (4 * h) + 8) + 48 * a * ((4 * h) * (4 * h))) :
    ∃ k, k ≤ h ∧ b * rangeSum π (2 * h) (2 * k) ≥ b * (k * (4 * h)) + 2 * a * ((4 * h) * (4 * h)) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by omega, by simp [rangeSum]⟩
  · let B := maxDrift π (2 * h) (4 * h) h
    have h19 := eo_drift_19_48 h B hh π hp heven hodd (le_add_maxDrift π (2 * h) (4 * h) h)
    have hb19 := Nat.mul_le_mul_left b h19
    rw [Nat.mul_add b _ (24 * B)] at hb19
    have h24 : 48 * a * ((4 * h) * (4 * h)) ≤ b * (24 * B) := by omega
    have eL : 48 * a * ((4 * h) * (4 * h)) = 24 * (2 * a * ((4 * h) * (4 * h))) := by
      rw [show 48 = 24 * 2 from rfl, Nat.mul_assoc 24 2 a, Nat.mul_assoc 24 (2 * a)]
    have eR : b * (24 * B) = 24 * (b * B) := Nat.mul_left_comm b 24 B
    rw [eL, eR] at h24
    have hbB : 2 * a * ((4 * h) * (4 * h)) ≤ b * B :=
      Nat.le_of_mul_le_mul_left h24 (by omega : 0 < 24)
    obtain ⟨k, hkh, hkeq⟩ := exists_eq_maxDrift π (2 * h) (4 * h) h
    have hpos : 1 ≤ 2 * a * ((4 * h) * (4 * h)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < a)) (Nat.mul_pos (by omega) (by omega))
    have hBpos : 1 ≤ B := by
      by_cases h0 : B = 0
      · rw [h0, Nat.mul_zero] at hbB; omega
      · omega
    have hexact : rangeSum π (2 * h) (2 * k) = k * (4 * h) + B := by
      change rangeSum π (2 * h) (2 * k) - k * (4 * h) = B at hkeq
      omega
    refine ⟨k, hkh, ?_⟩
    rw [hexact, Nat.mul_add]; omega

/-- **Theorem 14a (Escaping `3/8` with Flat `E` Requires Macroscopic `Θ(n²)` `O`-Curvature):**
    Scope: `E‖O` with flat even pairs `4h + 2`, arbitrary `O`.
    Beating `3/8 + 9/(8n) + 1/(2n²)` by `a / b` forces `∃ k ≤ h, P_O(2k) - k·n ≥ 2(a/b)·n²`. -/
theorem eo_escape_3_8_flat_e_forces_macro_O_curvature (h a b : Nat) (hh : 1 ≤ h) (_hb : 1 ≤ b)
    (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (heven : ∀ i, i < 2 * h → π i % 2 = 0)
    (hodd : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 1)
    (hpairE : ∀ j, j < h → π (2 * j) + π (2 * j + 1) = 4 * h + 2)
    (hesc : b * (8 * distinctSumCount (4 * h) π) ≥
      b * (3 * (4 * h) * (4 * h) + 9 * (4 * h) + 4) + 8 * a * ((4 * h) * (4 * h))) :
    ∃ k, k ≤ h ∧ b * rangeSum π (2 * h) (2 * k) ≥ b * (k * (4 * h)) + 2 * a * ((4 * h) * (4 * h)) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by omega, by simp [rangeSum]⟩
  · let B := maxDrift π (2 * h) (4 * h) h
    have h38 := eo_drift_one_step_3_8 h B hh π hp heven hodd hpairE
      (le_add_maxDrift π (2 * h) (4 * h) h)
    have hb38 := Nat.mul_le_mul_left b h38
    rw [Nat.mul_add b _ (4 * B)] at hb38
    have h4 : 8 * a * ((4 * h) * (4 * h)) ≤ b * (4 * B) := by omega
    have eL : 8 * a * ((4 * h) * (4 * h)) = 4 * (2 * a * ((4 * h) * (4 * h))) := by
      rw [show 8 = 4 * 2 from rfl, Nat.mul_assoc 4 2 a, Nat.mul_assoc 4 (2 * a)]
    have eR : b * (4 * B) = 4 * (b * B) := Nat.mul_left_comm b 4 B
    rw [eL, eR] at h4
    have hbB : 2 * a * ((4 * h) * (4 * h)) ≤ b * B :=
      Nat.le_of_mul_le_mul_left h4 (by omega : 0 < 4)
    obtain ⟨k, hkh, hkeq⟩ := exists_eq_maxDrift π (2 * h) (4 * h) h
    have hpos : 1 ≤ 2 * a * ((4 * h) * (4 * h)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < a)) (Nat.mul_pos (by omega) (by omega))
    have hBpos : 1 ≤ B := by
      by_cases h0 : B = 0
      · rw [h0, Nat.mul_zero] at hbB; omega
      · omega
    have hexact : rangeSum π (2 * h) (2 * k) = k * (4 * h) + B := by
      change rangeSum π (2 * h) (2 * k) - k * (4 * h) = B at hkeq
      omega
    refine ⟨k, hkh, ?_⟩
    rw [hexact, Nat.mul_add]; omega

/-- **Theorem 14b (Escaping `25/64` with 2-Step `E` Requires Macroscopic `Θ(n²)` `O`-Curvature):**
    Scope: `E‖O` with 2-step even pairs (`4q + 2`, `12q + 2`), arbitrary `O`.
    Beating `25/64 + 9/(8n) + 1/(2n²)` by `a / b` forces `∃ k ≤ 2q, P_O(2k) - k·n ≥ 2(a/b)·n²`. -/
theorem eo_escape_25_64_twostep_e_forces_macro_O_curvature (q a b : Nat) (hq : 1 ≤ q) (_hb : 1 ≤ b)
    (π : Nat → Nat)
    (hp : IsPerm (8 * q) π)
    (heven : ∀ i, i < 4 * q → π i % 2 = 0)
    (hodd : ∀ i, 4 * q ≤ i → i < 8 * q → π i % 2 = 1)
    (hpairE1 : ∀ j, j < q → π (2 * j) + π (2 * j + 1) = 4 * q + 2)
    (hpairE2 : ∀ j, j < q → π (2 * q + 2 * j) + π (2 * q + 2 * j + 1) = 12 * q + 2)
    (hesc : b * (64 * distinctSumCount (8 * q) π) ≥
      b * (25 * (8 * q) * (8 * q) + 72 * (8 * q) + 32) + 64 * a * ((8 * q) * (8 * q))) :
    ∃ k, k ≤ 2 * q ∧ b * rangeSum π (4 * q) (2 * k) ≥ b * (k * (8 * q)) + 2 * a * ((8 * q) * (8 * q)) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by omega, by simp [rangeSum]⟩
  · let B := maxDrift π (4 * q) (8 * q) (2 * q)
    have h25 := eo_drift_two_step_25_64 q B hq π hp heven hodd hpairE1 hpairE2
      (le_add_maxDrift π (4 * q) (8 * q) (2 * q))
    have hb25 := Nat.mul_le_mul_left b h25
    rw [Nat.mul_add b _ (32 * B)] at hb25
    have h32 : 64 * a * ((8 * q) * (8 * q)) ≤ b * (32 * B) := by omega
    have eL : 64 * a * ((8 * q) * (8 * q)) = 32 * (2 * a * ((8 * q) * (8 * q))) := by
      rw [show 64 = 32 * 2 from rfl, Nat.mul_assoc 32 2 a, Nat.mul_assoc 32 (2 * a)]
    have eR : b * (32 * B) = 32 * (b * B) := Nat.mul_left_comm b 32 B
    rw [eL, eR] at h32
    have hbB : 2 * a * ((8 * q) * (8 * q)) ≤ b * B :=
      Nat.le_of_mul_le_mul_left h32 (by omega : 0 < 32)
    obtain ⟨k, hkq, hkeq⟩ := exists_eq_maxDrift π (4 * q) (8 * q) (2 * q)
    have hpos : 1 ≤ 2 * a * ((8 * q) * (8 * q)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < a)) (Nat.mul_pos (by omega) (by omega))
    have hBpos : 1 ≤ B := by
      by_cases h0 : B = 0
      · rw [h0, Nat.mul_zero] at hbB; omega
      · omega
    have hexact : rangeSum π (4 * q) (2 * k) = k * (8 * q) + B := by
      change rangeSum π (4 * q) (2 * k) - k * (8 * q) = B at hkeq
      omega
    refine ⟨k, hkq, ?_⟩
    rw [hexact, Nat.mul_add]; omega

/-- **Theorem 15 (Stored `O‖E` Orientation — Escaping `19/48` Forces Downward `Θ(n²)` `O`-Curvature):**
    Scope: `E‖O` (reversed, i.e., `O‖E` with arbitrary `O` and arbitrary `E`).
    Beating `19/48 + 1/n + 1/(6n²)` by `a / b` forces an even index `j ≤ h` inside `O` with
    `b · (j · n) ≥ b · P_O(2j) + 2 a · n²` (small odds pushed to `O`'s outer start, heavy odds
    pushed macroscopically toward the `O|E` junction). -/
theorem oe_escape_19_48_forces_macro_O_curvature (h a b : Nat) (hh : 1 ≤ h) (hb : 1 ≤ b)
    (π : Nat → Nat)
    (hp : IsPerm (4 * h) π)
    (hodd : ∀ i, i < 2 * h → π i % 2 = 1)
    (heven : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hesc : b * (48 * distinctSumCount (4 * h) π) ≥
      b * (19 * (4 * h) * (4 * h) + 48 * (4 * h) + 8) + 48 * a * ((4 * h) * (4 * h))) :
    ∃ j, j ≤ h ∧ b * (j * (4 * h)) ≥ b * rangeSum π 0 (2 * j) + 2 * a * ((4 * h) * (4 * h)) := by
  let π' := revPerm (4 * h) π
  have hrev_S : distinctSumCount (4 * h) π' = distinctSumCount (4 * h) π :=
    distinctSumCount_rev (4 * h) π
  have hp' : IsPerm (4 * h) π' := isPerm_rev (4 * h) π hp
  have heven' : ∀ i, i < 2 * h → π' i % 2 = 0 := by
    intro i hi; simp only [π', revPerm]; exact heven (4 * h - 1 - i) (by omega) (by omega)
  have hodd' : ∀ i, 2 * h ≤ i → i < 4 * h → π' i % 2 = 1 := by
    intro i hi1 hi2; simp only [π', revPerm]; exact hodd (4 * h - 1 - i) (by omega)
  rw [← hrev_S] at hesc
  obtain ⟨k, hkh, hcurv⟩ := eo_escape_19_48_forces_macro_O_curvature h a b hh hb π' hp' heven' hodd' hesc
  have hTB : rangeSum π 0 (2 * h) = h * (4 * h) := by
    have hBne' : ∀ i, 2 * h ≤ i → i < 2 * (2 * h) → π' i % 2 ≠ 0 := by
      intro i hi1 hi2; have := hodd' i hi1 (by omega); omega
    have hTB' := q_colour_TB_eq 2 (2 * h) h (by omega) (by omega) π'
      (by rw [show 2 * (2 * h) = 4 * h from by omega]; exact hp') heven' hBne'
    have hr := rangeSum_rev π (4 * h) (2 * h) (2 * h) (by omega)
    have e : 4 * h - 2 * h - 2 * h = 0 := by omega
    rw [e] at hr
    rw [← hr]; simpa [show 2 * (2 * h) = 4 * h from by omega] using hTB'
  have hrev_k : rangeSum π' (2 * h) (2 * k) = rangeSum π (2 * (h - k)) (2 * k) := by
    have hr := rangeSum_rev π (4 * h) (2 * h) (2 * k) (by omega)
    have e : 4 * h - 2 * h - 2 * k = 2 * (h - k) := by omega
    rw [e] at hr; exact hr
  have hadd := rangeSum_add π 0 (2 * (h - k)) (2 * k)
  have e2h : 2 * (h - k) + 2 * k = 2 * h := by omega
  simp only [Nat.zero_add, e2h] at hadd
  have eK : (h - k) * (4 * h) + k * (4 * h) = h * (4 * h) := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨h - k, by omega, ?_⟩
  have hsub : rangeSum π 0 (2 * (h - k)) + rangeSum π' (2 * h) (2 * k) = h * (4 * h) := by omega
  have hbsub := congrArg (b * ·) hsub
  rw [Nat.mul_add] at hbsub
  have hbK := congrArg (b * ·) eK
  rw [Nat.mul_add] at hbK
  omega

end E34BoundedDrift

#print axioms E34BoundedDrift.q_colour_drift_first_moment_bound
#print axioms E34BoundedDrift.q_colour_drift_universal_cap
#print axioms E34BoundedDrift.q_colour_drift_reversed_chirality_bound
#print axioms E34BoundedDrift.q_colour_escape_forces_macro_B_curvature
#print axioms E34BoundedDrift.eo_drift_first_moment_bound
#print axioms E34BoundedDrift.eo_drift_19_48
#print axioms E34BoundedDrift.eo_drift_one_step_3_8
#print axioms E34BoundedDrift.eo_drift_two_step_25_64
#print axioms E34BoundedDrift.oe_alt_odd_pairs_flat_e_3_8
#print axioms E34BoundedDrift.eo_flat_2r_tuples_19_48
#print axioms E34BoundedDrift.eo_flat_2r_tuples_flat_e_3_8
#print axioms E34BoundedDrift.eo_maxDrift_first_moment_bound
#print axioms E34BoundedDrift.eo_escape_forces_macro_O_curvature
#print axioms E34BoundedDrift.eo_escape_19_48_forces_macro_O_curvature
#print axioms E34BoundedDrift.eo_escape_3_8_flat_e_forces_macro_O_curvature
#print axioms E34BoundedDrift.eo_escape_25_64_twostep_e_forces_macro_O_curvature
#print axioms E34BoundedDrift.oe_escape_19_48_forces_macro_O_curvature

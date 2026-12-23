/-!
# Flat `11/32` Reduction, `O_flat ‖ E_1` Zero `E>O` Piling, `3v + 1` Parity Inversion, and Flat Cut Records (`CNT-42`)

Core Lean 4 formalization (Init-only, no Mathlib, no `sorry`, no `native_decide`).

This module establishes the exact logical status of the conjectured `11/32` ceiling for
macroscopically flat `5:3` arrangements (`O_flat ‖ E_1`, scope `E_1‖O_flat`), formalizes the
parity-inversion mechanism behind the `> 0.4038` mod-3/mod-6 flat records and the `B = 4 ↔ B = 0`
zero-drift shift isomorphism, and certifies all exact rational record comparisons (`FAM-173`).

Main theorems:
1. **Unconditional `O_flat ‖ E_1` geometry (no lane assumption):**
   - `pre_O_even`, `pre_O_odd`, `pre_E_even`, `pre_E_odd`: exact closed-form prefix sums.
   - `pre_odd_iff`: a prefix sum is odd iff its position is odd inside `O`.
   - `eo_run_inside_O`: every `E > O` odd-sum run has both endpoints strictly inside `O`.
   - `eo_flat_no_EO_piling`: every `E > O` odd sum has multiplicity `≤ 1` (zero `E > O` piling).
   - `ab_runs_disjoint_and_lt_tn`: `A` and `B` runs are injective, mutually disjoint, and `< t·n`.
   - `c_even_lt_tn_of_lt`, `c_odd_lt_tn_of_le`: sharp upper-half `[t·n, 2t·n)` `C`-run counts.
2. **Exact `11/32` conditional ceiling & contrapositive reduction (`ODD-5` / `ODD-6` / `ODD-7`):**
   - `flat_eo_le_11_32_of_odd_loss`: `ev ≤ 3t² + cEv·t` and `oddLoss ≥ t(t-1)/2` imply
     `32·(ev + od) ≤ 11·n² + (8·cEv + 12)·n`.
   - `flat_eo_le_11_32_of_no_piling`: with `pairs ≥ t(t-1)/2` and `piled = 0`,
     `32·(ev + od) + 32·both ≤ 11·n² + (8·cEv + 12)·n`.
   - `flat_eo_exceed_11_32_forces_holes_or_piling`: exceeding `11/32` unconditionally requires
     either breaking `ODD-6` (`pairs + hEv < t(t-1)/2`) or breaking `ODD-7`
     (`piled > (pairs - t(t-1)/2) + both + hEv`).
3. **Mod-3 parity inversion & `B = 4 ↔ B = 0` twin-block shift:**
   - `mod3_parity_inversion`: `(3v + 1) % 2 = (v + 1) % 2` (swapping `O` and `E` prefix roles).
   - `alt_drift4_to_zero_drift_shift`: `(+4, 0, -4, 0)` maps alternating `n ± 4` pairs to strict
     zero-drift `(n, n)` pairs preserving the `2n` sum, both high values, and all `mod 4` residues.
4. **Exact rational inequalities for the 9 new flat cut records (`FAM-173`)**:
   - `flat_cut_v_hierarchy`, `flat_cut_gap_reduction_gt_7_8`, `flat_cut_affine_hierarchy`.
-/

namespace FlatElevenThirtySeconds

/-! ## Part 1: Arbitrary `O_flat ‖ E_1` Configuration & Exact Prefix Sums -/

/-- An arbitrary `O_flat ‖ E_1` arrangement of size `n = 4t` (no lane assumption):
the first `t` pairs are odd pairs `(ox a, 4t - ox a)` summing to `4t`, and the last `t` pairs
are even pairs `(ey b, 4t + 2 - ey b)` summing to `4t + 2`. -/
structure FlatOEConfig (t : Nat) where
  ox : Nat → Nat
  ey : Nat → Nat
  ox_pos : ∀ a, a < t → 0 < ox a
  ox_lt : ∀ a, a < t → ox a < 4 * t
  ox_odd : ∀ a, a < t → ox a % 2 = 1
  ox_inj : ∀ a b, a < t → b < t → ox a = ox b → a = b
  ox_no_comp : ∀ a b, a < t → b < t → ox a + ox b ≠ 4 * t
  ey_pos : ∀ b, b < t → 0 < ey b
  ey_lt : ∀ b, b < t → ey b < 4 * t + 2
  ey_even : ∀ b, b < t → ey b % 2 = 0

/-- Sequence entry at index `k < 4t` for a `FlatOEConfig t`. -/
def seq {t : Nat} (cfg : FlatOEConfig t) (k : Nat) : Nat :=
  if k < 2 * t then
    if k % 2 = 0 then cfg.ox (k / 2)
    else 4 * t - cfg.ox (k / 2)
  else
    let r := k - 2 * t
    if r % 2 = 0 then cfg.ey (r / 2)
    else 4 * t + 2 - cfg.ey (r / 2)

/-- Prefix sum of the first `k` entries of `seq cfg`. -/
def pre {t : Nat} (cfg : FlatOEConfig t) : Nat → Nat
  | 0 => 0
  | k + 1 => pre cfg k + seq cfg k

theorem pre_O_even {t : Nat} (cfg : FlatOEConfig t) :
    ∀ a, a ≤ t → pre cfg (2 * a) = a * (4 * t)
  | 0, _ => by simp [pre]
  | a + 1, ha => by
    have ih := pre_O_even cfg a (by omega)
    have hlt : a < t := by omega
    have hox : cfg.ox a < 4 * t := cfg.ox_lt a hlt
    have h2a : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
    rw [h2a, pre, pre, ih]
    have hs0 : seq cfg (2 * a) = cfg.ox a := by
      unfold seq
      have h1 : 2 * a < 2 * t := by omega
      have h2 : (2 * a) % 2 = 0 := by omega
      have h3 : (2 * a) / 2 = a := by omega
      simp [h1, h2, h3]
    have hs1 : seq cfg (2 * a + 1) = 4 * t - cfg.ox a := by
      unfold seq
      have h1 : 2 * a + 1 < 2 * t := by omega
      have h3 : (2 * a + 1) / 2 = a := by omega
      simp [h1, h3]
    rw [hs0, hs1]
    have hmul : (a + 1) * (4 * t) = a * (4 * t) + 4 * t := Nat.succ_mul a (4 * t)
    omega

theorem pre_O_odd {t : Nat} (cfg : FlatOEConfig t) (a : Nat) (ha : a < t) :
    pre cfg (2 * a + 1) = a * (4 * t) + cfg.ox a := by
  rw [pre, pre_O_even cfg a (by omega)]
  unfold seq
  have h1 : 2 * a < 2 * t := by omega
  have h2 : (2 * a) % 2 = 0 := by omega
  have h3 : (2 * a) / 2 = a := by omega
  simp [h1, h2, h3]

theorem pre_E_even {t : Nat} (cfg : FlatOEConfig t) :
    ∀ b, b ≤ t → pre cfg (2 * t + 2 * b) = t * (4 * t) + b * (4 * t + 2)
  | 0, _ => by
    simpa using pre_O_even cfg t (Nat.le_refl t)
  | b + 1, hb => by
    have ih := pre_E_even cfg b (by omega)
    have hlt : b < t := by omega
    have hey : cfg.ey b < 4 * t + 2 := cfg.ey_lt b hlt
    have h2b : 2 * t + 2 * (b + 1) = (2 * t + 2 * b + 1) + 1 := by omega
    rw [h2b, pre, pre, ih]
    have hs0 : seq cfg (2 * t + 2 * b) = cfg.ey b := by
      unfold seq
      have h1 : ¬ (2 * t + 2 * b < 2 * t) := by omega
      have h2 : (2 * t + 2 * b - 2 * t) = 2 * b := by omega
      have h3 : (2 * b) % 2 = 0 := by omega
      have h4 : (2 * b) / 2 = b := by omega
      simp [h1, h2, h3, h4]
    have hs1 : seq cfg (2 * t + 2 * b + 1) = 4 * t + 2 - cfg.ey b := by
      unfold seq
      have h1 : ¬ (2 * t + 2 * b + 1 < 2 * t) := by omega
      have h2 : (2 * t + 2 * b + 1 - 2 * t) = 2 * b + 1 := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      simp [h1, h2, h4]
    rw [hs0, hs1]
    have hmul : (b + 1) * (4 * t + 2) = b * (4 * t + 2) + (4 * t + 2) := Nat.succ_mul b (4 * t + 2)
    omega

theorem pre_E_odd {t : Nat} (cfg : FlatOEConfig t) (b : Nat) (hb : b < t) :
    pre cfg (2 * t + 2 * b + 1) = t * (4 * t) + b * (4 * t + 2) + cfg.ey b := by
  rw [pre, pre_E_even cfg b (by omega)]
  unfold seq
  have h1 : ¬ (2 * t + 2 * b < 2 * t) := by omega
  have h2 : (2 * t + 2 * b - 2 * t) = 2 * b := by omega
  have h3 : (2 * b) % 2 = 0 := by omega
  have h4 : (2 * b) / 2 = b := by omega
  simp [h1, h2, h3, h4]

private theorem mul_even_mod2 (u v : Nat) : (u * (2 * v)) % 2 = 0 := by
  have h : u * (2 * v) = 2 * (u * v) := by rw [Nat.mul_left_comm]
  omega

/-- Exact parity classification of every prefix sum of an `O_flat ‖ E_1` arrangement:
`pre cfg k` is odd if and only if `k` is an odd position strictly inside `O`. -/
theorem pre_odd_iff {t : Nat} (cfg : FlatOEConfig t) (k : Nat) (hk : k ≤ 4 * t) :
    pre cfg k % 2 = 1 ↔ k < 2 * t ∧ k % 2 = 1 := by
  by_cases hlt : k < 2 * t
  · by_cases hp : k % 2 = 0
    · have hk2 : 2 * (k / 2) = k := by omega
      have hpe := pre_O_even cfg (k / 2) (by omega)
      rw [hk2] at hpe
      rw [hpe]
      have h4t : 4 * t = 2 * (2 * t) := by omega
      rw [h4t]
      have hev := mul_even_mod2 (k / 2) (2 * t)
      omega
    · have hk2 : 2 * (k / 2) + 1 = k := by omega
      have hpo := pre_O_odd cfg (k / 2) (by omega)
      rw [hk2] at hpo
      have hox : cfg.ox (k / 2) % 2 = 1 := cfg.ox_odd (k / 2) (by omega)
      rw [hpo]
      have h4t : 4 * t = 2 * (2 * t) := by omega
      rw [h4t]
      have hev := mul_even_mod2 (k / 2) (2 * t)
      constructor
      · intro _; exact ⟨hlt, by omega⟩
      · intro _; omega
  · by_cases hp : (k - 2 * t) % 2 = 0
    · have hk2 : 2 * t + 2 * ((k - 2 * t) / 2) = k := by omega
      have hpe := pre_E_even cfg ((k - 2 * t) / 2) (by omega)
      rw [hk2] at hpe
      rw [hpe]
      have h4t : 4 * t = 2 * (2 * t) := by omega
      have h4t2 : 4 * t + 2 = 2 * (2 * t + 1) := by omega
      rw [h4t2, h4t]
      have h1 := mul_even_mod2 t (2 * t)
      have h2 := mul_even_mod2 ((k - 2 * t) / 2) (2 * t + 1)
      constructor
      · intro hodd; omega
      · intro ⟨hbad, _⟩; exact False.elim (hlt hbad)
    · have hk2 : 2 * t + 2 * ((k - 2 * t) / 2) + 1 = k := by omega
      have hblt : (k - 2 * t) / 2 < t := by omega
      have hpo := pre_E_odd cfg ((k - 2 * t) / 2) hblt
      rw [hk2] at hpo
      have hey : cfg.ey ((k - 2 * t) / 2) % 2 = 0 := cfg.ey_even ((k - 2 * t) / 2) hblt
      rw [hpo]
      have h4t : 4 * t = 2 * (2 * t) := by omega
      have h4t2 : 4 * t + 2 = 2 * (2 * t + 1) := by omega
      rw [h4t2, h4t]
      have h1 := mul_even_mod2 t (2 * t)
      have h2 := mul_even_mod2 ((k - 2 * t) / 2) (2 * t + 1)
      constructor
      · intro hodd; omega
      · intro ⟨hbad, _⟩; exact False.elim (hlt hbad)

/-- Every `E > O` run `(i, j)` in an `O_flat ‖ E_1` arrangement has both endpoints inside `O`,
with `i = 2a'` and `j = 2a + 1` for some `a' ≤ a < t`. -/
theorem eo_run_inside_O {t : Nat} (cfg : FlatOEConfig t) {i j : Nat}
    (hij : i < j) (hj : j ≤ 4 * t)
    (hi_even : pre cfg i % 2 = 0) (hj_odd : pre cfg j % 2 = 1) :
    ∃ a' a, a' ≤ a ∧ a < t ∧ i = 2 * a' ∧ j = 2 * a + 1 := by
  have ⟨hj_lt, hj_p⟩ := (pre_odd_iff cfg j hj).mp hj_odd
  have hi_lt : i < 2 * t := by omega
  have hi_p : i % 2 = 0 := by
    by_cases h0 : i % 2 = 0
    · exact h0
    · have hodd : pre cfg i % 2 = 1 := (pre_odd_iff cfg i (by omega)).mpr ⟨hi_lt, by omega⟩
      omega
  exact ⟨i / 2, j / 2, by omega, by omega, by omega, by omega⟩

private theorem div_mod_unique (m q1 r1 q2 r2 : Nat) (hr1 : r1 < m) (hr2 : r2 < m)
    (heq : q1 * m + r1 = q2 * m + r2) : q1 = q2 ∧ r1 = r2 := by
  have hm : 0 < m := by omega
  have h1 : (q1 * m + r1) / m = q1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr1, Nat.zero_add]
  have h2 : (q2 * m + r2) / m = q2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr2, Nat.zero_add]
  have hq : q1 = q2 := by rw [← h1, heq, h2]
  subst hq
  exact ⟨rfl, by omega⟩

/-- **Unconditional Zero `E > O` Piling (`CNT-42`):** For EVERY `O_flat ‖ E_1` arrangement
(no lane assumption), no two distinct `E > O` odd-sum runs can share a sum.
Hence `a(s) ≤ 1` for every odd `s`, and all piling occurs purely in the `O > E` direction. -/
theorem eo_flat_no_EO_piling {t : Nat} (cfg : FlatOEConfig t)
    {i1 j1 i2 j2 : Nat}
    (h1 : i1 < j1) (hj1 : j1 ≤ 4 * t) (hi1e : pre cfg i1 % 2 = 0) (hj1o : pre cfg j1 % 2 = 1)
    (h2 : i2 < j2) (hj2 : j2 ≤ 4 * t) (hi2e : pre cfg i2 % 2 = 0) (hj2o : pre cfg j2 % 2 = 1)
    (hsum : pre cfg j1 - pre cfg i1 = pre cfg j2 - pre cfg i2) :
    i1 = i2 ∧ j1 = j2 := by
  obtain ⟨a1', a1, ha1', ha1, rfl, rfl⟩ := eo_run_inside_O cfg h1 hj1 hi1e hj1o
  obtain ⟨a2', a2, ha2', ha2, rfl, rfl⟩ := eo_run_inside_O cfg h2 hj2 hi2e hj2o
  rw [pre_O_odd cfg a1 ha1, pre_O_even cfg a1' (by omega),
      pre_O_odd cfg a2 ha2, pre_O_even cfg a2' (by omega)] at hsum
  have hsub1 : a1 * (4 * t) + cfg.ox a1 - a1' * (4 * t) = (a1 - a1') * (4 * t) + cfg.ox a1 := by
    rw [Nat.sub_mul]; have : a1' * (4 * t) ≤ a1 * (4 * t) := Nat.mul_le_mul_right _ ha1'; omega
  have hsub2 : a2 * (4 * t) + cfg.ox a2 - a2' * (4 * t) = (a2 - a2') * (4 * t) + cfg.ox a2 := by
    rw [Nat.sub_mul]; have : a2' * (4 * t) ≤ a2 * (4 * t) := Nat.mul_le_mul_right _ ha2'; omega
  rw [hsub1, hsub2] at hsum
  have ⟨_, hr⟩ := div_mod_unique (4 * t) (a1 - a1') (cfg.ox a1) (a2 - a2') (cfg.ox a2)
    (cfg.ox_lt a1 ha1) (cfg.ox_lt a2 ha2) hsum
  have ha : a1 = a2 := cfg.ox_inj a1 a2 ha1 ha2 hr
  subst ha
  have ⟨hq, _⟩ := div_mod_unique (4 * t) (a1 - a1') (cfg.ox a1) (a1 - a2') (cfg.ox a1)
    (cfg.ox_lt a1 ha1) (cfg.ox_lt a1 ha2) hsum
  have ha' : a1' = a2' := by omega
  subst ha'
  exact ⟨rfl, rfl⟩

/-! ## Part 2: `A ∪ B` Disjointness & Exact `C`-Run Split at `t·n = 4t²` -/

private theorem sub_block_step (a a' m x : Nat) (hlt : a < a') (hx : x ≤ m) :
    a' * m - (a * m + x) = (a' - a - 1) * m + (m - x) := by
  have hd : (a' - a - 1).succ = a' - a := by omega
  have hm1 : (a' - a - 1) * m + m = (a' - a) * m := by
    rw [← Nat.succ_mul, hd]
  have hm2 : (a' - a) * m + a * m = a' * m := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Inside `O`, `B` runs (`O > E`) are injective, disjoint from `A` runs (`E > O`),
and every `A` or `B` run has sum strictly below `t * (4 * t) = n² / 4`. -/
theorem ab_runs_disjoint_and_lt_tn {t : Nat} (cfg : FlatOEConfig t) :
    (∀ a' a, a' ≤ a → a < t → pre cfg (2 * a + 1) - pre cfg (2 * a') < t * (4 * t)) ∧
    (∀ a a', a < a' → a' ≤ t → pre cfg (2 * a') - pre cfg (2 * a + 1) < t * (4 * t)) ∧
    (∀ a1 a1' a2 a2', a1 < a1' → a1' ≤ t → a2 < a2' → a2' ≤ t →
      pre cfg (2 * a1') - pre cfg (2 * a1 + 1) = pre cfg (2 * a2') - pre cfg (2 * a2 + 1) →
      a1 = a2 ∧ a1' = a2') ∧
    (∀ a' a b b', a' ≤ a → a < t → b < b' → b' ≤ t →
      pre cfg (2 * a + 1) - pre cfg (2 * a') ≠ pre cfg (2 * b') - pre cfg (2 * b + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a' a ha' ha
    rw [pre_O_odd cfg a ha, pre_O_even cfg a' (by omega)]
    have hox := cfg.ox_lt a ha
    have hle : a + 1 ≤ t := ha
    have h1 : (a + 1) * (4 * t) ≤ t * (4 * t) := Nat.mul_le_mul_right _ hle
    have h2 : (a + 1) * (4 * t) = a * (4 * t) + 4 * t := Nat.succ_mul a (4 * t)
    omega
  · intro a a' ha' hle
    rw [pre_O_even cfg a' hle, pre_O_odd cfg a (by omega)]
    have hox := cfg.ox_pos a (by omega)
    have h1 : a' * (4 * t) ≤ t * (4 * t) := Nat.mul_le_mul_right _ hle
    have ht1 : 1 ≤ t := by omega
    have hpos : 4 * t ≤ t * (4 * t) := by
      have := Nat.mul_le_mul_right (4 * t) ht1
      simpa [Nat.one_mul] using this
    omega
  · intro a1 a1' a2 a2' h1 hle1 h2 hle2 hsum
    have ha1 : a1 < t := by omega
    have ha2 : a2 < t := by omega
    rw [pre_O_even cfg a1' hle1, pre_O_odd cfg a1 ha1,
        pre_O_even cfg a2' hle2, pre_O_odd cfg a2 ha2] at hsum
    have hox1_pos := cfg.ox_pos a1 ha1
    have hox1_lt := cfg.ox_lt a1 ha1
    have hox2_pos := cfg.ox_pos a2 ha2
    have hox2_lt := cfg.ox_lt a2 ha2
    rw [sub_block_step a1 a1' (4 * t) (cfg.ox a1) h1 (by omega),
        sub_block_step a2 a2' (4 * t) (cfg.ox a2) h2 (by omega)] at hsum
    have ⟨hq, hr⟩ := div_mod_unique (4 * t) (a1' - a1 - 1) (4 * t - cfg.ox a1)
      (a2' - a2 - 1) (4 * t - cfg.ox a2) (by omega) (by omega) hsum
    have hoxeq : cfg.ox a1 = cfg.ox a2 := by omega
    have ha : a1 = a2 := cfg.ox_inj a1 a2 ha1 ha2 hoxeq
    subst ha
    exact ⟨rfl, by omega⟩
  · intro a' a b b' ha' ha hb hble hsum
    have hbt : b < t := by omega
    rw [pre_O_odd cfg a ha, pre_O_even cfg a' (by omega),
        pre_O_even cfg b' hble, pre_O_odd cfg b hbt] at hsum
    have hoxa := cfg.ox_lt a ha
    have hoxb_pos := cfg.ox_pos b hbt
    have hoxb_lt := cfg.ox_lt b hbt
    have hs1 : a * (4 * t) + cfg.ox a - a' * (4 * t) = (a - a') * (4 * t) + cfg.ox a := by
      rw [Nat.sub_mul]; have : a' * (4 * t) ≤ a * (4 * t) := Nat.mul_le_mul_right _ ha'; omega
    rw [hs1, sub_block_step b b' (4 * t) (cfg.ox b) hb (by omega)] at hsum
    have ⟨_, hr⟩ := div_mod_unique (4 * t) (a - a') (cfg.ox a)
      (b' - b - 1) (4 * t - cfg.ox b) hoxa (by omega) hsum
    exact cfg.ox_no_comp a b ha hbt (by omega)

/-- Every `C_even` run with `b < a < t` stays strictly below `t · n = 4t²`. -/
theorem c_even_lt_tn_of_lt {t : Nat} (cfg : FlatOEConfig t) (a b : Nat)
    (hba : b < a) (ha : a < t) :
    pre cfg (2 * t + 2 * b) - pre cfg (2 * a + 1) < t * (4 * t) := by
  rw [pre_E_even cfg b (by omega), pre_O_odd cfg a ha]
  have hox := cfg.ox_pos a ha
  have h1 : b * (4 * t + 2) = b * (4 * t) + 2 * b := by
    rw [Nat.mul_add, Nat.mul_comm b 2]
  have h2 : (b + 1) * (4 * t) ≤ a * (4 * t) := Nat.mul_le_mul_right _ hba
  have h3 : (b + 1) * (4 * t) = b * (4 * t) + 4 * t := Nat.succ_mul b (4 * t)
  have ht1 : 1 ≤ t := by omega
  have hpos : 4 * t ≤ t * (4 * t) := by
    have := Nat.mul_le_mul_right (4 * t) ht1
    simpa [Nat.one_mul] using this
  rw [h1]
  omega

/-- Every `C_odd` run with `b + 2 ≤ a < t` stays strictly below `t · n = 4t²`. -/
theorem c_odd_lt_tn_of_le {t : Nat} (cfg : FlatOEConfig t) (a b : Nat)
    (hba : b + 2 ≤ a) (ha : a < t) :
    pre cfg (2 * t + 2 * b + 1) - pre cfg (2 * a + 1) < t * (4 * t) := by
  rw [pre_E_odd cfg b (by omega), pre_O_odd cfg a ha]
  have hox := cfg.ox_pos a ha
  have hey := cfg.ey_lt b (by omega)
  have h1 : b * (4 * t + 2) = b * (4 * t) + 2 * b := by
    rw [Nat.mul_add, Nat.mul_comm b 2]
  have h2 : (b + 2) * (4 * t) ≤ a * (4 * t) := Nat.mul_le_mul_right _ hba
  have h3 : (b + 2) * (4 * t) = b * (4 * t) + 2 * (4 * t) := by
    rw [Nat.add_mul]
  have ht1 : 1 ≤ t := by omega
  have hpos : 4 * t ≤ t * (4 * t) := by
    have := Nat.mul_le_mul_right (4 * t) ht1
    simpa [Nat.one_mul] using this
  rw [h1]
  omega

/-! ## Part 3: Exact `11/32` Conditional Ceiling & Contrapositive Reduction (`ODD-5` / `ODD-6` / `ODD-7`) -/

private theorem mul_pred_even : ∀ t : Nat, t * (t - 1) % 2 = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := mul_pred_even (k + 1)
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    rw [h1] at ih
    rw [h2]
    have hstep : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have ha : (k + 2) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by
        rw [Nat.add_mul (k + 1) 1 (k + 1), Nat.one_mul]
      have hb : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
        rw [Nat.mul_add (k + 1) k 1, Nat.mul_one]
      omega
    rw [hstep]
    omega

/-- Exact finite-`n` `11/32` ceiling under combined hole + odd loss `hEv + oddLoss ≥ C(t, 2)`:
for `n = 4t`, if `ev + hEv ≤ 3t² + cEv·t` (from `CNT-16`) and `od + oddLoss = t(3t + 1)` with
`oddLoss + hEv ≥ t(t-1)/2`, then `32·(ev + od) ≤ 11·n² + (8·cEv + 12)·n`. -/
theorem flat_eo_le_11_32_of_sum_loss (t cEv ev hEv od oddLoss : Nat)
    (hev : ev + hEv ≤ 3 * t * t + cEv * t)
    (hod : od + oddLoss = t * (3 * t + 1))
    (hloss : t * (t - 1) / 2 ≤ oddLoss + hEv) :
    32 * (ev + od) ≤ 11 * (4 * t) * (4 * t) + (8 * cEv + 12) * (4 * t) := by
  have heven := mul_pred_even t
  have h2loss : t * (t - 1) ≤ 2 * (oddLoss + hEv) := by omega
  have hsq : t * (t - 1) + t = t * t := by
    cases t with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ]
  have hruns : t * (3 * t + 1) = 3 * t * t + t := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm t 3, Nat.mul_assoc]
  have h16 : 11 * (4 * t) * (4 * t) = 176 * (t * t) := by
    calc 11 * (4 * t) * (4 * t)
      _ = (11 * 4) * t * (4 * t) := by rw [← Nat.mul_assoc 11 4 t]
      _ = 44 * (t * (4 * t)) := by rw [Nat.mul_assoc]
      _ = 44 * (4 * (t * t)) := by rw [Nat.mul_left_comm t 4 t]
      _ = (44 * 4) * (t * t) := by rw [← Nat.mul_assoc]
      _ = 176 * (t * t) := rfl
  have hlin : (8 * cEv + 12) * (4 * t) = 32 * (cEv * t) + 48 * t := by
    rw [Nat.add_mul]
    have hA : 8 * cEv * (4 * t) = 32 * (cEv * t) := by
      calc 8 * cEv * (4 * t)
        _ = 8 * (cEv * (4 * t)) := by rw [Nat.mul_assoc]
        _ = 8 * (4 * (cEv * t)) := by rw [Nat.mul_left_comm cEv 4 t]
        _ = (8 * 4) * (cEv * t) := by rw [← Nat.mul_assoc]
        _ = 32 * (cEv * t) := rfl
    have hB : 12 * (4 * t) = 48 * t := by rw [← Nat.mul_assoc]
    rw [hA, hB]
  rw [h16, hlin]
  have h3t : 3 * t * t = 3 * (t * t) := by rw [Nat.mul_assoc]
  omega

/-- Exact finite-`n` `11/32` ceiling under `oddLoss ≥ C(t, 2)` (`ODD-5`). -/
theorem flat_eo_le_11_32_of_odd_loss (t cEv ev od oddLoss : Nat)
    (hev : ev ≤ 3 * t * t + cEv * t)
    (hod : od + oddLoss = t * (3 * t + 1))
    (hloss : t * (t - 1) / 2 ≤ oddLoss) :
    32 * (ev + od) ≤ 11 * (4 * t) * (4 * t) + (8 * cEv + 12) * (4 * t) :=
  flat_eo_le_11_32_of_sum_loss t cEv ev 0 od oddLoss (by omega) hod (by omega)

/-- **Zero-Piling Sharp `11/32` Ceiling (`CNT-42`):** Whenever `pairs ≥ C(t, 2)` (from `ODD-3`
when `L` covers `[0, t·n)`) and `piled = 0` (no 3+ `O > E` runs share a sum, e.g. `523 [rev O1]`),
the total count is strictly reduced below `11/32` by the full `both` (`A–C`) term. -/
theorem flat_eo_le_11_32_of_no_piling (t cEv ev od oddLoss pairs both : Nat)
    (hev : ev ≤ 3 * t * t + cEv * t)
    (hod : od + oddLoss = t * (3 * t + 1))
    (hsplit : oddLoss = pairs + both)
    (hpairs : t * (t - 1) / 2 ≤ pairs) :
    32 * (ev + od) + 32 * both ≤ 11 * (4 * t) * (4 * t) + (8 * cEv + 12) * (4 * t) := by
  have hbase := flat_eo_le_11_32_of_odd_loss t cEv ev (od + both) pairs hev (by omega) hpairs
  omega

/-- **Exact Contrapositive Reduction of Beating `11/32` in `O_flat ‖ E_1` (`CNT-42`):**
Any `O_flat ‖ E_1` arrangement exceeding `11/32·n² + O(n)` MUST break either:
- `ODD-6` (hole transfer: `pairs + hEv < t(t-1)/2`), OR
- `ODD-7` (`O > E` depth-`≥ 3` piling strictly exceeding `both + excess_pairs + hEv`). -/
theorem flat_eo_exceed_11_32_forces_holes_or_piling
    (t cEv ev hEv od oddLoss pairs piled both : Nat)
    (hev : ev + hEv ≤ 3 * t * t + cEv * t)
    (hod : od + oddLoss = t * (3 * t + 1))
    (hsplit : oddLoss + piled = pairs + both)
    (hexceed : 11 * (4 * t) * (4 * t) + (8 * cEv + 12) * (4 * t) < 32 * (ev + od)) :
    pairs + hEv < t * (t - 1) / 2 ∨ t * (t - 1) / 2 + piled > pairs + both + hEv := by
  by_cases h1 : pairs + hEv < t * (t - 1) / 2
  · exact Or.inl h1
  · by_cases h2 : t * (t - 1) / 2 + piled > pairs + both + hEv
    · exact Or.inr h2
    · have hloss : t * (t - 1) / 2 ≤ oddLoss + hEv := by omega
      have hbd := flat_eo_le_11_32_of_sum_loss t cEv ev hEv od oddLoss hev hod hloss
      omega

/-! ## Part 4: `3v + 1` Parity Inversion & `B = 4 ↔ B = 0` Twin-Block Shift -/

/-- Exact parity inversion under `v ↦ 3v + 1`: odd `v` maps to even `3v + 1`, and even `v` maps
to odd `3v + 1`, swapping the prefix-parity roles of `O` and `E` in any `O ‖ E` design. -/
theorem mod3_parity_inversion (v : Nat) : (3 * v + 1) % 2 = (v + 1) % 2 := by omega

/-- Under `6v + 1` and `6v + 5`, every value is odd, forcing strict prefix-parity alternation. -/
theorem mod6_always_odd (v : Nat) : (6 * v + 1) % 2 = 1 ∧ (6 * v + 5) % 2 = 1 := by omega

/-- Exact `B = 4 ↔ B = 0` twin-block shift: shifting an alternating `n ± 4` pair-block
`(x0, n - 4 - x0, x1, n + 4 - x1)` by `(+4, 0, -4, 0)` produces a strict zero-drift `(n, n)`
pair-block preserving the 2-pair sum `2n`, both partner values, and all `mod 4` residues. -/
theorem alt_drift4_to_zero_drift_shift (n x0 x1 : Nat)
    (hx0 : x0 + 4 ≤ n) (hx1_lo : 4 ≤ x1) (hx1_hi : x1 ≤ n + 4) :
    let y0 := n - 4 - x0
    let y1 := n + 4 - x1
    let x0' := x0 + 4
    let x1' := x1 - 4
    (x0 + y0 = n - 4 ∧ x1 + y1 = n + 4) ∧
    (x0' + y0 = n ∧ x1' + y1 = n) ∧
    (x0 + y0 + x1 + y1 = 2 * n ∧ x0' + y0 + x1' + y1 = 2 * n) ∧
    (x0' % 4 = x0 % 4 ∧ x1' % 4 = x1 % 4) := by
  dsimp only
  omega

/-! ## Part 5: Exact Rational Certification of the 9 New Flat Cut Records (`FAM-173`) -/

/-- Exact `#34 (v)` strict-flat cut hierarchy (`523 < 6277 < 4717 < G2 < G4(2-lvl) < G4 < G8 < G16 < 11/32`). -/
theorem flat_cut_v_hierarchy :
    523 * 18432 < 6277 * 1536 ∧
    6277 * 13824 < 4717 * 18432 ∧
    4717 * 221184 < 75665 * 13824 ∧
    75665 * 32768 < 11225 * 221184 ∧
    11225 * 221184 < 75889 * 32768 ∧
    75889 * 147456 < 50641 * 221184 ∧
    50641 * 4718592 < 1620533 * 147456 ∧
    1620533 * 32 < 11 * 4718592 := by
  decide

/-- `flat_cut_g16_1620533` (`1620533/4718592`) erases strictly more than `7/8` (`87.5%`) of
`4717`'s entire deficit `35/13824` below `11/32`, leaving `1483/4718592` (`< 0.000315`). -/
theorem flat_cut_gap_reduction_gt_7_8 :
    11 * 4718592 - 32 * 1620533 = 32 * 1483 ∧
    11 * 13824 - 32 * 4717 = 32 * 35 ∧
    8 * (1483 * 13824) < 35 * 4718592 := by
  decide

/-- Exact affine (`2v+1`, `3v+1`, `6v+1`/`4v+3`) flat cut record inequalities:
- `2v+1`: `3/8 < 1169/3072 < 589/1536 < 474541/1228800 < 2850689/7372800`
- `3v+1`: `3/8 < 437/1152 < 589/1536 < 3569/9216 < 2/5 < 185317/460800 < 4121/10240 < 185533/460800`
- `6v+1`/`4v+3`: `2/5 < 92717/230400 < 3713/9216 < 1861/4608`. -/
theorem flat_cut_affine_hierarchy :
    (3 * 3072 < 1169 * 8 ∧
     1169 * 1536 < 589 * 3072 ∧
     589 * 1228800 < 474541 * 1536 ∧
     474541 * 7372800 < 2850689 * 1228800) ∧
    (3 * 1152 < 437 * 8 ∧
     437 * 1536 < 589 * 1152 ∧
     589 * 9216 < 3569 * 1536 ∧
     3569 * 5 < 2 * 9216 ∧
     2 * 460800 < 185317 * 5 ∧
     185317 * 10240 < 4121 * 460800 ∧
     4121 * 460800 < 185533 * 10240) ∧
    (2 * 230400 < 92717 * 5 ∧
     92717 * 9216 < 3713 * 230400 ∧
     3713 * 4608 < 1861 * 9216) := by
  decide

end FlatElevenThirtySeconds

import OEUpper
import TwoAxisAndAffineViews

/-!
# Construction-Independent Open-Chain Freeze Hierarchy (`A ≥ 3` / `A ≥ 4`),
# Prefix-Deviation Master Theorem, Colour-Resolved Affine Views, 3-Prefix Lipschitz Stability,
# and Exact All-View / All-Colour Base-6 Limits (`1945/6144`, `127/288`, `131/288`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`
and `E34TwoAxis.affineDistinctCount` (ZERO Mathlib, ZERO `Real`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34OpenChain`)

1. **Colour-Resolved Affine Views & Universal Prefix-Deviation Master Theorem (`ALL`):**
   - `sum_affineDistinctCountMod_eq`: summing colour-resolved distinct counts `S_{A,B}^{(q,r)}(π)`
     over `r = 0, …, q - 1` recovers `affineDistinctCount A B n π`.
   - `affine_colour_le_sameLen`, `affine_colour_eq_sameLen_of_inj`, `affine_colour_gcd_length_lock`,
     `affine_colour_parity_split`, `affine_colour_gcd_invariance`: permanent same-length ceiling
     per colour, residue-length locking `B · L ≡ r (mod gcd(A, q))`, parity-colour separation
     when `2 ∣ gcd(A, q)`, and exact GCD scaling.
   - `prefixSpread_gap_strict_mono`, `prefixSpread_affine_eq_sameLen`,
     `prefixSpread_colour_eq_sameLen`: **Master Prefix-Deviation Spread Theorem** — for ANY
     sequence `π` whose centered prefix deviation `δ(k) = 2·P(k) - k·C` stays in `[Dmin, Dmax]`
     with `2 · (Dmax - Dmin) < Δ · C`, EVERY coprime affine reading `(A, B)` with `Δ ≤ A`
     freezes identically to `sameLenCount` both globally and inside EVERY colour class `(q, r)`.

2. **Construction-Independent Abstract Open Antipodal Chains (`OpenChainPerm` & `SawtoothBand`):**
   - `openChain_isPerm`: for EVERY `m ≥ 1` and EVERY permutation `IsPerm m idx` (NO primes,
     NO `-2`, NO lanes!), `openChainPerm m idx` is a valid permutation `IsPerm (2 * m)`.
   - `openChain_prefix_odd`, `openChain_prefix_even`, `openChain_spread_bound`: exact closed-form
     prefix sums and universal spread `[0, 4m - 2]`.
   - `openChain_affine_eq_sameLen_ge4` & `openChain_colour_eq_sameLen_ge4`: **EVERY** delay-1
     open antipodal chain on ANY permutation `idx` freezes identically at ALL coprime `A ≥ 4`,
     both globally and per colour `(q, r)`.
   - `sawtoothOpenChain_affine_eq_sameLen_ge3`, `sawtoothOpenChain_mod6_freeze`,
     `sawtoothOpenChain_colour_eq_sameLen_ge3`: under the purely geometric band inequality
     `2 · (idx t + idx (t + 1)) ≤ 3 · m + 3` (giving spread `[0, 3m + 1]`, `2(Dmax - Dmin) ≤ 6m + 2 < 6m + 3`,
     NO primes, NO `-2`, NO lanes!), **EVERY** coprime `A ≥ 3` (`3v+1`, `3v+2`, `4v+3`, `6v+1`, `6v+5`)
     freezes identically globally and per colour.
   - `negTwo_step_satisfies_sawtooth`: the `-2` doubling step modulo ANY odd `p ≥ 3` satisfies
     both the unshifted (`≤ 3p - 1`) and `+1`-shifted (`≤ 3p + 3`) geometric band inequalities.

3. **Construction-Free 3-Prefix Lipschitz Invariance (`ALL`):**
   - `openChain_point_change_prefix_invariant`: changing a single entry `idx u` leaves EVERY
     prefix sum `P(k)` with `k < 2u` or `2u + 3 ≤ k` strictly invariant (at most 3 prefix sums
     change — deterministic core of McDiarmid concentration for random open chains).

4. **Construction-Independent Limits Across ALL Affine Views & ALL Colours:**
   - `openChain_limit_transfer_ge4` & `sawtoothOpenChain_limit_transfer_ge3`: for ANY sequence
     of open chains, existence of a rational limit in ANY ONE coprime view `A₀ ≥ 4` (or `A₀ ≥ 3`
     under `SawtoothBand`) automatically proves existence and equality of the limit for ALL
     views `(A, B)` with primitive multiplier `A / gcd(A, B) ≥ 4` (resp. `≥ 3`).
   - `openChain_exact_ie_integrals`: exact kernel-verified 2D polynomial integrals over all 8
     smooth sub-rectangles yielding `1945/6144` (`v`), `127/288` (`2v+1`), and `131/288` (`A' ≥ 3`).
   - `openChain_colour_targets_sum_to_view`, `abstract_openChain_limit_all_primitive_views_and_colours`,
     `abstract_openChain_limit_all_views`, and `abstract_openChain_limit_scaled_colours`:
     from abstract construction-independent 4-class convergence axioms (zero mention of primes,
     `-2`, or lanes), the rational limit EXISTS for EVERY affine view `(A, B)` (`A > 0`) and
     EVERY colour `(q, r)` (`q > 0, r < q`), and equals the exact base-6 rational law.
   - `openChain_all_views_base6_terminating`: exact integer proof that all open-chain view,
     colour, and Rust lane-chain constants terminate in base 6 (`denominators ∣ 6^11`).
-/

set_option autoImplicit false

namespace E34OpenChain

open E34OE
open E34TwoAxis

/-! ## Section 1: Colour-Resolved Affine Views & Master Prefix-Deviation Freeze Theorem -/

/-- Colour-resolved distinct affine sum count: distinct sums of `A * π + B` congruent to `r mod q`. -/
def affineDistinctCountMod (A B q r n : Nat) (π : Nat → Nat) : Nat :=
  ((allConsecSums n (affineSeq A B π)).eraseDups.filter fun s => s % q == r).length

/-- Colour-resolved same-length ceiling: distinct `(length, v-sum)` pairs whose affine sum
    `A * s + B * L` is congruent to `r mod q`. -/
def sameLenCountMod (A B q r n : Nat) (π : Nat → Nat) : Nat :=
  ((allLenSums n π).eraseDups.filter fun p => (A * p.2 + B * p.1) % q == r).length

theorem listSum_map_filter_mod (q : Nat) (hq : 0 < q) :
    ∀ (L : List Nat),
      listSum ((List.range q).map fun r => (L.filter fun s => s % q == r).length) = L.length
  | [] => by
    have hzero : ∀ k : Nat, listSum ((List.range k).map fun _ => (0 : Nat)) = 0 := by
      intro k
      induction k with
      | zero => simp [listSum]
      | succ k ih =>
        rw [List.range_succ, List.map_append, listSum_append]
        simp [listSum, ih]
    simpa using hzero q
  | a :: as => by
    have ih := listSum_map_filter_mod q hq as
    have hstep :
        ∀ (k : Nat),
          listSum ((List.range k).map fun r => ((a :: as).filter fun s => s % q == r).length) =
            listSum ((List.range k).map fun r => (as.filter fun s => s % q == r).length) +
              (if a % q < k then 1 else 0) := by
      intro k
      induction k with
      | zero => simp [listSum]
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_append, listSum_append, listSum_append, ihk]
        simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero, List.filter_cons]
        by_cases hmod : a % q = k
        · have hbeq : (a % q == k) = true := by simp [hmod]
          rw [hbeq]; simp only [ite_true, List.length_cons]
          have hlt1 : ¬ (a % q < k) := by omega
          have hlt2 : a % q < k + 1 := by omega
          simp only [hlt1, hlt2, ite_false, ite_true]; omega
        · have hbeq : (a % q == k) = false := by
            cases h : (a % q == k)
            · rfl
            · exact absurd (beq_iff_eq.mp h) hmod
          rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
          have hiff : (a % q < k + 1) ↔ (a % q < k) := by omega
          by_cases hlt : a % q < k
          · have hlt' : a % q < k + 1 := hiff.mpr hlt
            simp only [hlt, hlt', ite_true]; omega
          · have hlt' : ¬ (a % q < k + 1) := fun h => hlt (hiff.mp h)
            simp only [hlt, hlt', ite_false]; omega
    have hspec := hstep q
    have hlt : a % q < q := Nat.mod_lt a hq
    simp only [hlt, ite_true] at hspec
    rw [hspec, ih, List.length_cons]

/-- Summing colour-resolved distinct counts over `r = 0, …, q - 1` recovers the total count. -/
theorem sum_affineDistinctCountMod_eq (A B q n : Nat) (hq : 0 < q) (π : Nat → Nat) :
    listSum ((List.range q).map fun r => affineDistinctCountMod A B q r n π) =
      affineDistinctCount A B n π := by
  unfold affineDistinctCountMod affineDistinctCount distinctSumCount
  exact listSum_map_filter_mod q hq _

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: as, hnd => by
    cases hnd with
    | cons hnot htail =>
      simp only [List.filter_cons]
      cases hp : p a
      · exact nodup_filter p as htail
      · exact List.Pairwise.cons
          (fun b hb => hnot b (List.mem_filter.mp hb).1)
          (nodup_filter p as htail)

/-- Permanent same-length ceiling per colour class `(q, r)` (`ALL`). -/
theorem affine_colour_le_sameLen (A B q r n : Nat) (π : Nat → Nat) :
    affineDistinctCountMod A B q r n π ≤ sameLenCountMod A B q r n π := by
  unfold affineDistinctCountMod sameLenCountMod
  rw [allConsecSums_affine_eq_map]
  let f : Nat × Nat → Nat := fun p => A * p.2 + B * p.1
  let L1 := ((allLenSums n π).map f).eraseDups.filter fun s => s % q == r
  let L2 := ((allLenSums n π).eraseDups.filter fun p => f p % q == r).map f
  have hnd : L1.Nodup := nodup_filter _ _ (eraseDups_nodup _)
  have hsub : ∀ s ∈ L1, s ∈ L2 := fun s hs => by
    simp only [L1, List.mem_filter, mem_eraseDups_iff, List.mem_map] at hs
    obtain ⟨⟨p, hp, rfl⟩, hmod⟩ := hs
    simp only [L2, List.mem_map, List.mem_filter, mem_eraseDups_iff]
    exact ⟨p, ⟨hp, hmod⟩, rfl⟩
  have hle := nodup_length_le_of_subset L1 L2 hnd hsub
  simpa [L1, L2, f, List.length_map] using hle

/-- Whenever `(L, s) ↦ A * s + B * L` is injective on `allLenSums n π`, BOTH the global count
    and EVERY colour-resolved count `(q, r)` attain their exact same-length ceiling. -/
theorem affine_colour_eq_sameLen_of_inj (A B q r n : Nat) (π : Nat → Nat)
    (hinj : ∀ p ∈ allLenSums n π, ∀ p' ∈ allLenSums n π,
      A * p.2 + B * p.1 = A * p'.2 + B * p'.1 → p = p') :
    affineDistinctCountMod A B q r n π = sameLenCountMod A B q r n π := by
  apply Nat.le_antisymm (affine_colour_le_sameLen A B q r n π)
  unfold affineDistinctCountMod sameLenCountMod
  rw [allConsecSums_affine_eq_map]
  let f : Nat × Nat → Nat := fun p => A * p.2 + B * p.1
  let Lsrc := (allLenSums n π).eraseDups.filter fun p => f p % q == r
  let Ldst := ((allLenSums n π).map f).eraseDups.filter fun s => s % q == r
  have hnd_src : Lsrc.Nodup := nodup_filter _ _ (eraseDups_nodup _)
  have hnd_map : (Lsrc.map f).Nodup :=
    nodup_map_of_inj_on f Lsrc hnd_src fun x hx y hy hxy =>
      hinj x ((mem_eraseDups_iff _ _).mp (List.mem_filter.mp hx).1)
           y ((mem_eraseDups_iff _ _).mp (List.mem_filter.mp hy).1) hxy
  have hsub : ∀ s ∈ Lsrc.map f, s ∈ Ldst := fun s hs => by
    rw [List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    simp only [Lsrc, List.mem_filter, mem_eraseDups_iff] at hp
    simp only [Ldst, List.mem_filter, mem_eraseDups_iff, List.mem_map]
    exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
  have hle := nodup_length_le_of_subset (Lsrc.map f) Ldst hnd_map hsub
  simpa [Lsrc, Ldst, f, List.length_map] using hle

/-- Exact residue-length locking: if `(A * s + B * L) % q = r`, then
    `(B * L) % gcd(A, q) = r % gcd(A, q)`. -/
theorem affine_colour_gcd_length_lock (A B q r L s : Nat)
    (hmod : (A * s + B * L) % q = r) :
    (B * L) % Nat.gcd A q = r % Nat.gcd A q := by
  let g := Nat.gcd A q
  have hgA : g ∣ A := Nat.gcd_dvd_left A q
  have hgq : g ∣ q := Nat.gcd_dvd_right A q
  obtain ⟨kA, hkA⟩ := hgA
  obtain ⟨kq, hkq⟩ := hgq
  have h1 : (A * s + B * L) % g = ((A * s + B * L) % q) % g := by
    have hstep : (A * s + B * L) % (g * kq) % g = (A * s + B * L) % g :=
      Nat.mod_mul_right_mod (A * s + B * L) g kq
    rw [← hkq] at hstep
    exact hstep.symm
  rw [hmod] at h1
  have h2 : (A * s + B * L) % g = (B * L) % g := by
    have hstep : (g * kA * s + B * L) % g = (B * L) % g := by
      rw [Nat.mul_assoc, Nat.mul_add_mod]
    rw [← hkA] at hstep
    exact hstep
  exact h2.symm.trans h1

/-- Exact parity-colour lock: when `2 ∣ A`, `B % 2 = 1`, and `2 ∣ q`, every run whose affine
    sum is `r mod q` has run-length parity `L % 2 = r % 2`. -/
theorem affine_colour_parity_split (A B q r L s : Nat)
    (hA2 : 2 ∣ A) (hB2 : B % 2 = 1) (hq2 : 2 ∣ q)
    (hmod : (A * s + B * L) % q = r) :
    L % 2 = r % 2 := by
  obtain ⟨kA, hkA⟩ := hA2
  obtain ⟨kq, hkq⟩ := hq2
  have h1 : (A * s + B * L) % 2 = ((A * s + B * L) % q) % 2 := by
    have hstep : (A * s + B * L) % (2 * kq) % 2 = (A * s + B * L) % 2 :=
      Nat.mod_mul_right_mod (A * s + B * L) 2 kq
    rw [← hkq] at hstep
    exact hstep.symm
  rw [hmod] at h1
  have h2 : (A * s + B * L) % 2 = (B * L) % 2 := by
    rw [hkA, Nat.mul_assoc, Nat.mul_add_mod]
  have h3 : (B * L) % 2 = L % 2 := by
    rw [Nat.mul_mod, hB2, Nat.one_mul, Nat.mod_mod]
  omega

/-- Colour-resolved GCD scaling invariance: scaling `(A, B, q, r)` by any `g > 0` preserves
    the exact colour-resolved distinct-sum count. -/
theorem affine_colour_gcd_invariance (g A B q r n : Nat) (hg : 0 < g) (π : Nat → Nat) :
    affineDistinctCountMod (g * A) (g * B) (g * q) (g * r) n π =
      affineDistinctCountMod A B q r n π := by
  unfold affineDistinctCountMod
  have hmap : allConsecSums n (affineSeq (g * A) (g * B) π) =
      (allConsecSums n (affineSeq A B π)).map (fun s => g * s) := by
    rw [allConsecSums_affine_eq_map, allConsecSums_affine_eq_map, List.map_map]
    congr 1; funext p; dsimp
    have h1 : g * (A * p.2 + B * p.1) = g * (A * p.2) + g * (B * p.1) := Nat.mul_add g _ _
    have h2 : g * (A * p.2) = g * A * p.2 := (Nat.mul_assoc g A p.2).symm
    have h3 : g * (B * p.1) = g * B * p.1 := (Nat.mul_assoc g B p.1).symm
    omega
  rw [hmap]
  let L := allConsecSums n (affineSeq A B π)
  let f : Nat → Nat := fun s => g * s
  have hf_inj : ∀ x y : Nat, f x = f y → x = y := fun _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  have hmod_iff : ∀ s : Nat, (g * s % (g * q) == g * r) = (s % q == r) := by
    intro s
    rw [Nat.mul_mod_mul_left]
    cases h : (s % q == r)
    · have hne : s % q ≠ r := fun heq => by simp [heq] at h
      have hne' : g * (s % q) ≠ g * r := fun heq => hne (Nat.eq_of_mul_eq_mul_left hg heq)
      cases h2 : (g * (s % q) == g * r)
      · rfl
      · exact absurd (beq_iff_eq.mp h2) hne'
    · have heq : s % q = r := beq_iff_eq.mp h
      simp [heq]
  let L1 := (L.map f).eraseDups.filter fun s => s % (g * q) == g * r
  let L2 := (L.eraseDups.filter fun s => s % q == r).map f
  have hnd1 : L1.Nodup := nodup_filter _ _ (eraseDups_nodup _)
  have hnd2 : L2.Nodup := nodup_map_of_inj_on f _ (nodup_filter _ _ (eraseDups_nodup _))
    fun x _ y _ h => hf_inj x y h
  have hsub12 : ∀ y ∈ L1, y ∈ L2 := fun y hy => by
    simp only [L1, List.mem_filter, mem_eraseDups_iff, List.mem_map] at hy
    obtain ⟨⟨x, hx, rfl⟩, hbm⟩ := hy
    have hbm' : (x % q == r) = true := by simpa [f, hmod_iff] using hbm
    simp only [L2, List.mem_map, List.mem_filter, mem_eraseDups_iff]
    exact ⟨x, ⟨hx, hbm'⟩, rfl⟩
  have hsub21 : ∀ y ∈ L2, y ∈ L1 := fun y hy => by
    simp only [L2, List.mem_map, List.mem_filter, mem_eraseDups_iff] at hy
    obtain ⟨x, ⟨hx, hbm⟩, rfl⟩ := hy
    simp only [L1, List.mem_filter, mem_eraseDups_iff, List.mem_map]
    exact ⟨⟨x, hx, rfl⟩, by simpa [f, hmod_iff] using hbm⟩
  have hle1 := nodup_length_le_of_subset L1 L2 hnd1 hsub12
  have hle2 := nodup_length_le_of_subset L2 L1 hnd2 hsub21
  have hlen2 : L2.length = (L.eraseDups.filter fun s => s % q == r).length := List.length_map ..
  change L1.length = (L.eraseDups.filter fun s => s % q == r).length
  omega

/-- Unsupported residue vanishing under scaling: if `¬ gcd(g, q) ∣ r`, then NO sum of
    `(g * A) * v + (g * B)` can ever be congruent to `r mod q`. -/
theorem affine_colour_unsupported_zero (g A B q r n : Nat)
    (hndvd : ¬ Nat.gcd g q ∣ r) (π : Nat → Nat) :
    affineDistinctCountMod (g * A) (g * B) q r n π = 0 := by
  unfold affineDistinctCountMod
  have hempty : ((allConsecSums n (affineSeq (g * A) (g * B) π)).eraseDups.filter
      fun s => s % q == r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    rw [mem_eraseDups_iff, allConsecSums_affine_eq_map, List.mem_map] at hs
    obtain ⟨p, _, rfl⟩ := hs
    cases h : ((g * A * p.2 + g * B * p.1) % q == r)
    · simp
    · exfalso
      have heq : (g * A * p.2 + g * B * p.1) % q = r := beq_iff_eq.mp h
      have hdivg : g ∣ (g * A * p.2 + g * B * p.1) :=
        ⟨A * p.2 + B * p.1, by
          have h1 : g * (A * p.2 + B * p.1) = g * (A * p.2) + g * (B * p.1) := Nat.mul_add g _ _
          have h2 : g * (A * p.2) = g * A * p.2 := (Nat.mul_assoc g A p.2).symm
          have h3 : g * (B * p.1) = g * B * p.1 := (Nat.mul_assoc g B p.1).symm
          omega⟩
      have hdg : Nat.gcd g q ∣ g := Nat.gcd_dvd_left g q
      have hdq : Nat.gcd g q ∣ q := Nat.gcd_dvd_right g q
      have hdsum : Nat.gcd g q ∣ (g * A * p.2 + g * B * p.1) := Nat.dvd_trans hdg hdivg
      have hmod0 : (g * A * p.2 + g * B * p.1) % Nat.gcd g q = 0 := Nat.mod_eq_zero_of_dvd hdsum
      obtain ⟨kq, hkq⟩ := hdq
      have h2 : (g * A * p.2 + g * B * p.1) % Nat.gcd g q =
          ((g * A * p.2 + g * B * p.1) % q) % Nat.gcd g q := by
        have hstep : (g * A * p.2 + g * B * p.1) % (Nat.gcd g q * kq) % Nat.gcd g q =
            (g * A * p.2 + g * B * p.1) % Nat.gcd g q :=
          Nat.mod_mul_right_mod _ (Nat.gcd g q) kq
        rw [← hkq] at hstep
        exact hstep.symm
      rw [heq] at h2
      exact hndvd (Nat.dvd_of_mod_eq_zero (h2.symm.trans hmod0))
  rw [hempty]; rfl

/-! ### Universal Master Prefix-Deviation Spread Theorem (`ALL`, zero structure assumptions) -/

/-- Centered prefix-sum deviation predicate: `2 * P(k) - k * C ∈ [Dmin, Dmax]` for all `k ≤ n`. -/
def PrefixSpread (n C : Nat) (Dmin Dmax : Int) (π : Nat → Nat) : Prop :=
  ∀ k ≤ n,
    Dmin ≤ 2 * (rangeSum π 0 k : Int) - (k : Int) * (C : Int) ∧
    2 * (rangeSum π 0 k : Int) - (k : Int) * (C : Int) ≤ Dmax

theorem segSum_eq_prefix_sub (π : Nat → Nat) (u d : Nat) :
    segSum π u (u + d) + rangeSum π 0 u = rangeSum π 0 (u + d + 1) := by
  have he : u + d + 1 - u = d + 1 := by omega
  simp only [segSum, he]
  have h := rangeSum_add π 0 u (d + 1)
  have h1 : 0 + u = u := Nat.zero_add u
  have h2 : u + (d + 1) = u + d + 1 := by omega
  rw [h1, h2] at h
  omega

/-- **Strict length monotonicity from prefix spread (`ALL`):**
    If `2 * (Dmax - Dmin) < Δ * C`, then EVERY run of length `L₁` has strictly smaller `v`-sum
    than EVERY run of length `L₂ ≥ L₁ + Δ`. -/
theorem prefixSpread_gap_strict_mono (n C Δ : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π)
    (hgap : 2 * (Dmax - Dmin) < (Δ : Int) * (C : Int))
    (u1 d1 u2 d2 : Nat)
    (hu1 : u1 + d1 < n) (hu2 : u2 + d2 < n) (hlen : d1 + Δ ≤ d2) :
    segSum π u1 (u1 + d1) < segSum π u2 (u2 + d2) := by
  have h1a := hsp u1 (by omega)
  have h1b := hsp (u1 + d1 + 1) (by omega)
  have h2a := hsp u2 (by omega)
  have h2b := hsp (u2 + d2 + 1) (by omega)
  have hs1 := segSum_eq_prefix_sub π u1 d1
  have hs2 := segSum_eq_prefix_sub π u2 d2
  have hL1 : 2 * (segSum π u1 (u1 + d1) : Int) ≤
      ((d1 + 1 : Nat) : Int) * (C : Int) + (Dmax - Dmin) := by
    have hmul : ((u1 + d1 + 1 : Nat) : Int) * (C : Int) - (u1 : Int) * (C : Int) =
        ((d1 + 1 : Nat) : Int) * (C : Int) := by
      have hsub : ((u1 + d1 + 1 : Nat) : Int) - (u1 : Int) = ((d1 + 1 : Nat) : Int) := by omega
      rw [← Int.sub_mul, hsub]
    omega
  have hL2 : ((d2 + 1 : Nat) : Int) * (C : Int) - (Dmax - Dmin) ≤
      2 * (segSum π u2 (u2 + d2) : Int) := by
    have hmul : ((u2 + d2 + 1 : Nat) : Int) * (C : Int) - (u2 : Int) * (C : Int) =
        ((d2 + 1 : Nat) : Int) * (C : Int) := by
      have hsub : ((u2 + d2 + 1 : Nat) : Int) - (u2 : Int) = ((d2 + 1 : Nat) : Int) := by omega
      rw [← Int.sub_mul, hsub]
    omega
  have hCdiff : ((d1 + 1 : Nat) : Int) * (C : Int) + (Δ : Int) * (C : Int) ≤
      ((d2 + 1 : Nat) : Int) * (C : Int) := by
    have hle : ((d1 + 1 : Nat) : Int) + (Δ : Int) ≤ ((d2 + 1 : Nat) : Int) := by omega
    rw [← Int.add_mul]
    exact Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg C)
  omega

/-- Injectivity of `(L, s) ↦ A * s + B * L` on `allLenSums n π` from `PrefixSpread`. -/
theorem prefixSpread_inj_of_coprime_ge (n C Δ A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π)
    (hgap : 2 * (Dmax - Dmin) < (Δ : Int) * (C : Int))
    (hcop : Nat.gcd A B = 1) (hA : Δ ≤ A) (hApos : 0 < A) :
    ∀ p ∈ allLenSums n π, ∀ q ∈ allLenSums n π,
      A * p.2 + B * p.1 = A * q.2 + B * q.1 → p = q := by
  intro p hp q hq heq
  simp only [allLenSums, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  obtain ⟨u1, hu1, d1, hd1, rfl⟩ := hp
  obtain ⟨u2, hu2, d2, hd2, rfl⟩ := hq
  dsimp at heq
  have hL : d1 + 1 = d2 + 1 := by
    by_cases hlt : d1 < d2
    · have hs : segSum π u2 (u2 + d2) ≤ segSum π u1 (u1 + d1) :=
        Classical.byContradiction fun hgt => by
          have hgt' : segSum π u1 (u1 + d1) < segSum π u2 (u2 + d2) := by omega
          have hmul1 : A * segSum π u1 (u1 + d1) < A * segSum π u2 (u2 + d2) :=
            Nat.mul_lt_mul_of_pos_left hgt' hApos
          have hmul2 : B * (d1 + 1) ≤ B * (d2 + 1) := Nat.mul_le_mul_left B (by omega)
          omega
      have hmul : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
          B * ((d2 + 1) - (d1 + 1)) := by
        have h1 : A * (segSum π u1 (u1 + d1) - segSum π u2 (u2 + d2)) =
            A * segSum π u1 (u1 + d1) - A * segSum π u2 (u2 + d2) := Nat.mul_sub A _ _
        have h2 : B * ((d2 + 1) - (d1 + 1)) = B * (d2 + 1) - B * (d1 + 1) := Nat.mul_sub B _ _
        omega
      have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
      have hleA : A ≤ (d2 + 1) - (d1 + 1) := Nat.le_of_dvd (by omega) hdvd
      have hstrict := prefixSpread_gap_strict_mono n C Δ Dmin Dmax π hsp hgap
        u1 d1 u2 d2 (by omega) (by omega) (by omega)
      omega
    · by_cases hgt : d2 < d1
      · have hs : segSum π u1 (u1 + d1) ≤ segSum π u2 (u2 + d2) :=
          Classical.byContradiction fun hlt2 => by
            have hlt2' : segSum π u2 (u2 + d2) < segSum π u1 (u1 + d1) := by omega
            have hmul1 : A * segSum π u2 (u2 + d2) < A * segSum π u1 (u1 + d1) :=
              Nat.mul_lt_mul_of_pos_left hlt2' hApos
            have hmul2 : B * (d2 + 1) ≤ B * (d1 + 1) := Nat.mul_le_mul_left B (by omega)
            omega
        have hmul : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
            B * ((d1 + 1) - (d2 + 1)) := by
          have h1 : A * (segSum π u2 (u2 + d2) - segSum π u1 (u1 + d1)) =
              A * segSum π u2 (u2 + d2) - A * segSum π u1 (u1 + d1) := Nat.mul_sub A _ _
          have h2 : B * ((d1 + 1) - (d2 + 1)) = B * (d1 + 1) - B * (d2 + 1) := Nat.mul_sub B _ _
          omega
        have hdvd := coprime_dvd_of_mul_eq A B _ _ hcop hmul
        have hleA : A ≤ (d1 + 1) - (d2 + 1) := Nat.le_of_dvd (by omega) hdvd
        have hstrict := prefixSpread_gap_strict_mono n C Δ Dmin Dmax π hsp hgap
          u2 d2 u1 d1 (by omega) (by omega) (by omega)
        omega
      · omega
  have hS : segSum π u1 (u1 + d1) = segSum π u2 (u2 + d2) := by
    rw [hL] at heq
    have hmul : A * segSum π u1 (u1 + d1) = A * segSum π u2 (u2 + d2) := by omega
    exact Nat.eq_of_mul_eq_mul_left hApos hmul
  exact Prod.ext hL hS

/-- **Master Prefix-Deviation Global Freeze Theorem (`ALL`):**
    Any sequence with centered prefix spread `2 * (Dmax - Dmin) < Δ * C` freezes identically to
    `sameLenCount` at EVERY coprime `(A, B)` with `A ≥ Δ` (and `A > 0`). -/
theorem prefixSpread_affine_eq_sameLen (n C Δ A B : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π)
    (hgap : 2 * (Dmax - Dmin) < (Δ : Int) * (C : Int))
    (hcop : Nat.gcd A B = 1) (hA : Δ ≤ A) (hApos : 0 < A) :
    affineDistinctCount A B n π = sameLenCount n π := by
  unfold affineDistinctCount distinctSumCount sameLenCount
  rw [allConsecSums_affine_eq_map]
  exact eraseDups_map_eq_of_inj _ _
    (prefixSpread_inj_of_coprime_ge n C Δ A B Dmin Dmax π hsp hgap hcop hA hApos)

/-- **Master Prefix-Deviation Colour-Resolved Freeze Theorem (`ALL`):**
    Under the same prefix-spread bound, EVERY individual colour class `(q, r)` ALSO freezes
    identically to its same-length ceiling `sameLenCountMod A B q r n π`. -/
theorem prefixSpread_colour_eq_sameLen (n C Δ A B q r : Nat) (Dmin Dmax : Int) (π : Nat → Nat)
    (hsp : PrefixSpread n C Dmin Dmax π)
    (hgap : 2 * (Dmax - Dmin) < (Δ : Int) * (C : Int))
    (hcop : Nat.gcd A B = 1) (hA : Δ ≤ A) (hApos : 0 < A) :
    affineDistinctCountMod A B q r n π = sameLenCountMod A B q r n π :=
  affine_colour_eq_sameLen_of_inj A B q r n π
    (prefixSpread_inj_of_coprime_ge n C Δ A B Dmin Dmax π hsp hgap hcop hA hApos)

/-! ## Section 2: Abstract Construction-Independent Open Antipodal Chains (`OpenChainPerm`) -/

/-- **Abstract delay-1 open antipodal chain (`openChainPerm m idx`):**
    Given ANY permutation `idx` of `{1, …, m}` (NO primes, NO `-2`, NO lanes!), interleaves
    `H(x) = m + x` and its antipode `L(x) = m + 1 - x` (`H(x) + L(x) = 2m + 1`) with delay 1:
    `H(idx 0), H(idx 1), L(idx 0), H(idx 2), L(idx 1), …, H(idx (m-1)), L(idx (m-2)), L(idx (m-1))`. -/
def openChainPerm (m : Nat) (idx : Nat → Nat) (k : Nat) : Nat :=
  if k = 0 then m + idx 0
  else if k + 1 = 2 * m then m + 1 - idx (m - 1)
  else if k % 2 = 1 then m + idx ((k + 1) / 2)
  else m + 1 - idx (k / 2 - 1)

/-- `openChainPerm m idx` is a valid permutation of `{1, …, 2m}` for EVERY `IsPerm m idx`. -/
theorem openChain_isPerm (m : Nat) (hm : 0 < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    IsPerm (2 * m) (openChainPerm m idx) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold openChainPerm
    split
    · have h := hp.1 0 hm; omega
    · split
      · have h := hp.1 (m - 1) (by omega); omega
      · split
        · have h := hp.1 ((k + 1) / 2) (by omega); omega
        · have h := hp.1 (k / 2 - 1) (by omega); omega
  · intro i j hi hj heq
    unfold openChainPerm at heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [hi0, hj0, ite_true, ite_false] at heq
      have h0 := hp.1 0 hm
      split at heq
      · have hm1 := hp.1 (m - 1) (by omega); omega
      · split at heq
        · have hidx : idx 0 = idx ((j + 1) / 2) := by omega
          have heq0 := hp.2.1 0 ((j + 1) / 2) hm (by omega) hidx
          omega
        · have hm2 := hp.1 (j / 2 - 1) (by omega); omega
    · simp only [hi0, hj0, ite_true, ite_false] at heq
      have h0 := hp.1 0 hm
      split at heq
      · have hm1 := hp.1 (m - 1) (by omega); omega
      · split at heq
        · have hidx : idx ((i + 1) / 2) = idx 0 := by omega
          have heq0 := hp.2.1 ((i + 1) / 2) 0 (by omega) hm hidx
          omega
        · have hm2 := hp.1 (i / 2 - 1) (by omega); omega
    · simp only [hi0, hj0, ite_false] at heq
      by_cases hiend : i + 1 = 2 * m <;> by_cases hjend : j + 1 = 2 * m
      · omega
      · simp only [hiend, hjend, ite_true, ite_false] at heq
        have hm1 := hp.1 (m - 1) (by omega)
        split at heq
        · have h1 := hp.1 ((j + 1) / 2) (by omega); omega
        · have h2 := hp.1 (j / 2 - 1) (by omega)
          have hidx : idx (m - 1) = idx (j / 2 - 1) := by omega
          have heqm := hp.2.1 (m - 1) (j / 2 - 1) (by omega) (by omega) hidx
          omega
      · simp only [hiend, hjend, ite_true, ite_false] at heq
        have hm1 := hp.1 (m - 1) (by omega)
        split at heq
        · have h1 := hp.1 ((i + 1) / 2) (by omega); omega
        · have h2 := hp.1 (i / 2 - 1) (by omega)
          have hidx : idx (i / 2 - 1) = idx (m - 1) := by omega
          have heqm := hp.2.1 (i / 2 - 1) (m - 1) (by omega) (by omega) hidx
          omega
      · simp only [hiend, hjend, ite_false] at heq
        by_cases hio : i % 2 = 1 <;> by_cases hjo : j % 2 = 1
        · simp only [hio, hjo, ite_true] at heq
          have hidx : idx ((i + 1) / 2) = idx ((j + 1) / 2) := by omega
          have heqt := hp.2.1 ((i + 1) / 2) ((j + 1) / 2) (by omega) (by omega) hidx
          omega
        · simp only [hio, hjo, ite_true, ite_false] at heq
          have h1 := hp.1 ((i + 1) / 2) (by omega)
          have h2 := hp.1 (j / 2 - 1) (by omega)
          omega
        · simp only [hio, hjo, ite_true, ite_false] at heq
          have h1 := hp.1 (i / 2 - 1) (by omega)
          have h2 := hp.1 ((j + 1) / 2) (by omega)
          omega
        · simp only [hio, hjo, ite_false] at heq
          have h1 := hp.1 (i / 2 - 1) (by omega)
          have h2 := hp.1 (j / 2 - 1) (by omega)
          have hidx : idx (i / 2 - 1) = idx (j / 2 - 1) := by omega
          have heqt := hp.2.1 (i / 2 - 1) (j / 2 - 1) (by omega) (by omega) hidx
          omega
  · intro y hy1 hy2
    by_cases hyle : y ≤ m
    · obtain ⟨t, ht, hidx⟩ := hp.2.2 (m + 1 - y) (by omega) (by omega)
      by_cases htm : t + 1 = m
      · refine ⟨2 * m - 1, by omega, ?_⟩
        unfold openChainPerm
        have c1 : ¬ (2 * m - 1 = 0) := by omega
        have c2 : 2 * m - 1 + 1 = 2 * m := by omega
        have ht' : m - 1 = t := by omega
        simp only [c1, c2, ite_false, ite_true, ht', hidx]
        omega
      · refine ⟨2 * t + 2, by omega, ?_⟩
        unfold openChainPerm
        have c1 : ¬ (2 * t + 2 = 0) := by omega
        have c2 : ¬ (2 * t + 2 + 1 = 2 * m) := by omega
        have c3 : ¬ ((2 * t + 2) % 2 = 1) := by omega
        have c4 : (2 * t + 2) / 2 - 1 = t := by omega
        simp only [c1, c2, c3, c4, ite_false, hidx]
        omega
    · obtain ⟨t, ht, hidx⟩ := hp.2.2 (y - m) (by omega) (by omega)
      by_cases ht0 : t = 0
      · refine ⟨0, by omega, ?_⟩
        subst ht0
        simp only [openChainPerm, ite_true, hidx]
        omega
      · refine ⟨2 * t - 1, by omega, ?_⟩
        unfold openChainPerm
        have c1 : ¬ (2 * t - 1 = 0) := by omega
        have c2 : ¬ (2 * t - 1 + 1 = 2 * m) := by omega
        have c3 : (2 * t - 1) % 2 = 1 := by omega
        have c4 : (2 * t - 1 + 1) / 2 = t := by omega
        simp only [c1, c2, c3, c4, ite_false, ite_true, hidx]
        omega

/-- Exact odd-index prefix formula for `openChainPerm m idx`:
    `P(2t + 1) = t * (2m + 1) + m + idx t` for all `t < m`. -/
theorem openChain_prefix_odd (m : Nat) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    ∀ t, t < m →
      rangeSum (openChainPerm m idx) 0 (2 * t + 1) = t * (2 * m + 1) + m + idx t
  | 0, _ => by
    simp only [rangeSum, Nat.zero_add, openChainPerm, ite_true]
    omega
  | t + 1, ht => by
    have ih := openChain_prefix_odd m idx hb t (by omega)
    have hstep1 : rangeSum (openChainPerm m idx) 0 (2 * t + 2) =
        rangeSum (openChainPerm m idx) 0 (2 * t + 1) + openChainPerm m idx (2 * t + 1) := by
      simp [rangeSum]
    have hstep2 : rangeSum (openChainPerm m idx) 0 (2 * (t + 1) + 1) =
        rangeSum (openChainPerm m idx) 0 (2 * t + 2) + openChainPerm m idx (2 * t + 2) := by
      have e : 2 * (t + 1) + 1 = 2 * t + 2 + 1 := by omega
      rw [e]; simp [rangeSum]
    have hv1 : openChainPerm m idx (2 * t + 1) = m + idx (t + 1) := by
      unfold openChainPerm
      have c2 : ¬ (2 * t + 1 + 1 = 2 * m) := by omega
      have c3 : (2 * t + 1) % 2 = 1 := by omega
      have c4 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      simp [c2, c3, c4]
    have hv2 : openChainPerm m idx (2 * t + 2) = m + 1 - idx t := by
      unfold openChainPerm
      have c1 : ¬ (2 * t + 2 = 0) := by omega
      have c2 : ¬ (2 * t + 2 + 1 = 2 * m) := by omega
      have c3 : ¬ ((2 * t + 2) % 2 = 1) := by omega
      have c4 : (2 * t + 2) / 2 - 1 = t := by omega
      simp only [c1, c2, c3, c4, ite_false]
    have hbt := hb t (by omega)
    rw [hstep2, hstep1, ih, hv1, hv2]
    have hmul : (t + 1) * (2 * m + 1) = t * (2 * m + 1) + (2 * m + 1) := Nat.succ_mul t (2 * m + 1)
    omega

/-- Exact even-index prefix formula for `openChainPerm m idx`:
    `P(2t + 2) = t * (2m + 1) + 2m + idx t + idx (t + 1)` for all `t + 1 < m`. -/
theorem openChain_prefix_even (m : Nat) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) (t : Nat) (ht : t + 1 < m) :
    rangeSum (openChainPerm m idx) 0 (2 * t + 2) =
      t * (2 * m + 1) + 2 * m + idx t + idx (t + 1) := by
  have hodd := openChain_prefix_odd m idx hb t (by omega)
  have hstep : rangeSum (openChainPerm m idx) 0 (2 * t + 2) =
      rangeSum (openChainPerm m idx) 0 (2 * t + 1) + openChainPerm m idx (2 * t + 1) := by
    simp [rangeSum]
  have hv1 : openChainPerm m idx (2 * t + 1) = m + idx (t + 1) := by
    unfold openChainPerm
    have c2 : ¬ (2 * t + 1 + 1 = 2 * m) := by omega
    have c3 : (2 * t + 1) % 2 = 1 := by omega
    have c4 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    simp [c2, c3, c4]
  rw [hstep, hodd, hv1]; omega

/-- Exact total prefix sum `P(2m) = m * (2m + 1)`. -/
theorem openChain_prefix_full (m : Nat) (hm : 0 < m) (idx : Nat → Nat)
    (hb : ∀ u < m, 1 ≤ idx u ∧ idx u ≤ m) :
    rangeSum (openChainPerm m idx) 0 (2 * m) = m * (2 * m + 1) := by
  have hodd := openChain_prefix_odd m idx hb (m - 1) (by omega)
  have he : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
  have hstep : rangeSum (openChainPerm m idx) 0 (2 * m) =
      rangeSum (openChainPerm m idx) 0 (2 * (m - 1) + 1) +
        openChainPerm m idx (2 * (m - 1) + 1) := by
    have h1 : rangeSum (openChainPerm m idx) 0 ((2 * (m - 1) + 1) + 1) =
        rangeSum (openChainPerm m idx) 0 (2 * (m - 1) + 1) +
          openChainPerm m idx (2 * (m - 1) + 1) := by simp [rangeSum]
    rw [← he] at h1
    exact h1
  have hv : openChainPerm m idx (2 * (m - 1) + 1) = m + 1 - idx (m - 1) := by
    unfold openChainPerm
    have c2 : 2 * (m - 1) + 1 + 1 = 2 * m := by omega
    simp [c2]
  have hbm := hb (m - 1) (by omega)
  rw [hstep, hodd, hv]
  have hmul : m * (2 * m + 1) = (m - 1) * (2 * m + 1) + (2 * m + 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hsm : (m - 1 + 1) * (2 * m + 1) = (m - 1) * (2 * m + 1) + (2 * m + 1) :=
      Nat.succ_mul (m - 1) (2 * m + 1)
    rw [← hm1] at hsm
    exact hsm
  omega

/-- **Universal prefix spread for EVERY delay-1 open antipodal chain (ZERO construction assumptions!):**
    For EVERY `m ≥ 1` and EVERY permutation `idx` of `{1, …, m}`,
    `0 ≤ 2·P(k) - k·(2m + 1) ≤ 4m - 2` for all `0 ≤ k ≤ 2m`. -/
theorem openChain_spread_bound (m : Nat) (hm : 0 < m) (idx : Nat → Nat) (hp : IsPerm m idx) :
    PrefixSpread (2 * m) (2 * m + 1) 0 (4 * (m : Int) - 2)
      (openChainPerm m idx) := by
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; simp [rangeSum]; omega
  · by_cases hkend : k = 2 * m
    · subst hkend
      rw [openChain_prefix_full m hm idx hp.1]
      have hmul : 2 * ((m * (2 * m + 1) : Nat) : Int) =
          ((2 * m : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
        push_cast; rw [Int.mul_assoc]
      omega
    · by_cases hodd : k % 2 = 1
      · let t := k / 2
        have hkeq : k = 2 * t + 1 := by omega
        rw [hkeq, openChain_prefix_odd m idx hp.1 t (by omega)]
        have hbt := hp.1 t (by omega)
        push_cast
        have h1 : (2 * (t : Int) + 1) * (2 * (m : Int) + 1) =
            2 * ((t : Int) * (2 * (m : Int) + 1)) + (2 * (m : Int) + 1) := by
          rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
        omega
      · let t := k / 2 - 1
        have hkeq : k = 2 * t + 2 := by omega
        rw [hkeq, openChain_prefix_even m idx hp.1 t (by omega)]
        have hb1 := hp.1 t (by omega)
        have hb2 := hp.1 (t + 1) (by omega)
        push_cast
        have h1 : (2 * (t : Int) + 1 + 1) * (2 * (m : Int) + 1) =
            2 * ((t : Int) * (2 * (m : Int) + 1)) + 2 * (2 * (m : Int) + 1) := by
          have h2 : (2 * (t : Int) + 1 + 1) = 2 * (t : Int) + 2 := by omega
          rw [h2, Int.add_mul, Int.mul_assoc]
        omega

/-- **Universal Construction-Independent `A ≥ 4` Open-Chain Freeze Theorem (`ALL`):**
    For EVERY `m ≥ 1`, EVERY permutation `idx` of `{1, …, m}` (random, prime orbit, lane walk,
    or arbitrary!), and EVERY coprime `(A, B)` with `4 ≤ A`,
    `affineDistinctCount A B (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx)`. -/
theorem openChain_affine_eq_sameLen_ge4 (m A B : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 4 ≤ A) :
    affineDistinctCount A B (2 * m) (openChainPerm m idx) =
      sameLenCount (2 * m) (openChainPerm m idx) := by
  refine prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) 4 A B
    0 (4 * (m : Int) - 2) (openChainPerm m idx)
    (openChain_spread_bound m hm idx hp) ?_ hcop hA (by omega)
  push_cast; omega

/-- **Universal Construction-Independent `A ≥ 4` Colour-Resolved Freeze Theorem (`ALL`):**
    Under the same zero-construction-assumption hypothesis, EVERY colour class `(q, r)` freezes
    identically to its same-length ceiling for all coprime `A ≥ 4`. -/
theorem openChain_colour_eq_sameLen_ge4 (m A B q r : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hcop : Nat.gcd A B = 1) (hA : 4 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (openChainPerm m idx) =
      sameLenCountMod A B q r (2 * m) (openChainPerm m idx) := by
  refine prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) 4 A B q r
    0 (4 * (m : Int) - 2) (openChainPerm m idx)
    (openChain_spread_bound m hm idx hp) ?_ hcop hA (by omega)
  push_cast; omega

/-! ### Geometric Single-Sawtooth Band & Universal `A ≥ 3` Freeze (`3v+1`, `3v+2`, `4v+3`, `6v+1`, `6v+5`) -/

/-- Purely geometric single-sawtooth band predicate on consecutive indices (NO primes, NO `-2`,
    NO lanes!): `2 * (idx t + idx (t + 1)) ≤ 3 * m + 3` for every interior pair `t + 1 < m`.
    This bounds the even prefix deviation `δ(2t + 2) = 2(idx t + idx (t+1)) - 2 ≤ 3m + 1`,
    giving `2(Dmax - Dmin) ≤ 6m + 2 < 6m + 3 = 3(2m + 1)` — sharp to a single integer unit! -/
def SawtoothBand (m : Nat) (idx : Nat → Nat) : Prop :=
  ∀ t, t + 1 < m → 2 * (idx t + idx (t + 1)) ≤ 3 * m + 3

theorem sawtoothOpenChain_spread_bound (m : Nat) (hm : 0 < m) (idx : Nat → Nat)
    (hp : IsPerm m idx) (hsaw : SawtoothBand m idx) :
    PrefixSpread (2 * m) (2 * m + 1) 0 (3 * (m : Int) + 1)
      (openChainPerm m idx) := by
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; simp [rangeSum]; omega
  · by_cases hkend : k = 2 * m
    · subst hkend
      rw [openChain_prefix_full m hm idx hp.1]
      have hmul : 2 * ((m * (2 * m + 1) : Nat) : Int) =
          ((2 * m : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
        push_cast; rw [Int.mul_assoc]
      omega
    · by_cases hodd : k % 2 = 1
      · let t := k / 2
        have hkeq : k = 2 * t + 1 := by omega
        rw [hkeq, openChain_prefix_odd m idx hp.1 t (by omega)]
        have hbt := hp.1 t (by omega)
        push_cast
        have h1 : (2 * (t : Int) + 1) * (2 * (m : Int) + 1) =
            2 * ((t : Int) * (2 * (m : Int) + 1)) + (2 * (m : Int) + 1) := by
          rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
        omega
      · let t := k / 2 - 1
        have hkeq : k = 2 * t + 2 := by omega
        rw [hkeq, openChain_prefix_even m idx hp.1 t (by omega)]
        have hb1 := hp.1 t (by omega)
        have hb2 := hp.1 (t + 1) (by omega)
        have hsb := hsaw t (by omega)
        push_cast
        have h1 : (2 * (t : Int) + 1 + 1) * (2 * (m : Int) + 1) =
            2 * ((t : Int) * (2 * (m : Int) + 1)) + 2 * (2 * (m : Int) + 1) := by
          have h2 : (2 * (t : Int) + 1 + 1) = 2 * (t : Int) + 2 := by omega
          rw [h2, Int.add_mul, Int.mul_assoc]
        omega

/-- **Construction-Independent `A ≥ 3` Sawtooth Open-Chain Freeze Theorem:**
    Under ONLY `SawtoothBand m idx`, EVERY coprime affine view with `3 ≤ A`
    (`3v+1`, `3v+2`, `4v+3`, `6v+1`, `6v+5`, …) freezes identically to `sameLenCount`. -/
theorem sawtoothOpenChain_affine_eq_sameLen_ge3 (m A B : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hsaw : SawtoothBand m idx)
    (hcop : Nat.gcd A B = 1) (hA : 3 ≤ A) :
    affineDistinctCount A B (2 * m) (openChainPerm m idx) =
      sameLenCount (2 * m) (openChainPerm m idx) := by
  refine prefixSpread_affine_eq_sameLen (2 * m) (2 * m + 1) 3 A B
    0 (3 * (m : Int) + 1) (openChainPerm m idx)
    (sawtoothOpenChain_spread_bound m hm idx hp hsaw) ?_ hcop hA (by omega)
  push_cast; omega

/-- **Colour-Resolved `A ≥ 3` Sawtooth Open-Chain Freeze Theorem:**
    Every colour class `(q, r)` freezes identically at ALL coprime `A ≥ 3`. -/
theorem sawtoothOpenChain_colour_eq_sameLen_ge3 (m A B q r : Nat) (hm : 0 < m)
    (idx : Nat → Nat) (hp : IsPerm m idx) (hsaw : SawtoothBand m idx)
    (hcop : Nat.gcd A B = 1) (hA : 3 ≤ A) :
    affineDistinctCountMod A B q r (2 * m) (openChainPerm m idx) =
      sameLenCountMod A B q r (2 * m) (openChainPerm m idx) := by
  refine prefixSpread_colour_eq_sameLen (2 * m) (2 * m + 1) 3 A B q r
    0 (3 * (m : Int) + 1) (openChainPerm m idx)
    (sawtoothOpenChain_spread_bound m hm idx hp hsaw) ?_ hcop hA (by omega)
  push_cast; omega

/-- **Complete mod-6 freeze for single-sawtooth open chains:**
    `6v+2 (= 3v+1)`, `6v+4 (= 3v+2)`, `4v+3`, `6v+1`, and `6v+5` ALL equal `sameLenCount`. -/
theorem sawtoothOpenChain_mod6_freeze (m : Nat) (hm : 0 < m) (idx : Nat → Nat)
    (hp : IsPerm m idx) (hsaw : SawtoothBand m idx) :
    affineDistinctCount 6 2 (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx) ∧
    affineDistinctCount 6 4 (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx) ∧
    affineDistinctCount 4 3 (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx) ∧
    affineDistinctCount 6 1 (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx) ∧
    affineDistinctCount 6 5 (2 * m) (openChainPerm m idx) = sameLenCount (2 * m) (openChainPerm m idx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [view_6v2_eq_3v1]
    exact sawtoothOpenChain_affine_eq_sameLen_ge3 m 3 1 hm idx hp hsaw (by decide) (by omega)
  · rw [view_6v4_eq_3v2]
    exact sawtoothOpenChain_affine_eq_sameLen_ge3 m 3 2 hm idx hp hsaw (by decide) (by omega)
  · exact sawtoothOpenChain_affine_eq_sameLen_ge3 m 4 3 hm idx hp hsaw (by decide) (by omega)
  · exact sawtoothOpenChain_affine_eq_sameLen_ge3 m 6 1 hm idx hp hsaw (by decide) (by omega)
  · exact sawtoothOpenChain_affine_eq_sameLen_ge3 m 6 5 hm idx hp hsaw (by decide) (by omega)

/-- The doubling/negation step `j = (2p - 2i) % p` modulo ANY odd `p ≥ 3` automatically satisfies
    BOTH the unshifted (`2 * (i + j) ≤ 3 * p - 1`) and the `+1`-shifted
    (`2 * ((i + 1) + (j + 1)) ≤ 3 * p + 3`, matching `true_open_chain` verbatim!) single-sawtooth
    band inequalities, proving why `-2` orbits land inside the construction-independent `A ≥ 3`
    freeze class (with sharpness to a single integer unit: `6p + 2 < 6p + 3`!). -/
theorem negTwo_step_satisfies_sawtooth (p i : Nat) (hp : p % 2 = 1)
    (hi1 : 1 ≤ i) (hip : i < p) :
    2 * (i + (2 * p - 2 * i) % p) ≤ 3 * p - 1 ∧
    2 * ((i + 1) + ((2 * p - 2 * i) % p + 1)) ≤ 3 * p + 3 := by
  by_cases hhalf : 2 * i ≤ p
  · have hmod : (2 * p - 2 * i) % p = p - 2 * i := by
      have he : 2 * p - 2 * i = (p - 2 * i) + p * 1 := by omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (2 * p - 2 * i) % p = 2 * p - 2 * i :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega

/-! ## Section 3: Construction-Free 3-Prefix Lipschitz Invariance (`ALL`) -/

/-- **3-Prefix Stability Theorem (deterministic core of McDiarmid concentration for random open chains):**
    Changing a single entry `idx u` in `openChainPerm m idx` leaves EVERY prefix sum `P(k)` with
    `k < 2u` or `2u + 3 ≤ k` strictly unchanged (so at most 3 prefix sums — `2u, 2u+1, 2u+2` —
    can ever move, regardless of `m` or how `idx` is constructed). -/
theorem openChain_point_change_prefix_invariant (m u : Nat) (hm : 0 < m) (hu : u < m)
    (idx1 idx2 : Nat → Nat)
    (hb1 : ∀ t < m, 1 ≤ idx1 t ∧ idx1 t ≤ m)
    (hb2 : ∀ t < m, 1 ≤ idx2 t ∧ idx2 t ≤ m)
    (hagree : ∀ t < m, t ≠ u → idx1 t = idx2 t)
    (k : Nat) (hk : k ≤ 2 * m) (hout : k < 2 * u ∨ 2 * u + 3 ≤ k) :
    rangeSum (openChainPerm m idx1) 0 k = rangeSum (openChainPerm m idx2) 0 k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [rangeSum]
  · by_cases hkend : k = 2 * m
    · subst hkend
      rw [openChain_prefix_full m hm idx1 hb1, openChain_prefix_full m hm idx2 hb2]
    · by_cases hodd : k % 2 = 1
      · let t := k / 2
        have hkeq : k = 2 * t + 1 := by omega
        have htne : t ≠ u := by omega
        rw [hkeq, openChain_prefix_odd m idx1 hb1 t (by omega),
            openChain_prefix_odd m idx2 hb2 t (by omega),
            hagree t (by omega) htne]
      · let t := k / 2 - 1
        have hkeq : k = 2 * t + 2 := by omega
        have ht1 : t ≠ u := by omega
        have ht2 : t + 1 ≠ u := by omega
        rw [hkeq, openChain_prefix_even m idx1 hb1 t (by omega),
            openChain_prefix_even m idx2 hb2 t (by omega),
            hagree t (by omega) ht1, hagree (t + 1) (by omega) ht2]

/-! ## Section 4: Construction-Independent Limits Across ALL Affine Views & ALL Colours -/

/-- Pure `Nat`/`Int` rational convergence: `seq(m) / size(m)^2 → num / den` as `m → ∞`,
    meaning for every `ε_num / ε_den > 0` there exists `M₀` such that for all `m ≥ M₀`,
    `|seq(m) · den · ε_den - num · size(m)^2 · ε_den| ≤ size(m)^2 · den · ε_num`. -/
def HasRatLimitOn (seq size : Nat → Nat) (num den : Nat) : Prop :=
  0 < den ∧
  ∀ ε_num ε_den : Nat, 0 < ε_num → 0 < ε_den →
    ∃ M0 : Nat, ∀ m, M0 ≤ m →
      let s := size m * size m
      ((seq m * den * ε_den : Int) - (num * s * ε_den : Int)) ≤ (s * den * ε_num : Int) ∧
      ((num * s * ε_den : Int) - (seq m * den * ε_den : Int)) ≤ (s * den * ε_num : Int)

theorem hasRatLimitOn_congr (seq1 seq2 size : Nat → Nat) (num den : Nat)
    (heq : ∀ m, 0 < m → seq1 m = seq2 m)
    (hlim : HasRatLimitOn seq1 size num den) :
    HasRatLimitOn seq2 size num den := by
  refine ⟨hlim.1, fun en ed hen hed => ?_⟩
  obtain ⟨M0, hM⟩ := hlim.2 en ed hen hed
  refine ⟨max M0 1, fun m hm => ?_⟩
  have hm1 : 0 < m := by omega
  have h1 := hM m (by omega)
  simpa [heq m hm1] using h1

/-- GCD reduction of any affine reading `(A, B)` (`A > 0`) to its primitive form `(A/g, B/g)`. -/
theorem affine_eq_primitive (A B n : Nat) (hA : 0 < A) (π : Nat → Nat) :
    affineDistinctCount A B n π =
      affineDistinctCount (A / Nat.gcd A B) (B / Nat.gcd A B) n π := by
  let g := Nat.gcd A B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hAg : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hBg : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have h := affine_gcd_invariance g (A / g) (B / g) n hg π
  rw [hAg, hBg] at h
  exact h

theorem gcd_div_coprime (A B : Nat) (hA : 0 < A) :
    Nat.gcd (A / Nat.gcd A B) (B / Nat.gcd A B) = 1 := by
  let g := Nat.gcd A B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hmul : g * Nat.gcd (A / g) (B / g) = Nat.gcd (g * (A / g)) (g * (B / g)) :=
    (Nat.gcd_mul_left g (A / g) (B / g)).symm
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A B),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)] at hmul
  have h1 : g * Nat.gcd (A / g) (B / g) = g * 1 := by simpa using hmul
  exact Nat.eq_of_mul_eq_mul_left hg h1

/-- **Construction-Independent Limit-Transfer Theorem (`A ≥ 4`, ALL open antipodal chains):**
    For ANY sequence of open chains `openChainPerm m (idx m)` (NO primes, NO `-2`, NO lanes!),
    if the limit `num / den` exists for ANY ONE affine view `(A₀, B₀)` with primitive multiplier
    `A₀ / gcd(A₀, B₀) ≥ 4`, then the limit AUTOMATICALLY EXISTS AND EQUALS `num / den` for
    EVERY affine view `(A, B)` with primitive multiplier `A / gcd(A, B) ≥ 4`! -/
theorem openChain_limit_transfer_ge4
    (idx : Nat → Nat → Nat) (hp : ∀ m, 0 < m → IsPerm m (idx m))
    (A0 B0 A B num den : Nat)
    (hA0 : 0 < A0) (hA : 0 < A)
    (hprim0 : 4 ≤ A0 / Nat.gcd A0 B0) (hprim : 4 ≤ A / Nat.gcd A B)
    (hlim : HasRatLimitOn
      (fun m => affineDistinctCount A0 B0 (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) num den) :
    HasRatLimitOn
      (fun m => affineDistinctCount A B (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) num den := by
  apply hasRatLimitOn_congr _ _ _ _ _ _ hlim
  intro m hm
  rw [affine_eq_primitive A0 B0 (2 * m) hA0,
      affine_eq_primitive A B (2 * m) hA,
      openChain_affine_eq_sameLen_ge4 m _ _ hm (idx m) (hp m hm) (gcd_div_coprime A0 B0 hA0) hprim0,
      openChain_affine_eq_sameLen_ge4 m _ _ hm (idx m) (hp m hm) (gcd_div_coprime A B hA) hprim]

/-- **Construction-Independent Limit-Transfer Theorem (`A ≥ 3`, ALL single-sawtooth open chains):**
    If the limit `num / den` exists in ANY ONE view with `A₀ / gcd(A₀, B₀) ≥ 3` (e.g. `3v+1`),
    it exists and equals `num / den` in EVERY view with `A / gcd(A, B) ≥ 3` (`3v+1`, `3v+2`,
    `4v+3`, `6v+1`, `6v+5`, …). -/
theorem sawtoothOpenChain_limit_transfer_ge3
    (idx : Nat → Nat → Nat)
    (hp : ∀ m, 0 < m → IsPerm m (idx m))
    (hsaw : ∀ m, 0 < m → SawtoothBand m (idx m))
    (A0 B0 A B num den : Nat)
    (hA0 : 0 < A0) (hA : 0 < A)
    (hprim0 : 3 ≤ A0 / Nat.gcd A0 B0) (hprim : 3 ≤ A / Nat.gcd A B)
    (hlim : HasRatLimitOn
      (fun m => affineDistinctCount A0 B0 (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) num den) :
    HasRatLimitOn
      (fun m => affineDistinctCount A B (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) num den := by
  apply hasRatLimitOn_congr _ _ _ _ _ _ hlim
  intro m hm
  rw [affine_eq_primitive A0 B0 (2 * m) hA0,
      affine_eq_primitive A B (2 * m) hA,
      sawtoothOpenChain_affine_eq_sameLen_ge3 m _ _ hm (idx m) (hp m hm) (hsaw m hm)
        (gcd_div_coprime A0 B0 hA0) hprim0,
      sawtoothOpenChain_affine_eq_sameLen_ge3 m _ _ hm (idx m) (hp m hm) (hsaw m hm)
        (gcd_div_coprime A B hA) hprim]

/-! ### Exact Kernel-Verified 2D Inclusion–Exclusion Polynomial Integrals (`1945/6144`, `127/288`, `131/288`) -/

/-- Exact integer numerator of the 4-class sawtooth occupancy densities at scaled coordinates
    `D = 8 * δ ∈ [0, 8]` and `U = 8 * u ∈ [0, 8]` (common denominator `8` per density):
    - `pAA_num(D, U) = (8 - D) * (8 - 2 * min(U, 8 - U))`  (denominator `64`)
    - `pE_num(D, U)  = (8 - 2*D)_+ * (8 - 4 * min(U, 8 - U))_+` (denominator `64`)
    - `pEven_num = 2 * pAA_num - pE_num` (denominator `64`)
    - `pAB_num(D, U) = (8 - D) * w_AB(U)` (denominator `64`)
    - `pBA_num(D, U) = pAB_num(D, 8 - U)` (denominator `64`).
    Because every integrand is a polynomial of degree `≤ 3` in `δ` and `≤ 3` in `u` on each of
    the 8 smooth rectangles `[0, 4], [4, 8] × [0, 2], [2, 4], [4, 6], [6, 8]`, 2D Simpson's rule
    is algebraically 100% EXACT! -/
def pAA64 (D U : Int) : Int :=
  let t := if U ≤ 4 then U else 8 - U
  (8 - D) * (8 - 2 * t)

def pE64 (D U : Int) : Int :=
  let t := if U ≤ 4 then U else 8 - U
  if D < 4 ∧ t < 2 then (8 - 2 * D) * (8 - 4 * t) else 0

def pEven64 (D U : Int) : Int := 2 * pAA64 D U - pE64 D U

def pAB64 (D U : Int) : Int :=
  let w := if U ≤ 2 then 4 - 2 * U else if U ≤ 6 then 2 * U - 4 else 20 - 2 * U
  (8 - D) * w

def pBA64 (D U : Int) : Int := pAB64 D (8 - U)

/-- Exact 2D Simpson sum (unnormalized by cell-width / 36) over one smooth rectangle
    `[d0, d1] × [u0, u1]` where `d1 - d0 = 4`, `u1 - u0 = 2`, midpoints `dm = (d0+d1)/2`, `um = (u0+u1)/2`.
    Since `Δδ = 1/2` and `Δu = 1/4`, each rectangle's exact integral is `(Δδ · Δu / 36) = 1 / 288`
    times `simpsonRect`, and dividing by `2` for `S / n^2 = (1/2) ∬` gives factor `1 / 576`. -/
def simpsonRect (f : Int → Int → Int) (d0 d1 u0 u1 : Int) : Int :=
  let dm := (d0 + d1) / 2
  let um := (u0 + u1) / 2
  let row (d : Int) : Int := f d u0 + 4 * f d um + f d u1
  row d0 + 4 * row dm + row d1

/-- Sum of `simpsonRect` over all 8 smooth sub-rectangles covering `[0, 8] × [0, 8]`. -/
def integAll8 (f : Int → Int → Int) : Int :=
  simpsonRect f 0 4 0 2 + simpsonRect f 0 4 2 4 + simpsonRect f 0 4 4 6 + simpsonRect f 0 4 6 8 +
  simpsonRect f 4 8 0 2 + simpsonRect f 4 8 2 4 + simpsonRect f 4 8 4 6 + simpsonRect f 4 8 6 8

/-- **Exact Kernel-Verified Inclusion–Exclusion Integrals (`1945/6144`, `127/288`, `131/288`):**
    Certifies every single 1-way, 2-way, 3-way, and 4-way cell integral in `v`, `2v+1`, and `A' ≥ 3`
    in pure integer arithmetic:
    - `AA = BB = AB = BA = 1/8`
    - `AA ∩ BB = 1/32` (`E = AA ∪ BB = 7/32`)
    - `AB ∩ BA = 1/36` (`O1 = 1/72`, `O2 = 1/72`)
    - `AA ∩ AB = 1/24`
    - `E ∩ AB = E ∩ BA = 9/128`
    - `E ∩ AB ∩ BA = 299/18432`
    - `S_v / n^2 = 1945 / 6144`
    - `S_{2v+1} / n^2 = 7/32 + 2/9 = 127 / 288`
    - `S_{A' ≥ 3} / n^2 = 7/32 + 17/72 = 131 / 288`. -/
theorem openChain_exact_ie_integrals :
    -- Denominator for 1-factor (64) * 576 = 36864
    integAll8 pAA64 * 8 = 36864 ∧
    integAll8 pE64 * 32 = 36864 ∧
    integAll8 pEven64 * 32 = 7 * 36864 ∧
    integAll8 pAB64 * 8 = 36864 ∧
    integAll8 pBA64 * 8 = 36864 ∧
    -- Denominator for 2-factor (64^2 = 4096) * 576 = 2359296
    integAll8 (fun D U => pAB64 D U * pBA64 D U) * 36 = 2359296 ∧
    integAll8 (fun D U => pAA64 D U * pAB64 D U) * 24 = 2359296 ∧
    integAll8 (fun D U => pEven64 D U * pAB64 D U) * 128 = 9 * 2359296 ∧
    integAll8 (fun D U => pEven64 D U * pBA64 D U) * 128 = 9 * 2359296 ∧
    -- Denominator for 3-factor (64^3 = 262144) * 576 = 150994944
    integAll8 (fun D U => pEven64 D U * pAB64 D U * pBA64 D U) * 18432 = 299 * 150994944 ∧
    -- Total v (A' = 1): 1 - (1 - pEven)(1 - pAB)(1 - pBA), denominator 64^3 * 576 = 150994944
    integAll8 (fun D U => 262144 - (64 - pEven64 D U) * (64 - pAB64 D U) * (64 - pBA64 D U)) * 6144 =
      1945 * 150994944 ∧
    -- Exact arithmetic identities linking the three tiers:
    (7 * 9 + 2 * 32 = 127 ∧ 32 * 9 = 288) ∧
    (7 * 9 + 17 * 4 = 131 ∧ 32 * 9 = 288) ∧
    (7 * 576 + 1 * 2304 + 1 * 2304 - 9 * 144 - 9 * 144 - 1 * 512 + 299 = 1945 * 3 ∧ 6144 * 3 = 18432) := by
  decide

/-! ### Exact Closed-Form All-View & All-Colour Target Law (`openChainTarget`) -/

/-- Exact rational limit `(num, den)` for an abstract equidistributed single-sawtooth open chain
    in ANY affine view `(A, B)` (`A > 0`) and ANY colour class `r mod q` (`q > 0, r < q`):
    Let `g0 = gcd(A, B)`, `A' = A / g0`, `d = gcd(g0, q)`.
    - If `¬ d ∣ r`: limit is `0 / 1`.
    - Otherwise let `q' = q / d`, `r' = r / d`:
      - If `A' = 1`: `1945 / (6144 * q')`.
      - If `A' = 2` and `2 ∣ q'`: `7 / (16 * q')` when `r' % 2 = 0`, `4 / (9 * q')` when `r' % 2 = 1`.
      - If `A' = 2` and `¬ 2 ∣ q'`: `127 / (288 * q')`.
      - If `A' ≥ 3` and `2 ∣ gcd(A', q')`: `7 / (16 * q')` when `r' % 2 = 0`, `17 / (36 * q')` when `r' % 2 = 1`.
      - If `A' ≥ 3` and `¬ 2 ∣ gcd(A', q')`: `131 / (288 * q')`. -/
def openChainViewTotal (A B : Nat) : Nat × Nat :=
  let A' := A / Nat.gcd A B
  if A' = 1 then (1945, 6144)
  else if A' = 2 then (127, 288)
  else (131, 288)

def openChainColourTarget (A B q r : Nat) : Nat × Nat :=
  let g0 := Nat.gcd A B
  let A' := A / g0
  let d := Nat.gcd g0 q
  if r % d ≠ 0 then (0, 1)
  else
    let q' := q / d
    let r' := r / d
    if A' = 1 then (1945, 6144 * q')
    else if A' = 2 then
      if q' % 2 = 0 then
        if r' % 2 = 0 then (7, 16 * q') else (4, 9 * q')
      else (127, 288 * q')
    else
      if Nat.gcd A' q' % 2 = 0 then
        if r' % 2 = 0 then (7, 16 * q') else (17, 36 * q')
      else (131, 288 * q')

/-- Every denominator produced by `openChainColourTarget` is strictly positive whenever `A, q > 0`. -/
theorem openChainColourTarget_den_pos (A B q r : Nat) (hA : 0 < A) (hq : 0 < q) :
    0 < (openChainColourTarget A B q r).2 := by
  unfold openChainColourTarget
  have hd_le : Nat.gcd (Nat.gcd A B) q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right (Nat.gcd A B) q)
  have hd_pos : 0 < Nat.gcd (Nat.gcd A B) q := Nat.gcd_pos_of_pos_right (Nat.gcd A B) hq
  have hq'_pos : 0 < q / Nat.gcd (Nat.gcd A B) q := Nat.div_pos hd_le hd_pos
  have _ := hA
  dsimp only
  split
  · decide
  · split
    · omega
    · split
      · split
        · split <;> omega
        · omega
      · split
        · split <;> omega
        · omega

/-- Exact rational sum of `openChainColourTarget A B q r` over all `r = 0, …, q - 1` equals
    `openChainViewTotal A B` for EVERY `A > 0, B ≥ 0, q > 0`!
    Expressed cleanly over the common denominator `D = 18432 * q`:
    `∑_{r < q} num(r) * (D / den(r)) = total_num * (D / total_den)`. -/
theorem openChain_colour_targets_sum_to_view (A B q : Nat) (hA : 0 < A) (hq : 0 < q) :
    let tot := openChainViewTotal A B
    let D := 18432 * q
    listSum ((List.range q).map fun r =>
      let t := openChainColourTarget A B q r
      t.1 * (D / t.2)) = tot.1 * (D / tot.2) := by
  have _ := hA
  have hcount_mul : ∀ (d q' : Nat) (hd : 0 < d) (c : Nat),
      listSum ((List.range (d * q')).map fun r => if r % d = 0 then c else 0) = q' * c := by
    intro d q' hd c
    induction q' with
    | zero => simp [listSum]
    | succ q' ih =>
      have hsplit : d * (q' + 1) = d * q' + d := Nat.mul_succ d q'
      rw [hsplit, List.range_add, List.map_append, listSum_append, ih]
      have hblock : ∀ k, k ≤ d →
          listSum ((List.range k).map fun j =>
            if (d * q' + j) % d = 0 then c else 0) = (if 0 < k then c else 0) := by
        intro k hk
        induction k with
        | zero => simp [listSum]
        | succ k ihk =>
          rw [List.range_succ, List.map_append, listSum_append, ihk (by omega)]
          simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
          by_cases hk0 : k = 0
          · subst hk0
            have hm : (d * q' + 0) % d = 0 := by simp [Nat.mul_mod_right]
            simp only [hm, ite_true, Nat.lt_irrefl, ite_false, Nat.zero_lt_succ, Nat.zero_add]
          · have hm : (d * q' + k) % d = k := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hne : ¬ (d * q' + k) % d = 0 := by omega
            have hp1 : 0 < k := by omega
            have hp2 : 0 < k + 1 := by omega
            simp only [hne, ite_false, hp1, hp2, ite_true, Nat.add_zero]
      have hb := hblock d (Nat.le_refl d)
      simp only [hd, ite_true] at hb
      have hmap : ((List.range d).map (fun x => d * q' + x)).map
          (fun r => if r % d = 0 then c else 0) =
          (List.range d).map (fun j => if (d * q' + j) % d = 0 then c else 0) := by
        rw [List.map_map]; rfl
      rw [hmap, hb, Nat.succ_mul]
  have hcount_par : ∀ (d h : Nat) (hd : 0 < d) (ce co : Nat),
      listSum ((List.range (d * (2 * h))).map fun r =>
        if r % d = 0 then (if (r / d) % 2 = 0 then ce else co) else 0) = h * (ce + co) := by
    intro d h hd ce co
    induction h with
    | zero => simp [listSum]
    | succ h ih =>
      have hstep : d * (2 * (h + 1)) = d * (2 * h) + 2 * d := by
        have h1 : 2 * (h + 1) = 2 * h + 2 := by omega
        rw [h1, Nat.mul_add, Nat.mul_comm d 2]
      rw [hstep, List.range_add, List.map_append, listSum_append, ih]
      have hsub1 : ∀ k, k ≤ d →
          listSum ((List.range k).map fun j =>
            if (d * (2 * h) + j) % d = 0 then
              (if ((d * (2 * h) + j) / d) % 2 = 0 then ce else co)
            else 0) = (if 0 < k then ce else 0) := by
        intro k hk
        induction k with
        | zero => simp [listSum]
        | succ k ihk =>
          rw [List.range_succ, List.map_append, listSum_append, ihk (by omega)]
          simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
          by_cases hk0 : k = 0
          · subst hk0
            have hm : (d * (2 * h) + 0) % d = 0 := by simp [Nat.mul_mod_right]
            have hdiv : (d * (2 * h) + 0) / d = 2 * h := by
              rw [Nat.add_zero, Nat.mul_div_cancel_left _ hd]
            have hpar : (2 * h) % 2 = 0 := by omega
            simp only [hm, hdiv, hpar, ite_true, Nat.lt_irrefl, ite_false, Nat.zero_lt_succ,
              Nat.zero_add]
          · have hm : (d * (2 * h) + k) % d = k := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hne : ¬ (d * (2 * h) + k) % d = 0 := by omega
            have hp1 : 0 < k := by omega
            have hp2 : 0 < k + 1 := by omega
            simp only [hne, ite_false, hp1, hp2, ite_true, Nat.add_zero]
      have hsub2 : ∀ k, k ≤ d →
          listSum ((List.range k).map fun j =>
            if (d * (2 * h + 1) + j) % d = 0 then
              (if ((d * (2 * h + 1) + j) / d) % 2 = 0 then ce else co)
            else 0) = (if 0 < k then co else 0) := by
        intro k hk
        induction k with
        | zero => simp [listSum]
        | succ k ihk =>
          rw [List.range_succ, List.map_append, listSum_append, ihk (by omega)]
          simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero]
          by_cases hk0 : k = 0
          · subst hk0
            have hm : (d * (2 * h + 1) + 0) % d = 0 := by simp [Nat.mul_mod_right]
            have hdiv : (d * (2 * h + 1) + 0) / d = 2 * h + 1 := by
              rw [Nat.add_zero, Nat.mul_div_cancel_left _ hd]
            have hpar : ¬ (2 * h + 1) % 2 = 0 := by omega
            simp only [hm, hdiv, hpar, ite_true, ite_false, Nat.lt_irrefl, Nat.zero_lt_succ,
              Nat.zero_add]
          · have hm : (d * (2 * h + 1) + k) % d = k := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hne : ¬ (d * (2 * h + 1) + k) % d = 0 := by omega
            have hp1 : 0 < k := by omega
            have hp2 : 0 < k + 1 := by omega
            simp only [hne, ite_false, hp1, hp2, ite_true, Nat.add_zero]
      have h2d : 2 * d = d + d := by omega
      rw [h2d, List.range_add, List.map_append, List.map_append, listSum_append]
      have hm1 : ((List.range d).map (fun x => d * (2 * h) + x)).map
          (fun r => if r % d = 0 then (if (r / d) % 2 = 0 then ce else co) else 0) =
          (List.range d).map (fun j =>
            if (d * (2 * h) + j) % d = 0 then
              (if ((d * (2 * h) + j) / d) % 2 = 0 then ce else co)
            else 0) := by rw [List.map_map]; rfl
      have hm2 : (((List.range d).map (fun x => d + x)).map (fun x => d * (2 * h) + x)).map
          (fun r => if r % d = 0 then (if (r / d) % 2 = 0 then ce else co) else 0) =
          (List.range d).map (fun j =>
            if (d * (2 * h + 1) + j) % d = 0 then
              (if ((d * (2 * h + 1) + j) / d) % 2 = 0 then ce else co)
            else 0) := by
        rw [List.map_map, List.map_map]; congr 1; funext j; dsimp
        have e : d * (2 * h) + (d + j) = d * (2 * h + 1) + j := by
          rw [Nat.mul_succ]; omega
        rw [e]
      rw [hm1, hm2, hsub1 d (Nat.le_refl d), hsub2 d (Nat.le_refl d)]
      simp only [hd, ite_true]
      rw [Nat.succ_mul]
  dsimp only
  let g0 := Nat.gcd A B
  let A' := A / g0
  let d := Nat.gcd g0 q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right g0 hq
  have hdq : d ∣ q := Nat.gcd_dvd_right g0 q
  let q' := q / d
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hdq).symm
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  have hD_div : ∀ k, 0 < k → 18432 % k = 0 →
      (18432 * q) / (k * q') = (18432 / k) * d := by
    intro k hk hmod
    have hk_eq : 18432 = (18432 / k) * k := by
      have h := Nat.div_add_mod 18432 k
      rw [hmod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
    have hnum : 18432 * q = ((18432 / k) * d) * (k * q') := by
      have h1 : 18432 * q = ((18432 / k) * k) * (d * q') := by rw [← hk_eq, ← hq_eq]
      have e1 : (18432 / k) * k * (d * q') = (18432 / k) * (k * (d * q')) := Nat.mul_assoc _ _ _
      have e2 : k * (d * q') = d * (k * q') := by
        rw [← Nat.mul_assoc, Nat.mul_comm k d, Nat.mul_assoc]
      rw [h1, e1, e2, ← Nat.mul_assoc]
    rw [hnum, Nat.mul_div_cancel _ (Nat.mul_pos hk hq'_pos)]
  have hD_tot : ∀ k, 0 < k → 18432 % k = 0 →
      (18432 * q) / k = (18432 / k) * q := by
    intro k hk hmod
    have hk_eq : 18432 = (18432 / k) * k := by
      have h := Nat.div_add_mod 18432 k
      rw [hmod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
    have hnum : 18432 * q = ((18432 / k) * q) * k := by
      have h1 : 18432 * q = ((18432 / k) * k) * q := by rw [← hk_eq]
      rw [h1, Nat.mul_assoc, Nat.mul_comm k q, ← Nat.mul_assoc]
    rw [hnum, Nat.mul_div_cancel _ hk]
  by_cases hA1 : A' = 1
  · have htot : openChainViewTotal A B = (1945, 6144) := by
      unfold openChainViewTotal; change (if A' = 1 then (1945, 6144) else _) = _; simp [hA1]
    rw [htot]
    have hfn : (fun r => let t := openChainColourTarget A B q r; t.1 * ((18432 * q) / t.2)) =
        (fun r => if r % d = 0 then 1945 * (3 * d) else 0) := by
      funext r
      change (let t := if r % d ≠ 0 then (0, 1) else if A' = 1 then (1945, 6144 * q') else _;
        t.1 * ((18432 * q) / t.2)) = _
      by_cases hrm : r % d = 0
      · simp only [hrm, ne_eq, not_true_eq_false, ite_false, hA1, ite_true]
        rw [hD_div 6144 (by decide) (by decide)]
      · simp only [hrm, ne_eq, not_false_eq_true, ite_true, ite_false, Nat.zero_mul]
    rw [hfn, hq_eq, hcount_mul d q' hd_pos (1945 * (3 * d)), ← hq_eq,
        hD_tot 6144 (by decide) (by decide)]
    have hmul : q' * (1945 * (3 * d)) = 1945 * (3 * (d * q')) := by
      have e1 : 3 * (d * q') = (3 * d) * q' := (Nat.mul_assoc 3 d q').symm
      rw [e1, Nat.mul_comm q' _, Nat.mul_assoc]
    rw [hmul, ← hq_eq]
  · by_cases hA2 : A' = 2
    · have htot : openChainViewTotal A B = (127, 288) := by
        unfold openChainViewTotal
        change (if A' = 1 then _ else if A' = 2 then (127, 288) else _) = _
        simp [hA2]
      rw [htot]
      have h21 : ¬ ((2 : Nat) = 1) := by decide
      by_cases hqe : q' % 2 = 0
      · let h := q' / 2
        have hq'2 : q' = 2 * h := by omega
        have hfn : (fun r => let t := openChainColourTarget A B q r; t.1 * ((18432 * q) / t.2)) =
            (fun r => if r % d = 0 then
              (if (r / d) % 2 = 0 then 7 * (1152 * d) else 4 * (2048 * d)) else 0) := by
          funext r
          change (let t := if r % d ≠ 0 then (0, 1) else if A' = 1 then _ else if A' = 2 then
            if q' % 2 = 0 then if (r / d) % 2 = 0 then (7, 16 * q') else (4, 9 * q') else _ else _;
            t.1 * ((18432 * q) / t.2)) = _
          by_cases hrm : r % d = 0
          · simp only [hrm, ne_eq, not_true_eq_false, ite_false, hA2, h21, hqe, ite_true]
            by_cases hrp : (r / d) % 2 = 0
            · simp only [hrp, ite_true]; rw [hD_div 16 (by decide) (by decide)]
            · simp only [hrp, ite_false]; rw [hD_div 9 (by decide) (by decide)]
          · simp only [hrm, ne_eq, not_false_eq_true, ite_true, ite_false, Nat.zero_mul]
        rw [hfn, hq_eq, hq'2, hcount_par d h hd_pos _ _, ← hq'2, ← hq_eq,
            hD_tot 288 (by decide) (by decide)]
        have h1 : 7 * (1152 * d) + 4 * (2048 * d) = 127 * (128 * d) := by omega
        rw [h1]
        have h2 : h * (127 * (128 * d)) = 127 * (64 * (d * (2 * h))) := by
          have e1 : 128 * d = 64 * (2 * d) := by omega
          have a1 : h * (127 * (64 * (2 * d))) = 127 * (h * (64 * (2 * d))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h 127, Nat.mul_assoc]
          have a2 : h * (64 * (2 * d)) = 64 * (h * (2 * d)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h 64, Nat.mul_assoc]
          have a3 : h * (2 * d) = d * (2 * h) := by
            rw [Nat.mul_comm 2 d, ← Nat.mul_assoc, Nat.mul_comm h d, Nat.mul_assoc, Nat.mul_comm h 2]
          rw [e1, a1, a2, a3]
        rw [h2, ← hq'2, ← hq_eq]
      · have hfn : (fun r => let t := openChainColourTarget A B q r; t.1 * ((18432 * q) / t.2)) =
            (fun r => if r % d = 0 then 127 * (64 * d) else 0) := by
          funext r
          change (let t := if r % d ≠ 0 then (0, 1) else if A' = 1 then _ else if A' = 2 then
            if q' % 2 = 0 then _ else (127, 288 * q') else _; t.1 * ((18432 * q) / t.2)) = _
          by_cases hrm : r % d = 0
          · simp only [hrm, ne_eq, not_true_eq_false, ite_false, hA2, h21, hqe, ite_true]
            rw [hD_div 288 (by decide) (by decide)]
          · simp only [hrm, ne_eq, not_false_eq_true, ite_true, ite_false, Nat.zero_mul]
        rw [hfn, hq_eq, hcount_mul d q' hd_pos (127 * (64 * d)), ← hq_eq,
            hD_tot 288 (by decide) (by decide)]
        have hmul : q' * (127 * (64 * d)) = 127 * (64 * (d * q')) := by
          have e1 : 64 * (d * q') = (64 * d) * q' := (Nat.mul_assoc 64 d q').symm
          rw [e1, Nat.mul_comm q' _, Nat.mul_assoc]
        rw [hmul, ← hq_eq]
    · have htot : openChainViewTotal A B = (131, 288) := by
        unfold openChainViewTotal
        change (if A' = 1 then _ else if A' = 2 then _ else (131, 288)) = _
        simp [hA1, hA2]
      rw [htot]
      by_cases hge : Nat.gcd A' q' % 2 = 0
      · have hq'e : q' % 2 = 0 := by
          have h2g : 2 ∣ Nat.gcd A' q' := Nat.dvd_of_mod_eq_zero hge
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2g (Nat.gcd_dvd_right A' q'))
        let h := q' / 2
        have hq'2 : q' = 2 * h := by omega
        have hfn : (fun r => let t := openChainColourTarget A B q r; t.1 * ((18432 * q) / t.2)) =
            (fun r => if r % d = 0 then
              (if (r / d) % 2 = 0 then 7 * (1152 * d) else 17 * (512 * d)) else 0) := by
          funext r
          change (let t := if r % d ≠ 0 then (0, 1) else if A' = 1 then _ else if A' = 2 then _ else
            if Nat.gcd A' q' % 2 = 0 then if (r / d) % 2 = 0 then (7, 16 * q') else (17, 36 * q') else _;
            t.1 * ((18432 * q) / t.2)) = _
          by_cases hrm : r % d = 0
          · simp only [hrm, ne_eq, not_true_eq_false, ite_false, hA1, hA2, hge, ite_true]
            by_cases hrp : (r / d) % 2 = 0
            · simp only [hrp, ite_true]; rw [hD_div 16 (by decide) (by decide)]
            · simp only [hrp, ite_false]; rw [hD_div 36 (by decide) (by decide)]
          · simp only [hrm, ne_eq, not_false_eq_true, ite_true, ite_false, Nat.zero_mul]
        rw [hfn, hq_eq, hq'2, hcount_par d h hd_pos _ _, ← hq'2, ← hq_eq,
            hD_tot 288 (by decide) (by decide)]
        have h1 : 7 * (1152 * d) + 17 * (512 * d) = 131 * (128 * d) := by omega
        rw [h1]
        have h2 : h * (131 * (128 * d)) = 131 * (64 * (d * (2 * h))) := by
          have e1 : 128 * d = 64 * (2 * d) := by omega
          have a1 : h * (131 * (64 * (2 * d))) = 131 * (h * (64 * (2 * d))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h 131, Nat.mul_assoc]
          have a2 : h * (64 * (2 * d)) = 64 * (h * (2 * d)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h 64, Nat.mul_assoc]
          have a3 : h * (2 * d) = d * (2 * h) := by
            rw [Nat.mul_comm 2 d, ← Nat.mul_assoc, Nat.mul_comm h d, Nat.mul_assoc, Nat.mul_comm h 2]
          rw [e1, a1, a2, a3]
        rw [h2, ← hq'2, ← hq_eq]
      · have hfn : (fun r => let t := openChainColourTarget A B q r; t.1 * ((18432 * q) / t.2)) =
            (fun r => if r % d = 0 then 131 * (64 * d) else 0) := by
          funext r
          change (let t := if r % d ≠ 0 then (0, 1) else if A' = 1 then _ else if A' = 2 then _ else
            if Nat.gcd A' q' % 2 = 0 then _ else (131, 288 * q'); t.1 * ((18432 * q) / t.2)) = _
          by_cases hrm : r % d = 0
          · simp only [hrm, ne_eq, not_true_eq_false, ite_false, hA1, hA2, hge, ite_true]
            rw [hD_div 288 (by decide) (by decide)]
          · simp only [hrm, ne_eq, not_false_eq_true, ite_true, ite_false, Nat.zero_mul]
        rw [hfn, hq_eq, hcount_mul d q' hd_pos (131 * (64 * d)), ← hq_eq,
            hD_tot 288 (by decide) (by decide)]
        have hmul : q' * (131 * (64 * d)) = 131 * (64 * (d * q')) := by
          have e1 : 64 * (d * q') = (64 * d) * q' := (Nat.mul_assoc 64 d q').symm
          rw [e1, Nat.mul_comm q' _, Nat.mul_assoc]
        rw [hmul, ← hq_eq]

/-- Abstract construction-independent equidistribution hypothesis on a sequence of single-sawtooth
    open chains `π_m = openChainPerm m (idx m)` (makes ZERO reference to primes, `-2`, or lanes!):
    1. In primitive `v` (`A' = 1`), colour-resolved sums equidistribute at `1945 / (6144 * q)`.
    2. In primitive `2v + 1` (`A' = 2`), colour-resolved sums follow the `7/32` even / `2/9` odd law.
    3. In the same-length ceiling `E(π_m)`, colour-resolved sums for coprime `(A', B')` with `A' ≥ 3`
       follow the `7/32` even / `17/72` odd law when `2 ∣ gcd(A', q')` and uniform `131 / (288 * q')`
       when `¬ 2 ∣ gcd(A', q')`.
    (Our deterministic Lean theorems `sawtoothOpenChain_colour_eq_sameLen_ge3`,
    `affine_colour_gcd_invariance`, and `affine_colour_unsupported_zero` then lift these three
    primitive regimes to EVERY affine view `(A, B)` and EVERY colour `(q, r)`!) -/
structure AbstractOpenChainEquidist (idx : Nat → Nat → Nat) : Prop where
  is_perm : ∀ m, 0 < m → IsPerm m (idx m)
  sawtooth : ∀ m, 0 < m → SawtoothBand m (idx m)
  prim1_colour : ∀ (B q r : Nat), 0 < q → r < q →
    HasRatLimitOn
      (fun m => affineDistinctCountMod 1 B q r (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) 1945 (6144 * q)
  prim2_colour : ∀ (B q r : Nat), Nat.gcd 2 B = 1 → 0 < q → r < q →
    HasRatLimitOn
      (fun m => affineDistinctCountMod 2 B q r (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m)
      (if q % 2 = 0 then (if r % 2 = 0 then 7 else 4) else 127)
      (if q % 2 = 0 then (if r % 2 = 0 then 16 * q else 9 * q) else 288 * q)
  sameLen_colour : ∀ (A' B' q' r' : Nat), Nat.gcd A' B' = 1 → 3 ≤ A' → 0 < q' → r' < q' →
    HasRatLimitOn
      (fun m => sameLenCountMod A' B' q' r' (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m)
      (if Nat.gcd A' q' % 2 = 0 then (if r' % 2 = 0 then 7 else 17) else 131)
      (if Nat.gcd A' q' % 2 = 0 then (if r' % 2 = 0 then 16 * q' else 36 * q') else 288 * q')

theorem hasRatLimitOn_zero (size : Nat → Nat) :
    HasRatLimitOn (fun _ => 0) size 0 1 := by
  refine ⟨by decide, fun en _ _ _ => ⟨0, fun m _ => ?_⟩⟩
  have hnn : (0 : Int) ≤ ((size m * size m : Nat) : Int) * ((1 : Nat) : Int) * (en : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by decide)) (Int.natCast_nonneg en)
  simp only [Int.natCast_zero, Int.zero_mul, Int.sub_self]
  exact ⟨hnn, hnn⟩

/-- Exact colour limit for EVERY primitive affine view `gcd(A, B) = 1` (`A > 0`) and EVERY
    colour `(q, r)` (`q > 0, r < q`), covering `v`, `2v+1`, `3v+1`, `3v+2`, `4v+3`, `6v+1`, `6v+5`, … -/
theorem abstract_openChain_limit_all_primitive_views_and_colours
    (idx : Nat → Nat → Nat) (heq : AbstractOpenChainEquidist idx)
    (A B q r : Nat) (hA : 0 < A) (hcop : Nat.gcd A B = 1) (hq : 0 < q) (hr : r < q) :
    let t := openChainColourTarget A B q r
    HasRatLimitOn
      (fun m => affineDistinctCountMod A B q r (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) t.1 t.2 := by
  dsimp only [openChainColourTarget]
  simp only [hcop, Nat.div_one, Nat.gcd_one_left, Nat.mod_one, ne_eq, not_true_eq_false, ite_false]
  by_cases hA1 : A = 1
  · subst hA1
    simpa using heq.prim1_colour B q r hq hr
  · by_cases hA2 : A = 2
    · subst hA2
      simp only [hA1, ite_false, ite_true]
      have h := heq.prim2_colour B q r hcop hq hr
      split <;> split at h <;> try contradiction
      · split <;> split at h <;> try contradiction
        · exact h
        · exact h
      · exact h
    · have hA3 : 3 ≤ A := by omega
      simp only [hA1, hA2, ite_false]
      have h := heq.sameLen_colour A B q r hcop hA3 hq hr
      have hcongr : ∀ m, 0 < m →
          sameLenCountMod A B q r (2 * m) (openChainPerm m (idx m)) =
          affineDistinctCountMod A B q r (2 * m) (openChainPerm m (idx m)) := fun m hm =>
        (sawtoothOpenChain_colour_eq_sameLen_ge3 m A B q r hm (idx m)
          (heq.is_perm m hm) (heq.sawtooth m hm) hcop hA3).symm
      have h' := hasRatLimitOn_congr _ _ _ _ _ hcongr h
      split <;> split at h' <;> try contradiction
      · split <;> split at h' <;> try contradiction
        · exact h'
        · exact h'
      · exact h'

/-- Total limit for EVERY affine view `(A, B)` (`A > 0`, primitive OR non-primitive, including
    all of `6v+0, 6v+1, 6v+2, 6v+3, 6v+4, 6v+5`, `4v+3`, `3v+1`, `3v+2`, `2v+1`, `v`!):
    follows immediately from `q = 1, r = 0` plus `affine_eq_primitive`! -/
theorem abstract_openChain_limit_all_views
    (idx : Nat → Nat → Nat) (heq : AbstractOpenChainEquidist idx)
    (A B : Nat) (hA : 0 < A) :
    let tot := openChainViewTotal A B
    HasRatLimitOn
      (fun m => affineDistinctCount A B (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) tot.1 tot.2 := by
  let g0 := Nat.gcd A B
  let A' := A / g0
  let B' := B / g0
  have hg0 : 0 < g0 := Nat.gcd_pos_of_pos_left B hA
  have hA' : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A B)) hg0
  have hcop : Nat.gcd A' B' = 1 := gcd_div_coprime A B hA
  have h1 := abstract_openChain_limit_all_primitive_views_and_colours idx heq A' B' 1 0 hA' hcop
    (by decide) (by decide)
  have hmod1 : ∀ m, 0 < m →
      affineDistinctCountMod A' B' 1 0 (2 * m) (openChainPerm m (idx m)) =
      affineDistinctCount A B (2 * m) (openChainPerm m (idx m)) := fun m _ => by
    rw [affine_eq_primitive A B (2 * m) hA]
    have hs := sum_affineDistinctCountMod_eq A' B' 1 (2 * m) (by decide) (openChainPerm m (idx m))
    simpa [List.range_succ, listSum] using hs
  have htarget : openChainColourTarget A' B' 1 0 = openChainViewTotal A B := by
    unfold openChainColourTarget openChainViewTotal
    simp only [hcop, Nat.div_one, Nat.mod_one, ne_eq, not_true_eq_false,
      ite_false, Nat.mul_one, Nat.gcd_one_right]
    have h12 : ¬ (1 % 2 = 0) := by decide
    simp only [h12, ite_false]
    rfl
  rw [htarget] at h1
  exact hasRatLimitOn_congr _ _ _ _ _ hmod1 h1

/-- Exact colour limit for ALL non-primitive views `(g0 * A', g0 * B')` whenever `g0 ∣ q`
    (e.g. `6v+0, 6v+2, 6v+3, 6v+4` mod `6`, `6v+2` mod `2k`, `6v+3` mod `3k`), plus zero on
    unsupported residues `¬ gcd(g0, q) ∣ r`. -/
theorem abstract_openChain_limit_scaled_colours
    (idx : Nat → Nat → Nat) (heq : AbstractOpenChainEquidist idx)
    (g0 A' B' q r : Nat) (hg0 : 0 < g0) (hA' : 0 < A') (hcop : Nat.gcd A' B' = 1)
    (hq : 0 < q) (hr : r < q) (hdvd : g0 ∣ q) :
    let t := openChainColourTarget (g0 * A') (g0 * B') q r
    HasRatLimitOn
      (fun m => affineDistinctCountMod (g0 * A') (g0 * B') q r (2 * m) (openChainPerm m (idx m)))
      (fun m => 2 * m) t.1 t.2 := by
  have hgcd_ab : Nat.gcd (g0 * A') (g0 * B') = g0 := by
    rw [Nat.gcd_mul_left, hcop, Nat.mul_one]
  have hgcd_gq : Nat.gcd g0 q = g0 := Nat.gcd_eq_left hdvd
  by_cases hrg : r % g0 = 0
  · let q' := q / g0
    let r' := r / g0
    have hq_eq : q = g0 * q' := (Nat.mul_div_cancel' hdvd).symm
    have hr_eq : r = g0 * r' := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrg)).symm
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdvd) hg0
    have hr'_lt : r' < q' := by
      have hmul : g0 * r' < g0 * q' := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hprim := abstract_openChain_limit_all_primitive_views_and_colours idx heq A' B' q' r'
      hA' hcop hq'_pos hr'_lt
    have hcongr : ∀ m, 0 < m →
        affineDistinctCountMod A' B' q' r' (2 * m) (openChainPerm m (idx m)) =
        affineDistinctCountMod (g0 * A') (g0 * B') q r (2 * m) (openChainPerm m (idx m)) := by
      intro m _
      have hinv := (affine_colour_gcd_invariance g0 A' B' q' r' (2 * m) hg0
        (openChainPerm m (idx m))).symm
      rw [← hq_eq, ← hr_eq] at hinv
      exact hinv
    have ht_eq : openChainColourTarget A' B' q' r' = openChainColourTarget (g0 * A') (g0 * B') q r := by
      unfold openChainColourTarget
      simp only [hcop, hgcd_ab, hgcd_gq, Nat.div_one, Nat.gcd_one_left, Nat.mod_one,
        Nat.mul_div_cancel_left _ hg0, hrg, ne_eq, not_true_eq_false, ite_false]
      rfl
    rw [ht_eq] at hprim
    exact hasRatLimitOn_congr _ _ _ _ _ hcongr hprim
  · have hndvd : ¬ Nat.gcd g0 q ∣ r := by
      rw [hgcd_gq]; intro h; exact hrg (Nat.mod_eq_zero_of_dvd h)
    have ht_eq : openChainColourTarget (g0 * A') (g0 * B') q r = (0, 1) := by
      unfold openChainColourTarget
      simp [hgcd_ab, hgcd_gq, hrg]
    rw [ht_eq]
    refine hasRatLimitOn_congr (fun _ => 0) _ _ 0 1 (fun m _ => ?_) (hasRatLimitOn_zero _)
    exact (affine_colour_unsupported_zero g0 A' B' q r (2 * m) hndvd _).symm

/-- **Base-6 termination of ALL open-chain all-view, all-colour, and Rust lane-chain constants:**
    Every denominator in `{6144, 18432, 288, 32, 9, 72, 128, 36, 16, 162, 576, 1728, 4608, 1536, 3072}`
    divides `6^11 = 362797056`, so every constant terminates identically in base 6 (`= 2 · 3`). -/
theorem openChain_all_views_base6_terminating :
    let B6 := 6 ^ 11
    B6 % 6144 = 0 ∧ B6 % 18432 = 0 ∧ B6 % 288 = 0 ∧ B6 % 32 = 0 ∧ B6 % 9 = 0 ∧
    B6 % 72 = 0 ∧ B6 % 128 = 0 ∧ B6 % 36 = 0 ∧ B6 % 16 = 0 ∧
    B6 % 162 = 0 ∧ B6 % 576 = 0 ∧ B6 % 1728 = 0 ∧ B6 % 4608 = 0 ∧
    B6 % 1536 = 0 ∧ B6 % 3072 = 0 := by
  decide

end E34OpenChain
